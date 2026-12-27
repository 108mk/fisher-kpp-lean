module

public import FisherKPP.FixedDegree

/-!
# Propagation costs on the common mesh

The preconditioned histories share the interval count, but use different
degree tests, condition budgets and amplification scales. The two-sided
estimate concerns the work multiplier alone.
-/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false

open FisherKPP.TrialHistory FisherKPP.Stages FisherKPP.Theorem11_2
open FisherKPP.Physical FisherKPP.ShiftRobustness
open FisherKPP.GridSpectrum FisherKPP.ShiftedPower
open Real (log)

namespace FisherKPP.CommonMeshResources
public section
noncomputable section

variable {n N m d : ℕ} {C R ε : ℝ}

/-- B(m,d), including the cost of the generator registers. -/
@[expose] def registers (n N m d : ℕ) : ℝ :=
  N * log (2*(n:ℝ)*N) + log (2+(m:ℝ)+d)^2

/-- With one generator call per step, the three left sides charge
generator calls, input calls and Clifford+T gates, respectively. -/
@[expose] def Bounds (N : ℕ) (W B ε A steps : ℝ) : Prop :=
  let K := 12288 * A * overhead
  let l := precision W B ε
  steps ≤ K*W ∧ N*steps ≤ K*(N*W) ∧
  ∀ gx gF : ℝ, 0 ≤ gx → 0 ≤ gF →
    steps*(N*gx+gF+B*l^4) ≤ K*(W*(N*gx+gF+B*l^4))

theorem preconditioned (s : Scheme) {A steps : ℝ}
    (h : Counts (queryFactor false s d) N (rowWork false s m d C R ε)
      (rowGates false s n N m d) ε A steps) :
    Bounds N (work m C R ε) (registers n N m d) ε A steps := by
  obtain ⟨hq,hw,hb,_⟩ := FixedDegree.preconditioned_costs s n N m d C R ε
  rw [hq,hw,hb] at h
  refine ⟨h.1,h.2.2.1,?_⟩
  intro gx gF hx hf
  simpa only [one_mul, registers] using (h.2.2.2 gx gF hx hf).2

/-- Conditional on the one-attempt solver bound and the number of
attempts and adjoints. The factor f accounts for the long-step transfer. -/
@[expose] def Row (n N m d : ℕ) (C R ε κ z f : ℝ) : Prop :=
  ∀ A Q₀ uses : ℝ, 0 < A → 0 ≤ Q₀ → 0 ≤ uses →
    Q₀ ≤ A * (κ * log (2*z/ε)) → uses ≤ 128*z →
    Bounds N (work m C R ε) (registers n N m d) ε (f*A) (uses*Q₀)

/-- Specialization to the solver data of an admissible implementation.
The error and success contracts remain separate from the cost estimate. -/
theorem of_implementation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {w : V} {κ z f uses : ℝ} (h : Row n N m d C R ε κ z f)
    (c : Implementation w z ε κ 1 N (work m C R ε) (registers n N m d))
    (hu : 0 ≤ uses) (huses : uses ≤ 128*z) :
    Bounds N (work m C R ε) (registers n N m d) ε (f*c.A) (uses*c.Q₀) :=
  h c.A c.Q₀ uses c.Apos c.Qpos hu c.solver_steps huses

/-- The respective solver budgets are those for scaled full steps
and for integrated rows. Both have direct = false. -/
theorem rows [NeZero n] [NeZero N] {k r : ℕ}
    (hm : 1 ≤ m) (hk : 4 ≤ k) (hd : 4 ≤ r) (hc : 1 ≤ C)
    (hR : 0 < R) (he : 0 < ε) (he1 : ε ≤ 1) :
    Row n N m k C R ε (LongStep.longCondition false m k C) (LongStep.longZ C R) 16384 ∧
    Row n N m r C R ε (conditionBudget false .chebyshev m r C) (Z C R) 1 := by
  constructor
  · intro A Q₀ uses hA hq hu hs ht
    exact preconditioned .taylor (LongStep.resource_orders (n := n) (N := N)
      false hm hk hc hR he he1 hA hq hu hs ht)
  · intro A Q₀ uses hA hq hu hs ht
    have ha := accounting (n := n) (N := N) false .chebyshev hm
      (show 1 ≤ r by omega) hc hR he he1
    rw [one_mul]
    exact preconditioned .chebyshev (ha.2.2.2.2 A Q₀ uses hA hq hu hs ht)

/-! ### Uniform comparison at fixed R -/

/-- Independent of the lift order, grid, horizon and tolerance. -/
@[expose] def upperFactor (R : ℝ) : ℝ :=
  let U := Real.sqrt (1/(1-R))
  (1+R)*U^2 * (1 + log (U*(1+R)) / log 2)

theorem log_bounds {U : ℝ} (hc : 1 ≤ C) (hu : C ≤ U) (hr : 0 < R)
    (he : 0 < ε) (he1 : ε ≤ 1) :
    let b := 1 + log (U*(1+R)) / log 2
    1 ≤ b ∧ log (2/ε) ≤ log (2*C*(1+R)/ε) ∧
    log (2*C*(1+R)/ε) ≤ b * log (2/ε) := by
  intro b
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hL : log 2 ≤ log (2/ε) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by linarith only [he1]))
  have hc1 : 1 ≤ C*(1+R) := one_le_mul_of_one_le_of_one_le hc (by linarith)
  have hcu := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1+R)
  have hl := Real.log_nonneg (hc1.trans hcu)
  have hq := div_nonneg hl h2.le
  have hlog : log (2*C*(1+R)/ε) = log (2/ε) + log (C*(1+R)) := by
    rw [show 2*C*(1+R)/ε = 2/ε*(C*(1+R)) by ring1,
      Real.log_mul (by positivity) (zero_lt_one.trans_le hc1).ne']
  rw [hlog]
  refine ⟨le_add_of_nonneg_right hq, le_add_of_nonneg_right (Real.log_nonneg hc1), ?_⟩
  unfold b
  rw [add_mul, one_mul]
  apply add_le_add_right
  apply (Real.log_le_log (zero_lt_one.trans_le hc1) hcu).trans
  exact (div_mul_cancel₀ _ h2.ne').symm.le.trans (mul_le_mul_of_nonneg_left hL hq)

/-- The lower comparison uses both 1 ≤ m and x ≤ 2m, so also applies
when x = T α_H is arbitrarily small and positive. -/
theorem multiplier {x : ℝ} (hx : 0 < x) (hR : 0 < R) (hr : R < 1)
    (hN : 1 ≤ N) (he : 0 < ε) (he1 : ε ≤ 1) :
    let W := work ⌈x/2⌉₊ (liftCost R N) R ε
    let L := (1+x)*log (2/ε)
    0 < upperFactor R ∧ L/3 ≤ W ∧ W ≤ upperFactor R * L := by
  intro W L
  let m := ⌈x/2⌉₊
  let C := liftCost R N
  let U := Real.sqrt (1/(1-R))
  let b := 1 + log (U*(1+R)) / log 2
  obtain ⟨hc,hu⟩ : 1 ≤ C ∧ C ≤ U := lift_bounds hR.le hr hN
  obtain ⟨hb,hl,hh⟩ := log_bounds hc hu hR he he1
  have hL : 0 < log (2/ε) := Real.log_pos ((one_lt_div he).mpr (by linarith only [he1]))
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hml : (1+x)/3 ≤ (m:ℝ) := by
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
    have h2 : x/2 ≤ (m:ℝ) := Nat.le_ceil _
    linarith only [h1,h2]
  have hmu : (m:ℝ) ≤ 1+x := by
    have ht : (m:ℝ) < x/2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hx,ht]
  have h1 : 1 ≤ (1+R)*C^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hc)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hc) hu 2)
    (by positivity : 0 ≤ 1+R)
  change 0 < (1+R)*U^2*b ∧ L/3 ≤ W ∧ W ≤ (1+R)*U^2*b*L
  refine ⟨mul_pos (zero_lt_one.trans_le (h1.trans h2)) (zero_lt_one.trans_le hb), ?_, ?_⟩
  · calc
      L/3 = 1 * log (2/ε) * ((1+x)/3) := by unfold L; ring1
      _ ≤ W := mul_le_mul (mul_le_mul h1 hl hL.le (zero_le_one.trans h1)) hml
        (by positivity) (mul_nonneg (zero_le_one.trans h1) (hL.le.trans hl))
  · calc
      W ≤ (1+R)*U^2 * (b * log (2/ε)) * (1+x) :=
        mul_le_mul (mul_le_mul h2 hh (hL.le.trans hl) (zero_le_one.trans (h1.trans h2)))
          hmu (Nat.cast_nonneg _) (by have : 0 < b := zero_lt_one.trans_le hb; positivity)
      _ = (1+R)*U^2*b*L := by unfold L; ring1

/-! ### The physical parameters and both representations -/

open FisherKPP.InverseBounds

/-- One generator branch with the full-step selector and the scaled
Taylor rows. The resulting inverse estimate feeds the long-step budget. -/
@[expose] def Scaled (m k : ℕ) (τ α C : ℝ) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℂ E]
    [IsScalarTower ℝ ℂ E] (H : Module.End ℝ E) : Prop :=
  ∃ gates : Fin 4 → Work E m k ≃ₗᵢ[ℂ] Work E m k,
  ∀ o : Pair E ≃ₗᵢ[ℂ] Pair E, Oracle α H o →
  ∃ e : History E m k ≃L[ℝ] History E m k,
    (∀ z, e z = LongStep.combined (ports gates) (call m k o) z) ∧
    Represents .taylor (clock m) τ H e ∧ ‖e.toContinuousLinearMap‖ ≤ 10 ∧
    inverseNorm e ≤ (m:ℝ) * clockCost (clock m) m *
      (Real.sqrt 2 * Real.exp 8 * (C/(1-LongTaylor.defect k)) * LongStep.sigma k)

/-- Both preconditioned histories on the same physical mesh. The
integrated representation uses the least integer, without Fourier rounding. -/
theorem common_mesh [NeZero n] {D a β T α₀ : ℝ}
    (x : Sites ℝ n) (hx : ∀ i, 0 ≤ x i) (hne : x ≠ 0)
    (hD : 0 < D) (hβ : 0 < β) (hδ : 0 < gap n D a)
    (hr : β*‖x‖ / gap n D a < 1) (hT : 0 < T) (he : 0 < ε) (he1 : ε ≤ 1)
    (ha : 0 < α₀) (hov : α₀ ≤ transform n (direction x) 0) :
    let R := β*‖x‖ / gap n D a
    let N := order R ε
    let C := liftCost R N
    let α := normalization n N D a R
    let Λ := accuracy R ε α₀
    let m := ⌈T*α/2⌉₊
    let τ := T/(m:ℝ)
    let H := G n N hD a R
    let k := LongTaylor.degree Λ
    let r := FixedDegree.integerDegree Λ
    let W := work m C R ε
    let L := (1+T*α)*log (2/ε)
    α = N * (4 * meshRate D n - a + Real.sqrt R * gap n D a) + gap n D a ∧
    1 ≤ m ∧ τ*α ≤ 2 ∧
    IsLeast {j | LongTaylor.sufficient Λ j} k ∧ IsLeast {j | FixedDegree.qualifies Λ j} r ∧
    Scaled m k τ α C H ∧ Encoded .chebyshev m r τ α R N H ∧
    Row n N m k C R ε (LongStep.longCondition false m k C) (LongStep.longZ C R) 16384 ∧
    Row n N m r C R ε (conditionBudget false .chebyshev m r C) (Z C R) 1 ∧
    0 < upperFactor R ∧ L/3 ≤ W ∧ W ≤ upperFactor R * L := by
  intro R N C α Λ m τ H k r W L
  have hR : 0 < R := div_pos (mul_pos hβ (norm_pos_iff.mpr hne)) hδ
  have hN : 1 ≤ N := order_pos hR hr he he1
  let hNZ : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hc : 1 ≤ C := (lift_bounds hR.le hr hN).1
  have hα : 0 < α := (normalized N hD hδ R).1
  have hΛ : 0 < Λ := by
    change 0 < C^2*(1+R)/(ε*α₀)
    have : 0 < C := zero_lt_one.trans_le hc
    positivity
  obtain ⟨hm,hk,hs,_⟩ := LongStep.common_mesh x hx hne hD hβ hδ hr hT he he1 ha hov
  have ht : 0 < τ := div_pos hT (Nat.cast_pos.mpr hm)
  obtain ⟨hdeg,hmin⟩ := LongTaylor.degree_least Λ
  have hd : FixedDegree.qualifies Λ r := (FixedDegree.integer_least Λ).1
  obtain ⟨hTay,hCheb⟩ := rows (n := n) (N := N) hm hk hd.1 hc hR he he1
  refine ⟨rfl, hm, hs, ⟨hdeg, fun {j} hj => hmin j hj⟩, FixedDegree.integer_least Λ, ?_,
    (FixedDegree.integrated_integer (N := N) hD hδ hR.le hr hT hΛ).2, hTay, hCheb,
    multiplier (mul_pos hT hα) hR hr hN he he1⟩
  obtain ⟨hb,hl⟩ := LongTaylor.half_step (N := N) hD hδ hR.le hT
  obtain ⟨gates,hg⟩ := LongStep.histories hm hk ht hα hs hc hb hl
  refine ⟨gates, fun o ho => ?_⟩
  obtain ⟨e,heq,hrep,hn,hi,_⟩ := hg o ho
  exact ⟨e,heq,hrep,hn,hi⟩

#print axioms registers
#print axioms Bounds
#print axioms preconditioned
#print axioms Row
#print axioms of_implementation
#print axioms rows
#print axioms upperFactor
#print axioms log_bounds
#print axioms multiplier
#print axioms Scaled
#print axioms common_mesh

end
end
end FisherKPP.CommonMeshResources
