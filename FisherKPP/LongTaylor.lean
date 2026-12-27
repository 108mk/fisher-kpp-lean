module

public import FisherKPP.ShiftProducts
import all FisherKPP.ShiftTaylor
import all FisherKPP.DirectDefect
import all FisherKPP.PoissonFour
import all FisherKPP.ChebyshevLocal

/-!
# Proposition 12.2. Longer Taylor steps
-/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.TrialHistory FisherKPP.Stages FisherKPP.TaylorLocal
open FisherKPP.DirectDefect (flow)
open FisherKPP.ChebyshevLocal (B)
open FisherKPP.Theorem11_2 FisherKPP.GridSpectrum FisherKPP.ShiftRobustness
open FisherKPP.PoissonFour

namespace FisherKPP.LongTaylor
public section
noncomputable section

variable {Λ : ℝ} {k : ℕ}

/-! ### The factorial threshold -/

@[expose] def defect (k : ℕ) : ℝ :=
  (14/5) * 2^(k+1) / ((k+1).factorial:ℝ)

theorem defect_pos (k : ℕ) : 0 < defect k := by
  unfold defect
  positivity

theorem defect_four : defect 4 = 56/75 := by
  norm_num [defect, Nat.factorial]

private theorem geometric (hk : 4 ≤ k) : (2:ℝ)^(k-4) * defect k ≤ 56/75 := by
  induction k, hk using Nat.le_induction with
  | base => simp [defect_four]
  | succ k hk ih =>
    have h : 2 * defect (k+1) ≤ defect k := by
      have he : defect (k+1) * (k+1+1 : ℝ) = 2 * defect k := by
        unfold defect
        rw [Nat.factorial_succ (k+1), Nat.cast_mul, Nat.cast_succ, Nat.cast_succ,
          pow_succ _ (k+1)]
        field_simp
      have h4 : (4:ℝ) ≤ k := by exact_mod_cast hk
      linarith only [he, mul_le_mul_of_nonneg_left (show (4:ℝ) ≤ k+1+1 by linarith)
        (defect_pos (k+1)).le]
    rw [show k+1-4 = k-4+1 by omega, pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans ih

theorem defect_lt_one (hk : 4 ≤ k) : defect k < 1 := by
  have h := le_mul_of_one_le_left (defect_pos k).le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k-4))
  exact (h.trans (geometric hk)).trans_lt (by norm_num)

@[expose] def sufficient (Λ : ℝ) (k : ℕ) : Prop :=
  4 ≤ k ∧ (14/5 : ℝ) * 2^(k+1) * (1+8*Λ) ≤ (k+1).factorial

private theorem threshold (Λ : ℝ) (k : ℕ) :
    defect k * (1+8*Λ) ≤ 1 ↔
    (14/5 : ℝ) * 2^(k+1) * (1+8*Λ) ≤ (k+1).factorial := by
  rw [defect, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]

theorem sufficient_exists (Λ : ℝ) : ∃ k, sufficient Λ k := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1+8*Λ) (by norm_num : (1:ℝ) < 2)
  refine ⟨n+4, by omega, (threshold _ _).mp ?_⟩
  have h := geometric (show 4 ≤ n+4 by omega)
  rw [Nat.add_sub_cancel, mul_comm] at h
  exact ((mul_le_mul_of_nonneg_left hn.le (defect_pos _).le).trans h).trans (by norm_num)

open Classical in
@[expose] def degree (Λ : ℝ) : ℕ := Nat.find (sufficient_exists Λ)

theorem degree_least (Λ : ℝ) : sufficient Λ (degree Λ) ∧
    ∀ k, sufficient Λ k → degree Λ ≤ k := by
  classical
  exact ⟨Nat.find_spec (sufficient_exists Λ), fun _ h => Nat.find_min' (sufficient_exists Λ) h⟩

theorem accuracy_ratio (hΛ : 0 < Λ) (hk : sufficient Λ k) :
    defect k / (1-defect k) ≤ 1 / (8*Λ) := by
  rw [div_le_div_iff₀ (sub_pos.mpr (defect_lt_one hk.1)) (by positivity)]
  linarith only [(threshold Λ k).mpr hk.2]

/-! ### Sharp unshifted integral remainder -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {τ C : ℝ} {H L X : Module.End ℝ E} {q : Seminorm ℝ E}

/-- Project on a supporting functional of the error. The differentiated
transport from the shifted proof now has contractivity factor exactly one. -/
theorem sharp_remainder (X : Module.End ℝ E)
    (hf : ∀ t : ℝ, t ≤ 0 → ∀ v, q (flow (-X) t v) ≤ q v) (v : E) (k : ℕ) :
    q (Q X k 0 v - flow (-X) (-1) v) ≤
      (1 / ((k+1).factorial:ℝ)) * q ((X^(k+1)) v) := by
  let w := (X^(k+1)) v
  obtain ⟨p,hp,hp'⟩ := DirectDefect.support q (Q X k 0 v - flow (-X) (-1) v)
  let f := fun t => p (flow (-X) (t-1) (partialSum X v k t))
  let d := fun t => p (flow (-X) (t-1) (-((t^k / k.factorial) • w)))
  let b := (1 / (k.factorial:ℝ)) * q w
  have hd (t : ℝ) : HasDerivAt f (d t) t := weighted_deriv X v k p t
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have he : f 1 - f 0 = q (Q X k 0 v - flow (-X) (-1) v) := by
    unfold f
    rw [sub_self, DirectDefect.flow_zero, partial_one, partial_zero, zero_sub, ← hp, map_sub]
  rw [← he]
  have hφ : Continuous (fun t : ℝ => t^k * b) := (continuous_id.pow _).mul continuous_const
  calc
    _ ≤ ∫ t in (0:ℝ)..1, t^k * b := by
      refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one hc.continuousOn
        (fun x _ => (hd x).hasDerivWithinAt) hφ.integrableOn_Icc ?_
      intro t ht
      have ht0 := ht.1.le
      unfold d
      apply ((le_abs_self _).trans (hp' _)).trans
      apply (hf _ (sub_nonpos.mpr ht.2.le) _).trans
      rw [map_neg_eq_map, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
      unfold b
      exact le_of_eq (by ring1)
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, integral_pow, one_pow,
        zero_pow (by omega : k+1 ≠ 0), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      unfold b w
      field_simp
      ring1

/-- P and E in the proposition. L stands for the half-step operator B. -/
@[expose] def polynomial (L : Module.End ℝ E) (k : ℕ) := Q ((-2:ℝ) • L) k 0
@[expose] def exactStep (L : Module.End ℝ E) := (flow L (-2)).toLinearMap

theorem exact_endpoint (L : Module.End ℝ E) : exactStep L = DirectDefect.transfer L Real.pi := by
  rw [DirectDefect.transfer, Real.cos_pi, show (-1:ℝ)-1 = -2 by norm_num]
  rfl

private theorem rescale (L : Module.End ℝ E) (t : ℝ) :
    flow (-((-2:ℝ) • L)) t = flow L (2*t) := by
  unfold flow
  congr 1
  ext x
  simp [smul_smul, mul_comm]

theorem local_defect (hf : ∀ t : ℝ, t ≤ 0 → ∀ v, q (flow L t v) ≤ q v)
    (v : E) (k : ℕ) :
    q (polynomial L k v - exactStep L v) ≤
      (2^(k+1) / ((k+1).factorial:ℝ)) * q ((L^(k+1)) v) := by
  have h := sharp_remainder (q := q) ((-2:ℝ) • L)
    (fun t ht v => by rw [rescale]; exact hf _ (by linarith) v) v k
  rw [rescale, mul_neg_one, smul_pow, LinearMap.smul_apply, map_smul_eq_mul,
    norm_pow, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  exact h.trans_eq (by ring1)

/-! ### Stable powers from a finite defect budget -/

omit [FiniteDimensional ℝ E] in
/-- Induct on the length while retaining the actual sum along the exact
trajectory. The bound for the preceding numerical power is used only
on the fresh local defect. No commutation hypothesis is needed. -/
theorem power_bounds {X Y : Module.End ℝ E} {D : ℝ}
    (hD : D < 1) (hy : ∀ n v, q ((Y^n) v) ≤ q v)
    (hs : ∀ n v, ∑ i ∈ range n, q (X ((Y^i) v) - Y ((Y^i) v)) ≤ D * q v)
    (j : ℕ) (v : E) :
    q ((X^j) v) ≤ 1/(1-D) * q v ∧
    q ((X^j) v - (Y^j) v) ≤ D/(1-D) * q v := by
  have hd := sub_pos.mpr hD
  have finish (n : ℕ) (w : E)
      (he : q ((X^n) w - (Y^n) w) ≤
        1/(1-D) * ∑ i ∈ range n, q (X ((Y^i) w) - Y ((Y^i) w))) :
      q ((X^n) w) ≤ 1/(1-D) * q w ∧
      q ((X^n) w - (Y^n) w) ≤ D/(1-D) * q w := by
    have h : q ((X^n) w - (Y^n) w) ≤ D/(1-D) * q w :=
      he.trans ((mul_le_mul_of_nonneg_left (hs n w) (by positivity)).trans_eq (by ring1))
    refine ⟨?_, h⟩
    have ht := map_add_le_add q ((X^n) w - (Y^n) w) ((Y^n) w)
    rw [sub_add_cancel] at ht
    exact ht.trans ((add_le_add h (hy n w)).trans_eq (by field_simp; ring1))
  apply finish
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    have h := (finish j _ (ih (X v - Y v))).1
    have he : (X^(j+1)) v - (Y^(j+1)) v =
        (X^j) (X v - Y v) + ((X^j) (Y v) - (Y^j) (Y v)) := by
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, map_sub,
        sub_add_sub_cancel]
    rw [he]
    apply (map_add_le_add q _ _).trans
    apply (add_le_add h (ih (Y v))).trans_eq
    rw [sum_range_succ' (fun i => q (X ((Y^i) v) - Y ((Y^i) v))) j]
    simp only [pow_succ Y, mul_apply_eq_comp, pow_zero, one_apply_eq_self]
    ring1

/-- Induced dagger norm. The ratio for zero input is zero by convention.
The orbit supremum defining dagger uses powers of I − L. -/
@[expose] def induced (L P : Module.End ℝ E) : ℝ :=
  sSup (Set.range fun v => dagger (-L) (P v) / dagger (-L) v)

omit [FiniteDimensional ℝ E] in
theorem induced_le {b : ℝ} (hb : PowerBound (-L) C) (hp : 0 ≤ b)
    (h : ∀ v, dagger (-L) (X v) ≤ b * dagger (-L) v) : induced L X ≤ b := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨v,rfl⟩
  change dagger (-L) (X v) / dagger (-L) v ≤ b
  rcases ((norm_nonneg v).trans (norm_le_dagger hb v)).eq_or_lt with hz | hz
  · rw [← hz, div_zero]
    exact hp
  · exact (div_le_iff₀ hz).mpr (h v)

/-! ### Long steps in the orbit norm -/

/-- Apply smoothing on the exact orbit at the omitted degree k+1.
The same input vector is used throughout the finite sum. -/
theorem accumulated_defect (hk : 4 ≤ k) (hC : 1 ≤ C)
    (hb : PowerBound (-(B τ H)) C) (hl : ∀ v, ‖B τ H v‖ ≤ ‖v‖) (n : ℕ) (v : E) :
    let L := B τ H
    let Y := exactStep L
    ∑ i ∈ range n, orbitNorm hb (polynomial L k ((Y^i) v) - Y ((Y^i) v)) ≤
      defect k * orbitNorm hb v := by
  intro L Y
  let a := chebyshevAnalysis (r := k+1) (by omega) hC hb hl
  have hs : ∑ i ∈ range n, orbitNorm hb ((L^(k+1)) ((Y^i) v)) ≤
      14/5 * orbitNorm hb v := by
    unfold Y
    rw [exact_endpoint]
    exact ChebyshevLocal.smooth_sum a n v
  have hf := (admissible (q := orbitNorm hb) hC (norm_le_dagger hb) (dagger_le hb)
    (orbit_shift hb) (orbit_generator hb hl)).propagate
  apply (sum_le_sum (s := range n) (fun i _ => local_defect hf ((Y^i) v) k)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
  unfold defect
  ring1

/-- The two pointwise dagger estimates in Proposition 12.2. They hold
for every input, independently of conventions for real suprema. -/
theorem long_pointwise (hk : 4 ≤ k) (hC : 1 ≤ C)
    (hb : PowerBound (-(B τ H)) C) (hl : ∀ v, ‖B τ H v‖ ≤ ‖v‖) (j : ℕ) (v : E) :
    let L := B τ H
    let P := polynomial L k
    let Y := exactStep L
    dagger (-L) ((P^j) v) ≤ 1/(1-defect k) * dagger (-L) v ∧
    dagger (-L) ((P^j) v - (Y^j) v) ≤ defect k/(1-defect k) * dagger (-L) v := by
  intro L P Y
  have hy (n : ℕ) (w : E) : orbitNorm hb ((Y^n) w) ≤ orbitNorm hb w := by
    unfold Y
    rw [exact_endpoint, transfer_power]
    exact flow_contract (dagger_le hb) (orbit_shift hb) (by positivity) w
  exact power_bounds (defect_lt_one hk) hy (accumulated_defect hk hC hb hl) j v

theorem long_powers (hk : 4 ≤ k) (hC : 1 ≤ C)
    (hb : PowerBound (-(B τ H)) C) (hl : ∀ v, ‖B τ H v‖ ≤ ‖v‖) (j : ℕ) :
    let L := B τ H
    let P := polynomial L k
    let Y := exactStep L
    induced L (P^j) ≤ 1/(1-defect k) ∧
    induced L (P^j-Y^j) ≤ defect k/(1-defect k) ∧
    ∀ v, ‖(P^j) v - (Y^j) v‖ ≤ defect k/(1-defect k) * (C * ‖v‖) := by
  intro L P Y
  have h := long_pointwise hk hC hb hl j
  have h1 := sub_pos.mpr (defect_lt_one hk)
  have h2 := div_nonneg (defect_pos k).le h1.le
  refine ⟨induced_le hb (by positivity) (fun v => (h v).1),
    induced_le hb h2 (fun v => (h v).2), fun v => ?_⟩
  exact (norm_le_dagger hb _).trans (((h v).2).trans
    (mul_le_mul_of_nonneg_left (dagger_le hb v) h2))

/-! ### The manuscript mesh and accuracy budget -/

/-- The Chebyshev half step always satisfies the two operator hypotheses.
Only the interval count is taken from the Chebyshev mesh. -/
theorem half_step {n N : ℕ} [NeZero n] [NeZero N] {D a R T : ℝ}
    (hD : 0 < D) (hδ : 0 < gap n D a) (hR : 0 ≤ R) (hT : 0 < T) :
    let m := ⌈T * normalization n N D a R / 2⌉₊
    let L := B (T / (m:ℝ)) (G n N hD a R)
    PowerBound (-L) (liftCost R N) ∧ ∀ v, ‖L v‖ ≤ ‖v‖ := by
  obtain ⟨m, d, t, hm⟩ := mesh_exists .chebyshev T (normalization n N D a R) 1
  obtain ⟨ha, hn⟩ := normalized N hD hδ R
  obtain ⟨_, _, ht, hs⟩ := mesh_bounds hm hT ha
  have hb : PowerBound ((t / budget .chebyshev) • G n N hD a R) (liftCost R N) := by
    rw [G, LiftedGenerator.H_eq_generator hD (Real.sqrt_nonneg R) hδ.le]
    exact ShiftedPower.power_on_mesh (gridSite n hD a) N hδ.le hR hm hT ha
      (LiftedGenerator.generator_bound hD hδ.le R)
  have he : -(B t (G n N hD a R)) = (t / budget .chebyshev) • G n N hD a R := by
    rw [B, neg_div, neg_smul, neg_neg, budget]
  have hl (v) : ‖B t (G n N hD a R) v‖ ≤ ‖v‖ := by
    have hu : t / budget .chebyshev * normalization n N D a R ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num [budget]), one_mul]
      exact hs
    have hw := step_small (div_nonneg ht.le (by norm_num [budget])) hu hn v
    simpa only [← he, LinearMap.neg_apply, norm_neg] using hw
  rw [← he] at hb
  obtain ⟨rfl, _, rfl⟩ := hm
  exact ⟨hb, hl⟩

/-- Translate the scalar ratio into the unweighted full-lift budget
of cmp:err for inputs of norm c C and any certified lower bound α₀ ≤ d. -/
theorem full_lift_budget {R ε α₀ c d : ℝ} (hR : 0 < R)
    (he : 0 < ε) (hα : 0 < α₀) (hc : 0 ≤ c) (hd : α₀ ≤ d)
    (hC : 1 ≤ C) (hk : sufficient (C^2*(1+R)/(ε*α₀)) k) :
    defect k / (1-defect k) * (C * (c*C)) ≤ ε*c*d / (8*(1+R)) := by
  have hC0 := zero_lt_one.trans_le hC
  have h := accuracy_ratio (by positivity) hk
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ C * (c*C))).trans
  calc
    _ = ε*c*α₀ / (8*(1+R)) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity))
      (by positivity)

/-- Proposition 12.2 (cmp:long). The power bound controls the orbit supremum.
The norm comparison and the two pointwise estimates precede the induced
bounds, including at power zero. The last clause certifies endpoint accuracy
at the least sufficient degree on the full lift. -/
theorem proposition12_2 {n : ℕ} [NeZero n] {D a R T ε α₀ : ℝ}
    (hD : 0 < D) (hδ : 0 < gap n D a) (hR : 0 < R) (hr : R < 1)
    (hT : 0 < T) (he : 0 < ε) (he1 : ε ≤ 1) (hα : 0 < α₀) :
    let N := order R ε
    let C := liftCost R N
    let Λ := accuracy R ε α₀
    let m := ⌈T * normalization n N D a R / 2⌉₊
    let L := B (T / (m:ℝ)) (G n N hD a R)
    let Y := exactStep L
    PowerBound (-L) C ∧
    (∀ v, ‖v‖ ≤ dagger (-L) v ∧ dagger (-L) v ≤ C * ‖v‖) ∧
    (∀ k : ℕ, 4 ≤ k → defect k < 1 ∧ ∀ j : ℕ,
      (∀ v, dagger (-L) ((polynomial L k ^ j) v) ≤ 1/(1-defect k) * dagger (-L) v ∧
        dagger (-L) ((polynomial L k ^ j) v - (Y^j) v) ≤
          defect k/(1-defect k) * dagger (-L) v) ∧
      induced L (polynomial L k ^ j) ≤ 1/(1-defect k) ∧
      induced L (polynomial L k ^ j - Y^j) ≤ defect k/(1-defect k)) ∧
    (let r := degree Λ
     IsLeast {k | sufficient Λ k} r ∧
     defect r / (1-defect r) ≤ 1/(8*Λ) ∧
     ∀ j : ℕ, ∀ v, ‖v‖ = Real.sqrt R * C → ∀ d : ℝ, α₀ ≤ d →
       ‖(polynomial L r ^ j) v - (Y^j) v‖ ≤ ε * Real.sqrt R * d / (8*(1+R))) := by
  intro N C Λ m L Y
  have hN : 1 ≤ N := order_pos hR hr he he1
  let : NeZero N := ⟨(Nat.ne_of_gt hN)⟩
  have hC : 1 ≤ C := (lift_bounds hR.le hr hN).1
  have hΛ : 0 < Λ := by
    change 0 < C^2 * (1+R) / (ε*α₀)
    have := zero_lt_one.trans_le hC
    positivity
  obtain ⟨hb, hl⟩ := half_step (N := N) hD hδ hR.le hT
  refine ⟨hb,fun v => ⟨norm_le_dagger hb v, dagger_le hb v⟩,?_,?_⟩
  · intro k hk
    refine ⟨defect_lt_one hk, fun j => ?_⟩
    have h := long_powers hk hC hb hl j
    exact ⟨long_pointwise hk hC hb hl j, h.1, h.2.1⟩
  · intro r
    obtain ⟨hk, hmin⟩ := degree_least Λ
    refine ⟨⟨hk, fun k h => hmin k h⟩, accuracy_ratio hΛ hk, ?_⟩
    intro j v hv d hd
    apply ((long_powers hk.1 hC hb hl j).2.2 v).trans
    rw [hv]
    exact full_lift_budget hR he hα (Real.sqrt_nonneg R) hd hC hk

#print axioms defect
#print axioms defect_pos
#print axioms defect_four
#print axioms geometric
#print axioms defect_lt_one
#print axioms sufficient
#print axioms threshold
#print axioms sufficient_exists
#print axioms degree
#print axioms degree_least
#print axioms accuracy_ratio
#print axioms sharp_remainder
#print axioms polynomial
#print axioms exactStep
#print axioms exact_endpoint
#print axioms rescale
#print axioms local_defect
#print axioms power_bounds
#print axioms induced
#print axioms induced_le
#print axioms accumulated_defect
#print axioms long_pointwise
#print axioms long_powers
#print axioms half_step
#print axioms full_lift_budget
#print axioms proposition12_2

end
end
end FisherKPP.LongTaylor
