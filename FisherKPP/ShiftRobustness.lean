module

public import FisherKPP.ShiftReadout
import all FisherKPP.StageSystems

/-!
# Theorem 11.3. Robustness of preconditioned histories under shift perturbations
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.TrialHistory FisherKPP.Stages FisherKPP.Theorem11_2
open FisherKPP.LiftedGenerator (Lift project)
namespace FisherKPP.ShiftRobustness
public section
noncomputable section

variable {s : Scheme} {m d n N : ℕ} {τ C ζ T α Λ D a R ε α₀ U : ℝ}

@[expose] def robustUpper (s : Scheme) (T ζ C : ℝ) :=
  match s with
  | .taylor => Real.sqrt (1 + 46 * growth T ζ ^ 2 * C^2 / 3)
  | .chebyshev => 128*C

theorem robustUpper_le (s : Scheme) (ht : 0 < T) (hz : T*|ζ| ≤ 1/8) (hc : 1 ≤ C) :
    robustUpper s T ζ C ≤ 128*C := by
  cases s with
  | chebyshev => exact le_rfl
  | taylor =>
    have h := growth_bounds ht hz
    have hd := pow_le_pow_left₀ (zero_le_one.trans h.1) h.2 2
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg C), one_le_pow₀ (n := 2) hc]

section Assembly
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [Nontrivial E] [FiniteDimensional ℝ E] {H : Module.End ℝ E}

/-- The common argument needs both local generators to be small. Only
the unperturbed Euler powers are required to be uniformly bounded. -/
theorem assemble (mesh : Mesh s T α Λ m d τ) (hT : 0 < T) (ha : 0 < α)
    (hz : T * |ζ| ≤ 1/8) (hc : 1 ≤ C) (hd : 4 ≤ d)
    (h0 : ∀ v, ‖H v‖ ≤ α * ‖v‖) (h1 : ∀ v, ‖(H + ζ • 1) v‖ ≤ α * ‖v‖)
    (hb : TaylorLocal.PowerBound ((τ/budget s) • H) C)
    {u : E} (hu : ‖u‖ = 1) (hHu : H u = 0) :
    Certified s m d τ α (robustUpper s T ζ C) (H + ζ • 1) ∧
    Nonempty (Path s m d τ C ζ H) := by
  obtain ⟨hm, _, ht, hs⟩ := mesh_bounds mesh hT ha
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have htime : (m:ℝ)*τ = T := by rw [mesh.2.2, mul_div_cancel₀ _ hp.ne']
  have hν : 0 < budget s := by cases s <;> norm_num [budget]
  have hstep : τ / budget s * α ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hν, one_mul]
    exact hs
  have hsm := step_small (div_pos ht hν).le hstep h0
  have hxm := step_small (div_pos ht hν).le hstep h1
  cases s with
  | taylor =>
    simp only [budget, div_one] at hsm hxm hb
    have ht' : (m:ℝ)*|τ*ζ| = T*|ζ| := by
      rw [abs_mul, abs_of_pos ht, ← mul_assoc, htime]
    have he : τ • (H + ζ • 1) = τ • H + (τ*ζ) • 1 := by rw [smul_add, smul_smul]
    have hw := taylor_window hb he hc (by positivity : 0 ≤ T*|ζ|) ht'.le hxm d
    have hu' := upper_sq .taylor (one_le_mul_of_one_le_of_one_le (growth_bounds hT hz).1 hc)
    have hr : robustUpper .taylor T ζ C = upper .taylor (growth T ζ*C) := by
      rw [robustUpper, upper, mul_pow, mul_assoc 46]
    rw [hr]
    exact ⟨finite_certificate mesh hT ha hz hu hHu (by rw [aFactor, growth]; positivity) hu'.1 hu'.2 hw,
      taylor_path hd hc hb hsm hxm (ht'.le.trans hz)⟩
  | chebyshev =>
    have he (X : Module.End ℝ E) : -(ChebyshevLocal.B τ X) =
        (τ / budget .chebyshev) • X := by
      rw [ChebyshevLocal.B, neg_div, neg_smul, neg_neg, budget]
    rw [← he H] at hb
    have hs' (v : E) : ‖ChebyshevLocal.B τ H v‖ ≤ ‖v‖ := by
      simpa only [← he, LinearMap.neg_apply, norm_neg] using hsm v
    have hx' (v : E) : ‖ChebyshevLocal.B τ (H + ζ • 1) v‖ ≤ ‖v‖ := by
      simpa only [← he, LinearMap.neg_apply, norm_neg] using hxm v
    have ht' : 2*m*|τ/2*ζ| ≤ 1/8 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < τ/2)]
      linarith only [hz, congrArg (fun u => u * |ζ|) htime]
    have data := collocationData hd hm hc hb hs' hx' ht'
    have hsq : 1 + (112*C)^2 + (50*C)^2 ≤ (128*C)^2 := by
      linarith only [one_le_pow₀ (n := 2) hc]
    exact ⟨finite_certificate mesh hT ha hz hu hHu (by positivity) (by positivity : 0 ≤ 128*C)
      hsq (chebyshev_window data), chebyshev_path data⟩

end Assembly

/-- The common solver scale W = ℱ m, without implementation constants. -/
@[expose] def work (m : ℕ) (C R ε : ℝ) :=
  (1+R)*C^2*Real.log (2*C*(1+R)/ε)*m

/-- The amplification factor times the condition bound and precision
logarithm of the coherent solver in the resource comparison. -/
@[expose] def solverTerm (s : Scheme) (m : ℕ) (U C R ε : ℝ) :=
  Z C R * (scale s * ((m:ℝ)*clockCost (clock m) m * U)) *
    Real.log (2*Z C R/ε)

@[expose] def overhead : ℝ := 8192*30*4*128*14

theorem solver_budget (s : Scheme) (hm : 1 ≤ m) (hC : 1 ≤ C)
    (hr : 0 < R) (he : 0 < ε) (he1 : ε ≤ 1) (hu : 0 ≤ U) (hU : U ≤ 128*C) :
    solverTerm s m U C R ε ≤ overhead * work m C R ε := by
  let x := 2*C*(1+R)/ε
  have hc := zero_lt_one.trans_le hC
  have hz : 0 < Z C R := by rw [Z]; positivity
  have hx : 2 ≤ x := by
    unfold x
    rw [le_div_iff₀ he]
    linarith only [hC, he1, mul_pos hc hr]
  have hx0 : 0 < x := by linarith only [hx]
  have hl : Real.log (2*Z C R/ε) ≤ 14*Real.log x := by
    rw [show 2*Z C R/ε = (2:ℝ)^13 * x by unfold x Z; ring1,
      Real.log_mul (by positivity) hx0.ne', Real.log_pow]
    norm_num
    linarith only [Real.log_le_log (by norm_num) hx]
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx])
  have hp := InverseBounds.clockCost_pos _ hm (clock_weights m).1
  have hs := (scale_bounds s).1
  have hn : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left (clock_le hm) hn) hU hu (by positivity)
  have ht := mul_le_mul (scale_bounds s).2.1 hb (by positivity) (by norm_num)
  unfold solverTerm
  apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ Z C R *
    (scale s * ((m:ℝ)*clockCost (clock m) m * U)))).trans
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hz.le)
    (by positivity : 0 ≤ 14*Real.log x)).trans_eq (by unfold x work overhead Z; ring1)

/-- B₀ and the compilation logarithm for the two preconditioned rows. -/
@[expose] def otherGates (m d : ℕ) (BH : ℝ) := BH + Real.log (2+(m:ℝ)+d)^2

@[expose] def precision (W B₀ ε : ℝ) : ℕ :=
  ⌈Real.log (2+W*B₀/ε) / Real.log 2⌉₊

/-- Abstract invocation costs of cmp:res. The constant A absorbs fixed
solver, amplification and synthesis constants. Each step uses one
generator query, N primitive input calls, and the specified free gates. -/
structure Charges (N : ℕ) (A term gx gF B₀ : ℝ) (l : ℕ) where
  steps : ℝ
  generatorCalls : ℝ
  inputCalls : ℝ
  rotations : ℝ
  cliffordT : ℝ
  solver : steps ≤ A*term
  generator : generatorCalls ≤ steps
  inputs : inputCalls ≤ N*steps
  rot : rotations ≤ steps*(N*gx + gF + B₀)
  ct : cliffordT ≤ steps*(N*gx + gF + B₀*l^4)

/-- The constant in all four bounds is independent of the shift, degree
and mesh. The accounting is conditional on the cited implementation costs. -/
theorem cost_transfer {A gx gF BH term : ℝ}
    (hA : 0 ≤ A) (hx : 0 ≤ gx) (hf : 0 ≤ gF) (hb : 0 ≤ BH)
    (ht : term ≤ overhead * work m C R ε)
    (b : Charges N A term gx gF (otherGates m d BH)
      (precision (work m C R ε) (otherGates m d BH) ε)) :
    let W := work m C R ε
    let B₀ := otherGates m d BH
    let l := precision W B₀ ε
    let K := A*overhead
    b.generatorCalls ≤ K*W ∧ b.inputCalls ≤ K*(N*W) ∧
    b.rotations ≤ K*(W*(N*gx + gF + B₀)) ∧
    b.cliffordT ≤ K*(W*(N*gx + gF + B₀*l^4)) := by
  intro W B₀ l K
  have h0 : 0 ≤ B₀ := add_nonneg hb (sq_nonneg _)
  have h1 : b.steps ≤ K*W :=
    b.solver.trans ((mul_le_mul_of_nonneg_left ht hA).trans_eq (mul_assoc _ _ _).symm)
  exact ⟨b.generator.trans h1, b.inputs.trans
    ((mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)).trans_eq (mul_left_comm _ _ _)),
    b.rot.trans ((mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ N*gx+gF+B₀)).trans_eq
      (mul_assoc _ _ _)),
    b.ct.trans ((mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ N*gx+gF+B₀*l^4)).trans_eq
      (mul_assoc _ _ _))⟩

section Concrete
variable [NeZero n]

/-- The history matrix and preparation/readout statements share the same
τ, generator, lift order and degree. The solver term is the only shifted
input to cost_transfer. -/
@[expose] def Outcome (s : Scheme) (m d : ℕ) (T τ α U R ε α₀ ζ : ℝ) (N : ℕ)
    (H : Module.End ℝ (Lift ℂ n N)) : Prop :=
  let C := liftCost R N
  Mesh s T α (C^2*(1+R)/(ε*α₀)) m d τ ∧
  (∃ o, Oracle α (H + ζ • 1) o) ∧
  Certified s m d τ α U (H + ζ • 1) ∧
  solverTerm s m U C R ε ≤ overhead * work m C R ε ∧
  ∃ p : Path s m d τ C ζ H, ∀ [NeZero N] (v : Lift ℂ n N) (u : ShiftedPower.Sites ℂ n),
    Simulation s m τ R C α₀ N H project v u →
    0 < ‖project ((p.P^m) v)‖ ∧
    ‖direction (project ((p.P^m) v)) - direction u‖ ≤ ε/2 ∧
    1 / (9 * Z C R ^ 2) ≤ probability p project v

theorem on_scale [NeZero N] (hD : 0 < D) (hδ : 0 < GridSpectrum.gap n D a)
    (hR : 0 < R) (hr : R < 1) (he : 0 < ε) (he1 : ε ≤ 1) (hT : 0 < T)
    (ha : 0 < α₀) (ha1 : α₀ ≤ 1) (hz : T*|ζ| ≤ 1/8) (hN : N = order R ε)
    (hm : Mesh s T α (liftCost R N ^ 2 * (1+R)/(ε*α₀)) m d τ)
    (hn : normalization n N D a R ≤ α)
    (hshift : ∀ v, ‖(G n N hD a R + ζ • 1) v‖ ≤ α * ‖v‖)
    (hU : U = robustUpper s T ζ (liftCost R N) ∨
      (U = upper s (liftCost R N) ∧ α = normalization n N D a R ∧
       ζ ≤ 0 ∧ -ζ ≤ min (GridSpectrum.gap n D a) (1/(8*T)))) :
    Outcome s m d T τ α U R ε α₀ ζ N (G n N hD a R) := by
  obtain ⟨hα,h0⟩ := normalized N hD hδ R
  have hp := hα.trans_le hn
  have hn' (v) := (h0 v).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hc := (lift_bounds hR.le hr (Nat.pos_of_ne_zero (NeZero.ne N))).1
  have hd := degree_four hm.2.1.1 hc he he1 ha ha1 hR.le
  have hpow : TaylorLocal.PowerBound ((τ/budget s) • G n N hD a R) (liftCost R N) := by
    rw [G, LiftedGenerator.H_eq_generator hD (Real.sqrt_nonneg R) hδ.le] at hn' ⊢
    exact ShiftedPower.power_on_mesh (GridSpectrum.gridSite n hD a) N hδ.le hR.le hm hT hp hn'
  obtain ⟨hu,hHu⟩ := LiftedGenerator.stationary n N hD a (Real.sqrt R)
  obtain ⟨cert, ⟨p⟩⟩ := assemble hm hT hp hz hc hd hn' hshift hpow hu hHu
  have hm1 := (mesh_bounds hm hT hp).1
  have res : Certified s m d τ α U (G n N hD a R + ζ • 1) ∧
      0 ≤ U ∧ U ≤ 128*liftCost R N := by
    rcases hU with rfl | ⟨rfl,rfl,hz0,hz1⟩
    · refine ⟨cert, ?_, robustUpper_le s hT hz hc⟩
      cases s <;> rw [robustUpper] <;> positivity
    · exact ⟨(downward hD hδ hR.le hr hT hz0 hz1 hm).2, (upper_sq s hc).1,
        (uniform_upper s hc).trans (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans hc))⟩
  refine ⟨hm, shifted_oracle hD hp hshift, res.1, solver_budget s hm1 hc hR he he1
    res.2.1 res.2.2, p, ?_⟩
  intro _ v u hsim
  subst N
  exact readout_bound p hsim LiftedGenerator.project_norm hm1 hm.2.1.1 hc hR hr he he1 ha

/-- Theorem 11.3 for either scheme. The first and second meshes use
the very same d. The conditional last clause retains all original
inverse constants when the shift is rounded down. -/
theorem theorem11_3 (s : Scheme) (hD : 0 < D) (hδ : 0 < GridSpectrum.gap n D a)
    (hR : 0 < R) (hr : R < 1) (he : 0 < ε) (he1 : ε ≤ 1) (hT : 0 < T)
    (ha : 0 < α₀) (ha1 : α₀ ≤ 1) (hz : T*|ζ| ≤ 1/8) :
    let K := order R ε
    let C := liftCost R K
    let A := normalization n K D a R
    let H := G n K hD a R
    let m₀ := ⌈T*A/budget s⌉₊
    let m := ⌈T*pad A T/budget s⌉₊
    growth T ζ ≤ 8/7 ∧ m₀ ≤ m ∧ m ≤ m₀ + 1 ∧
    ∃ d, Outcome s m d T (T/m) (pad A T) (robustUpper s T ζ C) R ε α₀ ζ K H ∧
      (0 ≤ -ζ → -ζ ≤ min (GridSpectrum.gap n D a) (1/(8*T)) →
        Outcome s m₀ d T (T/m₀) A (upper s C) R ε α₀ ζ K H) := by
  intro K C A H m₀ m
  let : NeZero K := ⟨(order_pos hR hr he he1).ne'⟩
  obtain ⟨_,d,_,_,hd,_⟩ := mesh_exists s T A (C^2*(1+R)/(ε*α₀))
  have hm := extra_interval s A hT
  refine ⟨(growth_bounds hT hz).2, hm.1, hm.2, d, ?_, ?_⟩
  · have hζ : |ζ| ≤ 1/(8*T) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hz]
    exact on_scale hD hδ hR hr he he1 hT ha ha1 hz rfl ⟨rfl,hd,rfl⟩
      (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(8*T)))
      (shifted_bound (normalized K hD hδ R).2 (add_le_add le_rfl hζ)) (Or.inl rfl)
  · intro hz0 hz1
    have hz' := neg_nonneg.mp hz0
    have hbound := shifted_bound (ζ := ζ) (α := A) (spare (N := K) hD hδ R)
      (by rw [abs_of_nonpos hz']; unfold A; linarith only [(le_min_iff.mp hz1).1])
    exact on_scale hD hδ hR hr he he1 hT ha ha1 hz rfl ⟨rfl,hd,rfl⟩ le_rfl hbound
      (Or.inr ⟨rfl,rfl,hz',hz1⟩)

end Concrete

#print axioms robustUpper
#print axioms robustUpper_le
#print axioms assemble
#print axioms work
#print axioms solverTerm
#print axioms overhead
#print axioms solver_budget
#print axioms otherGates
#print axioms precision
#print axioms Charges
#print axioms cost_transfer
#print axioms Outcome
#print axioms on_scale
#print axioms theorem11_3

end
end
end FisherKPP.ShiftRobustness
