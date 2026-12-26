module

public import FisherKPP.PoissonFour
import all FisherKPP.DirectDefect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Theorem 11.3. Shifted direct collocation estimates
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open FisherKPP.DirectDefect
open Finset Real FisherKPP.TrialHistory FisherKPP.ChebyshevLocal
open Polynomial.Chebyshev
open scoped RealInnerProductSpace

namespace FisherKPP.ShiftRobustness
public section
noncomputable section

variable {r i j l n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {τ C F : ℝ} {H : E →ₗ[ℝ] E}
variable [FiniteDimensional ℝ E]
variable {q : Seminorm ℝ E}

variable {z : ℝ}

@[expose] def peak (z : ℝ) := Real.exp (max (2*z) 0)
@[expose] def gain (z θ : ℝ) := Real.exp ((1 - cos θ)*z)

theorem peak_pos (z : ℝ) : 0 < peak z := Real.exp_pos _

theorem exp_le_peak (z : ℝ) {t : ℝ} (hl : -1 ≤ t) (hr : t ≤ 1) :
    Real.exp ((1-t)*z) ≤ peak z := by
  apply Real.exp_le_exp.mpr
  rcases le_total 0 z with h|h
  · exact (mul_le_mul_of_nonneg_right (by linarith only [hl] : 1-t ≤ 2) h).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) h).trans (le_max_right _ _)

theorem gain_le (z θ : ℝ) : gain z θ ≤ peak z :=
  exp_le_peak z (Real.neg_one_le_cos _) (Real.cos_le_one _)

theorem peaks (h : Real.exp (2*|z|) ≤ 8/7) : peak z * peak (-z) ≤ 8/7 := by
  rw [peak, peak, ← Real.exp_add]
  apply le_trans _ h
  apply Real.exp_le_exp.mpr
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz, max_eq_left (by linarith : 0 ≤ 2*z),
      max_eq_right (by linarith : 2*(-z) ≤ 0), add_zero]
  · rw [abs_of_nonpos hz, max_eq_right (by linarith : 2*z ≤ 0),
      max_eq_left (by linarith : 0 ≤ 2*(-z)), zero_add]

theorem shifted_flow (L : E →ₗ[ℝ] E) (z t : ℝ) :
    flow (L - z • 1) t = Real.exp (-t*z) • flow L t := by
  let := FiniteDimensional.completeSpace ℝ E
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) :=
    NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  have he : t • (L - z • 1 : Module.End ℝ E).toContinuousLinearMap =
      algebraMap ℝ (E →L[ℝ] E) (-t*z) + t • L.toContinuousLinearMap := by
    rw [Algebra.algebraMap_eq_smul_one]
    apply ContinuousLinearMap.ext
    intro v
    change t • (L v - z • v) = (-t*z) • v + t • L v
    rw [smul_sub, smul_smul, neg_mul, neg_smul]
    abel
  rw [flow, he, NormedSpace.exp_add_of_commute (Algebra.commutes _ _),
    ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, ← Algebra.smul_def, flow]

structure Controlled (L : E →ₗ[ℝ] E) (C z : ℝ) (q : Seminorm ℝ E) : Prop where
  cost : 1 ≤ C
  lower : ∀ v, ‖v‖ ≤ q v
  upper : ∀ v, q v ≤ C * ‖v‖
  contract : ∀ v, q (L v) ≤ q v
  growth : Real.exp (2 * |z|) ≤ 8/7
  propagate : ∀ t, t ≤ 0 → ∀ v, q (flow L t v) ≤ Real.exp (-t*z) * q v

/-- Variation of constants for an arbitrary majorant of the angular residual. -/
private theorem majorize {L : E →ₗ[ℝ] E} (h : Controlled L C z q)
    (r : ℕ) (v : E) (c : ℕ → E) (φ : ℝ → ℝ) (hc : Continuous φ)
    (hφ : ∀ x, 0 ≤ x → x ≤ π → sin x * q (slope r c x - L (profile r v c x)) ≤ φ x)
    (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ π) :
    q (profile r v c y - flow L (cos y - 1) v) ≤ gain z y * peak (-z) * ∫ x in (0:ℝ)..π, φ x := by
  obtain ⟨p,hp,hp'⟩ := support q (profile r v c y - flow L (cos y - 1) v)
  let g := fun x => p (flow L (cos y - cos x) (profile r v c x))
  let d := fun x => p (flow L (cos y - cos x) ((-sin x) •
    (slope r c x - L (profile r v c x))))
  have hd (x : ℝ) : HasDerivAt g (d x) x := transported_deriv L r v c p y x
  have hcg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have he : g y - g 0 = q (profile r v c y - flow L (cos y - 1) v) := by
    simp only [g, sub_self, flow_zero, Real.cos_zero, profile_start, ← map_sub, hp]
  rw [← he, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 y) (hc.intervalIntegrable _ _)]
  have hg : 0 ≤ gain z y * peak (-z) := mul_nonneg (Real.exp_pos _).le (peak_pos _).le
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  apply le_add_of_le_of_nonneg
  · refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hy hcg.continuousOn
      (fun x _ => (hd x).hasDerivWithinAt) (continuous_const.mul hc).integrableOn_Icc ?_
    intro x hx
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (hx.2.le.trans hy')
    have ht := sub_nonpos.mpr (Real.cos_le_cos_of_nonneg_of_le_pi hx.1.le hy' hx.2.le)
    apply le_trans (le_abs_self (d x))
    apply le_trans (hp' _)
    apply le_trans (h.propagate _ ht _)
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs]
    apply mul_le_mul _ (hφ x hx.1.le (hx.2.le.trans hy')) (mul_nonneg hs (apply_nonneg _ _)) hg
    apply le_trans _ (mul_le_mul_of_nonneg_left (gain_le (-z) x) (Real.exp_pos _).le)
    rw [gain, ← Real.exp_add, show -(cos y - cos x)*z =
      (1 - cos y)*z + (1 - cos x)*(-z) by ring1]
  · apply mul_nonneg hg
    apply intervalIntegral.integral_nonneg hy'
    intro x hx
    exact (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hy.trans hx.1) hx.2)
      (apply_nonneg _ _)).trans (hφ x (hy.trans hx.1) hx.2)

theorem controlled_variation (hr : 1 ≤ r) (h : Controlled (B τ H) C z q) (v : E) (c : ℕ → E)
    (hF : 0 ≤ F) (hn : Nodal r (B τ H) v c F) (θ : ℝ) :
    q (profile r v c θ - flow (B τ H) (cos θ - 1) v) ≤
      gain z θ * peak (-z) * (π*C*F + 2*q (B τ H (highest r c))) := by
  obtain ⟨a,ha⟩ := residual_expansion hr τ H v c
  have hb (l : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r) : ‖series r a (angle r l)‖ ≤ F := by
    have hp : psi r (angle r l) = 0 := by
      rw [psi, ← last_column hl (by omega : l < 2*r), neg_add_cancel]
    simpa only [ha, hp, zero_smul, sub_zero] using hn l hl hlr
  let K := q (B τ H (highest r c))
  let φ := fun x => C * (sin x * ‖series r a x‖) + sin x * |psi r x| * K
  have h1 : Continuous (fun x => C * (sin x * ‖series r a x‖)) :=
    continuous_const.mul (continuous_sin.mul (series_cont r a).norm)
  have h2 : Continuous (fun x => sin x * |psi r x| * K) :=
    (continuous_sin.mul (psi_cont r).abs).mul continuous_const
  have hφ (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ π) :
      sin x * q (slope r c x - B τ H (profile r v c x)) ≤ φ x := by
    rw [ha]
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx hx'
    refine (mul_le_mul_of_nonneg_left ((qsub _ _ _).trans
      (add_le_add (h.upper _) le_rfl)) hs).trans ?_
    rw [map_smul_eq_mul, Real.norm_eq_abs]
    unfold φ K
    exact le_of_eq (by ring1)
  have hy := Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ)
  have hm := majorize h r v c φ (h1.add h2) hφ (arccos (cos θ))
    (arccos_nonneg _) (arccos_le_pi _)
  rw [same_profile r v c hy, gain, hy] at hm
  refine hm.trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le (peak_pos _).le)
  unfold φ
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, psi_integral hr]
  have hC := le_trans zero_le_one h.cost
  unfold K
  linarith only [mul_le_mul_of_nonneg_left (forcing_integral hr a hF hb) hC]


/-- An alternating sign certificate on a decreasing grid. Each mean value
step shortens the grid by one and preserves the weak signs, even at zeros. -/
theorem bracketed (n : ℕ) (f : ℕ → ℝ → ℝ) (x : ℕ → ℝ)
    (hd : ∀ i, i < n → ∀ t, HasDerivAt (f i) (f (i+1) t) t)
    (hlo : ∀ j, j ≤ n → -1 ≤ x j) (hx : ∀ j, j ≤ n → x j ≤ 1) (hlt : ∀ j, j < n → x (j+1) < x j)
    (hs : ∀ j, j ≤ n → (-1:ℝ)^j * f 0 (x j) ≤ 0) :
    ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ f n t ≤ 0 := by
  induction n generalizing f x with
  | zero => exact ⟨x 0, hlo 0 le_rfl, hx 0 le_rfl, by simpa using hs 0 le_rfl⟩
  | succ n ih =>
    have hd0 := hd 0 (Nat.succ_pos _)
    have hcont : Continuous (f 0) := continuous_iff_continuousAt.mpr fun t => (hd0 t).continuousAt
    have he (j : ℕ) (hj : j ≤ n) :
        ∃ y ∈ Set.Ioo (x (j+1)) (x j), (-1:ℝ)^j * f 1 y ≤ 0 := by
      have hl := hlt j (by omega)
      obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope (f 0) (f 1) hl hcont.continuousOn
        (fun t _ => hd0 t)
      refine ⟨y, hy, ?_⟩
      rw [hy', ← mul_div_assoc]
      apply div_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr hl.le)
      have hh := hs (j+1) (by omega)
      rw [pow_succ] at hh
      linarith only [hh, hs j (by omega)]
    let y := fun j => if hj : j ≤ n then (he j hj).choose else 0
    have hy (j : ℕ) (hj : j ≤ n) :
        y j ∈ Set.Ioo (x (j+1)) (x j) ∧ (-1:ℝ)^j * f 1 (y j) ≤ 0 := by
      simp only [y, dite_eq_left hj]
      exact (he j hj).choose_spec
    exact ih (fun i => f (i+1)) y (fun i hi => hd (i+1) (by omega))
      (fun j hj => (hlo (j+1) (by omega)).trans (hy j hj).1.1.le)
      (fun j hj => (hy j hj).1.2.le.trans (hx j (by omega)))
      (fun j hj => (hy (j+1) hj).1.2.trans (hy j hj.le).1.1)
      (fun j hj => (hy j hj).2)

/-- Leading coefficient recovery, with the factorial left on the left-hand
side. The mean-value proof avoids a vector-valued divided difference. -/
theorem recover_shift {L : E →ₗ[ℝ] E} (hn : 1 ≤ n) (h : Controlled L C z q)
    (v : E) (c : ℕ → E) (w : ℝ)
    (hw : ∀ j, j ≤ n → q (L (slope (n+1) c (angle (n+1) (j+1))) -
      L (L (flow L (cos (angle (n+1) (j+1))-1) v))) ≤ w) :
    (n.factorial:ℝ) * 2^n * ((↑(n+1 : ℕ) : ℝ) * q (L (highest (n+1) c)) - w) ≤
      peak z * q ((L^(n+2)) v) := by
  obtain ⟨p,hp,hp'⟩ := support q (L (highest (n+1) c))
  let x := fun j => cos (angle (n+1) (j+1))
  have hs (j : ℕ) (hj : j ≤ n) : (-1:ℝ)^j * testFn n L v c p w 0 (x j) ≤ 0 := by
    unfold x
    have hy := grid_sign (r := n+1) (j := j) (by omega)
    rw [Nat.add_sub_cancel] at hy
    rw [test_zero hn, hy, mul_sub, ← mul_assoc _ _ w, ← sq, ← pow_mul,
      mul_comm j 2, pow_mul, neg_one_sq, one_pow, one_mul, sub_nonpos]
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (hp' _).trans (hw j hj)
  obtain ⟨t,hl,ht,he⟩ := bracketed n (testFn n L v c p w) x
    (fun i _ => test_deriv _ _ _ _ _ _ i) (fun _ _ => Real.neg_one_le_cos _)
    (fun _ _ => Real.cos_le_one _)
    (fun j hj => grid_lt (by omega)) hs
  rw [test_top hn, hp, sub_nonpos] at he
  apply he.trans
  apply (le_abs_self _).trans
  apply (hp' _).trans
  apply (h.propagate _ (sub_nonpos.mpr ht) _).trans
  rw [neg_sub]
  exact mul_le_mul_of_nonneg_right (exp_le_peak z hl ht) (apply_nonneg _ _)

private theorem absorb (hr : 4 ≤ n+1) {b d G : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : (n.factorial:ℝ) * 2^n * ((↑(n+1 : ℕ) : ℝ)*b - (8/7*(π*d + 2*b) + d)) ≤ G) :
    π*d + 2*b ≤ 7/6*eta (n+1)*G + 35/4*d := by
  have hr' : (4:ℝ) ≤ ↑(n+1 : ℕ) := by exact_mod_cast hr
  have hfac : 0 < (n.factorial:ℝ) := by positivity
  have he : (↑(n+1 : ℕ) : ℝ) / 4 * eta (n+1) * G =
      G / ((n.factorial:ℝ) * 2^n) := by
    rw [eta, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    field_simp
    ring1
  have h1 : (↑(n+1 : ℕ) : ℝ)*b - (8/7*(π*d + 2*b) + d) ≤
      (↑(n+1 : ℕ) : ℝ)/4 * eta (n+1)*G := by
    rw [he, le_div_iff₀ (by positivity), mul_comm]
    exact h
  have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hd
  have hπ' := mul_le_mul_of_nonneg_left hπ (show (0:ℝ) ≤ ↑(n+1 : ℕ) by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(n+1 : ℕ) by positivity)
  linarith only [h1, mul_nonneg (sub_nonneg.mpr hr') hb, hπ, hπ', hd,
    mul_nonneg (sub_nonneg.mpr hr') hd]

/-- The homogeneous term carries its exact partial growth factor.
The forcing term is unscaled. -/
theorem shifted_defect (hr : 4 ≤ r) (h : Controlled (B τ H) C z q) (v : E) (c : ℕ → E)
    (F : ℝ) (hF : 0 ≤ F) (hn : Nodal r (B τ H) v c F) (θ : ℝ) :
    q (profile r v c θ - flow (B τ H) (cos θ - 1) v) ≤
      gain z θ * (4/3*eta r) * q ((B τ H ^ (r+1)) v) + 10 * C * F := by
  cases r with
  | zero => omega
  | succ n =>
    let L := B τ H
    let b := q (L (highest (n+1) c))
    have hv := controlled_variation (by omega : 1 ≤ n+1) h v c hF hn
    have hk (x : ℝ) := (mul_le_mul_of_nonneg_right (gain_le z x) (peak_pos (-z)).le).trans (peaks h.growth)
    have hc := zero_le_one.trans h.cost
    have hb : 0 ≤ b := apply_nonneg _ _
    have hw (j : ℕ) (hj : j ≤ n) :
        q (L (slope (n+1) c (angle (n+1) (j+1))) -
          L (L (flow L (cos (angle (n+1) (j+1))-1) v))) ≤ 8/7*(π*(C*F)+2*b)+C*F := by
      let x := angle (n+1) (j+1)
      let u := profile (n+1) v c x
      let z := flow L (cos x - 1) v
      let y := slope (n+1) c x
      have he : L y - L (L z) = L (L (u-z)) + L (y-L u) := by
        simp only [map_sub]
        abel
      have hy : q (L (y-L u)) ≤ C*F :=
        (h.contract _).trans ((h.upper _).trans
          (mul_le_mul_of_nonneg_left (hn (j+1) (by omega) (by omega)) (zero_le_one.trans h.cost)))
      have hz : q (L (L (u-z))) ≤ 8/7*(π*(C*F)+2*b) := by
        rw [← mul_assoc π]
        exact (h.contract _).trans ((h.contract _).trans ((hv x).trans
          (mul_le_mul_of_nonneg_right (hk x) (by change 0 ≤ π*C*F + 2*b; positivity))))
      change q (L y - L (L z)) ≤ _
      rw [he]
      exact (map_add_le_add _ _ _).trans (add_le_add hz hy)
    have hh := recover_shift (by omega : 1 ≤ n) h v c _ hw
    refine (hv θ).trans ?_
    rw [mul_assoc π]
    have hg : 0 ≤ gain z θ := (Real.exp_pos _).le
    have hp := (peak_pos (-z)).le
    apply (mul_le_mul_of_nonneg_left (absorb hr hb (mul_nonneg hc hF) hh)
      (mul_nonneg hg hp)).trans
    rw [mul_add]
    apply add_le_add
    · have he := (eta_bound hr).1
      have hu := mul_le_mul_of_nonneg_right (peaks h.growth)
        (mul_nonneg (mul_nonneg hg he) (apply_nonneg q ((B τ H ^ (n+1+1)) v)))
      linarith only [hu]
    · linarith only [mul_le_mul_of_nonneg_right (hk θ) (mul_nonneg hc hF)]

#print axioms peak
#print axioms gain
#print axioms peak_pos
#print axioms exp_le_peak
#print axioms gain_le
#print axioms peaks
#print axioms shifted_flow
#print axioms Controlled
#print axioms majorize
#print axioms controlled_variation
#print axioms bracketed
#print axioms recover_shift
#print axioms absorb
#print axioms shifted_defect

end
end
end FisherKPP.ShiftRobustness
