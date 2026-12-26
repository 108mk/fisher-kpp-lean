module

public import FisherKPP.ChebyshevLocal
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Direct collocation — the local defect used in Theorem 11.2
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.TrialHistory FisherKPP.ChebyshevLocal
open Polynomial.Chebyshev
open scoped RealInnerProductSpace

namespace FisherKPP.DirectDefect
public section
noncomputable section

variable {r i j l n : ℕ}

private theorem Y_zero (θ : ℝ) : Y 0 θ = 1 := by simp [Y, D]

private theorem half_sine (j : ℕ) (θ : ℝ) :
    sin (θ/2) * Y j θ = sin (((j:ℝ) + 1/2) * θ) := by
  induction j with
  | zero => rw [Y_zero, Nat.cast_zero, zero_add, mul_one, one_div, inv_mul_eq_div]
  | succ j ih =>
    have h := Y_step j θ
    rw [Nat.cast_succ] at h ⊢
    have t := Real.sin_sub_sin (((j:ℝ)+1+1/2)*θ) (((j:ℝ)+1/2)*θ)
    rw [show (((j:ℝ)+1+1/2)*θ - (j+1/2)*θ)/2 = θ/2 by ring1,
      show (((j:ℝ)+1+1/2)*θ + (j+1/2)*θ)/2 = (j+1)*θ by ring1] at t
    rw [← sub_add_cancel (Y (j+1) θ) (Y j θ), h, mul_add, ih]
    linarith only [t]


private theorem cos_integral (hj : 0 < j) :
    (∫ θ in (0:ℝ)..π, cos ((j:ℝ)*θ)) = 0 := by
  have h : (j:ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left Real.cos h, integral_cos]
  simp

private theorem Y_cont (i : ℕ) : Continuous (Y i) := by
  unfold Y D
  have h (k : ℤ) : Continuous (fun θ => (U ℝ k).eval (cos θ)) :=
    (continuous_iff_continuousAt.mpr fun x => ((U ℝ k).hasDerivAt x).continuousAt).comp
      continuous_cos
  exact (h _).add (h _)

private theorem Y_integral (i j : ℕ) :
    (∫ θ in (0:ℝ)..π, sin (θ/2)^2 * Y i θ * Y j θ) =
      if i = j then π/2 else 0 := by
  have hterm (θ : ℝ) :
      2 * (sin (θ/2) ^ 2 * Y i θ * Y j θ) =
        cos (((i:ℝ)-j)*θ) - cos ((↑(i+j+1 : ℕ) : ℝ)*θ) := by
    rw [show 2 * (sin (θ/2) ^ 2 * Y i θ * Y j θ) =
        2 * (sin (θ/2) * Y i θ) * (sin (θ/2) * Y j θ) by ring1,
      half_sine, half_sine, Real.two_mul_sin_mul_sin, Nat.cast_succ, Nat.cast_add]
    congr 2 <;> ring1
  have hdiff : (∫ θ in (0:ℝ)..π, cos (((i:ℝ)-j)*θ)) = if i = j then π else 0 := by
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_right h.ne]
      have he : (i:ℝ)-j = -(↑(j-i : ℕ) : ℝ) := by rw [Nat.cast_sub h.le]; ring1
      simp only [he, neg_mul, Real.cos_neg]
      exact cos_integral (by omega)
    · simp [h]
    · rw [ite_eq_right h.ne', ← Nat.cast_sub h.le]
      exact cos_integral (by omega)
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [← intervalIntegral.integral_const_mul]
  simp only [hterm]
  rw [intervalIntegral.integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _), hdiff,
    cos_integral (j := i+j+1) (by omega)]
  split <;> ring1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def series (r : ℕ) (a : ℕ → E) (θ : ℝ) : E :=
  ∑ i ∈ range r, Y i θ • a i

theorem series_cont (r : ℕ) (a : ℕ → E) : Continuous (series r a) :=
  continuous_finsetSum _ fun i _ => (Y_cont i).smul continuous_const

/-- Continuous counterpart of the discrete Parseval identity. -/
theorem energy (r : ℕ) (a : ℕ → E) :
    (∫ θ in (0:ℝ)..π, sin (θ/2)^2 * ‖series r a θ‖^2) =
      π/2 * ∑ i ∈ range r, ‖a i‖^2 := by
  simp only [series, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, mul_sum]
  have hc (i j : ℕ) : Continuous (fun θ => sin (θ/2)^2 *
      (Y i θ * (Y j θ * ⟪a j, a i⟫))) :=
    Continuous.mul (by fun_prop) ((Y_cont i).mul ((Y_cont j).mul continuous_const))
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => hc i j)).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc i j).intervalIntegrable _ _)]
  simp only [← mul_assoc]
  simp_rw [intervalIntegral.integral_mul_const (⟪_, _⟫ : ℝ), Y_integral]
  simp [hi]

private theorem reflect (hr : 0 < r) (hl : l < 2*r) (a : ℕ → E) :
    series r a (angle r l) = series r a (angle r (2*r-l)) := by
  have hr' : (r:ℝ) ≠ 0 := by positivity
  have ht : angle r (2*r-l) = 2*π - angle r l := by
    rw [angle, angle, Nat.cast_sub hl.le, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  simp only [series, Y, D, ht, Real.cos_two_pi_sub]

theorem coeff_bound (hr : 1 ≤ r) (a : ℕ → E) {F : ℝ}
    (ha : ∀ l, 1 ≤ l → l ≤ r → ‖series r a (angle r l)‖ ≤ F) :
    ∑ i ∈ range r, ‖a i‖ ^ 2 ≤ F ^ 2 := by
  have hw := orthogonal (i := 0) (j := 0) (r := r) hr hr
  simp only [Y_zero, mul_one, ite_true] at hw
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hr : (0:ℝ) < r)
  rw [← parseval, ← hw, sum_mul]
  apply sum_le_sum
  intro l hl
  by_cases h : l = 0
  · simp [angle, h]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖series r a (angle r l)‖ ≤ F
  by_cases ht : l ≤ r
  · exact ha l (by omega) ht
  rw [reflect hr (mem_range.mp hl)]
  have := mem_range.mp hl
  exact ha _ (by omega) (by omega)

private theorem cos_half :
    (∫ θ in (0:ℝ)..π, cos (θ/2)^2) = π/2 := by
  have h (θ : ℝ) : cos (θ/2)^2 = (cos θ + 1) * (1/2) := by
    linarith only [show cos θ = 2*cos (θ/2)^2 - 1 by
      simpa only [show 2*(θ/2) = θ by ring1] using Real.cos_two_mul (θ/2)]
  simp only [h]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add
    (continuous_cos.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_cos, intervalIntegral.integral_const]
  simp
  ring1

/-- The interpolated nodal forcing has L¹ norm at most πF in x.
Young's inequality with scale F gives the sharp Cauchy–Schwarz constant. -/
theorem forcing_integral (hr : 1 ≤ r) (a : ℕ → E) {F : ℝ} (hF : 0 ≤ F)
    (ha : ∀ l, 1 ≤ l → l ≤ r → ‖series r a (angle r l)‖ ≤ F) :
    (∫ θ in (0:ℝ)..π, sin θ * ‖series r a θ‖) ≤ π * F := by
  have hb := coeff_bound hr a ha
  rcases hF.eq_or_lt with h | h
  · subst F
    have hz (i : ℕ) (hi : i ∈ range r) : a i = 0 := by
      have hh : ‖a i‖^2 ≤ (0:ℝ)^2 := (single_le_sum
        (f := fun j => ‖a j‖^2) (fun j _ => sq_nonneg _) hi).trans hb
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (a i)])
    have he (θ : ℝ) : series r a θ = 0 := sum_eq_zero fun i hi => by rw [hz i hi, smul_zero]
    simp [he]
  have hc := series_cont r a
  have h1 : Continuous (fun θ => sin (θ/2)^2 * ‖series r a θ‖^2) := by fun_prop
  have h2 : Continuous (fun θ : ℝ => F^2 * cos (θ/2)^2) := by fun_prop
  apply le_of_mul_le_mul_left _ h
  rw [← intervalIntegral.integral_const_mul]
  refine le_trans (intervalIntegral.integral_mono_on Real.pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((h1.add h2).intervalIntegrable _ _) ?_) ?_
  · intro θ _
    have he : sin θ = 2*sin (θ/2)*cos (θ/2) := by simpa only [show 2*(θ/2) = θ by ring1] using Real.sin_two_mul (θ/2)
    simp only [Pi.add_apply]
    rw [he]
    nlinarith only [sq_nonneg (sin (θ/2)*‖series r a θ‖ - F*cos (θ/2))]
  · simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      energy, intervalIntegral.integral_const_mul, cos_half]
    nlinarith only [mul_le_mul_of_nonneg_left hb pi_pos.le]


/-- Angular form of (1+x) U_{r−1}(x). -/
def psi (r : ℕ) (θ : ℝ) : ℝ := cos ((r:ℝ)*θ) + Y (r-1) θ

private theorem psi_cont (r : ℕ) : Continuous (psi r) :=
  (continuous_cos.comp (continuous_const.mul continuous_id)).add (Y_cont _)

theorem psi_sin (hr : 1 ≤ r) (θ : ℝ) :
    sin θ * psi r θ = (1 + cos θ) * sin ((r:ℝ)*θ) := by
  have hd (n : ℤ) : D n θ * sin θ = sin (((n:ℝ)+1)*θ) := U_real_cos _ _
  simp only [psi, Y, mul_comm (sin θ), add_mul, hd, Int.cast_sub, Int.cast_natCast,
    Int.cast_one, Nat.cast_sub hr, Nat.cast_one, sub_add_cancel, sub_mul, one_mul,
    Real.sin_sub]
  ring1

private theorem sin_periods (r : ℕ) :
    (∫ x in (0:ℝ)..(r:ℝ)*π, |sin x|) = r * 2 := by
  have hc := continuous_sin.abs
  induction r with
  | zero => simp
  | succ r ih =>
    have he : (∫ x in (r:ℝ)*π..π + r*π, |sin x|) = 2 := by
      have ht := intervalIntegral.integral_comp_add_right (fun x => |sin x|)
        (a := 0) (b := π) ((r:ℝ)*π)
      rw [zero_add] at ht
      rw [← ht]
      refine Eq.trans (intervalIntegral.integral_congr (g := Real.sin) ?_) ?_
      · intro x hx
        rw [Set.uIcc_of_le pi_pos.le] at hx
        simp [Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]
      · rw [integral_sin]
        norm_num
    rw [Nat.cast_succ, add_mul, one_mul, add_comm ((r:ℝ)*π),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 ((r:ℝ)*π)) (hc.intervalIntegrable _ _), ih, he]
    ring1

theorem psi_integral (hr : 1 ≤ r) :
    (∫ θ in (0:ℝ)..π, sin θ * |psi r θ|) = 2 := by
  have h : (r:ℝ) ≠ 0 := by positivity
  let b := fun θ : ℝ => |sin ((r:ℝ)*θ)|
  have hc : Continuous b := by unfold b; fun_prop
  have ht : (∫ θ in (0:ℝ)..π, b θ) = 2 := by
    have e := intervalIntegral.integral_comp_mul_left (fun x => |sin x|)
      (a := 0) (b := π) h
    rw [mul_zero, sin_periods, smul_eq_mul, inv_mul_cancel_left₀ h] at e
    exact e
  have hz : (∫ θ in (0:ℝ)..π, cos θ * b θ) = 0 := by
    have he := intervalIntegral.integral_comp_sub_left (fun θ => cos θ * b θ)
      (a := 0) (b := π) π
    have hb (θ : ℝ) : b (π - θ) = b θ := by
      simp [b, mul_sub, Real.sin_nat_mul_pi_sub, abs_mul, abs_pow]
    simp only [sub_self, sub_zero, hb, Real.cos_pi_sub, neg_mul,
      intervalIntegral.integral_neg] at he
    linarith
  have he : (∫ θ in (0:ℝ)..π, sin θ * |psi r θ|) =
      ∫ θ in (0:ℝ)..π, b θ + cos θ * b θ := by
    refine intervalIntegral.integral_congr ?_
    intro θ hθ
    rw [Set.uIcc_of_le pi_pos.le] at hθ
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hp : 0 ≤ 1 + cos θ := by linarith [Real.neg_one_le_cos θ]
    change sin θ * |psi r θ| = b θ + cos θ * b θ
    rw [← abs_of_nonneg hs, ← abs_mul, psi_sin hr, abs_mul, abs_of_nonneg hp, add_mul, one_mul]
  have hb : Continuous (fun θ => cos θ * b θ) := continuous_cos.mul hc
  rw [he, intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (hb.intervalIntegrable _ _), ht, hz, add_zero]

/-- True T_r coefficient, undoing the imported scaling. -/
def highest (r : ℕ) (c : ℕ → E) : E := (dyadic r)⁻¹ • c r

private theorem column (hj : j < r) (θ : ℝ) :
    ∑ i ∈ range r, Y i θ * yEntry r (j+1) i =
      cos (↑(j+1 : ℕ) * θ) - (if j+1 = r then psi r θ else 0) := by
  by_cases h : j+1 = r
  · have ht : r-1 ∈ range r := mem_range.mpr (by omega)
    simp only [yEntry, mul_neg, mul_ite, mul_one, mul_zero, sum_neg_distrib,
      sum_ite_eq', ite_eq_left ht, psi, h, ite_true]
    ring1
  · have h1 : j+1 ∈ range r := mem_range.mpr (by omega)
    have h2 : j ∈ range r := mem_range.mpr hj
    simp only [yEntry, ite_eq_right h, Nat.add_sub_cancel, ← mul_div_assoc, mul_sub,
      mul_ite, mul_one, mul_zero, ← sum_div, sum_sub_distrib, sum_ite_eq', ite_eq_left h1, ite_eq_left h2]
    rw [Y_step]
    ring1

theorem corrected_profile (hr : 1 ≤ r) (v : E) (c : ℕ → E) (θ : ℝ) :
    series r (chebM r v c) θ = profile r v c θ - psi r θ • highest r c := by
  have hz : 0 ∈ range r := mem_range.mpr (by omega)
  have he (i : ℕ) (hi : i ∈ range r) :
      Y i θ • chebM r v c i = (if i = 0 then Y i θ • v else 0) +
        ∑ j ∈ range r, (Y i θ * ((yEntry r (j+1) i - (if i = 0 then 1 else 0)) /
          dyadic (j+1))) • c (j+1) := by
    rw [chebM, ite_eq_left (mem_range.mp hi), smul_add, Finset.smul_sum]
    simp only [smul_ite, smul_zero, smul_smul]
  unfold series
  rw [sum_congr rfl he, sum_add_distrib, sum_ite_eq', ite_eq_left hz, Y_zero, one_smul,
    sum_comm, profile, add_sub_assoc]
  congr 1
  have ht : psi r θ • highest r c =
      ∑ j ∈ range r, ((if j+1 = r then psi r θ else 0) / dyadic (j+1)) • c (j+1) := by
    rw [sum_eq_single_of_mem (r-1) (mem_range.mpr (by omega))]
    · rw [Nat.sub_add_cancel hr, ite_eq_left rfl, highest, smul_smul, div_eq_mul_inv]
    · intro j _ hj
      simp [show j+1 ≠ r by omega]
  rw [ht, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  rw [← sum_smul, ← sub_smul]
  congr 1
  simp only [← mul_div_assoc, ← sum_div, mul_sub, sum_sub_distrib, mul_ite, mul_one,
    mul_zero, sum_ite_eq', ite_eq_left hz, Y_zero, column (mem_range.mp hj)]
  ring1

omit [InnerProductSpace ℝ E] in
/-- The bidiagonal shift is inverted by backward substitution. -/
theorem invert_shift (r : ℕ) (d : ℕ → E) :
    ∃ a : ℕ → E, a r = 0 ∧ ∀ j, j < r → d (j+1) = shift a (j+1) := by
  let p : ℕ → E := Nat.rec 0 (fun n y => d (r-n) - y)
  let a := fun i => p (r-i)
  have hb : a r = 0 := by simp [a, p]
  refine ⟨a, hb, ?_⟩
  intro j hj
  have ha : a j = d (j+1) - a (j+1) := by
    change p (r-j) = d (j+1) - p (r-(j+1))
    rw [show r-j = r-(j+1)+1 by omega]
    change d (r-(r-(j+1))) - _ = _
    rw [show r-(r-(j+1)) = j+1 by omega]
  rw [shift, Nat.add_sub_cancel, ha, sub_add_cancel]

theorem expand_D (r : ℕ) (d : ℕ → E) :
    ∃ a : ℕ → E, ∀ θ, ∑ j ∈ range r, D j θ • d (j+1) = series r a θ := by
  obtain ⟨a,hb,hd⟩ := invert_shift r d
  refine ⟨a, fun θ => ?_⟩
  unfold series
  rw [← shift_formula a hb]
  apply sum_congr rfl
  intro j hj
  rw [hd j (mem_range.mp hj)]

variable {τ C F : ℝ} {H : E →ₗ[ℝ] E}

theorem residual_expansion (hr : 1 ≤ r) (τ : ℝ) (H : E →ₗ[ℝ] E) (v : E) (c : ℕ → E) :
    ∃ a : ℕ → E, ∀ θ, slope r c θ - B τ H (profile r v c θ) =
      series r a θ - psi r θ • B τ H (highest r c) := by
  obtain ⟨a,ha⟩ := expand_D r (residual r τ H v c)
  have hp : chebM r v c r = 0 := by simp [chebM]
  refine ⟨a, fun θ => ?_⟩
  rw [ChebyshevLocal.slope]
  simp only [row_eq r τ H v c, smul_add, sum_add_distrib, ← map_smul, ← map_sum]
  rw [shift_formula _ hp, ha]
  change B τ H (series r (chebM r v c) θ) + _ - _ = _
  rw [corrected_profile hr, map_sub]
  abel


/-- Angular derivative of the anchored trial polynomial. -/
theorem profile_deriv (r : ℕ) (v : E) (c : ℕ → E) (x : ℝ) :
    HasDerivAt (profile r v c) ((-sin x) • slope r c x) x := by
  have ht (j : ℕ) : HasDerivAt
      (fun t => ((cos (↑(j+1 : ℕ) * t)-1) / dyadic (j+1)) • c (j+1))
      ((-sin x) • (D j x • delta c (j+1))) x := by
    have he : D j x * sin x = sin (↑(j+1 : ℕ)*x) := by
      simp [D]
    have hh := (((Real.hasDerivAt_cos _).comp x
      ((hasDerivAt_id' x).const_mul (↑(j+1 : ℕ) : ℝ))).sub_const 1).div_const (dyadic (j+1))
    convert hh.smul_const (c (j+1)) using 1 <;> try rfl
    simp only [delta, smul_smul, ← he]
    congr 1
    ring1
  unfold ChebyshevLocal.slope
  rw [Finset.smul_sum]
  exact (HasDerivAt.fun_sum (u := range r) (fun j _ => ht j)).const_add v

variable [FiniteDimensional ℝ E]

/-- Exact propagation over a signed displacement in x. -/
@[expose] def flow (L : E →ₗ[ℝ] E) (s : ℝ) : E →L[ℝ] E :=
  NormedSpace.exp (s • L.toContinuousLinearMap)

/-- The manuscript's admissibility conditions. q is definite by lower. -/
structure Admissible (L : E →ₗ[ℝ] E) (C : ℝ) (q : Seminorm ℝ E) : Prop where
  cost : 1 ≤ C
  lower : ∀ z, ‖z‖ ≤ q z
  upper : ∀ z, q z ≤ C * ‖z‖
  contract : ∀ z, q (L z) ≤ q z
  propagate : ∀ s, s ≤ 0 → ∀ z, q (flow L s z) ≤ q z

variable {q : Seminorm ℝ E}

private theorem support (q : Seminorm ℝ E) (z : E) :
    ∃ p : E →L[ℝ] ℝ, p z = q z ∧ ∀ y, |p y| ≤ q y := by
  by_cases h : z = 0
  · exact ⟨0, by simp [h], fun y => by simp⟩
  let S := Submodule.span ℝ ({z} : Set E)
  let d := LinearEquiv.coord ℝ E z h
  let f : Module.Dual ℝ S := q z • d.toLinearMap
  have hf (x : S) : f x ≤ q (x : E) := by
    have hx : d x • z = (x : E) := LinearEquiv.coord_apply_smul ℝ E z h x
    change q z * d x ≤ _
    rw [← hx, map_smul_eq_mul, Real.norm_eq_abs, mul_comm (q z)]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg _ _)
  obtain ⟨g,hg,hl⟩ := Module.Dual.exists_extension_of_le_seminorm_real S f hf
  refine ⟨g.toContinuousLinearMap, ?_, hl⟩
  let x : S := ⟨z, Submodule.mem_span_singleton_self z⟩
  change g (x : E) = _
  rw [hg x]
  change q z * d x = _
  rw [show d x = 1 from LinearEquiv.coord_self ℝ E z h, mul_one]

private theorem flow_zero (L : E →ₗ[ℝ] E) (z : E) : flow L 0 z = z := by
  simp [flow]

private theorem flow_deriv (L : E →ₗ[ℝ] E) (t : ℝ) :
    HasDerivAt (flow L) (flow L t * L.toContinuousLinearMap) t := by
  let := FiniteDimensional.completeSpace ℝ E
  exact hasDerivAt_exp_smul_const L.toContinuousLinearMap t

private theorem flow_comm (L : E →ₗ[ℝ] E) (t : ℝ) (z : E) :
    L (flow L t z) = flow L t (L z) := by
  let := FiniteDimensional.completeSpace ℝ E
  have h : HasDerivAt (flow L) (L.toContinuousLinearMap * flow L t) t :=
    hasDerivAt_exp_smul_const' L.toContinuousLinearMap t
  exact congrArg (fun A : E →L[ℝ] E => A z) (h.unique (flow_deriv L t))

private theorem transported_deriv (L : E →ₗ[ℝ] E) (r : ℕ) (v : E) (c : ℕ → E)
    (p : E →L[ℝ] ℝ) (y x : ℝ) :
    HasDerivAt (fun t => p (flow L (cos y - cos t) (profile r v c t)))
      (p (flow L (cos y - cos x) ((-sin x) •
        (slope r c x - L (profile r v c x))))) x := by
  have he := ((flow_deriv L _).scomp x ((Real.hasDerivAt_cos x).const_sub (cos y))).clm_apply
    (profile_deriv r v c x)
  apply p.hasFDerivAt.comp_hasDerivAt x
  convert he using 1 <;> try rfl
  change flow L (cos y - cos x) _ = (- -sin x) • flow L (cos y - cos x)
    (L (profile r v c x)) + flow L (cos y - cos x) ((-sin x) • slope r c x)
  rw [map_smul, map_sub, map_smul, neg_neg, smul_sub, neg_smul, neg_smul]
  abel


omit [FiniteDimensional ℝ E] in
private theorem same_profile (r : ℕ) (v : E) (c : ℕ → E) {x y : ℝ} (h : cos x = cos y) :
    profile r v c x = profile r v c y := by
  have he (j : ℕ) : cos ((j:ℝ)*x) = cos ((j:ℝ)*y) := by
    simpa only [T_real_cos, Int.cast_natCast] using
      congrArg (fun z => (T ℝ j).eval z) h
  simp only [profile, he]

def Nodal (r : ℕ) (L : E →ₗ[ℝ] E) (v : E) (c : ℕ → E) (F : ℝ) : Prop :=
  ∀ l, 1 ≤ l → l ≤ r →
    ‖slope r c (angle r l) - L (profile r v c (angle r l))‖ ≤ F

omit [FiniteDimensional ℝ E] in
private theorem qsub (q : Seminorm ℝ E) (x y : E) : q (x-y) ≤ q x + q y := by
  simpa only [sub_eq_add_neg, map_neg_eq_map] using map_add_le_add q x (-y)

/-- Variation of constants for an arbitrary majorant of the angular residual. -/
private theorem majorize {L : E →ₗ[ℝ] E} (h : Admissible L C q)
    (r : ℕ) (v : E) (c : ℕ → E) (φ : ℝ → ℝ) (hc : Continuous φ)
    (hφ : ∀ x, 0 ≤ x → x ≤ π → sin x * q (slope r c x - L (profile r v c x)) ≤ φ x)
    (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ π) :
    q (profile r v c y - flow L (cos y - 1) v) ≤ ∫ x in (0:ℝ)..π, φ x := by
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
  apply le_add_of_le_of_nonneg
  · refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hy hcg.continuousOn
      (fun x _ => (hd x).hasDerivWithinAt) hc.integrableOn_Icc ?_
    intro x hx
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (hx.2.le.trans hy')
    have ht := sub_nonpos.mpr (Real.cos_le_cos_of_nonneg_of_le_pi hx.1.le hy' hx.2.le)
    apply le_trans (le_abs_self (d x))
    apply le_trans (hp' _)
    apply le_trans (h.propagate _ ht _)
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs]
    exact hφ x hx.1.le (hx.2.le.trans hy')
  · apply intervalIntegral.integral_nonneg hy'
    intro x hx
    exact (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hy.trans hx.1) hx.2)
      (apply_nonneg _ _)).trans (hφ x (hy.trans hx.1) hx.2)

theorem variation (hr : 1 ≤ r) (h : Admissible (B τ H) C q) (v : E) (c : ℕ → E)
    (hF : 0 ≤ F) (hn : Nodal r (B τ H) v c F) (θ : ℝ) :
    q (profile r v c θ - flow (B τ H) (cos θ - 1) v) ≤
      π*C*F + 2*q (B τ H (highest r c)) := by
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
  rw [same_profile r v c hy, hy] at hm
  refine hm.trans ?_
  unfold φ
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, psi_integral hr]
  have hC := le_trans zero_le_one h.cost
  unfold K
  linarith only [mul_le_mul_of_nonneg_left (forcing_integral hr a hF hb) hC]


/-- An alternating sign certificate on a decreasing grid. Each mean value
step shortens the grid by one and preserves the weak signs, even at zeros. -/
theorem alternating (n : ℕ) (f : ℕ → ℝ → ℝ) (x : ℕ → ℝ)
    (hd : ∀ i, i < n → ∀ t, HasDerivAt (f i) (f (i+1) t) t)
    (hx : ∀ j, j ≤ n → x j ≤ 1) (hlt : ∀ j, j < n → x (j+1) < x j)
    (hs : ∀ j, j ≤ n → (-1:ℝ)^j * f 0 (x j) ≤ 0) :
    ∃ t ≤ (1:ℝ), f n t ≤ 0 := by
  induction n generalizing f x with
  | zero => exact ⟨x 0, hx 0 le_rfl, by simpa using hs 0 le_rfl⟩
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
      (fun j hj => (hy j hj).1.2.le.trans (hx j (by omega)))
      (fun j hj => (hy (j+1) hj).1.2.trans (hy j hj.le).1.1)
      (fun j hj => (hy j hj).2)

private theorem grid_lt (hj : j+1 < r) :
    cos (angle r (j+2)) < cos (angle r (j+1)) := by
  have hr : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  apply Real.cos_lt_cos_of_nonneg_of_le_pi
  · unfold angle
    positivity
  · rw [angle, div_le_iff₀ hr, mul_comm π]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j+2 ≤ r by omega)) pi_pos.le
  · apply div_lt_div_of_pos_right _ hr
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (show j+1 < j+2 by omega)) pi_pos

private theorem grid_sign (hj : j < r) :
    Y (r-1) (angle r (j+1)) = (-1:ℝ)^j := by
  have hr : (r:ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < r) : (0:ℝ) < r).ne'
  have he := last_column (r := r) (l := j+1) (by omega) (by omega)
  rw [angle, mul_div_cancel₀ _ hr, Real.cos_nat_mul_pi, pow_succ, mul_neg_one,
    neg_inj] at he
  exact he

private def basis (i j : ℕ) (x : ℝ) :=
  ((Polynomial.derivative^[i]) (U ℝ j)).eval x

private theorem basis_deriv (i j : ℕ) (x : ℝ) :
    HasDerivAt (basis i j) (basis (i+1) j x) x := by
  unfold basis
  rw [Function.iterate_succ_apply']
  exact Polynomial.hasDerivAt _ _

private theorem basis_low (hj : j < n) (x : ℝ) : basis n j x = 0 := by
  unfold basis
  rw [Polynomial.iterate_derivative_eq_zero (by simpa using hj), Polynomial.eval_zero]

private theorem basis_top (n : ℕ) (x : ℝ) :
    basis n n x = (n.factorial:ℝ) * 2^n := by
  have hd := Polynomial.natDegree_iterate_derivative (U ℝ n) n
  rw [natDegree_U_natCast, Nat.sub_self] at hd
  have hc : (U ℝ n).coeff n = 2^n := by
    simpa only [natDegree_U_natCast, leadingCoeff_U_natCast] using (Polynomial.coeff_natDegree (p := U ℝ n))
  unfold basis
  rw [Polynomial.eq_C_of_natDegree_le_zero hd, Polynomial.eval_C,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, hc, nsmul_eq_mul]

private theorem exp_deriv (L : E →ₗ[ℝ] E) (v : E) (p : E →L[ℝ] ℝ) (i : ℕ) (x : ℝ) :
    HasDerivAt (fun t => p (flow L (t-1) ((L^(i+2)) v)))
      (p (flow L (x-1) ((L^(i+1+2)) v))) x := by
  have he := ((flow_deriv L _).scomp x ((hasDerivAt_id' x).sub_const 1)).clm_apply
    (hasDerivAt_const x ((L^(i+2)) v))
  rw [show i+1+2 = i+2+1 by omega, pow_succ' L (i+2)]
  apply p.hasFDerivAt.comp_hasDerivAt x
  simp only [one_smul, map_zero, add_zero] at he
  exact he


/-- Scalar projection of B U′ minus B² applied to the exact solution, with
a fourth-kind polynomial subtracted to enforce alternating signs.
Index i denotes the number of derivatives already taken in x. -/
private def testFn (n : ℕ) (L : E →ₗ[ℝ] E) (v : E) (c : ℕ → E)
    (p : E →L[ℝ] ℝ) (w : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ range (n+1), basis i j x * p (L (delta c (j+1)))) -
    p (flow L (x-1) ((L^(i+2)) v)) - (basis i n x + basis i (n-1) x)*w

private theorem test_deriv (n : ℕ) (L : E →ₗ[ℝ] E) (v : E) (c : ℕ → E)
    (p : E →L[ℝ] ℝ) (w : ℝ) (i : ℕ) (x : ℝ) :
    HasDerivAt (testFn n L v c p w i) (testFn n L v c p w (i+1) x) x := by
  exact ((HasDerivAt.fun_sum (u := range (n+1))
    (fun j _ => (basis_deriv i j x).mul_const (p (L (delta c (j+1)))))).sub
      (exp_deriv L v p i x)).sub
        (((basis_deriv i n x).add (basis_deriv i (n-1) x)).mul_const w)

private theorem test_zero (hn : 1 ≤ n) (L : E →ₗ[ℝ] E) (v : E) (c : ℕ → E)
    (p : E →L[ℝ] ℝ) (w θ : ℝ) :
    testFn n L v c p w 0 (cos θ) =
      p (L (slope (n+1) c θ) - L (L (flow L (cos θ-1) v))) - Y n θ*w := by
  have he : (L^2) v = L (L v) := by rw [pow_two]; rfl
  simp only [testFn, basis, Function.iterate_zero_apply, zero_add, he,
    flow_comm, ChebyshevLocal.slope, map_sum, map_smul, smul_eq_mul, map_sub,
    Y, D, Nat.cast_sub hn, Nat.cast_one]

private theorem test_top (hn : 1 ≤ n) (L : E →ₗ[ℝ] E) (v : E) (c : ℕ → E)
    (p : E →L[ℝ] ℝ) (w x : ℝ) :
    testFn n L v c p w n x =
      (n.factorial:ℝ) * 2^n * ((↑(n+1 : ℕ) : ℝ) * p (L (highest (n+1) c)) - w) -
      p (flow L (x-1) ((L^(n+2)) v)) := by
  have hz : (∑ j ∈ range n, basis n j x * p (L (delta c (j+1)))) = 0 :=
    sum_eq_zero fun j hj => by rw [basis_low (mem_range.mp hj), zero_mul]
  have he : delta c (n+1) = (↑(n+1 : ℕ) : ℝ) • highest (n+1) c := by
    rw [delta, highest, smul_smul, div_eq_mul_inv]
  rw [testFn, sum_range_succ, hz, basis_top, basis_low (show n-1 < n by omega),
    he, map_smul, map_smul, smul_eq_mul]
  ring1

/-- Leading coefficient recovery, with the factorial left on the left-hand
side. The mean-value proof avoids a vector-valued divided difference. -/
theorem recover {L : E →ₗ[ℝ] E} (hn : 1 ≤ n) (h : Admissible L C q)
    (v : E) (c : ℕ → E) (w : ℝ)
    (hw : ∀ j, j ≤ n → q (L (slope (n+1) c (angle (n+1) (j+1))) -
      L (L (flow L (cos (angle (n+1) (j+1))-1) v))) ≤ w) :
    (n.factorial:ℝ) * 2^n * ((↑(n+1 : ℕ) : ℝ) * q (L (highest (n+1) c)) - w) ≤
      q ((L^(n+2)) v) := by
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
  obtain ⟨t,ht,he⟩ := alternating n (testFn n L v c p w) x
    (fun i _ => test_deriv _ _ _ _ _ _ i) (fun _ _ => Real.cos_le_one _)
    (fun j hj => grid_lt (by omega)) hs
  rw [test_top hn, hp, sub_nonpos] at he
  exact he.trans ((le_abs_self _).trans ((hp' _).trans
    (h.propagate _ (sub_nonpos.mpr ht) _)))


private theorem absorb (hr : 4 ≤ n+1) {b d G : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : (n.factorial:ℝ) * 2^n * ((↑(n+1 : ℕ) : ℝ)*b - (π*d + 2*b + d)) ≤ G) :
    π*d + 2*b ≤ eta (n+1)*G + (2*π+1)*d := by
  have hr' : (4:ℝ) ≤ ↑(n+1 : ℕ) := by exact_mod_cast hr
  have hfac : 0 < (n.factorial:ℝ) := by positivity
  have he : (↑(n+1 : ℕ) : ℝ) / 4 * eta (n+1) * G =
      G / ((n.factorial:ℝ) * 2^n) := by
    rw [eta, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    field_simp
    ring1
  have h1 : (↑(n+1 : ℕ) : ℝ)*b - (π*d + 2*b + d) ≤
      (↑(n+1 : ℕ) : ℝ)/4 * eta (n+1)*G := by
    rw [he, le_div_iff₀ (by positivity), mul_comm]
    exact h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(n+1 : ℕ) by positivity)
  linarith only [h1, mul_nonneg (sub_nonneg.mpr hr') hb,
    mul_nonneg (sub_nonneg.mpr hr') (mul_nonneg (add_nonneg pi_pos.le zero_le_one) hd)]

/-- Direct collocation local defect for the actual operator exponential.
F can be any uniform upper bound for the Euclidean nodal residuals. -/
theorem local_defect (hr : 4 ≤ r) (h : Admissible (B τ H) C q) (v : E) (c : ℕ → E)
    (F : ℝ) (hF : 0 ≤ F) (hn : Nodal r (B τ H) v c F) (θ : ℝ) :
    q (profile r v c θ - flow (B τ H) (cos θ - 1) v) ≤
      eta r * q ((B τ H ^ (r+1)) v) + (2*π+1) * C * F := by
  cases r with
  | zero => omega
  | succ n =>
    let L := B τ H
    let b := q (L (highest (n+1) c))
    have hv := variation (by omega : 1 ≤ n+1) h v c hF hn
    have hw (j : ℕ) (hj : j ≤ n) :
        q (L (slope (n+1) c (angle (n+1) (j+1))) -
          L (L (flow L (cos (angle (n+1) (j+1))-1) v))) ≤ π*(C*F)+2*b+C*F := by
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
      have hz : q (L (L (u-z))) ≤ π*(C*F)+2*b := by
        rw [← mul_assoc]
        exact (h.contract _).trans ((h.contract _).trans (hv x))
      change q (L y - L (L z)) ≤ _
      rw [he]
      exact (map_add_le_add _ _ _).trans (add_le_add hz hy)
    have hh := recover (by omega : 1 ≤ n) h v c _ hw
    refine (hv θ).trans ?_
    rw [mul_assoc π, mul_assoc (2*π+1)]
    exact absorb hr (apply_nonneg _ _) (mul_nonneg (zero_le_one.trans h.cost) hF) hh

/-- Homogeneous derivative equations. -/
theorem zero_forcing (hr : 4 ≤ r) (h : Admissible (B τ H) C q) (v : E) (c : ℕ → E)
    (hn : ∀ l, 1 ≤ l → l ≤ r → slope r c (angle r l) = B τ H (profile r v c (angle r l)))
    (θ : ℝ) :
    q (profile r v c θ - flow (B τ H) (cos θ - 1) v) ≤ eta r * q ((B τ H ^ (r+1)) v) := by
  have hw : Nodal r (B τ H) v c 0 := by
    intro l hl hlr
    simp [hn l hl hlr]
  simpa only [mul_zero, add_zero] using local_defect hr h v c 0 le_rfl hw θ

/-- The exact transfer in ChebyshevLocal coordinates. -/
@[expose] def transfer (L : E →ₗ[ℝ] E) (θ : ℝ) : E →ₗ[ℝ] E :=
  (flow L (cos θ-1)).toLinearMap

/-- Fill the existing interface, keeping its separate smoothing input explicit. -/
def toAnalysis (hr : 4 ≤ r) (h : Admissible (B τ H) C q)
    (small : ∀ z, ‖B τ H z‖ ≤ ‖z‖)
    (smoothing : ∀ (n : ℕ), 2 ≤ n → ∀ v,
      q ((B τ H ^ 4) ((transfer (B τ H) π ^ n) v)) ≤ (Real.sqrt 24 / (2 * n) ^ 2) * q v) :
    Analysis r τ C H where
  degree := hr
  cost := h.cost
  q := q
  lower := h.lower
  upper := h.upper
  triangle := map_add_le_add q
  small := small
  contract := h.contract
  R := transfer (B τ H)
  exact_le θ := h.propagate _ (sub_nonpos.mpr (Real.cos_le_one θ))
  defect := local_defect hr h
  smoothing := smoothing


/-- Start value and the r direct (unintegrated) equations. The coordinate
at i : Fin r corresponds to derivative node i.val+1. -/
@[expose] def directRows (r : ℕ) (L : E →ₗ[ℝ] E) : Coords r E →ₗ[ℝ] Coords r E where
  toFun x := (x.1, fun i =>
    slope r (readCoeffs r E x) (angle r (i.val+1)) -
      L (profile r x.1 (readCoeffs r E x) (angle r (i.val+1))))
  map_add' x y := by
    refine Prod.ext rfl ?_
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, ChebyshevLocal.slope,
      delta, profile, smul_add, sum_add_distrib]
    abel
  map_smul' t x := by
    refine Prod.ext rfl ?_
    funext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, map_smul,
      ChebyshevLocal.slope, delta, profile, smul_sub, map_add, map_sum, smul_add,
      Finset.smul_sum, smul_comm t]

omit [FiniteDimensional ℝ E] in
private theorem slope_unique (hr : 1 ≤ r) (c : ℕ → E)
    (hs : ∀ l, 1 ≤ l → l ≤ r → slope r c (angle r l) = 0) :
    ∀ j, j < r → c (j+1) = 0 := by
  obtain ⟨a,hb,ha⟩ := invert_shift r (delta c)
  have he (θ : ℝ) : series r a θ = slope r c θ := by
    rw [series, ← shift_formula _ hb, ChebyshevLocal.slope]
    exact sum_congr rfl fun j hj => by rw [ha j (mem_range.mp hj)]
  have hn := coeff_bound hr a (F := 0) fun l hl hlr => by rw [he, hs l hl hlr, norm_zero]
  have hz (j : ℕ) (hj : j ≤ r) : a j = 0 := by
    rcases hj.eq_or_lt with h | h
    · exact h.symm ▸ hb
    have hh : ‖a j‖^2 ≤ (0:ℝ)^2 :=
      (single_le_sum (f := fun i => ‖a i‖^2) (fun i _ => sq_nonneg _)
        (mem_range.mpr h)).trans hn
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (a j)])
  intro j hj
  have h := ha j hj
  rw [shift, Nat.add_sub_cancel, hz _ hj.le, hz _ hj, zero_add, delta] at h
  have hp : 0 < dyadic (j+1) := pow_pos (by norm_num : (0:ℝ) < 2) _
  exact (smul_eq_zero.mp h).resolve_left (by positivity)

theorem direct_injective (hr : 4 ≤ r) (h : Admissible (B τ H) C q) :
    Function.Injective (directRows r (B τ H)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hv : x.1 = 0 := congrArg Prod.fst hx
  let c := readCoeffs r E x
  have hn (l : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r) :
      slope r c (angle r l) = B τ H (profile r x.1 c (angle r l)) := by
    apply sub_eq_zero.mp
    cases l with
    | zero => omega
    | succ i => exact congrArg (fun y : Coords r E => y.2 ⟨i,hlr⟩) hx
  have he (θ : ℝ) : profile r x.1 c θ = 0 := by
    have hw := (h.lower _).trans (zero_forcing hr h x.1 c hn θ)
    rw [hv, map_zero, sub_zero, map_zero, map_zero, mul_zero] at hw
    rw [hv]
    exact norm_le_zero_iff.mp hw
  have hz := slope_unique (by omega : 1 ≤ r) c fun l hl hlr => by
    rw [hn l hl hlr, he, map_zero]
  refine Prod.ext hv ?_
  funext i
  simpa [c, readCoeffs] using hz i.val i.isLt

/-- Unique anchored Chebyshev coordinates for every start and nodal forcing. -/
theorem unique_solution (hr : 4 ≤ r) (h : Admissible (B τ H) C q) (v : E) (f : Fin r → E) :
    ∃! x : Coords r E, directRows r (B τ H) x = (v,f) := by
  let e := LinearEquiv.ofInjectiveEndo (directRows r (B τ H)) (direct_injective hr h)
  refine ⟨e.symm (v,f), e.apply_symm_apply (v,f), ?_⟩
  intro y hy
  exact e.injective (hy.trans (e.apply_symm_apply (v,f)).symm)

/-- The maximum of the Euclidean norms of the given r residuals. -/
def maxForce (hr : 4 ≤ r) (f : Fin r → E) : ℝ :=
  univ.sup' ⟨⟨0, by omega⟩, mem_univ _⟩ (fun i => ‖f i‖)

/-- eq:local-defect in the manuscript's time variable s = 1 − x. -/
theorem uniform_defect (hr : 4 ≤ r) (h : Admissible (B τ H) C q) (v : E) (f : Fin r → E)
    (x : Coords r E) (hx : directRows r (B τ H) x = (v,f)) :
    sSup ((fun s => q (profile r v (readCoeffs r E x) (arccos (1-s)) -
      flow (B τ H) (-s) v)) '' Set.Icc (0:ℝ) 2) ≤
        eta r * q ((B τ H ^ (r+1)) v) + (2*π+1)*C*maxForce hr f := by
  have hv : x.1 = v := congrArg Prod.fst hx
  have hm (i : Fin r) : ‖f i‖ ≤ maxForce hr f := le_sup' (fun j => ‖f j‖) (mem_univ i)
  have hp := (norm_nonneg _).trans (hm ⟨0,by omega⟩)
  have hn : Nodal r (B τ H) v (readCoeffs r E x) (maxForce hr f) := by
    intro l hl hlr
    cases l with
    | zero => omega
    | succ i =>
      have he : slope r (readCoeffs r E x) (angle r (i+1)) -
          B τ H (profile r x.1 (readCoeffs r E x) (angle r (i+1))) = f ⟨i,hlr⟩ :=
        congrArg (fun y : Coords r E => y.2 ⟨i,hlr⟩) hx
      rw [hv] at he
      rw [he]
      exact hm _
  apply csSup_le ((Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 2)).image _)
  rintro _ ⟨s,⟨h0,h2⟩,rfl⟩
  have he := local_defect hr h v _ _ hp hn (arccos (1-s))
  rw [Real.cos_arccos (by linarith) (by linarith), show 1-s-1 = -s by ring1] at he
  exact he

#print axioms Y_zero
#print axioms half_sine
#print axioms cos_integral
#print axioms Y_cont
#print axioms Y_integral
#print axioms series
#print axioms series_cont
#print axioms energy
#print axioms reflect
#print axioms coeff_bound
#print axioms cos_half
#print axioms forcing_integral
#print axioms psi
#print axioms psi_cont
#print axioms psi_sin
#print axioms sin_periods
#print axioms psi_integral
#print axioms highest
#print axioms column
#print axioms corrected_profile
#print axioms invert_shift
#print axioms expand_D
#print axioms residual_expansion
#print axioms profile_deriv
#print axioms flow
#print axioms Admissible
#print axioms support
#print axioms flow_zero
#print axioms flow_deriv
#print axioms flow_comm
#print axioms transported_deriv
#print axioms same_profile
#print axioms Nodal
#print axioms qsub
#print axioms majorize
#print axioms variation
#print axioms alternating
#print axioms grid_lt
#print axioms grid_sign
#print axioms basis
#print axioms basis_deriv
#print axioms basis_low
#print axioms basis_top
#print axioms exp_deriv
#print axioms testFn
#print axioms test_deriv
#print axioms test_zero
#print axioms test_top
#print axioms recover
#print axioms absorb
#print axioms local_defect
#print axioms zero_forcing
#print axioms transfer
#print axioms toAnalysis
#print axioms directRows
#print axioms slope_unique
#print axioms direct_injective
#print axioms unique_solution
#print axioms maxForce
#print axioms uniform_defect

end
end
end FisherKPP.DirectDefect
