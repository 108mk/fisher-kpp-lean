module

public import FisherKPP.StageSystems
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Fisher–KPP — local integrated Chebyshev estimates for Theorem 11.2
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.TrialHistory FisherKPP.Stages
open Polynomial.Chebyshev
open scoped RealInnerProductSpace

namespace FisherKPP.ChebyshevLocal
public section

variable {r i j l : ℕ}

/-- The derivative nodes use labels 1 through r. -/
@[expose] noncomputable def angle (r l : ℕ) : ℝ := l * π / r

/-- Second-kind polynomial evaluated at x = cos θ, with U₋₁ = 0. -/
@[expose] noncomputable def D (n : ℤ) (θ : ℝ) : ℝ := (U ℝ n).eval (cos θ)

/-- Fourth-kind polynomial. This definition works at both endpoints. -/
@[expose] noncomputable def Y (j : ℕ) (θ : ℝ) : ℝ := D j θ + D ((j : ℤ) - 1) θ

theorem derivative_basis (j : ℕ) (θ : ℝ) :
    (Polynomial.derivative (T ℝ ((j : ℤ) + 1))).eval (cos θ) =
      (↑(j+1 : ℕ) : ℝ) * D j θ := by
  rw [T_derivative_eq_U, Polynomial.eval_mul, add_sub_cancel_right]
  simp [D]

private theorem Y_zero (θ : ℝ) : Y 0 θ = 1 := by simp [Y, D]

theorem Y_step (j : ℕ) (θ : ℝ) :
    Y (j+1) θ - Y j θ = 2 * cos (↑(j+1 : ℕ) * θ) := by
  have e := congrArg (fun p : Polynomial ℝ => p.eval (cos θ))
    (two_mul_T_eq_U_sub_U ℝ ((j:ℤ)-1))
  rw [show (j:ℤ)-1+2 = j+1 by omega] at e
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, T_real_cos, Int.cast_add,
    Int.cast_natCast, Int.cast_one, Polynomial.eval_sub] at e
  simp only [Y, D, Nat.cast_succ, add_sub_cancel_right]
  linarith only [e]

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

private theorem sine_pos {l : ℕ} (hl : 0 < l) (hlt : l < 2*r) :
    0 < sin (angle r l / 2) := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold angle
    positivity
  · have h : (l:ℝ) < 2 * (r:ℝ) := by exact_mod_cast hlt
    rw [angle, div_lt_iff₀ (by norm_num : (0:ℝ) < 2), div_lt_iff₀ hr]
    exact (mul_lt_mul_of_pos_right h Real.pi_pos).trans_eq (by ring1)

/-- The exceptional last column is minus Y_{r−1} at each nonzero grid label. -/
theorem last_column (hl : 0 < l) (hlt : l < 2*r) :
    -Y (r-1) (angle r l) = cos ((r:ℝ) * angle r l) := by
  have hr : 1 ≤ r := by omega
  have hn : (r:ℝ) ≠ 0 := (Nat.cast_pos.mpr hr : (0:ℝ) < r).ne'
  have he : (r:ℝ) * angle r l = l * π := by rw [angle, mul_div_cancel₀ _ hn]
  apply mul_left_cancel₀ (sine_pos hl hlt).ne'
  rw [mul_neg, half_sine, Nat.cast_sub hr, Nat.cast_one,
    show ((r:ℝ)-1+1/2) * angle r l = r * angle r l - angle r l / 2 by ring1,
    he, Real.sin_sub, Real.sin_nat_mul_pi]
  ring1

private theorem cosine_grid (hj : 0 < j) (hjr : j < 2*r) :
    ∑ l ∈ range (2*r), cos ((j:ℝ) * angle r l) = 0 := by
  have hr : (r:ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < r) : (0:ℝ) < r).ne'
  have h := Real.sin_mul_sum_cos (2*r) (angle r j) 0
  have he : (↑(2*r : ℕ) : ℝ) * angle r j / 2 = j * π := by
    rw [angle, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rw [he, Real.sin_nat_mul_pi, zero_mul] at h
  have hz := (mul_eq_zero.mp h).resolve_left (sine_pos hj hjr).ne'
  apply Eq.trans _ hz
  apply sum_congr rfl
  intro l _
  rw [add_zero, angle, angle]
  congr 1
  ring1

/-- Discrete fourth-kind orthogonality on the doubled grid. -/
theorem orthogonal (hi : i < r) (hj : j < r) :
    ∑ l ∈ range (2*r), sin (angle r l / 2) ^ 2 * Y i (angle r l) * Y j (angle r l) =
      if i = j then (r : ℝ) else 0 := by
  have hterm (θ : ℝ) :
      2 * (sin (θ/2) ^ 2 * Y i θ * Y j θ) =
        cos (((i:ℝ)-j)*θ) - cos ((↑(i+j+1 : ℕ) : ℝ)*θ) := by
    rw [show 2 * (sin (θ/2) ^ 2 * Y i θ * Y j θ) =
        2 * (sin (θ/2) * Y i θ) * (sin (θ/2) * Y j θ) by ring1,
      half_sine, half_sine, Real.two_mul_sin_mul_sin, Nat.cast_succ, Nat.cast_add]
    congr 2 <;> ring1
  have hdiff : ∑ l ∈ range (2*r), cos (((i:ℝ)-j)*angle r l) =
      if i = j then (↑(2*r : ℕ) : ℝ) else 0 := by
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_right h.ne]
      have he : (i:ℝ)-j = -(↑(j-i : ℕ) : ℝ) := by rw [Nat.cast_sub h.le]; ring1
      simp only [he, neg_mul, Real.cos_neg]
      exact cosine_grid (by omega) (by omega)
    · simp [h]
    · rw [ite_eq_right h.ne', ← Nat.cast_sub h.le]
      exact cosine_grid (by omega) (by omega)
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [mul_sum]
  simp only [hterm, sum_sub_distrib, hdiff, cosine_grid (r := r) (j := i+j+1) (by omega) (by omega)]
  by_cases h : i = j <;> simp [h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Parseval for vector-valued data, using the real inner product. -/
theorem parseval (r : ℕ) (a : ℕ → E) :
    ∑ l ∈ range (2*r), sin (angle r l / 2) ^ 2 *
      ‖∑ i ∈ range r, Y i (angle r l) • a i‖ ^ 2 =
      (r:ℝ) * ∑ i ∈ range r, ‖a i‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  have ht (j : ℕ) (hj : j ∈ range r) :
      ∑ l ∈ range (2*r), sin (angle r l/2) ^ 2 *
        (Y i (angle r l) * (Y j (angle r l) * ⟪a j, a i⟫)) =
        (if i = j then (r:ℝ) else 0) * ⟪a j, a i⟫ := by
    simp only [← mul_assoc]
    rw [← sum_mul, orthogonal (mem_range.mp hi) (mem_range.mp hj)]
  rw [sum_congr rfl ht]
  simp [hi]

/-- Anchored interpolant on one physical interval. -/
@[expose] noncomputable def profile (r : ℕ) (v : E) (c : ℕ → E) (θ : ℝ) : E :=
  v + ∑ j ∈ range r,
    ((cos (↑(j+1 : ℕ) * θ) - 1) / dyadic (j+1)) • c (j+1)

theorem profile_start (r : ℕ) (v : E) (c : ℕ → E) : profile r v c 0 = v := by
  simp [profile]

theorem profile_end (r : ℕ) (v : E) (c : ℕ → E) :
    profile r v c π = endpoint .chebyshev r v c := by
  simp only [profile, endpoint, Real.cos_nat_mul_pi]

private theorem column (hj : j < r) (hl : 0 < l) (hlt : l < 2*r) :
    ∑ i ∈ range r, Y i (angle r l) * yEntry r (j+1) i =
      cos (↑(j+1 : ℕ) * angle r l) := by
  by_cases h : j+1 = r
  · have ht : r-1 ∈ range r := mem_range.mpr (by omega)
    simp only [yEntry, ite_eq_left h, mul_neg, mul_ite, mul_one, mul_zero, sum_neg_distrib,
      sum_ite_eq', ite_eq_left ht]
    rw [last_column hl hlt, h]
  · have h1 : j+1 ∈ range r := mem_range.mpr (by omega)
    have h2 : j ∈ range r := mem_range.mpr hj
    simp only [yEntry, ite_eq_right h, Nat.add_sub_cancel, ← mul_div_assoc, mul_sub,
      mul_ite, mul_one, mul_zero, ← sum_div, sum_sub_distrib, sum_ite_eq', ite_eq_left h1, ite_eq_left h2]
    rw [Y_step]
    ring1

theorem interpolate (v : E) (c : ℕ → E) (hl : 0 < l) (hlt : l < 2*r) :
    ∑ i ∈ range r, Y i (angle r l) • chebM r v c i = profile r v c (angle r l) := by
  have hz : 0 ∈ range r := mem_range.mpr (by omega)
  let θ := angle r l
  have he (i : ℕ) (hi : i ∈ range r) :
      Y i θ • chebM r v c i = (if i = 0 then Y i θ • v else 0) +
        ∑ j ∈ range r, (Y i θ * ((yEntry r (j+1) i - (if i = 0 then 1 else 0)) /
          dyadic (j+1))) • c (j+1) := by
    rw [chebM, ite_eq_left (mem_range.mp hi), smul_add, Finset.smul_sum]
    simp only [smul_ite, smul_zero, smul_smul]
  rw [sum_congr rfl he, sum_add_distrib, sum_ite_eq', ite_eq_left hz, Y_zero, one_smul,
    sum_comm, profile]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [← sum_smul]
  congr 1
  simp only [← mul_div_assoc, ← sum_div, mul_sub, sum_sub_distrib, mul_ite, mul_one,
    mul_zero, sum_ite_eq', ite_eq_left hz, Y_zero, θ, column (mem_range.mp hj) hl hlt]

/-- The weighted identity cmp:iso in doubled-grid form. -/
theorem interpolation_energy (r : ℕ) (v : E) (c : ℕ → E) :
    (r:ℝ) * (∑ i ∈ range r, ‖chebM r v c i‖ ^ 2) =
      ∑ l ∈ range (2*r), sin (angle r l/2) ^ 2 * ‖profile r v c (angle r l)‖ ^ 2 := by
  rw [← parseval]
  apply sum_congr rfl
  intro l hl
  by_cases h : l = 0
  · simp [h, angle]
  · rw [interpolate v c (Nat.pos_of_ne_zero h) (mem_range.mp hl)]

/-- No degree factor is lost in passing from function values to Y coordinates. -/
theorem M_bound (hr : 1 ≤ r) (v : E) (c : ℕ → E) {A : ℝ}
    (ha : ∀ θ, ‖profile r v c θ‖ ≤ A) :
    ∑ i ∈ range r, ‖chebM r v c i‖ ^ 2 ≤ A ^ 2 := by
  have h0 : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hw := orthogonal (i := 0) (j := 0) (r := r) hr hr
  simp only [Y_zero, mul_one, ite_true] at hw
  apply le_of_mul_le_mul_left _ h0
  rw [interpolation_energy]
  calc
    _ ≤ ∑ l ∈ range (2*r), sin (angle r l/2) ^ 2 * A ^ 2 :=
      sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (ha _) 2) (sq_nonneg _)
    _ = _ := by rw [← sum_mul, hw]

variable {τ C : ℝ} {H : E →ₗ[ℝ] E}

/-- The matrix in the derivative equations. -/
@[expose] noncomputable def B (τ : ℝ) (H : E →ₗ[ℝ] E) : E →ₗ[ℝ] E := (-τ/2) • H

@[expose] noncomputable def delta (c : ℕ → E) (j : ℕ) : E :=
  ((j:ℝ) / dyadic j) • c j

@[expose] noncomputable def shift (b : ℕ → E) (j : ℕ) : E := b (j-1) + b j

/-- The derivative in the second-kind basis, valid also at x = −1. -/
@[expose] noncomputable def slope (r : ℕ) (c : ℕ → E) (θ : ℝ) : E :=
  ∑ j ∈ range r, D j θ • delta c (j+1)

theorem slope_formula (r : ℕ) (c : ℕ → E) (θ : ℝ) :
    slope r c θ = ∑ j ∈ range r,
      ((Polynomial.derivative (T ℝ ((j:ℤ)+1))).eval (cos θ) / dyadic (j+1)) • c (j+1) := by
  apply sum_congr rfl
  intro j _
  rw [derivative_basis, delta, smul_smul, ← mul_div_assoc, mul_comm (D _ _)]

/-- Conversion after applying S. The last padded coordinate and U₋₁ vanish. -/
theorem shift_formula (b : ℕ → E) (hb : b r = 0) (θ : ℝ) :
    ∑ i ∈ range r, D i θ • shift b (i+1) = ∑ i ∈ range r, Y i θ • b i := by
  let g := fun i : ℕ => D ((i:ℤ)-1) θ • b i
  have ht : ∑ i ∈ range r, D i θ • b (i+1) = ∑ i ∈ range r, g i := by
    have he := sum_range_succ' g r
    rw [sum_range_succ, show g r = 0 by simp [g, hb], show g 0 = 0 by simp [g, D],
      add_zero, add_zero] at he
    simpa [g] using he.symm
  simp only [shift, Nat.add_sub_cancel, smul_add, Y, add_smul, sum_add_distrib, ht]
  rfl

/-- f in cmp:cs, using the imported auxiliary equations. -/
@[expose] noncomputable def residual (r : ℕ) (τ : ℝ) (H : E →ₗ[ℝ] E)
    (v : E) (c : ℕ → E) : ℕ → E := auxRow .chebyshev r τ H v c

theorem row_eq (r : ℕ) (τ : ℝ) (H : E →ₗ[ℝ] E) (v : E) (c : ℕ → E) (j : ℕ) :
    delta c j = B τ H (shift (chebM r v c) j) + residual r τ H v c j := by
  change delta c j = _ + (delta c j - B τ H (shift (chebM r v c) j))
  rw [add_sub_cancel]

theorem nodal_identity (τ : ℝ) (H : E →ₗ[ℝ] E) (v : E) (c : ℕ → E)
    (hl : 1 ≤ l) (hlr : l ≤ r) :
    slope r c (angle r l) = B τ H (profile r v c (angle r l)) +
      ∑ i ∈ range r, D i (angle r l) • residual r τ H v c (i+1) := by
  have hp : chebM r v c r = 0 := by simp [chebM]
  rw [slope]
  simp only [row_eq r τ H v c, smul_add, sum_add_distrib, ← map_smul, ← map_sum]
  rw [shift_formula _ hp, interpolate v c hl (by omega : l < 2*r)]

omit [InnerProductSpace ℝ E] in
private theorem aux_triangle (r : ℕ) (a b : ℕ → E) :
    auxSize r (fun j => a j + b j) ≤ auxSize r a + auxSize r b := by
  let z := fun (f : ℕ → E) => (WithLp.toLp 2 (fun i : Fin r => f (i.val+1)) :
    PiLp 2 (fun _ : Fin r => E))
  have h (f : ℕ → E) : auxSize r f = ‖z f‖ := by
    rw [auxSize, ← Fin.sum_univ_eq_sum_range, ← Real.sqrt_sq (norm_nonneg (z f)),
      PiLp.norm_sq_eq_of_L2]
  rw [h, h, h]
  exact norm_add_le (z a) (z b)

omit [InnerProductSpace ℝ E] in
private theorem aux_mono {a b : ℕ → E} (h : ∀ j < r, ‖a (j+1)‖ ≤ ‖b (j+1)‖) :
    auxSize r a ≤ auxSize r b :=
  Real.sqrt_le_sqrt (sum_le_sum fun i hi =>
    pow_le_pow_left₀ (norm_nonneg _) (h i (mem_range.mp hi)) 2)

private theorem diag_ge (i : ℕ) : 1 ≤ (↑(i+1 : ℕ) : ℝ) / dyadic (i+1) := by
  have ht : 0 < dyadic (i+1) := pow_pos (by norm_num : (0:ℝ) < 2) _
  apply (one_le_div ht).mpr
  unfold dyadic
  exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero i)

private theorem aux_delta (r : ℕ) (c : ℕ → E) : auxSize r c ≤ auxSize r (delta c) := by
  apply aux_mono
  intro i _
  have hi := diag_ge i
  rw [delta, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hi)]
  exact le_mul_of_one_le_left (norm_nonneg _) hi

omit [InnerProductSpace ℝ E] in
theorem shift_bound (b : ℕ → E) (hb : b r = 0) :
    auxSize r (shift b) ≤ 2 * Real.sqrt (∑ i ∈ range r, ‖b i‖ ^ 2) := by
  let a := fun j => b (j-1)
  have ha : auxSize r a = Real.sqrt (∑ i ∈ range r, ‖b i‖ ^ 2) := by
    simp [auxSize, a]
  have h : auxSize r b ≤ Real.sqrt (∑ i ∈ range r, ‖b i‖ ^ 2) := by
    apply Real.sqrt_le_sqrt
    have he := sum_range_succ' (fun i => ‖b i‖ ^ 2) r
    rw [sum_range_succ, hb, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at he
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq he.symm
  rw [two_mul]
  exact (aux_triangle r a b).trans (add_le_add ha.le h)

/-- The coefficient estimate just before cmp:cstack. -/
theorem coefficients (hr : 1 ≤ r) (hB : ∀ z, ‖B τ H z‖ ≤ ‖z‖)
    (v : E) (c : ℕ → E) {A : ℝ} (ha : ∀ θ, ‖profile r v c θ‖ ≤ A) :
    auxSize r c ≤ 2 * A + auxSize r (residual r τ H v c) := by
  have hm := M_bound hr v c ha
  have ha0 := (norm_nonneg _).trans (ha 0)
  have ht := shift_bound (chebM r v c) (by simp [chebM] : chebM r v c r = 0)
  have hs : auxSize r (shift (chebM r v c)) ≤ 2 * A :=
    ht.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨ha0, hm⟩) (by norm_num))
  apply (aux_delta r c).trans
  rw [show delta c = fun j => B τ H (shift (chebM r v c) j) + residual r τ H v c j
    from funext (row_eq r τ H v c)]
  apply (aux_triangle _ _ _).trans
  exact add_le_add ((aux_mono (b := shift (chebM r v c)) (fun j _ => hB _)).trans hs) le_rfl

/-! Lift the auxiliary residual to G. A finite telescoping estimate on
reciprocal squares suffices for the constant 3 in cmp:local. -/

@[expose] noncomputable def correction (f : ℕ → E) (j : ℕ) : E :=
  (dyadic j / j) • f j

private theorem dyadic_pos (i : ℕ) : 0 < dyadic i := pow_pos (by norm_num : (0:ℝ) < 2) _

private theorem inv_sq_sum (r : ℕ) :
    ∑ i ∈ range r, ((↑(i+1 : ℕ) : ℝ)⁻¹) ^ 2 ≤ 2 := by
  have h (n : ℕ) : (∑ i ∈ range (n+1), ((↑(i+1 : ℕ) : ℝ)⁻¹) ^ 2) +
      (↑(n+1 : ℕ) : ℝ)⁻¹ ≤ 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, add_assoc]
      apply le_trans _ ih
      apply add_le_add le_rfl
      have hn : (0:ℝ) < ↑(n+1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      rw [Nat.cast_succ (n+1)]
      let x := (↑(n+1 : ℕ) : ℝ)
      have hx : 0 < x := hn
      have hy : 0 < x+1 := by positivity
      calc
        ((x+1)⁻¹) ^ 2 + (x+1)⁻¹ ≤ x⁻¹ * (x+1)⁻¹ + (x+1)⁻¹ := by
          rw [sq]
          exact add_le_add (mul_le_mul_of_nonneg_right
            ((inv_le_inv₀ hy hx).mpr (le_add_of_nonneg_right zero_le_one)) (inv_pos.mpr hy).le) le_rfl
        _ = x⁻¹ := by field_simp; ring1
  cases r with
  | zero => simp
  | succ n => exact (le_add_of_nonneg_right (by positivity)).trans (h n)

private theorem correction_delta (f : ℕ → E) (j : ℕ) :
    delta (correction f) (j+1) = f (j+1) := by
  have h : (0:ℝ) < ↑(j+1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hd := dyadic_pos (j+1)
  rw [delta, correction, smul_smul, div_mul_div_cancel₀ hd.ne', div_self h.ne', one_smul]

theorem correction_formula (r : ℕ) (f : ℕ → E) (θ : ℝ) :
    profile r 0 (correction f) θ =
      ∑ j ∈ range r, ((cos (↑(j+1 : ℕ) * θ) - 1) / ↑(j+1 : ℕ)) • f (j+1) := by
  rw [profile, zero_add]
  apply sum_congr rfl
  intro j _
  rw [correction, smul_smul, div_mul_div_cancel₀ (dyadic_pos (j+1)).ne']

theorem correction_bound (r : ℕ) (f : ℕ → E) (θ : ℝ) :
    ‖profile r 0 (correction f) θ‖ ≤ 3 * auxSize r f := by
  rw [correction_formula]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ range r, 2 * ((↑(j+1 : ℕ) : ℝ)⁻¹ * ‖f (j+1)‖) := by
      apply sum_le_sum
      intro j _
      have hj : (0:ℝ) < ↑(j+1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hj, div_eq_mul_inv, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr hj).le
      exact (abs_sub _ _).trans ((add_le_add (Real.abs_cos_le_one (↑(j+1 : ℕ) * θ))
        (le_refl |(1:ℝ)|)).trans (by norm_num))
    _ ≤ 3 * auxSize r f := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt
        (range r) (fun i => (↑(i+1 : ℕ) : ℝ)⁻¹) (fun i => ‖f (i+1)‖)) (by norm_num : (0:ℝ) ≤ 2)).trans
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have h : Real.sqrt 2 ≤ (3:ℝ)/2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      exact (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (inv_sq_sum r)).trans h)
        (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

theorem split_profile (r : ℕ) (v : E) (c g : ℕ → E) (θ : ℝ) :
    profile r v c θ = profile r v (c-g) θ + profile r 0 g θ := by
  simp only [profile, Pi.sub_apply, smul_sub, sum_sub_distrib, zero_add,
    add_assoc, sub_add_cancel]

/-- At each derivative node W = U − G has nodal defect B G. -/
theorem corrected_defect (τ : ℝ) (H : E →ₗ[ℝ] E) (v : E) (c : ℕ → E)
    (hl : 1 ≤ l) (hlr : l ≤ r) :
    let g := correction (residual r τ H v c)
    slope r (c-g) (angle r l) - B τ H (profile r v (c-g) (angle r l)) =
      B τ H (profile r 0 g (angle r l)) := by
  let f := residual r τ H v c
  let g := correction f
  let θ := angle r l
  have hs : slope r (c-g) θ = slope r c θ - ∑ i ∈ range r, D i θ • f (i+1) := by
    have h (i : ℕ) : delta (c-g) (i+1) = delta c (i+1) - f (i+1) := by
      rw [← correction_delta f i]
      simp only [delta, g, Pi.sub_apply, smul_sub]
    simp only [slope, h, smul_sub, sum_sub_distrib]
  change slope r (c-g) θ - B τ H (profile r v (c-g) θ) = B τ H (profile r 0 g θ)
  rw [hs]
  unfold θ f
  rw [nodal_identity τ H v c hl hlr, add_sub_cancel_right,
    split_profile r v c g, map_add, add_sub_cancel_left]

/-- ηᵣ from the local-defect lemma. -/
@[expose] noncomputable def eta (r : ℕ) : ℝ :=
  8 / (2 ^ r * (r.factorial : ℝ))

theorem eta_bound (hr : 4 ≤ r) : 0 ≤ eta r ∧ eta r ≤ 1 / 48 := by
  have hfac : (24:ℝ) ≤ r.factorial := by
    exact_mod_cast (show 24 ≤ r.factorial from Nat.factorial_le hr)
  have hp : (16:ℝ) ≤ 2 ^ r := by
    exact (show (16:ℝ) ≤ 2 ^ 4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hr)
  have hd := mul_le_mul hp hfac (by norm_num) (by positivity)
  unfold eta
  refine ⟨by positivity, ?_⟩
  exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8)
    (by norm_num : (0:ℝ) < 16*24) hd).trans (by norm_num)

/-- Earlier analytic inputs. q is the dagger norm and R θ represents the exact
transfer E_{1−cos θ}. Only the inequalities used here are required. The direct
local-defect bound concerns derivatives at the nodes, before integration.
The smoothing input is the order-four estimate at s = 2n, n ≥ 2.
There is no hypothesis on any integrated solve, stack, or numerical power. -/
structure Analysis (r : ℕ) (τ C : ℝ) (H : E →ₗ[ℝ] E) where
  degree : 4 ≤ r
  cost : 1 ≤ C
  q : E → ℝ
  lower : ∀ z, ‖z‖ ≤ q z
  upper : ∀ z, q z ≤ C * ‖z‖
  triangle : ∀ x y, q (x+y) ≤ q x + q y
  small : ∀ z, ‖B τ H z‖ ≤ ‖z‖
  contract : ∀ z, q (B τ H z) ≤ q z
  R : ℝ → E →ₗ[ℝ] E
  exact_le : ∀ θ z, q (R θ z) ≤ q z
  defect : ∀ (v : E) (c : ℕ → E) (F : ℝ), 0 ≤ F →
    (∀ l, 1 ≤ l → l ≤ r → ‖slope r c (angle r l) - B τ H (profile r v c (angle r l))‖ ≤ F) →
    ∀ θ, q (profile r v c θ - R θ v) ≤ eta r * q ((B τ H ^ (r+1)) v) + (2*π+1) * C * F
  smoothing : ∀ (n : ℕ), 2 ≤ n → ∀ v,
    q ((B τ H ^ 4) ((R π ^ n) v)) ≤ (Real.sqrt 24 / (2 * n) ^ 2) * q v

variable (a : Analysis r τ C H)

private theorem qnn (z : E) : 0 ≤ a.q z := (norm_nonneg z).trans (a.lower z)

private theorem q_zero : a.q 0 = 0 := by
  apply le_antisymm _ (qnn a _)
  simpa using a.upper 0

private theorem q_add_error (x y : E) : a.q x ≤ a.q (x-y) + a.q y := by
  simpa only [sub_add_cancel] using a.triangle (x-y) y

private theorem power_contract (L : E →ₗ[ℝ] E) (hL : ∀ z, a.q (L z) ≤ a.q z)
    (n : ℕ) (v : E) : a.q ((L ^ n) v) ≤ a.q v := by
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (hL _).trans ih

/-- cmp:local, valid for arbitrary simultaneous residuals throughout the interval. -/
theorem local_bound (v : E) (c : ℕ → E) (θ : ℝ) :
    a.q (profile r v c θ) ≤ (120/113) * a.q v +
      3 * (2*π+2) * C * auxSize r (residual r τ H v c) := by
  let f := residual r τ H v c
  let g := correction f
  let b := auxSize r f
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hc := zero_le_one.trans a.cost
  have hg (t : ℝ) : ‖profile r 0 g t‖ ≤ 3*b := correction_bound r f t
  have hw (l : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r) :
      ‖slope r (c-g) (angle r l) - B τ H (profile r v (c-g) (angle r l))‖ ≤ 3*b := by
    have h := corrected_defect τ H v c hl hlr
    change slope r (c-g) (angle r l) - B τ H (profile r v (c-g) (angle r l)) =
      B τ H (profile r 0 g (angle r l)) at h
    rw [h]
    exact (a.small _).trans (hg _)
  have hd := a.defect v (c-g) (3*b) (by positivity) hw θ
  have hη := mul_le_mul (eta_bound a.degree).2
    (power_contract a _ a.contract (r+1) v) (qnn a _) (by norm_num)
  have hG := (a.upper _).trans (mul_le_mul_of_nonneg_left (hg θ) hc)
  rw [split_profile r v c g θ]
  apply (a.triangle _ _).trans
  apply (add_le_add ((q_add_error a _ (a.R θ v)).trans
    (add_le_add hd (a.exact_le θ v))) hG).trans
  change _ ≤ 120/113 * a.q v + 3 * (2*π+2) * C * b
  linarith only [hη, qnn a v]

theorem source_estimate (v : E) (c : ℕ → E) :
    SourceEstimate .chebyshev r τ C H a.q v c := by
  refine ⟨120/113 * a.q v + 3*(2*π+2)*C*auxSize r (residual r τ H v c), ?_, le_rfl, ?_⟩
  · rw [← profile_end]
    exact local_bound a v c π
  · exact coefficients (le_trans (by decide : 1 ≤ 4) a.degree) a.small v c
      (fun θ => (a.lower _).trans (local_bound a v c θ))

/-! Existence and uniqueness from the a priori estimate on the actual finite rows. -/

abbrev Coords (r : ℕ) (E : Type*) := E × (Fin r → E)

@[expose] def readCoeffs (r : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Coords r E →ₗ[ℝ] (ℕ → E) where
  toFun x j := if h : j-1 < r then x.2 ⟨j-1,h⟩ else 0
  map_add' x y := by funext j; by_cases h : j-1 < r <;> simp [h]
  map_smul' t x := by funext j; by_cases h : j-1 < r <;> simp [h]

private theorem read_val (x : Coords r E) (i : Fin r) :
    readCoeffs r E x (i.val+1) = x.2 i := by simp [readCoeffs]

private theorem M_add (r : ℕ) (x y : E) (c d : ℕ → E) (j : ℕ) :
    chebM r (x+y) (c+d) j = chebM r x c j + chebM r y d j := by
  by_cases hj : j < r
  · simp only [chebM, ite_eq_left hj, Pi.add_apply, smul_add, sum_add_distrib]
    by_cases h : j = 0 <;> simp [h, add_add_add_comm]
  · simp [chebM, hj]

private theorem M_smul (r : ℕ) (t : ℝ) (v : E) (c : ℕ → E) (j : ℕ) :
    chebM r (t • v) (t • c) j = t • chebM r v c j := by
  by_cases hj : j < r
  · simp only [chebM, ite_eq_left hj, Pi.smul_apply, smul_add, Finset.smul_sum,
      smul_ite, smul_zero, smul_comm t]
  · simp [chebM, hj]

/-- The square matrix of the local start and integrated auxiliary rows. -/
@[expose] noncomputable def system (r : ℕ) (τ : ℝ) (H : E →ₗ[ℝ] E) :
    Coords r E →ₗ[ℝ] Coords r E where
  toFun x := (x.1, fun i => residual r τ H x.1 (readCoeffs r E x) (i.val+1))
  map_add' x y := by
    apply Prod.ext
    · rfl
    funext i
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, residual, auxRow,
      M_add, smul_add]
    rw [add_add_add_comm, add_sub_add_comm]
  map_smul' t x := by
    apply Prod.ext
    · rfl
    funext i
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, Pi.smul_apply,
      residual, auxRow, M_smul, ← smul_add, smul_sub, smul_comm t]

omit [InnerProductSpace ℝ E] in
private theorem aux_zero {f : ℕ → E} (h : ∀ j, 1 ≤ j → j ≤ r → f j = 0) :
    auxSize r f = 0 := by
  have hz : ∑ j ∈ range r, ‖f (j+1)‖ ^ 2 = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [h _ (Nat.succ_pos i) (mem_range.mp hi), norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [auxSize, hz, Real.sqrt_zero]

omit [InnerProductSpace ℝ E] in
private theorem aux_component (c : ℕ → E) (i : Fin r) : ‖c (i.val+1)‖ ≤ auxSize r c := by
  apply Real.le_sqrt_of_sq_le
  exact single_le_sum (f := fun j => ‖c (j+1)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (mem_range.mpr i.isLt)

include a in
theorem system_injective : Function.Injective (system r τ H) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hv : x.1 = 0 := congrArg Prod.fst hx
  let c := readCoeffs r E x
  have hf : auxSize r (residual r τ H x.1 c) = 0 := by
    apply aux_zero
    intro j hj hju
    cases j with
    | zero => omega
    | succ i =>
      exact congrArg (fun y : Coords r E => y.2 ⟨i,hju⟩) hx
  have he (θ : ℝ) : ‖profile r x.1 c θ‖ ≤ 0 := by
    have h := (a.lower _).trans (local_bound a x.1 c θ)
    rw [hf, mul_zero, add_zero] at h
    have hz : a.q x.1 = 0 := by rw [hv, q_zero a]
    rwa [hz, mul_zero] at h
  have hc := coefficients (by have := a.degree; omega) a.small x.1 c he
  rw [hf, mul_zero, add_zero] at hc
  refine Prod.ext hv ?_
  funext i
  have hi := (aux_component c i).trans hc
  exact (read_val x i).symm.trans (norm_le_zero_iff.mp hi)

variable [FiniteDimensional ℝ E]

/-- A genuine inverse for every right hand side, without a solvability premise. -/
@[expose] noncomputable def solve (a : Analysis r τ C H) : Coords r E ≃ₗ[ℝ] Coords r E :=
  (LinearEquiv.ofInjectiveEndo (system r τ H) (system_injective a)).symm

theorem solve_rows (y : Coords r E) : system r τ H (solve a y) = y :=
  (LinearEquiv.ofInjectiveEndo _ (system_injective a)).apply_symm_apply y

/-- Auxiliary coefficients for the homogeneous right hand side (v,0). -/
@[expose] noncomputable def homogeneous (a : Analysis r τ C H) : E →ₗ[ℝ] (ℕ → E) :=
  (readCoeffs r E).comp ((solve a).toLinearMap.comp (LinearMap.inl ℝ E (Fin r → E)))

theorem homogeneous_rows (v : E) (j : ℕ) (hj : 1 ≤ j) (hjr : j ≤ r) :
    residual r τ H v (homogeneous a v) j = 0 := by
  let x := solve a (v,0)
  have hx : system r τ H x = (v,0) := solve_rows a _
  have hv : x.1 = v := congrArg Prod.fst hx
  change residual r τ H v (readCoeffs r E x) j = 0
  rw [← hv]
  cases j with
  | zero => omega
  | succ i => exact congrArg (fun y : Coords r E => y.2 ⟨i,hjr⟩) hx

/-- Pₛ, with s = 1 − cos θ. The endpoint map is transfer a π. -/
@[expose] noncomputable def transfer (a : Analysis r τ C H) (θ : ℝ) : E →ₗ[ℝ] E where
  toFun v := profile r v (homogeneous a v) θ
  map_add' x y := by simp [profile, smul_add, sum_add_distrib, add_add_add_comm]
  map_smul' t v := by
    simp only [profile, map_smul, Pi.smul_apply, RingHom.id_apply, smul_add, Finset.smul_sum,
      smul_comm t]

theorem homogeneous_defect (v : E) (θ : ℝ) :
    a.q (transfer a θ v - a.R θ v) ≤ eta r * a.q ((B τ H ^ r) v) := by
  have hn (l : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r) :
      ‖slope r (homogeneous a v) (angle r l) - B τ H (profile r v (homogeneous a v)
        (angle r l))‖ ≤ 0 := by
    rw [nodal_identity τ H v _ hl hlr, add_sub_cancel_left]
    have hsum : ∑ i ∈ range r,
        D i (angle r l) • residual r τ H v (homogeneous a v) (i+1) = 0 :=
      sum_eq_zero fun i hi => by
        rw [homogeneous_rows a v _ (Nat.succ_pos _) (mem_range.mp hi), smul_zero]
    rw [hsum, norm_zero]
  apply (a.defect v _ 0 le_rfl hn θ).trans
  rw [mul_zero, add_zero, pow_succ', mul_apply_eq_comp]
  exact mul_le_mul_of_nonneg_left (a.contract _) (eta_bound a.degree).1

/-! Finite Poisson smoothing budget. For n ≥ 4 use the tail majorant
(49/40)·2/(2n−1). Only finite sums occur in the proof. -/

private noncomputable def reserve (n : ℕ) : ℝ :=
  if n = 0 then 14/5
  else if n = 1 then 9/5
  else if n = 2 then 4/5
  else if n = 3 then 49/100
  else (49/40) * (2 / (2*n-1))

private theorem reserve_nn (n : ℕ) : 0 ≤ reserve n := by
  have h (hn : 4 ≤ n) : (0:ℝ) < 2*n-1 := by
    have ht : (4:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold reserve
  split_ifs
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have hp := h (by omega)
    positivity

private theorem reserve_drop (n : ℕ) (hn : 2 ≤ n) :
    Real.sqrt 24 / (2 * n) ^ 2 ≤ reserve n - reserve (n+1) := by
  have hs : Real.sqrt 24 ≤ 49/10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  apply (div_le_div_of_nonneg_right hs (sq_nonneg _)).trans
  by_cases h2 : n = 2
  · subst n; norm_num [reserve]
  by_cases h3 : n = 3
  · subst n; norm_num [reserve]
  have h4 : 4 ≤ n := by omega
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast h4
  have ht (k : ℕ) (hk : 4 ≤ k) : reserve k = (49/40) * (2 / (2*k-1)) := by
    unfold reserve
    split_ifs <;> first | rfl | omega
  rw [ht n h4, ht (n+1) (by omega), Nat.cast_succ,
    show (2:ℝ)*(n+1)-1 = 2*n+1 by ring1]
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 0 < 2*(n:ℝ)-1 := by linarith
  field_simp
  nlinarith

omit [FiniteDimensional ℝ E] in
private theorem smooth_step (n : ℕ) (v : E) :
    a.q ((B τ H ^ r) ((a.R π ^ n) v)) ≤ (reserve n - reserve (n+1)) * a.q v := by
  by_cases hn : n < 2
  · have h1 : reserve n - reserve (n+1) = 1 := by
      rcases (show n = 0 ∨ n = 1 by omega) with h | h <;> rw [h] <;> norm_num [reserve]
    rw [h1, one_mul]
    exact (power_contract a _ a.contract _ _).trans (power_contract a _ (a.exact_le π) n v)
  · have he : B τ H ^ r = B τ H ^ (r-4) * B τ H ^ 4 := by
      rw [← pow_add, Nat.sub_add_cancel a.degree]
    rw [he, mul_apply_eq_comp]
    apply (power_contract a _ a.contract _ _).trans
    exact (a.smoothing n (le_of_not_gt hn) v).trans
      (mul_le_mul_of_nonneg_right (reserve_drop n (le_of_not_gt hn)) (qnn a v))

omit [FiniteDimensional ℝ E] in
theorem smooth_sum (n : ℕ) (v : E) :
    ∑ i ∈ range n, a.q ((B τ H ^ r) ((a.R π ^ i) v)) ≤ 14/5 * a.q v := by
  have h (k : ℕ) : ∑ i ∈ range k, a.q ((B τ H ^ r) ((a.R π ^ i) v)) ≤
      (14/5 - reserve k) * a.q v := by
    induction k with
    | zero => norm_num [reserve]
    | succ k ih =>
      rw [sum_range_succ]
      exact (add_le_add ih (smooth_step a k v)).trans_eq (by ring1)
  exact (h n).trans (mul_le_mul_of_nonneg_right (sub_le_self _ (reserve_nn n)) (qnn a v))

/-- If the accumulated error is controlled up to the indicated step,
then the partial numerical trajectory stays within 120/113. -/
private theorem stable_of_error (n : ℕ) (v : E) (θ : ℝ)
    (h : a.q (transfer a θ ((transfer a π ^ n) v) - a.R θ ((a.R π ^ n) v)) ≤
      (120/113) * eta r * ∑ i ∈ range (n+1), a.q ((B τ H ^ r) ((a.R π ^ i) v))) :
    a.q (transfer a θ ((transfer a π ^ n) v)) ≤ 120/113 * a.q v := by
  have he := (a.exact_le θ ((a.R π ^ n) v)).trans (power_contract a _ (a.exact_le π) n v)
  have hη := eta_bound a.degree
  have hd := h.trans (mul_le_mul_of_nonneg_left (smooth_sum a (n+1) v)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 120/113) hη.1))
  have hk := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη.2
    (by norm_num : (0:ℝ) ≤ 120/113)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 14/5) (qnn a v))
  apply (q_add_error a _ (a.R θ ((a.R π ^ n) v))).trans
  exact (add_le_add (hd.trans hk) he).trans_eq (by ring1)

/-- Telescope one numerical step against one exact step. In the induction
the preceding stability estimate is applied to the first endpoint error. -/
private theorem propagated_error (n : ℕ) (v : E) (θ : ℝ) :
    a.q (transfer a θ ((transfer a π ^ n) v) - a.R θ ((a.R π ^ n) v)) ≤
      (120/113) * eta r * ∑ i ∈ range (n+1), a.q ((B τ H ^ r) ((a.R π ^ i) v)) := by
  induction n generalizing v with
  | zero =>
    rw [Nat.zero_add, sum_range_one]
    simp only [pow_zero, one_apply_eq_self]
    apply (homogeneous_defect a v θ).trans
    have h : 0 ≤ eta r * a.q ((B τ H ^ r) v) :=
      mul_nonneg (eta_bound a.degree).1 (qnn a _)
    exact (le_mul_of_one_le_left h (by norm_num : (1:ℝ) ≤ 120/113)).trans_eq (by ring1)
  | succ n ih =>
    let w := transfer a π v - a.R π v
    have h₁ := (stable_of_error a n w θ (ih w)).trans
      (mul_le_mul_of_nonneg_left (homogeneous_defect a v π) (by norm_num : (0:ℝ) ≤ 120/113))
    have h₂ := ih (a.R π v)
    have he : transfer a θ ((transfer a π ^ (n+1)) v) - a.R θ ((a.R π ^ (n+1)) v) =
        transfer a θ ((transfer a π ^ n) w) +
          (transfer a θ ((transfer a π ^ n) (a.R π v)) - a.R θ ((a.R π ^ n) (a.R π v))) := by
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
      unfold w
      rw [map_sub, map_sub, sub_add_sub_cancel]
    rw [he]
    apply (a.triangle _ _).trans
    apply (add_le_add h₁ h₂).trans_eq
    rw [sum_range_succ' (fun i => a.q ((B τ H ^ r) ((a.R π ^ i) v))) (n+1)]
    simp only [pow_succ (a.R π), mul_apply_eq_comp, pow_zero, one_apply_eq_self]
    ring1

/-- Uniform partial-step bound, obtained without assuming numerical stability. -/
theorem uniform (n : ℕ) (v : E) (θ : ℝ) :
    a.q (profile r ((transfer a π ^ n) v) (homogeneous a ((transfer a π ^ n) v)) θ) ≤
      (120/113) * a.q v :=
  stable_of_error a n v θ (propagated_error a n v θ)

/-- The ℓ² stack contains the start and exactly r independent coefficients. -/
abbrev Stack (E : Type*) (r : ℕ) := PiLp 2 (fun _ : Unit ⊕ Fin r => E)

@[expose] noncomputable def stackMap (a : Analysis r τ C H) : E →ₗ[ℝ] Stack E r where
  toFun v := WithLp.toLp 2 (Sum.elim (fun _ => v)
    (fun i : Fin r => homogeneous a v (i.val+1)))
  map_add' v w := by
    apply PiLp.ext
    intro i
    cases i <;> simp
  map_smul' t v := by
    apply PiLp.ext
    intro i
    cases i <;> simp

theorem stack_norm (v : E) :
    ‖stackMap a v‖ = block r v (homogeneous a v) := by
  rw [block, ← Real.sqrt_sq (norm_nonneg (stackMap a v)), PiLp.norm_sq_eq_of_L2,
    Fintype.sum_sum_type]
  simp [stackMap, ← Fin.sum_univ_eq_sum_range]

/-- cmp:cstack. A uniform pointwise upper bound controls the homogeneous stack. -/
theorem homogeneous_stack (v : E) {A : ℝ} (h : ∀ θ, ‖profile r v (homogeneous a v) θ‖ ≤ A) :
    ‖v‖ ≤ ‖stackMap a v‖ ∧ ‖stackMap a v‖ ≤ Real.sqrt 5 * A := by
  have hv : ‖v‖ ≤ A := by simpa only [profile_start] using h 0
  have ha := (norm_nonneg _).trans hv
  have hc := coefficients (le_trans (by decide : 1 ≤ 4) a.degree) a.small v (homogeneous a v) h
  rw [aux_zero (homogeneous_rows a v), add_zero] at hc
  have hs : ‖stackMap a v‖ ^ 2 = ‖v‖ ^ 2 + auxSize r (homogeneous a v) ^ 2 := by
    have hp := sum_nonneg (s := range r) (f := fun i => ‖homogeneous a v (i+1)‖ ^ 2)
      (fun _ _ => sq_nonneg _)
    rw [stack_norm, block, auxSize, Real.sq_sqrt (add_nonneg (sq_nonneg _) hp), Real.sq_sqrt hp]
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ha)).mp
    rw [hs, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    have h0 : 0 ≤ auxSize r (homogeneous a v) := Real.sqrt_nonneg _
    exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (pow_le_pow_left₀ h0 hc 2)).trans_eq (by ring1)

theorem stable_stack (n : ℕ) (v : E) :
    ‖(transfer a π ^ n) v‖ ≤ (120/113) * a.q v ∧
    ‖stackMap a ((transfer a π ^ n) v)‖ ≤ Real.sqrt 5 * (120/113) * a.q v := by
  let u := (transfer a π ^ n) v
  have h (θ : ℝ) : ‖profile r u (homogeneous a u) θ‖ ≤ (120/113) * a.q v :=
    (a.lower _).trans (uniform a n v θ)
  have hv := h 0
  rw [profile_start] at hv
  exact ⟨hv, (homogeneous_stack a u h).2.trans_eq (mul_assoc _ _ _).symm⟩

/-- Local integrated Chebyshev data for Stages.degree_independent and
Stages.on_mesh. Use C = Stages.liftCost R N in those applications. -/
@[expose] noncomputable def chebyshevIntervalData (a : Analysis r τ C H) :
    IntervalData .chebyshev r τ C H (Stack E r) where
  P := transfer a π
  Z := stackMap a
  q := a.q
  q_le := a.upper
  homogeneous v := ⟨homogeneous a v, (profile_end _ _ _).symm, (stack_norm a v).symm,
    homogeneous_rows a v⟩
  stable := stable_stack a
  source := source_estimate a

omit [FiniteDimensional ℝ E] in
/-- Apply the already verified scalar estimates to these integrated rows. -/
theorem source_stack (v : E) (c : ℕ → E) :
    let f := residual r τ H v c
    a.q (endpoint .chebyshev r v c) ≤ 27 * C * block r v f ∧
    block r v c ≤ Real.sqrt (27 ^ 2 + 55 ^ 2) * C * block r v f :=
  source_bounds a.cost a.upper v c (source_estimate a v c)

#print axioms angle
#print axioms D
#print axioms Y
#print axioms derivative_basis
#print axioms Y_zero
#print axioms Y_step
#print axioms half_sine
#print axioms sine_pos
#print axioms last_column
#print axioms cosine_grid
#print axioms orthogonal
#print axioms parseval
#print axioms profile
#print axioms profile_start
#print axioms profile_end
#print axioms column
#print axioms interpolate
#print axioms interpolation_energy
#print axioms M_bound
#print axioms B
#print axioms delta
#print axioms shift
#print axioms slope
#print axioms slope_formula
#print axioms shift_formula
#print axioms residual
#print axioms row_eq
#print axioms nodal_identity
#print axioms aux_triangle
#print axioms aux_mono
#print axioms diag_ge
#print axioms aux_delta
#print axioms shift_bound
#print axioms coefficients
#print axioms correction
#print axioms dyadic_pos
#print axioms inv_sq_sum
#print axioms correction_delta
#print axioms correction_formula
#print axioms correction_bound
#print axioms split_profile
#print axioms corrected_defect
#print axioms eta
#print axioms eta_bound
#print axioms Analysis
#print axioms qnn
#print axioms q_zero
#print axioms q_add_error
#print axioms power_contract
#print axioms local_bound
#print axioms source_estimate
#print axioms Coords
#print axioms readCoeffs
#print axioms read_val
#print axioms M_add
#print axioms M_smul
#print axioms system
#print axioms aux_zero
#print axioms aux_component
#print axioms system_injective
#print axioms solve
#print axioms solve_rows
#print axioms homogeneous
#print axioms homogeneous_rows
#print axioms transfer
#print axioms homogeneous_defect
#print axioms reserve
#print axioms reserve_nn
#print axioms reserve_drop
#print axioms smooth_step
#print axioms smooth_sum
#print axioms stable_of_error
#print axioms propagated_error
#print axioms uniform
#print axioms Stack
#print axioms stackMap
#print axioms stack_norm
#print axioms homogeneous_stack
#print axioms stable_stack
#print axioms chebyshevIntervalData
#print axioms source_stack

end
end FisherKPP.ChebyshevLocal
