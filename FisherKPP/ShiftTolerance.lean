module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

/-!
# Fisher–KPP, Remark 11.4 — choice of the shift tolerance
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FisherKPP
public section

/-- Taylor coefficient in Remark 11.4, line 277. -/
@[expose] noncomputable def A_T (θ : ℝ) : ℝ :=
  (5 + 4 * θ) / (1 - θ)

/-- Chebyshev coefficient in Remark 11.4, line 278. -/
@[expose] noncomputable def A_C (θ : ℝ) : ℝ :=
  4 * ((14 : ℝ) / 5 + 2 * θ) / ((1 : ℝ) / 2 - θ)

/-- Both denominators are positive on the stated domain. -/
theorem denominators_pos {θ : ℝ} (hθ : θ < (1 : ℝ) / 2) :
    0 < 1 - θ ∧ 0 < (1 : ℝ) / 2 - θ :=
  ⟨sub_pos.mpr (hθ.trans (by norm_num)), sub_pos.mpr hθ⟩

/-- The Taylor test after clearing the two positive denominators. -/
theorem taylor_cleared {θ : ℝ} (hθ : θ < (1 : ℝ) / 2) :
    A_T θ ≤ (840 : ℝ) / 127 ↔ 1348 * θ ≤ 205 := by
  have hden := (denominators_pos hθ).1
  have h127 : (0 : ℝ) < 127 := by norm_num
  -- Move the θ terms to the left and the constant terms to the right.
  rw [A_T, div_le_div_iff₀ hden h127, mul_comm _ (127 : ℝ),
    mul_add, ← mul_assoc (127 : ℝ) 4 θ, mul_sub, mul_one, le_sub_iff_add_le,
    add_assoc, ← add_mul, ← le_sub_iff_add_le']
  -- (127·4 + 840)θ ≤ 840 - 127·5
  norm_num

/-- The Chebyshev test after clearing denominators and cancelling a factor of 8. -/
theorem chebyshev_cleared {θ : ℝ} (hθ : θ < (1 : ℝ) / 2) :
    A_C θ ≤ (1152 : ℝ) / 35 ↔ 179 * θ ≤ 23 := by
  have hden := (denominators_pos hθ).2
  have h35 : (0 : ℝ) < 35 := by norm_num
  have h8 : (0 : ℝ) < 8 := by norm_num
  rw [A_C, div_le_div_iff₀ hden h35, mul_comm _ (35 : ℝ),
    ← mul_assoc (35 : ℝ) 4, mul_add, ← mul_assoc ((35 : ℝ) * 4) 2 θ,
    mul_sub, le_sub_iff_add_le, add_assoc, ← add_mul, ← le_sub_iff_add_le']
  -- (35·4·2 + 1152)θ ≤ 1152/2 - 35·4·(14/5)
  calc
    _ ↔ 8 * (179 * θ) ≤ (8 : ℝ) * 23 := by
      rw [← mul_assoc (8 : ℝ) 179 θ]
      norm_num
    _ ↔ 179 * θ ≤ 23 := mul_le_mul_iff_right₀ h8

/-- Remark 11.4, lines 287–288. Both directions of the Taylor threshold. -/
theorem taylor_threshold {θ : ℝ} (hθ : 0 ≤ θ ∧ θ < (1 : ℝ) / 2) :
    A_T θ ≤ (840 : ℝ) / 127 ↔ θ ≤ (205 : ℝ) / 1348 := by
  have h1348 : (0 : ℝ) < 1348 := by norm_num
  exact (taylor_cleared hθ.2).trans (le_div_iff₀' h1348).symm

/-- Remark 11.4, lines 289–290. Both directions of the Chebyshev threshold. -/
theorem chebyshev_threshold {θ : ℝ} (hθ : 0 ≤ θ ∧ θ < (1 : ℝ) / 2) :
    A_C θ ≤ (1152 : ℝ) / 35 ↔ θ ≤ (23 : ℝ) / 179 := by
  have h179 : (0 : ℝ) < 179 := by norm_num
  exact (chebyshev_cleared hθ.2).trans (le_div_iff₀' h179).symm

/-- Remark 11.4, lines 293–294. Sufficient scalar test for the inverse lower bound. -/
theorem inverse_lower_test {Cω θ : ℝ} (hC : 0 ≤ Cω ∧ Cω ≤ (23 : ℝ) / 10)
    (hθ : 0 ≤ θ ∧ θ ≤ (5 : ℝ) / 23) : 2 * Cω * θ ≤ 1 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  calc
    2 * Cω * θ ≤ 2 * Cω * ((5 : ℝ) / 23) :=
      mul_le_mul_of_nonneg_left hθ.2 (mul_nonneg h2 hC.1)
    _ ≤ 2 * ((23 : ℝ) / 10) * ((5 : ℝ) / 23) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC.2 h2) (hθ.1.trans hθ.2)
    _ = 1 := by norm_num

/-- The order of the three sufficient thresholds and the common dyadic choice. -/
theorem threshold_order :
    (1 : ℝ) / 8 < (23 : ℝ) / 179 ∧
    (23 : ℝ) / 179 < (205 : ℝ) / 1348 ∧
    (205 : ℝ) / 1348 < (5 : ℝ) / 23 := by
  norm_num

/-- Both coefficients lie in the required closed intervals for every θ up to 1/8. -/
theorem coefficient_bounds {θ : ℝ} (hθ : 0 ≤ θ ∧ θ ≤ (1 : ℝ) / 8) :
    (0 ≤ A_T θ ∧ A_T θ ≤ (840 : ℝ) / 127) ∧
    (0 ≤ A_C θ ∧ A_C θ ≤ (1152 : ℝ) / 35) := by
  have hhalf : θ < (1 : ℝ) / 2 := hθ.2.trans_lt (by norm_num)
  have hd := denominators_pos hhalf
  have hC := hθ.2.trans threshold_order.1.le
  have hT := hC.trans threshold_order.2.1.le
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have ht0 : 0 ≤ A_T θ :=
    div_nonneg (add_nonneg (by norm_num) (mul_nonneg h4 hθ.1)) hd.1.le
  have hc0 : 0 ≤ A_C θ :=
    div_nonneg (mul_nonneg h4 (add_nonneg (by norm_num)
      (mul_nonneg (by norm_num) hθ.1))) hd.2.le
  exact ⟨⟨ht0, (taylor_threshold ⟨hθ.1, hhalf⟩).mpr hT⟩,
         ⟨hc0, (chebyshev_threshold ⟨hθ.1, hhalf⟩).mpr hC⟩⟩

/-- Remark 11.4, lines 293–297. The whole interval [0, 1/8] passes all three tests. -/
theorem common_tests {Cω θ : ℝ} (hC : 0 ≤ Cω ∧ Cω ≤ (23 : ℝ) / 10)
    (hθ : 0 ≤ θ ∧ θ ≤ (1 : ℝ) / 8) :
    A_T θ ≤ (840 : ℝ) / 127 ∧ A_C θ ≤ (1152 : ℝ) / 35 ∧ 2 * Cω * θ ≤ 1 := by
  have hb := coefficient_bounds hθ
  have he := threshold_order.1.trans (threshold_order.2.1.trans threshold_order.2.2)
  exact ⟨hb.1.2, hb.2.2, inverse_lower_test hC ⟨hθ.1, hθ.2.trans he.le⟩⟩

/-- The admissible coefficient K·F/(F+K) increases with F for positive K and F. -/
theorem cap_mono {Fmin F K : ℝ} (hmin : 0 < Fmin) (hF : Fmin ≤ F) (hK : 0 < K) :
    K * Fmin / (Fmin + K) ≤ K * F / (F + K) := by
  have hd₁ := add_pos hmin hK
  have hd₂ := add_pos (hmin.trans_le hF) hK
  rw [div_le_div_iff₀ hd₁ hd₂, mul_assoc K Fmin, mul_assoc K F,
    mul_add Fmin, mul_add F, mul_comm Fmin F]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hF hK.le)) hK.le

/-- Remark 11.4, lines 282–284. Transfer the assumed defect bound to the
propagated error. First bound D by K/(F+K), then justify division by 1-D. -/
theorem defect_transfer {Fmin F K D A : ℝ} (hmin : 0 < Fmin) (hF : Fmin ≤ F)
    (hK : 0 < K) (hD : 0 ≤ D ∧ D ≤ A / F)
    (hA : 0 ≤ A ∧ A ≤ K * Fmin / (Fmin + K)) :
    D < 1 ∧ D / (1 - D) ≤ K / F := by
  have hFpos := hmin.trans_le hF
  have hsum := add_pos hFpos hK
  have hcap := hA.2.trans (cap_mono hmin hF hK)
  have hbound : D ≤ K / (F + K) := by
    apply hD.2.trans
    rw [div_le_iff₀ hFpos, div_mul_eq_mul_div₀]
    exact hcap
  have hlt : D < 1 :=
    hbound.trans_lt ((div_lt_one₀ hsum).mpr (lt_add_of_pos_left K hFpos))
  have hden : 0 < 1 - D := sub_pos.mpr hlt
  refine ⟨hlt, (div_le_div_iff₀ hden hFpos).mpr ?_⟩
  rw [mul_sub, mul_one, le_sub_iff_add_le, mul_comm K D, ← mul_add]
  exact (le_div_iff₀ hsum).mp hbound

/-- Taylor cap for (Fmin, K) = (120, 7), line 287. -/
theorem taylor_cap :
    (7 : ℝ) * 120 / (120 + 7) = (840 : ℝ) / 127 := by norm_num

/-- Chebyshev cap for (Fmin, K) = (384, 36), line 289. -/
theorem chebyshev_cap :
    (36 : ℝ) * 384 / (384 + 36) = (1152 : ℝ) / 35 := by norm_num

/-- The Taylor propagation step of Theorem 11.3 (lines 108–110), conditional
on the analytic defect estimate supplied in Remark 11.4. -/
theorem taylor_transfer {θ F D : ℝ} (hθ : 0 ≤ θ ∧ θ ≤ (1 : ℝ) / 8)
    (hF : 120 ≤ F) (hD : 0 ≤ D ∧ D ≤ A_T θ / F) :
    D < 1 ∧ D / (1 - D) ≤ (7 : ℝ) / F := by
  apply defect_transfer (by norm_num) hF (by norm_num) hD
  rw [taylor_cap]
  exact (coefficient_bounds hθ).1

/-- The Chebyshev propagation step of Theorem 11.3 (lines 150–157), conditional
on the analytic defect estimate supplied in Remark 11.4. -/
theorem chebyshev_transfer {θ F D : ℝ} (hθ : 0 ≤ θ ∧ θ ≤ (1 : ℝ) / 8)
    (hF : 384 ≤ F) (hD : 0 ≤ D ∧ D ≤ A_C θ / F) :
    D < 1 ∧ D / (1 - D) ≤ (36 : ℝ) / F := by
  apply defect_transfer (by norm_num) hF (by norm_num) hD
  rw [chebyshev_cap]
  exact (coefficient_bounds hθ).2

#print axioms A_T
#print axioms A_C
#print axioms denominators_pos
#print axioms taylor_cleared
#print axioms chebyshev_cleared
#print axioms taylor_threshold
#print axioms chebyshev_threshold
#print axioms inverse_lower_test
#print axioms threshold_order
#print axioms coefficient_bounds
#print axioms common_tests
#print axioms cap_mono
#print axioms defect_transfer
#print axioms taylor_cap
#print axioms chebyshev_cap
#print axioms taylor_transfer
#print axioms chebyshev_transfer

end
end FisherKPP
