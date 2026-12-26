module

public import FisherKPP.TaylorEndpoint
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Fisher–KPP, Remark 11.1b — degree of the finite Taylor product
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Polynomial

namespace FisherKPP
public section

/-- Q_j in the V variable, with the coefficients proved in Lemma 11.1a. -/
@[expose] noncomputable def taylorStage (k j : ℕ) : Polynomial ℝ :=
  ∑ a ∈ range (k - j + 1), Polynomial.monomial a (taylorCoeff k j a)

/-- P_k^h Q_j in the V variable. The stage-zero transfer is P_k. -/
@[expose] noncomputable def taylorProduct (k j h : ℕ) : Polynomial ℝ :=
  (taylorStage k 0) ^ h * taylorStage k j

theorem taylorStage_coeff (k j a : ℕ) :
    (taylorStage k j).coeff a = if a ≤ k - j then taylorCoeff k j a else 0 := by
  simp only [taylorStage, finsetSum_coeff, coeff_monomial_apply,
    Finset.sum_ite_eq', mem_range, Nat.lt_succ_iff]

/-- Identify Q_j by substitution in the checked Taylor expansion. -/
theorem taylorStage_eval (k j : ℕ) (v : ℝ) :
    (taylorStage k j).eval v =
      ∑ q ∈ range (k - j + 1), (v - 1) ^ q * taylorWeight j q := by
  rw [← taylorCoeff_expansion k j v]
  simp only [taylorStage, eval_finsetSum, eval_monomial]

/-- The product represents P_k(v − 1)^h Q_j(v − 1) for every real v. -/
theorem taylorProduct_eval (k j h : ℕ) (v : ℝ) :
    (taylorProduct k j h).eval v =
      (∑ q ∈ range (k + 1), (v - 1) ^ q * taylorWeight 0 q) ^ h *
      (∑ q ∈ range (k - j + 1), (v - 1) ^ q * taylorWeight j q) := by
  rw [taylorProduct, eval_mul, eval_pow, taylorStage_eval, taylorStage_eval, Nat.sub_zero]

private theorem stage_at_one (k j : ℕ) : (taylorStage k j).eval 1 = 1 := by
  simp only [taylorStage, eval_finsetSum, eval_monomial, one_pow, mul_one]
  exact taylorCoeff_sum k j

private theorem stage_ne_zero (k j : ℕ) : taylorStage k j ≠ 0 := by
  intro hz
  have he := stage_at_one k j
  rw [hz, eval_zero] at he
  exact zero_ne_one he

/-- The top coefficient is strictly positive, even for j = k or k = 0. -/
theorem taylorStage_natDegree {k j : ℕ} (hj : j ≤ k) :
    (taylorStage k j).natDegree = k - j := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply le_of_not_gt
    intro h
    have htop := leadingCoeff_ne_zero.mpr (stage_ne_zero k j)
    rw [← coeff_natDegree, taylorStage_coeff, ite_eq_right (not_le_of_gt h)] at htop
    exact htop rfl
  · rw [taylorStage_coeff, ite_eq_left le_rfl]
    exact ((taylorCoeff_pos_iff (show j + (k - j) ≤ k by omega)).mpr (by omega)).ne'

/-- Remark 11.1b, line 112. The formal degree is exact because both factors
are nonzero and the leading coefficients cannot cancel under multiplication. -/
theorem taylorProduct_natDegree {k j : ℕ} (hj : j ≤ k) (h : ℕ) :
    (taylorProduct k j h).natDegree = (h + 1) * k - j := by
  rw [taylorProduct, natDegree_mul (pow_ne_zero h (stage_ne_zero k 0)) (stage_ne_zero k j),
    natDegree_pow, taylorStage_natDegree (Nat.zero_le k), Nat.sub_zero,
    taylorStage_natDegree hj, Nat.succ_mul]
  omega

/-- Lines 107–112. A residual on interval p traverses at most m − p further steps. -/
theorem finiteProduct_degree {k j h m p : ℕ} (hj : j ≤ k) (hp : 1 ≤ p)
    (hpm : p ≤ m) (hh : h ≤ m - p) :
    (taylorProduct k j h).natDegree = (h + 1) * k - j ∧ (h + 1) * k - j ≤ m * k := by
  have hsteps : h + 1 ≤ m := by omega
  exact ⟨taylorProduct_natDegree hj h,
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_right k hsteps)⟩

/-- No exponent above mk can occur. -/
theorem finiteProduct_coeff_zero {k j h m p a : ℕ} (hj : j ≤ k) (hp : 1 ≤ p)
    (hpm : p ≤ m) (hh : h ≤ m - p) (ha : m * k < a) :
    (taylorProduct k j h).coeff a = 0 := by
  obtain ⟨hd, hb⟩ := finiteProduct_degree hj hp hpm hh
  exact coeff_eq_zero_of_natDegree_lt (hd.le.trans_lt (hb.trans_lt ha))

/-- The formal product is the sum of its monomials of exponents 0 through mk. -/
theorem finiteProduct_expansion {k j h m p : ℕ} (hj : j ≤ k) (hp : 1 ≤ p)
    (hpm : p ≤ m) (hh : h ≤ m - p) :
    taylorProduct k j h = ∑ a ∈ range (m * k + 1),
      Polynomial.monomial a ((taylorProduct k j h).coeff a) := by
  obtain ⟨hd, hb⟩ := finiteProduct_degree hj hp hpm hh
  exact (taylorProduct k j h).as_sum_range' _ (Nat.lt_succ_of_le (hd.le.trans hb))

private theorem stage_coeff_nonneg {k j : ℕ} (hj : j ≤ k) (a : ℕ) :
    0 ≤ (taylorStage k j).coeff a := by
  rw [taylorStage_coeff]
  by_cases ha : a ≤ k - j
  · rw [ite_eq_left ha]
    exact (taylorEndpoint_coefficients hj).1 a (mem_range.mpr (Nat.lt_succ_of_le ha))
  · rw [ite_eq_right ha]

/-- Nonnegative coefficients are preserved by finite convolution. -/
private theorem mul_coeff_nonneg {f g : Polynomial ℝ}
    (hf : ∀ a, 0 ≤ f.coeff a) (hg : ∀ a, 0 ≤ g.coeff a) (a : ℕ) :
    0 ≤ (f * g).coeff a := by
  rw [coeff_mul]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hf x.1) (hg x.2))

theorem taylorProduct_coeff_nonneg {k j : ℕ} (hj : j ≤ k) (h : ℕ) :
    ∀ a, 0 ≤ (taylorProduct k j h).coeff a := by
  unfold taylorProduct
  induction h with
  | zero =>
    rw [pow_zero, one_mul]
    exact stage_coeff_nonneg hj
  | succ h ih =>
    rw [pow_succ', mul_assoc]
    exact mul_coeff_nonneg (stage_coeff_nonneg (Nat.zero_le k)) ih

/-- Lines 109–112. The coefficients on 0,…,mk are convex weights.
Evaluation at one multiplies the already verified unit sums. -/
theorem finiteProduct_convex {k j h m p : ℕ} (hj : j ≤ k) (hp : 1 ≤ p)
    (hpm : p ≤ m) (hh : h ≤ m - p) :
    (∀ a ∈ range (m * k + 1), 0 ≤ (taylorProduct k j h).coeff a) ∧
    (∑ a ∈ range (m * k + 1), (taylorProduct k j h).coeff a) = 1 := by
  refine ⟨fun a _ => taylorProduct_coeff_nonneg hj h a, ?_⟩
  have he := congrArg (Polynomial.eval (1 : ℝ)) (finiteProduct_expansion hj hp hpm hh)
  simp only [eval_finsetSum, eval_monomial, one_pow, mul_one] at he
  rw [← he, taylorProduct, eval_mul, eval_pow, stage_at_one, stage_at_one, one_pow, one_mul]

#print axioms taylorStage
#print axioms taylorProduct
#print axioms taylorStage_coeff
#print axioms taylorStage_eval
#print axioms taylorProduct_eval
#print axioms stage_at_one
#print axioms stage_ne_zero
#print axioms taylorStage_natDegree
#print axioms taylorProduct_natDegree
#print axioms finiteProduct_degree
#print axioms finiteProduct_coeff_zero
#print axioms finiteProduct_expansion
#print axioms stage_coeff_nonneg
#print axioms mul_coeff_nonneg
#print axioms taylorProduct_coeff_nonneg
#print axioms finiteProduct_convex

end
end FisherKPP
