module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fisher–KPP, Lemma 11.1a — Taylor endpoint coefficients
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

namespace FisherKPP
public section

/-- The weight of X^q in Q_j(X), with division in ℝ. -/
@[expose] noncomputable def taylorWeight (j q : ℕ) : ℝ :=
  (j.factorial : ℝ) / ((j + q).factorial : ℝ)

/-- The coefficient of V^a in Q_j(V − 1), as in line 36.
The half-open interval includes both q = a and q = k − j. -/
@[expose] noncomputable def taylorCoeff (k j a : ℕ) : ℝ :=
  ∑ q ∈ Ico a (k - j + 1), (-1 : ℝ) ^ (q - a) *
    ((q.choose a : ℝ) * taylorWeight j q)

private noncomputable def magnitude (j a q : ℕ) : ℝ :=
  (q.choose a : ℝ) * taylorWeight j q

private theorem magnitude_pos (j : ℕ) {a q : ℕ} (ha : a ≤ q) :
    0 < magnitude j a q :=
  mul_pos (Nat.cast_pos.mpr (Nat.choose_pos ha))
    (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos j))
      (Nat.cast_pos.mpr (Nat.factorial_pos (j + q))))

/-- The ratio from lines 38–40 in cross-multiplied form. -/
private theorem magnitude_step (j a q : ℕ) :
    magnitude j a (q + 1) * (↑((q + 1 - a) * (j + q + 1)) : ℝ) =
      magnitude j a q * (↑(q + 1) : ℝ) := by
  have hd : (0 : ℝ) < ↑(j + q + 1) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hw : taylorWeight j (q + 1) * (↑(j + q + 1) : ℝ) = taylorWeight j q := by
    unfold taylorWeight
    rw [← Nat.add_assoc j q 1, Nat.factorial_succ, Nat.cast_mul,
      div_mul_eq_mul_div₀, mul_comm (↑(j + q + 1) : ℝ), mul_div_mul_right _ _ hd.ne']
  unfold magnitude
  rw [Nat.cast_mul, mul_mul_mul_comm, hw, ← Nat.cast_mul, ← Nat.choose_mul_succ_eq,
    Nat.cast_mul, mul_right_comm]

/-- The magnitudes decrease. Equality is possible only in the first pair at j = 0. -/
private theorem magnitude_comparison (j : ℕ) {a q : ℕ} (ha : a ≤ q) :
    magnitude j a (q + 1) ≤ magnitude j a q ∧
    (magnitude j a (q + 1) = magnitude j a q ↔ j = 0 ∧ q = a) := by
  have hp : (0 : ℝ) < ↑(q + 1) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hm := magnitude_pos j (Nat.le_succ_of_le ha)
  have h₁ : q + 1 ≤ j + q + 1 := by omega
  have h₂ : j + q + 1 ≤ (q + 1 - a) * (j + q + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  constructor
  · rw [← mul_le_mul_iff_left₀ hp, ← magnitude_step j a q,
      mul_le_mul_iff_right₀ hm, Nat.cast_le]
    exact h₁.trans h₂
  · rw [← mul_left_inj' hp.ne', ← magnitude_step j a q,
      mul_right_inj' hm.ne', Nat.cast_inj]
    constructor
    · intro h
      have he : (q + 1 - a) * (j + q + 1) = 1 * (j + q + 1) := by
        rw [one_mul]
        exact le_antisymm (h.symm.le.trans h₁) h₂
      have hone := (Nat.mul_left_inj (Nat.succ_pos (j + q)).ne').mp he
      omega
    · rintro ⟨rfl, rfl⟩
      simp only [Nat.zero_add, Nat.add_sub_cancel_left, Nat.one_mul]

/-- A suffix with its sign reset so the leading term is positive. -/
private noncomputable def altTail (j a q b : ℕ) : ℝ :=
  ∑ r ∈ Ico q b, (-1 : ℝ) ^ (r - q) * magnitude j a r

private theorem tail_step (j a : ℕ) {q b : ℕ} (h : q < b) :
    altTail j a q b = magnitude j a q - altTail j a (q + 1) b := by
  unfold altTail
  rw [sum_eq_sum_Ico_succ_bot h, Nat.sub_self, pow_zero, one_mul, sub_eq_add_neg,
    ← sum_neg_distrib]
  apply congrArg (magnitude j a q + ·)
  refine sum_congr rfl ?_
  intro r hr
  have hqr := (mem_Ico.mp hr).1
  rw [show r - q = r - (q + 1) + 1 by omega, pow_succ, mul_neg_one, neg_mul]

/-- Backward induction bounds every suffix between zero and its first magnitude. -/
private theorem tail_bounds (j : ℕ) {a q b : ℕ} (ha : a ≤ q) (hb : q ≤ b) :
    0 ≤ altTail j a q b ∧ altTail j a q b ≤ magnitude j a q := by
  revert ha
  induction hb using Nat.decreasingInduction with
  | self =>
    intro ha
    rw [altTail, Ico_self, sum_empty]
    exact ⟨le_rfl, (magnitude_pos j ha).le⟩
  | of_succ q h ih =>
    intro ha
    have hs := ih (Nat.le_succ_of_le ha)
    rw [tail_step j a h]
    exact ⟨sub_nonneg.mpr (hs.2.trans (magnitude_comparison j ha).1),
      sub_le_self _ hs.1⟩

/-- Past the first index, the next magnitude is strictly smaller. -/
private theorem tail_pos (j : ℕ) {a q b : ℕ} (ha : a < q) (hb : q < b) :
    0 < altTail j a q b := by
  have hc := magnitude_comparison j ha.le
  have hlt := lt_of_le_of_ne hc.1 (fun e => ha.ne' (hc.2.mp e).2)
  rw [tail_step j a hb]
  exact sub_pos.mpr ((tail_bounds j (Nat.le_succ_of_le ha.le) hb).2.trans_lt hlt)

/-- Lemma 11.1a, lines 38–41. Every coefficient in the indicated range is nonnegative. -/
theorem taylorCoeff_nonneg {k j a : ℕ} (ha : j + a ≤ k) :
    0 ≤ taylorCoeff k j a :=
  (tail_bounds j (a := a) (q := a) (b := k - j + 1) le_rfl (by omega)).1

/-- Exact equality case. The only cancellation to zero is a two-term sum at j = 0. -/
theorem taylorCoeff_eq_zero_iff {k j a : ℕ} (ha : j + a ≤ k) :
    taylorCoeff k j a = 0 ↔ j = 0 ∧ k = a + 1 := by
  change altTail j a a (k - j + 1) = 0 ↔ _
  rw [tail_step j a (show a < k - j + 1 by omega)]
  by_cases hlast : k - j = a
  · rw [hlast, altTail, Ico_self, sum_empty, sub_zero]
    exact iff_of_false (magnitude_pos j (le_refl a)).ne' (by omega)
  rw [tail_step j a (show a + 1 < k - j + 1 by omega)]
  by_cases hpair : k - j = a + 1
  · rw [hpair, altTail, Ico_self, sum_empty, sub_zero, sub_eq_zero, eq_comm,
      (magnitude_comparison j (le_refl a)).2]
    omega
  · have hrest : 0 < altTail j a (a + 1 + 1) (k - j + 1) :=
      tail_pos j (by omega) (by omega)
    have hlt := (sub_lt_self _ hrest).trans_le (magnitude_comparison j (le_refl a)).1
    exact iff_of_false (sub_pos.mpr hlt).ne' (by omega)

/-- Strict positivity at every in-range index except the exact cancellation case. -/
theorem taylorCoeff_pos_iff {k j a : ℕ} (ha : j + a ≤ k) :
    0 < taylorCoeff k j a ↔ ¬ (j = 0 ∧ k = a + 1) := by
  rw [← taylorCoeff_eq_zero_iff ha]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (taylorCoeff_nonneg ha) (Ne.symm h)⟩

/-- The single binomial expansion needed here. Using Pascal's recurrence directly
keeps the full binomial-sums and arithmetic tactic modules out of this check. -/
private theorem shifted_power (v : ℝ) (q : ℕ) :
    (v - 1) ^ q = ∑ a ∈ range (q + 1), v ^ a * (-1 : ℝ) ^ (q - a) * (q.choose a : ℝ) := by
  let f (n a : ℕ) := v ^ a * (-1 : ℝ) ^ (n - a) * (n.choose a : ℝ)
  have first (n : ℕ) : f n 0 = (-1 : ℝ) ^ n := by
    simp only [f, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have last (n : ℕ) : f n (n + 1) = 0 := by
    simp only [f, Nat.choose_succ_self, Nat.cast_zero, mul_zero]
  have step (n : ℕ) (a : ℕ) (ha : a ∈ range (n + 1)) :
      f (n + 1) (a + 1) = v * f n a - f n (a + 1) := by
    dsimp only [f]
    rw [Nat.choose_succ_succ', Nat.add_sub_add_right, Nat.cast_add, mul_add, sub_eq_add_neg]
    congr 1
    · simp only [pow_succ' v, mul_assoc]
    · by_cases h : a = n
      · simp only [h, Nat.choose_succ_self, Nat.cast_zero, mul_zero, neg_zero]
      · have := mem_range.mp ha
        rw [show n - a = n - (a + 1) + 1 by omega,
          pow_succ (-1 : ℝ), mul_neg_one, mul_neg, neg_mul]
  change (v - 1) ^ q = ∑ a ∈ range (q + 1), f q a
  induction q with
  | zero => rw [sum_range_one, first, pow_zero, pow_zero]
  | succ n ih =>
    have hrow : (∑ a ∈ range (n + 1), f n (a + 1)) + (-1 : ℝ) ^ n = (v - 1) ^ n := by
      rw [← first n, ← sum_range_succ' (f n), sum_range_succ (f n) (n + 1), last,
        add_zero, ih]
    rw [sum_range_succ' (f (n + 1)), sum_congr rfl (step n), sum_sub_distrib,
      ← mul_sum, ← ih, first, pow_succ' (v - 1), sub_mul, one_mul,
      pow_succ (-1 : ℝ), mul_neg_one, ← sub_eq_add_neg, sub_sub, hrow]

/-- Lines 8–11 and 33–36. These coefficients expand the scalar Q_j(V − 1).
Interchange the finite sums over 0 ≤ a ≤ q ≤ k − j and use the binomial theorem. -/
theorem taylorCoeff_expansion (k j : ℕ) (v : ℝ) :
    (∑ a ∈ range (k - j + 1), taylorCoeff k j a * v ^ a) =
      ∑ q ∈ range (k - j + 1), (v - 1) ^ q * taylorWeight j q := by
  unfold taylorCoeff
  simp only [sum_mul]
  rw [← Nat.Ico_zero_eq_range, sum_Ico_Ico_comm 0 (k - j + 1)
    (fun a q => (-1 : ℝ) ^ (q - a) * ((q.choose a : ℝ) * taylorWeight j q) * v ^ a)]
  simp only [Nat.Ico_zero_eq_range]
  refine sum_congr rfl ?_
  intro q _
  rw [shifted_power, sum_mul]
  refine sum_congr rfl ?_
  intro a _
  rw [mul_comm _ (v ^ a), ← mul_assoc, ← mul_assoc]

/-- Line 41. Evaluation at V = 1 leaves precisely the q = 0 Taylor term. -/
theorem taylorCoeff_sum (k j : ℕ) :
    (∑ a ∈ range (k - j + 1), taylorCoeff k j a) = 1 := by
  have he := taylorCoeff_expansion k j 1
  simp only [one_pow, mul_one, sub_self] at he
  rw [he, sum_range_succ']
  have hzero : (∑ q ∈ range (k - j), (0 : ℝ) ^ (q + 1) * taylorWeight j (q + 1)) = 0 := by
    refine sum_eq_zero ?_
    intro q _
    rw [pow_succ, mul_zero, zero_mul]
  rw [hzero, zero_add, pow_zero, one_mul, taylorWeight, Nat.add_zero]
  exact div_self (Nat.cast_pos.mpr (Nat.factorial_pos j) : (0 : ℝ) < ↑j.factorial).ne'

/-- Lemma 11.1a, coefficient claim. Every admissible stage gives convex weights. -/
theorem taylorEndpoint_coefficients {k j : ℕ} (hj : j ≤ k) :
    (∀ a ∈ range (k - j + 1), 0 ≤ taylorCoeff k j a) ∧
    (∑ a ∈ range (k - j + 1), taylorCoeff k j a) = 1 := by
  refine ⟨?_, taylorCoeff_sum k j⟩
  intro a ha
  have := mem_range.mp ha
  exact taylorCoeff_nonneg (by omega)

#print axioms taylorWeight
#print axioms taylorCoeff
#print axioms magnitude
#print axioms magnitude_pos
#print axioms magnitude_step
#print axioms magnitude_comparison
#print axioms altTail
#print axioms tail_step
#print axioms tail_bounds
#print axioms tail_pos
#print axioms taylorCoeff_nonneg
#print axioms taylorCoeff_eq_zero_iff
#print axioms taylorCoeff_pos_iff
#print axioms shifted_power
#print axioms taylorCoeff_expansion
#print axioms taylorCoeff_sum
#print axioms taylorEndpoint_coefficients

end
end FisherKPP
