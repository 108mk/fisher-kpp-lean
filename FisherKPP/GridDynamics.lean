module

public import FisherKPP.WeightedHeat
import all FisherKPP.HeatKernel
import all FisherKPP.GridSpectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positive comparison and amplitude coefficients on the grid
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.GridSpectrum FisherKPP.ShiftedPower
namespace FisherKPP.Physical
public section
noncomputable section


variable {n k : ℕ} {D a b t : ℝ}
abbrev FieldAt (n : ℕ) := Fin n → ℝ
abbrev Curve (n : ℕ) := ℝ → FieldAt n

@[expose] def rowF (D a : ℝ) (z : FieldAt n) (i : Fin n) :=
  ∑ j, entry D a i j * z j

theorem row_sub (D a : ℝ) (x y : FieldAt n) (i : Fin n) :
    rowF D a (fun j => x j - y j) i = rowF D a x i - rowF D a y i := by
  simp only [rowF,mul_sub,sum_sub_distrib]

theorem row_mul (D a r : ℝ) (x : FieldAt n) (i : Fin n) :
    rowF D a (fun j => r*x j) i = r*rowF D a x i := by
  rw [rowF,rowF,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem primitive (f : ℝ → ℝ) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun x => ∫ s in (0:ℝ)..x, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- Time-dependent diagonal terms are allowed, even without a sign. -/
theorem compare_grid (hD : 0 < D) (a : ℝ) (z g : Curve n)
    (hc : ∀ i, Continuous fun s => z s i) (hg : ∀ i, Continuous fun s => g s i)
    (hz : ∀ i, 0 ≤ z 0 i)
    (hd : ∀ s, 0 < s → ∀ i, ∃ r, rowF D a (z s) i + g s i * z s i ≤ r ∧
      HasDerivAt (fun u => z u i) r s)
    (ht : 0 ≤ t) (i : Fin n) : 0 ≤ z t i := by
  let L := fun s => 1 + ∑ j, |rowF D a (fun _ => 1) j + g s j|
  have hL : Continuous L := continuous_const.add (continuous_finsetSum _ fun j _ =>
    (continuous_const.add (hg j)).abs)
  let p := fun s => exp (-(∫ u in (0:ℝ)..s, L u))
  have hp (s) : HasDerivAt p (p s * -L s) s := ((primitive L hL s).neg).exp
  have pp (s) : 0 < p s := exp_pos _
  suffices 0 ≤ p t * z t i from nonneg_of_mul_nonneg_right this (pp _)
  apply minimum_principle (fun j u => p u * z u j)
    (fun j => (continuous_iff_continuousAt.mpr fun s => (hp s).continuousAt).mul (hc j))
    (fun j => mul_nonneg (pp _).le (hz j)) _ i ht
  intro j s hs hneg hmin
  have hj := neg_of_mul_neg_right hneg (pp s).le
  have hr : rowF D a (fun _ => 1) j * z s j ≤ rowF D a (z s) j := by
    rw [rowF,sum_mul,rowF]
    apply sum_le_sum
    intro l _
    rw [mul_one]
    by_cases e : l = j
    · rw [e]
    have he : 0 ≤ entry D a j l := by
      rw [entry,ite_eq_right e,meshRate]
      split_ifs <;> positivity
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ (pp s)).mp (hmin l)) he
  have hls : rowF D a (fun _ => 1) j + g s j < L s := by
    apply lt_of_le_of_lt (le_abs_self _)
    exact lt_add_of_pos_of_le zero_lt_one (single_le_sum
      (f := fun l => |rowF D a (fun _ => 1) l + g s l|) (fun _ _ => abs_nonneg _) (mem_univ j))
  obtain ⟨r,hr',hdr⟩ := hd s hs j
  refine ⟨_, ?_, (hp s).mul hdr⟩
  have hx : 0 < r - L s * z s j := by
    linarith only [hr,hr',mul_lt_mul_of_neg_right hls hj]
  linarith only [mul_pos (pp s) hx]

theorem positive_forcing (hD : 0 < D) (a : ℝ) (z : Curve n)
    (hc : ∀ i, Continuous fun s => z s i) (hz : ∀ i, 0 ≤ z 0 i)
    (hd : ∀ s, 0 < s → ∀ i, ∃ r, rowF D a (z s) i ≤ r ∧ HasDerivAt (fun u => z u i) r s)
    (ht : 0 ≤ t) (i : Fin n) : 0 ≤ z t i := by
  apply compare_grid hD a z (fun _ _ => 0) hc (fun _ => continuous_const) hz _ ht i
  simpa only [zero_mul,add_zero] using hd

/-- Integrating factor solution with zero initial data. -/
private def modeForce (r : Curve n) (w₀ : ℝ) (k : Fin n) (s : ℝ) :=
  exp (-(w₀*s)) * transform n (WithLp.toLp 2 (r s) : Sites ℝ n) k

private def evolve (D a : ℝ) (r : Curve n) (s : ℝ) (k : Fin n) :=
  exp (rate D a k*s) * ∫ u in (0:ℝ)..s, modeForce r (rate D a k) k u

private def forced (D a : ℝ) (r : Curve n) : Curve n := fun s i =>
  ∑ k, mode k i * evolve D a r s k

private theorem forced_deriv (D a : ℝ) (r : Curve n)
    (hr : ∀ i, Continuous fun s => r s i) (s : ℝ) (i : Fin n) :
    HasDerivAt (fun u => forced D a r u i) (rowF D a (forced D a r s) i + r s i) s := by
  let z := fun t => (WithLp.toLp 2 (r t) : Sites ℝ n)
  have hd (k : Fin n) : HasDerivAt (fun t => evolve D a r t k)
      (rate D a k * evolve D a r s k + transform n (z s) k) s := by
    let w := rate D a k
    have hc : Continuous (modeForce r w k) := by
      unfold modeForce
      simp only [transform,action_apply,smul_eq_mul]
      exact (show Continuous (fun u => exp (-(w*u))) by fun_prop).mul
        (continuous_finsetSum _ fun j _ => continuous_const.mul (hr j))
    convert (((hasDerivAt_id' s).const_mul w).exp.mul
      (primitive _ hc s)) using 1 <;> try rfl
    unfold evolve modeForce
    change w * (exp (w*s) * _) + _ = exp (w*s)*(w*1)*_ + exp (w*s)*(exp (-(w*s))*_)
    rw [← mul_assoc (exp (w*s)) (exp _), ← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    ring1
  convert HasDerivAt.fun_sum (u := univ) (fun k _ => (hd k).const_mul (mode k i)) using 1 <;> try rfl
  simp only [mul_add,sum_add_distrib]
  congr 1
  · unfold rowF forced
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [show (∑ j, entry D a i j * (mode k j * evolve D a r s k)) =
       (∑ j, entry D a i j * mode k j) * evolve D a r s k by
         simp only [sum_mul,mul_assoc], row_mode]
    ring1
  · have he := congrArg (fun x : Sites ℝ n => x i) (transform_twice (z s))
    change r s i = _
    apply Eq.trans he.symm
    simp only [transform,action_apply,smul_eq_mul]
    exact sum_congr rfl fun k _ => by rw [mode_symm i k]

/-- The linear term, before the common exponential shift. -/
@[expose] def linear (D a c : ℝ) (v : Sites ℝ n) : Curve n := fun t i =>
  ∑ k, mode k i * (exp (rate D a k*t) * (c * transform n v k))

theorem linear_deriv (D a c : ℝ) (v : Sites ℝ n) (s : ℝ) (i : Fin n) :
    HasDerivAt (fun t => linear D a c v t i) (rowF D a (linear D a c v s) i) s := by
  convert HasDerivAt.fun_sum (u := univ) (fun k _ =>
    ((((hasDerivAt_id' s).const_mul (rate D a k)).exp).mul_const
      (c * transform n v k)).const_mul (mode k i)) using 1 <;> try rfl
  unfold rowF linear
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [← mul_assoc, ← sum_mul, row_mode]
  ring1

theorem linear_heat [NeZero n] (D a c t : ℝ) (v : Sites ℝ n) (i : Fin n) :
    linear D a c v t i = exp (-(gap n D a*t)) * (c * heat D a t v i) := by
  simp only [linear,heat,transform,action_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mode_symm i k,add_mul,exp_add,Real.exp_neg]
  field_simp

/-- h_k is the unsigned coefficient of z^(k+1) in the scaled site solution. -/
noncomputable def jet (D a b c : ℝ) (v : Sites ℝ n) : ℕ → Curve n
  | 0 => linear D a c v
  | k+1 => forced D a (fun t i => b * ∑ j : Fin (k+1),
      jet D a b c v j.val t i * jet D a b c v (k-j.val) t i)
termination_by k => k
decreasing_by all_goals omega

@[expose] def conv (h : ℕ → Curve n) (k : ℕ) (t : ℝ) (i : Fin n) :=
  ∑ j ∈ range (k+1), h j t i * h (k-j) t i

theorem jet_cont (D a b c : ℝ) (v : Sites ℝ n) (k : ℕ) (i : Fin n) :
    Continuous (fun t => jet D a b c v k t i) := by
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    cases k with
    | zero =>
      rw [jet]
      exact continuous_iff_continuousAt.mpr fun t => (linear_deriv D a c v t i).continuousAt
    | succ k =>
      rw [jet]
      apply continuous_iff_continuousAt.mpr
      intro t
      refine (forced_deriv D a _ ?_ t i).continuousAt
      intro j
      apply continuous_const.mul
      apply continuous_finsetSum
      intro p hp
      exact (ih p.val p.isLt j).mul (ih _ (by omega : k-p.val < k+1) j)

theorem jet_deriv (D a b c : ℝ) (v : Sites ℝ n) (k : ℕ) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun s => jet D a b c v (k+1) s i)
      (rowF D a (jet D a b c v (k+1) t) i + b * conv (jet D a b c v) k t i) t := by
  rw [jet,conv,← Fin.sum_univ_eq_sum_range (fun p => jet D a b c v p t i * jet D a b c v (k-p) t i)]
  apply forced_deriv
  exact fun j => continuous_const.mul (continuous_finsetSum _ fun p _ =>
    (jet_cont D a b c v p.val j).mul (jet_cont D a b c v (k-p.val) j))

theorem jet_zero (D a b c : ℝ) (v : Sites ℝ n) (k : ℕ) (i : Fin n) :
    jet D a b c v (k+1) 0 i = 0 := by simp [jet,forced,evolve]

#print axioms FieldAt
#print axioms Curve
#print axioms rowF
#print axioms row_sub
#print axioms row_mul
#print axioms primitive
#print axioms compare_grid
#print axioms positive_forcing
#print axioms modeForce
#print axioms evolve
#print axioms forced
#print axioms forced_deriv
#print axioms linear
#print axioms linear_deriv
#print axioms linear_heat
#print axioms jet
#print axioms conv
#print axioms jet_cont
#print axioms jet_deriv
#print axioms jet_zero

end
end
end FisherKPP.Physical
