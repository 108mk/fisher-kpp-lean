module

public import FisherKPP.RelativeSignal
public import Mathlib.RingTheory.PowerSeries.Basic
import all FisherKPP.GridDynamics

/-!
# Finite coefficient calculus for ordered products
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.GridSpectrum FisherKPP.ShiftedPower
namespace FisherKPP.Physical
public section
noncomputable section


open PowerSeries
variable {n : ℕ} {D a b c t : ℝ} {v : Sites ℝ n}
abbrev Series := PowerSeries ℝ

@[expose] def cut (l : ℕ) (p : Series) := ∑ k ∈ range l, coeff k p

theorem cut_X (k : ℕ) (p : Series) : cut (k+1) (X*p) = cut k p := by
  rw [cut,sum_range_succ',coeff_zero_X_mul,add_zero]
  simp only [cut,coeff_succ_X_mul]

private theorem cut_aux (k : ℕ) (p : Series) :
    cut (k+1) p = coeff k (p * mk (fun _ => (1:ℝ))) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk,mul_one,cut]

theorem cut_mul (k : ℕ) (p q : Series) :
    cut (k+1) (p*q) = ∑ j ∈ range (k+1), coeff j p * cut (k-j+1) q := by
  rw [cut_aux,mul_assoc,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun _ _ => by rw [cut_aux]

@[expose] def series (h : ℕ → Curve n) (t : ℝ) (i : Fin n) : Series :=
  mk (fun j => (-1:ℝ)^j * h j t i)

@[expose] def velocity (D a b : ℝ) (p : Fin n → Series) (i : Fin n) : Series :=
  (∑ j, C (entry D a i j) * p j) - C b * (X * (p i * p i))

@[expose] def SeriesDeriv (p : ℝ → Series) (q : Series) (t : ℝ) :=
  ∀ k, HasDerivAt (fun s => coeff k (p s)) (coeff k q) t

theorem SeriesDeriv.mul {p r : ℝ → Series} {q s : Series}
    (hp : SeriesDeriv p q t) (hr : SeriesDeriv r s t) :
    SeriesDeriv (fun x => p x * r x) (q*r t + p t*s) t := by
  intro k
  simp only [map_add,coeff_mul,← sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (hp j.1).mul (hr j.2)

theorem series_deriv (D a b c : ℝ) (v : Sites ℝ n) (t : ℝ) (i : Fin n) :
    let h := jet D a b c v
    SeriesDeriv (fun s => series h s i) (velocity D a b (series h t) i) t := by
  intro h k
  simp only [series,velocity,coeff_mk,map_sub,map_sum,coeff_C_mul]
  cases k with
  | zero =>
    simp only [coeff_zero_X_mul,pow_zero,one_mul,mul_zero,sub_zero]
    unfold h
    rw [jet]
    exact linear_deriv ..
  | succ k =>
    rw [coeff_succ_X_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
    convert (jet_deriv D a b c v k t i).const_mul ((-1:ℝ)^(k+1)) using 1
    have he : (∑ j ∈ range (k+1), ((-1:ℝ)^j * h j t i) * ((-1:ℝ)^(k-j) * h (k-j) t i)) =
        (-1:ℝ)^k * conv h k t i := by
      rw [conv,mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
    rw [he]
    have hl := row_mul D a ((-1:ℝ)^(k+1)) (h (k+1) t) i
    unfold rowF at hl
    rw [hl,pow_succ]
    unfold rowF h
    ring1

theorem product_deriv {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (p : ι → ℝ → Series) (q : ι → Series) (hp : ∀ i, SeriesDeriv (p i) (q i) t) :
    SeriesDeriv (fun s => ∏ i ∈ A, p i s)
      (∑ i ∈ A, q i * ∏ j ∈ A.erase i, p j t) t := by
  induction A using Finset.induction_on with
  | empty =>
    intro k
    simp only [prod_empty,sum_empty,map_zero]
    exact hasDerivAt_const _ _
  | @insert i A hi ih =>
    simp only [prod_insert hi,sum_insert hi,erase_insert hi]
    have he : (∑ l ∈ A, q l * ∏ j ∈ (insert i A).erase l, p j t) =
        p i t * (∑ l ∈ A, q l * ∏ j ∈ A.erase l, p j t) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro l hl
      have hne : l ≠ i := ne_of_mem_of_not_mem hl hi
      rw [Finset.erase_insert_of_ne hne.symm,prod_insert (notMem_mono (erase_subset _ _) hi),
        mul_left_comm]
    rw [he]
    exact (hp i).mul ih

theorem cut_deriv {p : ℝ → Series} {q : Series} (hp : SeriesDeriv p q t) (k : ℕ) :
    HasDerivAt (fun s => cut k (p s)) (cut k q) t := HasDerivAt.fun_sum fun i _ => hp i

variable {h : ℕ → Curve n} {δ : ℝ}

private theorem alternating_bound (u : ℕ → ℝ) (hp : ∀ j, 0 ≤ u j)
    (hd : ∀ j, u (j+1) ≤ u j) (l : ℕ) :
    0 ≤ ∑ j ∈ range l, (-1:ℝ)^j*u j ∧ (∑ j ∈ range l, (-1:ℝ)^j*u j) ≤ u 0 := by
  induction l generalizing u with
  | zero => simpa using hp 0
  | succ l ih =>
    obtain ⟨h1,h2⟩ := ih (fun j => u (j+1)) (fun j => hp _) (fun j => hd _)
    have he : (∑ j ∈ range (l+1), (-1:ℝ)^j*u j) =
        u 0 - ∑ j ∈ range l, (-1:ℝ)^j*u (j+1) := by
      rw [sum_range_succ',pow_zero,one_mul]
      simp only [pow_succ,mul_neg_one,neg_mul,sum_neg_distrib]
      ring1
    rw [he]
    exact ⟨sub_nonneg.mpr (h2.trans (hd 0)),sub_le_self _ h1⟩

theorem cut_bound (hp : Positive h) (hr : ∀ j, Ratio δ c h j)
    (hδ : 0 < δ) (hc : c^2 ≤ 1) (ht : 0 ≤ t) (i : Fin n) (l : ℕ) :
    |cut l (series h t i)| ≤ h 0 t i := by
  have hf := (tol_bounds hδ hc ht).2.1.trans hc
  obtain ⟨h1,h2⟩ := alternating_bound (fun j => h j t i) (fun _ => hp _ _ ht _)
    (fun j => (hr j t ht i).trans (mul_le_of_le_one_left (hp _ _ ht _) hf)) l
  simp only [cut,series,coeff_mk]
  exact (abs_of_nonneg h1).trans_le h2

private theorem geometric (hδ : 0 < δ) (hc : c^2 ≤ 1) (ht : 0 ≤ t) (l : ℕ) :
    fall δ t * ∑ j ∈ range l, tol δ c t ^ j ≤ 1 := by
  obtain ⟨hf,_,hx⟩ := tol_bounds hδ hc ht
  apply (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr hx) (by positivity :
    0 ≤ ∑ j ∈ range l, tol δ c t ^ j)).trans
  rw [mul_comm,geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hf _)

@[expose] def wordSeries {r : ℕ} (p : Fin n → Series) (w : Word n r) :=
  ∏ j, p (w j)

/-- The factor x^r pays for r geometric sums. The last slot
uses cancellation in its alternating partial sum. -/
theorem word_bound (hp : Positive h) (hr : ∀ j, Ratio δ c h j)
    (hδ : 0 < δ) (hc : c^2 ≤ 1) (ht : 0 ≤ t) (r : ℕ) (w : Word n (r+1)) (l : ℕ) :
    fall δ t ^ r * |cut l (wordSeries (series h t) w)| ≤ ∏ j, h 0 t (w j) := by
  have hx : 0 < fall δ t := exp_pos _
  have hf := (tol_bounds hδ hc ht).1
  induction r generalizing l with
  | zero =>
    rw [wordSeries,Fin.prod_univ_one,Fin.prod_univ_one,pow_zero,one_mul]
    exact cut_bound hp hr hδ hc ht _ _
  | succ r ih =>
    cases l with
    | zero =>
      simp only [cut,sum_range_zero,abs_zero,mul_zero]
      exact prod_nonneg fun _ _ => hp 0 t ht _
    | succ l =>
      let p := series h t
      let w' := fun j : Fin (r+1) => w j.succ
      let A := ∏ j, h 0 t (w' j)
      have hA : 0 ≤ A := prod_nonneg fun _ _ => hp _ _ ht _
      have h0 := hp 0 t ht (w 0)
      rw [wordSeries,Fin.prod_univ_succ,Fin.prod_univ_succ (fun j => h 0 t (w j)),cut_mul]
      change fall δ t ^ (r+1) * |∑ j ∈ range (l+1),
        coeff j (p (w 0)) * cut (l-j+1) (wordSeries p w')| ≤ h 0 t (w 0) * A
      apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg hx.le _)).trans
      rw [mul_sum]
      apply le_trans _ (mul_le_of_le_one_left (mul_nonneg h0 hA) (geometric hδ hc ht (l+1)))
      rw [mul_sum (range (l+1)) (fun j => tol δ c t ^ j),sum_mul]
      apply sum_le_sum
      intro j _
      have he : |coeff j (p (w 0))| ≤ tol δ c t ^ j * h 0 t (w 0) := by
        simp only [p,series,coeff_mk,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
          abs_of_nonneg (hp j t ht _)]
        exact ratio_pow hr ht hf _ _
      rw [abs_mul,pow_succ]
      have h1 := mul_le_mul he (ih w' (l-j+1)) (mul_nonneg (pow_nonneg hx.le _) (abs_nonneg _))
        (mul_nonneg (pow_nonneg hf _) h0)
      simp only [p,A,w',wordSeries] at h1 ⊢
      linarith only [mul_le_mul_of_nonneg_left h1 hx.le]

#print axioms Series
#print axioms cut
#print axioms cut_X
#print axioms cut_aux
#print axioms cut_mul
#print axioms series
#print axioms velocity
#print axioms SeriesDeriv
#print axioms SeriesDeriv.mul
#print axioms series_deriv
#print axioms product_deriv
#print axioms cut_deriv
#print axioms alternating_bound
#print axioms cut_bound
#print axioms geometric
#print axioms wordSeries
#print axioms word_bound

end
end
end FisherKPP.Physical
