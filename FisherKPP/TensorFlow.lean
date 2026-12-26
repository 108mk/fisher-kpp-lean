module

public import FisherKPP.TensorSeries
public import FisherKPP.ShiftDefect
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import all FisherKPP.DirectDefect

/-!
# Identification with the finite Carleman flow
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.GridSpectrum FisherKPP.ShiftedPower
namespace FisherKPP.Physical
public section
noncomputable section


open PowerSeries FisherKPP.LiftedGenerator
open FisherKPP.DirectDefect (flow)
variable {n r N : ℕ} {D a b c t : ℝ}

@[expose] def replaceSite (i : Fin (r+1)) (w : Word n (r+1)) (j : Fin n) : Word n (r+1) :=
  insertAt n i (j, ((insertAt n i).symm w).2)

private theorem replace_product (p : Fin n → Series) (w : Word n (r+1)) (i : Fin (r+1)) (j : Fin n) :
    wordSeries p (replaceSite i w j) = p j * ∏ l ∈ univ.erase i, p (w l) := by
  rw [wordSeries,← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · exact congrArg p (Fin.insertNth_apply_same (α := fun _ => Fin n) i j (i.removeNth w))
  · apply prod_congr rfl
    intro l hl
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (mem_erase.mp hl).1
    exact congrArg p (Fin.insertNth_apply_succAbove (α := fun _ => Fin n) i j (i.removeNth w) k)

private theorem duplicate_product (p : Fin n → Series) (w : Word n r) (i : Fin r) :
    wordSeries p (duplicate i w) = p (w i) * wordSeries p w := by
  rw [wordSeries,Fin.prod_univ_succAbove _ i.castSucc]
  congr 1
  · exact congrArg p (Fin.insertNth_apply_same (α := fun _ => Fin n) _ _ w)
  · exact prod_congr rfl fun j _ => congrArg p
      (Fin.insertNth_apply_succAbove (α := fun _ => Fin n) i.castSucc (w i) w j)

private theorem cut_sum {ι : Type*} [Fintype ι] (k : ℕ) (p : ι → Series) :
    cut k (∑ i, p i) = ∑ i, cut k (p i) := by
  simp only [cut,map_sum]
  rw [sum_comm]

private theorem slot_velocity (D a b : ℝ) (p : Fin n → Series)
    (w : Word n (r+1)) (i : Fin (r+1)) (k : ℕ) :
    cut (k+1) (velocity D a b p (w i) * ∏ j ∈ univ.erase i, p (w j)) =
    (∑ j, entry D a (w i) j * cut (k+1) (wordSeries p (replaceSite i w j))) -
      b * cut k (wordSeries p (duplicate i w)) := by
  have he : wordSeries p (duplicate i w) =
      p (w i) * (p (w i) * ∏ j ∈ univ.erase i, p (w j)) := by
    rw [duplicate_product, mul_prod_erase _ (fun j => p (w j)) (mem_univ i)]
    rfl
  rw [velocity, sub_mul, sum_mul, he]
  simp only [mul_assoc,replace_product]
  have hs (d : ℕ) (p q : Series) : cut d (p-q) = cut d p - cut d q := by
    simp only [cut,map_sub,sum_sub_distrib]
  have hm (d : ℕ) (a : ℝ) (p : Series) : cut d (C a * p) = a * cut d p := by
    simp only [cut,coeff_C_mul,mul_sum]
  simp only [hs,cut_sum,hm,cut_X]

@[expose] def polynomialLift (N : ℕ) (p : Fin n → Series) : Lift ℂ n N :=
  WithLp.toLp 2 fun j => WithLp.toLp 2 fun w => (cut (N-j.val) (wordSeries p w) : ℂ)

@[expose] def initial (N : ℕ) (c : ℝ) (v : Sites ℝ n) : Lift ℂ n N :=
  WithLp.toLp 2 fun _ => WithLp.toLp 2 fun w => ((∏ i, c * v (w i) : ℝ) : ℂ)

private theorem tensor_sum {ι : Type*} [Fintype ι] (z : ι → Tensor ℂ n r) (w : Word n r) :
    (∑ i, z i) w = ∑ i, z i w := map_sum (PiLp.projₗ (𝕜 := ℝ) (p := 2)
      (β := fun _ : Word n r => ℂ) w) z univ

variable [NeZero n]
private theorem diag_slot (hD : 0 < D) (a : ℝ) (p : Fin n → Series) (j : Fin N)
    (w : Word n (j.val+1)) (i : Fin (j.val+1)) :
    inSlot (gridSite n hD a) i (polynomialLift N p j) w =
      (↑(∑ l, entry D a (w i) l * cut (N-j.val) (wordSeries p (replaceSite i w l))) : ℂ) := by
  change (∑ l, entry D a (w i) l • polynomialLift N p j (replaceSite i w l)) = _
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.real_smul]
  rfl

omit [NeZero n] in
private theorem upper_slot (c δ : ℝ) (p : Fin n → Series) (j : Fin N)
    (w : Word n (j.val+1)) :
    upperPart c δ (polynomialLift N p) j w =
      (↑(-(c*δ) * ∑ i, cut (N-(j.val+1)) (wordSeries p (duplicate i w))) : ℂ) := by
  by_cases hj : j.val+1 < N
  · rw [upper_next _ _ _ j hj,tensorUpper,LinearMap.smul_apply,LinearMap.sum_apply,
      PiLp.smul_apply,tensor_sum,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sum]
    rfl
  · have he : j.val+1 = N := by omega
    rw [upper_last _ _ _ j he,show N-(j.val+1) = 0 by omega]
    simp [cut]

theorem velocity_row (hD : 0 < D) (a c : ℝ) (p : Fin n → Series) (j : Fin N)
    (w : Word n (j.val+1)) :
    A hD a c (polynomialLift N p) j w =
      (↑(cut (N-j.val) (∑ i, velocity D a (c*gap n D a) p (w i) *
        ∏ l ∈ univ.erase i, p (w l))) : ℂ) := by
  rw [A,LinearMap.add_apply,PiLp.add_apply,PiLp.add_apply,diag_apply,
    tensorDiagonal,LinearMap.sum_apply,tensor_sum,upper_slot,cut_sum]
  simp only [diag_slot]
  have he : N-j.val = N-(j.val+1)+1 := by omega
  rw [he]
  simp only [slot_velocity,sum_sub_distrib,← mul_sum]
  simp only [Complex.ofReal_add,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_neg,neg_mul,sub_eq_add_neg]

omit [NeZero n] in
private theorem lp_deriv {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {f : ℝ → PiLp 2 E} {y : PiLp 2 E}
    (hd : ∀ i, HasDerivAt (fun s => f s i) (y i) t) : HasDerivAt f y t := by
  have hh : HasDerivAt (fun s => (f s).ofLp) y.ofLp t := hasDerivAt_pi.mpr hd
  exact (PiLp.continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hh

theorem polynomial_deriv (hD : 0 < D) (a c : ℝ) (v : Sites ℝ n) (N : ℕ) (t : ℝ) :
    let h := jet D a (c*gap n D a) c v
    let y := fun s => polynomialLift N (series h s)
    HasDerivAt y (A hD a c (y t)) t := by
  intro h y
  apply lp_deriv
  intro j
  apply lp_deriv
  intro w
  unfold y
  rw [velocity_row]
  exact (cut_deriv (product_deriv univ (fun i s => series h s (w i))
    (fun i => velocity D a (c*gap n D a) (series h t) (w i))
    (fun i => series_deriv D a (c*gap n D a) c v t (w i))) _).ofReal_comp

theorem initial_data (D a b c : ℝ) (v : Sites ℝ n) (N : ℕ) :
    polynomialLift N (series (jet D a b c v) 0) = initial N c v := by
  have he (i : Fin n) : series (jet D a b c v) 0 i = C (c*v i) := by
    ext k
    cases k with
    | zero => simp only [series,coeff_mk,zero_jet,pow_zero,one_mul,coeff_zero_C]
    | succ k => simp [series,jet_zero]
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro w
  change (↑(cut (N-j.val) (wordSeries (series (jet D a b c v) 0) w)) : ℂ) = _
  simp only [cut,wordSeries,he,← map_prod,coeff_C,sum_ite_eq',mem_range,
    ite_eq_left (show 0 < N-j.val by omega)]
  rfl

omit [NeZero n] in
theorem identify {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Module.End ℝ E) (y : ℝ → E) (hd : ∀ s, HasDerivAt y (L (y s)) s) (t : ℝ) :
    flow L t (y 0) = y t := by
  let f := fun s => flow L (t-s) (y s)
  have hf (s) : HasDerivAt f 0 s := by
    convert (((FisherKPP.DirectDefect.flow_deriv L (t-s)).scomp s
      ((hasDerivAt_id' s).const_sub t)).clm_apply (hd s)) using 1 <;> try rfl
    change 0 = (-(1:ℝ)) • flow L (t-s) (L (y s)) + flow L (t-s) (L (y s))
    rw [neg_smul,one_smul,neg_add_cancel]
  have he := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) 0 t
  simpa only [f,sub_zero,sub_self,FisherKPP.DirectDefect.flow_zero] using he

/-- Exact identification for the shifted generator, including every order. -/
theorem flow_formula (hD : 0 < D) (a c : ℝ) (v : Sites ℝ n) (N : ℕ) (t : ℝ) :
    flow (H hD a c) t (initial N c v) =
      exp (gap n D a*t) • polynomialLift N (series (jet D a (c*gap n D a) c v) t) := by
  let y := fun s => polynomialLift N (series (jet D a (c*gap n D a) c v) s)
  have he := identify (A hD a c) y (polynomial_deriv hD a c v N) t
  unfold y at he
  rw [initial_data] at he
  have h := FisherKPP.ShiftRobustness.shifted_flow
    (A (n := n) (W := ℂ) (N := N) hD a c) (-(gap n D a)) t
  rw [neg_smul,sub_neg_eq_add,neg_mul_neg,mul_comm t] at h
  rw [H,h,smul_apply,he]

#print axioms replaceSite
#print axioms replace_product
#print axioms duplicate_product
#print axioms cut_sum
#print axioms slot_velocity
#print axioms polynomialLift
#print axioms initial
#print axioms tensor_sum
#print axioms diag_slot
#print axioms upper_slot
#print axioms velocity_row
#print axioms lp_deriv
#print axioms polynomial_deriv
#print axioms initial_data
#print axioms identify
#print axioms flow_formula

end
end
end FisherKPP.Physical
