module

public import FisherKPP.TensorFlow
import all FisherKPP.GridDynamics

/-!
# Size of the physical trajectory
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.GridSpectrum FisherKPP.ShiftedPower
namespace FisherKPP.Physical
public section
noncomputable section


open FisherKPP.LiftedGenerator FisherKPP.Stages
open FisherKPP.DirectDefect (flow)
variable {n N r : ℕ} {D a c t : ℝ} {v : Sites ℝ n} {u : Curve n}

@[expose] def embed (z : FieldAt n) : Sites ℂ n := WithLp.toLp 2 fun i => (z i : ℂ)

theorem tensor_square (v : Sites ℝ n) (c : ℝ) (r : ℕ) :
    (∑ w : Word n r, (∏ i, c * v (w i)) ^ 2) = ((c*‖v‖)^r)^2 := by
  simp only [← prod_pow,← Fintype.prod_sum (fun _ : Fin r => fun j : Fin n => (c*v j)^2)]
  rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm,pow_mul,mul_pow,
    PiLp.norm_sq_eq_of_L2]
  simp only [mul_pow,← mul_sum,Real.norm_eq_abs,sq_abs]

private theorem lift_sum (N : ℕ) (c : ℝ) :
    (∑ i : Fin N, (c^(i.val+1))^2) = (c*liftCost (c^2) N)^2 := by
  rw [mul_pow,liftCost,Real.sq_sqrt (sum_nonneg fun _ _ => by positivity),
    ← Fin.sum_univ_eq_sum_range (fun i => (c^2)^i),mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [pow_succ' c i.val,mul_pow,← pow_mul,← pow_mul c 2 i.val,Nat.mul_comm i.val]

theorem norm_initial (N : ℕ) (hc : 0 < c) (hv : ‖v‖ = 1) :
    ‖initial N c v‖ = c * liftCost (c^2) N := by
  have h : 0 ≤ c * liftCost (c^2) N := by unfold liftCost; positivity
  apply (sq_eq_sq₀ (norm_nonneg _) h).mp
  rw [PiLp.norm_sq_eq_of_L2,← lift_sum]
  apply sum_congr rfl
  intro j _
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [initial,PiLp.toLp_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [tensor_square,hv,mul_one]

variable [NeZero n]

@[expose] def trajectory (hD : 0 < D) (a c : ℝ) (N : ℕ) (v : Sites ℝ n) (t : ℝ) :=
  flow (H hD a c) t (initial N c v)

theorem block_point (hD : 0 < D) (hc : 0 < c) (hc1 : c^2 ≤ 1) (hδ : 0 < gap n D a)
    (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1) (ht : 0 ≤ t) (j : Fin N) (w : Word n (j.val+1)) :
    ‖trajectory hD a c N v t j w‖ ≤ ∏ l, c * heat D a t v (w l) := by
  let δ := gap n D a
  let h := jet D a (c*δ) c v
  obtain ⟨hp,_,hr⟩ := jet_bounds hD hc hδ hv hv1
  have hw := word_bound hp hr hδ hc1 ht j.val w (N-j.val)
  have he : ∏ l, h 0 t (w l) =
      fall δ t ^ (j.val+1) * ∏ l, c * heat D a t v (w l) := by
    unfold h
    simp only [jet,linear_heat,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,fall,δ]
  rw [trajectory,flow_formula,PiLp.smul_apply,PiLp.smul_apply,norm_smul,
    Real.norm_of_nonneg (exp_pos _).le]
  simp only [polynomialLift,PiLp.toLp_apply,Complex.norm_real,Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < fall δ t from exp_pos _) (j.val+1))
  conv_lhs => rw [← mul_assoc,pow_succ, mul_assoc _ (fall _ _) (exp _),
    show fall δ t * exp (gap n D a*t) = 1 by
      rw [fall,← exp_add]; exact (congrArg exp (neg_add_cancel _)).trans exp_zero, mul_one]
  exact hw.trans_eq he

theorem block_norm (hD : 0 < D) (hc : 0 < c) (hc1 : c^2 ≤ 1) (hδ : 0 < gap n D a)
    (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1) (ht : 0 ≤ t) (j : Fin N) :
    ‖trajectory hD a c N v t j‖ ≤ (c * ‖heat D a t v‖)^(j.val+1) ∧
    ‖trajectory hD a c N v t j‖ ≤ c^(j.val+1) * ‖heat D a t v‖ := by
  have hu : ‖heat D a t v‖ ≤ ‖heat D a 0 v‖ := decay hD a v ht
  rw [heat_zero,hv1] at hu
  have h : ‖trajectory hD a c N v t j‖ ≤ (c * ‖heat D a t v‖)^(j.val+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2,← tensor_square]
    exact sum_le_sum fun w _ => pow_le_pow_left₀ (norm_nonneg _)
      (block_point hD hc hc1 hδ hv hv1 ht j w) 2
  refine ⟨h,h.trans ?_⟩
  rw [mul_pow,pow_succ ‖_‖]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)) (by positivity)

theorem trajectory_norm (hD : 0 < D) (hc : 0 < c) (hc1 : c^2 ≤ 1) (hδ : 0 < gap n D a)
    (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1) (ht : 0 ≤ t) (N : ℕ) :
    ‖trajectory hD a c N v t‖ ≤ c * liftCost (c^2) N * ‖heat D a t v‖ := by
  apply le_of_sq_le_sq _ (by unfold liftCost; positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,← lift_sum,sum_mul]
  apply sum_le_sum
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (block_norm hD hc hc1 hδ hv hv1 ht j).2 2

@[expose] def target (δ : ℝ) (u : Curve n) (t : ℝ) := exp (δ*t) • embed (u t)

private theorem first_site [NeZero N] (hD : 0 < D) (a c : ℝ) (v : Sites ℝ n) (t : ℝ) (i : Fin n) :
    project (trajectory hD a c N v t) i =
      exp (gap n D a*t) •
        (↑(∑ k ∈ range N, (-1:ℝ)^k * jet D a (c*gap n D a) c v k t i) : ℂ) := by
  change trajectory hD a c N v t 0 (letter n i) = _
  rw [trajectory,flow_formula]
  change exp (gap n D a*t) • (↑(cut N (wordSeries
    (series (jet D a (c*gap n D a) c v) t) (letter n i))) : ℂ) = _
  simp only [wordSeries,Fin.prod_univ_one,cut,series,PowerSeries.coeff_mk]
  rfl

omit [NeZero n] in
private theorem site_norm {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x : Sites E n} {y : Sites F n} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, ‖x i‖ ≤ b * ‖y i‖) : ‖x‖ ≤ b * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

theorem signal [NeZero N] (hD : 0 < D) (hc : 0 < c) (hc1 : c^2 ≤ 1)
    (hδ : 0 < gap n D a) (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1)
    (e : Solution D a (c*gap n D a) c v u) (ht : 0 ≤ t) :
    let δ := gap n D a
    let z := target δ u t
    c * ‖heat D a t v‖ / (1+c^2) ≤ ‖z‖ ∧ ‖z‖ ≤ c * ‖heat D a t v‖ ∧
    ‖project (trajectory hD a c N v t) - z‖ ≤ tol δ c t ^ N * ‖z‖ := by
  intro δ z
  have hf := tol_bounds hδ hc1 ht
  have hE : 0 < exp (δ*t) := exp_pos _
  have point (i : Fin n) :
      c * ‖heat D a t v i‖ ≤ (1+c^2)*‖z i‖ ∧ ‖z i‖ ≤ c * ‖heat D a t v i‖ ∧
      ‖(project (trajectory hD a c N v t) - z) i‖ ≤ tol δ c t ^ N * ‖z i‖ := by
    obtain ⟨h0,h1,h2,h3⟩ := site_bounds hD hc hc1 hδ hv hv1 e ht i N
    have h4 : exp (δ*t) * jet D a (c*δ) c v 0 t i = c * heat D a t v i := by
      rw [jet,linear_heat,← mul_assoc,← exp_add]
      change exp (δ*t+ -(δ*t)) * _ = _
      rw [add_neg_cancel,exp_zero,one_mul]
    have h5 := (mul_le_mul_of_nonneg_left h1 hE.le).trans_eq h4
    have h6 : 0 ≤ heat D a t v i :=
      nonneg_of_mul_nonneg_right ((mul_nonneg hE.le h0).trans h5) hc
    have hz : ‖z i‖ = exp (δ*t) * u t i := by
      change ‖exp (δ*t) • (u t i : ℂ)‖ = _
      rw [norm_smul,Real.norm_of_nonneg hE.le,Complex.norm_real,Real.norm_of_nonneg h0]
    rw [hz,Real.norm_of_nonneg h6]
    refine ⟨?_,h5,?_⟩
    · rw [← h4,mul_left_comm (1+c^2)]
      exact mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hf.2.1) h0)) hE.le
    · rw [PiLp.sub_apply,first_site]
      change ‖exp (δ*t) • (↑(_ : ℝ) : ℂ) - exp (δ*t) • (↑(u t i) : ℂ)‖ ≤ _
      rw [← smul_sub,← Complex.ofReal_sub,norm_smul,Real.norm_of_nonneg hE.le,
        Complex.norm_real,Real.norm_eq_abs,mul_left_comm (tol δ c t ^ N)]
      exact mul_le_mul_of_nonneg_left h3 hE.le
  refine ⟨?_,site_norm hc.le (fun i => (point i).2.1),
    site_norm (pow_nonneg hf.1 _) (fun i => (point i).2.2)⟩
  rw [div_le_iff₀ (by positivity),mul_comm ‖z‖]
  have h : ‖c • heat D a t v‖ ≤ (1+c^2) * ‖z‖ := by
    apply site_norm (by positivity)
    intro i
    rw [PiLp.smul_apply,norm_smul,Real.norm_of_nonneg hc.le]
    exact (point i).1
  rwa [norm_smul,Real.norm_of_nonneg hc.le] at h

#print axioms embed
#print axioms tensor_square
#print axioms lift_sum
#print axioms norm_initial
#print axioms trajectory
#print axioms block_point
#print axioms block_norm
#print axioms trajectory_norm
#print axioms target
#print axioms first_site
#print axioms site_norm
#print axioms signal

end
end
end FisherKPP.Physical
