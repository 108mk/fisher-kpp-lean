module

public import FisherKPP.ShiftProducts
import all FisherKPP.DirectDefect
import all FisherKPP.PoissonFour

/-!
# Theorem 11.3. Taylor response and rescaled products
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.TrialHistory FisherKPP.Stages FisherKPP.TaylorLocal
open FisherKPP.DirectDefect (flow)

namespace FisherKPP.ShiftRobustness
public section
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m k j n : ℕ} {T τ C z : ℝ} {H L X : Module.End ℝ E} {q : Seminorm ℝ E}

/-- Evaluate the nonnegative expansion at the scalar upper bound. -/
theorem polynomial_majorant (k j : ℕ) (z : ℝ) :
    ∑ a ∈ range (k-j+1), taylorCoeff k j a * (1+|z|)^a ≤ Real.exp |z| := by
  have h := Q_expansion (|z| • (1 : Module.End ℝ ℝ)) k j 1
  have he : V (|z| • (1 : Module.End ℝ ℝ)) = (1+|z|) • (1 : Module.End ℝ ℝ) := by
    rw [V, add_smul, one_smul]
  simp only [he, Q, LinearMap.sum_apply, LinearMap.smul_apply, smul_pow, one_pow,
    one_apply_eq_self, smul_eq_mul, mul_one] at h
  rw [← h]
  apply le_trans _ (Real.sum_le_exp_of_nonneg (abs_nonneg z) (k-j+1))
  apply sum_le_sum
  intro i _
  have hf : (j.factorial:ℝ) * i.factorial ≤ (j+i).factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add j i)
  rw [taylorWeight, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ |z|^i)]

theorem shifted_Q (hb : PowerBound X C) (he : L = X + z • 1)
    (hj : j ≤ k) (v : E) : dagger X (Q L k j v) ≤ Real.exp |z| * dagger X v := by
  have hq (w : E) : 0 ≤ dagger X w := (norm_nonneg _).trans (norm_le_dagger hb w)
  have hpow (a : ℕ) : dagger X ((V L ^ a) v) ≤ (1+|z|)^a * dagger X v := by
    induction a with
    | zero => simp
    | succ a ih =>
      let w := (V L ^ a) v
      have h1 : V L w = V X w + z • w := by
        simp only [he, V, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, add_assoc]
      rw [pow_succ', mul_apply_eq_comp, h1]
      have hu := dagger_power hb 1 w
      rw [pow_one] at hu
      apply ciSup_le
      intro i
      rw [map_add, map_smul]
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs]
      apply (add_le_add ((orbit_le hb i _).trans hu)
        (mul_le_mul_of_nonneg_left (orbit_le hb i w) (abs_nonneg z))).trans
      have h2 := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1+|z|)
      rw [pow_succ']
      unfold w
      linarith only [h2]
  have hc := (taylorEndpoint_coefficients hj).1
  apply ciSup_le
  intro i
  rw [Q_expansion, map_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (polynomial_majorant k j z) (hq v))
  rw [sum_mul]
  refine sum_le_sum fun a ha => ?_
  rw [map_smul, norm_smul, Real.norm_of_nonneg (hc a ha), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((orbit_le hb i _).trans (hpow a)) (hc a ha)

theorem shifted_endpoint (hb : PowerBound X C) (he : τ • H = X + z • 1)
    (hc : 0 ≤ C) (k : ℕ) (v : E) (g : ℕ → E) :
    dagger X (endpoint .taylor k v g) ≤ Real.exp |z| *
      (Real.sqrt 2 * C * block k v (auxRow .taylor k τ H v g)) := by
  let f := TaylorLocal.join v (auxRow .taylor k τ H v g)
  let K := Real.exp |z| * C
  have hK : 0 ≤ K := mul_nonneg (Real.exp_pos _).le hc
  rw [endpoint_response]
  apply ciSup_le
  intro i
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ range (k+1), K * (|b j| * ‖f j‖) := by
      refine sum_le_sum fun j hj => ?_
      rw [map_smul, norm_smul, Real.norm_eq_abs, mul_left_comm K]
      have hq := shifted_Q hb he (Nat.le_of_lt_succ (mem_range.mp hj)) (f j)
      have hu := (orbit_le hb i _).trans (hq.trans
        (mul_le_mul_of_nonneg_left (dagger_le hb _) (Real.exp_pos _).le))
      rw [← mul_assoc] at hu
      exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
    _ ≤ K * Real.sqrt (∑ j ∈ range (k+1), b j ^ 2) * Real.sqrt (∑ j ∈ range (k+1), ‖f j‖^2) := by
      rw [← mul_sum, mul_assoc K]
      have ht := Real.sum_mul_le_sqrt_mul_sqrt (range (k+1)) (fun j => |b j|)
          (fun j => ‖f j‖)
      simp only [sq_abs] at ht
      exact mul_le_mul_of_nonneg_left ht hK
    _ ≤ _ := by
      unfold f
      have hr : 0 ≤ block k v (auxRow .taylor k τ H v g) := Real.sqrt_nonneg _
      rw [stack_energy, Real.sqrt_sq hr]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (weight_sum k)) hK) hr).trans_eq
        (by unfold K; ring1)

theorem taylor_window (hb : PowerBound X C) (he : τ • H = X + z • 1)
    (hc : 1 ≤ C) (ht : 0 ≤ T) (hz : (m:ℝ)*|z| ≤ T)
    (hs : ∀ v, ‖(τ • H) v‖ ≤ ‖v‖) (k : ℕ) :
    Nonempty (Window .taylor m k τ (Real.sqrt (40/3)*(Real.exp T*C))
      (Real.sqrt 2*(Real.exp T*C)) H (Stack E k)) := by
  apply window_of_response (Q (τ • H) k 0) (stackMap (τ • H) k)
  · intro v
    refine ⟨fun i => stage (τ • H) i v, homogeneous_endpoint τ H k v,
      (stackMap_norm _ _ _).symm, ?_⟩
    intro j hj _
    cases j with
    | zero => omega
    | succ i => exact homogeneous_rows τ H k v i
  intro v g
  let r := block k v (auxRow .taylor k τ H v g)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hc' := zero_le_one.trans hc
  constructor
  · apply (source_stack hs k v g).trans
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Real.sqrt_nonneg _)
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp ht) hc)) hr
  intro n hn
  let P := Q (τ • H) k 0
  let u := endpoint .taylor k v g
  have he' (i : ℕ) : dagger X ((P^i) u) ≤ Real.exp |z| ^ (i+1) * (Real.sqrt 2 * C * r) := by
    induction i with
    | zero =>
      rw [pow_zero, one_apply_eq_self, pow_one]
      exact shifted_endpoint hb he hc' k v g
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ' _ (i+1), mul_assoc]
      exact (shifted_Q hb he (Nat.zero_le k) _).trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
  have hg : Real.exp |z| ^ (n+1) ≤ Real.exp T := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (abs_nonneg z)).trans hz
  have hu : ‖(P^n) u‖ ≤ Real.sqrt 2*(Real.exp T*C)*r :=
    (norm_le_dagger hb _).trans ((he' n).trans ((mul_le_mul_of_nonneg_right hg
      (by positivity)).trans_eq (by ring1)))
  refine ⟨hu, ?_⟩
  rw [stackMap_norm]
  apply (homogeneous_stack hs k _).trans
  apply (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)).trans_eq
  rw [← mul_assoc, ← mul_assoc, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 20/3)]
  norm_num [r]

/-- Polynomial along the ray tX. -/
@[expose] def partialSum (X : Module.End ℝ E) (v : E) (k : ℕ) (t : ℝ) : E :=
  ∑ i ∈ range (k+1), (t^i / i.factorial) • (X^i) v

theorem partial_zero (X : Module.End ℝ E) (v : E) (k : ℕ) : partialSum X v k 0 = v := by
  rw [partialSum, sum_range_succ']
  simp

theorem partial_one (X : Module.End ℝ E) (v : E) (k : ℕ) :
    partialSum X v k 1 = Q X k 0 v := by
  simp [partialSum, Q, LinearMap.sum_apply, taylorWeight]

theorem partial_deriv (X : Module.End ℝ E) (v : E) (k : ℕ) (t : ℝ) :
    HasDerivAt (partialSum X v k)
      (X (partialSum X v k t) - (t^k / k.factorial) • (X^(k+1)) v) t := by
  induction k with
  | zero =>
    rw [show partialSum X v 0 = (fun _ => v) by funext x; simp [partialSum]]
    simpa using (hasDerivAt_const t v)
  | succ k ih =>
    have h1 : HasDerivAt (fun s : ℝ => s^(k+1) / ((k+1).factorial:ℝ))
        (t^k / (k.factorial:ℝ)) t := by
      convert ((hasDerivAt_pow (k+1) t).div_const ((k+1).factorial:ℝ)) using 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      field_simp
    have hstep (s : ℝ) : partialSum X v (k+1) s = partialSum X v k s +
        (s^(k+1) / ((k+1).factorial:ℝ)) • (X^(k+1)) v := sum_range_succ _ _
    simp_rw [show partialSum X v (k+1) = fun s => partialSum X v k s +
        (s^(k+1) / ((k+1).factorial:ℝ)) • (X^(k+1)) v from funext hstep]
    rw [map_add, map_smul, ← mul_apply_eq_comp, ← pow_succ', add_sub_cancel_right]
    have hd := ih.add (h1.smul_const ((X^(k+1)) v))
    rw [sub_add_cancel] at hd
    exact hd

variable [FiniteDimensional ℝ E]

private theorem weighted_deriv (X : Module.End ℝ E) (v : E) (k : ℕ)
    (p : E →L[ℝ] ℝ) (t : ℝ) :
    HasDerivAt (fun u => p (flow (-X) (u-1) (partialSum X v k u)))
      (p (flow (-X) (t-1) (-((t^k / k.factorial) • (X^(k+1)) v)))) t := by
  have he := ((DirectDefect.flow_deriv (-X) _).scomp t ((hasDerivAt_id' t).sub_const 1)).clm_apply
    (partial_deriv X v k t)
  apply p.hasFDerivAt.comp_hasDerivAt t
  convert he using 1 <;> try rfl
  change flow (-X) (t-1) _ = (1:ℝ) • flow (-X) (t-1)
    ((-X) (partialSum X v k t)) + flow (-X) (t-1) _
  rw [one_smul, LinearMap.neg_apply, map_neg, map_neg, map_sub]
  abel

/-- Transport the ray polynomial backwards through the exact solution.
After scalar projection the only surviving derivative is the omitted term. -/
theorem taylor_defect (h : -X = L - z • 1)
    (hf : ∀ t : ℝ, t ≤ 0 → ∀ v, q (flow L t v) ≤ q v)
    (hz : Real.exp |z| ≤ 8/7) (v : E) (k : ℕ) :
    q (Real.exp (-z) • Q X k 0 v - flow L (-1) v) ≤
      (8/7 / ((k+1).factorial:ℝ)) * q ((X^(k+1)) v) := by
  let w := (X^(k+1)) v
  obtain ⟨p,hp,hp'⟩ := DirectDefect.support q (Real.exp (-z) • Q X k 0 v - flow L (-1) v)
  let f := fun t => Real.exp (-z) * p (flow (-X) (t-1) (partialSum X v k t))
  let d := fun t => Real.exp (-z) * p (flow (-X) (t-1) (-((t^k / k.factorial) • w)))
  let b := (8/7 / (k.factorial:ℝ)) * q w
  have hd (t : ℝ) : HasDerivAt f (d t) t := (weighted_deriv X v k p t).const_mul _
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have he : f 1 - f 0 = q (Real.exp (-z) • Q X k 0 v - flow L (-1) v) := by
    unfold f
    rw [sub_self, DirectDefect.flow_zero, partial_one, partial_zero, zero_sub, h, shifted_flow,
      smul_apply, map_smul, smul_eq_mul, ← mul_assoc, ← Real.exp_add,
      show -z + -(-1:ℝ)*z = 0 by ring1, Real.exp_zero, one_mul, ← hp, map_sub, map_smul, smul_eq_mul]
  rw [← he]
  have hφ : Continuous (fun t : ℝ => t^k * b) := (continuous_id.pow _).mul continuous_const
  calc
    _ ≤ ∫ t in (0:ℝ)..1, t^k * b := by
      refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one hc.continuousOn
        (fun x _ => (hd x).hasDerivWithinAt) hφ.integrableOn_Icc ?_
      intro t ht
      have ht0 := ht.1.le
      have ht1 := ht.2.le
      have hs : Real.exp (-z) * Real.exp (-(t-1)*z) ≤ 8/7 := by
        rw [← Real.exp_add, show -z + -(t-1)*z = t*(-z) by ring1]
        apply le_trans _ hz
        rw [Real.exp_le_exp]
        exact (mul_le_mul_of_nonneg_left (neg_le_abs z) ht0).trans
          (mul_le_of_le_one_left (abs_nonneg _) ht1)
      unfold d
      apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hp' _)) (Real.exp_pos _).le).trans
      rw [h, shifted_flow, smul_apply, map_smul_eq_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← mul_assoc]
      apply (mul_le_mul hs (hf _ (sub_nonpos.mpr ht1) _) (apply_nonneg _ _) (by norm_num)).trans
      rw [map_neg_eq_map, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
      unfold b
      exact le_of_eq (by ring1)
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, integral_pow, one_pow,
        zero_pow (by omega : k+1 ≠ 0), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      unfold b w
      field_simp
      ring1

private def remainderBudget (i : ℕ) : ℝ :=
  if i < 3 then 5 - i else 10 / (2*i - 1)

private theorem budget_step (i : ℕ) : 0 ≤ remainderBudget i ∧
    (if i < 3 then (1:ℝ) else Real.sqrt 24 / (i:ℝ)^2) ≤
      remainderBudget i - remainderBudget (i+1) := by
  by_cases hi : i < 3
  · interval_cases i <;> norm_num [remainderBudget]
  have hh : (3:ℝ) ≤ i := by exact_mod_cast Nat.le_of_not_gt hi
  have hp : 0 < (i:ℝ) := by linarith
  have hl : 0 < 2*(i:ℝ) - 1 := by linarith
  have hu : 0 < 2*((i:ℝ)+1) - 1 := by linarith
  simp only [remainderBudget, ite_eq_right hi, ite_eq_right (show ¬ i+1 < 3 by omega), Nat.cast_succ]
  refine ⟨by positivity, ?_⟩
  apply le_trans (div_le_div_of_nonneg_right (show Real.sqrt 24 ≤ 5 by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (sq_nonneg (i:ℝ)))
  rw [div_sub_div _ _ hl.ne' hu.ne', div_le_div_iff₀ (by positivity) (mul_pos hl hu)]
  linarith

@[expose] def exactStep (L : Module.End ℝ E) := (flow L (-1)).toLinearMap

theorem exact_power (L : Module.End ℝ E) (i : ℕ) (v : E) :
    (exactStep L ^ i) v = flow L (-(i:ℝ)) v := by
  let := FiniteDimensional.completeSpace ℝ E
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) :=
    NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  have he : (flow L (-1)) ^ i = flow L (-(i:ℝ)) := by
    rw [flow, flow, ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_neg_one]
  rw [← he, ← PoissonFour.pow_apply (exactStep L)]
  rfl

theorem taylor_smoothing (hb : PowerBound (-L) C) (hl : ∀ x, ‖L x‖ ≤ ‖x‖)
    (hc : 1 ≤ C) (n : ℕ) (v : E) :
    ∑ i ∈ range n, PoissonFour.orbitNorm hb ((L^4) ((exactStep L ^ i) v)) ≤
      5 * PoissonFour.orbitNorm hb v := by
  let p := PoissonFour.orbitNorm hb
  have h0 := PoissonFour.admissible (q := p) hc
    (norm_le_dagger hb) (dagger_le hb) (PoissonFour.orbit_shift hb) (PoissonFour.orbit_generator hb hl)
  have step (i : ℕ) : p ((L^4) ((exactStep L ^ i) v)) ≤
      (remainderBudget i - remainderBudget (i+1)) * p v := by
    rw [exact_power]
    apply le_trans _ (mul_le_mul_of_nonneg_right (budget_step i).2 (apply_nonneg _ _))
    split
    · rw [one_mul]
      exact (iterate h0.contract 4 _).trans (h0.propagate _ (by simp) _)
    · have hi : 0 < (i:ℝ) := Nat.cast_pos.mpr (by omega)
      exact (PoissonFour.dagger_smoothing hb hl hi v).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (apply_nonneg p _))
  apply (sum_le_sum (s := range n) fun i _ => step i).trans
  rw [← sum_mul, sum_range_sub']
  exact mul_le_mul_of_nonneg_right ((sub_le_self _ (budget_step n).1).trans_eq
    (by norm_num [remainderBudget])) (apply_nonneg p _)

/-- Endpoint error for every prefix through the full time horizon. -/
theorem taylor_products (hc : 1 ≤ C) (hb : PowerBound (-L) C) (he : -X = L - z • 1)
    (hl : ∀ w, ‖L w‖ ≤ ‖w‖) (hx : ∀ w, ‖X w‖ ≤ ‖w‖)
    (hk : 4 ≤ k) (hz : (m:ℝ)*|z| ≤ 1/8) (hn : n ≤ m) (v : E) :
    ‖((Real.exp (-z) • Q X k 0)^n) v - (exactStep L ^ n) v‖ ≤
      7 / ((k+1).factorial:ℝ) * (C * ‖v‖) := by
  cases n with
  | zero => simp; positivity
  | succ n =>
    let p := PoissonFour.orbitNorm hb
    have h0 := PoissonFour.admissible (q := p) hc
      (norm_le_dagger hb) (dagger_le hb) (PoissonFour.orbit_shift hb) (PoissonFour.orbit_generator hb hl)
    have h1 : Real.exp |z| ≤ 8/7 := by
      have hh := mul_le_mul_of_nonneg_right
        (show (1:ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega)) (abs_nonneg z)
      simpa [growth] using (growth_bounds (T := 1) (ζ := z) zero_lt_one
        (hh.trans hz)).2
    have h2 := orbit_perturbed hb he (fun w => by simpa only [LinearMap.neg_apply, norm_neg] using hx w)
    have h3 (w : E) : p (X w) ≤ p w := by
      simpa only [LinearMap.neg_apply, map_neg_eq_map] using h2 w
    have hy (w : E) : p (exactStep L w) ≤ p w := h0.propagate _ (by norm_num) w
    have hs (i : ℕ) (hi : i ≤ m) (w : E) :
        ∑ j ∈ range i, p (((-X)^4) ((exactStep L ^ j) w)) ≤ 11/2 * p w := by
      apply (perturbed_sum he h2 h0.contract hy (taylor_smoothing hb hl hc i) w).trans
      apply mul_le_mul_of_nonneg_right _ (apply_nonneg _ _)
      linarith only [hz, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i:ℝ) ≤ m) (abs_nonneg z)]
    let b : ℝ := 8/7 / ((k+1).factorial:ℝ)
    have hb' : 0 ≤ b := by unfold b; positivity
    have hd (w : E) : p ((Real.exp (-z) • Q X k 0 : Module.End ℝ E) w - exactStep L w) ≤
        b * p (((-X)^4) w) := by
      apply (taylor_defect he h0.propagate h1 w k).trans
      apply mul_le_mul_of_nonneg_left _ hb'
      rw [show X^(k+1) = X^(k+1-4)*X^4 by rw [← pow_add, Nat.sub_add_cancel (by omega)],
        show (-X)^4 = X^4 by rw [show 4 = 2*2 by rfl, pow_mul, pow_mul, neg_sq]]
      exact iterate h3 _ _
    have hK : 11/10*b*(11/2) ≤ 1/10 := by
      have hf : (120:ℝ) ≤ (k+1).factorial := by
        exact_mod_cast (show 120 ≤ (k+1).factorial from Nat.factorial_le (by omega : 5 ≤ k+1))
      unfold b
      field_simp
      linarith only [hf]
    have hp := (telescope (q := p) (P := fun _ => Real.exp (-z) • Q X k 0)
      (Y := fun _ => exactStep L) hb' hK (fun _ => hy) hs (fun _ => hd) hn 0 v).1
    rw [pow_succ', pow_succ']
    apply (norm_le_dagger hb _).trans
    apply hp.trans
    apply mul_le_mul _ (dagger_le hb v) (apply_nonneg p _) (by positivity)
    unfold b
    field_simp
    norm_num

#print axioms polynomial_majorant
#print axioms shifted_Q
#print axioms shifted_endpoint
#print axioms taylor_window
#print axioms partialSum
#print axioms partial_zero
#print axioms partial_one
#print axioms partial_deriv
#print axioms weighted_deriv
#print axioms taylor_defect
#print axioms remainderBudget
#print axioms budget_step
#print axioms exactStep
#print axioms exact_power
#print axioms taylor_smoothing
#print axioms taylor_products

end
end
end FisherKPP.ShiftRobustness
