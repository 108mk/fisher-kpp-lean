module

public import FisherKPP.ShiftPath

/-!
# Theorem 11.3. First block, normalization and uniform terminal copies
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.TrialHistory FisherKPP.Stages FisherKPP.Theorem11_2
open scoped RealInnerProductSpace
namespace FisherKPP.ShiftRobustness
public section
noncomputable section

variable {s : Scheme} {m d N : ℕ} {τ C ζ T R ε α₀ : ℝ}

section Directions
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

@[expose] def direction (x : V) := ‖x‖⁻¹ • x

theorem positive_scale {a : ℝ} (ha : 0 < a) (x : V) :
    direction (a • x) = direction x := by
  rw [direction, direction, norm_smul, Real.norm_of_nonneg ha.le, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

theorem direction_identity {x y : V} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖x-y‖^2 = (‖x‖-‖y‖)^2 + ‖x‖*‖y‖*‖direction x - direction y‖^2 := by
  rw [direction, direction, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hx).le, Real.norm_of_nonneg (inv_pos.mpr hy).le,
    real_inner_smul_left, real_inner_smul_right, inv_mul_cancel₀ hx.ne', inv_mul_cancel₀ hy.ne']
  field_simp
  ring1

theorem direction_close {x y : V} (hy : 0 < ‖y‖) (he : 0 < ε) (he1 : ε ≤ 1)
    (hd : ‖x-y‖ ≤ 5*ε/16 * ‖y‖) :
    ‖y‖/2 ≤ ‖x‖ ∧ ‖direction x - direction y‖ ≤ ε/2 := by
  have hl : ‖y‖/2 ≤ ‖x‖ := by
    have h := norm_le_norm_sub_add y x
    rw [norm_sub_rev] at h
    linarith only [hd, h, mul_le_mul_of_nonneg_right he1 hy.le, hy]
  have hx := lt_of_lt_of_le (half_pos hy) hl
  refine ⟨hl, ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < ‖y‖^2/2 by positivity)
  calc
    _ ≤ ‖x‖ * ‖y‖ * ‖direction x - direction y‖^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right hl hy.le]) (sq_nonneg _)
    _ ≤ ‖x-y‖^2 := by
      rw [direction_identity hx hy]
      exact le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ _ := (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans (by
      linarith only [sq_nonneg (ε * ‖y‖)])

end Directions

theorem truncation (hr : 0 < R) (hr1 : R < 1) (he : 0 < ε) :
    R^(order R ε) ≤ ε/8 := by
  have hl := Real.log_pos ((one_lt_div hr).mpr hr1)
  have hu := (div_le_iff₀ hl).mp (Nat.le_ceil (Real.log (8/ε) / Real.log (1/R)))
  rw [one_div, Real.log_inv, Real.log_div (by norm_num) he.ne'] at hu
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_div he.ne' (by norm_num)]
  unfold order
  rw [one_div, Real.log_inv, Real.log_div (by norm_num) he.ne']
  linarith only [hu]

theorem degree_budget (h : eligible s (C^2*(1+R)/(ε*α₀)) d)
    (he : 0 < ε) (ha : 0 < α₀) (hr : 0 ≤ R) :
    err s d * C^2 * (1+R) ≤ 3*ε/16 * α₀ := by
  cases s with
  | taylor =>
    have hw := h.2
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hw
    rw [err, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hw, show 0 ≤ C^2 * (1+R) by positivity]
  | chebyshev =>
    have hw := h.2.2
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hw
    rw [err, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hw]

theorem degree_four (h : eligible s (C^2*(1+R)/(ε*α₀)) d) (hC : 1 ≤ C)
    (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α₀) (ha1 : α₀ ≤ 1) (hr : 0 ≤ R) :
    4 ≤ d := by
  cases s with
  | chebyshev => exact h.1
  | taylor =>
    by_contra hsmall
    have h3 : d = 3 := by have := h.1; omega
    have hw := h.2
    rw [h3, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hw
    norm_num [Nat.factorial] at hw
    have hu := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hC)
      (le_add_of_nonneg_right hr : 1 ≤ 1+R)
    linarith only [hu,hw,mul_le_mul he1 ha1 ha.le zero_le_one]

@[expose] def Z (C R : ℝ) := 8192*C*(1+R)

section Readout
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {H : Module.End ℝ E}
  {proj : E →ₗ[ℝ] V} {v : E} {u : V}

/-- cmp:signal and cmp:heat on the selected mesh. The decay sequence is
indexed from zero through m. The last value belongs to time T. -/
structure Simulation (s : Scheme) (m : ℕ) (τ R C α₀ : ℝ) (N : ℕ)
    (H : Module.End ℝ E) (proj : E →ₗ[ℝ] V) (v : E) (u : V) where
  decay : ℕ → ℝ
  target : V
  factor : ℝ
  positive : 0 < factor
  same : target = factor • u
  initial : ‖v‖ = Real.sqrt R * C
  signal : Real.sqrt R * decay m / (1+R) ≤ ‖target‖
  trunc : ‖proj ((reference s τ H ^ m) v) - target‖ ≤ R^N * ‖target‖
  endpoint : ‖(reference s τ H ^ m) v‖ ≤ Real.sqrt R * C * decay m
  trajectory : ∀ i < m, ∀ θ, ‖sample s τ H i θ v‖ ≤ Real.sqrt R * C * decay i
  lower : α₀ ≤ decay m
  decreasing : ∀ i < m, decay m ≤ decay i
  heat : ∑ i ∈ range m, clock m (i+1)^2 * decay i ^ 2 ≤ 1024^2 * m * decay m ^ 2

/-- Squared projection on degree one and the uniform superposition of the
m terminal copies, in the form of the resource comparison, cmp:prob. -/
@[expose] def probability (p : Path s m d τ C ζ H) (proj : E →ₗ[ℝ] V) (v : E) :=
  m * ‖proj ((p.P^m) v)‖^2 / ‖(history p v).pack m d‖^2

/-- Bound the full squared mass in the units of the rescaled terminal copy. -/
theorem total_mass (p : Path s m d τ C ζ H)
    (a : Simulation s m τ R C α₀ N H proj v u) (hC : 1 ≤ C)
    (hE : err s d * (C * ‖v‖) ≤ Real.sqrt R * C * a.decay m) :
    let e := Real.exp (-((m:ℝ)*τ*ζ))
    e^2 * ‖(history p v).pack m d‖^2 ≤
      (64*1024^2+4) * m * (Real.sqrt R*C*a.decay m)^2 := by
  intro e
  have hc := zero_lt_one.trans_le hC
  have he : 0 < e := Real.exp_pos _
  let c := Real.sqrt R * C
  have h0 : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg _) hc.le
  have h1 (i : ℕ) (hi : i < m) :
      e * block d ((p.P^i) v) (p.coeff ((p.P^i) v)) ≤ 8*c*a.decay i := by
    apply (p.stack_le v i hi _ (a.trajectory i hi)).trans
    have h := hE.trans (mul_le_mul_of_nonneg_left (a.decreasing i hi) h0)
    unfold c at h ⊢
    linarith only [h]
  have h2 : e * ‖(p.P^m) v‖ ≤ 2*c*a.decay m := by
    have h := (norm_le_norm_sub_add (e • (p.P^m) v) ((reference s τ H ^ m) v)).trans
      (add_le_add ((p.accuracy v).trans hE) a.endpoint)
    rw [norm_smul, Real.norm_of_nonneg he.le] at h
    exact h.trans_eq (by unfold c; ring1)
  rw [history_energy, mul_add]
  have hw : e^2 * (∑ i ∈ range m, clock m (i+1)^2 *
        block d ((p.P^i) v) (p.coeff ((p.P^i) v)) ^ 2) ≤
      (8*c)^2 * (1024^2 * m * a.decay m ^ 2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left a.heat (sq_nonneg (8*c)))
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro i hi
    have ht := pow_le_pow_left₀ (mul_nonneg he.le (Real.sqrt_nonneg _)) (h1 i (mem_range.mp hi)) 2
    rw [mul_left_comm, ← mul_pow, mul_left_comm ((8*c)^2), ← mul_pow (8*c)]
    exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
  rw [mul_left_comm (e^2) (m:ℝ), ← mul_pow]
  exact (add_le_add hw (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg he.le (norm_nonneg _)) h2 2)
      (Nat.cast_nonneg m))).trans_eq (by unfold c; ring1)

/-- Physical accuracy and probability for simulation data. The numerical
state is the unweighted first block of a terminal copy. -/
theorem readout_bound (p : Path s m d τ C ζ H)
    (a : Simulation s m τ R C α₀ (order R ε) H proj v u)
    (hproj : ∀ w, ‖proj w‖ ≤ ‖w‖)
    (hm : 1 ≤ m) (hd : eligible s (C^2*(1+R)/(ε*α₀)) d) (hC : 1 ≤ C)
    (hr : 0 < R) (hr1 : R < 1) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α₀) :
    0 < ‖proj ((p.P^m) v)‖ ∧
    ‖direction (proj ((p.P^m) v)) - direction u‖ ≤ ε/2 ∧
    1 / (9 * Z C R ^ 2) ≤ probability p proj v := by
  let c := Real.sqrt R
  let b := c * a.decay m / (1+R)
  let w := (p.P^m) v
  let e := Real.exp (-((m:ℝ)*τ*ζ))
  have hc : 0 < c := Real.sqrt_pos.mpr hr
  have hc' := zero_lt_one.trans_le hC
  have he' : 0 < e := Real.exp_pos _
  have hd' := ha.trans_le a.lower
  have hb : 0 < b := by unfold b; positivity
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hd0 := degree_budget hd he ha hr.le
  have hE : err s d * (C*‖v‖) ≤ 3*ε/16 * b := by
    rw [a.initial]
    unfold b c
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h1 := hd0.trans (mul_le_mul_of_nonneg_left a.lower (by positivity))
    linarith only [mul_le_mul_of_nonneg_left h1 hc.le]
  have hEb : err s d * (C*‖v‖) ≤ c * C * a.decay m := by
    apply hE.trans
    have h1 := div_le_self (mul_pos hc hd').le
      (show 1 ≤ 1+R from le_add_of_nonneg_right hr.le)
    apply (mul_le_of_le_one_left hb.le (by linarith only [he1] : 3*ε/16 ≤ 1)).trans
    exact h1.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hC) hd'.le)
  have htarget : 0 < ‖a.target‖ := hb.trans_le a.signal
  have hrel : ‖e • proj w - a.target‖ ≤ 5*ε/16 * ‖a.target‖ := by
    rw [← map_smul]
    rw [← sub_add_sub_cancel (proj (e • w)) (proj ((reference s τ H ^ m) v)) a.target]
    apply (norm_add_le _ _).trans
    rw [← map_sub]
    have h1 := hE.trans (mul_le_mul_of_nonneg_left a.signal (by positivity))
    have h2 := a.trunc.trans (mul_le_mul_of_nonneg_right (truncation hr hr1 he) htarget.le)
    exact (add_le_add ((hproj _).trans ((p.accuracy v).trans h1)) h2).trans_eq (by ring1)
  obtain ⟨hl, hdir⟩ := direction_close htarget he he1 hrel
  rw [positive_scale he', a.same, positive_scale a.positive] at hdir
  rw [norm_smul, Real.norm_of_nonneg he'.le] at hl
  have hlow : b / 2 ≤ e * ‖proj w‖ :=
    (div_le_div_of_nonneg_right a.signal (by norm_num : (0:ℝ) ≤ 2)).trans hl
  have hp := pos_of_mul_pos_right ((half_pos hb).trans_le hlow) he'.le
  refine ⟨hp, hdir, ?_⟩
  have hZ : 0 < Z C R := by unfold Z; positivity
  have hden : 0 < ‖(history p v).pack m d‖^2 := by
    rw [history_energy]
    exact add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_pos hm' (pow_pos (hp.trans_le (hproj w)) 2))
  rw [probability, div_le_div_iff₀ (by positivity) hden, one_mul]
  apply le_of_mul_le_mul_left _ (pow_pos he' 2)
  apply (total_mass p a hC hEb).trans
  have hsig : c * C * a.decay m ≤ (e * ‖proj w‖) * (2*C*(1+R)) := by
    have hv := mul_le_mul_of_nonneg_right hlow (by positivity : 0 ≤ 2*C*(1+R))
    apply le_trans _ hv
    unfold b
    field_simp
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hsig 2
  change (64*1024^2+4) * (m:ℝ) * (c*C*a.decay m)^2 ≤
    e^2 * (m * ‖proj w‖^2 * (9 * Z C R ^ 2))
  apply (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (64*1024^2+4)*(m:ℝ))).trans
  unfold Z
  rw [mul_pow (e * _), mul_pow e, mul_pow (2*C), mul_pow (8192*C)]
  linarith only [show 0 ≤ (m:ℝ) * e^2 * ‖proj w‖^2 * C^2 * (1+R)^2 by positivity]

end Readout

#print axioms direction
#print axioms positive_scale
#print axioms direction_identity
#print axioms direction_close
#print axioms truncation
#print axioms degree_budget
#print axioms degree_four
#print axioms Z
#print axioms Simulation
#print axioms probability
#print axioms total_mass
#print axioms readout_bound

end
end
end FisherKPP.ShiftRobustness
