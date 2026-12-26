module

public import FisherKPP.TaylorEndpoint
public import FisherKPP.StageSystems

/-!
# Fisher–KPP, Lemma 11.1a — local Taylor estimates for Theorem 11.2
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.TrialHistory FisherKPP.Stages

namespace FisherKPP.TaylorLocal
public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Module.End ℝ E} {K τ : ℝ} {k j : ℕ} {H : E →ₗ[ℝ] E}

/-- The power-bounded map V. -/
@[expose] def V (X : Module.End ℝ E) : Module.End ℝ E := 1 + X

/-- Pointwise form of the power bound, including exponent zero. -/
@[expose] def PowerBound (X : Module.End ℝ E) (K : ℝ) : Prop :=
  ∀ (n : ℕ) (z : E), ‖(V X ^ n) z‖ ≤ K * ‖z‖

@[expose] noncomputable def dagger (X : Module.End ℝ E) (z : E) : ℝ :=
  ⨆ n : ℕ, ‖(V X ^ n) z‖

theorem dagger_le (h : PowerBound X K) (z : E) : dagger X z ≤ K * ‖z‖ :=
  ciSup_le fun n => h n z

theorem orbit_le (h : PowerBound X K) (n : ℕ) (z : E) : ‖(V X ^ n) z‖ ≤ dagger X z :=
  le_ciSup (f := fun i : ℕ => ‖(V X ^ i) z‖) ⟨K * ‖z‖, by
    rintro _ ⟨i, rfl⟩
    exact h i z⟩ n

theorem norm_le_dagger (h : PowerBound X K) (z : E) : ‖z‖ ≤ dagger X z := by
  simpa only [pow_zero, one_apply_eq_self] using orbit_le h 0 z

theorem dagger_power (h : PowerBound X K) (n : ℕ) (z : E) :
    dagger X ((V X ^ n) z) ≤ dagger X z := by
  apply ciSup_le
  intro i
  rw [← mul_apply_eq_comp, ← pow_add]
  exact orbit_le h _ z

/-- The endpoint polynomial for residual index j, evaluated on X. -/
@[expose] noncomputable def Q (X : Module.End ℝ E) (k j : ℕ) : Module.End ℝ E :=
  ∑ q ∈ range (k - j + 1), taylorWeight j q • (X ^ q)

private theorem binomial (X : Module.End ℝ E) (q : ℕ) (z : E) :
    (X ^ q) z = ∑ a ∈ range (q + 1),
      ((-1 : ℝ) ^ (q-a) * (q.choose a : ℝ)) • ((V X ^ a) z) := by
  have hc : Commute (V X) (-1) := (Commute.one_right _).neg_right
  have he : X ^ q = (V X + -1) ^ q := by rw [V, add_comm 1 X, add_assoc, add_neg_cancel, add_zero]
  rw [he, hc.add_pow, LinearMap.sum_apply]
  apply sum_congr rfl
  intro a _
  have ha : (-1 : Module.End ℝ E) ^ (q-a) * (q.choose a : Module.End ℝ E) =
      algebraMap ℝ (Module.End ℝ E) ((-1 : ℝ) ^ (q-a) * (q.choose a : ℝ)) := by simp
  rw [mul_assoc, ha, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, one_apply_eq_self, map_smul]

/-- Lift the existing coefficients to a possibly noncommutative operator algebra. -/
theorem Q_expansion (X : Module.End ℝ E) (k j : ℕ) (z : E) :
    Q X k j z = ∑ a ∈ range (k-j+1), taylorCoeff k j a • ((V X ^ a) z) := by
  simp only [Q, LinearMap.sum_apply, LinearMap.smul_apply, taylorCoeff, sum_smul]
  rw [← Nat.Ico_zero_eq_range, sum_Ico_Ico_comm 0 (k-j+1)
    (fun a q => ((-1 : ℝ) ^ (q-a) * ((q.choose a : ℝ) * taylorWeight j q)) • ((V X ^ a) z))]
  simp only [Nat.Ico_zero_eq_range]
  apply sum_congr rfl
  intro q _
  rw [binomial X q, Finset.smul_sum]
  apply sum_congr rfl
  intro a _
  rw [smul_smul, mul_comm (taylorWeight j q), mul_assoc]

theorem Q_contract (h : PowerBound X K) (hj : j ≤ k) (z : E) :
    dagger X (Q X k j z) ≤ dagger X z := by
  obtain ⟨hn, hs⟩ := taylorEndpoint_coefficients hj
  apply ciSup_le
  intro n
  rw [Q_expansion, map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a ∈ range (k-j+1), taylorCoeff k j a * dagger X z := by
      apply sum_le_sum
      intro a ha
      rw [map_smul, norm_smul, Real.norm_of_nonneg (hn a ha), ← mul_apply_eq_comp, ← pow_add]
      exact mul_le_mul_of_nonneg_left (orbit_le h _ z) (hn a ha)
    _ = _ := by rw [← sum_mul, hs, one_mul]

private theorem weight_zero (j : ℕ) : taylorWeight j 0 = 1 := by
  rw [taylorWeight, Nat.add_zero, div_self (Nat.cast_pos.mpr (Nat.factorial_pos j) :
    (0 : ℝ) < j.factorial).ne']

private theorem weight_next (j q : ℕ) :
    taylorWeight j (q+1) = ((j+1 : ℕ) : ℝ)⁻¹ * taylorWeight (j+1) q := by
  have hj : (0 : ℝ) < ↑(j+1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  unfold taylorWeight
  rw [show j+1+q = j+(q+1) by omega, Nat.factorial_succ j, Nat.cast_mul, ← mul_div_assoc,
    ← mul_assoc, inv_mul_cancel₀ hj.ne', one_mul]

private theorem Q_last (X : Module.End ℝ E) (k : ℕ) (z : E) : Q X k k z = z := by
  simp [Q, weight_zero]

/-- Summation by parts for the endpoint response. -/
theorem Q_step (X : Module.End ℝ E) (hj : j < k) (z : E) :
    Q X k j z = z + Q X k (j+1) (((j+1 : ℕ) : ℝ)⁻¹ • X z) := by
  rw [Q, LinearMap.sum_apply, sum_range_succ', weight_zero,
    one_smul, pow_zero, one_apply_eq_self, add_comm, Q, LinearMap.sum_apply]
  rw [show k-(j+1)+1 = k-j by omega]
  congr 1
  apply sum_congr rfl
  intro q _
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, weight_next, pow_succ,
    mul_apply_eq_comp, smul_smul, mul_comm (taylorWeight (j+1) q)]

/-- Allow arbitrary scalar weights bⱼ on the divided residuals fⱼ.
For the general scaled recurrence, zⱼ = gⱼ/sⱼ and bⱼ = 1/(λⱼ sⱼ). -/
@[expose] def Divided (X : Module.End ℝ E) (k : ℕ) (z f : ℕ → E) (b : ℕ → ℝ) : Prop :=
  z 0 = b 0 • f 0 ∧ ∀ j < k,
    z (j+1) = ((j+1 : ℕ) : ℝ)⁻¹ • X (z j) + b (j+1) • f (j+1)

theorem response {z f : ℕ → E} {b : ℕ → ℝ} (hd : Divided X k z f b) :
    ∑ j ∈ range (k+1), z j = ∑ j ∈ range (k+1), b j • Q X k j (f j) := by
  have h (n : ℕ) (hn : n ≤ k) :
      ∑ j ∈ range (n+1), b j • Q X k j (f j) =
        (∑ j ∈ range n, z j) + Q X k n (z n) := by
    induction n with
    | zero => simp [hd.1]
    | succ n ih =>
      rw [sum_range_succ, ih (Nat.le_of_succ_le hn), Q_step X hn, hd.2 n hn, map_add,
        map_smul (Q X k (n+1)) (b (n+1)), sum_range_succ z]
      simp only [add_assoc]
  rw [h k le_rfl, Q_last, sum_range_succ]

/-- The general local endpoint norm estimate, before fixing dyadic scales. -/
theorem response_bound (h : PowerBound X K) (hK : 0 ≤ K) {z f : ℕ → E} {b : ℕ → ℝ}
    (hd : Divided X k z f b) :
    dagger X (∑ j ∈ range (k+1), z j) ≤ K * Real.sqrt (∑ j ∈ range (k+1), b j ^ 2) *
      Real.sqrt (∑ j ∈ range (k+1), ‖f j‖ ^ 2) := by
  rw [response hd]
  apply ciSup_le
  intro i
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ range (k+1), K * (|b j| * ‖f j‖) := by
      refine sum_le_sum fun j hj => ?_
      rw [map_smul, norm_smul, Real.norm_eq_abs, mul_left_comm K]
      exact mul_le_mul_of_nonneg_left ((orbit_le h i _).trans
        ((Q_contract h (Nat.le_of_lt_succ (mem_range.mp hj)) _).trans (dagger_le h _)))
        (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc K]
      have ht := Real.sum_mul_le_sqrt_mul_sqrt (range (k+1)) (fun j => |b j|)
          (fun j => ‖f j‖)
      simp only [sq_abs] at ht
      exact mul_le_mul_of_nonneg_left ht hK

/-- Stage scaling sⱼ and the reciprocal row multiplier βⱼ = 1/λⱼ. -/
@[expose] noncomputable def s (j : ℕ) : ℝ := dyadic (j+1)

@[expose] noncomputable def beta (j : ℕ) : ℝ :=
  if j = 0 then 1 else dyadic j / (j : ℝ)

@[expose] noncomputable def b (j : ℕ) : ℝ := beta j / s j

private theorem dyadic_pos (i : ℕ) : 0 < dyadic i := pow_pos (by norm_num : (0:ℝ) < 2) _

private theorem s_pos (j : ℕ) : 0 < s j := dyadic_pos _

private theorem s_zero : s 0 = 1 := by simp [s, dyadic]

theorem beta_bounds (j : ℕ) : 0 < beta j ∧ beta j ≤ 1 := by
  by_cases hj : j = 0
  · simp [hj, beta]
  rw [beta, ite_eq_right hj]
  have hp : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
  refine ⟨div_pos (dyadic_pos j) hp, (div_le_one hp).mpr ?_⟩
  unfold dyadic
  exact_mod_cast Nat.pow_log_le_self 2 hj

private theorem shell_sum (n : ℕ) :
    ∑ j ∈ range (2 ^ n - 1), (s j)⁻¹ ^ 2 = 2 - 2 / (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have ht : 0 < 2 ^ n := pow_pos (by decide : 0 < 2) _
    have shell (j : ℕ) (hj : j ∈ range (2 ^ n)) :
        s (2 ^ n - 1 + j) = (2 : ℝ) ^ n := by
      have hj' := mem_range.mp hj
      rw [s, dyadic, Nat.log_eq_of_pow_le_of_lt_pow
        (show 2 ^ n ≤ 2 ^ n - 1 + j + 1 by omega)
        (show 2 ^ n - 1 + j + 1 < 2 ^ (n+1) by rw [pow_succ]; omega)]
    have e : 2 ^ (n+1) - 1 = (2 ^ n - 1) + 2 ^ n := by rw [pow_succ]; omega
    have hsum : (∑ j ∈ range (2 ^ n), (s (2 ^ n - 1 + j))⁻¹ ^ 2) =
        ∑ _j ∈ range (2 ^ n), ((2 : ℝ) ^ n)⁻¹ ^ 2 :=
      sum_congr rfl (fun j hj => congrArg (fun x : ℝ => x⁻¹ ^ 2) (shell j hj))
    rw [e, sum_range_add, ih, hsum, sum_const,
      card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    have hp : (2:ℝ) ^ n ≠ 0 := (pow_pos (by norm_num : (0:ℝ) < 2) n).ne'
    field_simp
    ring1

theorem scale_sum (k : ℕ) : ∑ j ∈ range (k+1), (s j)⁻¹ ^ 2 ≤ 2 := by
  have hn := Nat.lt_pow_succ_log_self Nat.one_lt_two (k+1)
  apply (sum_le_sum_of_subset_of_nonneg
    (range_mono (show k+1 ≤ 2 ^ (Nat.log 2 (k+1) + 1) - 1 by omega))
    (fun j _ _ => sq_nonneg (s j)⁻¹)).trans
  rw [shell_sum]
  exact sub_le_self _ (by positivity)

theorem weight_sum (k : ℕ) : ∑ j ∈ range (k+1), b j ^ 2 ≤ 2 := by
  apply le_trans _ (scale_sum k)
  apply sum_le_sum
  intro j _
  have hp := s_pos j
  rw [b, div_eq_mul_inv]
  exact pow_le_pow_left₀ (mul_nonneg (beta_bounds j).1.le (inv_pos.mpr hp).le)
    (mul_le_of_le_one_left (inv_pos.mpr hp).le (beta_bounds j).2) 2

/-- Multiplier of X g_{j−1} after division by λⱼ. -/
@[expose] noncomputable def alpha (j : ℕ) : ℝ :=
  s j / ((j : ℝ) * dyadic j)

/-- Place the start at zero, keeping the paper's positive stage indices. -/
@[expose] def join (v : E) (g : ℕ → E) (i : ℕ) : E := if i = 0 then v else g i

@[expose] noncomputable def scaled (v : E) (g : ℕ → E) (i : ℕ) : E :=
  (s i)⁻¹ • join v g i

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
private theorem join_zero (v : E) (g : ℕ → E) : join v g 0 = v := by simp [join]

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
private theorem join_next (v : E) (g : ℕ → E) (i : ℕ) :
    join v g (i+1) = g (i+1) := by simp [join]

omit [NormedSpace ℝ E] in
theorem stack_energy (k : ℕ) (v : E) (g : ℕ → E) :
    ∑ i ∈ range (k+1), ‖join v g i‖ ^ 2 = block k v g ^ 2 := by
  have h : 0 ≤ ‖v‖ ^ 2 + ∑ i ∈ range k, ‖g (i+1)‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [block, Real.sq_sqrt h, sum_range_succ']
  simp only [join_next, join_zero, add_comm]

private theorem row_division (τ : ℝ) (H : E →ₗ[ℝ] E) (k : ℕ)
    (v : E) (g : ℕ → E) (j : ℕ) :
    beta (j+1) • auxRow .taylor k τ H v g (j+1) =
      g (j+1) - alpha (j+1) • (τ • H) (join v g j) := by
  have hp : (0:ℝ) < ↑(j+1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have ht := dyadic_pos (j+1)
  have he : beta (j+1) * ((↑(j+1 : ℕ) : ℝ) / dyadic (j+1)) = 1 := by
    rw [beta, ite_eq_right (Nat.succ_ne_zero j)]
    field_simp
  have ha : beta (j+1) * (dyadic (j+1+1) / (dyadic (j+1) * dyadic (j+1))) =
      alpha (j+1) := by
    rw [beta, ite_eq_right (Nat.succ_ne_zero j), alpha, s]
    field_simp
  simp only [auxRow, Nat.add_sub_cancel, Nat.succ_inj, join, smul_sub,
    smul_smul (beta (j+1)) _ _, he, ha, one_smul, LinearMap.smul_apply]

theorem divided_rows (τ : ℝ) (H : E →ₗ[ℝ] E) (k : ℕ) (v : E) (g : ℕ → E) :
    Divided (τ • H) k (scaled v g) (join v (auxRow .taylor k τ H v g)) b := by
  constructor
  · simp [scaled, join, b, beta, s_zero]
  intro j _
  have hs := s_pos (j+1)
  have ht := s_pos j
  have hj : (0 : ℝ) < ↑(j+1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have ha : (s (j+1))⁻¹ * alpha (j+1) = (↑(j+1 : ℕ) : ℝ)⁻¹ * (s j)⁻¹ := by
    change (s (j+1))⁻¹ * (s (j+1) / ((↑(j+1 : ℕ) : ℝ) * s j)) = _
    field_simp
  have hb : b (j+1) = (s (j+1))⁻¹ * beta (j+1) := by rw [b, div_eq_inv_mul]
  rw [scaled, scaled, join_next, join_next, hb, mul_smul, row_division, smul_sub,
    smul_smul (s (j+1))⁻¹, ha, map_smul, smul_smul, add_sub_cancel]

theorem endpoint_sum (k : ℕ) (v : E) (g : ℕ → E) :
    endpoint .taylor k v g = ∑ j ∈ range (k+1), scaled v g j := by
  rw [sum_range_succ', add_comm]
  simp only [scaled, join_next, join_zero, s_zero, inv_one, one_smul]
  rfl

/-- Exact response formula for the original physical and auxiliary rows. -/
theorem endpoint_response (τ : ℝ) (H : E →ₗ[ℝ] E) (k : ℕ) (v : E) (g : ℕ → E) :
    endpoint .taylor k v g = ∑ j ∈ range (k+1),
      b j • Q (τ • H) k j (join v (auxRow .taylor k τ H v g) j) := by
  rw [endpoint_sum]
  exact response (divided_rows τ H k v g)

theorem endpoint_bound (h : PowerBound (τ • H) K) (hK : 0 ≤ K)
    (k : ℕ) (v : E) (g : ℕ → E) :
    dagger (τ • H) (endpoint .taylor k v g) ≤
      Real.sqrt 2 * K * block k v (auxRow .taylor k τ H v g) := by
  rw [endpoint_sum]
  apply (response_bound h hK (divided_rows τ H k v g)).trans
  have hr : 0 ≤ block k v (auxRow .taylor k τ H v g) := Real.sqrt_nonneg _
  rw [stack_energy, Real.sqrt_sq hr, mul_comm (Real.sqrt 2) K]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (weight_sum k)) hK) hr

/-- The homogeneous stage maps are defined by the actual lower shift. -/
@[expose] noncomputable def stage (X : Module.End ℝ E) : ℕ → Module.End ℝ E
  | 0 => 1
  | i+1 => alpha (i+1) • (X * stage X i)

private theorem stage_step (X : Module.End ℝ E) (v : E) (i : ℕ) :
    stage X (i+1) v = alpha (i+1) • X (stage X i v) := by
  rw [stage, LinearMap.smul_apply, mul_apply_eq_comp]

private theorem join_stage (X : Module.End ℝ E) (v : E) (j : ℕ) :
    join v (fun i => stage X i v) j = stage X j v := by
  cases j with
  | zero => rw [join_zero, stage, one_apply_eq_self]
  | succ j => rw [join_next]

theorem homogeneous_rows (τ : ℝ) (H : E →ₗ[ℝ] E) (k : ℕ) (v : E) (j : ℕ) :
    auxRow .taylor k τ H v (fun i => stage (τ • H) i v) (j+1) = 0 := by
  have he := row_division τ H k v (fun i => stage (τ • H) i v) j
  rw [join_stage, stage_step, sub_self] at he
  exact (smul_eq_zero.mp he).resolve_left (beta_bounds (j+1)).1.ne'

theorem homogeneous_endpoint (τ : ℝ) (H : E →ₗ[ℝ] E) (k : ℕ) (v : E) :
    endpoint .taylor k v (fun i => stage (τ • H) i v) = Q (τ • H) k 0 v := by
  rw [endpoint_response τ H, sum_range_succ']
  simp only [join_next, homogeneous_rows, map_zero, smul_zero, sum_const_zero,
    zero_add, join_zero, show b 0 = 1 by simp [b, beta, s_zero], one_smul]

/-! Stack estimates by a weighted sum of squares.
At every step we pay for ‖gᵢ‖² and carry the next weight times ‖gᵢ₊₁‖².
The first three multipliers are 2, 1/2 and 2/3. All later ones are ≤ 1/2.
The source estimate uses βⱼ ≤ 1 and makes no assumption on residual directions. -/

private noncomputable def rate : ℕ → ℝ
  | 0 => 2
  | 1 => 1/2
  | 2 => 2/3
  | _+3 => 1/2

private noncomputable def freeCost : ℕ → ℝ
  | 0 => 20/3
  | 1 => 17/12
  | 2 => 5/3
  | _+3 => 3/2

private noncomputable def forcedCost : ℕ → ℝ
  | 0 => 40/3
  | 1 => 2
  | 2 => 5/2
  | _+3 => 2

private theorem costs_ge_one (i : ℕ) : 1 ≤ freeCost i ∧ 1 ≤ forcedCost i := by
  rcases i with _ | (_ | (_ | i)) <;> norm_num [freeCost, forcedCost]

private theorem dyadic_step (i : ℕ) : dyadic (i+1+1) ≤ 2 * dyadic (i+1) := by
  have hlog : Nat.log 2 (i+1+1) ≤ Nat.log 2 (i+1) + 1 := by
    have h := Nat.log_mono_right (b := 2) (show i+1+1 ≤ (i+1)*2 by omega)
    rwa [Nat.log_mul_base Nat.one_lt_two (Nat.succ_ne_zero i)] at h
  rw [dyadic, dyadic, ← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) hlog

private theorem alpha_bounds (i : ℕ) : 0 < alpha (i+1) ∧ alpha (i+1) ≤ rate i := by
  have hp : (0:ℝ) < ↑(i+1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have ht := dyadic_pos (i+1)
  refine ⟨div_pos (s_pos _) (mul_pos hp ht), ?_⟩
  have h₂ : Nat.log 2 2 = 1 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have h₃ : Nat.log 2 3 = 1 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have h₄ : Nat.log 2 4 = 2 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  apply (div_le_iff₀ (mul_pos hp ht)).mpr
  rcases i with _ | (_ | (_ | i))
  · norm_num [s, dyadic, rate, h₂]
  · norm_num [s, dyadic, rate, h₂, h₃]
  · norm_num [s, dyadic, rate, h₃, h₄]
  · apply (dyadic_step (i+3)).trans
    rw [rate, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ht.le
    have hi : (4 : ℝ) ≤ ↑(i+3+1 : ℕ) := by exact_mod_cast (show 4 ≤ i+3+1 by omega)
    linarith only [hi]

private theorem homogeneous_step (i : ℕ) (x : ℝ) :
    x ^ 2 + freeCost (i+1) * (rate i * x) ^ 2 ≤ freeCost i * x ^ 2 := by
  rcases i with _ | (_ | (_ | i)) <;>
    norm_num [freeCost, rate] <;> linarith only [sq_nonneg x]

private theorem forced_step (i : ℕ) (x y : ℝ) :
    x ^ 2 + forcedCost (i+1) * (rate i * x + y) ^ 2 ≤
      forcedCost i * x ^ 2 + forcedCost 0 * y ^ 2 := by
  rcases i with _ | (_ | (_ | i)) <;> norm_num [forcedCost, rate]
  · linarith only [sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]
  · linarith only [sq_nonneg (x-4*y), sq_nonneg x, sq_nonneg y]
  · linarith only [sq_nonneg (x-3*y), sq_nonneg x, sq_nonneg y]
  · linarith only [sq_nonneg (x-2*y), sq_nonneg y]

/-- Telescope a finite energy budget, retaining the last stage. -/
private theorem energy (k : ℕ) (c x r : ℕ → ℝ) (hc : 1 ≤ c k) (hx : x 0 = r 0)
    (hstep : ∀ i < k, x i ^ 2 + c (i+1) * x (i+1) ^ 2 ≤
      c i * x i ^ 2 + c 0 * r (i+1) ^ 2) :
    ∑ i ∈ range (k+1), x i ^ 2 ≤ c 0 * ∑ i ∈ range (k+1), r i ^ 2 := by
  have h (n : ℕ) (hn : n ≤ k) :
      (∑ i ∈ range n, x i ^ 2) + c n * x n ^ 2 ≤ c 0 * ∑ i ∈ range (n+1), r i ^ 2 := by
    induction n with
    | zero => simp [hx]
    | succ n ih =>
      rw [sum_range_succ, add_assoc, sum_range_succ (fun i => r i ^ 2), mul_add]
      apply (add_le_add le_rfl (hstep n hn)).trans
      rw [← add_assoc]
      exact add_le_add (ih (Nat.le_of_succ_le hn)) le_rfl
  rw [sum_range_succ]
  exact (add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) hc)).trans (h k le_rfl)

private theorem shift_bound (hX : ∀ z, ‖X z‖ ≤ ‖z‖) (i : ℕ) (z : E) :
    ‖alpha (i+1) • X z‖ ≤ rate i * ‖z‖ := by
  obtain ⟨hp, ha⟩ := alpha_bounds i
  rw [norm_smul, Real.norm_of_nonneg hp.le]
  exact mul_le_mul ha (hX z) (norm_nonneg _) (hp.le.trans ha)

private theorem stage_ineq (τ : ℝ) (H : E →ₗ[ℝ] E) (k : ℕ)
    (hX : ∀ z, ‖(τ • H) z‖ ≤ ‖z‖) (v : E) (g : ℕ → E) (i : ℕ) :
    ‖g (i+1)‖ ≤ rate i * ‖join v g i‖ + ‖auxRow .taylor k τ H v g (i+1)‖ := by
  let f := auxRow .taylor k τ H v g
  let z := (τ • H) (join v g i)
  have he : g (i+1) = alpha (i+1) • z + beta (i+1) • f (i+1) := by
    rw [show beta (i+1) • f (i+1) = _ from row_division τ H k v g i]
    exact (add_sub_cancel _ _).symm
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add (shift_bound hX i (join v g i))
  rw [norm_smul, Real.norm_of_nonneg (beta_bounds _).1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) (beta_bounds _).2

/-- The full source stack, including all simultaneous auxiliary residuals. -/
theorem source_stack (hX : ∀ z, ‖(τ • H) z‖ ≤ ‖z‖) (k : ℕ) (v : E) (g : ℕ → E) :
    block k v g ≤ Real.sqrt (40/3) * block k v (auxRow .taylor k τ H v g) := by
  let f := auxRow .taylor k τ H v g
  have hx : 0 ≤ block k v g := Real.sqrt_nonneg _
  have hr : 0 ≤ block k v f := Real.sqrt_nonneg _
  apply (sq_le_sq₀ hx (mul_nonneg (Real.sqrt_nonneg _) hr)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 40/3), ← stack_energy, ← stack_energy k v f]
  apply energy k forcedCost (fun i => ‖join v g i‖) (fun i => ‖join v f i‖)
    (costs_ge_one k).2 (by rw [join_zero, join_zero])
  intro i _
  simp only [join_next]
  apply le_trans _ (forced_step i ‖join v g i‖ ‖f (i+1)‖)
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (stage_ineq τ H k hX v g i) 2)
    (zero_le_one.trans (costs_ge_one _).2)

/-- The homogeneous stack with the sharper constant. -/
theorem homogeneous_stack (hX : ∀ z, ‖X z‖ ≤ ‖z‖) (k : ℕ) (v : E) :
    block k v (fun i => stage X i v) ≤ Real.sqrt (20/3) * ‖v‖ := by
  have hx : 0 ≤ block k v (fun i => stage X i v) := Real.sqrt_nonneg _
  apply (sq_le_sq₀ hx (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 20/3), ← stack_energy]
  simp only [join_stage]
  let r : ℕ → ℝ := fun i => if i = 0 then ‖v‖ else 0
  have hr : (∑ i ∈ range (k+1), r i ^ 2) = ‖v‖ ^ 2 := by
    rw [sum_range_succ']
    simp [r]
  have h0 : ‖stage X 0 v‖ = r 0 := by simp [stage, r]
  apply le_trans _ (show freeCost 0 * ∑ i ∈ range (k+1), r i ^ 2 ≤
    20/3 * ‖v‖ ^ 2 by rw [hr, freeCost])
  apply energy k freeCost (fun i => ‖stage X i v‖) r (costs_ge_one k).1 h0
  intro i _
  simp only [show r (i+1) = 0 by simp [r], zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  apply le_trans _ (homogeneous_step i ‖stage X i v‖)
  apply add_le_add le_rfl
  rw [stage_step]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (shift_bound hX i _) 2)
    (zero_le_one.trans (costs_ge_one _).1)

/-- The actual ℓ² stack of the k+1 Taylor coordinates, starting at label 0. -/
abbrev Stack (E : Type*) (k : ℕ) := PiLp 2 (fun _ : Fin (k+1) => E)

@[expose] noncomputable def stackMap (X : Module.End ℝ E) (k : ℕ) :
    E →ₗ[ℝ] Stack E k where
  toFun v := WithLp.toLp 2 fun i => stage X i.val v
  map_add' v w := by apply PiLp.ext; intro i; simp
  map_smul' c v := by apply PiLp.ext; intro i; simp

theorem stackMap_norm (X : Module.End ℝ E) (k : ℕ) (v : E) :
    ‖stackMap X k v‖ = block k v (fun i => stage X i v) := by
  have hb : 0 ≤ block k v (fun i => stage X i v) := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (norm_nonneg _) hb).mp
  rw [PiLp.norm_sq_eq_of_L2, ← stack_energy]
  simp only [join_stage, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The homogeneous transfer P = Q₀ pays the power-bound constant only once. -/
theorem transfer (h : PowerBound X K) (k n : ℕ) (v : E) :
    dagger X ((Q X k 0 ^ n) v) ≤ dagger X v := by
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (Q_contract h (Nat.zero_le k) _).trans ih

theorem stable_stack (hX : ∀ z, ‖X z‖ ≤ ‖z‖) (h : PowerBound X K)
    (k n : ℕ) (v : E) :
    ‖(Q X k 0 ^ n) v‖ ≤ dagger X v ∧
    ‖stackMap X k ((Q X k 0 ^ n) v)‖ ≤ Real.sqrt (20/3) * dagger X v := by
  have hn := (norm_le_dagger h _).trans (transfer h k n v)
  refine ⟨hn, ?_⟩
  rw [stackMap_norm]
  exact (homogeneous_stack hX k _).trans
    (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))

/-- Both conclusions required by the existing Taylor source interface. -/
theorem source_estimate (hX : ∀ z, ‖(τ • H) z‖ ≤ ‖z‖)
    (h : PowerBound (τ • H) K) (hK : 0 ≤ K) (k : ℕ) (v : E) (g : ℕ → E) :
    SourceEstimate .taylor k τ K H (dagger (τ • H)) v g :=
  ⟨endpoint_bound h hK k v g, source_stack hX k v g⟩

/-- Assemble all the interval fields directly, for every natural degree. -/
@[expose] noncomputable def intervalData (hX : ∀ z, ‖(τ • H) z‖ ≤ ‖z‖)
    (h : PowerBound (τ • H) K) (hK : 0 ≤ K) (k : ℕ) :
    IntervalData .taylor k τ K H (Stack E k) where
  P := Q (τ • H) k 0
  Z := stackMap (τ • H) k
  q := dagger (τ • H)
  q_le := dagger_le h
  homogeneous v := by
    refine ⟨fun i => stage (τ • H) i v, homogeneous_endpoint τ H k v,
      (stackMap_norm _ _ _).symm, ?_⟩
    intro j hj _
    cases j with
    | zero => omega
    | succ i => exact homogeneous_rows τ H k v i
  stable n v := by
    simpa only [loss, hom, one_mul, mul_one] using stable_stack hX h k n v
  source := source_estimate hX h hK k

variable [FiniteDimensional ℝ E]

/-- Link the operator norm hypotheses of the paper to the pointwise form.
Continuity follows from finite dimensionality. -/
theorem power_of_opNorm (X : Module.End ℝ E)
    (h : ∀ n : ℕ, ‖((1 + LinearMap.toContinuousLinearMap X) ^ n : E →L[ℝ] E)‖ ≤ K) :
    PowerBound X K := by
  intro n v
  let W : E →L[ℝ] E := 1 + LinearMap.toContinuousLinearMap X
  have he (i : ℕ) : (V X ^ i) v = (W ^ i) v := by
    induction i with
    | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      rfl
  rw [he]
  exact ((W ^ n).le_opNorm v).trans (mul_le_mul_of_nonneg_right (h n) (norm_nonneg v))

/-- Lemma 11.1a, local estimates needed in Theorem 11.2.
For the latter use K = Stages.liftCost R N. This value is the data argument
of Stages.degree_independent and Stages.on_mesh in the Taylor case. -/
@[expose] noncomputable def taylorIntervalData (k : ℕ) (τ : ℝ) (H : E →ₗ[ℝ] E)
    (K : ℝ) (hX : ‖(LinearMap.toContinuousLinearMap (τ • H))‖ ≤ 1)
    (hV : ∀ n : ℕ, ‖((1 + (LinearMap.toContinuousLinearMap (τ • H))) ^ n : E →L[ℝ] E)‖ ≤ K) :
    IntervalData .taylor k τ K H (Stack E k) := by
  have hx (v : E) : ‖(τ • H) v‖ ≤ ‖v‖ := by
    apply ((LinearMap.toContinuousLinearMap (τ • H)).le_opNorm v).trans
    exact mul_le_of_le_one_left (norm_nonneg v) hX
  exact intervalData hx (power_of_opNorm (τ • H) hV) ((norm_nonneg _).trans (hV 0)) k

#print axioms V
#print axioms PowerBound
#print axioms dagger
#print axioms dagger_le
#print axioms orbit_le
#print axioms norm_le_dagger
#print axioms dagger_power
#print axioms Q
#print axioms binomial
#print axioms Q_expansion
#print axioms Q_contract
#print axioms weight_zero
#print axioms weight_next
#print axioms Q_last
#print axioms Q_step
#print axioms Divided
#print axioms response
#print axioms response_bound
#print axioms s
#print axioms beta
#print axioms b
#print axioms dyadic_pos
#print axioms s_pos
#print axioms s_zero
#print axioms beta_bounds
#print axioms shell_sum
#print axioms scale_sum
#print axioms weight_sum
#print axioms alpha
#print axioms join
#print axioms scaled
#print axioms join_zero
#print axioms join_next
#print axioms stack_energy
#print axioms row_division
#print axioms divided_rows
#print axioms endpoint_sum
#print axioms endpoint_response
#print axioms endpoint_bound
#print axioms stage
#print axioms stage_step
#print axioms join_stage
#print axioms homogeneous_rows
#print axioms homogeneous_endpoint
#print axioms rate
#print axioms freeCost
#print axioms forcedCost
#print axioms costs_ge_one
#print axioms dyadic_step
#print axioms alpha_bounds
#print axioms homogeneous_step
#print axioms forced_step
#print axioms energy
#print axioms shift_bound
#print axioms stage_ineq
#print axioms source_stack
#print axioms homogeneous_stack
#print axioms Stack
#print axioms stackMap
#print axioms stackMap_norm
#print axioms transfer
#print axioms stable_stack
#print axioms source_estimate
#print axioms intervalData
#print axioms power_of_opNorm
#print axioms taylorIntervalData

end
end FisherKPP.TaylorLocal
