module

public import FisherKPP.InverseLowerBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fisher–KPP, Theorem 11.2 — degree-independent bounds for both stage systems
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.TrialHistory FisherKPP.InverseBounds

namespace FisherKPP.Stages
public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Scheme} {m d : ℕ} {τ C : ℝ} {ω : ℕ → ℝ} {H : E →ₗ[ℝ] E}

/-- Euclidean norm of one physical interval (or of its residual). -/
@[expose] noncomputable def block (d : ℕ) (v : E) (g : ℕ → E) : ℝ :=
  Real.sqrt (‖v‖ ^ 2 + ∑ j ∈ range d, ‖g (j + 1)‖ ^ 2)

@[expose] noncomputable def stack (d : ℕ) (x : Rows E) (i : ℕ) : ℝ :=
  block d (x.start i) (x.aux i)

omit [NormedSpace ℝ E] in
private theorem stack_nn (d : ℕ) (x : Rows E) (i : ℕ) : 0 ≤ stack d x i :=
  Real.sqrt_nonneg _

omit [NormedSpace ℝ E] in
theorem packed_energy (x : Rows E) (m d : ℕ) :
    ‖x.pack m d‖ ^ 2 = (∑ i ∈ range m, stack d x (i+1) ^ 2) +
      ∑ j ∈ range m, ‖x.copy (j+1)‖ ^ 2 := by
  have hs (i : ℕ) : stack d x i ^ 2 =
      ‖x.start i‖ ^ 2 + ∑ j ∈ range d, ‖x.aux i (j+1)‖ ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
  simp only [pack_norm_sq, hs, sum_add_distrib]

/-- Source endpoint factor, in the dagger norm. -/
@[expose] noncomputable def sourceD : Scheme → ℝ
  | .taylor => Real.sqrt 2
  | .chebyshev => 27

/-- Source stack factor, before propagation. -/
@[expose] noncomputable def sourceA : Scheme → ℝ
  | .taylor => Real.sqrt (40 / 3)
  | .chebyshev => Real.sqrt (27 ^ 2 + 55 ^ 2)

@[expose] noncomputable def loss : Scheme → ℝ
  | .taylor => 1
  | .chebyshev => 120 / 113

@[expose] noncomputable def hom : Scheme → ℝ
  | .taylor => Real.sqrt (20 / 3)
  | .chebyshev => Real.sqrt 5

/-- Uniform factors for every interval, including the source, and the terminal copies. -/
@[expose] noncomputable def aFactor : Scheme → ℝ
  | .taylor => Real.sqrt (40 / 3)
  | .chebyshev => 65

@[expose] noncomputable def dFactor : Scheme → ℝ
  | .taylor => Real.sqrt 2
  | .chebyshev => 29

@[expose] noncomputable def upper (s : Scheme) (C : ℝ) : ℝ :=
  match s with
  | .taylor => Real.sqrt (1 + 46 * C ^ 2 / 3)
  | .chebyshev => 72 * C

theorem factors (s : Scheme) :
    0 ≤ loss s ∧ 0 ≤ hom s ∧ 0 ≤ aFactor s ∧ 0 ≤ dFactor s ∧
    sourceA s ≤ aFactor s ∧ loss s * sourceD s ≤ dFactor s ∧
    hom s * loss s * sourceD s ≤ aFactor s := by
  cases s with
  | taylor =>
    unfold loss hom aFactor dFactor sourceA sourceD
    refine ⟨zero_le_one, Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
      le_rfl, by rw [one_mul], ?_⟩
    rw [mul_one, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 20 / 3)]
    norm_num
  | chebyshev =>
    unfold loss hom aFactor dFactor sourceA sourceD
    refine ⟨by norm_num, Real.sqrt_nonneg _, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
    · exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    · have h : Real.sqrt 5 ≤ (9 : ℝ) / 4 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
        (by norm_num : (0 : ℝ) ≤ 120 / 113)) (by norm_num : (0 : ℝ) ≤ 27)).trans (by norm_num)

theorem upper_sq (s : Scheme) (hC : 1 ≤ C) :
    0 ≤ upper s C ∧
    1 + (aFactor s * C) ^ 2 + (dFactor s * C) ^ 2 ≤ upper s C ^ 2 := by
  cases s with
  | taylor =>
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    simp only [upper, aFactor, dFactor, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 40 / 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 46 * C ^ 2 / 3)]
    exact le_of_eq (by ring1)
  | chebyshev =>
    have h1 : 1 ≤ C ^ 2 := one_le_pow₀ hC
    refine ⟨mul_nonneg (by norm_num : (0:ℝ) ≤ 72) (zero_le_one.trans hC), ?_⟩
    simp only [upper, aFactor, dFactor]
    linarith only [h1]

/-- Inputs from the local analysis, independent of the interval count and weights.
P is the homogeneous endpoint transfer, Z the homogeneous stack, q the dagger norm.
The first two inequalities apply after h complete homogeneous steps.
The last two split off arbitrary incoming data a. The source has start v − a
and all auxiliary residuals. This is the interval form of the Taylor estimates
in the Taylor endpoint lemma and of cmp:local, cmp:cstack and Poisson stability.
The map Z can take values in any normed space F containing the local stack. -/
structure LocalEstimates (s : Scheme) (d : ℕ) (τ C : ℝ) (H : E →ₗ[ℝ] E)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  P : E →ₗ[ℝ] E
  Z : E →ₗ[ℝ] F
  q : E → ℝ
  stable : ∀ (n : ℕ) (v : E), ‖(P ^ n) v‖ ≤ loss s * q v ∧
    ‖Z ((P ^ n) v)‖ ≤ hom s * loss s * q v
  source : ∀ (a v : E) (g : ℕ → E),
    let r := block d (v - a) (auxRow s d τ H v g)
    q (endpoint s d v g - P a) ≤ sourceD s * C * r ∧
    block d v g ≤ ‖Z a‖ + sourceA s * C * r

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Clock-scaled source mass up through interval n. -/
@[expose] noncomputable def mass (ω : ℕ → ℝ) (d : ℕ) (y : Rows E) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (ω (i+1))⁻¹ * stack d y (i+1)

omit [NormedSpace ℝ E] in
private theorem mass_mono (hω : ∀ i, 1 ≤ i → i ≤ m → 0 < ω i ∧ ω i ≤ 1)
    (d : ℕ) (y : Rows E) {n : ℕ} (hn : n ≤ m) : mass ω d y n ≤ mass ω d y m :=
  sum_le_sum_of_subset_of_nonneg (range_mono hn) fun i hi _ =>
    mul_nonneg (inv_pos.mpr (hω (i+1) (Nat.succ_pos _) (mem_range.mp hi)).1).le (stack_nn _ _ _)

omit [NormedSpace ℝ E] in
private theorem mass_step (d : ℕ) (y : Rows E) (i : ℕ) (hp : 0 < ω (i+1)) (k : ℝ) :
    k * ω (i+1) * mass ω d y (i+1) =
      k * ω (i+1) * mass ω d y i + k * stack d y (i+1) := by
  rw [mass, sum_range_succ, mul_add, ← mul_assoc _ _ (stack _ _ _),
    mul_assoc k _ (ω (i+1))⁻¹, mul_inv_cancel₀ hp.ne', mul_one, mass]

@[expose] noncomputable def finish (s : Scheme) (d : ℕ) (x : Rows E) (i : ℕ) : E :=
  endpoint s d (x.start i) (x.aux i)

@[expose] noncomputable def incoming (s : Scheme) (d : ℕ) (ω : ℕ → ℝ) (x : Rows E)
    (i : ℕ) : E :=
  if i = 0 then 0 else (ω (i+1) / ω i) • finish s d x i

private theorem source_step (loc : LocalEstimates s d τ C H F)
    (m : ℕ) (ω : ℕ → ℝ) (x : Rows E) (i : ℕ) :
    let y := L s m d ω τ H x
    let a := incoming s d ω x i
    loc.q (finish s d x (i+1) - loc.P a) ≤ sourceD s * C * stack d y (i+1) ∧
    stack d x (i+1) ≤ ‖loc.Z a‖ + sourceA s * C * stack d y (i+1) := by
  simpa [stack, L, incoming, finish] using
    loc.source (incoming s d ω x i) (x.start (i+1)) (x.aux (i+1))

private theorem incoming_est {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : E →ₗ[ℝ] G) (x y : Rows E) (k : ℝ) {i : ℕ} (hi : i < m)
    (hω : ∀ j, 1 ≤ j → j ≤ m → 0 < ω j ∧ ω j ≤ 1)
    (h : 1 ≤ i → ‖g (finish s d x i)‖ ≤ k * ω i * mass ω d y i) :
    ‖g (incoming s d ω x i)‖ ≤ k * ω (i+1) * mass ω d y i := by
  by_cases hz : i = 0
  · simp [incoming, hz, mass]
  have hp := (hω i (by omega) hi.le).1
  have hq := (hω (i+1) (Nat.succ_pos _) hi).1
  rw [incoming, ite_eq_right hz, map_smul, norm_smul, Real.norm_of_nonneg (div_pos hq hp).le]
  apply (mul_le_mul_of_nonneg_left (h (by omega)) (div_pos hq hp).le).trans_eq
  rw [← mul_assoc, mul_left_comm _ k, div_mul_cancel₀ _ hp.ne']

/-- Propagate any linear observation of the endpoint. The loss is paid
once per source, even if many later intervals follow it. -/
theorem propagate {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (loc : LocalEstimates s d τ C H F) (g : E →ₗ[ℝ] G) (x : Rows E)
    (hω : ∀ j, 1 ≤ j → j ≤ m → 0 < ω j ∧ ω j ≤ 1)
    {b k : ℝ} (hb : 0 ≤ b) (hk : b * sourceD s * C ≤ k)
    (hg : ∀ n : ℕ, ∀ v, ‖g ((loc.P ^ n) v)‖ ≤ b * loc.q v)
    (i : ℕ) (hi : i ≤ m) (hi0 : 1 ≤ i) (n : ℕ) :
    ‖g ((loc.P ^ n) (finish s d x i))‖ ≤ k * ω i * mass ω d (L s m d ω τ H x) i := by
  induction i generalizing n with
  | zero => omega
  | succ i ih =>
    let a := incoming s d ω x i
    let y := L s m d ω τ H x
    let v := finish s d x (i+1) - loc.P a
    have hprev : ‖g ((loc.P ^ (n+1)) a)‖ ≤ k * ω (i+1) * mass ω d y i :=
      incoming_est (s := s) (d := d) (g.comp (loc.P ^ (n+1))) x y k hi hω
        (fun h => ih (Nat.le_of_succ_le hi) h (n+1))
    have hnew : ‖g ((loc.P ^ n) v)‖ ≤ k * stack d y (i+1) := by
      apply (hg n v).trans
      apply (mul_le_mul_of_nonneg_left (source_step loc m ω x i).1 hb).trans
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hk (stack_nn _ _ _)
    have he : finish s d x (i+1) = loc.P a + v := (add_sub_cancel _ _).symm
    rw [he, map_add, map_add, mass_step d _ i (hω _ hi0 hi).1]
    rw [pow_succ, mul_apply_eq_comp] at hprev
    exact (norm_add_le _ _).trans (add_le_add hprev hnew)

omit [NormedSpace ℝ E] in
private theorem mass_nn (hω : ∀ i, 1 ≤ i → i ≤ m → 0 < ω i ∧ ω i ≤ 1)
    (d : ℕ) (y : Rows E) : 0 ≤ mass ω d y m :=
  sum_nonneg fun i hi =>
    mul_nonneg (inv_pos.mpr (hω (i+1) (Nat.succ_pos _) (mem_range.mp hi)).1).le (stack_nn _ _ _)

theorem stack_bound (loc : LocalEstimates s d τ C H F) (x : Rows E)
    (hC : 1 ≤ C) (hω : ∀ j, 1 ≤ j → j ≤ m → 0 < ω j ∧ ω j ≤ 1)
    {i : ℕ} (hi : i < m) :
    stack d x (i+1) ≤ aFactor s * C * mass ω d (L s m d ω τ H x) m := by
  obtain ⟨hl, hb, ha, _, hs, _, hk⟩ := factors s
  let y := L s m d ω τ H x
  have hc := zero_le_one.trans hC
  have hp := hω (i+1) (Nat.succ_pos _) hi
  have hg : ‖loc.Z (incoming s d ω x i)‖ ≤ aFactor s * C * ω (i+1) * mass ω d y i := by
    apply incoming_est loc.Z x y _ hi hω
    intro h
    simpa only [pow_zero, one_apply_eq_self] using
      propagate loc loc.Z x hω (mul_nonneg hb hl) (mul_le_mul_of_nonneg_right hk hc)
        (fun n v => (loc.stable n v).2) i hi.le h 0
  apply (source_step loc m ω x i).2.trans
  apply (add_le_add hg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hc)
    (stack_nn d y (i+1)))).trans
  rw [← mass_step d y i hp.1, mul_assoc (aFactor s * C)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha hc)
  exact (mul_le_of_le_one_left (mass_nn (m := i+1)
    (fun j hj hji => hω j hj (hji.trans hi)) d y) hp.2).trans (mass_mono hω d y hi)

/-- A copy is the final endpoint plus a prefix of the copy residuals. -/
theorem copy_prefix (s : Scheme) (m d : ℕ) (ω : ℕ → ℝ) (τ : ℝ) (H : E →ₗ[ℝ] E)
    (x : Rows E) (j : ℕ) :
    x.copy (j+1) = finish s d x m + ∑ i ∈ range (j+1), (L s m d ω τ H x).copy (i+1) := by
  induction j with
  | zero => simp [finish, L]
  | succ j ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    simp [L]

theorem copies_bound (loc : LocalEstimates s d τ C H F) (x : Rows E) (hm : 1 ≤ m)
    (hC : 1 ≤ C) (hω : ∀ j, 1 ≤ j → j ≤ m → 0 < ω j ∧ ω j ≤ 1)
    (hEnd : ω m = 1) {j : ℕ} (hj : j < m) :
    let y := L s m d ω τ H x
    ‖x.copy (j+1)‖ ≤ dFactor s * C * mass ω d y m + ∑ i ∈ range m, ‖y.copy (i+1)‖ := by
  obtain ⟨hl, _, _, _, _, hk, _⟩ := factors s
  have he := propagate loc (LinearMap.id : E →ₗ[ℝ] E) x hω hl
    (mul_le_mul_of_nonneg_right hk (zero_le_one.trans hC))
    (fun n v => (loc.stable n v).1) m le_rfl hm 0
  rw [pow_zero, one_apply_eq_self, LinearMap.id_apply, hEnd, mul_one] at he
  rw [copy_prefix s m d ω τ H x j]
  exact (norm_add_le _ _).trans (add_le_add he ((norm_sum_le _ _).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono hj) fun _ _ _ => norm_nonneg _)))

/-- The two-column Cauchy–Schwarz estimate includes the independent copy input. -/
private theorem two_column (a b u v : ℝ) :
    (a * u) ^ 2 + (b * u + v) ^ 2 ≤ (1 + a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by
  calc
    _ ≤ (a * u) ^ 2 + (b * u + v) ^ 2 + ((a * v) ^ 2 + (u - b * v) ^ 2) :=
      le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by ring1

omit [NormedSpace ℝ E] in
theorem residual_energy (y : Rows E) (d : ℕ)
    (hω : ∀ j, 1 ≤ j → j ≤ m → 0 < ω j ∧ ω j ≤ 1) :
    mass ω d y m ^ 2 + (∑ i ∈ range m, ‖y.copy (i+1)‖) ^ 2 ≤ W ω m * ‖y.pack m d‖ ^ 2 := by
  have hw : (m : ℝ) ≤ W ω m := by
    calc
      (m : ℝ) = ∑ _i ∈ range m, (1 : ℝ) := by simp
      _ ≤ W ω m := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hp, h1⟩ := hω (i+1) (Nat.succ_pos _) (mem_range.mp hi)
        exact one_le_pow₀ ((one_le_inv₀ hp).mpr h1)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1 : ℝ))
    (fun i => ‖y.copy (i+1)‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hc
  rw [packed_energy, mul_add]
  exact add_le_add (Finset.sum_mul_sq_le_sq_mul_sq (range m)
    (fun i => (ω (i+1))⁻¹) (fun i => stack d y (i+1)))
    (hc.trans (mul_le_mul_of_nonneg_right hw (sum_nonneg fun _ _ => sq_nonneg _)))

/-- An a priori bound on every history, before assuming invertibility. -/
theorem history_bound (loc : LocalEstimates s d τ C H F) (x : Rows E) (hm : 1 ≤ m)
    (hC : 1 ≤ C) (hω : ∀ j, 1 ≤ j → j ≤ m → 0 < ω j ∧ ω j ≤ 1) (hEnd : ω m = 1) :
    ‖x.pack m d‖ ≤ (m : ℝ) * clockCost ω m * upper s C *
      ‖(L s m d ω τ H x).pack m d‖ := by
  let y := L s m d ω τ H x
  let u := mass ω d y m
  let v := ∑ i ∈ range m, ‖y.copy (i+1)‖
  let a := aFactor s * C
  let b := dFactor s * C
  obtain ⟨hu, hsq⟩ := upper_sq s hC
  have hc := clockCost_pos ω hm hω
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
    (mul_nonneg (mul_nonneg hm' hc.le) hu) (norm_nonneg _))).mp
  calc
    ‖x.pack m d‖ ^ 2 ≤ (∑ _i ∈ range m, (a * u) ^ 2) +
        ∑ _j ∈ range m, (b * u + v) ^ 2 := by
      rw [packed_energy]
      exact add_le_add
        (sum_le_sum fun i hi => pow_le_pow_left₀ (stack_nn _ _ _)
          (stack_bound loc x hC hω (mem_range.mp hi)) 2)
        (sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _)
          (copies_bound loc x hm hC hω hEnd (mem_range.mp hj)) 2)
    _ = (m : ℝ) * ((a * u) ^ 2 + (b * u + v) ^ 2) := by
      rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, mul_add]
    _ ≤ (m : ℝ) * (upper s C ^ 2 * (W ω m * ‖y.pack m d‖ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hm'
      exact (two_column a b u v).trans (mul_le_mul hsq (residual_energy y d hω)
        (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    _ = ((m : ℝ) * clockCost ω m * upper s C * ‖y.pack m d‖) ^ 2 := by
      rw [W_clockCost ω hm]
      ring1

/-- The dyadic clock with exponent 3/8. The quotient avoids truncated subtraction. -/
@[expose] noncomputable def base : ℝ := (2 : ℝ) ^ ((3 : ℝ) / 8)

@[expose] noncomputable def clock (m i : ℕ) : ℝ :=
  base ^ Nat.log 2 i / base ^ Nat.log 2 m

theorem base_bounds : 1 ≤ base ∧ base ≤ 13 / 10 := by
  refine ⟨Real.one_le_rpow (by norm_num) (by norm_num), ?_⟩
  apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by norm_num)
  rw [base, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (3 : ℝ) / 8 * (↑(8 : ℕ) : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem clock_weights (m : ℕ) :
    (∀ i, 1 ≤ i → i ≤ m → 0 < clock m i ∧ clock m i ≤ 1) ∧ clock m m = 1 := by
  have hb := base_bounds.1
  have hp := zero_lt_one.trans_le hb
  have hm := pow_pos hp (Nat.log 2 m)
  refine ⟨fun i _ hi => ⟨div_pos (pow_pos hp _) hm, (div_le_one hm).mpr ?_⟩,
    div_self hm.ne'⟩
  exact pow_le_pow_right₀ hb (Nat.log_mono_right hi)

theorem clock_ratio (m : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    clock m (i+1) / clock m i ≤ base := by
  have hb := base_bounds.1
  have hp := zero_lt_one.trans_le hb
  have hlog : Nat.log 2 (i+1) ≤ Nat.log 2 i + 1 := by
    have h := Nat.log_mono_right (b := 2) (show i+1 ≤ 2*i by omega)
    rwa [Nat.mul_comm 2 i, Nat.log_mul_base Nat.one_lt_two (by omega : i ≠ 0)] at h
  rw [clock, clock, div_div_div_cancel_right₀ (pow_pos hp (Nat.log 2 m)).ne']
  apply (div_le_iff₀ (pow_pos hp _)).mpr
  rw [← pow_succ']
  exact pow_le_pow_right₀ hb hlog

variable {M : History E m d →ₗ[ℝ] History E m d}
  {e : History E m d ≃L[ℝ] History E m d}

/-- A square realization of the rows is invertible by the a priori estimate. -/
theorem invertible [FiniteDimensional ℝ E] (loc : LocalEstimates s d τ C H F)
    (hM : ∀ x : Rows E, M (x.pack m d) = (L s m d ω τ H x).pack m d)
    (hm : 1 ≤ m) (hC : 1 ≤ C)
    (hω : ∀ j, 1 ≤ j → j ≤ m → 0 < ω j ∧ ω j ≤ 1) (hEnd : ω m = 1) :
    ∃ e : History E m d ≃L[ℝ] History E m d,
      (∀ z, e z = M z) ∧ Represents s ω τ H e ∧
      inverseNorm e ≤ (m : ℝ) * clockCost ω m * upper s C := by
  have hest (z : History E m d) :
      ‖z‖ ≤ (m : ℝ) * clockCost ω m * upper s C * ‖M z‖ := by
    obtain ⟨x, rfl⟩ := pack_surjective m d z
    rw [hM x]
    exact history_bound loc x hm hC hω hEnd
  have hinj : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro z hz
    have h := hest z
    rw [hz, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  let e := (LinearEquiv.ofInjectiveEndo M hinj).toContinuousLinearEquiv
  refine ⟨e, fun _ => rfl, hM, ?_⟩
  apply e.symm.toContinuousLinearMap.opNorm_le_bound
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (clockCost_pos ω hm hω).le) (upper_sq s hC).1)
  intro z
  have hh := hest (e.symm z)
  change ‖e.symm z‖ ≤ _ * ‖e (e.symm z)‖ at hh
  rwa [e.apply_symm_apply] at hh

/-- The last terminal column has norm one for either system. -/
theorem forward_lower [Nontrivial E] (hL : Represents s ω τ H e) (hm : 1 ≤ m) :
    1 ≤ ‖e.toContinuousLinearMap‖ := by
  obtain ⟨u, hu⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  let x : Rows E :=
    { start := fun _ => 0
      aux := fun _ _ => 0
      copy := fun j => if j = m then u else 0 }
  have hz : ‖x.pack m d‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [pack_norm_sq]
    have hs : (∑ l ∈ range m, ‖x.copy (l+1)‖ ^ 2) = 1 := by
      rw [sum_eq_single_of_mem (m-1) (mem_range.mpr (by omega))]
      · simp [x, Nat.sub_add_cancel hm, hu]
      · intro b _ hb
        simp [x, show b+1 ≠ m by omega]
    rw [hs]
    simp [x]
  have hfix : e (x.pack m d) = x.pack m d := by
    rw [hL]
    apply PiLp.ext
    intro i
    rcases i with ((i | ⟨i,j⟩) | l)
    · simp [Rows.pack, x, L, endpoint]
    · cases s <;> simp [Rows.pack, x, L, auxRow, chebM]
    · simp [Rows.pack, x, L, endpoint, l.isLt.ne]
  have ht := e.toContinuousLinearMap.le_opNorm (x.pack m d)
  change ‖e (x.pack m d)‖ ≤ ‖e.toContinuousLinearMap‖ * ‖x.pack m d‖ at ht
  rwa [hfix, hz, mul_one] at ht

/-- A stationary unit mode makes the variational minimum vanish. -/
theorem sigma_zero [Nontrivial E] [FiniteDimensional ℝ E] {u : E}
    (hu : ‖u‖ = 1) (hHu : H u = 0) : sigmaMin H = 0 := by
  obtain ⟨v, _, hv⟩ := sigmaMin_attained H
  have hmem : (0 : ℝ) ∈ (fun w : E => ‖H w‖) '' Metric.sphere (0 : E) 1 :=
    ⟨u, by simpa [Metric.mem_sphere] using hu, by simp [hHu]⟩
  exact le_antisymm (csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _⟩ hmem)
    (hv ▸ norm_nonneg (H v))

/-- Use Lemma 11.1c with χ = 0 on the shifted first block. -/
theorem stationary_lower [Nontrivial E] [FiniteDimensional ℝ E]
    (hL : Represents s ω τ H e) (hm : 1 ≤ m) (hd : 1 ≤ d) (ht : 0 < τ)
    (hω : ∀ j, 1 ≤ j → j ≤ m → 0 < ω j ∧ ω j ≤ 1) (hEnd : ω m = 1)
    {u : E} (hu : ‖u‖ = 1) (hHu : H u = 0) :
    (m : ℝ) * clockCost ω m ≤ inverseNorm e := by
  apply (inverse_lower_bounds hL rfl (mul_pos (Nat.cast_pos.mpr hm) ht) hm hd hω hEnd).2.2
  rw [chi, sigma_zero hu hHu, mul_zero]
  exact zero_le_one

/-! The four branches encode the physical diagonal, the single generator
term, the endpoint shift and the copy diagonal with its negative shift.
The padded scales below give 8 for Taylor and 30 for Chebyshev. -/

private theorem sum_four {V : Type*} [AddCommMonoid V] (f : Fin 4 → V) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
  simp [Fin.sum_univ_succ]

@[expose] noncomputable def scale : Scheme → ℝ
  | .taylor => 8
  | .chebyshev => 30

@[expose] noncomputable def weight (s : Scheme) (i : Fin 4) : ℝ :=
  match s with
  | .taylor => 2
  | .chebyshev => if i = 1 then 21 else if i = 2 then 5 else 2

theorem scale_bounds (s : Scheme) : 0 < scale s ∧ scale s ≤ 30 ∧
    (∀ i, 0 ≤ weight s i) ∧ ∑ i, weight s i = scale s := by
  rw [sum_four]
  cases s <;> norm_num [scale, weight]
  intro i
  split_ifs <;> norm_num

/-- The primitive normalization budgets in the resource comparison fit the padded branches. -/
theorem scale_padding :
    base * Real.sqrt 2 ≤ weight .taylor 2 ∧
    6 * (2 + Real.sqrt 2) ≤ weight .chebyshev 1 ∧
    base * (1 + 2 * Real.sqrt 2) ≤ weight .chebyshev 2 := by
  have h : Real.sqrt 2 ≤ (99 : ℝ) / 70 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hb := base_bounds.2
  refine ⟨(mul_le_mul hb h (Real.sqrt_nonneg _) (by norm_num)).trans ?_, ?_, ?_⟩
  · norm_num [weight]
  · norm_num [weight]
    linarith only [h]
  · have h1 := mul_le_mul_of_nonneg_right hb
      (by positivity : 0 ≤ 1 + 2 * Real.sqrt 2)
    apply h1.trans
    norm_num [weight]
    linarith only [h]

/-- Rowwise splitting, including the first copy's dependence on the last endpoint. -/
@[expose] noncomputable def piece (s : Scheme) (m d : ℕ) (ω : ℕ → ℝ) (τ : ℝ)
    (H : E →ₗ[ℝ] E) (x : Rows E) (i : Fin 4) : Rows E :=
  let y := L s m d ω τ H x
  let diag := fun (a j : ℕ) => ((j : ℝ) / dyadic j) • x.aux a j
  if i = 0 then ⟨x.start, diag, fun _ => 0⟩
  else if i = 1 then ⟨fun _ => 0, fun a j => y.aux a j - diag a j, fun _ => 0⟩
  else if i = 2 then ⟨fun a => y.start a - x.start a, fun _ _ => 0,
    fun l => if l = 1 then -finish s d x m else 0⟩
  else ⟨fun _ => 0, fun _ _ => 0, fun l => x.copy l - if l = 1 then 0 else x.copy (l-1)⟩

theorem assemble_rows (s : Scheme) (m d : ℕ) (ω : ℕ → ℝ) (τ : ℝ)
    (H : E →ₗ[ℝ] E) (x : Rows E) :
    ∑ i, (piece s m d ω τ H x i).pack m d = (L s m d ω τ H x).pack m d := by
  rw [sum_four]
  apply PiLp.ext
  intro i
  rcases i with ((i | ⟨i,j⟩) | l)
  · simp [PiLp.add_apply, Rows.pack, piece]
  · simp [PiLp.add_apply, Rows.pack, piece]
  · by_cases h : l.val = 0 <;>
      simp [PiLp.add_apply, Rows.pack, piece, L, finish, h, sub_eq_add_neg, add_comm]

/-- A common signal subspace for the four primitive encodings.
The two families of free isometries are fixed before the oracle is supplied. -/
structure Ports (V U : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] where
  put : V →ₗᵢ[ℝ] U
  get : U →ₗ[ℝ] V
  retract : ∀ x, get (put x) = x
  contract : ∀ y, ‖get y‖ ≤ ‖y‖
  before : Fin 4 → U ≃ₗᵢ[ℝ] U
  after : Fin 4 → U ≃ₗᵢ[ℝ] U

abbrev Channels (U : Type*) := PiLp 2 (fun _ : Fin 4 => U)

variable {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- One controlled oracle, active on selector value 1 alone. -/
@[expose] noncomputable def query (O : U ≃ₗᵢ[ℝ] U) (i : Fin 4) : U ≃ₗᵢ[ℝ] U :=
  if i = 1 then O else .refl ℝ U

@[expose] noncomputable def select (p : Ports V U) (O : U ≃ₗᵢ[ℝ] U) :
    Channels U ≃ₗᵢ[ℝ] Channels U :=
  (LinearIsometryEquiv.piLpCongrRight 2 p.before).trans
    ((LinearIsometryEquiv.piLpCongrRight 2 (query O)).trans
      (LinearIsometryEquiv.piLpCongrRight 2 p.after))

@[expose] noncomputable def amp (s : Scheme) (i : Fin 4) : ℝ :=
  Real.sqrt (weight s i / scale s)

private theorem amp_sq (s : Scheme) (i : Fin 4) :
    amp s i ^ 2 = weight s i / scale s :=
  Real.sq_sqrt (div_nonneg ((scale_bounds s).2.2.1 i) (scale_bounds s).1.le)

theorem amp_unit (s : Scheme) : ∑ i, amp s i ^ 2 = 1 := by
  simp only [amp_sq, ← sum_div, (scale_bounds s).2.2.2, div_self (scale_bounds s).1.ne']

@[expose] noncomputable def prepare (s : Scheme) (p : Ports V U) : V →ₗᵢ[ℝ] Channels U where
  toFun x := WithLp.toLp 2 fun i => amp s i • p.put x
  map_add' x y := by apply PiLp.ext; intro i; simp [smul_add]
  map_smul' c x := by apply PiLp.ext; intro i; simp [smul_comm (amp s i) c]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    change (∑ i, ‖amp s i • p.put x‖ ^ 2) = ‖x‖ ^ 2
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      LinearIsometry.norm_map, ← sum_mul, amp_unit, one_mul]

@[expose] noncomputable def readout (s : Scheme) (p : Ports V U) : Channels U →ₗ[ℝ] V where
  toFun y := ∑ i, amp s i • p.get (y i)
  map_add' x y := by simp [smul_add, sum_add_distrib]
  map_smul' c y := by
    simp only [PiLp.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _

theorem readout_prepare (s : Scheme) (p : Ports V U) (x : V) :
    readout s p (prepare s p x) = x := by
  change ∑ i, amp s i • p.get (amp s i • p.put x) = x
  simp only [map_smul, p.retract, smul_smul, ← sq, ← sum_smul, amp_unit, one_smul]

theorem readout_contract (s : Scheme) (p : Ports V U) (y : Channels U) :
    ‖readout s p y‖ ≤ ‖y‖ := by
  change ‖∑ i, amp s i • p.get (y i)‖ ≤ ‖y‖
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, amp s i * ‖y i‖ := by
      apply sum_le_sum
      intro i _
      have ha : 0 ≤ amp s i := Real.sqrt_nonneg _
      rw [norm_smul, Real.norm_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (p.contract _) ha
    _ ≤ ‖y‖ := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
      apply (sum_mul_sq_le_sq_mul_sq univ (amp s) (fun i => ‖y i‖)).trans_eq
      rw [amp_unit, one_mul, PiLp.norm_sq_eq_of_L2]

/-- Correctness of the individual primitive compressions in the resource comparison.
The oracle is used only on branch 1. No whole-history estimate appears here. -/
@[expose] def Primitives (s : Scheme) (ω : ℕ → ℝ) (τ : ℝ) (H : E →ₗ[ℝ] E)
    (p : Ports (History E m d) U) (O : U ≃ₗᵢ[ℝ] U) : Prop :=
  ∀ (x : Rows E) (i : Fin 4),
    weight s i • p.get (p.after i (query O i (p.before i (p.put (x.pack m d))))) =
      (piece s m d ω τ H x i).pack m d

/-- The unnormalized matrix obtained by compressing the one-query isometry. -/
@[expose] noncomputable def decoded (s : Scheme) (p : Ports V U) (O : U ≃ₗᵢ[ℝ] U) :
    V →ₗ[ℝ] V :=
  scale s • ((readout s p).comp
    ((select p O).toLinearEquiv.toLinearMap.comp (prepare s p).toLinearMap))

theorem decoded_apply (s : Scheme) (p : Ports V U) (O : U ≃ₗᵢ[ℝ] U) (x : V) :
    decoded s p O x = scale s • readout s p (select p O (prepare s p x)) := rfl

theorem decoded_bound (s : Scheme) (p : Ports V U) (O : U ≃ₗᵢ[ℝ] U) (x : V) :
    ‖decoded s p O x‖ ≤ scale s * ‖x‖ := by
  rw [decoded_apply, norm_smul, Real.norm_of_nonneg (scale_bounds s).1.le]
  apply mul_le_mul_of_nonneg_left _ (scale_bounds s).1.le
  apply (readout_contract s p _).trans_eq
  rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

variable {p : Ports (History E m d) U} {O : U ≃ₗᵢ[ℝ] U}

/-- The weighted superposition of primitive blocks encodes the exact
TrialHistory.L rows for every input. -/
theorem one_query_rows (hp : Primitives s ω τ H p O) (x : Rows E) :
    decoded s p O (x.pack m d) = (L s m d ω τ H x).pack m d := by
  rw [decoded_apply, ← assemble_rows]
  change scale s • (∑ i, amp s i • p.get
    (p.after i (query O i (p.before i (amp s i • p.put (x.pack m d)))))) = _
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul, map_smul, map_smul, map_smul, smul_smul (amp s i), ← sq, amp_sq,
    smul_smul, mul_div_cancel₀ _ (scale_bounds s).1.ne']
  exact hp x i

/-- The bound on C for fixed R is independent of the truncation N. -/
@[expose] noncomputable def liftCost (R : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (∑ j ∈ range N, R ^ j)

theorem lift_bounds {R : ℝ} {N : ℕ} (hR : 0 ≤ R) (hr : R < 1) (hN : 1 ≤ N) :
    1 ≤ liftCost R N ∧ liftCost R N ≤ Real.sqrt (1 / (1 - R)) := by
  constructor
  · apply Real.one_le_sqrt.mpr
    calc
      (1 : ℝ) = R ^ 0 := (pow_zero _).symm
      _ ≤ ∑ j ∈ range N, R ^ j :=
        single_le_sum (f := fun j => R ^ j) (fun j _ => pow_nonneg hR j) (mem_range.mpr hN)
  · apply Real.sqrt_le_sqrt
    apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
    have hsum (n : ℕ) : (∑ j ∈ range n, R ^ j) * (1 - R) = 1 - R ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring1
    rw [hsum]
    exact sub_le_self _ (pow_nonneg hR _)

private theorem uniform_upper (s : Scheme) (hC : 1 ≤ C) : upper s C ≤ 72 * C := by
  cases s with
  | chebyshev => exact le_rfl
  | taylor =>
    have h1 : 1 ≤ C ^ 2 := one_le_pow₀ hC
    apply Real.sqrt_le_iff.mpr
    exact ⟨mul_nonneg (by norm_num) (zero_le_one.trans hC), by linarith only [h1]⟩

/-- A stationary eigenvector of the first diagonal block lifts into ker H
when the shifted first column has the stated form. -/
theorem shifted_mode {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : G →ₗᵢ[ℝ] E) (F₁ : G →ₗ[ℝ] G) (δ : ℝ) (w : G)
    (hw : ‖w‖ = 1) (hFw : F₁ w = (-δ) • w)
    (hcol : ∀ v, H (J v) = J (F₁ v + δ • v)) :
    ‖J w‖ = 1 ∧ H (J w) = 0 := by
  rw [J.norm_map, hw, hcol, hFw, neg_smul, neg_add_cancel, map_zero]
  exact ⟨rfl, rfl⟩


/-! Discharge the local split in LocalEstimates from earlier, zero-incoming
interval estimates. Only this part depends on the choice of stage equations. -/

/-- ℓ² norm of the auxiliary residuals alone. -/
@[expose] noncomputable def auxSize (d : ℕ) (g : ℕ → E) : ℝ :=
  Real.sqrt (∑ j ∈ range d, ‖g (j+1)‖ ^ 2)

omit [NormedSpace ℝ E] in
private theorem block_sq (d : ℕ) (v : E) (g : ℕ → E) :
    block d v g ^ 2 = ‖v‖ ^ 2 + auxSize d g ^ 2 := by
  have h := sum_nonneg (s := range d) (f := fun j => ‖g (j+1)‖ ^ 2)
    (fun _ _ => sq_nonneg _)
  rw [block, auxSize, Real.sq_sqrt (add_nonneg (sq_nonneg _) h), Real.sq_sqrt h]

omit [NormedSpace ℝ E] in
private theorem block_sub (d : ℕ) (v a : E) (g h : ℕ → E) :
    block d v g ≤ block d a h + block d (v-a) (g-h) := by
  let z := fun (b : E) (f : ℕ → E) =>
    (Rows.mk (fun _ => b) (fun _ => f) (fun _ => (0:E))).pack 1 d
  have hz (b : E) (f : ℕ → E) : ‖z b f‖ = block d b f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    simp [z, packed_energy, stack, block]
  have hs : z v g - z a h = z (v-a) (g-h) := by
    apply PiLp.ext
    intro i
    rcases i with ((i | ⟨i,j⟩) | l) <;> simp [z, Rows.pack, PiLp.sub_apply]
  rw [← hz, ← hz, ← hz, ← hs, add_comm]
  exact norm_le_norm_sub_add _ _

private theorem chebM_sub (d : ℕ) (v a : E) (g h : ℕ → E) (l : ℕ) :
    chebM d (v-a) (g-h) l = chebM d v g l - chebM d a h l := by
  by_cases hi : l < d
  · simp only [chebM, ite_eq_left hi, Pi.sub_apply, smul_sub, sum_sub_distrib]
    by_cases hz : l = 0 <;> simp [hz, sub_add_sub_comm]
  · simp [chebM, hi]

private theorem aux_sub (s : Scheme) (d : ℕ) (τ : ℝ) (H : E →ₗ[ℝ] E)
    (v a : E) (g h : ℕ → E) (j : ℕ) :
    auxRow s d τ H (v-a) (g-h) j = auxRow s d τ H v g j - auxRow s d τ H a h j := by
  cases s with
  | taylor =>
    by_cases hj : j = 1 <;>
      simp only [auxRow, hj, ite_true, ite_false, Pi.sub_apply, map_sub, smul_sub,
        sub_sub_sub_comm]
  | chebyshev =>
    simp only [auxRow, chebM_sub, sub_add_sub_comm, map_sub, Pi.sub_apply, smul_sub]
    exact sub_sub_sub_comm _ _ _ _

/-- Earlier results used on a single interval. For Taylor these are the source
estimates of Lemma 11.1a. For Chebyshev, B is the supremum in cmp:local,
with the coefficient estimate immediately before cmp:cstack. -/
@[expose] def SourceEstimate (s : Scheme) (d : ℕ) (τ C : ℝ) (H : E →ₗ[ℝ] E)
    (q : E → ℝ) (v : E) (g : ℕ → E) : Prop :=
  let f := auxRow s d τ H v g
  let r := block d v f
  let z := endpoint s d v g
  match s with
  | .taylor => q z ≤ Real.sqrt 2 * C * r ∧ block d v g ≤ Real.sqrt (40 / 3) * r
  | .chebyshev => ∃ B : ℝ, q z ≤ B ∧
      B ≤ (120 / 113) * q v + 3 * (2 * Real.pi + 2) * C * auxSize d f ∧
      auxSize d g ≤ 2 * B + auxSize d f

/-- The homogeneous solution, its propagation estimates, and local input
estimates. There is no clock, number of copies or global solve in these data. -/
structure IntervalData (s : Scheme) (d : ℕ) (τ C : ℝ) (H : E →ₗ[ℝ] E)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  P : E →ₗ[ℝ] E
  Z : E →ₗ[ℝ] F
  q : E → ℝ
  q_le : ∀ v, q v ≤ C * ‖v‖
  homogeneous : ∀ a, ∃ h : ℕ → E, endpoint s d a h = P a ∧ block d a h = ‖Z a‖ ∧
    ∀ j, 1 ≤ j → j ≤ d → auxRow s d τ H a h j = 0
  stable : ∀ (n : ℕ) (v : E), ‖(P ^ n) v‖ ≤ loss s * q v ∧
    ‖Z ((P ^ n) v)‖ ≤ hom s * loss s * q v
  source : ∀ v g, SourceEstimate s d τ C H q v g

/-- Derive the 27 and 55 factors and combine them in the squared stack norm. -/
theorem source_bounds (hC : 1 ≤ C) {q : E → ℝ} (hq : ∀ v, q v ≤ C * ‖v‖)
    (v : E) (g : ℕ → E) (hs : SourceEstimate s d τ C H q v g) :
    let r := block d v (auxRow s d τ H v g)
    q (endpoint s d v g) ≤ sourceD s * C * r ∧ block d v g ≤ sourceA s * C * r := by
  cases s with
  | taylor =>
    refine ⟨hs.1, hs.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Real.sqrt_nonneg _) hC)
      (Real.sqrt_nonneg _)
  | chebyshev =>
    obtain ⟨B, hz, hB, hg⟩ := hs
    let f := auxRow .chebyshev d τ H v g
    let r := block d v f
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hc := zero_le_one.trans hC
    have hv : ‖v‖ ≤ r := by
      apply (sq_le_sq₀ (norm_nonneg _) hr).mp
      rw [show r = block d v f from rfl, block_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hf : auxSize d f ≤ r := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) hr).mp
      rw [show r = block d v f from rfl, block_sq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hπ : 3 * (2 * Real.pi + 2) ≤ 25 := by linarith only [Real.pi_lt_d2]
    have hCr := mul_nonneg hc hr
    have hb : B ≤ 27 * C * r := by
      apply hB.trans
      have h₁ := (hq v).trans (mul_le_mul_of_nonneg_left hv hc)
      have h₂ := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 120 / 113)
      have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hπ hc)
        (show 0 ≤ auxSize d f from Real.sqrt_nonneg _)
      have h₄ := mul_le_mul_of_nonneg_left hf (mul_nonneg (by norm_num : (0:ℝ) ≤ 25) hc)
      change 120 / 113 * q v + 3 * (2 * Real.pi + 2) * C * auxSize d f ≤ _
      linarith only [h₂, h₃, h₄, hCr]
    have h55 : auxSize d g ≤ 55 * C * r := by
      apply hg.trans
      have h := hf.trans (le_mul_of_one_le_left hr hC)
      change 2 * B + auxSize d f ≤ _
      linarith only [hb, h]
    have h27 : ‖v‖ ≤ 27 * C * r := by
      apply hv.trans
      exact le_mul_of_one_le_left hr (one_le_mul_of_one_le_of_one_le (by norm_num) hC)
    refine ⟨hz.trans hb, ?_⟩
    change block d v g ≤ Real.sqrt (27 ^ 2 + 55 ^ 2) * C * r
    have hv0 : 0 ≤ block d v g := Real.sqrt_nonneg _
    apply (sq_le_sq₀ hv0 (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hc) hr)).mp
    rw [block_sq, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 27 ^ 2 + 55 ^ 2)]
    exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h27 2)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) h55 2)).trans_eq (by ring1)

/-- Subtract the homogeneous stack to leave the independent interval source. -/
@[expose] noncomputable def interval_estimates (data : IntervalData s d τ C H F)
    (hC : 1 ≤ C) : LocalEstimates s d τ C H F where
  P := data.P
  Z := data.Z
  q := data.q
  stable := data.stable
  source a v g := by
    obtain ⟨h, he, hz, hzero⟩ := data.homogeneous a
    have hend : endpoint s d (v-a) (g-h) = endpoint s d v g - data.P a := by
      rw [← he]
      simp only [endpoint, Pi.sub_apply, smul_sub, sum_sub_distrib, sub_add_sub_comm]
    have hr : block d (v-a) (auxRow s d τ H (v-a) (g-h)) =
        block d (v-a) (auxRow s d τ H v g) := by
      unfold block
      congr 2
      apply sum_congr rfl
      intro j hj
      rw [aux_sub, hzero _ (Nat.succ_pos _) (mem_range.mp hj), sub_zero]
    obtain ⟨h₁, h₂⟩ := source_bounds hC data.q_le (v-a) (g-h) (data.source _ _)
    rw [hend, hr] at h₁
    rw [hr] at h₂
    exact ⟨h₁, (block_sub d v a g h).trans (add_le_add hz.le h₂)⟩

/-- Theorem 11.2, cmp:main. The same argument works for both schemes.
Only the local response bounds and the primitive encodings depend on the mesh.
The last pair of inequalities expresses Θ(m Cω) with constants depending only on R.
The first equality in the conclusion gives the one-query compression explicitly. -/
theorem degree_independent [Nontrivial E] [FiniteDimensional ℝ E]
    {R : ℝ} {N : ℕ} (hR : 0 ≤ R) (hr : R < 1) (hN : 1 ≤ N)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (ht : 0 < τ)
    (data : IntervalData s d τ (liftCost R N) H F)
    (hp : Primitives s (clock m) τ H p O)
    {u : E} (hu : ‖u‖ = 1) (hHu : H u = 0) :
    ∃ e : History E m d ≃L[ℝ] History E m d,
      (∀ z, e z = scale s • readout s p (select p O (prepare s p z))) ∧
      Represents s (clock m) τ H e ∧
      1 ≤ ‖e.toContinuousLinearMap‖ ∧ ‖e.toContinuousLinearMap‖ ≤ scale s ∧
      scale s ≤ 30 ∧
      1 ≤ inverseNorm e / ((m : ℝ) * clockCost (clock m) m) ∧
      inverseNorm e / ((m : ℝ) * clockCost (clock m) m) ≤ upper s (liftCost R N) ∧
      (m : ℝ) * clockCost (clock m) m ≤ ‖e.toContinuousLinearMap‖ * inverseNorm e ∧
      ‖e.toContinuousLinearMap‖ * inverseNorm e ≤
        (30 * 72 * Real.sqrt (1 / (1 - R))) * ((m : ℝ) * clockCost (clock m) m) := by
  obtain ⟨hC, htop⟩ := lift_bounds hR hr hN
  let loc := interval_estimates data hC
  obtain ⟨hω, hEnd⟩ := clock_weights m
  obtain ⟨e, he, hL, hInv⟩ := invertible loc (one_query_rows hp) hm hC hω hEnd
  have hLo := forward_lower hL hm
  have hUp : ‖e.toContinuousLinearMap‖ ≤ scale s := by
    apply e.toContinuousLinearMap.opNorm_le_bound (scale_bounds s).1.le
    intro z
    change ‖e z‖ ≤ _
    rw [he]
    exact decoded_bound s p O z
  have hLow := stationary_lower hL hm hd ht hω hEnd hu hHu
  have hpos := mul_pos (Nat.cast_pos.mpr hm : (0:ℝ) < m) (clockCost_pos (clock m) hm hω)
  have hnn : 0 ≤ inverseNorm e := norm_nonneg _
  refine ⟨e, fun z => (he z).trans (decoded_apply s p O z), hL, hLo, hUp, (scale_bounds s).2.1,
    (one_le_div hpos).mpr hLow, (div_le_iff₀ hpos).mpr (hInv.trans_eq (mul_comm _ _)),
    hLow.trans (le_mul_of_one_le_left hnn hLo), ?_⟩
  have hconst := (uniform_upper s hC).trans
    (mul_le_mul_of_nonneg_left htop (by norm_num : (0:ℝ) ≤ 72))
  apply (mul_le_mul (hUp.trans (scale_bounds s).2.1)
    (hInv.trans (mul_le_mul_of_nonneg_left hconst hpos.le)) hnn (by norm_num)).trans_eq
  ring1

/-- The step normalization threshold in cmp:T and cmp:C. -/
@[expose] noncomputable def budget : Scheme → ℝ
  | .taylor => 1
  | .chebyshev => 2

/-- Candidate degrees from the comparison section. -/
@[expose] def eligible (s : Scheme) (Λ : ℝ) (j : ℕ) : Prop :=
  match s with
  | .taylor => 3 ≤ j ∧ 40 * Λ ≤ (Nat.factorial (j+1) : ℝ)
  | .chebyshev => 4 ≤ j ∧ (∃ n : ℕ, j = 2 ^ n) ∧
      192 * Λ ≤ (2 : ℝ) ^ j * (Nat.factorial j : ℝ)

/-- Here α is the generator normalization α_H and Λ the scalar in cmp:F.
IsLeast records the actual minimum, including the dyadic restriction for r. -/
@[expose] def Mesh (s : Scheme) (T α Λ : ℝ) (m d : ℕ) (τ : ℝ) : Prop :=
  m = ⌈T * α / budget s⌉₊ ∧ IsLeast {j | eligible s Λ j} d ∧ τ = T / (m : ℝ)

theorem mesh_bounds {T α Λ : ℝ} (h : Mesh s T α Λ m d τ) (hT : 0 < T) (ha : 0 < α) :
    1 ≤ m ∧ 1 ≤ d ∧ 0 < τ ∧ τ * α ≤ budget s := by
  obtain ⟨hm, hd, ht⟩ := h
  have hb : 0 < budget s := by cases s <;> norm_num [budget]
  have hm1 : 1 ≤ m := hm.symm ▸ Nat.ceil_pos.mpr (div_pos (mul_pos hT ha) hb)
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm1
  refine ⟨hm1, ?_, ht.symm ▸ div_pos hT hm', ?_⟩
  · have hd0 : eligible s Λ d := hd.1
    cases s with
    | taylor => exact (by decide : 1 ≤ 3).trans hd0.1
    | chebyshev => exact (by decide : 1 ≤ 4).trans hd0.1
  · have hceil : T * α / budget s ≤ (m : ℝ) := by rw [hm]; exact Nat.le_ceil _
    rw [ht, div_mul_eq_mul_div]
    exact (div_le_iff₀ hm').mpr (((div_le_iff₀ hb).mp hceil).trans_eq (mul_comm _ _))

/-- Theorem 11.2 on the manuscript meshes. J inserts the degree-one block
into the lift. The two external inputs are the interval analysis on this mesh
and the primitive compressions for the chosen generator oracle.
The maps in p are independent of the controlled call inside select. -/
theorem on_mesh [Nontrivial E] [FiniteDimensional ℝ E]
    {R T α Λ δ : ℝ} {N : ℕ} (hR : 0 ≤ R) (hr : R < 1) (hN : 1 ≤ N)
    (hmesh : Mesh s T α Λ m d τ) (hT : 0 < T) (ha : 0 < α)
    (data : IntervalData s d τ (liftCost R N) H F)
    (hp : Primitives s (clock m) τ H p O)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : G →ₗᵢ[ℝ] E) (F₁ : G →ₗ[ℝ] G) (w : G) (hw : ‖w‖ = 1)
    (hFw : F₁ w = (-δ) • w) (hcol : ∀ v, H (J v) = J (F₁ v + δ • v)) :
    τ * α ≤ budget s ∧
    ∃ e : History E m d ≃L[ℝ] History E m d,
      (∀ z, e z = scale s • readout s p (select p O (prepare s p z))) ∧
      Represents s (clock m) τ H e ∧
      1 ≤ ‖e.toContinuousLinearMap‖ ∧ ‖e.toContinuousLinearMap‖ ≤ scale s ∧
      scale s ≤ 30 ∧
      1 ≤ inverseNorm e / ((m : ℝ) * clockCost (clock m) m) ∧
      inverseNorm e / ((m : ℝ) * clockCost (clock m) m) ≤ upper s (liftCost R N) ∧
      (m : ℝ) * clockCost (clock m) m ≤ ‖e.toContinuousLinearMap‖ * inverseNorm e ∧
      ‖e.toContinuousLinearMap‖ * inverseNorm e ≤
        (30 * 72 * Real.sqrt (1 / (1 - R))) * ((m : ℝ) * clockCost (clock m) m) := by
  obtain ⟨hm, hd, ht, hstep⟩ := mesh_bounds hmesh hT ha
  obtain ⟨hu, hHu⟩ := shifted_mode J F₁ δ w hw hFw hcol
  exact ⟨hstep, degree_independent hR hr hN hm hd ht data hp hu hHu⟩

#print axioms block
#print axioms stack
#print axioms stack_nn
#print axioms packed_energy
#print axioms sourceD
#print axioms sourceA
#print axioms loss
#print axioms hom
#print axioms aFactor
#print axioms dFactor
#print axioms upper
#print axioms factors
#print axioms upper_sq
#print axioms LocalEstimates
#print axioms mass
#print axioms mass_mono
#print axioms mass_step
#print axioms finish
#print axioms incoming
#print axioms source_step
#print axioms incoming_est
#print axioms propagate
#print axioms mass_nn
#print axioms stack_bound
#print axioms copy_prefix
#print axioms copies_bound
#print axioms two_column
#print axioms residual_energy
#print axioms history_bound
#print axioms base
#print axioms clock
#print axioms base_bounds
#print axioms clock_weights
#print axioms clock_ratio
#print axioms invertible
#print axioms forward_lower
#print axioms sigma_zero
#print axioms stationary_lower
#print axioms sum_four
#print axioms scale
#print axioms weight
#print axioms scale_bounds
#print axioms scale_padding
#print axioms piece
#print axioms assemble_rows
#print axioms Ports
#print axioms Channels
#print axioms query
#print axioms select
#print axioms amp
#print axioms amp_sq
#print axioms amp_unit
#print axioms prepare
#print axioms readout
#print axioms readout_prepare
#print axioms readout_contract
#print axioms Primitives
#print axioms decoded
#print axioms decoded_apply
#print axioms decoded_bound
#print axioms one_query_rows
#print axioms liftCost
#print axioms lift_bounds
#print axioms uniform_upper
#print axioms shifted_mode
#print axioms auxSize
#print axioms block_sq
#print axioms block_sub
#print axioms chebM_sub
#print axioms aux_sub
#print axioms SourceEstimate
#print axioms IntervalData
#print axioms source_bounds
#print axioms interval_estimates
#print axioms degree_independent
#print axioms budget
#print axioms eligible
#print axioms Mesh
#print axioms mesh_bounds
#print axioms on_mesh

end
end FisherKPP.Stages
