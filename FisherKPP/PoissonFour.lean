module

public import FisherKPP.DirectDefect
public import FisherKPP.TaylorLocal

/-!
# Order-four Poisson smoothing for Fisher–KPP, Theorem 11.2
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.DirectDefect FisherKPP.ChebyshevLocal

namespace FisherKPP.PoissonFour
public section
noncomputable section

variable {s : ℝ} {k : ℕ}

/-- Poisson mass, including j = 0. -/
@[expose] def weight (s : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-s) * (s^j / (j.factorial : ℝ))

theorem weight_nonneg (hs : 0 ≤ s) (j : ℕ) : 0 ≤ weight s j := by
  unfold weight
  positivity

theorem total_mass (s : ℝ) : HasSum (weight s) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp s).mul_left (Real.exp (-s))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h

private theorem weight_succ (s : ℝ) (j : ℕ) :
    weight s (j+1) * (↑(j+1 : ℕ) : ℝ) = s * weight s j := by
  rw [weight, weight, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp

/-- Scaled Poisson polynomials. The factor j annihilates the boundary term. -/
@[expose] def P (s : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k+1, j => s * P s k j - j * P s k (j-1)

private theorem P_succ (s : ℝ) (k j : ℕ) :
    P s (k+1) j = s * P s k j - j * P s k (j-1) := by rw [P]

private theorem difference (s : ℝ) (k j : ℕ) :
    P s (k+1) j - P s (k+1) (j+1) = (↑(k+1 : ℕ) : ℝ) * P s k j := by
  induction k generalizing j with
  | zero =>
    simp only [P, Nat.cast_succ, Nat.cast_zero]
    ring1
  | succ k ih =>
    have hp : (j:ℝ) * P s (k+1) (j-1) =
        j * (P s (k+1) j + (↑(k+1 : ℕ) : ℝ) * P s k (j-1)) := by
      cases j with
      | zero => simp
      | succ j =>
        rw [Nat.add_sub_cancel, ← ih j]
        ring1
    have hf : P s (k+1) (j+1) =
        P s (k+1) j - (↑(k+1 : ℕ) : ℝ) * P s k j := by linarith only [ih j]
    rw [P_succ s (k+1) j, P_succ s (k+1) (j+1), Nat.add_sub_cancel, hp, hf, P_succ s k j,
      Nat.cast_succ (k+1), Nat.cast_succ j]
    ring1

private def coeff (s : ℝ) (k j : ℕ) : ℝ := weight s j * P s k j

private theorem coeff_zero (s : ℝ) (j : ℕ) : coeff s 0 j = weight s j := by
  rw [coeff, P, mul_one]

private theorem coeff_step (s : ℝ) (k j : ℕ) :
    coeff s (k+1) j = s * coeff s k j -
      (if j = 0 then 0 else s * coeff s k (j-1)) := by
  cases j with
  | zero => simp [coeff, P_succ s k, mul_left_comm]
  | succ j =>
    rw [coeff, P_succ, mul_sub, Nat.add_sub_cancel, ite_eq_right (Nat.succ_ne_zero _)]
    simp only [coeff, ← mul_assoc, weight_succ]
    ring1

/-- Discrete summation by parts, including the lower endpoint. Both input
series and the conclusion are actual convergent series. -/
private theorem step {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℕ → W} {x z : W}
    (hx : HasSum (fun j => coeff s k j • f j) x)
    (hz : HasSum (fun j => coeff s k j • (f j - f (j+1))) z) :
    HasSum (fun j => coeff s (k+1) j • f j) (s • z) := by
  have hy : HasSum (fun j => coeff s k j • f (j+1)) (x-z) := by
    apply (hx.sub hz).congr_fun
    intro j
    rw [smul_sub, sub_sub_cancel]
  have ht : HasSum (fun j => (if j = 0 then 0 else s * coeff s k (j-1)) • f j)
      (s • (x-z)) := by
    rw [← hasSum_nat_add_iff' 1, sum_range_one]
    simpa only [ite_true, zero_smul, sub_zero, Nat.add_sub_cancel,
      Nat.succ_ne_zero, ite_false, mul_smul] using hy.const_smul s
  have h := (hx.const_smul s).sub ht
  rw [← smul_sub, sub_sub_cancel] at h
  apply h.congr_fun
  intro j
  rw [coeff_step, sub_smul, mul_smul]


private theorem coeff_summable (s : ℝ) (k : ℕ) : Summable (coeff s k) := by
  induction k with
  | zero => simpa only [show coeff s 0 = weight s from funext (coeff_zero s)]
      using (total_mass s).summable
  | succ k ih =>
    have hx : HasSum (fun j => coeff s k j • (1:ℝ)) (∑' j, coeff s k j) := by
      simpa using ih.hasSum
    have hz : HasSum (fun j => coeff s k j • ((1:ℝ) - 1)) 0 := by simp
    have h := step (f := fun _ => (1:ℝ)) hx hz
    simpa using h.summable

private theorem pair_step {a b : ℕ} {z : ℝ}
    (hx : Summable (fun j => coeff s a j * P s (b+1) j))
    (hz : HasSum (fun j => coeff s a j * P s b j) z) :
    HasSum (fun j => coeff s (a+1) j * P s (b+1) j)
      (s * (↑(b+1 : ℕ) * z)) := by
  have hd : HasSum (fun j => coeff s a j • (P s (b+1) j - P s (b+1) (j+1)))
      ((↑(b+1 : ℕ) : ℝ) * z) := by
    apply (hz.mul_left _).congr_fun
    intro j
    rw [difference, smul_eq_mul, mul_left_comm]
  exact step (f := P s (b+1)) hx.hasSum hd

private theorem pair_summable (s : ℝ) (a b : ℕ) :
    Summable (fun j => coeff s a j * P s b j) := by
  induction a generalizing b with
  | zero =>
    simp only [coeff_zero]
    exact coeff_summable s b
  | succ a ih =>
    cases b with
    | zero =>
      simp only [P, mul_one]
      exact coeff_summable s (a+1)
    | succ b => exact (pair_step (ih (b+1)) (ih b).hasSum).summable

private theorem diagonal (s : ℝ) (k : ℕ) :
    HasSum (fun j => coeff s k j * P s k j) (s^k * (k.factorial : ℝ)) := by
  induction k with
  | zero =>
    simp only [coeff_zero, P, mul_one, pow_zero, Nat.factorial_zero, Nat.cast_one]
    exact total_mass s
  | succ k ih =>
    have h := pair_step (pair_summable s k (k+1)) ih
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    convert h using 1
    ring1

/-- Exact second moment for s⁴ h_j. No convergence assumption is needed. -/
theorem second_moment (s : ℝ) :
    HasSum (fun j => weight s j * P s 4 j ^ 2) (24 * s^4) := by
  have h := diagonal s 4
  rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial], mul_comm] at h
  apply h.congr_fun
  intro j
  rw [coeff, mul_assoc, sq]


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {L : E →ₗ[ℝ] E} {q : Seminorm ℝ E} {C : ℝ}

/-- The shift I − L, in the coordinates already used for the Taylor metric. -/
@[expose] def shiftMap (L : E →ₗ[ℝ] E) : E →ₗ[ℝ] E := TaylorLocal.V (-L)

omit [FiniteDimensional ℝ E] in
private theorem shift_apply (L : E →ₗ[ℝ] E) (v : E) :
    shiftMap L v = v - L v := by
  simp [shiftMap, TaylorLocal.V, sub_eq_add_neg]

private theorem pow_apply (L : E →ₗ[ℝ] E) (v : E) (n : ℕ) :
    (L.toContinuousLinearMap ^ n) v = (L ^ n) v := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change L ((L.toContinuousLinearMap ^ n) v) = L ((L ^ n) v)
    rw [ih]

private theorem split_exp (L : E →ₗ[ℝ] E) (s : ℝ) :
    flow L (-s) = Real.exp (-s) • NormedSpace.exp (s • (shiftMap L).toContinuousLinearMap) := by
  let := FiniteDimensional.completeSpace ℝ E
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) :=
    NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  let V := (shiftMap L).toContinuousLinearMap
  have he : (-s) • L.toContinuousLinearMap =
      algebraMap ℝ (E →L[ℝ] E) (-s) + s • V := by
    rw [Algebra.algebraMap_eq_smul_one]
    apply ContinuousLinearMap.ext
    intro v
    change (-s) • L v = (-s) • v + s • shiftMap L v
    rw [shift_apply, smul_sub, neg_smul, neg_smul]
    abel
  rw [flow, he, NormedSpace.exp_add_of_commute (Algebra.commutes _ _),
    ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, ← Algebra.smul_def]

/-- The exact exponential as a Poisson series of shifted powers. -/
theorem mixture (L : E →ₗ[ℝ] E) (s : ℝ) (v : E) :
    HasSum (fun j => weight s j • ((shiftMap L ^ j) v)) (flow L (-s) v) := by
  let := FiniteDimensional.completeSpace ℝ E
  let V := (shiftMap L).toContinuousLinearMap
  have he := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • V)
  have hv := ((ContinuousLinearMap.apply ℝ E v).hasSum he).const_smul (Real.exp (-s))
  rw [split_exp]
  apply hv.congr_fun
  intro j
  rw [weight, ContinuousLinearMap.apply_apply, smul_pow, smul_apply, smul_apply,
    div_eq_inv_mul, mul_smul, mul_smul, ← pow_apply]

private theorem expansion (L : E →ₗ[ℝ] E) (s : ℝ) (v : E) (k : ℕ) :
    HasSum (fun j => coeff s k j • ((shiftMap L ^ j) v))
      (s^k • ((L^k) (flow L (-s) v))) := by
  induction k with
  | zero =>
    simp only [coeff_zero, pow_zero, one_smul, one_apply_eq_self]
    exact mixture L s v
  | succ k ih =>
    have he (j : ℕ) : (shiftMap L ^ j) v - (shiftMap L ^ (j+1)) v =
        L ((shiftMap L ^ j) v) := by
      rw [pow_succ', mul_apply_eq_comp, shift_apply, sub_sub_cancel]
    have h := L.toContinuousLinearMap.hasSum ih
    have hd : HasSum (fun j => coeff s k j •
        ((shiftMap L ^ j) v - (shiftMap L ^ (j+1)) v))
        (L (s^k • ((L^k) (flow L (-s) v)))) := by
      apply h.congr_fun
      intro j
      rw [he, map_smul]
      rfl
    rw [pow_succ' s, pow_succ' L, mul_apply_eq_comp, mul_smul, ← map_smul]
    exact step (f := fun j => (shiftMap L ^ j) v) ih hd

/-- Expansion of s⁴ L⁴ exp(−s L) v, with the same polynomial as in second_moment. -/
theorem fourth_expansion (L : E →ₗ[ℝ] E) (s : ℝ) (v : E) :
    HasSum (fun j => (weight s j * P s 4 j) • ((shiftMap L ^ j) v))
      (s^4 • ((L^4) (flow L (-s) v))) :=
  expansion L s v 4


omit [FiniteDimensional ℝ E] in
private theorem bound_sum {f : ℕ → E} {g : ℕ → ℝ} {x : E} {z : ℝ}
    (hu : ∀ v, q v ≤ C * ‖v‖) (hx : HasSum f x) (hz : HasSum g z)
    (hfg : ∀ j, q (f j) ≤ g j) : q x ≤ z := by
  have hc : Continuous q := by
    apply Seminorm.continuous_of_continuousAt_zero
    unfold ContinuousAt
    rw [map_zero]
    have he : Filter.Tendsto (fun y : E => C * ‖y‖) (nhds 0) (nhds (C * ‖(0:E)‖)) :=
      (continuous_const.mul continuous_norm : Continuous (fun y : E => C * ‖y‖)).tendsto 0
    simp only [norm_zero, mul_zero] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun y => apply_nonneg q y) hu
  apply le_of_tendsto_of_tendsto' ((hc.tendsto x).comp hx.tendsto_sum_nat) hz.tendsto_sum_nat
  intro n
  change q (∑ j ∈ range n, f j) ≤ ∑ j ∈ range n, g j
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (map_add_le_add _ _ _).trans (add_le_add ih (hfg n))

omit [FiniteDimensional ℝ E] in
private theorem powers (hc : ∀ z, q (L z) ≤ q z) (v : E) (k : ℕ) :
    q ((L^k) v) ≤ q v := by
  induction k with
  | zero => rw [pow_zero, one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (hc _).trans ih

/-- The Poisson average is contractive, including at time zero. -/
theorem flow_contract (hu : ∀ v, q v ≤ C * ‖v‖)
    (hV : ∀ v, q (shiftMap L v) ≤ q v) (hs : 0 ≤ s) (v : E) :
    q (flow L (-s) v) ≤ q v := by
  have hw := (total_mass s).mul_right (q v)
  rw [one_mul] at hw
  apply bound_sum hu (mixture L s v) hw
  intro j
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg hs j)]
  exact mul_le_mul_of_nonneg_left (powers hV v j) (weight_nonneg hs j)

private theorem weighted_square (s d : ℝ) :
    HasSum (fun j => weight s j * (P s 4 j ^ 2 + d^2)) (24*s^4 + d^2) := by
  have h := (second_moment s).add ((total_mass s).mul_right (d^2))
  rw [one_mul] at h
  exact h.congr_fun (fun j => mul_add _ _ _)

/-- The nontrivial branch of the smoothing inequality. The pointwise
square (|P|−d)² ≥ 0 with d = √24 s² attains the Cauchy–Schwarz constant. -/
theorem decay (hu : ∀ v, q v ≤ C * ‖v‖) (hV : ∀ v, q (shiftMap L v) ≤ q v)
    (hs : 0 < s) (v : E) :
    q ((L ^ 4) (flow L (-s) v)) ≤ Real.sqrt 24 / s^2 * q v := by
  let d := Real.sqrt 24 * s^2
  have hd : 0 < d := by unfold d; positivity
  have hd2 : d^2 = 24*s^4 := by
    unfold d
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring1
  have hv : 0 ≤ q v := apply_nonneg _ _
  have he := (fourth_expansion L s v).const_smul (2*d)
  have hw := (weighted_square s d).mul_right (q v)
  have hh : q ((2*d) • s^4 • ((L^4) (flow L (-s) v))) ≤ (24*s^4 + d^2)*q v := by
    apply bound_sum hu he hw
    intro j
    have hp := weight_nonneg hs.le j
    have hy : 2*d * |P s 4 j| ≤ P s 4 j ^ 2 + d^2 := by
      nlinarith only [sq_nonneg (|P s 4 j| - d), sq_abs (P s 4 j)]
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (show 0 < 2*d by positivity), abs_mul, abs_of_nonneg hp]
    calc
      _ ≤ 2*d * (weight s j * |P s 4 j| * q v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (powers hV v j)
          (by positivity)) (by positivity)
      _ = weight s j * (2*d * |P s 4 j|) * q v := by ring1
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hp) hv
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (show 0 < 2*d by positivity), abs_of_pos (by positivity : 0 < s^4),
    ← hd2, ← two_mul, sq d, ← mul_assoc 2 d d, mul_assoc (2*d) d (q v)] at hh
  have ht := le_of_mul_le_mul_left hh (by positivity : 0 < 2*d)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < s^4)
  refine ht.trans_eq ?_
  unfold d
  field_simp

/-- Poisson smoothing of order four at every positive real time. -/
theorem smoothing_four (hu : ∀ v, q v ≤ C * ‖v‖)
    (hV : ∀ v, q (shiftMap L v) ≤ q v) (hL : ∀ v, q (L v) ≤ q v)
    (hs : 0 < s) (v : E) :
    q ((L ^ 4) (flow L (-s) v)) ≤ min 1 (Real.sqrt 24 / s^2) * q v := by
  rw [min_mul_of_nonneg _ _ (apply_nonneg q v), one_mul]
  exact le_min ((powers hL _ 4).trans (flow_contract hu hV hs.le v)) (decay hu hV hs v)


/-- Each full interval advances the exact solution by s = 2. -/
theorem transfer_power (L : E →ₗ[ℝ] E) (n : ℕ) (v : E) :
    (transfer L Real.pi ^ n) v = flow L (-(2*n : ℝ)) v := by
  let := FiniteDimensional.completeSpace ℝ E
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) :=
    NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  have he : (flow L (Real.cos Real.pi - 1)) ^ n = flow L (-(2*n : ℝ)) := by
    rw [flow, flow, Real.cos_pi, ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, show (n:ℝ) * (-1-1) = -(2*n) by ring1]
  rw [← he, ← pow_apply (transfer L Real.pi)]
  rfl

/-- The precise inequality required by ChebyshevLocal.Analysis.smoothing. -/
theorem endpoint_smoothing (hu : ∀ v, q v ≤ C * ‖v‖)
    (hV : ∀ v, q (shiftMap L v) ≤ q v) (n : ℕ) (hn : 2 ≤ n) (v : E) :
    q ((L^4) ((transfer L Real.pi ^ n) v)) ≤ Real.sqrt 24 / (2*n)^2 * q v := by
  rw [transfer_power]
  have : 0 < n := by omega
  exact decay hu hV (by positivity) v

/-- The analytic inputs to the direct-defect theorem now follow from norm
comparison and the two contraction bounds. -/
theorem admissible (hC : 1 ≤ C) (hl : ∀ v, ‖v‖ ≤ q v) (hu : ∀ v, q v ≤ C * ‖v‖)
    (hV : ∀ v, q (shiftMap L v) ≤ q v) (hL : ∀ v, q (L v) ≤ q v) :
    Admissible L C q where
  cost := hC
  lower := hl
  upper := hu
  contract := hL
  propagate t ht v := by
    simpa only [neg_neg] using flow_contract hu hV (neg_nonneg.mpr ht) v


/-! ### The manuscript's dagger norm -/

/-- Bundle the previously verified orbit supremum as a seminorm.
The zeroth orbit point gives definiteness via TaylorLocal.norm_le_dagger. -/
@[expose] def orbitNorm (hb : TaylorLocal.PowerBound (-L) C) : Seminorm ℝ E :=
  Seminorm.ofSMulLE (TaylorLocal.dagger (-L))
    (le_antisymm (by simpa using TaylorLocal.dagger_le hb 0)
      ((norm_nonneg _).trans (TaylorLocal.norm_le_dagger hb 0)))
    (by
      intro x y
      apply ciSup_le
      intro n
      rw [map_add]
      exact (norm_add_le _ _).trans
        (add_le_add (TaylorLocal.orbit_le hb n x) (TaylorLocal.orbit_le hb n y)))
    (by
      intro a x
      apply ciSup_le
      intro n
      rw [map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (TaylorLocal.orbit_le hb n x) (norm_nonneg a))

omit [FiniteDimensional ℝ E] in
theorem orbit_shift (hb : TaylorLocal.PowerBound (-L) C) (v : E) :
    orbitNorm hb (shiftMap L v) ≤ orbitNorm hb v := by
  have h := TaylorLocal.dagger_power hb 1 v
  rw [pow_one] at h
  exact h

omit [FiniteDimensional ℝ E] in
private theorem commute_power (L : E →ₗ[ℝ] E) (v : E) (n : ℕ) :
    (shiftMap L ^ n) (L v) = L ((shiftMap L ^ n) v) := by
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, shift_apply, shift_apply, map_sub]

omit [FiniteDimensional ℝ E] in
theorem orbit_generator (hb : TaylorLocal.PowerBound (-L) C)
    (small : ∀ v, ‖L v‖ ≤ ‖v‖) (v : E) :
    orbitNorm hb (L v) ≤ orbitNorm hb v := by
  change TaylorLocal.dagger (-L) (L v) ≤ TaylorLocal.dagger (-L) v
  apply ciSup_le
  intro n
  change ‖(shiftMap L ^ n) (L v)‖ ≤ _
  rw [commute_power]
  exact (small _).trans (TaylorLocal.orbit_le hb n v)

/-- The order-four estimate in the actual sup-over-powers norm. Only the
Euclidean contraction of L and a finite bound on powers of I − L are used. -/
theorem dagger_smoothing (hb : TaylorLocal.PowerBound (-L) C)
    (small : ∀ v, ‖L v‖ ≤ ‖v‖) (hs : 0 < s) (v : E) :
    TaylorLocal.dagger (-L) ((L ^ 4) (flow L (-s) v)) ≤
      min 1 (Real.sqrt 24 / s^2) * TaylorLocal.dagger (-L) v :=
  smoothing_four (q := orbitNorm hb) (TaylorLocal.dagger_le hb)
    (orbit_shift hb) (orbit_generator hb small) hs v

/-- Supply both the direct defect and smoothing fields of the verified
Chebyshev interface, with no analytic error or smoothing premise. -/
def chebyshevAnalysis {r : ℕ} {τ : ℝ} {H : E →ₗ[ℝ] E} (hr : 4 ≤ r) (hC : 1 ≤ C)
    (hb : TaylorLocal.PowerBound (-(B τ H)) C)
    (small : ∀ v, ‖B τ H v‖ ≤ ‖v‖) : Analysis r τ C H :=
  let h := admissible (q := orbitNorm hb) hC (TaylorLocal.norm_le_dagger hb)
    (TaylorLocal.dagger_le hb) (orbit_shift hb) (orbit_generator hb small)
  DirectDefect.toAnalysis hr h small (endpoint_smoothing h.upper (orbit_shift hb))

#print axioms weight
#print axioms weight_nonneg
#print axioms total_mass
#print axioms weight_succ
#print axioms P
#print axioms P_succ
#print axioms difference
#print axioms coeff
#print axioms coeff_zero
#print axioms coeff_step
#print axioms step
#print axioms coeff_summable
#print axioms pair_step
#print axioms pair_summable
#print axioms diagonal
#print axioms second_moment
#print axioms shiftMap
#print axioms shift_apply
#print axioms pow_apply
#print axioms split_exp
#print axioms mixture
#print axioms expansion
#print axioms fourth_expansion
#print axioms bound_sum
#print axioms powers
#print axioms flow_contract
#print axioms weighted_square
#print axioms decay
#print axioms smoothing_four
#print axioms transfer_power
#print axioms endpoint_smoothing
#print axioms admissible
#print axioms orbitNorm
#print axioms orbit_shift
#print axioms commute_power
#print axioms orbit_generator
#print axioms dagger_smoothing
#print axioms chebyshevAnalysis

end
end
end FisherKPP.PoissonFour
