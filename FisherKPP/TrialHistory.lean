module

public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Fisher–KPP, Lemma 11.1c — trial history and residuals
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

namespace FisherKPP.TrialHistory
public section

inductive Scheme where
  | taylor
  | chebyshev

/-- The positive factor b_L in the norm identity. -/
@[expose] noncomputable def b : Scheme → ℝ
  | .taylor => 2
  | .chebyshev => (1 : ℝ) / 2

/-- The signed multiplier of H v_i in the first auxiliary row. -/
@[expose] noncomputable def firstFactor (s : Scheme) (τ : ℝ) : ℝ :=
  match s with
  | .taylor => -2 * τ
  | .chebyshev => τ / 2

theorem firstFactor_sq (s : Scheme) (τ : ℝ) :
    firstFactor s τ ^ 2 = b s ^ 2 * τ ^ 2 := by
  cases s with
  | taylor => rw [firstFactor, b, mul_pow, neg_sq]
  | chebyshev => rw [firstFactor, b, one_div, div_eq_mul_inv, mul_comm, mul_pow]

/-- Partial sum of reciprocal squared weights, including W₀ = 0. -/
@[expose] noncomputable def W (ω : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (ω (i + 1))⁻¹ ^ 2

theorem W_zero (ω : ℕ → ℝ) : W ω 0 = 0 := by rw [W, range_zero, sum_empty]

theorem W_step (ω : ℕ → ℝ) (i : ℕ) :
    W ω (i + 1) - W ω i = (ω (i + 1))⁻¹ ^ 2 := by
  rw [W, sum_range_succ, W, add_sub_cancel_left]

/-- Clock cost C_ω from eq:clock-cost. -/
@[expose] noncomputable def clockCost (ω : ℕ → ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (W ω m / (m : ℝ))

theorem W_clockCost (ω : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    W ω m = (m : ℝ) * clockCost ω m ^ 2 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hw : 0 ≤ W ω m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [clockCost, Real.sq_sqrt (div_nonneg hw hm'.le), mul_div_cancel₀ _ hm'.ne']

/-- A from the stationarity argument. -/
@[expose] noncomputable def A (ω : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, ω (i + 1) ^ 2 * W ω (i + 1) ^ 2

/-- Dyadic scale t(j) = 2^⌊log₂ j⌋, used at positive indices. -/
@[expose] noncomputable def dyadic (j : ℕ) : ℝ := 2 ^ Nat.log 2 j

private theorem dyadic_one : dyadic 1 = 1 := by
  rw [dyadic, Nat.log_one_right, pow_zero]

private theorem dyadic_two : dyadic 2 = 2 := by
  rw [dyadic, Nat.log_eq_one_iff'.mpr (by decide : 2 ≤ 2 ∧ 2 < 2 * 2), pow_one]

/-- Rows use natural indices to match the paper. Only the finite window below is read. -/
structure Rows (E : Type*) where
  start : ℕ → E
  aux : ℕ → ℕ → E
  copy : ℕ → E

variable {E : Type*}

/-- Pack the independent coordinates into the actual ℓ² sum of spatial blocks. -/
@[expose] def Rows.pack (x : Rows E) (m d : ℕ) :
    PiLp 2 (fun _ : (Fin m ⊕ (Fin m × Fin d)) ⊕ Fin m => E) :=
  WithLp.toLp 2 (Sum.elim
    (Sum.elim (fun i => x.start (i.val + 1))
      (fun ij => x.aux (ij.1.val + 1) (ij.2.val + 1)))
    (fun l => x.copy (l.val + 1)))

variable [NormedAddCommGroup E]

theorem pack_norm_sq (x : Rows E) (m d : ℕ) :
    ‖x.pack m d‖ ^ 2 =
      (∑ i ∈ range m, ‖x.start (i + 1)‖ ^ 2) +
      (∑ i ∈ range m, ∑ j ∈ range d, ‖x.aux (i + 1) (j + 1)‖ ^ 2) +
      ∑ l ∈ range m, ‖x.copy (l + 1)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [Rows.pack, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr,
    ← Fin.sum_univ_eq_sum_range]

variable [NormedSpace ℝ E]

/-- Both endpoint functionals write e as the start plus auxiliary contributions. -/
@[expose] noncomputable def endpoint (s : Scheme) (d : ℕ) (v : E) (g : ℕ → E) : E :=
  v + ∑ j ∈ range d,
    (match s with
      | .taylor => (dyadic (j + 2))⁻¹
      | .chebyshev => ((-1 : ℝ) ^ (j + 1) - 1) / dyadic (j + 1)) • g (j + 1)

/-- Coefficient of Y_l in the interpolated T_j, for 1 ≤ j ≤ r, by cmp:conversion. -/
@[expose] noncomputable def yEntry (r j l : ℕ) : ℝ :=
  if j = r then -(if l = r - 1 then 1 else 0)
  else ((if l = j then 1 else 0) - (if l = j - 1 then 1 else 0)) / 2

/-- The l-th row of M(v,c) in cmp:cs. The term subtracted from yEntry
is the anchoring constant in (T_j − 1). The value at l = r is padded by zero. -/
@[expose] noncomputable def chebM (r : ℕ) (v : E) (c : ℕ → E) (l : ℕ) : E :=
  if l < r then
    (if l = 0 then v else 0) +
    ∑ j ∈ range r,
      ((yEntry r (j + 1) l - (if l = 0 then 1 else 0)) / dyadic (j + 1)) • c (j + 1)
  else 0

/-- Auxiliary row j ≥ 1. Taylor uses s_j = t(j+1) and X = τH.
Chebyshev uses (Sb)_j = b_{j−1} + b_j and B = −τH/2. -/
@[expose] noncomputable def auxRow (s : Scheme) (d : ℕ) (τ : ℝ) (H : E →ₗ[ℝ] E)
    (v : E) (g : ℕ → E) (j : ℕ) : E :=
  ((j : ℝ) / dyadic j) • g j -
    match s with
    | .taylor =>
      (dyadic (j + 1) / (dyadic j * dyadic j)) •
        (τ • H (if j = 1 then v else g (j - 1)))
    | .chebyshev =>
      (-τ / 2) • H (chebM d v g (j - 1) + chebM d v g j)

/-- The weighted history rows of L, including the first-start and first-copy cases.
The value of d is the number of auxiliary coordinates on each interval. -/
@[expose] noncomputable def L (s : Scheme) (m d : ℕ) (ω : ℕ → ℝ)
    (τ : ℝ) (H : E →ₗ[ℝ] E) (x : Rows E) : Rows E where
  start i := x.start i - if i = 1 then 0 else
    (ω i / ω (i - 1)) • endpoint s d (x.start (i - 1)) (x.aux (i - 1))
  aux i := auxRow s d τ H (x.start i) (x.aux i)
  copy l := x.copy l - if l = 1 then endpoint s d (x.start m) (x.aux m) else x.copy (l - 1)

/-- The trial history in lines 26–31. All auxiliary coordinates are zero. -/
@[expose] noncomputable def trial (ω : ℕ → ℝ) (m : ℕ) (u : E) : Rows E where
  start i := (ω i * W ω i) • u
  aux _ _ := 0
  copy _ := W ω m • u

theorem trial_endpoint (ω : ℕ → ℝ) (m d : ℕ) (s : Scheme) (u : E) (i : ℕ) :
    endpoint s d ((trial ω m u).start i) ((trial ω m u).aux i) =
      (trial ω m u).start i := by
  simp only [endpoint, trial, smul_zero, sum_const_zero, add_zero]

theorem chebM_constant {r : ℕ} (hr : 1 ≤ r) (v : E) (l : ℕ) :
    chebM r v (fun _ => 0) l = if l = 0 then v else 0 := by
  by_cases hl : l = 0
  · subst l
    simp only [chebM, ite_eq_left (show 0 < r from hr), smul_zero, sum_const_zero, add_zero, ite_true]
  · simp only [chebM, ite_eq_right hl, smul_zero, sum_const_zero, add_zero, ite_self]

variable (s : Scheme) {m d : ℕ} (ω : ℕ → ℝ) (τ : ℝ) (H : E →ₗ[ℝ] E) (u : E)

/-- The clock subtraction also represents the boundary row since W₀ = 0.
Here i + 1 is the one-based interval being tested. -/
theorem start_difference (hω : ∀ i, 1 ≤ i → i ≤ m → 0 < ω i) (d : ℕ)
    {i : ℕ} (hi : i < m) :
    (L s m d ω τ H (trial ω m u)).start (i + 1) =
      (ω (i + 1) * (W ω (i + 1) - W ω i)) • u := by
  have hprev :
      (if i + 1 = 1 then (0 : E) else
        (ω (i + 1) / ω i) • endpoint s d ((trial ω m u).start i) ((trial ω m u).aux i)) =
      (ω (i + 1) * W ω i) • u := by
    rw [trial_endpoint]
    by_cases hi0 : i = 0
    · subst i
      rw [ite_eq_left rfl, W_zero, mul_zero, zero_smul]
    · rw [ite_eq_right (show i + 1 ≠ 1 by omega)]
      change (ω (i + 1) / ω i) • ((ω i * W ω i) • u) = _
      rw [smul_smul, ← mul_assoc, div_mul_cancel₀ _ (hω i (by omega) hi.le).ne']
  simp only [L, Nat.add_sub_cancel, hprev]
  change (ω (i + 1) * W ω (i + 1)) • u - (ω (i + 1) * W ω i) • u = _
  rw [← sub_smul, mul_sub]

/-- Start residual a_{i+1} = u / ω_{i+1}. -/
theorem start_residual (hω : ∀ i, 1 ≤ i → i ≤ m → 0 < ω i) (d : ℕ)
    {i : ℕ} (hi : i < m) :
    (L s m d ω τ H (trial ω m u)).start (i + 1) = (ω (i + 1))⁻¹ • u := by
  have hn : ω (i + 1) ≠ 0 := (hω (i + 1) (Nat.succ_pos _) hi).ne'
  rw [start_difference s ω τ H u hω d hi, W_step, sq, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- The first terminal row subtracts e_m. Later rows subtract the preceding copy. -/
theorem copy_residual (hEnd : ω m = 1) (d l : ℕ) :
    (L s m d ω τ H (trial ω m u)).copy l = 0 := by
  simp only [L, trial_endpoint]
  simp only [trial, hEnd, one_mul, ite_self, sub_self]

/-- Row 1 is −2τHv_i for Taylor and τHv_i/2 for integrated Chebyshev. -/
theorem first_aux_residual (hd : 1 ≤ d) (m i : ℕ) :
    (L s m d ω τ H (trial ω m u)).aux i 1 =
      firstFactor s τ • H ((trial ω m u).start i) := by
  cases s with
  | taylor =>
    simp only [L, trial, auxRow, firstFactor, smul_zero, zero_sub, ite_true,
      dyadic_one, show (1 : ℕ) + 1 = 2 from rfl, dyadic_two, mul_one, div_one, smul_smul, neg_mul, neg_smul]
  | chebyshev =>
    simp only [L, trial, auxRow, firstFactor, smul_zero, zero_sub, chebM_constant hd,
      Nat.sub_self, ite_true, ite_eq_right (Nat.one_ne_zero), add_zero, neg_div, neg_smul, neg_neg]

/-- Every row after the first has zero residual for both discretisations. -/
theorem later_aux_residual (hd : 1 ≤ d) (m i : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    (L s m d ω τ H (trial ω m u)).aux i j = 0 := by
  have h₁ : j ≠ 1 := by omega
  have h₀ : j ≠ 0 := by omega
  have hp : j - 1 ≠ 0 := by omega
  cases s <;>
    simp only [L, trial, auxRow, chebM_constant hd, ite_eq_right h₁, ite_eq_right h₀,
      ite_eq_right hp, add_zero, map_zero, smul_zero, sub_zero]

private theorem norm_smul_sq (c : ℝ) (v : E) : ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Line 41. The starts contribute A, the auxiliaries zero and the m copies m W_m². -/
theorem trial_norm_sq (hu : ‖u‖ = 1) (m d : ℕ) :
    ‖(trial ω m u).pack m d‖ ^ 2 = A ω m + (m : ℝ) * W ω m ^ 2 := by
  rw [pack_norm_sq]
  simp only [trial, norm_smul_sq, mul_pow, hu, one_pow, mul_one, norm_zero,
    zero_pow (by decide : 2 ≠ 0), sum_const_zero, add_zero, A]
  rw [sum_const, card_range, nsmul_eq_mul]

/-- Sum of squared start residuals. -/
theorem start_sum_sq (hu : ‖u‖ = 1) (hω : ∀ i, 1 ≤ i → i ≤ m → 0 < ω i) (d : ℕ) :
    (∑ i ∈ range m, ‖(L s m d ω τ H (trial ω m u)).start (i + 1)‖ ^ 2) = W ω m := by
  unfold W
  refine sum_congr rfl ?_
  intro i hi
  rw [start_residual s ω τ H u hω d (mem_range.mp hi), norm_smul_sq, hu, one_pow, mul_one]

/-- Squared residual on the internal rows of one interval. The bound d ≥ 1
ensures that the first row is present even when d is exactly one. -/
theorem aux_interval_sq (hd : 1 ≤ d) (m i : ℕ) :
    (∑ j ∈ range d, ‖(L s m d ω τ H (trial ω m u)).aux i (j + 1)‖ ^ 2) =
      b s ^ 2 * τ ^ 2 * ‖H u‖ ^ 2 * (ω i ^ 2 * W ω i ^ 2) := by
  refine (sum_eq_single_of_mem 0 (mem_range.mpr hd) ?_).trans ?_
  · intro j _ hj
    rw [later_aux_residual s ω τ H u hd m i (show 2 ≤ j + 1 by omega),
      norm_zero, zero_pow (by decide : 2 ≠ 0)]
  · rw [Nat.zero_add, first_aux_residual s ω τ H u hd m i, norm_smul_sq, firstFactor_sq]
    change b s ^ 2 * τ ^ 2 * ‖H ((ω i * W ω i) • u)‖ ^ 2 = _
    rw [map_smul, norm_smul_sq, mul_pow, mul_comm _ (‖H u‖ ^ 2), ← mul_assoc]

/-- All m intervals contribute b_L² τ² ‖Hu‖² A in total. -/
theorem aux_sum_sq (hd : 1 ≤ d) (m : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range d,
      ‖(L s m d ω τ H (trial ω m u)).aux (i + 1) (j + 1)‖ ^ 2) =
        b s ^ 2 * τ ^ 2 * ‖H u‖ ^ 2 * A ω m := by
  rw [A, Finset.mul_sum]
  exact sum_congr rfl fun i _ => aux_interval_sq s ω τ H u hd m (i + 1)

/-- Line 42. Residual norm for scaled Taylor or integrated Chebyshev rows. -/
theorem residual_norm_sq (hu : ‖u‖ = 1) (hω : ∀ i, 1 ≤ i → i ≤ m → 0 < ω i)
    (hEnd : ω m = 1) (hd : 1 ≤ d) :
    ‖(L s m d ω τ H (trial ω m u)).pack m d‖ ^ 2 =
      W ω m + b s ^ 2 * τ ^ 2 * ‖H u‖ ^ 2 * A ω m := by
  rw [pack_norm_sq, start_sum_sq s ω τ H u hu hω d, aux_sum_sq s ω τ H u hd m]
  simp only [copy_residual s ω τ H u hEnd d, norm_zero, zero_pow (by decide : 2 ≠ 0),
    sum_const_zero, add_zero]

/-- Lemma 11.1c, lines 24–43. Both identities under the paper's weight assumptions.
Only positivity and the terminal weight are used from the weight conditions. -/
theorem trial_identities (hm : 1 ≤ m) (hd : 1 ≤ d) (hu : ‖u‖ = 1)
    (hω : ∀ i, 1 ≤ i → i ≤ m → 0 < ω i ∧ ω i ≤ 1) (hEnd : ω m = 1) :
    W ω m = (m : ℝ) * clockCost ω m ^ 2 ∧
    ‖(trial ω m u).pack m d‖ ^ 2 = A ω m + (m : ℝ) * W ω m ^ 2 ∧
    ‖(L s m d ω τ H (trial ω m u)).pack m d‖ ^ 2 =
      W ω m + b s ^ 2 * τ ^ 2 * ‖H u‖ ^ 2 * A ω m :=
  ⟨W_clockCost ω hm, trial_norm_sq ω u hu m d,
    residual_norm_sq s ω τ H u hu (fun i hi him => (hω i hi him).1) hEnd hd⟩

#print axioms Scheme
#print axioms b
#print axioms firstFactor
#print axioms firstFactor_sq
#print axioms W
#print axioms W_zero
#print axioms W_step
#print axioms clockCost
#print axioms W_clockCost
#print axioms A
#print axioms dyadic
#print axioms dyadic_one
#print axioms dyadic_two
#print axioms Rows
#print axioms Rows.pack
#print axioms pack_norm_sq
#print axioms endpoint
#print axioms yEntry
#print axioms chebM
#print axioms auxRow
#print axioms L
#print axioms trial
#print axioms trial_endpoint
#print axioms chebM_constant
#print axioms start_difference
#print axioms start_residual
#print axioms copy_residual
#print axioms first_aux_residual
#print axioms later_aux_residual
#print axioms norm_smul_sq
#print axioms trial_norm_sq
#print axioms start_sum_sq
#print axioms aux_interval_sq
#print axioms aux_sum_sq
#print axioms residual_norm_sq
#print axioms trial_identities

end
end FisherKPP.TrialHistory
