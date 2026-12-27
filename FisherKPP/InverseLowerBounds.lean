module

public import FisherKPP.TrialHistory
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Fisher–KPP, Lemma 11.1c — inverse lower bounds
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.TrialHistory

namespace FisherKPP.InverseBounds
public section

/-- The precise coordinate space of Rows.pack, including all m copies. -/
abbrev History (E : Type*) (m d : ℕ) :=
  PiLp 2 (fun _ : (Fin m ⊕ (Fin m × Fin d)) ⊕ Fin m => E)

variable {E : Type*} {m d : ℕ}

private def readAt [Zero E] {n : ℕ} (f : Fin n → E) (i : ℕ) : E :=
  if h : i - 1 < n then f ⟨i - 1, h⟩ else 0

private theorem readAt_val [Zero E] {n : ℕ} (f : Fin n → E) (i : Fin n) :
    readAt f (i.val + 1) = f i := by
  simp [readAt]

/-- The row specification tests every vector of the operator's domain. -/
theorem pack_surjective [Zero E] (m d : ℕ) :
    Function.Surjective (fun x : Rows E => x.pack m d) := by
  intro y
  let x : Rows E :=
    { start := readAt (fun i : Fin m => y (.inl (.inl i)))
      aux := fun i j => readAt (fun a : Fin m =>
        readAt (fun c : Fin d => y (.inl (.inr (a, c)))) j) i
      copy := readAt (fun l : Fin m => y (.inr l)) }
  refine ⟨x, ?_⟩
  apply PiLp.ext
  intro i
  rcases i with ((i | ⟨i, j⟩) | l) <;> simp [x, Rows.pack, readAt_val]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An invertible operator with the manuscript's start, auxiliary and copy rows. -/
@[expose] def Represents (s : Scheme) (ω : ℕ → ℝ) (τ : ℝ) (H : E →ₗ[ℝ] E)
    (e : History E m d ≃L[ℝ] History E m d) : Prop :=
  ∀ x : Rows E, e (x.pack m d) = (L s m d ω τ H x).pack m d

/-- Operator norm of the actual inverse on the packed ℓ² space. -/
@[expose] noncomputable def inverseNorm (e : History E m d ≃L[ℝ] History E m d) : ℝ :=
  ‖e.symm.toContinuousLinearMap‖

private theorem inverse_test {s : Scheme} {ω : ℕ → ℝ} {τ : ℝ} {H : E →ₗ[ℝ] E}
    {e : History E m d ≃L[ℝ] History E m d} (hL : Represents s ω τ H e) (x : Rows E) :
    ‖x.pack m d‖ ≤ inverseNorm e * ‖(L s m d ω τ H x).pack m d‖ := by
  have h := e.symm.toContinuousLinearMap.le_opNorm (e (x.pack m d))
  change ‖e.symm (e (x.pack m d))‖ ≤ inverseNorm e * ‖e (x.pack m d)‖ at h
  rwa [e.symm_apply_apply, hL x] at h

/-- Variational definition of the smallest singular value for Euclidean space. -/
@[expose] noncomputable def sigmaMin (H : E →ₗ[ℝ] E) : ℝ :=
  sInf ((fun u : E => ‖H u‖) '' Metric.sphere (0 : E) 1)

theorem sigmaMin_attained [Nontrivial E] [FiniteDimensional ℝ E] (H : E →ₗ[ℝ] E) :
    ∃ u : E, ‖u‖ = 1 ∧ ‖H u‖ = sigmaMin H := by
  have hne : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne
    H.continuous_of_finiteDimensional.norm.continuousOn
  refine ⟨u, by simpa [Metric.mem_sphere] using hu, ?_⟩
  symm
  unfold sigmaMin
  apply IsLeast.csInf_eq
  refine ⟨⟨u, hu, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hmin hv

/-- Evaluate at σ = ‖Hu‖ for χᵤ, or σ = sigmaMin H for χ. -/
@[expose] noncomputable def chi (s : Scheme) (T C σ : ℝ) : ℝ := b s * T * C * σ

@[expose] noncomputable def theta (ω : ℕ → ℝ) (m : ℕ) : ℝ :=
  A ω m / ((m : ℝ) * W ω m ^ 2)

private theorem W_pos (ω : ℕ → ℝ) (hm : 1 ≤ m)
    (hω : ∀ i, 1 ≤ i → i ≤ m → 0 < ω i ∧ ω i ≤ 1) : 0 < W ω m := by
  apply Finset.sum_pos _ ⟨0, mem_range.mpr hm⟩
  intro i hi
  exact pow_pos (inv_pos.mpr (hω (i + 1) (Nat.succ_pos _) (mem_range.mp hi)).1) _

private theorem W_mono (ω : ℕ → ℝ) {i : ℕ} (h : i ≤ m) : W ω i ≤ W ω m :=
  Finset.sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => sq_nonneg _)

theorem clockCost_pos (ω : ℕ → ℝ) (hm : 1 ≤ m)
    (hω : ∀ i, 1 ≤ i → i ≤ m → 0 < ω i ∧ ω i ≤ 1) : 0 < clockCost ω m :=
  Real.sqrt_pos.mpr (div_pos (W_pos ω hm hω) (Nat.cast_pos.mpr hm))

theorem theta_bounds (ω : ℕ → ℝ) (hm : 1 ≤ m)
    (hω : ∀ i, 1 ≤ i → i ≤ m → 0 < ω i ∧ ω i ≤ 1) :
    0 < theta ω m ∧ theta ω m ≤ 1 := by
  have hden := mul_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m) (pow_pos (W_pos ω hm hω) 2)
  have hw (i : ℕ) (hi : i ∈ range m) : 0 < W ω (i + 1) :=
    W_pos ω (Nat.succ_pos _) (fun j hj hji => hω j hj (hji.trans (mem_range.mp hi)))
  refine ⟨div_pos ?_ hden, (div_le_iff₀ hden).mpr ?_⟩
  · apply Finset.sum_pos _ ⟨0, mem_range.mpr hm⟩
    intro i hi
    exact mul_pos (pow_pos (hω (i + 1) (Nat.succ_pos _) (mem_range.mp hi)).1 2)
      (pow_pos (hw i hi) 2)
  · rw [one_mul]
    calc
      A ω m ≤ ∑ _i ∈ range m, W ω m ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hp, h1⟩ := hω (i + 1) (Nat.succ_pos _) (mem_range.mp hi)
        exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hp.le h1)).trans
          (pow_le_pow_left₀ (hw i hi).le (W_mono ω (mem_range.mp hi)) 2)
      _ = (m : ℝ) * W ω m ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Compare to the endpoint at zero for x² ≤ 1, and to the endpoint at one otherwise. -/
theorem ratio_min (t x : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    min 1 (2 / (1 + x ^ 2)) ≤ (1 + t) / (1 + x ^ 2 * t) := by
  have hp := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg x) ht)
  rcases le_total (x ^ 2) 1 with hx | hx
  · exact (min_le_left _ _).trans ((one_le_div hp).mpr
      (add_le_add le_rfl (mul_le_of_le_one_left ht hx)))
  · refine (min_le_right _ _).trans ((div_le_div_iff₀
      (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x)) hp).mpr ?_)
    calc
      2 * (1 + x ^ 2 * t) ≤ 2 * (1 + x ^ 2 * t) + (x ^ 2 - 1) * (1 - t) :=
        le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ht1))
      _ = (1 + t) * (1 + x ^ 2) := by ring1

private theorem normalize_ratio (S D a w f : ℝ) (hS : 0 < S) (h : D * w = S) :
    (a + S) / (D * (w + f * a)) = (1 + a / S) / (1 + D * f * (a / S)) := by
  rw [← mul_div_mul_right (1 + a / S) (1 + D * f * (a / S)) hS.ne',
    add_mul, one_mul, div_mul_cancel₀ _ hS.ne', add_mul, one_mul,
    mul_assoc (D * f), div_mul_cancel₀ _ hS.ne', mul_add D, h, mul_assoc D f a, add_comm a S]

private theorem ratio_le_inverse {X Y N D : ℝ} (hx : 0 ≤ X) (h : X ≤ N * Y)
    (hD : 0 < D) (hy : 0 < Y ^ 2) :
    X ^ 2 / (D * Y ^ 2) ≤ N ^ 2 / D := by
  apply (div_le_div_iff₀ (mul_pos hD hy) hD).mpr
  rw [mul_comm D (Y ^ 2), ← mul_assoc (N ^ 2), ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 2) hD.le

variable {s : Scheme} {ω : ℕ → ℝ} {τ T : ℝ} {H : E →ₗ[ℝ] E}
  {e : History E m d ≃L[ℝ] History E m d}

/-- Lemma 11.1c. The exact normalized trial ratio lies between the endpoint
minimum and the normalized squared operator norm of the inverse. -/
theorem trial_ratio (hL : Represents s ω τ H e) (hT : T = (m : ℝ) * τ)
    (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hω : ∀ i, 1 ≤ i → i ≤ m → 0 < ω i ∧ ω i ≤ 1) (hEnd : ω m = 1)
    (u : E) (hu : ‖u‖ = 1) :
    let t := theta ω m
    let x := trial ω m u
    let q := chi s T (clockCost ω m) ‖H u‖
    let D := (m : ℝ) ^ 2 * clockCost ω m ^ 2
    let r := ‖x.pack m d‖ ^ 2 / (D * ‖(L s m d ω τ H x).pack m d‖ ^ 2)
    min 1 (2 / (1 + q ^ 2)) ≤ (1 + t) / (1 + q ^ 2 * t) ∧
    r = (1 + t) / (1 + q ^ 2 * t) ∧ r ≤ inverseNorm e ^ 2 / D := by
  obtain ⟨hW, hx, hy⟩ := trial_identities s ω τ H u hm hd hu hω hEnd
  obtain ⟨ht, ht1⟩ := theta_bounds ω hm hω
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hw := W_pos ω hm hω
  have hc := clockCost_pos ω hm hω
  have hs := mul_pos hm' (pow_pos hw 2)
  have hD := mul_pos (pow_pos hm' 2) (pow_pos hc 2)
  refine ⟨ratio_min _ _ ht.le ht1, ?_, ratio_le_inverse (norm_nonneg _)
    (inverse_test hL (trial ω m u)) hD ?_⟩
  · have hscale : (m : ℝ) ^ 2 * clockCost ω m ^ 2 * W ω m = (m : ℝ) * W ω m ^ 2 := by
      rw [hW]
      ring1
    have hq : chi s T (clockCost ω m) ‖H u‖ ^ 2 =
        (m : ℝ) ^ 2 * clockCost ω m ^ 2 * (b s ^ 2 * τ ^ 2 * ‖H u‖ ^ 2) := by
      rw [chi, hT]
      ring1
    rw [hx, hy, hq, theta]
    exact normalize_ratio _ _ _ _ _ hs hscale
  · have ha : 0 ≤ A ω m := Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [hy]
    exact add_pos_of_pos_of_nonneg hw (mul_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) ha)

/-- The first lower bound, with a minimizing unit vector supplied by compactness. -/
theorem stationarity_bound [Nontrivial E] [FiniteDimensional ℝ E]
    (hL : Represents s ω τ H e) (hT : T = (m : ℝ) * τ)
    (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hω : ∀ i, 1 ≤ i → i ≤ m → 0 < ω i ∧ ω i ≤ 1) (hEnd : ω m = 1) :
    min 1 (Real.sqrt (2 / (1 + chi s T (clockCost ω m) (sigmaMin H) ^ 2))) ≤
      inverseNorm e / ((m : ℝ) * clockCost ω m) := by
  obtain ⟨u, hu, hmin⟩ := sigmaMin_attained H
  obtain ⟨hl, heq, hr⟩ := trial_ratio hL hT hm hd hω hEnd u hu
  have hs := Real.sqrt_le_sqrt ((hl.trans_eq heq.symm).trans hr)
  have hn : 0 ≤ inverseNorm e := norm_nonneg _
  have hc := clockCost_pos ω hm hω
  have hp := mul_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m) hc
  rw [Real.sqrt_monotone.map_min, Real.sqrt_one, ← mul_pow, ← div_pow,
    Real.sqrt_sq (div_nonneg hn hp.le), hmin] at hs
  exact hs

/-- Forcing the copy differences by v produces the ramp zⱼ = j v. -/
@[expose] noncomputable def copyTrial (v : E) : Rows E where
  start _ := 0
  aux _ _ := 0
  copy j := (j : ℝ) • v

private theorem copy_start_zero (s : Scheme) (m d : ℕ) (ω : ℕ → ℝ) (τ : ℝ)
    (H : E →ₗ[ℝ] E) (v : E) (i : ℕ) :
    (L s m d ω τ H (copyTrial v)).start i = 0 := by
  simp [L, copyTrial, endpoint]

private theorem copy_aux_zero (s : Scheme) (m d : ℕ) (ω : ℕ → ℝ) (τ : ℝ)
    (H : E →ₗ[ℝ] E) (v : E) (i j : ℕ) :
    (L s m d ω τ H (copyTrial v)).aux i j = 0 := by
  cases s <;> simp [L, copyTrial, auxRow, chebM]

private theorem copy_difference (s : Scheme) (m d : ℕ) (ω : ℕ → ℝ) (τ : ℝ)
    (H : E →ₗ[ℝ] E) (v : E) (j : ℕ) :
    (L s m d ω τ H (copyTrial v)).copy (j + 1) = v := by
  by_cases hj : j = 0
  · subst j
    simp [L, copyTrial, endpoint]
  · simp only [L, copyTrial, ite_eq_right (show j + 1 ≠ 1 by omega),
      Nat.add_sub_cancel, Nat.cast_succ, add_smul, one_smul, add_sub_cancel_left]

private theorem sum_squares (m : ℕ) :
    ∑ j ∈ range m, ((j + 1 : ℕ) : ℝ) ^ 2 =
      (m : ℝ) * (m + 1) * (2 * m + 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring1

/-- Lemma 11.1c. With v = u/√m, the input to the inverse has norm one
and its image consists entirely of the m copies. -/
theorem copy_identities (s : Scheme) (ω : ℕ → ℝ) (τ : ℝ) (H : E →ₗ[ℝ] E)
    (hm : 1 ≤ m) (d : ℕ) (u : E) (hu : ‖u‖ = 1) :
    let x := copyTrial ((Real.sqrt (m : ℝ))⁻¹ • u)
    ‖(L s m d ω τ H x).pack m d‖ = 1 ∧
      ‖x.pack m d‖ ^ 2 = ((m : ℝ) + 1) * (2 * m + 1) / 6 := by
  let v := (Real.sqrt (m : ℝ))⁻¹ • u
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hv : ‖v‖ ^ 2 = (m : ℝ)⁻¹ := by
    unfold v
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt hm'.le]
  change ‖(L s m d ω τ H (copyTrial v)).pack m d‖ = 1 ∧
    ‖(copyTrial v).pack m d‖ ^ 2 = ((m : ℝ) + 1) * (2 * m + 1) / 6
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [pack_norm_sq]
    simp only [copy_start_zero, copy_aux_zero, copy_difference, norm_zero,
      zero_pow (by decide : 2 ≠ 0), sum_const_zero, zero_add, sum_const,
      card_range, nsmul_eq_mul, hv, mul_inv_cancel₀ hm'.ne', one_pow]
  · have hterm (i : ℕ) : ‖(copyTrial v).copy i‖ ^ 2 = (i : ℝ) ^ 2 * (m : ℝ)⁻¹ := by
      simp only [copyTrial, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hv]
    rw [pack_norm_sq]
    simp only [hterm]
    simp only [copyTrial, norm_zero, zero_pow (by decide : 2 ≠ 0),
      sum_const_zero, zero_add, ← Finset.sum_mul, sum_squares]
    calc
      _ = ((m : ℝ) * (m : ℝ)⁻¹) * (((m : ℝ) + 1) * (2 * m + 1) / 6) := by ring1
      _ = _ := by rw [mul_inv_cancel₀ hm'.ne', one_mul]

/-- The second bound uses only the copies. It is independent of the weights and H. -/
theorem copy_bound [Nontrivial E] (hL : Represents s ω τ H e) (hm : 1 ≤ m) :
    (m : ℝ) / Real.sqrt 3 ≤ inverseNorm e := by
  obtain ⟨u, hu⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨hy, hx⟩ := copy_identities s ω τ H hm d u hu
  have h := inverse_test hL (copyTrial ((Real.sqrt (m : ℝ))⁻¹ • u))
  rw [hy, mul_one] at h
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [hx] at hh
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : 0 ≤ inverseNorm e := norm_nonneg _
  apply (sq_le_sq₀ (div_nonneg hm' (Real.sqrt_nonneg _)) hn).mp
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  calc
    (m : ℝ) ^ 2 / 3 ≤ (m : ℝ) ^ 2 / 3 + (3 * m + 1) / 6 :=
      le_add_of_nonneg_right (by positivity)
    _ = ((m : ℝ) + 1) * (2 * m + 1) / 6 := by ring1
    _ ≤ inverseNorm e ^ 2 := hh

/-- Lemma 11.1c, both inverse lower bounds and the sufficient condition χ ≤ 1.
Here d ≥ 1 is the Taylor stage count or Chebyshev degree, respectively.
No invertibility or positivity condition is imposed on H. -/
theorem inverse_lower_bounds [Nontrivial E] [FiniteDimensional ℝ E]
    (hL : Represents s ω τ H e) (hT : T = (m : ℝ) * τ) (hTpos : 0 < T)
    (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hω : ∀ i, 1 ≤ i → i ≤ m → 0 < ω i ∧ ω i ≤ 1) (hEnd : ω m = 1) :
    let C := clockCost ω m
    let χ := chi s T C (sigmaMin H)
    min 1 (Real.sqrt (2 / (1 + χ ^ 2))) ≤ inverseNorm e / ((m : ℝ) * C) ∧
    (m : ℝ) / Real.sqrt 3 ≤ inverseNorm e ∧
    (χ ≤ 1 → (m : ℝ) * C ≤ inverseNorm e) := by
  have hfirst := stationarity_bound hL hT hm hd hω hEnd
  refine ⟨hfirst, copy_bound hL hm, ?_⟩
  intro hχ
  have hc := clockCost_pos ω hm hω
  have hb : 0 < b s := by cases s <;> norm_num [b]
  have hσ : 0 ≤ sigmaMin H := by
    obtain ⟨u, _, hmin⟩ := sigmaMin_attained H
    rw [← hmin]
    exact norm_nonneg _
  have hχ0 : 0 ≤ chi s T (clockCost ω m) (sigmaMin H) :=
    mul_nonneg (mul_pos (mul_pos hb hTpos) hc).le hσ
  have hroot : 1 ≤ Real.sqrt (2 / (1 + chi s T (clockCost ω m) (sigmaMin H) ^ 2)) := by
    apply Real.one_le_sqrt.mpr
    apply (one_le_div (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).mpr
    exact (add_le_add le_rfl (pow_le_one₀ hχ0 hχ)).trans (by norm_num)
  rw [min_eq_left hroot] at hfirst
  exact (one_le_div (mul_pos (Nat.cast_pos.mpr hm) hc)).mp hfirst

#print axioms History
#print axioms readAt
#print axioms readAt_val
#print axioms pack_surjective
#print axioms Represents
#print axioms inverseNorm
#print axioms inverse_test
#print axioms sigmaMin
#print axioms sigmaMin_attained
#print axioms chi
#print axioms theta
#print axioms W_pos
#print axioms W_mono
#print axioms clockCost_pos
#print axioms theta_bounds
#print axioms ratio_min
#print axioms normalize_ratio
#print axioms ratio_le_inverse
#print axioms trial_ratio
#print axioms stationarity_bound
#print axioms copyTrial
#print axioms copy_start_zero
#print axioms copy_aux_zero
#print axioms copy_difference
#print axioms sum_squares
#print axioms copy_identities
#print axioms copy_bound
#print axioms inverse_lower_bounds

end
end FisherKPP.InverseBounds
