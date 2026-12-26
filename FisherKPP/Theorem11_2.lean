module

public import FisherKPP.LiftedGenerator
import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Theorem 11.2. Degree-independent bounds for both stage systems
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.TrialHistory FisherKPP.InverseBounds FisherKPP.Stages
open FisherKPP.LiftedGenerator (Lift)

namespace FisherKPP.Theorem11_2
public section
noncomputable section

variable {s : Scheme} {m d n N : ℕ} {R τ α T Λ D a : ℝ}

section Assembly
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Exact matrix, compression, two-sided estimates, and explicit constants
in the fixed-R condition number comparison. -/
@[expose] def Result (s : Scheme) (R : ℝ) (N : ℕ) (τ : ℝ) (H : Module.End ℝ E)
    (p : Ports (History E m d) U) (O : U ≃ₗᵢ[ℝ] U) : Prop :=
  ∃ e : History E m d ≃L[ℝ] History E m d,
    (∀ z, e z = scale s • readout s p (select p O (prepare s p z))) ∧
    Represents s (clock m) τ H e ∧
    1 ≤ ‖e.toContinuousLinearMap‖ ∧ ‖e.toContinuousLinearMap‖ ≤ scale s ∧
    scale s ≤ 30 ∧
    1 ≤ inverseNorm e / ((m : ℝ) * clockCost (clock m) m) ∧
    inverseNorm e / ((m : ℝ) * clockCost (clock m) m) ≤ upper s (liftCost R N) ∧
    (m : ℝ) * clockCost (clock m) m ≤ ‖e.toContinuousLinearMap‖ * inverseNorm e ∧
    ‖e.toContinuousLinearMap‖ * inverseNorm e ≤
      (30 * 72 * Real.sqrt (1 / (1 - R))) * ((m : ℝ) * clockCost (clock m) m)

end Assembly

section Local
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Nontrivial E] [FiniteDimensional ℝ E]
    {H : Module.End ℝ E} {p : Ports (History E m d) U} {O : U ≃ₗᵢ[ℝ] U}

/-- Build both sets of interval estimates. In the Chebyshev case the
defect estimate and fourth-order smoothing use the same orbit norm. -/
theorem from_power (hR : 0 ≤ R) (hr : R < 1) (hN : 1 ≤ N)
    (hm : Mesh s T α Λ m d τ) (hT : 0 < T) (ha : 0 < α)
    (hn : ∀ z, ‖H z‖ ≤ α * ‖z‖)
    (hb : TaylorLocal.PowerBound ((τ / budget s) • H) (liftCost R N))
    {u : E} (hu : ‖u‖ = 1) (hHu : H u = 0)
    (hp : Primitives s (clock m) τ H p O) : Result s R N τ H p O := by
  obtain ⟨hm1, hd, ht, hs⟩ := mesh_bounds hm hT ha
  have hC := (lift_bounds hR hr hN).1
  have hsmall (z : E) : ‖((τ / budget s) • H) z‖ ≤ ‖z‖ := by
    have hpos : 0 < budget s := by cases s <;> norm_num [budget]
    have hstep : τ / budget s * α ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos, one_mul]
      exact hs
    have ht' := (div_pos ht hpos).le
    rw [LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg ht']
    apply (mul_le_mul_of_nonneg_left (hn z) ht').trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) hstep
  cases s with
  | taylor =>
    simp only [budget, div_one] at hsmall hb
    exact degree_independent hR hr hN hm1 hd ht
      (TaylorLocal.intervalData hsmall hb (zero_le_one.trans hC) d) hp hu hHu
  | chebyshev =>
    have h4 : 4 ≤ d := hm.2.1.1.1
    have he : -(ChebyshevLocal.B τ H) = (τ / budget .chebyshev) • H := by
      rw [ChebyshevLocal.B, neg_div, neg_smul, neg_neg, budget]
    rw [← he] at hb
    have hB (z : E) : ‖ChebyshevLocal.B τ H z‖ ≤ ‖z‖ := by
      simpa only [← he, LinearMap.neg_apply, norm_neg] using hsmall z
    exact degree_independent hR hr hN hm1 hd ht
      (ChebyshevLocal.chebyshevIntervalData
        (PoissonFour.chebyshevAnalysis h4 hC hb hB)) hp hu hHu

end Local

section Concrete
variable [NeZero n] [NeZero N]

/-- The actual shifted generator and its manuscript normalization. -/
@[expose] def G (n N : ℕ) [NeZero n] (hD : 0 < D) (a R : ℝ) :
    Module.End ℝ (Lift ℂ n N) := LiftedGenerator.H hD a (Real.sqrt R)

@[expose] def normalization (n N : ℕ) [NeZero n] (D a R : ℝ) : ℝ :=
  LiftedGenerator.alpha n N D a (Real.sqrt R)

theorem normalized (N : ℕ) (hD : 0 < D) (hδ : 0 < GridSpectrum.gap n D a) (R : ℝ) :
    0 < normalization n N D a R ∧
    ∀ z, ‖G n N hD a R z‖ ≤ normalization n N D a R * ‖z‖ :=
  ⟨LiftedGenerator.alpha_pos N hD (Real.sqrt_nonneg R) hδ,
    LiftedGenerator.norm_H hD (Real.sqrt_nonneg R) hδ.le⟩

end Concrete

/-! Norms of the free branches. In branch 1 replace H by αI before
calling the normalized generator. All four maps then depend only on
the scheme, dimensions and scalar parameters. -/

section Bounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem block_sq (d : ℕ) (v : E) (g : ℕ → E) :
    block d v g ^ 2 = ‖v‖^2 + ∑ j ∈ range d, ‖g (j+1)‖^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))

private theorem taylor_finish (d : ℕ) (v : E) (g : ℕ → E) :
    ‖endpoint .taylor d v g‖ ≤ Real.sqrt 2 * block d v g := by
  rw [TaylorLocal.endpoint_sum]
  apply (norm_sum_le _ _).trans
  have hp (i : ℕ) : 0 < TaylorLocal.s i := by unfold TaylorLocal.s dyadic; positivity
  simp only [TaylorLocal.scaled, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hp _)).le]
  apply (Real.sum_mul_le_sqrt_mul_sqrt (range (d+1))
    (fun j => (TaylorLocal.s j)⁻¹) (fun j => ‖TaylorLocal.join v g j‖)).trans
  rw [TaylorLocal.stack_energy, Real.sqrt_sq (show 0 ≤ block d v g from Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (TaylorLocal.scale_sum d))
    (Real.sqrt_nonneg _)

private theorem profile_bound (d : ℕ) (v : E) (g : ℕ → E) (θ : ℝ) :
    ‖ChebyshevLocal.profile d v g θ‖ ≤ (1 + 2 * Real.sqrt 2) * block d v g := by
  have hs : ∑ j ∈ range d, (dyadic (j+1))⁻¹ ^ 2 ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ d))
      (fun j _ _ => sq_nonneg (dyadic (j+1))⁻¹)).trans (TaylorLocal.scale_sum d)
  have h0 : 0 ≤ block d v g := Real.sqrt_nonneg _
  rw [ChebyshevLocal.profile, add_mul, one_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply le_of_sq_le_sq _ h0
    rw [block_sq]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ range d, 2 * ((dyadic (j+1))⁻¹ * ‖g (j+1)‖) := by
      apply sum_le_sum
      intro j _
      have hj : 0 < dyadic (j+1) := by unfold dyadic; positivity
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hj, div_eq_mul_inv, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr hj).le
      exact (abs_sub _ _).trans ((add_le_add (Real.abs_cos_le_one _) le_rfl).trans (by norm_num))
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (Real.sum_mul_le_sqrt_mul_sqrt (range d) (fun i => (dyadic (i+1))⁻¹)
        (fun i => ‖g (i+1)‖)).trans
      exact mul_le_mul (Real.sqrt_le_sqrt hs)
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ‖v‖))) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)

private theorem endpoint_weight (s : Scheme) (d : ℕ) (v : E) (g : ℕ → E) :
    base * ‖endpoint s d v g‖ ≤ weight s 2 * block d v g := by
  have hb := zero_le_one.trans base_bounds.1
  have hn : 0 ≤ block d v g := Real.sqrt_nonneg _
  cases s with
  | taylor =>
    apply (mul_le_mul_of_nonneg_left (taylor_finish d v g) hb).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right scale_padding.1 hn
  | chebyshev =>
    rw [← ChebyshevLocal.profile_end]
    apply (mul_le_mul_of_nonneg_left (profile_bound d v g Real.pi) hb).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right scale_padding.2.2 hn

private theorem dyadic_diag (i : ℕ) :
    0 ≤ (↑(i+1 : ℕ) : ℝ) / dyadic (i+1) ∧ (↑(i+1 : ℕ) : ℝ) / dyadic (i+1) ≤ 2 := by
  have hp : 0 < dyadic (i+1) := by unfold dyadic; positivity
  refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_⟩
  rw [dyadic, ← pow_succ']
  exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two (i+1)).le

private theorem shift_coeff (i : ℕ) :
    let b := dyadic (i+1+1) / (dyadic (i+1) * dyadic (i+1))
    0 ≤ b ∧ b ≤ 2 := by
  have hlog : Nat.log 2 (i+1+1) ≤ Nat.log 2 (i+1) + 1 := by
    have h := Nat.log_mono_right (b := 2) (show i+1+1 ≤ (i+1)*2 by omega)
    rwa [Nat.log_mul_base Nat.one_lt_two (Nat.succ_ne_zero i)] at h
  have hp : 1 ≤ dyadic (i+1) := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have h0 := zero_lt_one.trans_le hp
  have h1 : 0 < dyadic (i+1+1) := by unfold dyadic; positivity
  refine ⟨by positivity, (div_le_iff₀ (mul_pos h0 h0)).mpr ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h0.le hp) zero_le_two)
  rw [dyadic, dyadic, ← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) hlog

private theorem query_row (s : Scheme) (hd : 1 ≤ d) (ht : 0 < τ) (ha : 0 < α)
    (hs : τ * α ≤ budget s) (v : E) (g : ℕ → E) :
    let f := fun j => auxRow s d τ (α • (1 : Module.End ℝ E)) v g j -
      ((j:ℝ) / dyadic j) • g j
    ∑ i ∈ range d, ‖f (i+1)‖^2 ≤ (weight s 1 * block d v g)^2 := by
  intro f
  cases s with
  | taylor =>
    have hrow (i : ℕ) : ‖f (i+1)‖ ≤ 2 * ‖TaylorLocal.join v g i‖ := by
      have hj : (if i+1 = 1 then v else g (i+1-1)) = TaylorLocal.join v g i := by
        simp [TaylorLocal.join]
      simp only [f, auxRow, hj, LinearMap.smul_apply, one_apply_eq_self,
        sub_right_comm _ _ (((↑(i+1 : ℕ) : ℝ) / dyadic (i+1)) • g (i+1)), sub_self,
        zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (shift_coeff i).1,
        Real.norm_of_nonneg ht.le, Real.norm_of_nonneg ha.le]
      rw [← mul_assoc τ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (shift_coeff i).1 hs).trans (shift_coeff i).2) (norm_nonneg _)
    apply (sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2)).trans
    simp only [mul_pow, ← mul_sum, weight]
    rw [← TaylorLocal.stack_energy]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.le_succ _)) (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)
  | chebyshev =>
    let b := chebM d v g
    have hrow (i : ℕ) : ‖f (i+1)‖ ≤ ‖ChebyshevLocal.shift b (i+1)‖ := by
      simp only [f, auxRow, LinearMap.smul_apply, one_apply_eq_self,
        sub_right_comm _ _ (((↑(i+1 : ℕ) : ℝ) / dyadic (i+1)) • g (i+1)), sub_self,
        zero_sub, norm_neg, norm_smul, neg_div, Real.norm_of_nonneg (by positivity : 0 ≤ τ/2),
        Real.norm_of_nonneg ha.le, ← mul_assoc]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ) < 2), one_mul]
      exact hs
    have hb := ChebyshevLocal.shift_bound (r := d) b (by simp [b, chebM])
    have hm := ChebyshevLocal.M_bound hd v g (profile_bound d v g)
    have hn : 0 ≤ block d v g := Real.sqrt_nonneg _
    have h : auxSize d (ChebyshevLocal.shift b) ≤ weight .chebyshev 1 * block d v g := by
      apply hb.trans
      apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, hm⟩)
        (by norm_num : (0:ℝ) ≤ 2)).trans
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hn
      have hs' := scale_padding.2.1
      norm_num [weight] at hs' ⊢
      linarith only [hs']
    apply (sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2)).trans
    have hsq := pow_le_pow_left₀ (show 0 ≤ auxSize d (ChebyshevLocal.shift b)
      from Real.sqrt_nonneg _) h 2
    rwa [auxSize, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hsq

end Bounds

section Branches
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[expose] def free (s : Scheme) (m d : ℕ) (τ α : ℝ) (i : Fin 4) (x : Rows E) :
    History E m d :=
  (piece s m d (clock m) τ (α • (1 : Module.End ℝ E)) x i).pack m d

private theorem positive_weight (s : Scheme) (i : Fin 4) : 0 < weight s i := by
  cases s <;> simp only [weight]
  · norm_num
  · split_ifs <;> norm_num

omit [InnerProductSpace ℝ E] in
private theorem physical (x : Rows E) (m d : ℕ) :
    ∑ i ∈ range m, stack d x (i+1)^2 ≤ ‖x.pack m d‖^2 := by
  rw [packed_energy]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

private theorem diagonal_bound (x : Rows E) :
    ‖free s m d τ α 0 x‖^2 ≤ (weight s 0 * ‖x.pack m d‖)^2 := by
  have hw : weight s 0 = 2 := by cases s <;> norm_num [weight]
  rw [free, hw, packed_energy, mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (physical x m d) (sq_nonneg 2))
  simp only [piece, ↓reduceIte, norm_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero,
    add_zero, mul_sum]
  apply sum_le_sum
  intro i _
  rw [stack, stack, block_sq, block_sq, mul_add, mul_sum]
  apply add_le_add (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  apply sum_le_sum
  intro j _
  rw [norm_smul, Real.norm_of_nonneg (dyadic_diag j).1, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (dyadic_diag j).1 (dyadic_diag j).2 2) (sq_nonneg _)

private theorem query_bound (hd : 1 ≤ d) (ht : 0 < τ) (ha : 0 < α)
    (hs : τ * α ≤ budget s) (x : Rows E) :
    ‖free s m d τ α 1 x‖^2 ≤ (weight s 1 * ‖x.pack m d‖)^2 := by
  rw [free, pack_norm_sq, mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (physical x m d) (sq_nonneg _))
  simp only [piece, one_ne_zero, ↓reduceIte, L, norm_zero, zero_pow (by decide : 2 ≠ 0),
    sum_const_zero, add_zero, zero_add, mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_pow]
  exact query_row s hd ht ha hs (x.start (i+1)) (x.aux (i+1))

private theorem edge_bound (hm : 1 ≤ m) (x : Rows E) :
    ‖free s m d τ α 2 x‖^2 ≤ (weight s 2 * ‖x.pack m d‖)^2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  let y := piece s (k+1) d (clock (k+1)) τ (α • (1 : Module.End ℝ E)) x 2
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have h1 : (2 : Fin 4) ≠ 1 := by decide
  have hfirst : y.start 1 = 0 := by simp [y, piece, h2, h1, L]
  have haux (i j : ℕ) : y.aux i j = 0 := by simp [y, piece, h2, h1]
  have hcopy : ∑ i ∈ range (k+1), ‖y.copy (i+1)‖^2 = ‖finish s d x (k+1)‖^2 := by
    rw [sum_range_succ']
    simp [y, piece, h2, h1]
  have hb (i : ℕ) : base * ‖finish s d x i‖ ≤ weight s 2 * stack d x i :=
    endpoint_weight s d _ _
  have hedge (i : ℕ) (hi : i ∈ range k) :
      ‖y.start (i+1+1)‖^2 ≤ (weight s 2 * stack d x (i+1))^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hw := (clock_weights (k+1)).1
    have h0 := div_pos (hw (i+1+1) (by omega) (by simp at hi; omega)).1
      (hw (i+1) (by omega) (by simp at hi; omega)).1
    have he : y.start (i+1+1) = -((clock (k+1) (i+1+1) / clock (k+1) (i+1)) •
        finish s d x (i+1)) := by
      simp [y, piece, h2, h1, L, finish, sub_eq_add_neg]
    rw [he, norm_neg, norm_smul, Real.norm_of_nonneg h0.le]
    exact (mul_le_mul_of_nonneg_right (clock_ratio _ (Nat.succ_pos _)) (norm_nonneg _)).trans (hb _)
  change ‖y.pack (k+1) d‖^2 ≤ _
  rw [pack_norm_sq, hcopy, mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (physical x (k+1) d) (sq_nonneg _))
  rw [sum_range_succ' (fun i => ‖y.start (i+1)‖^2), hfirst,
    sum_range_succ (fun i => stack d x (i+1)^2), mul_add, mul_sum]
  simp only [haux, norm_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero, add_zero]
  apply add_le_add
  · exact sum_le_sum fun i hi => (hedge i hi).trans_eq (mul_pow _ _ _)
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((le_mul_of_one_le_left (norm_nonneg _) base_bounds.1).trans (hb _)) 2

omit [InnerProductSpace ℝ E] in
private theorem copies (x : Rows E) (m : ℕ) :
    ∑ l ∈ range m, ‖if l+1 = 1 then (0:E) else x.copy (l+1-1)‖^2 ≤
      ∑ l ∈ range m, ‖x.copy (l+1)‖^2 := by
  cases m with
  | zero => simp
  | succ k =>
    rw [sum_range_succ', sum_range_succ (fun l => ‖x.copy (l+1)‖^2)]
    simp

private theorem copy_bound (x : Rows E) :
    ‖free s m d τ α 3 x‖^2 ≤ (weight s 3 * ‖x.pack m d‖)^2 := by
  have hw : weight s 3 = 2 := by cases s <;> norm_num [weight]
  rw [free, hw, pack_norm_sq, mul_pow, packed_energy]
  have h0 : (3 : Fin 4) ≠ 0 := by decide
  have h1 : (3 : Fin 4) ≠ 1 := by decide
  have h2 : (3 : Fin 4) ≠ 2 := by decide
  simp only [piece, h0, h1, h2, ↓reduceIte, norm_zero, zero_pow (by decide : 2 ≠ 0),
    sum_const_zero, zero_add]
  have h (u v : E) : ‖u-v‖^2 ≤ 2 * (‖u‖^2 + ‖v‖^2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2).trans
    nlinarith [sq_nonneg (‖u‖-‖v‖)]
  apply (sum_le_sum (fun l _ => h _ _)).trans
  rw [← mul_sum, sum_add_distrib]
  have ht : 0 ≤ ∑ i ∈ range m, stack d x (i+1)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [copies x m, ht]

theorem free_norm (hm : 1 ≤ m) (hd : 1 ≤ d) (ht : 0 < τ) (ha : 0 < α)
    (hs : τ * α ≤ budget s) (i : Fin 4) (x : Rows E) :
    ‖free s m d τ α i x‖ ≤ weight s i * ‖x.pack m d‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (positive_weight s i).le (norm_nonneg _))
  fin_cases i
  · exact diagonal_bound x
  · exact query_bound hd ht ha hs x
  · exact edge_bound hm x
  · exact copy_bound x

end Branches

section Coordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E]

private def mix (x y : Rows E) (b : ℂ) : Rows E :=
  ⟨fun i => x.start i + b • y.start i,
    fun i j => x.aux i j + b • y.aux i j, fun i => x.copy i + b • y.copy i⟩

omit [InnerProductSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem mix_pack (x y : Rows E) (b : ℂ) :
    (mix x y b).pack m d = x.pack m d + b • y.pack m d := by
  apply PiLp.ext
  intro i
  rcases i with ((i | ⟨i,j⟩) | l) <;> rfl

private theorem free_mix (i : Fin 4) (x y : Rows E) (b : ℂ) :
    free s m d τ α i (mix x y b) = free s m d τ α i x + b • free s m d τ α i y := by
  have endmix (v w : E) (f g : ℕ → E) :
      endpoint s d (v+b • w) (fun j => f j + b • g j) =
        endpoint s d v f + b • endpoint s d w g := by
    simp only [endpoint, smul_add, Finset.smul_sum, sum_add_distrib, smul_comm b]
    abel
  have cmix (v w : E) (f g : ℕ → E) (l : ℕ) :
      chebM d (v+b • w) (fun j => f j + b • g j) l =
        chebM d v f l + b • chebM d w g l := by
    by_cases hl : l < d
    · simp only [chebM, ite_eq_left hl]
      by_cases he : l = 0 <;>
        simp only [he, ↓reduceIte, smul_add, Finset.smul_sum, smul_zero,
          smul_comm b, sum_add_distrib] <;> abel
    · simp [chebM, hl]
  have amix (v w : E) (f g : ℕ → E) (j : ℕ) :
      let K := α • (1 : Module.End ℝ E)
      auxRow s d τ K (v+b • w) (fun j => f j + b • g j) j =
        auxRow s d τ K v f j + b • auxRow s d τ K w g j := by
    intro K
    cases s with
    | taylor =>
      by_cases h : j = 1 <;>
        simp only [auxRow, h, ↓reduceIte, K, LinearMap.smul_apply, one_apply_eq_self,
          smul_add, smul_sub, smul_comm b] <;> abel
    | chebyshev =>
      simp only [auxRow, cmix, K, LinearMap.smul_apply, one_apply_eq_self,
        smul_add, smul_sub, smul_comm b]
      abel
  apply PiLp.ext
  intro k
  rcases k with ((k | ⟨k,j⟩) | l)
  · simp only [free, piece, Rows.pack, PiLp.toLp_apply, Sum.elim_inl,
      PiLp.add_apply, PiLp.smul_apply]
    split_ifs <;> simp only [mix, L, endmix, smul_sub, smul_add, smul_comm b, smul_zero,
      smul_ite, add_zero]
    split_ifs <;> abel
  · simp only [free, piece, Rows.pack, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr,
      PiLp.add_apply, PiLp.smul_apply]
    split_ifs <;> simp only [mix, L, amix, smul_sub, smul_add, smul_zero, smul_comm b] <;> abel
  · simp only [free, piece, Rows.pack, PiLp.toLp_apply, Sum.elim_inr, PiLp.add_apply, PiLp.smul_apply]
    split_ifs <;> by_cases hl : l.val+1 = 1 <;>
      simp only [hl, ↓reduceIte, mix, finish, endmix, smul_neg, smul_zero, smul_sub] <;> abel

/-- Descent to the finite window. The norm estimate annihilates all
changes of the unused natural-number coordinates. -/
theorem branch_map (hm : 1 ≤ m) (hd : 1 ≤ d) (ht : 0 < τ) (ha : 0 < α)
    (hs : τ * α ≤ budget s) (i : Fin 4) :
    ∃ F : Module.End ℂ (History E m d), (∀ z, ‖F z‖ ≤ ‖z‖) ∧
      ∀ x : Rows E, weight s i • F (x.pack m d) = free s m d τ α i x := by
  let f := free (E := E) s m d τ α i
  have hw := positive_weight s i
  have hn (x : Rows E) : ‖f x‖ ≤ weight s i * ‖x.pack m d‖ :=
    free_norm hm hd ht ha hs i x
  have same (x y : Rows E) (he : x.pack m d = y.pack m d) : f x = f y := by
    have h := hn (mix x y (-1))
    rw [mix_pack, he, neg_one_smul, add_neg_cancel, norm_zero, mul_zero] at h
    have hz := norm_le_zero_iff.mp h
    unfold f at hz
    rw [free_mix, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hz
    exact hz
  choose r hr using (pack_surjective (E := E) m d)
  change ∀ z : History E m d, (r z).pack m d = z at hr
  have add (x y : History E m d) (b : ℂ) :
      f (r (x+b • y)) = f (r x) + b • f (r y) := by
    apply (same _ (mix (r x) (r y) b) (by rw [hr, mix_pack, hr, hr])).trans
    exact free_mix _ _ _ _
  let L : Module.End ℂ (History E m d) :=
    { toFun := fun z => f (r z)
      map_add' := fun x y => by simpa using add x y 1
      map_smul' := fun b y => by
        have h0 := hn (r 0)
        rw [hr, norm_zero, mul_zero] at h0
        simpa [norm_le_zero_iff.mp h0] using add 0 y b }
  refine ⟨(weight s i)⁻¹ • L, ?_, ?_⟩
  · intro z
    change ‖(weight s i)⁻¹ • f (r z)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hw).le, inv_mul_le_iff₀ hw]
    simpa only [hr] using hn (r z)
  · intro x
    change weight s i • (weight s i)⁻¹ • f (r (x.pack m d)) = f x
    rw [smul_inv_smul₀ hw.ne']
    exact same _ _ (hr _)

end Coordinates

/-! Finite-dimensional unitary completion. A contraction F is the
compression of a unitary by adding a defect vector of squared norm
‖v‖² − ‖Fv‖² and extending an isometry on the signal subspace. -/

abbrev Pair (V : Type*) := PiLp 2 (fun _ : Fin 2 => V)

section Dilation
variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]

private theorem defect [FiniteDimensional ℂ V] (F : Module.End ℂ V)
    (hf : ∀ v, ‖F v‖ ≤ ‖v‖) :
    ∃ B : Module.End ℂ V, ∀ v, ‖B v‖^2 = ‖v‖^2 - ‖F v‖^2 := by
  let A : Module.End ℂ V := 1 - F.adjoint.comp F
  have hA : A.IsSymmetric := by
    intro v w
    simp only [A, LinearMap.sub_apply, one_apply_eq_self, LinearMap.comp_apply,
      inner_sub_left, inner_sub_right, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  have hx (v : V) : (inner ℂ v (A v)).re = ‖v‖^2 - ‖F v‖^2 := by
    simp only [A, LinearMap.sub_apply, one_apply_eq_self, LinearMap.comp_apply,
      inner_sub_right, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      Complex.sub_re, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  let q := Module.finrank ℂ V
  let e := (hA.eigenvectorBasis (n := q) rfl).repr
  let eigs := hA.eigenvalues (n := q) rfl
  have hpos (i : Fin q) : 0 ≤ eigs i :=
    eigenvalue_nonneg_of_nonneg (hA.hasEigenvalue_eigenvalues rfl i)
      (fun v => (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hf v) 2)).trans_eq (hx v).symm)
  let b : V →ₗ[ℂ] EuclideanSpace ℂ (Fin q) :=
    { toFun := fun v => WithLp.toLp 2 fun i => (Real.sqrt (eigs i) : ℂ) * e v i
      map_add' := fun x y => by
        apply PiLp.ext
        intro i
        simp only [map_add, PiLp.add_apply, mul_add]
      map_smul' := fun c x => by
        apply PiLp.ext
        intro i
        simp only [map_smul, PiLp.smul_apply, RingHom.id_apply,
          smul_eq_mul, mul_left_comm c] }
  refine ⟨e.symm.toLinearEquiv.toLinearMap.comp b, fun v => ?_⟩
  change ‖e.symm (b v)‖^2 = _
  rw [e.symm.norm_map, ← hx, ← e.inner_map_map, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply,
    Complex.re_sum]
  apply sum_congr rfl
  intro i _
  have hi : e (A v) i = (eigs i : ℂ) * e v i :=
    hA.eigenvectorBasis_apply_self_apply rfl v i
  change ‖(Real.sqrt (eigs i) : ℂ) * e v i‖^2 = _
  rw [hi, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (hpos i), ← smul_eq_mul (eigs i : ℂ) (e v i), inner_smul_right, Complex.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re]

private theorem extend_on [FiniteDimensional ℂ U] (p q : V →ₗᵢ[ℂ] U) :
    ∃ u : U ≃ₗᵢ[ℂ] U, ∀ v, u (p v) = q v := by
  let l := q.comp p.equivRange.symm.toLinearIsometry
  have hsurj : Function.Surjective l.extend :=
    LinearMap.surjective_of_injective (f := l.extend.toLinearMap) l.extend.injective
  refine ⟨LinearIsometryEquiv.ofSurjective l.extend hsurj, fun v => ?_⟩
  change l.extend (p.equivRange v : U) = _
  rw [LinearIsometry.extend_apply]
  exact congrArg q (p.equivRange.symm_apply_apply v)

@[expose] def zeroAnc : V →ₗᵢ[ℂ] Pair V where
  toLinearMap :=
    { toFun := fun x => PiLp.single 2 (β := fun _ : Fin 2 => V) 0 x
      map_add' := fun _ _ => by rw [PiLp.single_add]
      map_smul' := fun t x => by
        apply PiLp.ext
        intro j
        by_cases h : j = 0
        · subst j
          simp
        · simp [h] }
  norm_map' x := by
    change ‖(PiLp.single 2 (0 : Fin 2) x : Pair V)‖ = ‖x‖
    rw [PiLp.norm_single]

theorem zeroAnc_zero (x : V) : zeroAnc x 0 = x := by
  change (PiLp.single 2 (0 : Fin 2) x : Pair V) 0 = _
  rw [PiLp.single_eq_same]

theorem dilation [FiniteDimensional ℂ V] (F : Module.End ℂ V) (hf : ∀ x, ‖F x‖ ≤ ‖x‖) :
    ∃ u : Pair V ≃ₗᵢ[ℂ] Pair V, ∀ x, u (zeroAnc x) 0 = F x := by
  obtain ⟨B, hb⟩ := defect F hf
  let f : V →ₗ[ℂ] Pair V :=
    { toFun := fun v => WithLp.toLp 2 fun i : Fin 2 => if i = 0 then F v else B v
      map_add' := fun x y => by
        apply PiLp.ext
        intro i
        simp only [PiLp.add_apply, map_add]
        split <;> rfl
      map_smul' := fun c x => by
        apply PiLp.ext
        intro i
        simp only [PiLp.smul_apply, map_smul, RingHom.id_apply]
        split <;> rfl }
  have hn (v : V) : ‖f v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change ‖F v‖^2 + ‖B v‖^2 = _
    rw [hb]
    ring1
  let q : V →ₗᵢ[ℂ] Pair V := ⟨f, hn⟩
  obtain ⟨u, hu⟩ := extend_on zeroAnc q
  exact ⟨u, fun x => by rw [hu]; rfl⟩

end Dilation

/-! There are two fresh binary flags. The free branch stores its defect
on the outer flag. The inner flag belongs to the generator oracle. -/

abbrev Labels (m d : ℕ) := (Fin m ⊕ (Fin m × Fin d)) ⊕ Fin m
abbrev Work (E : Type*) (m d : ℕ) := Pair (History (Pair E) m d)

section Unitary
variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

@[expose] def each (I : Type*) [Fintype I] (f : V →ₗᵢ[ℂ] W) :
    (PiLp 2 fun _ : I => V) →ₗᵢ[ℂ] (PiLp 2 fun _ : I => W) where
  toLinearMap :=
    { toFun := fun z => WithLp.toLp 2 fun i => f (z i)
      map_add' := fun x y => by
        apply PiLp.ext
        intro i
        exact map_add f (x i) (y i)
      map_smul' := fun c x => by
        apply PiLp.ext
        intro i
        exact map_smul f c (x i) }
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply sum_congr rfl
    intro i _
    exact congrArg (fun r : ℝ => r^2) (f.norm_map (z i))

@[expose] def pad (m d : ℕ) : Pair (History E m d) →ₗᵢ[ℂ] Work E m d :=
  each (Fin 2) (each (Labels m d) zeroAnc)

@[expose] def signal (m d : ℕ) : History E m d →ₗᵢ[ℂ] Work E m d :=
  (pad m d).comp zeroAnc

theorem signal_at (x : History E m d) (k : Labels m d) :
    signal m d x 0 k = zeroAnc (x k) := by
  change zeroAnc (zeroAnc x 0 k) = _
  rw [zeroAnc_zero]

/-- A unitary that prepares the free contraction, leaving the inner flag clean. -/
theorem before_exists [FiniteDimensional ℂ E] (F : Module.End ℂ (History E m d))
    (hf : ∀ z, ‖F z‖ ≤ ‖z‖) :
    ∃ B : Work E m d ≃ₗᵢ[ℂ] Work E m d,
      ∀ z k, B (signal m d z) 0 k = zeroAnc (F z k) := by
  obtain ⟨u, hu⟩ := dilation F hf
  obtain ⟨B, hB⟩ := extend_on (pad m d) ((pad m d).comp u.toLinearIsometry)
  refine ⟨B, fun z k => ?_⟩
  change B (pad m d (zeroAnc z)) 0 k = _
  rw [hB]
  change zeroAnc (u (zeroAnc z) 0 k) = _
  rw [hu]

/-- Tensor one oracle with the identity on the outer flag and history labels. -/
@[expose] def parallelOracle (m d : ℕ) (o : Pair E ≃ₗᵢ[ℂ] Pair E) :
    Work E m d ≃ₗᵢ[ℂ] Work E m d :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin 2 =>
    LinearIsometryEquiv.piLpCongrRight 2 fun _ : Labels m d => o

end Unitary

section Interface
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [InnerProductSpace ℂ V] [IsScalarTower ℝ ℂ V]

@[expose] def asReal (u : V ≃ₗᵢ[ℂ] V) : V ≃ₗᵢ[ℝ] V where
  toLinearEquiv := u.toLinearEquiv.restrictScalars ℝ
  norm_map' := u.norm_map

@[expose] def readFlags : Work E m d →ₗ[ℝ] History E m d where
  toFun z := WithLp.toLp 2 fun k => z 0 k 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem read_contract (z : Work E m d) : ‖readFlags z‖ ≤ ‖z‖ := by
  apply le_trans _ (PiLp.norm_apply_le z 0)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact sum_le_sum fun k _ =>
    pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (z 0 k) 0) 2

@[expose] def ports (B : Fin 4 → Work E m d ≃ₗᵢ[ℂ] Work E m d) :
    Ports (History E m d) (Work E m d) where
  put :=
    { toLinearMap := (signal m d).toLinearMap.restrictScalars ℝ
      norm_map' := (signal m d).norm_map }
  get := readFlags
  retract x := by
    apply PiLp.ext
    intro k
    change signal m d x 0 k 0 = x k
    rw [signal_at, zeroAnc_zero]
  contract := read_contract
  before i := asReal (B i)
  after _ := .refl _ _

/-- A generator block encoding at scale α. -/
@[expose] def Oracle (α : ℝ) (H : Module.End ℝ E) (o : Pair E ≃ₗᵢ[ℂ] Pair E) : Prop :=
  ∀ x, α • o (zeroAnc x) 0 = H x

@[expose] def call (m d : ℕ) (o : Pair E ≃ₗᵢ[ℂ] Pair E) :
    Work E m d ≃ₗᵢ[ℝ] Work E m d := asReal (parallelOracle m d o)

end Interface

section Oracle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E]

omit [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem free_other {i : Fin 4} (hi : i ≠ 1) (H : Module.End ℝ E) (x : Rows E) :
    free s m d τ α i x = (piece s m d (clock m) τ H x i).pack m d := by
  apply PiLp.ext
  intro k
  rcases k with ((k | ⟨k,j⟩) | k) <;>
    simp only [free, piece, hi, ↓reduceIte, L]

omit [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem free_query (H : Module.End ℝ E) (x : Rows E) (k : Labels m d) :
    H (free s m d τ α 1 x k) = α • (piece s m d (clock m) τ H x 1).pack m d k := by
  rcases k with ((k | ⟨k,j⟩) | k)
  · simp [free, piece, Rows.pack]
  · have hsub (u v : E) : u - v - u = -v := by abel
    cases s <;> simp only [free, piece, one_ne_zero, ↓reduceIte, L, Rows.pack,
      PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, auxRow, hsub, LinearMap.smul_apply,
      one_apply_eq_self, map_smul, map_neg, smul_neg, smul_comm α]
  · simp [free, piece, Rows.pack]

/-- The four unitary gates are chosen before H and the generator oracle.
Any unitary with the specified signal block can then be used. -/
theorem primitives [FiniteDimensional ℂ E] (hm : 1 ≤ m) (hd : 1 ≤ d) (ht : 0 < τ)
    (ha : 0 < α) (hs : τ * α ≤ budget s) :
    ∃ B : Fin 4 → Work E m d ≃ₗᵢ[ℂ] Work E m d,
      ∀ (H : Module.End ℝ E) (o : Pair E ≃ₗᵢ[ℂ] Pair E), Oracle α H o →
        Primitives s (clock m) τ H (ports B) (call m d o) := by
  choose F hF hx using (branch_map (E := E) hm hd ht ha hs)
  choose B hB using fun i => before_exists (F i) (hF i)
  refine ⟨B, fun H o ho x i => ?_⟩
  apply PiLp.ext
  intro k
  have he : weight s i • (F i (x.pack m d)) k = free s m d τ α i x k :=
    congrArg (fun v : History E m d => v k) (hx i x)
  by_cases hi : i = 1
  · subst i
    rw [query, ite_eq_left rfl]
    change weight s 1 • o (B 1 (signal m d (x.pack m d)) 0 k) 0 = _
    have hz (v : E) : o (zeroAnc v) 0 = α⁻¹ • H v := by
      rw [← ho, inv_smul_smul₀ ha.ne']
    rw [hB, hz, smul_comm (weight s 1), ← map_smul, he, free_query, inv_smul_smul₀ ha.ne']
  · rw [query, ite_eq_right hi]
    change weight s i • B i (signal m d (x.pack m d)) 0 k 0 = _
    rw [hB, zeroAnc_zero, he, free_other hi H]

end Oracle

theorem oracle_exists [NeZero n] (N : ℕ) (hD : 0 < D)
    (hδ : 0 < GridSpectrum.gap n D a) (R : ℝ) :
    ∃ o : Pair (Lift ℂ n N) ≃ₗᵢ[ℂ] Pair (Lift ℂ n N),
      Oracle (normalization n N D a R) (G n N hD a R) o := by
  let t := normalization n N D a R
  let A := LiftedGenerator.complexH (n := n) (N := N) hD a (Real.sqrt R)
  obtain ⟨ht, hn⟩ := normalized N hD hδ R
  have hA (x) : A x = G n N hD a R x := LiftedGenerator.complexH_apply hD a _ x
  have hs (x : Lift ℂ n N) : ‖(t⁻¹ • A) x‖ ≤ ‖x‖ := by
    rw [LinearMap.smul_apply, hA, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le,
      inv_mul_le_iff₀ ht]
    exact hn x
  obtain ⟨o, ho⟩ := dilation (t⁻¹ • A) hs
  refine ⟨o, fun x => ?_⟩
  rw [ho, LinearMap.smul_apply, show t = normalization n N D a R from rfl,
    smul_inv_smul₀ ht.ne', hA]

/-! An explicit complex signal isometry and its adjoint. This identifies
the real-linear row representation with an ordinary unitary compression. -/

section Compression
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E]

@[expose] def input (s : Scheme) (m d : ℕ) :
    History E m d →ₗᵢ[ℂ] Channels (Work E m d) where
  toLinearMap :=
    { toFun := fun z => WithLp.toLp 2 fun i => amp s i • signal m d z
      map_add' := fun x y => by
        apply PiLp.ext
        intro i
        simp only [map_add, smul_add, PiLp.add_apply]
      map_smul' := fun c x => by
        apply PiLp.ext
        intro i
        simp only [map_smul, smul_comm c, PiLp.smul_apply, RingHom.id_apply] }
  norm_map' z := (prepare s (ports (fun _ => .refl ℂ (Work E m d)))).norm_map z

/-- Exactly one controlled use of o, on selector 1. -/
@[expose] def unitary (B : Fin 4 → Work E m d ≃ₗᵢ[ℂ] Work E m d)
    (o : Pair E ≃ₗᵢ[ℂ] Pair E) : Channels (Work E m d) ≃ₗᵢ[ℂ] Channels (Work E m d) :=
  (LinearIsometryEquiv.piLpCongrRight 2 B).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 4 =>
      if i = 1 then parallelOracle m d o else .refl _ _)

omit [InnerProductSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem signal_inner (x : History E m d) (z : Work E m d) :
    inner ℂ (signal m d x) z = ∑ k, inner ℂ (x k) (z 0 k 0) := by
  have ho : signal m d x 1 = 0 := by
    apply PiLp.ext
    intro k
    change zeroAnc ((PiLp.single 2 (0 : Fin 2) x : Pair (History E m d)) 1 k) = _
    rw [PiLp.single_eq_of_ne _ one_ne_zero, PiLp.zero_apply, map_zero]
    rfl
  rw [PiLp.inner_apply, Fin.sum_univ_two, ho, inner_zero_left, add_zero, PiLp.inner_apply]
  apply sum_congr rfl
  intro k _
  have hz : zeroAnc (x k) 1 = 0 := by
    change (PiLp.single 2 (0 : Fin 2) (x k) : Pair E) 1 = _
    rw [PiLp.single_eq_of_ne _ one_ne_zero]
  rw [signal_at, PiLp.inner_apply, Fin.sum_univ_two, zeroAnc_zero, hz, inner_zero_left, add_zero]

theorem readout_adjoint [FiniteDimensional ℂ E] (s : Scheme)
    (B : Fin 4 → Work E m d ≃ₗᵢ[ℂ] Work E m d) (z : Channels (Work E m d)) :
    readout s (ports B) z = (input s m d).toLinearMap.adjoint z := by
  apply ext_inner_left ℂ
  intro x
  rw [LinearMap.adjoint_inner_right]
  change inner ℂ x (∑ i, amp s i • readFlags (z i)) = inner ℂ (input s m d x) z
  rw [inner_sum, PiLp.inner_apply (𝕜 := ℂ) (input s m d x) z]
  apply sum_congr rfl
  intro i _
  change inner ℂ x (amp s i • readFlags (z i)) =
    inner ℂ (amp s i • signal m d x) (z i)
  rw [inner_smul_right_eq_smul, inner_smul_left_eq_star_smul, starRingEnd_apply, star_trivial, signal_inner,
    PiLp.inner_apply]
  rfl

theorem select_complex (B : Fin 4 → Work E m d ≃ₗᵢ[ℂ] Work E m d)
    (o : Pair E ≃ₗᵢ[ℂ] Pair E) (z : Channels (Work E m d)) :
    select (ports B) (call m d o) z = unitary B o z := by
  apply PiLp.ext
  intro i
  change query (call m d o) i (asReal (B i) (z i)) =
    (if i = 1 then parallelOracle m d o else LinearIsometryEquiv.refl ℂ _) (B i (z i))
  unfold query
  split <;> rfl

theorem compression [FiniteDimensional ℂ E] (s : Scheme)
    (B : Fin 4 → Work E m d ≃ₗᵢ[ℂ] Work E m d) (o : Pair E ≃ₗᵢ[ℂ] Pair E)
    (z : History E m d) :
    decoded s (ports B) (call m d o) z =
      scale s • (input s m d).toLinearMap.adjoint (unitary B o (input s m d z)) := by
  rw [decoded_apply, select_complex, readout_adjoint]
  rfl

end Compression

section Conclusion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]

/-- The statement in terms of the complex block P†UP. The continuous
equivalence e uses the underlying real space of the complex history.
Its action is exactly the complex-linear compression, with the same norm. -/
@[expose] def Conclusion (s : Scheme) (R : ℝ) (N : ℕ) (τ : ℝ) (H : Module.End ℝ E)
    (B : Fin 4 → Work E m d ≃ₗᵢ[ℂ] Work E m d) (o : Pair E ≃ₗᵢ[ℂ] Pair E) : Prop :=
  ∃ e : History E m d ≃L[ℝ] History E m d,
    (∀ z, e z = scale s • (input s m d).toLinearMap.adjoint (unitary B o (input s m d z))) ∧
    Represents s (clock m) τ H e ∧
    1 ≤ ‖e.toContinuousLinearMap‖ ∧ ‖e.toContinuousLinearMap‖ ≤ scale s ∧
    scale s ≤ 30 ∧
    1 ≤ inverseNorm e / ((m : ℝ) * clockCost (clock m) m) ∧
    inverseNorm e / ((m : ℝ) * clockCost (clock m) m) ≤ upper s (liftCost R N) ∧
    (m : ℝ) * clockCost (clock m) m ≤ ‖e.toContinuousLinearMap‖ * inverseNorm e ∧
    ‖e.toContinuousLinearMap‖ * inverseNorm e ≤
      (30 * 72 * Real.sqrt (1 / (1 - R))) * ((m : ℝ) * clockCost (clock m) m)

theorem to_conclusion {H : Module.End ℝ E}
    {B : Fin 4 → Work E m d ≃ₗᵢ[ℂ] Work E m d} {o : Pair E ≃ₗᵢ[ℂ] Pair E}
    (h : Result s R N τ H (ports B) (call m d o)) : Conclusion s R N τ H B o := by
  obtain ⟨e, he, rest⟩ := h
  refine ⟨e, fun z => ?_, rest⟩
  rw [he, ← compression, decoded_apply]

/-- The choice of gates precedes the quantifier over generator oracles. -/
@[expose] def Encoded (s : Scheme) (m d : ℕ) (τ α R : ℝ) (N : ℕ) (H : Module.End ℝ E) : Prop :=
  ∃ B : Fin 4 → Work E m d ≃ₗᵢ[ℂ] Work E m d,
    ∀ o : Pair E ≃ₗᵢ[ℂ] Pair E, Oracle α H o → Conclusion s R N τ H B o

theorem encode [Nontrivial E] [FiniteDimensional ℝ E] {H : Module.End ℝ E}
    (hR : 0 ≤ R) (hr : R < 1) (hN : 1 ≤ N)
    (hm : Mesh s T α Λ m d τ) (hT : 0 < T) (ha : 0 < α)
    (hn : ∀ z, ‖H z‖ ≤ α * ‖z‖)
    (hb : TaylorLocal.PowerBound ((τ / budget s) • H) (liftCost R N))
    {u : E} (hu : ‖u‖ = 1) (hHu : H u = 0) :
    Encoded s m d τ α R N H := by
  obtain ⟨hm1, hd, ht, hs⟩ := mesh_bounds hm hT ha
  obtain ⟨B, hB⟩ := primitives (E := E) hm1 hd ht ha hs
  exact ⟨B, fun o ho => to_conclusion (from_power hR hr hN hm hT ha hn hb hu hHu (hB H o ho))⟩

end Conclusion

/-- On any specified manuscript mesh, all analytic and encoding premises
follow from the concrete lift. The fixed gates work for every correct
generator oracle. Existence of such an oracle is proved separately. -/
theorem on_manuscript_mesh [NeZero n] [NeZero N] (hD : 0 < D)
    (hδ : 0 < GridSpectrum.gap n D a) (hR : 0 ≤ R) (hr : R < 1)
    (hm : Mesh s T (normalization n N D a R) Λ m d τ) (hT : 0 < T) :
    Encoded s m d τ (normalization n N D a R) R N (G n N hD a R) := by
  obtain ⟨ha, hn⟩ := normalized N hD hδ R
  have hb : TaylorLocal.PowerBound ((τ / budget s) • G n N hD a R) (liftCost R N) := by
    rw [G, LiftedGenerator.H_eq_generator hD (Real.sqrt_nonneg R) hδ.le]
    exact ShiftedPower.power_on_mesh (GridSpectrum.gridSite n hD a) N hδ.le hR
      hm hT ha (LiftedGenerator.generator_bound hD hδ.le R)
  obtain ⟨hu, hHu⟩ := LiftedGenerator.stationary n N hD a (Real.sqrt R)
  exact encode hR hr (Nat.pos_of_ne_zero (NeZero.ne N)) hm hT ha hn hb hu hHu


theorem mesh_exists (s : Scheme) (T α Λ : ℝ) : ∃ m d τ, Mesh s T α Λ m d τ := by
  classical
  have hex : ∃ d, eligible s Λ d := by
    cases s with
    | taylor =>
      obtain ⟨j, hj⟩ := exists_nat_gt (40 * Λ)
      refine ⟨j+3, by omega, hj.le.trans ?_⟩
      exact Nat.cast_le.mpr ((show j ≤ j+3+1 by omega).trans (Nat.self_le_factorial _))
    | chebyshev =>
      obtain ⟨j, hj⟩ := exists_nat_gt (192 * Λ)
      have hpow : j+4 < 2^(j+4) := Nat.lt_two_pow_self
      refine ⟨2^(j+4), by omega, ⟨j+4, rfl⟩, hj.le.trans ?_⟩
      apply le_trans _ (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)))
      exact Nat.cast_le.mpr ((show j ≤ 2^(j+4) by omega).trans (Nat.self_le_factorial _))
  let k := ⌈T * α / budget s⌉₊
  exact ⟨k, Nat.find hex, T / (k : ℝ), rfl, ⟨Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩, rfl⟩

/-- Parameters in cmp:param and cmp:F. -/
@[expose] def order (R ε : ℝ) : ℕ := ⌈Real.log (8/ε) / Real.log (1/R)⌉₊

@[expose] def accuracy (R ε α₀ : ℝ) : ℝ :=
  liftCost R (order R ε) ^ 2 * (1+R) / (ε * α₀)

theorem order_pos {ε : ℝ} (hR : 0 < R) (hr : R < 1) (he : 0 < ε) (he1 : ε ≤ 1) :
    0 < order R ε := by
  apply Nat.ceil_pos.mpr
  exact div_pos (Real.log_pos ((one_lt_div he).mpr (by linarith only [he1])))
    (Real.log_pos ((one_lt_div hR).mpr hr))

/-- A mesh and its precise stage matrix for either scheme. -/
@[expose] def Solved (s : Scheme) (T α Λ R : ℝ) (N : ℕ) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] (H : Module.End ℝ E) : Prop :=
  ∃ m d τ, Mesh s T α Λ m d τ ∧ Encoded s m d τ α R N H

/-- Theorem 11.2 on the paper's orders and meshes. A single normalized
generator oracle suffices for both stage systems. The estimates hold for
any value of the overlap parameter α₀, in particular
the manuscript's positive lower bound on the initial overlap. -/
theorem theorem11_2 [NeZero n] {ε : ℝ} (hD : 0 < D)
    (hδ : 0 < GridSpectrum.gap n D a) (hR : 0 < R) (hr : R < 1)
    (hT : 0 < T) (he : 0 < ε) (he1 : ε ≤ 1) (α₀ : ℝ) :
    let K := order R ε
    let A := normalization n K D a R
    let H := G n K hD a R
    let L := accuracy R ε α₀
    (∃ o : Pair (Lift ℂ n K) ≃ₗᵢ[ℂ] Pair (Lift ℂ n K), Oracle A H o) ∧
      Solved .taylor T A L R K H ∧ Solved .chebyshev T A L R K H := by
  intro K A H L
  let : NeZero K := ⟨(order_pos hR hr he he1).ne'⟩
  have both (s : Scheme) : Solved s T A L R K H := by
    obtain ⟨m, d, τ, hm⟩ := mesh_exists s T A L
    exact ⟨m, d, τ, hm, on_manuscript_mesh hD hδ hR.le hr hm hT⟩
  exact ⟨oracle_exists K hD hδ R, both .taylor, both .chebyshev⟩

theorem taylor_constants (C : ℝ) :
    scale .taylor = 8 ∧ upper .taylor C = Real.sqrt (1 + 46 * C^2 / 3) := ⟨rfl, rfl⟩

theorem chebyshev_constants (C : ℝ) :
    scale .chebyshev = 30 ∧ upper .chebyshev C = 72 * C := ⟨rfl, rfl⟩

#print axioms Result
#print axioms from_power
#print axioms G
#print axioms normalization
#print axioms normalized
#print axioms block_sq
#print axioms taylor_finish
#print axioms profile_bound
#print axioms endpoint_weight
#print axioms dyadic_diag
#print axioms shift_coeff
#print axioms query_row
#print axioms free
#print axioms positive_weight
#print axioms physical
#print axioms diagonal_bound
#print axioms query_bound
#print axioms edge_bound
#print axioms copies
#print axioms copy_bound
#print axioms free_norm
#print axioms mix
#print axioms mix_pack
#print axioms free_mix
#print axioms branch_map
#print axioms Pair
#print axioms defect
#print axioms extend_on
#print axioms zeroAnc
#print axioms zeroAnc_zero
#print axioms dilation
#print axioms Labels
#print axioms Work
#print axioms each
#print axioms pad
#print axioms signal
#print axioms signal_at
#print axioms before_exists
#print axioms parallelOracle
#print axioms asReal
#print axioms readFlags
#print axioms read_contract
#print axioms ports
#print axioms Oracle
#print axioms call
#print axioms free_other
#print axioms free_query
#print axioms primitives
#print axioms oracle_exists
#print axioms input
#print axioms unitary
#print axioms signal_inner
#print axioms readout_adjoint
#print axioms select_complex
#print axioms compression
#print axioms Conclusion
#print axioms to_conclusion
#print axioms Encoded
#print axioms encode
#print axioms on_manuscript_mesh
#print axioms mesh_exists
#print axioms order
#print axioms accuracy
#print axioms order_pos
#print axioms Solved
#print axioms theorem11_2
#print axioms taylor_constants
#print axioms chebyshev_constants

end
end
end FisherKPP.Theorem11_2
