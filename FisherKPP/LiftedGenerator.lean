module

public import FisherKPP.GridSpectrum

/-!
# The finite ordered lift and its stationary mode for Theorem 11.2
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.ShiftedPower FisherKPP.GridSpectrum

namespace FisherKPP.LiftedGenerator
public section
noncomputable section

variable {n N m : ℕ} {D a c δ R : ℝ}
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The Hilbert sum of the full ordered degrees 1 through N. -/
abbrev Lift (W : Type*) (n N : ℕ) :=
  PiLp 2 (fun i : Fin N => Tensor W n (i.val + 1))

/-- The unshifted degree-preserving term. -/
@[expose] def diagPart (S : Site W n δ) : Module.End ℝ (Lift W n N) where
  toFun z := WithLp.toLp 2 fun i => tensorDiagonal S i.val (z i)
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, map_add]
  map_smul' t x := by
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply, RingHom.id_apply, map_smul]

/-- The degree-lowering term sends degree j+1 to degree j by summing
the j ordered equal-pair restrictions with coefficient −cδ = −γβ. -/
@[expose] def upperPart (c δ : ℝ) : Module.End ℝ (Lift W n N) where
  toFun z := WithLp.toLp 2 fun i =>
    ∑ j, if i.val+1 = j.val then adjacent c δ i.val j.val (z j) else 0
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, map_add, ite_add_zero, sum_add_distrib]
  map_smul' t x := by
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum, smul_ite, smul_zero]

theorem diag_apply (S : Site W n δ) (z : Lift W n N) (i : Fin N) :
    diagPart S z i = tensorDiagonal S i.val (z i) := rfl

theorem upper_apply (c δ : ℝ) (z : Lift W n N) (i : Fin N) :
    upperPart c δ z i =
      ∑ j, if i.val+1 = j.val then adjacent c δ i.val j.val (z j) else 0 := rfl

theorem upper_next (c δ : ℝ) (z : Lift W n N) (i : Fin N) (hi : i.val+1 < N) :
    upperPart c δ z i = tensorUpper c δ (i.val+1) (z ⟨i.val+1, hi⟩) := by
  rw [upper_apply, sum_eq_single_of_mem ⟨i.val+1, hi⟩ (mem_univ _)]
  · rw [ite_eq_left rfl, adjacent, dite_eq_left rfl]
  · intro j _ hj
    exact ite_eq_right (fun h => hj (Fin.ext h.symm))

theorem upper_last (c δ : ℝ) (z : Lift W n N) (i : Fin N) (hi : i.val+1 = N) :
    upperPart c δ z i = 0 := by
  rw [upper_apply]
  exact sum_eq_zero fun j _ => ite_eq_right (by omega)

section Grid
variable [NeZero n]

/-- A_c with the Dirichlet grid of eq:grid and truncation after degree N. -/
@[expose] def A (hD : 0 < D) (a c : ℝ) : Module.End ℝ (Lift W n N) :=
  diagPart (gridSite n hD a) + upperPart c (gap n D a)

/-- The same scalar δ shifts each degree. -/
@[expose] def H (hD : 0 < D) (a c : ℝ) : Module.End ℝ (Lift W n N) :=
  A hD a c + gap n D a • (1 : Module.End ℝ (Lift W n N))

theorem H_apply (hD : 0 < D) (a c : ℝ) (z : Lift W n N) :
    H hD a c z = A hD a c z + gap n D a • z := rfl

theorem H_row (hD : 0 < D) (a c : ℝ) (z : Lift W n N) (i : Fin N) :
    H hD a c z i = tensorDiagonal (gridSite n hD a) i.val (z i) +
      gap n D a • z i + upperPart c (gap n D a) z i := by
  rw [H_apply, A, LinearMap.add_apply, PiLp.add_apply, PiLp.add_apply,
    PiLp.smul_apply, diag_apply, add_right_comm]

/-- Identification with the operator in ShiftedPower.ordered_power. -/
theorem H_eq_generator (hD : 0 < D) (hc : 0 ≤ c) (hδ : 0 ≤ gap n D a) :
    H (W := W) (n := n) (N := N) hD a c =
      generator (ordered (gridSite n hD a) N hc hδ) := by
  apply LinearMap.ext
  intro z
  apply PiLp.ext
  intro i
  rw [H_row]
  rfl

end Grid

/-! The degree-one injection is an isometry even with dependent
block dimensions. A word of length one is evaluated at its only position. -/

@[expose] def letter (n : ℕ) : Fin n ≃ Word n 1 where
  toFun i := fun _ => i
  invFun w := w 0
  left_inv _ := rfl
  right_inv w := by
    funext i
    exact congrArg w (Subsingleton.elim _ _)

@[expose] def degreeOne : Sites W n ≃ₗᵢ[ℝ] Tensor W n 1 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ W (letter n)

theorem degreeOne_apply (v : Sites W n) (w : Word n 1) :
    degreeOne v w = v (w 0) := rfl

theorem first_fiber (v : Sites W n) (w : Word n 0) :
    fiber 0 w (degreeOne v) = v := by
  apply PiLp.ext
  intro i
  change degreeOne v (insertAt n 0 (i,w)) = _
  rw [degreeOne_apply]
  exact congrArg (fun j => v j) (Fin.insertNth_apply_same (α := fun _ : Fin 1 => Fin n) 0 i w)

theorem first_diagonal (S : Site W n δ) (v : Sites W n) :
    tensorDiagonal S 0 (degreeOne v) = degreeOne (S.op v) := by
  rw [tensorDiagonal, Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  apply PiLp.ext
  intro w
  change S.op (fiber 0 ((insertAt n 0).symm w).2 (degreeOne v)) (w 0) = _
  rw [first_fiber, degreeOne_apply]

/-- Injection into a chosen block of the orthogonal sum. -/
@[expose] def injectBlock (i : Fin N) : Tensor W n (i.val+1) →ₗᵢ[ℝ] Lift W n N where
  toLinearMap :=
    { toFun := fun x => PiLp.single 2 (β := fun j : Fin N => Tensor W n (j.val+1)) i x
      map_add' := fun x y => by rw [PiLp.single_add]
      map_smul' := fun t x => by
        apply PiLp.ext
        intro j
        by_cases h : j = i
        · subst j
          simp
        · simp [h] }
  norm_map' x := by
    change ‖(PiLp.single 2 i x : Lift W n N)‖ = ‖x‖
    rw [PiLp.norm_single]

theorem inject_same (i : Fin N) (v : Tensor W n (i.val+1)) :
    injectBlock i v i = v := by
  change (PiLp.single 2 i v : Lift W n N) i = v
  rw [PiLp.single_eq_same]

theorem inject_other {i j : Fin N} (h : j ≠ i) (v : Tensor W n (i.val+1)) :
    injectBlock i v j = 0 := by
  change (PiLp.single 2 i v : Lift W n N) j = 0
  rw [PiLp.single_eq_of_ne _ h]

section First
variable [NeZero N]

/-- Insert the site register into the first block and zero all higher blocks. -/
@[expose] def J (N : ℕ) [NeZero N] : Sites W n →ₗᵢ[ℝ] Lift W n N :=
  (injectBlock (0 : Fin N)).comp degreeOne.toLinearIsometry

theorem J_first (v : Sites W n) : J N v 0 = degreeOne v :=
  inject_same (0 : Fin N) (degreeOne v)

theorem J_higher (v : Sites W n) {i : Fin N} (hi : i ≠ 0) : J N v i = 0 :=
  inject_other hi (degreeOne v)

theorem J_norm (N : ℕ) [NeZero N] (v : Sites W n) : ‖J N v‖ = ‖v‖ :=
  (J N).norm_map v

/-- Projection Π₁ recovers the site register. -/
@[expose] def project : Lift W n N →ₗ[ℝ] Sites W n where
  toFun z := degreeOne.symm (z 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem project_J (N : ℕ) [NeZero N] (v : Sites W n) : project (J N v) = v := by
  change degreeOne.symm (J N v 0) = v
  rw [J_first, LinearIsometryEquiv.symm_apply_apply]

theorem project_norm (z : Lift W n N) : ‖project z‖ ≤ ‖z‖ := by
  change ‖degreeOne.symm (z 0)‖ ≤ _
  exact (degreeOne.symm.norm_map (z 0)).trans_le (PiLp.norm_apply_le z 0)

theorem diag_first (S : Site W n δ) (v : Sites W n) :
    diagPart S (J N v) = J N (S.op v) := by
  apply PiLp.ext
  intro i
  rw [diag_apply]
  by_cases hi : i = 0
  · subst i
    rw [J_first, J_first]
    exact first_diagonal S v
  · rw [J_higher v hi, map_zero, J_higher _ hi]

theorem upper_first (c δ : ℝ) (v : Sites W n) :
    upperPart c δ (J N v) = 0 := by
  apply PiLp.ext
  intro i
  rw [upper_apply]
  apply sum_eq_zero
  intro j _
  by_cases hj : j = 0
  · subst j
    simp
  · simp [J_higher v hj]

variable [NeZero n]

theorem A_first (hD : 0 < D) (a c : ℝ) (v : Sites W n) :
    A hD a c (J N v) = J N (grid D a v) := by
  rw [A, LinearMap.add_apply, diag_first, upper_first, add_zero]
  rfl

/-- The first-column identity required by Stages.on_mesh. -/
theorem first_column (hD : 0 < D) (a c : ℝ) (v : Sites W n) :
    H hD a c (J N v) = J N (grid D a v + gap n D a • v) := by
  rw [H_apply, A_first, map_add, map_smul]

end First

section Stationary
variable [NeZero n] [NeZero N]

/-- Real principal mode of the shifted lift. -/
theorem real_stationary (n N : ℕ) [NeZero n] [NeZero N] (hD : 0 < D) (a c : ℝ) :
    ‖J N (mode (0 : Fin n))‖ = 1 ∧ H hD a c (J N (mode (0 : Fin n))) = 0 :=
  shifted_principal (J N) (H hD a c) D a (first_column hD a c)

/-- The paper's u_* on the full complex direct sum. -/
@[expose] def starMode (n N : ℕ) [NeZero n] [NeZero N] : Lift ℂ n N :=
  J N (complexMode (0 : Fin n))

theorem star_first (n N : ℕ) [NeZero n] [NeZero N] :
    project (starMode n N) = complexMode (0 : Fin n) :=
  project_J N _

theorem star_higher (n : ℕ) [NeZero n] {i : Fin N} (hi : i ≠ 0) :
    starMode n N i = 0 := J_higher _ hi

theorem unshifted_mode (n N : ℕ) [NeZero n] [NeZero N] (hD : 0 < D) (a c : ℝ) :
    A hD a c (starMode n N) = (-gap n D a) • starMode n N := by
  rw [starMode, A_first, (complex_principal n D a).2, map_smul]

theorem stationary (n N : ℕ) [NeZero n] [NeZero N] (hD : 0 < D) (a c : ℝ) :
    ‖starMode n N‖ = 1 ∧ H hD a c (starMode n N) = 0 :=
  FisherKPP.Stages.shifted_mode (J N) (grid D a) (gap n D a)
    (complexMode (0 : Fin n)) (complex_principal n D a).1
    (complex_principal n D a).2 (first_column hD a c)

/-- The variational smallest singular value used by Lemma 11.1c. -/
theorem sigma_min_zero (n N : ℕ) [NeZero n] [NeZero N] (hD : 0 < D) (a c : ℝ) :
    InverseBounds.sigmaMin (H (W := ℂ) (n := n) (N := N) hD a c) = 0 := by
  obtain ⟨hu, hHu⟩ := stationary n N hD a c
  exact FisherKPP.Stages.sigma_zero hu hHu

end Stationary

/-! Normalization of the generator. We bound each site operator by
λ = 4h − a using the verified sine transform. The same bound holds
on every fiber of each ordered tensor space. -/

@[expose] def siteScale (n : ℕ) (D a : ℝ) : ℝ := 4 * meshRate D n - a

theorem rate_lower (hD : 0 < D) (a : ℝ) (k : Fin n) :
    -siteScale n D a ≤ rate D a k := by
  have h : 0 ≤ 4 * meshRate D n := by unfold meshRate; positivity
  rw [siteScale, neg_sub, rate]
  exact sub_le_sub_left (mul_le_of_le_one_right h (Real.sin_sq_le_one _)) _

section Scale
variable [NeZero n]

theorem gap_le_scale (hD : 0 < D) (a : ℝ) :
    gap n D a ≤ siteScale n D a := by
  rw [gap, neg_le]
  exact rate_lower hD a 0

theorem grid_norm (hD : 0 < D) (hδ : 0 ≤ gap n D a) (x : Sites W n) :
    ‖grid D a x‖ ≤ siteScale n D a * ‖x‖ := by
  have hs := hδ.trans (gap_le_scale hD a)
  apply le_of_sq_le_sq _ (mul_nonneg hs (norm_nonneg _))
  rw [norm_energy, mul_pow, norm_energy x, mul_sum]
  apply sum_le_sum
  intro k _
  have hb : |rate D a k| ≤ siteScale n D a :=
    abs_le.mpr ⟨rate_lower hD a k,
      (rate_top hD a k).trans ((neg_nonpos.mpr hδ).trans hs)⟩
  rw [diagonalize, norm_smul, Real.norm_eq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) 2

end Scale

private theorem norm_fibers (i : Fin (m+1)) (z : Tensor W n (m+1)) :
    ‖z‖^2 = ∑ w : Word n m, ‖fiber i w z‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← Equiv.sum_comp (insertAt n i), Fintype.sum_prod_type_right]
  simp only [PiLp.norm_sq_eq_of_L2]
  rfl

private theorem apply_fiber (S : Site W n δ) (i : Fin (m+1)) (w : Word n m)
    (z : Tensor W n (m+1)) : fiber i w (inSlot S i z) = S.op (fiber i w z) := by
  apply PiLp.ext
  intro b
  let e := insertAt n i
  change S.op (fiber i (e.symm (e (b,w))).2 z) (e.symm (e (b,w))).1 = _
  rw [e.symm_apply_apply]

theorem slot_norm (S : Site W n δ) {L : ℝ} (hL : 0 ≤ L)
    (hS : ∀ x, ‖S.op x‖ ≤ L * ‖x‖) (i : Fin (m+1)) (z : Tensor W n (m+1)) :
    ‖inSlot S i z‖ ≤ L * ‖z‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hL (norm_nonneg _))
  rw [norm_fibers i, mul_pow, norm_fibers i z, mul_sum]
  apply sum_le_sum
  intro w _
  rw [apply_fiber, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hS _) 2

theorem degree_norm (S : Site W n δ) {L : ℝ} (hL : 0 ≤ L)
    (hS : ∀ x, ‖S.op x‖ ≤ L * ‖x‖) (z : Tensor W n (m+1)) :
    ‖tensorDiagonal S m z‖ ≤ ((m:ℝ)+1) * L * ‖z‖ := by
  rw [tensorDiagonal, LinearMap.sum_apply]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (fun i _ => slot_norm S hL hS i z)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ, mul_assoc]

theorem diag_norm (S : Site W n δ) {L : ℝ} (hL : 0 ≤ L)
    (hS : ∀ x, ‖S.op x‖ ≤ L * ‖x‖) (z : Lift W n N) :
    ‖diagPart S z‖ ≤ (N:ℝ) * L * ‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, mul_sum]
  apply sum_le_sum
  intro i _
  rw [diag_apply, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (degree_norm S hL hS (z i)).trans
  have hi : (i.val:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi hL) (norm_nonneg _)

/-- Each source block feeds at most one output row. -/
private theorem one_target (j : Fin N) (b : ℝ) (hb : 0 ≤ b) :
    (∑ i : Fin N, if i.val+1 = j.val then b else 0) ≤ b := by
  by_cases h : ∃ i : Fin N, i.val+1 = j.val
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ i), ite_eq_left hi]
    intro l _ hl
    exact ite_eq_right (fun he => hl (Fin.ext (by omega)))
  · rw [sum_eq_zero (fun i _ => ite_eq_right (fun he => h ⟨i, he⟩))]
    exact hb

/-- Orthogonality of the output degrees avoids any extra factor of √N. -/
theorem upper_norm (hc : 0 ≤ c) (hδ : 0 ≤ δ) (z : Lift W n N) :
    ‖upperPart c δ z‖ ≤ (N:ℝ)*c*δ*‖z‖ := by
  let b (j : Fin N) := ((N:ℝ)*c*δ*‖z j‖)^2
  have row (i : Fin N) : ‖upperPart c δ z i‖^2 ≤
      ∑ j : Fin N, if i.val+1 = j.val then b j else 0 := by
    have hp (j : Fin N) (_ : j ∈ univ) :
        0 ≤ if i.val+1 = j.val then b j else 0 := by
      split
      · exact sq_nonneg _
      · exact le_rfl
    by_cases hi : i.val+1 < N
    · let j : Fin N := ⟨i.val+1, hi⟩
      apply le_trans _ (single_le_sum hp (mem_univ j))
      rw [ite_eq_left (show i.val+1 = j.val from rfl), upper_next c δ z i hi]
      have he : ((i.val+1:ℕ):ℝ) ≤ N := Nat.cast_le.mpr hi.le
      have hc' := mul_le_mul_of_nonneg_right he hc
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (tensor_coupling hc hδ _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hδ) (norm_nonneg _))
    · rw [upper_last c δ z i (by omega), norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact sum_nonneg hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  apply (sum_le_sum (fun i _ => row i)).trans
  rw [sum_comm, mul_pow, PiLp.norm_sq_eq_of_L2, mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_pow]
  exact one_target j (b j) (sq_nonneg _)

/-- α_H from cmp:param. -/
@[expose] def alpha (n N : ℕ) [NeZero n] (D a c : ℝ) : ℝ :=
  N * (siteScale n D a + c * gap n D a) + gap n D a

section Estimates
variable [NeZero n]

theorem alpha_pos (N : ℕ) (hD : 0 < D) (hc : 0 ≤ c) (hδ : 0 < gap n D a) :
    0 < alpha n N D a c := by
  have hl := hδ.trans_le (gap_le_scale hD a)
  unfold alpha
  positivity

theorem norm_A (hD : 0 < D) (hc : 0 ≤ c) (hδ : 0 ≤ gap n D a) (z : Lift W n N) :
    ‖A hD a c z‖ ≤ (N:ℝ) * (siteScale n D a + c * gap n D a) * ‖z‖ := by
  have hd := diag_norm (gridSite n hD a) (hδ.trans (gap_le_scale hD a))
    (grid_norm hD hδ) z
  rw [A, LinearMap.add_apply]
  exact (norm_add_le _ _).trans
    ((add_le_add hd (upper_norm hc hδ z)).trans_eq (by ring1))

/-- Pointwise normalization in the form required by ShiftedPower.power_on_mesh. -/
theorem norm_H (hD : 0 < D) (hc : 0 ≤ c) (hδ : 0 ≤ gap n D a) (z : Lift W n N) :
    ‖H hD a c z‖ ≤ alpha n N D a c * ‖z‖ := by
  rw [H_apply, alpha, add_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add (norm_A hD hc hδ z)
  exact le_of_eq (by rw [norm_smul, Real.norm_of_nonneg hδ])

/-- The normalization for c = √R applied directly to the earlier generator. -/
theorem generator_bound (hD : 0 < D) (hδ : 0 ≤ gap n D a) (R : ℝ) (z : Lift W n N) :
    ‖generator (ordered (gridSite n hD a) N (Real.sqrt_nonneg R) hδ) z‖ ≤
      alpha n N D a (Real.sqrt R) * ‖z‖ := by
  rw [← H_eq_generator]
  exact norm_H hD (Real.sqrt_nonneg R) hδ z

end Estimates

/-! The complex-linear matrix acting on the same ordered coordinates.
The real-linear version above is used in the earlier stage lemmas. -/

section Complex
variable [NeZero n]

private theorem slot_complex (hD : 0 < D) (a : ℝ) (i : Fin (m+1))
    (s : ℂ) (x : Tensor ℂ n (m+1)) :
    inSlot (gridSite n hD a) i (s • x) = s • inSlot (gridSite n hD a) i x := by
  apply PiLp.ext
  intro w
  let p := (insertAt n i).symm w
  change grid D a (fiber i p.2 (s • x)) p.1 = s • grid D a (fiber i p.2 x) p.1
  have hf : fiber i p.2 (s • x) = s • fiber i p.2 x := rfl
  rw [hf, grid, action_complex]
  rfl

omit [NeZero n] in
private theorem adjacent_complex (c δ : ℝ) (i j : ℕ) (s : ℂ)
    (x : Tensor ℂ n (j+1)) :
    adjacent c δ i j (s • x) = s • adjacent c δ i j x := by
  by_cases h : j = i+1
  · subst j
    have hp (k : Fin (i+1)) : restrictPair k (s • x) = s • restrictPair k x := rfl
    rw [adjacent, dite_eq_left rfl]
    simp only [tensorUpper, LinearMap.smul_apply, LinearMap.sum_apply, hp,
      ← Finset.smul_sum, smul_comm s]
  · simp [adjacent, h]

theorem A_complex (hD : 0 < D) (a c : ℝ) (s : ℂ) (z : Lift ℂ n N) :
    A hD a c (s • z) = s • A hD a c z := by
  apply PiLp.ext
  intro i
  simp only [A, LinearMap.add_apply, PiLp.add_apply, diag_apply, upper_apply,
    PiLp.smul_apply, tensorDiagonal, LinearMap.sum_apply, slot_complex,
    adjacent_complex, smul_add, Finset.smul_sum, smul_ite, smul_zero]

@[expose] def complexA (hD : 0 < D) (a c : ℝ) : Module.End ℂ (Lift ℂ n N) where
  toFun := A hD a c
  map_add' := map_add (A hD a c)
  map_smul' := A_complex hD a c

@[expose] def complexH (hD : 0 < D) (a c : ℝ) : Module.End ℂ (Lift ℂ n N) :=
  complexA hD a c + (gap n D a : ℂ) • (1 : Module.End ℂ (Lift ℂ n N))

theorem complexH_apply (hD : 0 < D) (a c : ℝ) (z : Lift ℂ n N) :
    complexH hD a c z = H hD a c z := by
  change A hD a c z + (gap n D a : ℂ) • z = A hD a c z + gap n D a • z
  apply congrArg (A hD a c z + ·)
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro w
  simp only [PiLp.smul_apply, Complex.real_smul, smul_eq_mul]

theorem opNorm_complexH (N : ℕ) (hD : 0 < D) (hc : 0 ≤ c) (hδ : 0 < gap n D a) :
    ‖LinearMap.toContinuousLinearMap (complexH (n := n) (N := N) hD a c)‖ ≤
      alpha n N D a c := by
  apply ContinuousLinearMap.opNorm_le_bound _ (alpha_pos N hD hc hδ).le
  intro z
  change ‖complexH hD a c z‖ ≤ _
  rw [complexH_apply]
  exact norm_H hD hc hδ.le z

theorem complex_zero_mode (n N : ℕ) [NeZero n] [NeZero N] (hD : 0 < D) (a c : ℝ) :
    (complexH hD a c).HasEigenvector 0 (starMode n N) := by
  obtain ⟨hu, hHu⟩ := stationary n N hD a c
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · rw [complexH_apply, hHu, zero_smul]
  · exact norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)

end Complex

/-- Direct specialization of the stationary mode to the exact map
appearing in the shifted-power proof, at the scale from Theorem 11.2. -/
theorem generator_stationary [NeZero n] (N : ℕ) [NeZero N]
    (hD : 0 < D) (hδ : 0 ≤ gap n D a) (R : ℝ) :
    let G := generator (ordered (gridSite (W := ℂ) n hD a) N (Real.sqrt_nonneg R) hδ)
    ‖starMode n N‖ = 1 ∧ G (starMode n N) = 0 ∧ InverseBounds.sigmaMin G = 0 := by
  dsimp only
  rw [← H_eq_generator]
  obtain ⟨hu, hHu⟩ := stationary n N hD a (Real.sqrt R)
  exact ⟨hu, hHu, sigma_min_zero n N hD a (Real.sqrt R)⟩

#print axioms Lift
#print axioms diagPart
#print axioms upperPart
#print axioms diag_apply
#print axioms upper_apply
#print axioms upper_next
#print axioms upper_last
#print axioms A
#print axioms H
#print axioms H_apply
#print axioms H_row
#print axioms H_eq_generator
#print axioms letter
#print axioms degreeOne
#print axioms degreeOne_apply
#print axioms first_fiber
#print axioms first_diagonal
#print axioms injectBlock
#print axioms inject_same
#print axioms inject_other
#print axioms J
#print axioms J_first
#print axioms J_higher
#print axioms J_norm
#print axioms project
#print axioms project_J
#print axioms project_norm
#print axioms diag_first
#print axioms upper_first
#print axioms A_first
#print axioms first_column
#print axioms real_stationary
#print axioms starMode
#print axioms star_first
#print axioms star_higher
#print axioms unshifted_mode
#print axioms stationary
#print axioms sigma_min_zero
#print axioms siteScale
#print axioms rate_lower
#print axioms gap_le_scale
#print axioms grid_norm
#print axioms norm_fibers
#print axioms apply_fiber
#print axioms slot_norm
#print axioms degree_norm
#print axioms diag_norm
#print axioms one_target
#print axioms upper_norm
#print axioms alpha
#print axioms alpha_pos
#print axioms norm_A
#print axioms norm_H
#print axioms generator_bound
#print axioms slot_complex
#print axioms adjacent_complex
#print axioms A_complex
#print axioms complexA
#print axioms complexH
#print axioms complexH_apply
#print axioms opNorm_complexH
#print axioms complex_zero_mode
#print axioms generator_stationary

end
end
end FisherKPP.LiftedGenerator
