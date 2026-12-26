module

public import FisherKPP.ShiftedPower
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The Dirichlet grid eigensystem and gap for Theorem 11.2
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.ShiftedPower
open scoped RealInnerProductSpace

namespace FisherKPP.GridSpectrum
public section
noncomputable section

variable {n : ℕ} {D a : ℝ}

@[expose] def q (n : ℕ) : ℝ := ↑(n+1 : ℕ)
@[expose] def meshRate (D : ℝ) (n : ℕ) : ℝ := D * q n ^ 2
@[expose] def phase (k : Fin n) : ℝ := ↑(k.val+1 : ℕ) * π / q n
@[expose] def amplitude (n : ℕ) : ℝ := Real.sqrt (2 / q n)

/-- The normalized sine evaluated at any integer site, including the boundary. -/
@[expose] def sample (k : Fin n) (m : ℕ) : ℝ := amplitude n * sin (phase k * m)

/-- The interior mode w_k. -/
@[expose] def mode (k : Fin n) : Sites ℝ n :=
  WithLp.toLp 2 fun i => sample k (i.val+1)

/-- The eigenvalue in the sine-squared form of eq:sines. -/
@[expose] def rate (D a : ℝ) (k : Fin n) : ℝ :=
  a - 4 * meshRate D n * sin (phase k / 2) ^ 2

private theorem q_pos (n : ℕ) : 0 < q n := by unfold q; positivity

private theorem phase_pi (k : Fin n) : phase k * q n = ↑(k.val+1 : ℕ) * π :=
  div_mul_cancel₀ _ (q_pos n).ne'

theorem phase_range (k : Fin n) : 0 < phase k ∧ phase k < π := by
  have hq := q_pos n
  unfold phase
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hq, mul_comm π]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega : k.val+1 < n+1)) pi_pos

theorem boundaries (k : Fin n) : sample k 0 = 0 ∧ sample k (n+1) = 0 := by
  refine ⟨by simp [sample], ?_⟩
  change amplitude n * sin (phase k * q n) = 0
  rw [phase_pi, Real.sin_nat_mul_pi, mul_zero]

theorem mode_formula (k i : Fin n) :
    mode k i = Real.sqrt (2 / q n) *
      sin (↑(i.val+1 : ℕ) * (↑(k.val+1 : ℕ) : ℝ) * π / q n) := by
  change amplitude n * sin (phase k * ↑(i.val+1 : ℕ)) = _
  unfold amplitude phase
  congr 2
  ring1

private theorem mode_symm (k i : Fin n) : mode k i = mode i k := by
  rw [mode_formula, mode_formula, mul_comm (↑(i.val+1 : ℕ) : ℝ)]

theorem rate_formula (D a : ℝ) (k : Fin n) :
    rate D a k = a - 4 * meshRate D n *
      sin (↑(k.val+1 : ℕ) * π / (2 * q n)) ^ 2 := by
  rw [rate, phase, div_div, mul_comm (q n)]

private theorem rate_cos (D a : ℝ) (k : Fin n) :
    rate D a k = a - 2 * meshRate D n + 2 * meshRate D n * cos (phase k) := by
  have he : cos (phase k) = 1 - 2 * sin (phase k / 2)^2 := by
    simpa only [show 2 * (phase k / 2) = phase k by ring1] using
      Real.cos_two_mul_eq_one_sub (phase k / 2)
  rw [rate, he]
  ring1

/-- Ordering by frequency is strict at positive diffusivity. -/
theorem rate_strict (hD : 0 < D) (a : ℝ) : StrictAnti (rate D a (n := n)) := by
  intro k l hkl
  have hp : phase k < phase l := by
    apply div_lt_div_of_pos_right _ (q_pos n)
    apply mul_lt_mul_of_pos_right _ pi_pos
    exact Nat.cast_lt.mpr (Nat.succ_lt_succ hkl)
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (phase_range k).1.le (phase_range l).2.le hp
  have h : 0 < meshRate D n := mul_pos hD (pow_pos (q_pos n) _)
  rw [rate_cos, rate_cos]
  linarith only [mul_lt_mul_of_pos_left hc (show 0 < 2 * meshRate D n by positivity)]

/-- Tridiagonal entries of F₁. The two off-diagonals stop at the boundary. -/
@[expose] def entry (D a : ℝ) (i j : Fin n) : ℝ :=
  (if j = i then a - 2 * meshRate D n else 0) +
  meshRate D n * ((if j.val+1 = i.val then 1 else 0) +
    (if j.val+1 = i.val+2 then 1 else 0))

theorem entry_symm (D a : ℝ) (i j : Fin n) : entry D a i j = entry D a j i := by
  unfold entry
  simp only [eq_comm (a := j) (b := i), show (j.val+1 = i.val) = (i.val+1 = j.val+2) by
    apply propext; omega, show (j.val+1 = i.val+2) = (i.val+1 = j.val) by
    apply propext; omega]
  rw [add_comm (if i.val+1 = j.val+2 then (1:ℝ) else 0)]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A real matrix on sites with real inner product space values.
In particular W may be ℝ or ℂ with its underlying real inner product. -/
@[expose] def action (A : Fin n → Fin n → ℝ) : Module.End ℝ (Sites W n) where
  toFun z := WithLp.toLp 2 fun i => ∑ j, A i j • z j
  map_add' x y := by
    apply PiLp.ext
    intro i
    change ∑ j, A i j • (x j + y j) = (∑ j, A i j • x j) + ∑ j, A i j • y j
    simp only [smul_add, sum_add_distrib]
  map_smul' t x := by
    apply PiLp.ext
    intro i
    change ∑ j, A i j • (t • x j) = t • ∑ j, A i j • x j
    simp only [Finset.smul_sum, smul_comm t]

private theorem action_apply (A : Fin n → Fin n → ℝ) (x : Sites W n) (i : Fin n) :
    action A x i = ∑ j, A i j • x j := rfl

private theorem action_symm (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j = A j i)
    (x y : Sites W n) : ⟪action A x,y⟫ = ⟪x,action A y⟫ := by
  simp only [PiLp.inner_apply, action_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [hA j i]

@[expose] def grid (D a : ℝ) : Module.End ℝ (Sites W n) := action (entry D a)

theorem symmetric (D a : ℝ) (x y : Sites W n) : ⟪grid D a x,y⟫ = ⟪x,grid D a y⟫ :=
  action_symm _ (entry_symm D a) x y


private theorem select_sample (k : Fin n) (m : ℕ) (hm : m ≤ n+1) :
    (∑ j : Fin n, (if j.val+1 = m then mode k j else 0)) = sample k m := by
  by_cases h : m = 0
  · subst m
    simp [(boundaries k).1]
  by_cases h' : m = n+1
  · subst m
    rw [(boundaries k).2]
    exact sum_eq_zero fun j _ => ite_eq_right (by omega)
  let j : Fin n := ⟨m-1, by omega⟩
  have hj : j.val+1 = m := by dsimp [j]; omega
  rw [sum_eq_single_of_mem j (mem_univ j), ite_eq_left hj]
  · change sample k (j.val+1) = _
    rw [hj]
  · intro l _ hl
    exact ite_eq_right (fun he => hl (Fin.ext (by omega)))

private theorem neighbors (k i : Fin n) :
    sample k i.val + sample k (i.val+2) = 2 * cos (phase k) * mode k i := by
  change _ = 2 * cos (phase k) * sample k (i.val+1)
  simp only [sample]
  have h1 : phase k * (i.val:ℝ) =
      phase k * ↑(i.val+1 : ℕ) - phase k := by push_cast; ring1
  have h2 : phase k * ↑(i.val+2 : ℕ) =
      phase k * ↑(i.val+1 : ℕ) + phase k := by push_cast; ring1
  rw [h1, h2, Real.sin_sub, Real.sin_add]
  ring1

private theorem row_mode (D a : ℝ) (k i : Fin n) :
    ∑ j : Fin n, entry D a i j * mode k j = rate D a k * mode k i := by
  have ht (j : Fin n) :
      entry D a i j * mode k j =
      (if j = i then (a - 2 * meshRate D n) * mode k j else 0) +
        meshRate D n * ((if j.val+1 = i.val then mode k j else 0) +
          (if j.val+1 = i.val+2 then mode k j else 0)) := by
    rw [entry, add_mul, mul_assoc (meshRate D n), add_mul]
    simp only [ite_mul, zero_mul, one_mul]
  simp only [ht, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ i)]
  rw [← mul_sum, sum_add_distrib, select_sample k i.val (by omega),
    select_sample k (i.val+2) (by omega), neighbors, rate_cos]
  ring1

/-- The normalized sine vectors solve the actual Dirichlet stencil. -/
theorem eigen_eq (D a : ℝ) (k : Fin n) :
    grid D a (mode k) = rate D a k • mode k := by
  apply PiLp.ext
  intro i
  exact row_mode D a k i

private theorem cosine_sum (k : Fin n) :
    ∑ i : Fin n, cos (2 * phase k * ↑(i.val+1 : ℕ)) = -1 := by
  have ht := Real.sin_mul_sum_cos (n+1) (2 * phase k) 0
  have hq : ↑(n+1 : ℕ) * (2 * phase k) / 2 = ↑(k.val+1 : ℕ) * π := by
    change q n * (2 * phase k) / 2 = _
    rw [← phase_pi k]
    ring1
  rw [hq, Real.sin_nat_mul_pi, zero_mul, show 2 * phase k / 2 = phase k by ring1] at ht
  have hn := Real.sin_pos_of_pos_of_lt_pi (phase_range k).1 (phase_range k).2
  have hz := (mul_eq_zero.mp ht).resolve_left hn.ne'
  rw [sum_range_succ'] at hz
  simp only [add_zero, Nat.cast_zero, mul_zero, cos_zero] at hz
  rw [Fin.sum_univ_eq_sum_range (fun i => cos (2 * phase k * ↑(i+1 : ℕ)))]
  exact eq_neg_of_add_eq_zero_left hz

theorem mode_mass (k : Fin n) : ∑ i, mode k i ^ 2 = 1 := by
  have he (i : Fin n) : mode k i ^ 2 =
      (1 - cos (2 * phase k * ↑(i.val+1 : ℕ))) / q n := by
    change (amplitude n * sin (phase k * ↑(i.val+1 : ℕ))) ^ 2 = _
    rw [amplitude, mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) (q_pos n).le),
      mul_assoc 2, Real.cos_two_mul_eq_one_sub]
    ring1
  simp only [he, ← sum_div, sum_sub_distrib, cosine_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sub_neg_eq_add]
  rw [q, Nat.cast_add, Nat.cast_one]
  exact div_self (by positivity : (n:ℝ)+1 ≠ 0)

theorem mode_unit (k : Fin n) : ‖mode k‖ = 1 := by
  have h : ‖mode k‖^2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [Real.norm_eq_abs, sq_abs] using mode_mass k
  nlinarith [norm_nonneg (mode k)]

/-- Distinct modes are orthogonal by symmetry of the same stencil at D = 1.
The statement then holds independently of D and a. -/
theorem sine_orthogonal (k l : Fin n) :
    ⟪mode k, mode l⟫ = if k = l then 1 else 0 := by
  by_cases h : k = l
  · rw [ite_eq_left h, h, real_inner_self_eq_norm_sq, mode_unit, one_pow]
  rw [ite_eq_right h]
  have he := symmetric 1 0 (mode k) (mode l)
  rw [eigen_eq, eigen_eq, real_inner_smul_left, real_inner_smul_right] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left
    (fun eq => h ((rate_strict (by norm_num : (0:ℝ) < 1) 0).injective eq))

theorem modes_orthonormal (n : ℕ) : Orthonormal ℝ (mode (n := n)) :=
  orthonormal_iff_ite.mpr sine_orthogonal

theorem modes_span (n : ℕ) :
    ⊤ ≤ Submodule.span ℝ (Set.range (mode (n := n))) := by
  apply (LinearIndependent.span_eq_top_of_card_eq_finrank'
    (modes_orthonormal n).linearIndependent _).ge
  exact (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n)).symm

/-- A complete orthonormal eigenbasis of the real site space. -/
@[expose] def sineBasis (n : ℕ) : OrthonormalBasis (Fin n) ℝ (Sites ℝ n) :=
  OrthonormalBasis.mk (modes_orthonormal n) (modes_span n)

theorem basis_mode (k : Fin n) : sineBasis n k = mode k := by
  rw [sineBasis, OrthonormalBasis.coe_mk]

theorem hasEigenvector (D a : ℝ) (k : Fin n) :
    (grid (n := n) (W := ℝ) D a).HasEigenvector (rate D a k) (mode k) := by
  exact ⟨Module.End.mem_eigenspace_iff.mpr (eigen_eq D a k),
    (modes_orthonormal n).ne_zero k⟩


/-! The discrete sine transform acts only on the site index. This lets us
prove the form bound directly on the value spaces used by ShiftedPower. -/

@[expose] def transform (n : ℕ) : Module.End ℝ (Sites W n) :=
  action (fun i j => mode i j)

theorem transform_symm (x y : Sites W n) :
    ⟪transform n x, y⟫ = ⟪x, transform n y⟫ :=
  action_symm (fun i j => mode i j) mode_symm x y

theorem transform_twice (x : Sites W n) : transform n (transform n x) = x := by
  apply PiLp.ext
  intro i
  simp only [transform, action_apply, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  have he (j : Fin n) :
      (∑ k, (mode i k * mode k j) • x j) = if i = j then x j else 0 := by
    rw [← sum_smul]
    have ho := sine_orthogonal i j
    simp only [PiLp.inner_apply, Real.inner_apply] at ho
    have hm : (∑ k, mode i k * mode k j) = ∑ k, mode i k * mode j k := by
      exact sum_congr rfl fun k _ => by rw [mode_symm k j]
    rw [hm, ho]
    split <;> simp
  simp only [he, sum_ite_eq, ite_eq_left (mem_univ i)]

theorem diagonalize (D a : ℝ) (x : Sites W n) (k : Fin n) :
    transform n (grid D a x) k = rate D a k • transform n x k := by
  simp only [transform, grid, action_apply, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_smul]
  have he : (∑ i, mode k i * entry D a i j) = rate D a k * mode k j := by
    refine Eq.trans ?_ (row_mode D a k j)
    exact sum_congr rfl fun i _ => by rw [entry_symm D a i j, mul_comm]
  rw [he]

theorem parseval (x y : Sites W n) :
    ⟪transform n x, transform n y⟫ = ⟪x, y⟫ := by
  rw [transform_symm, transform_twice]

theorem norm_energy (x : Sites W n) :
    ‖x‖ ^ 2 = ∑ k, ‖transform n x k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← parseval x x, PiLp.inner_apply]
  simp only [real_inner_self_eq_norm_sq]

theorem energy (D a : ℝ) (x : Sites W n) :
    ⟪grid D a x, x⟫ = ∑ k, rate D a k * ‖transform n x k‖ ^ 2 := by
  rw [← parseval (grid D a x) x, PiLp.inner_apply]
  simp only [diagonalize, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- There are no additional real eigenvalues. -/
theorem eigenvalues (D a μ : ℝ) :
    (grid (n := n) (W := ℝ) D a).HasEigenvalue μ ↔ ∃ k : Fin n, rate D a k = μ := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    by_contra hn
    have hz : transform n v = 0 := by
      apply PiLp.ext
      intro k
      have he := diagonalize D a v k
      rw [hv.apply_eq_smul, map_smul, PiLp.smul_apply] at he
      exact (mul_eq_mul_right_iff.mp he.symm).resolve_left (fun h => hn ⟨k, h⟩)
    apply hv.2
    rw [← transform_twice v, hz, map_zero]
  · rintro ⟨k, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (hasEigenvector D a k)

theorem spectrum_eq (n : ℕ) (D a : ℝ) :
    spectrum ℝ (grid (n := n) (W := ℝ) D a) = Set.range (rate (n := n) D a) := by
  ext μ
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum, eigenvalues]
  rfl

/-- At positive diffusivity each real eigenspace is a line. For general
site values the same profile multiplies a single vector in W. -/
theorem eigenprofile (hD : 0 < D) (a : ℝ) (k : Fin n) (x : Sites W n) :
    grid D a x = rate D a k • x ↔ ∃ u : W, ∀ i, x i = mode k i • u := by
  constructor
  · intro h
    have hs (l : Fin n) (hl : l ≠ k) : transform n x l = 0 := by
      have he := diagonalize D a x l
      rw [h, map_smul, PiLp.smul_apply] at he
      have hn : rate D a k - rate D a l ≠ 0 :=
        sub_ne_zero.mpr ((rate_strict hD a).injective.ne hl.symm)
      exact (smul_eq_zero.mp (show (rate D a k - rate D a l) • transform n x l = 0 by
        rw [sub_smul, he, sub_self])).resolve_left hn
    refine ⟨transform n x k, fun i => ?_⟩
    calc
      x i = transform n (transform n x) i := by rw [transform_twice]
      _ = mode k i • transform n x k := by
        change (∑ l, mode i l • transform n x l) = _
        rw [sum_eq_single_of_mem k (mem_univ k), mode_symm i k]
        exact fun l _ hl => by rw [hs l hl, smul_zero]
  · rintro ⟨u, hu⟩
    apply PiLp.ext
    intro i
    simp only [grid, action_apply, PiLp.smul_apply, hu, smul_smul, ← sum_smul, row_mode]

/-! Complex site space of eq:blocks. The following endomorphism has
exactly the same action as the real-linear site operator at W = ℂ. -/

theorem action_complex (A : Fin n → Fin n → ℝ) (c : ℂ) (x : Sites ℂ n) :
    action A (c • x) = c • action A x := by
  apply PiLp.ext
  intro i
  simp only [action_apply, PiLp.smul_apply, Finset.smul_sum, smul_comm c]

@[expose] def complexGrid (D a : ℝ) : Module.End ℂ (Sites ℂ n) where
  toFun := grid D a
  map_add' := map_add (grid D a)
  map_smul' := action_complex (entry D a)

@[expose] def complexMode (k : Fin n) : Sites ℂ n :=
  WithLp.toLp 2 (fun i => (mode k i : ℂ))

theorem complex_orthonormal (n : ℕ) :
    Orthonormal ℂ (complexMode (n := n)) := by
  apply orthonormal_iff_ite.mpr
  intro k l
  have he := congrArg (fun t : ℝ => (t : ℂ)) (sine_orthogonal k l)
  simp only [PiLp.inner_apply, Real.inner_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] at he
  simpa only [PiLp.inner_apply, complexMode, PiLp.toLp_apply,
    RCLike.inner_apply', Complex.conj_ofReal] using he

theorem complex_span (n : ℕ) :
    Submodule.span ℂ (Set.range (complexMode (n := n))) = ⊤ := by
  apply LinearIndependent.span_eq_top_of_card_eq_finrank'
    (complex_orthonormal n).linearIndependent
  exact (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin n)).symm

theorem complex_eigenvector (D a : ℝ) (k : Fin n) :
    (complexGrid D a).HasEigenvector (rate D a k : ℂ) (complexMode k) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, (complex_orthonormal n).ne_zero k⟩
  apply PiLp.ext
  intro i
  change (∑ j, entry D a i j • (mode k j : ℂ)) = (rate D a k : ℂ) * (mode k i : ℂ)
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.real_smul] using
    congrArg (fun t : ℝ => (t : ℂ)) (row_mode D a k i)

theorem complex_spectrum (n : ℕ) (D a : ℝ) :
    spectrum ℂ (complexGrid (n := n) D a) =
      Set.range (fun k : Fin n => (rate D a k : ℂ)) := by
  ext μ
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    by_contra hn
    have hz : transform n v = 0 := by
      apply PiLp.ext
      intro k
      have he := diagonalize D a v k
      have hμ : grid D a v = μ • v := hv.apply_eq_smul
      have ht : transform n (μ • v) = μ • transform n v := action_complex _ μ v
      rw [hμ, ht, PiLp.smul_apply, Complex.real_smul, smul_eq_mul] at he
      exact (mul_eq_mul_right_iff.mp he.symm).resolve_left (fun h => hn ⟨k, h⟩)
    apply hv.2
    rw [← transform_twice v, hz, map_zero]
  · rintro ⟨k, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (complex_eigenvector D a k)

/-! The gap δ is measured from the largest eigenvalue to zero on the
stable side of the threshold. No lower bound on n beyond 1 is needed. -/

variable [NeZero n]

@[expose] def gap (n : ℕ) [NeZero n] (D a : ℝ) : ℝ := -rate D a (0 : Fin n)

theorem gap_formula (n : ℕ) [NeZero n] (D a : ℝ) :
    gap n D a = 4 * (D * q n ^ 2) * sin (π / (2 * q n)) ^ 2 - a := by
  rw [gap, rate_formula, neg_sub, meshRate, Fin.val_zero, zero_add, Nat.cast_one, one_mul]

/-- Exact condition for the positive gap in eq:assume. -/
theorem gap_pos_iff (n : ℕ) [NeZero n] (D a : ℝ) :
    0 < gap n D a ↔ a < 4 * (D * q n ^ 2) * sin (π / (2 * q n)) ^ 2 := by
  rw [gap_formula, sub_pos]

theorem rate_top (hD : 0 < D) (a : ℝ) (k : Fin n) :
    rate D a k ≤ -gap n D a := by
  rw [gap, neg_neg]
  exact (rate_strict hD a).antitone (Fin.zero_le k)

/-- Every other frequency lies strictly below the principal one. -/
theorem rate_below (hD : 0 < D) (a : ℝ) {k : Fin n} (hk : k ≠ 0) :
    rate D a k < -gap n D a := by
  rw [gap, neg_neg]
  exact rate_strict hD a (lt_of_le_of_ne (Fin.zero_le k) hk.symm)

theorem spectral_max (n : ℕ) [NeZero n] (hD : 0 < D) (a : ℝ) :
    IsGreatest (spectrum ℝ (grid (n := n) (W := ℝ) D a)) (-gap n D a) := by
  rw [spectrum_eq]
  refine ⟨⟨0, by rw [gap, neg_neg]⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact rate_top hD a k

theorem stable_iff (n : ℕ) [NeZero n] (hD : 0 < D) (a : ℝ) :
    0 < gap n D a ↔ ∀ μ ∈ spectrum ℝ (grid (n := n) (W := ℝ) D a), μ < 0 := by
  have hm := spectral_max n hD a
  exact ⟨fun h _ hμ => (hm.2 hμ).trans_lt (neg_neg_of_pos h),
    fun h => neg_neg_iff_pos.mp (h _ hm.1)⟩

theorem principal_pos (i : Fin n) : 0 < mode (0 : Fin n) i := by
  rw [mode_symm]
  change 0 < amplitude n * sin (phase i * ↑((0 : Fin n).val+1 : ℕ))
  rw [Fin.val_zero, zero_add, Nat.cast_one, mul_one]
  exact mul_pos (Real.sqrt_pos_of_pos (div_pos (by norm_num) (q_pos n)))
    (Real.sin_pos_of_pos_of_lt_pi (phase_range i).1 (phase_range i).2)

theorem principal (n : ℕ) [NeZero n] (D a : ℝ) :
    ‖mode (0 : Fin n)‖ = 1 ∧
    grid D a (mode (0 : Fin n)) = (-gap n D a) • mode (0 : Fin n) := by
  exact ⟨mode_unit _, by rw [eigen_eq, gap, neg_neg]⟩

theorem complex_principal (n : ℕ) [NeZero n] (D a : ℝ) :
    ‖complexMode (0 : Fin n)‖ = 1 ∧
    grid D a (complexMode (0 : Fin n)) = (-gap n D a) • complexMode (0 : Fin n) := by
  refine ⟨(complex_orthonormal n).norm_eq_one _, ?_⟩
  rw [gap, neg_neg]
  have h := (complex_eigenvector D a (0 : Fin n)).apply_eq_smul
  apply PiLp.ext
  intro i
  change complexGrid D a (complexMode (0 : Fin n)) i = _
  rw [h, PiLp.smul_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul]

/-- Sharp form bound on real site vectors and, in particular, complex
site vectors with their underlying real inner product. -/
theorem dissipative (hD : 0 < D) (a : ℝ) (x : Sites W n) :
    ⟪grid D a x, x⟫ ≤ -gap n D a * ‖x‖ ^ 2 := by
  rw [energy, norm_energy x, mul_sum]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (rate_top hD a k) (sq_nonneg _)

theorem attained (n : ℕ) [NeZero n] (D a : ℝ) :
    ⟪grid D a (mode (0 : Fin n)), mode (0 : Fin n)⟫ = -gap n D a := by
  rw [(principal n D a).2, real_inner_smul_left, real_inner_self_eq_norm_sq,
    mode_unit, one_pow, mul_one]

theorem complex_gap (hD : 0 < D) (a : ℝ) (x : Sites ℂ n) :
    (inner ℂ (complexGrid D a x) x).re ≤ -gap n D a * ‖x‖ ^ 2 := by
  have h := dissipative hD a x
  rw [PiLp.inner_apply] at h
  rw [PiLp.inner_apply, Complex.re_sum]
  exact h

/-- No larger decay constant works for all site vectors. -/
theorem optimal_gap (n : ℕ) [NeZero n] (hD : 0 < D) (a b : ℝ) :
    (∀ x : Sites ℝ n, ⟪grid D a x,x⟫ ≤ -b * ‖x‖ ^ 2) ↔ b ≤ gap n D a := by
  constructor
  · intro h
    have hw := h (mode (0 : Fin n))
    rwa [attained, mode_unit, one_pow, mul_one, neg_le_neg_iff] at hw
  · intro hb x
    exact (dissipative hD a x).trans (mul_le_mul_of_nonneg_right (neg_le_neg hb) (sq_nonneg _))

/-- Discharge the two single-site hypotheses used in ShiftedPower. -/
@[expose] def gridSite (n : ℕ) [NeZero n] (hD : 0 < D) (a : ℝ) :
    Site W n (gap n D a) where
  op := grid D a
  symmetric := symmetric D a
  gap := dissipative hD a

/-- Supply the principal mode to the previously verified shifted-mode
lemma. The embedding and first-column identity remain hypotheses. -/
theorem shifted_principal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Sites ℝ n →ₗᵢ[ℝ] E) (H : Module.End ℝ E) (D a : ℝ)
    (hcol : ∀ v, H (J v) = J (grid D a v + gap n D a • v)) :
    ‖J (mode (0 : Fin n))‖ = 1 ∧ H (J (mode (0 : Fin n))) = 0 :=
  FisherKPP.Stages.shifted_mode J (grid D a) (gap n D a) _
    (principal n D a).1 (principal n D a).2 hcol

#print axioms q
#print axioms meshRate
#print axioms phase
#print axioms amplitude
#print axioms sample
#print axioms mode
#print axioms rate
#print axioms q_pos
#print axioms phase_pi
#print axioms phase_range
#print axioms boundaries
#print axioms mode_formula
#print axioms mode_symm
#print axioms rate_formula
#print axioms rate_cos
#print axioms rate_strict
#print axioms entry
#print axioms entry_symm
#print axioms action
#print axioms action_apply
#print axioms action_symm
#print axioms grid
#print axioms symmetric
#print axioms select_sample
#print axioms neighbors
#print axioms row_mode
#print axioms eigen_eq
#print axioms cosine_sum
#print axioms mode_mass
#print axioms mode_unit
#print axioms sine_orthogonal
#print axioms modes_orthonormal
#print axioms modes_span
#print axioms sineBasis
#print axioms basis_mode
#print axioms hasEigenvector
#print axioms transform
#print axioms transform_symm
#print axioms transform_twice
#print axioms diagonalize
#print axioms parseval
#print axioms norm_energy
#print axioms energy
#print axioms eigenvalues
#print axioms spectrum_eq
#print axioms eigenprofile
#print axioms action_complex
#print axioms complexGrid
#print axioms complexMode
#print axioms complex_orthonormal
#print axioms complex_span
#print axioms complex_eigenvector
#print axioms complex_spectrum
#print axioms gap
#print axioms gap_formula
#print axioms gap_pos_iff
#print axioms rate_top
#print axioms rate_below
#print axioms spectral_max
#print axioms stable_iff
#print axioms principal_pos
#print axioms principal
#print axioms complex_principal
#print axioms dissipative
#print axioms attained
#print axioms complex_gap
#print axioms optimal_gap
#print axioms gridSite
#print axioms shifted_principal

end
end
end FisherKPP.GridSpectrum
