module

public import FisherKPP.PoissonFour
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Shifted powers for Theorem 11.2
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.Stages
open FisherKPP.TaylorLocal (PowerBound V dagger)
open scoped RealInnerProductSpace

namespace FisherKPP.ShiftedPower
public section
noncomputable section

variable {N : ℕ} {θ c δ t R τ : ℝ}

/-- Scalar upper bidiagonal comparison matrix. -/
@[expose] def Q (θ : ℝ) (i j : Fin N) : ℝ :=
  (if i = j then 1 - i.val * θ else 0) +
    (if i.val+1 = j.val then (j.val : ℝ) * θ else 0)

/-- Entries of Q^k by left multiplication, starting at the identity. -/
@[expose] def kernel (θ : ℝ) : ℕ → Fin N → Fin N → ℝ
  | 0, i, j => if i = j then 1 else 0
  | k+1, i, j => ∑ l, Q θ i l * kernel θ k l j

/-- The path factor is zero below the diagonal. -/
@[expose] def path (c : ℝ) (i j : Fin N) : ℝ :=
  if i.val ≤ j.val then c ^ (j.val-i.val) else 0

theorem column (θ : ℝ) (j : Fin N) : ∑ i, Q θ i j = 1 := by
  unfold Q
  rw [sum_add_distrib, sum_ite_eq' _ j, ite_eq_left (mem_univ j)]
  by_cases h : j.val = 0
  · simp [h]
  · let l : Fin N := ⟨j.val-1, by omega⟩
    have hl : l.val + 1 = j.val := by dsimp [l]; omega
    rw [sum_eq_single_of_mem l (mem_univ l), ite_eq_left hl, sub_add_cancel]
    intro i _ hi
    exact ite_eq_right (show i.val + 1 ≠ j.val by
      intro he
      exact hi (Fin.ext (by omega)))

theorem kernel_column (θ : ℝ) (k : ℕ) (j : Fin N) : ∑ i, kernel θ k i j = 1 := by
  induction k with
  | zero => simp [kernel]
  | succ k ih =>
    simp only [kernel]
    rw [sum_comm]
    simp only [← sum_mul, column, one_mul, ih]

theorem kernel_nonneg (hθ : 0 ≤ θ) (hd : ∀ i : Fin N, 0 ≤ 1 - i.val * θ)
    (k : ℕ) (i j : Fin N) : 0 ≤ kernel θ k i j := by
  induction k generalizing i with
  | zero => rw [kernel]; split <;> norm_num
  | succ k ih =>
    rw [kernel]
    apply sum_nonneg
    intro l _
    refine mul_nonneg ?_ (ih l)
    unfold Q
    apply add_nonneg
    · split
      · exact hd _
      · exact le_rfl
    · split <;> positivity

private theorem path_nonneg (hc : 0 ≤ c) (i j : Fin N) : 0 ≤ path c i j := by
  unfold path
  split <;> positivity

private theorem path_chain (hc : 0 ≤ c) (i l j : Fin N) :
    path c i l * path c l j ≤ path c i j := by
  by_cases h : i.val ≤ l.val
  · by_cases h' : l.val ≤ j.val
    · rw [path, path, path, ite_eq_left h, ite_eq_left h', ite_eq_left (h.trans h'),
        ← pow_add, show l.val-i.val+(j.val-l.val) = j.val-i.val by omega]
    · rw [show path c l j = 0 from ite_eq_right h', mul_zero]
      exact path_nonneg hc i j
  · rw [show path c i l = 0 from ite_eq_right h, zero_mul]
    exact path_nonneg hc i j

/-- The exact finite geometric sum bounds every row of squared path factors. -/
theorem path_energy (c : ℝ) (i : Fin N) :
    ∑ j : Fin N, path c i j ^ 2 ≤ liftCost (c^2) N ^ 2 := by
  let S := univ.filter (fun j : Fin N => i.val ≤ j.val)
  let g := fun j : Fin N => j.val - i.val
  have hi : Set.InjOn g S := by
    intro a ha b hb he
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    apply Fin.ext
    unfold g at he
    omega
  have hs : S.image g ⊆ range N := by
    intro k hk
    obtain ⟨j, _, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr ((Nat.sub_le _ _).trans_lt j.isLt)
  have ht : ∑ j : Fin N, path c i j ^ 2 = ∑ k ∈ S.image g, (c^2)^k := by
    rw [sum_image hi]
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    unfold path g
    split
    · rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    · norm_num
  rw [ht, liftCost, Real.sq_sqrt (sum_nonneg (fun _ _ => by positivity))]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

private theorem row_energy (hθ : 0 ≤ θ) (hd : ∀ i : Fin N, 0 ≤ 1 - i.val * θ)
    (c : ℝ) (k : ℕ) (u : Fin N → ℝ) (i : Fin N) :
    (∑ j, path c i j * kernel θ k i j * u j)^2 ≤
      liftCost (c^2) N ^ 2 * ∑ j, kernel θ k i j * (u j)^2 := by
  have hn := kernel_nonneg hθ hd k i
  have hw : ∑ j, path c i j ^ 2 * kernel θ k i j ≤ liftCost (c^2) N ^ 2 := by
    apply le_trans _ (path_energy c i)
    apply sum_le_sum
    intro j _
    apply mul_le_of_le_one_right (sq_nonneg _)
    exact (single_le_sum (f := fun l => kernel θ k l j)
      (fun l _ => kernel_nonneg hθ hd k l j) (mem_univ i)).trans_eq (kernel_column θ k j)
  have hh : 0 ≤ ∑ j, kernel θ k i j * (u j)^2 :=
    sum_nonneg fun j _ => mul_nonneg (hn j) (sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hw hh)
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun j _ => mul_nonneg (sq_nonneg _) (hn j))
    (fun j _ => mul_nonneg (hn j) (sq_nonneg _)) (fun j _ => le_of_eq (by ring1))


variable {F : Fin N → Type*} [∀ i, NormedAddCommGroup (F i)]
  [∀ i, InnerProductSpace ℝ (F i)]

/-- A rowwise estimate for a single application of I + X. -/
@[expose] def Majorized (X : Module.End ℝ (PiLp 2 F)) (θ c : ℝ) : Prop :=
  ∀ (z : PiLp 2 F) (i : Fin N),
    ‖V X z i‖ ≤ ∑ j, path c i j * Q θ i j * ‖z j‖

private theorem Q_nonneg (hθ : 0 ≤ θ) (hd : ∀ i : Fin N, 0 ≤ 1 - i.val * θ)
    (i j : Fin N) : 0 ≤ Q θ i j := by
  unfold Q
  apply add_nonneg
  · split
    · exact hd _
    · exact le_rfl
  · split <;> positivity

/-- Iteration preserves the column weight, since the two path lengths add
whenever both parts of the path are upper triangular. -/
theorem iterate_rows {X : Module.End ℝ (PiLp 2 F)}
    (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hd : ∀ i : Fin N, 0 ≤ 1 - i.val * θ)
    (h : Majorized X θ c) (k : ℕ) (z : PiLp 2 F) (i : Fin N) :
    ‖(V X ^ k) z i‖ ≤ ∑ j, path c i j * kernel θ k i j * ‖z j‖ := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, one_apply_eq_self, sum_eq_single_of_mem i (mem_univ i)]
    · simp [kernel, path]
    · intro j _ hj
      simp [kernel, Ne.symm hj]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine (h _ i).trans ?_
    calc
      _ ≤ ∑ l, path c i l * Q θ i l *
          ∑ j, path c l j * kernel θ k l j * ‖z j‖ := by
        exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (ih l)
          (mul_nonneg (path_nonneg hc i l) (Q_nonneg hθ hd i l))
      _ ≤ _ := by
        simp only [kernel, mul_sum, sum_mul]
        rw [sum_comm]
        apply sum_le_sum
        intro j _
        apply sum_le_sum
        intro l _
        have hh := mul_le_mul_of_nonneg_right (path_chain hc i l j)
          (mul_nonneg (mul_nonneg (Q_nonneg hθ hd i l) (kernel_nonneg hθ hd k l j))
            (norm_nonneg (z j)))
        linarith only [hh]

/-- Column conservation cancels the remaining scalar kernel in the
squared Euclidean norm. The constant is independent of k. -/
theorem power_of_rows {X : Module.End ℝ (PiLp 2 F)}
    (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hd : ∀ i : Fin N, 0 ≤ 1 - i.val * θ)
    (h : Majorized X θ c) : PowerBound X (liftCost (c^2) N) := by
  intro k z
  have he (i : Fin N) : ‖(V X ^ k) z i‖^2 ≤
      liftCost (c^2) N ^ 2 * ∑ j, kernel θ k i j * ‖z j‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (iterate_rows hc hθ hd h k z i) 2).trans
      (row_energy hθ hd c k (fun j => ‖z j‖) i)
  have hn : 0 ≤ liftCost (c^2) N := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg hn (norm_nonneg _))
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine (sum_le_sum (fun i _ => he i)).trans_eq ?_
  rw [← mul_sum, sum_comm]
  simp only [← sum_mul, kernel_column, one_mul]


/-- Input from the model section, eq:blocks. D is the unshifted degree block,
U is used only on adjacent degrees. There are no hypotheses on the
powers of the lift, its eigenvectors, or a comparison matrix. -/
structure Blocks (F : Fin N → Type*) [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace ℝ (F i)] (δ c : ℝ) where
  D : ∀ i, F i →ₗ[ℝ] F i
  U : ∀ i j, F j →ₗ[ℝ] F i
  symmetric : ∀ i x y, ⟪D i x, y⟫ = ⟪x, D i y⟫
  dissipative : ∀ i x, ⟪D i x, x⟫ ≤ -((i.val:ℝ)+1) * δ * ‖x‖^2
  coupling : ∀ i j, i.val+1 = j.val → ∀ x, ‖U i j x‖ ≤ (j.val:ℝ) * c * δ * ‖x‖

/-- Shift every diagonal block by the same δ, with upper coupling truncated
after degree N. The ambient space carries the direct-sum Euclidean norm. -/
@[expose] def generator (A : Blocks F δ c) : Module.End ℝ (PiLp 2 F) where
  toFun z := WithLp.toLp 2 fun i => (A.D i (z i) + δ • z i) +
    ∑ j, if i.val+1 = j.val then A.U i j (z j) else 0
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, map_add, smul_add,
      ite_add_zero, sum_add_distrib]
    abel
  map_smul' a x := by
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply, RingHom.id_apply, map_smul, smul_add,
      Finset.smul_sum, smul_ite, smul_zero, smul_comm a]

/-- The diagonal of I + t H. For Chebyshev t = τ/2, for Taylor t = τ. -/
@[expose] def diagonal (A : Blocks F δ c) (t : ℝ) (i : Fin N) : Module.End ℝ (F i) :=
  1 + t • (A.D i + δ • (1 : Module.End ℝ (F i)))

private theorem diag_apply (A : Blocks F δ c) (t : ℝ) (i : Fin N) (x : F i) :
    diagonal A t i x = x + t • (A.D i x + δ • x) := rfl

private theorem diag_small (A : Blocks F δ c)
    (hs : ∀ z, ‖(t • generator A) z‖ ≤ ‖z‖) (i : Fin N) (x : F i) :
    ‖t • (A.D i x + δ • x)‖ ≤ ‖x‖ := by
  let z : PiLp 2 F := PiLp.single 2 i x
  have hz : z i = x := PiLp.single_eq_same _ _ _
  have hu : (∑ j, if i.val+1 = j.val then A.U i j (z j) else 0) = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases h : j = i
    · subst j
      simp
    · simp [z, h]
  have he : (generator A z) i = A.D i x + δ • x := by
    change A.D i (z i) + δ • z i + _ = _
    rw [hu, add_zero, hz]
  have hn := (PiLp.norm_apply_le ((t • generator A) z) i).trans (hs z)
  change ‖t • generator A z i‖ ≤ ‖z‖ at hn
  rw [he] at hn
  simpa only [z, PiLp.norm_single] using hn

private theorem diag_form (A : Blocks F δ c) (ht : 0 ≤ t)
    (hs : ∀ z, ‖(t • generator A) z‖ ≤ ‖z‖) (i : Fin N) (x : F i) :
    0 ≤ ⟪diagonal A t i x, x⟫ ∧
      ⟪diagonal A t i x, x⟫ ≤ (1 - i.val * (t*δ)) * ‖x‖^2 := by
  rw [diag_apply, inner_add_left, real_inner_self_eq_norm_sq]
  constructor
  · have hh := (abs_real_inner_le_norm (t • (A.D i x + δ • x)) x).trans
      (mul_le_mul_of_nonneg_right (diag_small A hs i x) (norm_nonneg x))
    linarith only [(abs_le.mp hh).1]
  · rw [real_inner_smul_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    linarith only [mul_le_mul_of_nonneg_left (A.dissipative i x) ht]

private theorem diag_symm (A : Blocks F δ c) (t : ℝ) (i : Fin N) (x y : F i) :
    ⟪diagonal A t i x, y⟫ = ⟪x, diagonal A t i y⟫ := by
  simp only [diag_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, A.symmetric]

/-- For a positive symmetric map the upper quadratic-form bound controls
the norm. Apply positivity to x − y and take y parallel to T x. -/
private theorem positive_bound {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (T : Module.End ℝ G) {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ x y, ⟪T x,y⟫ = ⟪x,T y⟫)
    (hf : ∀ x, 0 ≤ ⟪T x,x⟫ ∧ ⟪T x,x⟫ ≤ a * ‖x‖^2) (x : G) :
    ‖T x‖ ≤ a * ‖x‖ := by
  by_cases hx : T x = 0
  · rw [hx, norm_zero]
    exact mul_nonneg ha (norm_nonneg _)
  have ht : 0 < ‖T x‖ := norm_pos_iff.mpr hx
  let y := (‖x‖ / ‖T x‖) • T x
  have hy : ‖y‖ = ‖x‖ := by
    rw [show y = (‖x‖ / ‖T x‖) • T x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖x‖ / ‖T x‖), div_mul_cancel₀ _ ht.ne']
  have he : ⟪T x,y⟫ = ‖x‖ * ‖T x‖ := by
    unfold y
    rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
      div_mul_cancel₀ _ ht.ne']
  have hn := (hf (x-y)).1
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hs y x,
    real_inner_comm (T x) y, he] at hn
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr (by intro hz; apply hx; rw [hz, map_zero])
  have hu := (hf y).2
  rw [hy] at hu
  apply le_of_mul_le_mul_left _ hp
  linarith only [hu, (hf x).2, hn]


variable [∀ i, Nontrivial (F i)]

/-- Nonnegativity of the scalar diagonal follows from the step-size
hypothesis, even on the last degree. -/
theorem diagonal_nonneg (A : Blocks F δ c) (ht : 0 ≤ t)
    (hs : ∀ z, ‖(t • generator A) z‖ ≤ ‖z‖) (i : Fin N) :
    0 ≤ 1 - i.val * (t*δ) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : F i)
  have he := diag_form A ht hs i x
  exact nonneg_of_mul_nonneg_left (he.1.trans he.2)
    (pow_pos (norm_pos_iff.mpr hx) 2)

theorem diagonal_bound (A : Blocks F δ c) (ht : 0 ≤ t)
    (hs : ∀ z, ‖(t • generator A) z‖ ≤ ‖z‖) (i : Fin N) (x : F i) :
    ‖diagonal A t i x‖ ≤ (1 - i.val * (t*δ)) * ‖x‖ :=
  positive_bound _ (diagonal_nonneg A ht hs i) (diag_symm A t i) (diag_form A ht hs i) x

private theorem row_formula (c θ : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    ∑ j, path c i j * Q θ i j * u j =
    (1 - i.val*θ) * u i + ∑ j : Fin N,
      if i.val+1 = j.val then j.val*c*θ*u j else 0 := by
  simp only [Q, mul_add, add_mul, sum_add_distrib]
  congr 1
  · rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [path]
    · intro j _ h
      simp [Ne.symm h]
  · apply sum_congr rfl
    intro j _
    by_cases h : i.val+1 = j.val
    · rw [ite_eq_left h, ite_eq_left h, path, ite_eq_left (show i.val ≤ j.val by omega),
        show j.val-i.val = 1 by omega, pow_one]
      ring1
    · simp [h]

/-- Derive the scalar row comparison from the model's two unshifted
block estimates and the Euclidean step bound. -/
theorem one_step (A : Blocks F δ c) (ht : 0 ≤ t)
    (hs : ∀ z, ‖(t • generator A) z‖ ≤ ‖z‖) :
    Majorized (t • generator A) (t*δ) c := by
  intro z i
  let u := fun j : Fin N => if i.val+1 = j.val then A.U i j (z j) else 0
  have he : V (t • generator A) z i =
      diagonal A t i (z i) + ∑ j, t • u j := by
    change z i + t • ((A.D i (z i) + δ • z i) + ∑ j, u j) = _
    rw [smul_add, Finset.smul_sum, ← add_assoc, diag_apply]
  rw [he, row_formula c (t*δ) (fun j => ‖z j‖)]
  apply (norm_add_le _ _).trans
  apply add_le_add (diagonal_bound A ht hs i _)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  by_cases h : i.val+1 = j.val
  · unfold u
    rw [ite_eq_left h, ite_eq_left h, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left (A.coupling i j h (z j)) ht).trans_eq (by ring1)
  · simp [u, h]

/-- Euler power bound, with M_c = √(∑_{j<N} (c²)^j). -/
theorem shifted_power (A : Blocks F δ c) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hs : ∀ z, ‖(t • generator A) z‖ ≤ ‖z‖) :
    PowerBound (t • generator A) (liftCost (c^2) N) :=
  power_of_rows hc (mul_nonneg ht hδ) (diagonal_nonneg A ht hs) (one_step A ht hs)


/-- Choosing c = √R makes the shift constant exactly the stage constant. -/
theorem taylor_power (hR : 0 ≤ R) (A : Blocks F δ (Real.sqrt R))
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hs : ∀ z, ‖(τ • generator A) z‖ ≤ ‖z‖) :
    PowerBound (τ • generator A) (liftCost R N) := by
  have h := shifted_power A (Real.sqrt_nonneg R) hδ hτ hs
  rwa [Real.sq_sqrt hR] at h

omit [∀ i, Nontrivial (F i)] in
private theorem half_eq (H : Module.End ℝ (PiLp 2 F)) (τ : ℝ) :
    -(ChebyshevLocal.B τ H) = (τ/2) • H := by
  rw [ChebyshevLocal.B, neg_div, neg_smul, neg_neg]

/-- Power bound for the Euler half step V = I − B. -/
theorem half_power (A : Blocks F δ c) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hs : ∀ z, ‖ChebyshevLocal.B τ (generator A) z‖ ≤ ‖z‖) :
    PowerBound (-(ChebyshevLocal.B τ (generator A))) (liftCost (c^2) N) := by
  rw [half_eq]
  apply shifted_power A hc hδ (div_nonneg hτ (by norm_num))
  intro z
  rw [← half_eq, LinearMap.neg_apply, norm_neg]
  exact hs z

/-- The hypothesis of PoissonFour.chebyshevAnalysis on the Chebyshev mesh. -/
theorem chebyshev_power (hR : 0 ≤ R) (A : Blocks F δ (Real.sqrt R))
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hs : ∀ z, ‖ChebyshevLocal.B τ (generator A) z‖ ≤ ‖z‖) :
    PowerBound (-(ChebyshevLocal.B τ (generator A))) (liftCost R N) := by
  have h := half_power A (Real.sqrt_nonneg R) hδ hτ hs
  rwa [Real.sq_sqrt hR] at h

variable [∀ i, FiniteDimensional ℝ (F i)]

omit [∀ i, Nontrivial (F i)] in
/-- Operator norms in the form used by TaylorLocal.taylorIntervalData. -/
theorem operator_bound {X : Module.End ℝ (PiLp 2 F)} {K : ℝ} (hK : 0 ≤ K)
    (hb : PowerBound X K) (k : ℕ) :
    ‖((1 + LinearMap.toContinuousLinearMap X) ^ k : PiLp 2 F →L[ℝ] PiLp 2 F)‖ ≤ K := by
  let W : PiLp 2 F →L[ℝ] PiLp 2 F := 1 + LinearMap.toContinuousLinearMap X
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro z
  have he (n : ℕ) : (W ^ n) z = (V X ^ n) z := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      rfl
  exact (congrArg norm (he k)).le.trans (hb k z)

/-- The supremum statement in lem:metric with the induced Euclidean norm. -/
theorem sup_half_power (A : Blocks F δ c) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hs : ‖LinearMap.toContinuousLinearMap (ChebyshevLocal.B τ (generator A))‖ ≤ 1) :
    (⨆ k : ℕ, ‖((1 - LinearMap.toContinuousLinearMap (ChebyshevLocal.B τ (generator A))) ^ k :
      PiLp 2 F →L[ℝ] PiLp 2 F)‖) ≤ liftCost (c^2) N := by
  have small (z : PiLp 2 F) : ‖ChebyshevLocal.B τ (generator A) z‖ ≤ ‖z‖ :=
    ((LinearMap.toContinuousLinearMap (ChebyshevLocal.B τ (generator A))).le_opNorm z).trans
      (mul_le_of_le_one_left (norm_nonneg _) hs)
  apply ciSup_le
  intro k
  have hK : 0 ≤ liftCost (c^2) N := Real.sqrt_nonneg _
  have he := operator_bound hK (half_power A hc hδ hτ small) k
  rw [map_neg] at he
  rw [sub_eq_add_neg]
  exact he

/-- The remaining conclusions of lem:metric in the actual orbit norm.
This uses the previously checked Poisson series for the exact evolution. -/
theorem metric (A : Blocks F δ c) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hs : ∀ z, ‖ChebyshevLocal.B τ (generator A) z‖ ≤ ‖z‖) :
    let L := ChebyshevLocal.B τ (generator A)
    ∀ z, ‖z‖ ≤ dagger (-L) z ∧ dagger (-L) z ≤ liftCost (c^2) N * ‖z‖ ∧
      dagger (-L) (V (-L) z) ≤ dagger (-L) z ∧ dagger (-L) (L z) ≤ dagger (-L) z ∧
      ∀ s : ℝ, 0 ≤ s → dagger (-L) (DirectDefect.flow L (-s) z) ≤ dagger (-L) z := by
  let hb := half_power A hc hδ hτ hs
  intro L z
  exact ⟨TaylorLocal.norm_le_dagger hb z, TaylorLocal.dagger_le hb z,
    PoissonFour.orbit_shift hb z, PoissonFour.orbit_generator hb hs z,
    fun _ h => PoissonFour.flow_contract (q := PoissonFour.orbitNorm hb)
      (TaylorLocal.dagger_le hb) (PoissonFour.orbit_shift hb) h z⟩


/-! ### Ordered tensor realization of the model blocks

A degree-m coordinate is a word of length m. The value type W may be ℝ
or ℂ viewed as a real inner product space. The single-site operator acts
on one letter at a time. The scaled quadratic map is −cδ times restriction
to equal adjacent letters.
-/

variable {n m : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

abbrev Word (n m : ℕ) := Fin m → Fin n
abbrev Tensor (W : Type*) (n m : ℕ) := PiLp 2 (fun _ : Word n m => W)
abbrev Sites (W : Type*) (n : ℕ) := PiLp 2 (fun _ : Fin n => W)

/-- Symmetry and the upper spectral bound −δ on the single-site generator. -/
structure Site (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (n : ℕ) (δ : ℝ) where
  op : Module.End ℝ (Sites W n)
  symmetric : ∀ x y, ⟪op x,y⟫ = ⟪x,op y⟫
  gap : ∀ x, ⟪op x,x⟫ ≤ -δ * ‖x‖^2

@[expose] def insertAt (n : ℕ) (i : Fin (m+1)) :
    Fin n × Word n m ≃ Word n (m+1) :=
  Fin.insertNthEquiv (fun _ => Fin n) i

@[expose] def fiber (i : Fin (m+1)) (w : Word n m) :
    Tensor W n (m+1) →ₗ[ℝ] Sites W n where
  toFun z := WithLp.toLp 2 fun a => z (insertAt n i (a,w))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem fiber_inner (i : Fin (m+1)) (z y : Tensor W n (m+1)) :
    ⟪z,y⟫ = ∑ w : Word n m, ⟪fiber i w z,fiber i w y⟫ := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp (insertAt n i), Fintype.sum_prod_type_right]
  rfl

@[expose] def inSlot (A : Site W n δ) (i : Fin (m+1)) :
    Module.End ℝ (Tensor W n (m+1)) where
  toFun z := WithLp.toLp 2 fun v =>
    let aw := (insertAt n i).symm v
    A.op (fiber i aw.2 z) aw.1
  map_add' x y := by
    apply PiLp.ext
    intro v
    let aw := (insertAt n i).symm v
    change A.op (fiber i aw.2 (x+y)) aw.1 =
      A.op (fiber i aw.2 x) aw.1 + A.op (fiber i aw.2 y) aw.1
    rw [map_add, map_add]
    rfl
  map_smul' a x := by
    apply PiLp.ext
    intro v
    let aw := (insertAt n i).symm v
    change A.op (fiber i aw.2 (a • x)) aw.1 = a • A.op (fiber i aw.2 x) aw.1
    rw [map_smul, map_smul]
    rfl

private theorem slot_fiber (A : Site W n δ) (i : Fin (m+1)) (w : Word n m)
    (z : Tensor W n (m+1)) : fiber i w (inSlot A i z) = A.op (fiber i w z) := by
  apply PiLp.ext
  intro a
  let e := insertAt n i
  change A.op (fiber i (e.symm (e (a,w))).2 z) (e.symm (e (a,w))).1 = _
  rw [e.symm_apply_apply]

private theorem slot_gap (A : Site W n δ) (i : Fin (m+1)) (z : Tensor W n (m+1)) :
    ⟪inSlot A i z,z⟫ ≤ -δ * ‖z‖^2 := by
  rw [fiber_inner i, ← real_inner_self_eq_norm_sq, fiber_inner i z z, mul_sum]
  apply sum_le_sum
  intro w _
  rw [slot_fiber, real_inner_self_eq_norm_sq]
  exact A.gap _

/-- D_{m+1} of the model section, summed over the m+1 positions. -/
@[expose] def tensorDiagonal (A : Site W n δ) (m : ℕ) :
    Module.End ℝ (Tensor W n (m+1)) := ∑ i : Fin (m+1), inSlot A i

theorem tensor_symmetric (A : Site W n δ) (x y : Tensor W n (m+1)) :
    ⟪tensorDiagonal A m x,y⟫ = ⟪x,tensorDiagonal A m y⟫ := by
  simp only [tensorDiagonal, LinearMap.sum_apply, sum_inner, inner_sum]
  apply sum_congr rfl
  intro i _
  rw [fiber_inner i, fiber_inner i x (inSlot A i y)]
  simp only [slot_fiber, A.symmetric]

theorem tensor_gap (A : Site W n δ) (x : Tensor W n (m+1)) :
    ⟪tensorDiagonal A m x,x⟫ ≤ -((m:ℝ)+1) * δ * ‖x‖^2 := by
  rw [tensorDiagonal, LinearMap.sum_apply, sum_inner]
  calc
    _ ≤ ∑ _i : Fin (m+1), -δ * ‖x‖^2 := sum_le_sum fun i _ => slot_gap A i x
    _ = -((m:ℝ)+1) * δ * ‖x‖^2 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
      ring1

/-- Duplicate the letter in position i, placing its copy immediately before it. -/
@[expose] def duplicate (i : Fin m) (w : Word n m) : Word n (m+1) :=
  insertAt n i.castSucc (w i, w)

private theorem duplicate_injective (n : ℕ) (i : Fin m) :
    Function.Injective (duplicate (n := n) i) := by
  intro w u h
  exact congrArg Prod.snd ((insertAt n i.castSucc).injective h)

@[expose] def restrictPair (i : Fin m) : Tensor W n (m+1) →ₗ[ℝ] Tensor W n m where
  toFun z := WithLp.toLp 2 fun w => z (duplicate i w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pair_norm (i : Fin m) (z : Tensor W n (m+1)) :
    ‖restrictPair i z‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have he : ∑ w : Word n m, ‖restrictPair i z w‖ ^ 2 =
      ∑ v ∈ univ.image (duplicate (n := n) i), ‖z v‖^2 := by
    rw [sum_image (duplicate_injective n i).injOn]
    rfl
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

/-- The scaled coupling from degree m+1 to m, using γβ = cδ. -/
@[expose] def tensorUpper (c δ : ℝ) (m : ℕ) :
    Tensor W n (m+1) →ₗ[ℝ] Tensor W n m :=
  (-(c*δ)) • ∑ i : Fin m, restrictPair i

theorem tensor_coupling (hc : 0 ≤ c) (hδ : 0 ≤ δ) (m : ℕ)
    (z : Tensor W n (m+1)) :
    ‖tensorUpper c δ m z‖ ≤ (m:ℝ)*c*δ*‖z‖ := by
  rw [tensorUpper, LinearMap.smul_apply, LinearMap.sum_apply, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (mul_nonneg hc hδ)]
  have he : ‖∑ i : Fin m, restrictPair i z‖ ≤ (m:ℝ)*‖z‖ := by
    apply (norm_sum_le _ _).trans
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun (i : Fin m) _ => pair_norm i z))
  calc
    _ ≤ c*δ*((m:ℝ)*‖z‖) := mul_le_mul_of_nonneg_left he (mul_nonneg hc hδ)
    _ = (m:ℝ)*c*δ*‖z‖ := by ring1


/-- The only retained couplings are from degree i+2 to degree i+1. -/
@[expose] def adjacent (c δ : ℝ) (i j : ℕ) :
    Tensor W n (j+1) →ₗ[ℝ] Tensor W n (i+1) :=
  if h : j = i+1 then by
    subst j
    exact tensorUpper c δ (i+1)
  else 0

theorem adjacent_bound (hc : 0 ≤ c) (hδ : 0 ≤ δ) (i j : ℕ) (h : i+1 = j)
    (z : Tensor W n (j+1)) :
    ‖adjacent c δ i j z‖ ≤ (j:ℝ)*c*δ*‖z‖ := by
  subst j
  rw [adjacent, dite_eq_left rfl]
  exact tensor_coupling hc hδ (i+1) z

/-- Ordered tensor lift through degree N, with all input block estimates
derived from the single-site data and the diagonal coordinate restriction. -/
@[expose] def ordered (A : Site W n δ) (N : ℕ) (hc : 0 ≤ c) (hδ : 0 ≤ δ) :
    Blocks (fun i : Fin N => Tensor W n (i.val+1)) δ c where
  D i := tensorDiagonal A i.val
  U i j := adjacent c δ i.val j.val
  symmetric _ := tensor_symmetric A
  dissipative _ := tensor_gap A
  coupling i j := adjacent_bound hc hδ i.val j.val

variable [Nontrivial W] [NeZero n]

/-- The shifted-power bound for the ordered lift at c = √R. With t = τ
this is the Taylor step. With t = τ/2 it is the Chebyshev half step. -/
theorem ordered_power (A : Site W n δ) (N : ℕ) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (ht : 0 ≤ t)
    (hs : ∀ z, ‖(t • generator (ordered A N (Real.sqrt_nonneg R) hδ)) z‖ ≤ ‖z‖) :
    PowerBound (t • generator (ordered A N (Real.sqrt_nonneg R) hδ)) (liftCost R N) :=
  taylor_power hR _ hδ ht hs


/-- On either verified mesh the step-size hypothesis follows from the
generator normalization. The budget is one for Taylor and two for
Chebyshev, so the step below is respectively τ or τ/2. -/
theorem power_on_mesh (A : Site W n δ) (N : ℕ) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    {s : TrialHistory.Scheme} {T α Λ : ℝ} {d : ℕ} (hm : Mesh s T α Λ m d τ)
    (hT : 0 < T) (hα : 0 < α)
    (hH : ∀ z, ‖generator (ordered A N (Real.sqrt_nonneg R) hδ) z‖ ≤ α * ‖z‖) :
    PowerBound ((τ / budget s) • generator (ordered A N (Real.sqrt_nonneg R) hδ))
      (liftCost R N) := by
  have hb : 0 < budget s := by cases s <;> norm_num [budget]
  obtain ⟨_, _, hτ, hstep⟩ := mesh_bounds hm hT hα
  have ht := div_nonneg hτ.le hb.le
  have he : τ / budget s * α ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hb, one_mul]
    exact hstep
  apply ordered_power A N hδ hR ht
  intro z
  rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  apply (mul_le_mul_of_nonneg_left (hH z) ht).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) he

#print axioms Q
#print axioms kernel
#print axioms path
#print axioms column
#print axioms kernel_column
#print axioms kernel_nonneg
#print axioms path_nonneg
#print axioms path_chain
#print axioms path_energy
#print axioms row_energy
#print axioms Majorized
#print axioms Q_nonneg
#print axioms iterate_rows
#print axioms power_of_rows
#print axioms Blocks
#print axioms generator
#print axioms diagonal
#print axioms diag_apply
#print axioms diag_small
#print axioms diag_form
#print axioms diag_symm
#print axioms positive_bound
#print axioms diagonal_nonneg
#print axioms diagonal_bound
#print axioms row_formula
#print axioms one_step
#print axioms shifted_power
#print axioms taylor_power
#print axioms half_eq
#print axioms half_power
#print axioms chebyshev_power
#print axioms operator_bound
#print axioms sup_half_power
#print axioms metric
#print axioms Word
#print axioms Tensor
#print axioms Sites
#print axioms Site
#print axioms insertAt
#print axioms fiber
#print axioms fiber_inner
#print axioms inSlot
#print axioms slot_fiber
#print axioms slot_gap
#print axioms tensorDiagonal
#print axioms tensor_symmetric
#print axioms tensor_gap
#print axioms duplicate
#print axioms duplicate_injective
#print axioms restrictPair
#print axioms pair_norm
#print axioms tensorUpper
#print axioms tensor_coupling
#print axioms adjacent
#print axioms adjacent_bound
#print axioms ordered
#print axioms ordered_power
#print axioms power_on_mesh

end
end
end FisherKPP.ShiftedPower
