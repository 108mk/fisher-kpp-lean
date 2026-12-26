module

public import FisherKPP.PhysicalSimulation
import all FisherKPP.HeatKernel
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Global forward existence for the classical Fisher–KPP grid solution
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.GridSpectrum FisherKPP.ShiftedPower
open scoped NNReal Topology
namespace FisherKPP.Physical
public section
noncomputable section

section Picard
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K L : ℝ≥0} {F : E → E}

/-- A bound L on the vector field lets the Picard radius grow with the horizon. -/
private theorem solve_window (hLip : LipschitzWith K F) (hL : ∀ z, ‖F z‖ ≤ (L:ℝ))
    (x : E) (r : ℝ) (hr : 0 < r) :
    ∃ u : ℝ → E, u 0 = x ∧ ∀ t ∈ Set.Ioo (-r) r, HasDerivAt u (F (u t)) t := by
  let t₀ : Set.Icc (-r) r := ⟨0, neg_nonpos.mpr hr.le, hr.le⟩
  let b : ℝ≥0 := ⟨L*r, mul_nonneg L.coe_nonneg hr.le⟩
  have hp : IsPicardLindelof (fun _ => F) t₀ x b 0 L K := by
    apply IsPicardLindelof.of_time_independent (fun z _ => hL z) hLip.lipschitzOnWith
    change (L:ℝ) * max (r-0) (0 - -r) ≤ (L:ℝ)*r - (↑(0:ℝ≥0):ℝ)
    simp
  obtain ⟨u,h0,hu⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨u,h0,fun t ht => (hu t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)⟩

/-- Use a window of radius |s|+1 to define the value at s, then use
uniqueness on the intersection to differentiate in a fixed window. -/
private theorem bounded_flow (hLip : LipschitzWith K F) (hL : ∀ z, ‖F z‖ ≤ (L:ℝ))
    (x : E) :
    ∃ u : ℝ → E, u 0 = x ∧ ContDiff ℝ 1 u ∧ ∀ t, HasDerivAt u (F (u t)) t := by
  let r := fun s : ℝ => |s|+1
  have pos (s) : 0 < r s := by unfold r; positivity
  have inside (s) : s ∈ Set.Ioo (-(r s)) (r s) :=
    ⟨by unfold r; linarith only [neg_le_abs s], by unfold r; linarith only [le_abs_self s]⟩
  choose y hy hd using fun s => solve_window hLip hL x (r s) (pos s)
  let u := fun t => y t t
  have agree (s t : ℝ) (ht : t ∈ Set.Ioo (-(r s)) (r s)) : u t = y s t := by
    let R := min (r s) (r t)
    have hp : 0 < R := lt_min (pos s) (pos t)
    have hs : Set.Ioo (-R) R ⊆ Set.Ioo (-(r s)) (r s) :=
      Set.Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have ht' : Set.Ioo (-R) R ⊆ Set.Ioo (-(r t)) (r t) :=
      Set.Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    have eq := ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => Set.univ)
      (f := y t) (g := y s)
      (fun _ _ => hLip.lipschitzOnWith) (show (0:ℝ) ∈ Set.Ioo (-R) R from ⟨neg_lt_zero.mpr hp,hp⟩)
      (fun z hz => ⟨hd t z (ht' hz), Set.mem_univ _⟩)
      (fun z hz => ⟨hd s z (hs hz), Set.mem_univ _⟩) ((hy t).trans (hy s).symm)
    have hlow : -t < R := lt_min (by linarith only [ht.1]) (by linarith only [(inside t).1])
    exact eq ⟨by linarith only [hlow],lt_min ht.2 (inside t).2⟩
  have du (t : ℝ) : HasDerivAt u (F (u t)) t := by
    apply (hd t t (inside t)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (inside t).1 (inside t).2] with s hs
    exact agree t s hs
  refine ⟨u,hy 0,?_,du⟩
  have hu : Differentiable ℝ u := fun t => (du t).differentiableAt
  have de : deriv u = F ∘ u := funext fun t => (du t).deriv
  rw [contDiff_one_iff_deriv,de]
  exact ⟨hu,hLip.continuous.comp hu.continuous⟩

end Picard

variable {n : ℕ} {D a β M B : ℝ} {v : Sites ℝ n}

/-- The unmodified vector field of eq:grid in the original physical units. -/
@[expose] def gridField (D a β : ℝ) (z : FieldAt n) : FieldAt n :=
  fun i => rowF D a z i - β * (z i * z i)

private def clip (B : ℝ) (z : FieldAt n) : FieldAt n := fun i => max 0 (min (z i) B)

private theorem clip_mem (hB : 0 ≤ B) (z : FieldAt n) :
    clip B z ∈ Set.Icc (0 : FieldAt n) (fun _ => B) :=
  ⟨fun _ => le_max_left _ _,fun _ => max_le hB (min_le_right _ _)⟩

private theorem clip_dist (B : ℝ) (x y : FieldAt n) :
    dist (clip B x) (clip B y) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  have h := ((LipschitzWith.id.min_const B).const_max 0).dist_le_mul (x i) (y i)
  rw [NNReal.coe_one,one_mul] at h
  exact h.trans (dist_le_pi_dist x y i)

/-- The grid polynomial is smooth on the compact box. Projecting the argument
into that box gives uniform Lipschitz and speed bounds for all state vectors. -/
private theorem clipped_bounds (D a β : ℝ) (hB : 0 ≤ B) :
    ∃ K L : ℝ≥0, LipschitzWith K (fun z : FieldAt n => gridField D a β (clip B z)) ∧
      ∀ z : FieldAt n, ‖gridField D a β (clip B z)‖ ≤ (L:ℝ) := by
  let S := Set.Icc (0 : FieldAt n) (fun _ => B)
  have hc : IsCompact S := isCompact_Icc
  have hd : ContDiff ℝ 1 (gridField (n := n) D a β) := by
    apply contDiff_pi.mpr
    intro i
    have hp (j : Fin n) : ContDiff ℝ 1 (fun z : FieldAt n => z j) :=
      contDiff_apply ℝ (fun _ : Fin n => ℝ) j
    exact (ContDiff.sum (s := univ) (fun j _ => (contDiff_const (c := entry D a i j)).mul
      (hp j))).sub (contDiff_const.mul ((hp i).mul (hp i)))
  obtain ⟨K,hK⟩ := hd.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) hc
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn hd.continuous.continuousOn
  refine ⟨K,⟨max 0 L,le_max_left _ _⟩, LipschitzWith.of_dist_le_mul ?_, fun z =>
    (hL _ (clip_mem hB z)).trans (le_max_right _ _)⟩
  intro x y
  exact (hK.dist_le_mul _ (clip_mem hB x) _ (clip_mem hB y)).trans
    (mul_le_mul_of_nonneg_left (clip_dist B x y) K.coe_nonneg)

/-- Scalar barrier from the minimum principle already used for heat kernels.
An exponential weight turns a weak inward inequality into a strict one. -/
private theorem barrier (f : ℝ → ℝ) (hf : Continuous f) (h0 : 0 ≤ f 0)
    (hd : ∀ t, 0 < t → f t < 0 → ∃ r, 0 ≤ r ∧ HasDerivAt f r t)
    (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t := by
  let p := fun s => Real.exp (-s)
  have hp (s) : HasDerivAt p (p s * -1) s := (hasDerivAt_id' s).neg.exp
  have pos (s) : 0 < p s := Real.exp_pos _
  suffices 0 ≤ p t * f t from nonneg_of_mul_nonneg_right this (pos t)
  apply minimum_principle (fun (_ : Unit) s => p s * f s)
    (fun _ => (continuous_iff_continuousAt.mpr fun s => (hp s).continuousAt).mul hf)
    (fun _ => mul_nonneg (pos _).le h0) _ () ht
  intro _ s hs hneg _
  have hn := neg_of_mul_neg_right hneg (pos s).le
  obtain ⟨r,hr,hd'⟩ := hd s hs hn
  refine ⟨_,?_,(hp s).mul hd'⟩
  linarith only [mul_pos (pos s) (sub_pos.mpr (hn.trans_le hr))]

/-- A missing Dirichlet neighbor contributes zero. -/
private theorem neighbor_sum {z : FieldAt n} (hB : 0 ≤ B) (hz : ∀ j, z j ≤ B) (k : ℕ) :
    (∑ j, if j.val+1 = k then z j else 0) ≤ B := by
  by_cases he : ∃ j : Fin n, j.val+1 = k
  · obtain ⟨j,hj⟩ := he
    rw [sum_eq_single_of_mem j (mem_univ j),ite_eq_left hj]
    · exact hz j
    · intro l _ hne
      exact ite_eq_right (by omega)
  · apply le_trans _ hB
    exact (sum_eq_zero fun j _ => ite_eq_right (fun e => he ⟨j,e⟩)).le

private theorem row_top (hD : 0 < D) (a : ℝ) (hB : 0 ≤ B) {z : FieldAt n}
    (hz : ∀ j, z j ≤ B) (i : Fin n) (hi : z i = B) :
    rowF D a z i ≤ a*B := by
  have hh : 0 ≤ meshRate D n := mul_nonneg hD.le (sq_nonneg _)
  have eq : rowF D a z i = (a - 2*meshRate D n)*z i + meshRate D n *
      ((∑ j, if j.val+1 = i.val then z j else 0) +
       (∑ j, if j.val+1 = i.val+2 then z j else 0)) := by
    simp only [rowF,entry,add_mul,mul_assoc,ite_mul,zero_mul,one_mul,sum_add_distrib,
      sum_ite_eq',ite_eq_left (mem_univ i),← mul_sum,mul_add]
  rw [eq,hi]
  linarith only [mul_le_mul_of_nonneg_left
    (add_le_add (neighbor_sum hB hz i.val) (neighbor_sum hB hz (i.val+2))) hh]

private theorem row_bottom (hD : 0 < D) (a : ℝ) {z : FieldAt n}
    (hz : ∀ j, 0 ≤ z j) (i : Fin n) (hi : z i = 0) :
    0 ≤ rowF D a z i := by
  apply sum_nonneg
  intro j _
  by_cases h : j = i
  · rw [h,hi,mul_zero]
  · apply mul_nonneg _ (hz j)
    rw [entry,ite_eq_right h,meshRate]
    split_ifs <;> positivity

/-- Invariance of the box. On the lower face the off-diagonals are
nonnegative. On the upper face the diffusion can only reduce the
reaction a B - β B², which is nonpositive by the choice of B. -/
private theorem box_invariant (hD : 0 < D) (hB : 0 ≤ B) (ha : a ≤ β*B)
    (u : Curve n) (h0 : ∀ i, u 0 i ∈ Set.Icc (0:ℝ) B)
    (hd : ∀ s, HasDerivAt u (gridField D a β (clip B (u s))) s)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin n) : u t i ∈ Set.Icc (0:ℝ) B := by
  have di (s) := hasDerivAt_pi.mp (hd s) i
  have hc : Continuous (fun s => u s i) :=
    continuous_iff_continuousAt.mpr fun s => (di s).continuousAt
  constructor
  · apply barrier (fun s => u s i) hc (h0 i).1 _ t ht
    intro s _ hs
    have he : clip B (u s) i = 0 := max_eq_left ((min_le_left _ _).trans hs.le)
    refine ⟨_,?_,di s⟩
    rw [gridField,he,mul_zero,mul_zero,sub_zero]
    exact row_bottom hD a (clip_mem hB (u s)).1 i he
  · apply sub_nonneg.mp
    apply barrier (fun s => B-u s i) (continuous_const.sub hc) (sub_nonneg.mpr (h0 i).2) _ t ht
    intro s _ hs
    have he : clip B (u s) i = B := by
      rw [clip,min_eq_right (sub_neg.mp hs).le,max_eq_right hB]
    refine ⟨_,?_,(di s).const_sub B⟩
    rw [neg_nonneg,gridField,he,sub_nonpos]
    exact (row_top hD a hB (clip_mem hB (u s)).2 i he).trans
      ((mul_le_mul_of_nonneg_right ha hB).trans_eq (mul_assoc _ _ _))

/-- Global forward existence in physical units, including the equation at
time zero. A single C¹ extension on ℝ serves every nonnegative horizon.
No positivity of the spectral gap or upper bound on R is required. -/
theorem global_exists (hD : 0 < D) (a : ℝ) (hβ : 0 < β) (hM : 0 ≤ M)
    (hv : ∀ i, 0 ≤ v i) :
    ∃ u : Curve n, Solution D a β M v u ∧ ContDiff ℝ 1 u ∧
      (∀ t, 0 ≤ t → HasDerivAt u (gridField D a β (u t)) t) ∧
      ∀ t, 0 ≤ t → ∀ i, 0 ≤ u t i ∧ u t i ≤ max (M * ‖v‖) (a/β) := by
  let B := max (M * ‖v‖) (a/β)
  have hB : 0 ≤ B := (mul_nonneg hM (norm_nonneg _)).trans (le_max_left _ _)
  have ha : a ≤ β*B := by
    rw [mul_comm]
    exact (div_le_iff₀ hβ).mp (le_max_right _ _)
  obtain ⟨K,L,hLip,hL⟩ := clipped_bounds (n := n) D a β hB
  obtain ⟨u,h0,hc,hd⟩ := bounded_flow hLip hL (fun i => M*v i)
  have hx (i) : u 0 i ∈ Set.Icc (0:ℝ) B := by
    rw [h0]
    have hi : v i ≤ ‖v‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le v i))
    exact ⟨mul_nonneg hM (hv i),(mul_le_mul_of_nonneg_left hi hM).trans (le_max_left _ _)⟩
  have hbox := box_invariant hD hB ha u hx hd
  have hu (t) (ht : 0 ≤ t) : HasDerivAt u (gridField D a β (u t)) t := by
    have he : clip B (u t) = u t := by
      funext i
      rw [clip,min_eq_left (hbox t ht i).2,max_eq_right (hbox t ht i).1]
    simpa only [he] using hd t
  refine ⟨u,⟨?_,?_,?_⟩,hc,hu,hbox⟩
  · exact fun i => (continuous_apply i).comp hc.continuous
  · exact fun i => congrFun h0 i
  · exact fun t ht i => hasDerivAt_pi.mp (hu t ht.le) i

/-- The linear envelope in the truncation argument follows for the global solution
by applying the existing grid comparison to the difference ℓ - u. -/
theorem Solution.linear_bound [NeZero n] {u : Curve n} (e : Solution D a β M v u)
    (hD : 0 < D) (hβ : 0 < β) (t : ℝ) (ht : 0 ≤ t) (i : Fin n) :
    u t i ≤ linear D a M v t i := by
  apply sub_nonneg.mp
  apply positive_forcing hD a (fun s j => linear D a M v s j - u s j)
    (fun j => (continuous_iff_continuousAt.mpr fun s =>
      (linear_deriv D a M v s j).continuousAt).sub (e.cont j)) _ _ ht i
  · intro j
    rw [linear_heat,heat_zero,mul_zero,neg_zero,Real.exp_zero,one_mul,e.start,sub_self]
  · intro s hs j
    refine ⟨_,?_,(linear_deriv D a M v s j).sub (e.diff s hs j)⟩
    rw [row_sub]
    exact sub_le_sub_left (sub_le_self _ (mul_nonneg hβ.le (mul_self_nonneg _))) _

open FisherKPP.TrialHistory FisherKPP.Stages FisherKPP.Theorem11_2
open FisherKPP.ShiftRobustness

/-- Supply the solution premise of physical11_3 once for all schemes and
all terminal times. The initial norm is M, the initial direction is v.
The readout conclusions are those of the previously checked theorem. -/
theorem global11_3 [NeZero n] (hD : 0 < D) (hδ : 0 < gap n D a)
    (hM : 0 < M) (hβ : 0 < β) {R : ℝ} (hdef : R = β*M / gap n D a) (hr : R < 1)
    (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1) :
    ∃ u : Curve n, Solution D a β M v u ∧ ContDiff ℝ 1 u ∧
      (∀ t, 0 ≤ t → ∀ i, 0 ≤ u t i ∧ u t i ≤ linear D a M v t i) ∧
      ∀ (s : Scheme) (α₀ ε T ζ : ℝ), 0 < α₀ → α₀ ≤ transform n v 0 →
      0 < ε → ε ≤ 1 → 0 < T → T*|ζ| ≤ 1/8 →
      let K := order R ε
      let C := liftCost R K
      let A := normalization n K D a R
      let m₀ := ⌈T*A/budget s⌉₊
      let m := ⌈T*FisherKPP.ShiftRobustness.pad A T/budget s⌉₊
      growth T ζ ≤ 8/7 ∧ m₀ ≤ m ∧ m ≤ m₀+1 ∧
      ∃ hK : NeZero K, letI := hK; ∃ d,
        PhysicalOutcome s m d T (T/m) (FisherKPP.ShiftRobustness.pad A T)
          (robustUpper s T ζ C) R ε α₀ ζ K hD a v u ∧
        (0 ≤ -ζ → -ζ ≤ min (gap n D a) (1/(8*T)) →
          PhysicalOutcome s m₀ d T (T/m₀) A (upper s C) R ε α₀ ζ K hD a v u) := by
  obtain ⟨u,e,hc,_,hb⟩ := global_exists hD a hβ hM.le hv
  refine ⟨u,e,hc,fun t ht i => ⟨(hb t ht i).1,e.linear_bound hD hβ t ht i⟩,?_⟩
  intro s α₀ ε T ζ ha hav he he1 hT hz
  exact physical11_3 s hD hδ hM hβ hdef hr hv hv1 e ha hav he he1 hT hz

#print axioms solve_window
#print axioms bounded_flow
#print axioms gridField
#print axioms clip
#print axioms clip_mem
#print axioms clip_dist
#print axioms clipped_bounds
#print axioms barrier
#print axioms neighbor_sum
#print axioms row_top
#print axioms row_bottom
#print axioms box_invariant
#print axioms global_exists
#print axioms Solution.linear_bound
#print axioms global11_3

end
end
end FisherKPP.Physical
