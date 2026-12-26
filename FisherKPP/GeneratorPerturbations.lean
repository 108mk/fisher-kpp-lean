module

public import FisherKPP.QueryConstants
import all FisherKPP.Theorem11_2
import all FisherKPP.StageSystems

/-!
# Other generator perturbations
-/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.TrialHistory FisherKPP.InverseBounds FisherKPP.Stages
open FisherKPP.GridSpectrum FisherKPP.ShiftedPower FisherKPP.Theorem11_2
open FisherKPP.ShiftRobustness
open FisherKPP.LiftedGenerator (Lift project project_norm)
namespace FisherKPP.Physical
public section
noncomputable section

variable {n N m d : ℕ} {s : Scheme} {τ R ε α₀ D a β z U η T α ζ : ℝ}

/-- Only the auxiliary equations depend on the generator. -/
@[expose] def perturbationFactor : Scheme → ℝ
  | .taylor => 2
  | .chebyshev => 3

theorem perturbationFactor_pos (s : Scheme) : 0 < perturbationFactor s := by
  cases s <;> norm_num [perturbationFactor]

section LocalBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Include the start coefficient in the Euclidean estimate. Separating
it from the auxiliary sum would lose the constant three. -/
theorem perturbation_profile (d : ℕ) (v : E) (g : ℕ → E) (θ : ℝ) :
    ‖ChebyshevLocal.profile d v g θ‖ ≤ 3 * block d v g := by
  have hs : ∑ i ∈ range d, (dyadic (i+1))⁻¹ ^ 2 ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ d))
      (fun _ _ _ => sq_nonneg _)).trans (TaylorLocal.scale_sum d)
  let a := auxSize d g
  have ha : 0 ≤ a := sqrt_nonneg _
  have hb : 0 ≤ block d v g := sqrt_nonneg _
  have hc : ‖v‖ + 2*√2*a ≤ 3*block d v g := by
    apply le_of_sq_le_sq _ (by positivity)
    have hi : (‖v‖ + 2*√2*a)^2 + (2*√2*‖v‖-a)^2 =
        (1+4*(√2)^2)*(‖v‖^2+a^2) := by ring
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hi
    rw [mul_pow,FisherKPP.Stages.block_sq]
    change _ ≤ (3:ℝ)^2*(‖v‖^2+a^2)
    linarith only [hi,sq_nonneg (2*√2*‖v‖-a)]
  unfold ChebyshevLocal.profile
  apply (norm_add_le _ _).trans
  apply le_trans _ hc
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ range d, 2 * ((dyadic (i+1))⁻¹ * ‖g (i+1)‖) := by
      apply sum_le_sum
      intro i _
      have hi : 0 < dyadic (i+1) := by unfold dyadic; positivity
      rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hi,div_eq_mul_inv,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr hi).le
      exact (abs_sub _ _).trans ((add_le_add (abs_cos_le_one _) le_rfl).trans (by norm_num))
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (Real.sum_mul_le_sqrt_mul_sqrt (range d) (fun i => (dyadic (i+1))⁻¹)
        (fun i => ‖g (i+1)‖)).trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hs) ha)

theorem perturbation_M (hd : 1 ≤ d) (v : E) (g : ℕ → E) :
    √(∑ i ∈ range d, ‖chebM d v g i‖^2) ≤ 3 * block d v g :=
  sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (sqrt_nonneg _),
    ChebyshevLocal.M_bound hd v g (perturbation_profile d v g)⟩

/-- Bound the change of the generator branch on one interval. -/
private theorem local_change (s : Scheme) (hd : 1 ≤ d) (ht : 0 < τ)
    (P : E →L[ℝ] E) (v : E) (g : ℕ → E) :
    let f := fun j => auxRow s d τ P.toLinearMap v g j - ((j:ℝ)/dyadic j) • g j
    ∑ i ∈ range d, ‖f (i+1)‖^2 ≤ (perturbationFactor s*τ*‖P‖*block d v g)^2 := by
  intro f
  have hsub (a b : E) : a - b - a = -b := by abel
  cases s with
  | taylor =>
    have hrow (i : ℕ) : ‖f (i+1)‖ ≤ 2*τ*‖P‖*‖TaylorLocal.join v g i‖ := by
      have hj : (if i+1 = 1 then v else g (i+1-1)) = TaylorLocal.join v g i := by
        simp [TaylorLocal.join]
      have hw := FisherKPP.Theorem11_2.shift_coeff i
      simp only [f,auxRow,hj,hsub,norm_neg,norm_smul,
        Real.norm_of_nonneg hw.1,Real.norm_of_nonneg ht.le]
      have h := mul_le_mul hw.2 (mul_le_mul_of_nonneg_left
        (P.le_opNorm (TaylorLocal.join v g i)) ht.le) (by positivity) (by norm_num)
      exact h.trans_eq (by ring)
    apply (sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2)).trans
    simp only [mul_pow,← mul_sum,perturbationFactor]
    rw [← TaylorLocal.stack_energy]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.le_succ d)) (fun _ _ _ => sq_nonneg _)) (by positivity)
  | chebyshev =>
    let b := chebM d v g
    let c := τ/2*‖P‖
    have hc : 0 ≤ c := by unfold c; positivity
    have hrow (i : ℕ) : ‖f (i+1)‖ ≤ c*‖ChebyshevLocal.shift b (i+1)‖ := by
      simp only [f,auxRow,hsub,norm_neg,norm_smul,neg_div,
        Real.norm_of_nonneg (by positivity : 0 ≤ τ/2)]
      unfold c
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (P.le_opNorm _) (by positivity)
    have hb := ChebyshevLocal.shift_bound (r := d) b (by simp [b,chebM])
    have hu : c*auxSize d (ChebyshevLocal.shift b) ≤ 3*τ*‖P‖*block d v g := by
      apply (mul_le_mul_of_nonneg_left (hb.trans
        (mul_le_mul_of_nonneg_left (perturbation_M hd v g) (by norm_num))) hc).trans
      exact le_of_eq (by unfold c; ring)
    apply (sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2)).trans
    have hs : 0 ≤ auxSize d (ChebyshevLocal.shift b) := sqrt_nonneg _
    have hh := pow_le_pow_left₀ (mul_nonneg hc hs) hu 2
    rw [mul_pow c,auxSize,sq_sqrt (by positivity),mul_sum] at hh
    simpa only [mul_pow,perturbationFactor] using hh

/-- These are precisely the interval-diagonal changes. The start rows
and all copy rows vanish in branch 1, including the inter-interval links. -/
theorem changed_rows (s : Scheme) (m d : ℕ) (τ : ℝ) (H P : Module.End ℝ E)
    (x : Rows E) :
    (L s m d (clock m) τ (H+P) x).pack m d =
      (L s m d (clock m) τ H x).pack m d + (piece s m d (clock m) τ P x 1).pack m d := by
  apply PiLp.ext
  rintro ((i|⟨i,j⟩)|l)
  · simp [Rows.pack,piece,L]
  · cases s <;> simp only [Rows.pack,PiLp.add_apply,PiLp.toLp_apply,Sum.elim_inl,
      Sum.elim_inr,piece,one_ne_zero,↓reduceIte,L,auxRow,LinearMap.add_apply,smul_add] <;> abel
  · simp [Rows.pack,piece,L]

private theorem changed_rows_norm (s : Scheme) (m : ℕ) (hd : 1 ≤ d) (ht : 0 < τ)
    (P : E →L[ℝ] E) (x : Rows E) :
    ‖(piece s m d (clock m) τ P.toLinearMap x 1).pack m d‖ ≤
      perturbationFactor s*τ*‖P‖*‖x.pack m d‖ := by
  have hp := perturbationFactor_pos s
  apply le_of_sq_le_sq _ (by positivity)
  rw [pack_norm_sq,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (FisherKPP.Theorem11_2.physical x m d)
    (sq_nonneg _))
  simp only [piece,one_ne_zero,↓reduceIte,L,norm_zero,zero_pow (by decide : 2 ≠ 0),
    sum_const_zero,add_zero,zero_add,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_pow]
  exact local_change s hd ht P (x.start (i+1)) (x.aux (i+1))

end LocalBounds

section Blocks
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

/-- Construct the continuous linear perturbation, even before imposing
a smallness hypothesis. The matrix P can mix all lift coordinates.
We reuse the free branch at auxiliary scale 1/τ to get a linear map
on the packed space. Its scale cancels and the original rows are fixed. -/
theorem generator_change (s : Scheme) (hm : 1 ≤ m) (hd : 1 ≤ d) (ht : 0 < τ)
    (P : E →L[ℝ] E) :
    ∃ Δ : History E m d →L[ℝ] History E m d,
      (∀ x : Rows E, Δ (x.pack m d) = (piece s m d (clock m) τ P.toLinearMap x 1).pack m d) ∧
      ‖Δ‖ ≤ perturbationFactor s*τ*‖P‖ := by
  have hs : τ * τ⁻¹ ≤ budget s := by
    rw [mul_inv_cancel₀ ht.ne']
    cases s <;> norm_num [budget]
  obtain ⟨F,_,hf⟩ := branch_map (E := E) hm hd ht (inv_pos.mpr ht) hs 1
  let A : Module.End ℝ (History E m d) := weight s 1 • F.restrictScalars ℝ
  let M : Module.End ℝ (History E m d) :=
    { toFun := fun y => WithLp.toLp 2 fun i => τ • P (A y i)
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        simp [map_add,smul_add]
      map_smul' := by
        intro c y
        apply PiLp.ext
        intro i
        simp [map_smul,smul_comm τ c] }
  let Δ := LinearMap.toContinuousLinearMap M
  have hr (x : Rows E) : Δ (x.pack m d) =
      (piece s m d (clock m) τ P.toLinearMap x 1).pack m d := by
    apply PiLp.ext
    intro i
    change τ • P ((weight s 1 • F (x.pack m d)) i) = _
    rw [hf]
    change τ • P.toLinearMap (free s m d τ τ⁻¹ 1 x i) = _
    rw [FisherKPP.Theorem11_2.free_query,smul_inv_smul₀ ht.ne']
  refine ⟨Δ,hr,?_⟩
  have hp := perturbationFactor_pos s
  apply Δ.opNorm_le_bound (by positivity)
  intro y
  obtain ⟨x,rfl⟩ := pack_surjective m d y
  rw [hr]
  exact changed_rows_norm s m hd ht P x

end Blocks

section Inverse
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {e g : X ≃L[ℝ] X}

/-- The second inequality compares the change with the new solution.
It avoids a second factor of (1-η)⁻¹ in the amplitude estimate. -/
@[expose] def SolveChange (x y : X) (η : ℝ) : Prop :=
  ‖y-x‖ ≤ η/(1-η)*‖x‖ ∧ ‖y-x‖ ≤ η*‖y‖ ∧
  ‖y-x‖/‖x‖ ≤ η/(1-η) ∧ (1-η)*‖y‖ ≤ ‖x‖

omit [NormedSpace ℝ X] in
private theorem solve_change_of_back {x y : X} (hη : 0 ≤ η) (h1 : η < 1)
    (hb : ‖y-x‖ ≤ η*‖y‖) : SolveChange x y η := by
  have hpos := sub_pos.mpr h1
  have hl : (1-η)*‖y‖ ≤ ‖x‖ := by linarith only [norm_le_norm_sub_add y x,hb]
  have hf : ‖y-x‖ ≤ η/(1-η)*‖x‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hpos]
    linarith only [mul_le_mul_of_nonneg_right hb hpos.le,mul_le_mul_of_nonneg_left hl hη]
  refine ⟨hf,hb,?_,hl⟩
  rcases (norm_nonneg x).eq_or_lt with h|h
  · rw [← h,div_zero]; positivity
  exact (div_le_iff₀ h).mpr hf

/-- Finite-dimensional proof of the Neumann bound. Injectivity follows
from the exact correction identity before we construct the inverse. -/
theorem inverse_change [FiniteDimensional ℝ X] (Δ : X →L[ℝ] X)
    (hi : ‖e.symm.toContinuousLinearMap‖ ≤ U)
    (hd : U*‖Δ‖ ≤ η) (h1 : η < 1) :
    ∃ g : X ≃L[ℝ] X, (∀ x, g x = e x + Δ x) ∧
      ‖g.symm.toContinuousLinearMap‖ ≤ U/(1-η) ∧
      ∀ f, SolveChange (e.symm f) (g.symm f) η := by
  let M := e.toContinuousLinearMap + Δ
  have hu := (norm_nonneg _).trans hi
  have hη := (mul_nonneg hu (norm_nonneg _)).trans hd
  have hp := sub_pos.mpr h1
  have hb (x : X) : SolveChange (e.symm (M x)) x η := by
    apply solve_change_of_back hη h1
    change ‖x-e.symm (e x+Δ x)‖ ≤ _
    rw [map_add,e.symm_apply_apply,show x-(x+e.symm (Δ x)) = -e.symm (Δ x) by abel,norm_neg]
    apply (e.symm.toContinuousLinearMap.le_opNorm _).trans
    apply (mul_le_mul hi (Δ.le_opNorm x) (norm_nonneg _) hu).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  have hest (x : X) : ‖x‖ ≤ U/(1-η)*‖M x‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
    exact (hb x).2.2.2.trans ((e.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _)))
  have hinj : Function.Injective M.toLinearMap := by
    apply (injective_iff_map_eq_zero M.toLinearMap).mpr
    intro x hx
    change M x = 0 at hx
    have hh := hest x
    rw [hx,norm_zero,mul_zero] at hh
    exact norm_le_zero_iff.mp hh
  let g := (LinearEquiv.ofInjectiveEndo M.toLinearMap hinj).toContinuousLinearEquiv
  refine ⟨g,fun _ => rfl,?_,?_⟩
  · apply g.symm.toContinuousLinearMap.opNorm_le_bound (div_nonneg hu hp.le)
    intro f
    have hh := hest (g.symm f)
    change ‖g.symm f‖ ≤ _ * ‖g (g.symm f)‖ at hh
    rwa [g.apply_symm_apply] at hh
  · intro f
    have hh := hb (g.symm f)
    change SolveChange (e.symm (g (g.symm f))) (g.symm f) η at hh
    rwa [g.apply_symm_apply] at hh

end Inverse

section Projection
variable {X V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem direction_le_one (x : X) : ‖direction x‖ ≤ 1 := by
  rw [direction,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹)]
  rcases (norm_nonneg x).eq_or_lt with h|h
  · simp [← h]
  exact (inv_mul_cancel₀ h.ne').le

private theorem undo_direction (x : X) : ‖x‖ • direction x = x := by
  by_cases h : x = 0
  · simp [h]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) x

/-- Weighted normalization inequality. It also holds at the zero vector
with the totalized definition of direction used by Theorem 11.3. -/
theorem normalization_change (x y : X) :
    ‖direction y-direction x‖*‖x‖ ≤ 2*‖y-x‖ := by
  have he : ‖x‖ • (direction y-direction x) =
      (‖x‖-‖y‖) • direction y + (y-x) := by
    rw [smul_sub,sub_smul,undo_direction,undo_direction]
    abel
  rw [mul_comm,← Real.norm_of_nonneg (norm_nonneg x),← norm_smul,he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,two_mul]
  apply add_le_add _ le_rfl
  exact (mul_le_of_le_one_right (abs_nonneg _) (direction_le_one _)).trans
    ((abs_norm_sub_norm_le x y).trans_eq (norm_sub_rev x y))

/-- The same normalized uniform-copy projection as in Theorem 11.3,
now on arbitrary inputs, including differences of two histories. -/
@[expose] def copyMap (m d : ℕ) (π₁ : X →ₗ[ℝ] V) : History X m d →ₗ[ℝ] V where
  toFun := copies π₁
  map_add' x y := by simp [copies,map_add,sum_add_distrib,smul_add]
  map_smul' c x := by simp [copies,map_smul,Finset.smul_sum,smul_comm c]

theorem copyMap_contract (hm : 1 ≤ m) {π₁ : X →ₗ[ℝ] V}
    (hπ : ∀ x, ‖π₁ x‖ ≤ ‖x‖) (x : History X m d) : ‖copyMap m d π₁ x‖ ≤ ‖x‖ := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have ha : ∑ i : Fin m, ‖x (.inr i)‖^2 ≤ ‖x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (by positivity)
  have hh := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin m))
    (fun _ => (1:ℝ)) (fun i => ‖x (.inr i)‖)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  change ‖(√(m:ℝ))⁻¹ • ∑ i : Fin m, π₁ (x (.inr i))‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (√(m:ℝ))⁻¹),
    inv_mul_le_iff₀ (sqrt_pos.mpr hp)]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun i _ => hπ (x (.inr i)))).trans
  exact hh.trans (mul_le_mul_of_nonneg_left
    ((sqrt_le_sqrt ha).trans_eq (sqrt_sq (norm_nonneg _))) (sqrt_nonneg _))

private theorem project_norm_div (p : X →ₗ[ℝ] V) (x : X) :
    ‖p (direction x)‖ = ‖p x‖/‖x‖ := by
  rw [direction,map_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),
    div_eq_inv_mul]

private theorem projected_direction (p : X →ₗ[ℝ] V) {x : X} (hx : 0 < ‖x‖) :
    direction (p (direction x)) = direction (p x) := by
  rw [show direction x = ‖x‖⁻¹ • x from rfl,map_smul,positive_scale (inv_pos.mpr hx)]

@[expose] def ProjectedChange (w w' : V) (z η : ℝ) : Prop :=
  (1-η)/(3*z)-η ≤ ‖w'‖ ∧ ‖w'‖ ≤ 1 ∧
  (6*z*η/(1-η) < 1 →
    0 < ‖w'‖ ∧ ‖direction w'-direction w‖ ≤ 6*z*η/(1-η))

theorem projected_change (p : X →ₗ[ℝ] V) (hπ : ∀ v, ‖p v‖ ≤ ‖v‖)
    {x y : X} (h : SolveChange x y η) (hz : 0 < z) (hη : 0 ≤ η) (h1 : η < 1)
    (ha : 1/(3*z) ≤ ‖p (direction x)‖) :
    ProjectedChange (p (direction x)) (p (direction y)) z η := by
  have hx : 0 < ‖x‖ := by
    by_contra! hh
    have hx0 := norm_le_zero_iff.mp hh
    have h0 : 0 < ‖p (direction x)‖ := lt_of_lt_of_le (by positivity) ha
    simp [hx0,direction] at h0
  have hy : 0 < ‖y‖ := by
    by_contra! hh
    have hb := h.2.1
    rw [norm_le_zero_iff.mp hh,zero_sub,norm_neg,norm_zero,mul_zero] at hb
    exact hx.not_ge hb
  have hden := sub_pos.mpr h1
  have h3 : 0 < 3*z := by positivity
  rw [project_norm_div,div_le_div_iff₀ h3 hx,one_mul] at ha
  have hp : 0 < ‖p x‖ := pos_of_mul_pos_left (hx.trans_le ha) h3.le
  have hdist : ‖p y - p x‖ ≤ ‖y-x‖ := by rw [← map_sub]; exact hπ _
  have hnorm : ‖p x‖ ≤ η*‖y‖ + ‖p y‖ := by
    apply (norm_le_norm_sub_add (p x) (p y)).trans
    rw [norm_sub_rev]
    exact add_le_add (hdist.trans h.2.1) le_rfl
  have hlow : (1-η)/(3*z)-η ≤ ‖p (direction y)‖ := by
    rw [project_norm_div,le_div_iff₀ hy,sub_mul,div_mul_eq_mul_div,
      sub_le_iff_le_add,div_le_iff₀ h3]
    linarith only [h.2.2.2,ha,mul_le_mul_of_nonneg_right hnorm h3.le]
  refine ⟨hlow,(hπ _).trans (direction_le_one _),?_⟩
  intro hs
  have hpos : 0 < (1-η)/(3*z)-η := by
    rw [sub_pos,lt_div_iff₀ h3]
    linarith only [(div_lt_iff₀ hden).mp hs,mul_nonneg hη hz.le]
  refine ⟨hpos.trans_le hlow,?_⟩
  rw [projected_direction p hy,projected_direction p hx]
  apply (mul_le_mul_iff_left₀ hp).mp
  apply (normalization_change (p x) (p y)).trans
  have he := (hdist.trans h.1).trans (mul_le_mul_of_nonneg_left ha (div_nonneg hη hden.le))
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Projection

/-- Check the two strict thresholds with rational arithmetic. -/
theorem perturbation_threshold (hz : 1 ≤ z) (he : 0 < ε) (he1 : ε ≤ 1)
    (hη : 0 ≤ η) (ht : η ≤ ε/(100*z)) :
    η < 1 ∧ 6*z*η/(1-η) < 0.061*ε ∧ 1/(6*z) < (1-η)/(3*z)-η := by
  have hp := zero_lt_one.trans_le hz
  have h0 := (le_div_iff₀ (by positivity : 0 < 100*z)).mp ht
  have hu : η ≤ 1/100 := by
    linarith only [h0,he1,le_mul_of_one_le_right hη hz]
  have h1 : η < 1 := by linarith
  refine ⟨h1,?_,?_⟩
  · rw [div_lt_iff₀ (sub_pos.mpr h1)]
    linarith only [h0,he,mul_le_mul_of_nonneg_right hu he.le]
  · rw [lt_sub_iff_add_lt]
    field_simp
    linarith only [h0,he1,hu]

private theorem generator_allowance (he : 0 < ε) :
    12*√2*ε/100 + (0.061*ε+ε/2) < ε := by
  have h : √2 ≤ (1.5:ℝ) := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  linarith only [mul_le_mul_of_nonneg_right h he.le,he]

section Amplification
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {w y target : V}

omit [InnerProductSpace ℝ V] in
private theorem change_triangle (a b c : V) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

/-- With twice the readout parameter, normalization of the compiled
attempt adds at most the stated 12√2 ε/100. -/
theorem doubled_error (hz : 1 ≤ z) (he : 0 < ε) (hy : 1/(6*z) < ‖y‖)
    (q : Attempt y (2*z) ε) :
    ‖direction q.compiled-direction y‖ ≤ 12*√2*ε/100 := by
  have hp := zero_lt_one.trans_le hz
  have hf : 1 ≤ √2*q.flag := by
    apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) q.flag_pos)
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [q.flag_prob]
  have hfp : 0 < q.flag := pos_of_mul_pos_right (zero_lt_one.trans_le hf) (sqrt_nonneg _)
  have hb : 1 ≤ 6*z*√2*‖q.flag • y‖ := by
    rw [norm_smul,Real.norm_of_nonneg hfp.le]
    have hv : 1 ≤ 6*z*‖y‖ := by
      linarith only [(div_lt_iff₀ (by positivity : 0 < 6*z)).mp hy]
    linarith only [one_le_mul_of_one_le_of_one_le hv hf]
  have hnorm : 0 < ‖q.flag • y‖ :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hb) (by positivity)
  have hdist := (change_triangle q.compiled q.solver (q.flag • y)).trans
    (add_le_add q.synthesis q.approximation)
  rw [← positive_scale hfp y]
  apply (mul_le_mul_iff_left₀ hnorm).mp
  apply (normalization_change (q.flag • y) q.compiled).trans
  apply (mul_le_mul_of_nonneg_left hdist (by norm_num : (0:ℝ) ≤ 2)).trans
  field_simp
  linarith only [hb]

/-- Success and strict distance on every successful branch, in a common
phase up to sign. TrialBudget reuses the four-trial accounting at 2Z. -/
@[expose] def DoubledRun (y target : V) (z ε : ℝ) : Prop :=
  Nonempty (Attempt y (2*z) ε) ∧ ∀ q : Attempt y (2*z) ε,
    ‖direction q.compiled - direction y‖ ≤ 12*√2*ε/100 ∧
    ‖direction q.compiled - direction target‖ < ε ∧
    let θ := arcsin (‖q.compiled‖/√2)
    ∃ b : ℕ, let J := (2:ℕ)^b;
      8*(2*z) ≤ (J:ℝ) ∧ (J:ℝ) < 16*(2*z) ∧
      2/3 < 1-(1-meanSuccess θ J)^4 ∧ TrialBudget J (2*z) ε ∧
      ∀ j < J, (orbit θ j).1 ≠ 0 →
        ∃ σ : ℝ, |σ| = 1 ∧
          ‖σ • direction ((orbit θ j).1 • direction q.compiled) - direction target‖ < ε

theorem doubled_run (hz : 1 ≤ z) (he : 0 < ε) (he1 : ε ≤ 1)
    (hy : 1/(6*z) < ‖y‖) (hy1 : ‖y‖ ≤ 1)
    (hd : ‖direction y-direction w‖ < 0.061*ε)
    (hw : ‖direction w-direction target‖ ≤ ε/2) : DoubledRun y target z ε := by
  have hz2 : 1 ≤ 2*z := by linarith
  have hr : Readable y y (2*z) ε := by
    refine ⟨?_,(pow_le_pow_left₀ (norm_nonneg y) hy1 2).trans_eq (one_pow _),?_⟩
    · have hz0 := zero_lt_one.trans_le hz
      apply le_trans _ (pow_le_pow_left₀ (by positivity) hy.le 2)
      rw [div_pow,one_pow]
      exact le_of_eq (by ring)
    · rw [sub_self,norm_zero]; positivity
  obtain ⟨existsAttempt,hamp⟩ := joint_test hr hz2 he he1
  refine ⟨existsAttempt,?_⟩
  intro q
  have he' := doubled_error hz he hy q
  have hd' : ‖direction q.compiled-direction target‖ < ε := by
    apply lt_of_le_of_lt (change_triangle _ (direction y) _)
    apply lt_of_le_of_lt (add_le_add he' ((change_triangle _ (direction w) _).trans
      (add_le_add hd.le hw)))
    exact generator_allowance he
  refine ⟨he',hd',?_⟩
  have hc := (fair_flag hr hz2 he he1 q).2.2.1
  obtain ⟨b,h1,h2,_,hp,hb⟩ := amplified_cutoff (hamp q)
  refine ⟨b,h1,h2,hp,hb,?_⟩
  intro j _ hj
  obtain ⟨σ,hσ,heq⟩ := signed_direction hj (direction q.compiled)
  refine ⟨σ,hσ,?_⟩
  rw [heq,show direction (direction q.compiled) = direction q.compiled from
    positive_scale (inv_pos.mpr hc) q.compiled]
  exact hd'

theorem small_perturbation (hz : 1 ≤ z) (he : 0 < ε) (he1 : ε ≤ 1)
    (hη : 0 ≤ η) (ht : η ≤ ε/(100*z))
    (h : ProjectedChange w y z η) (hw : Readable w target z ε) :
    ‖direction y-direction w‖ < 0.061*ε ∧ 1/(6*z) < ‖y‖ ∧
    DoubledRun y target z ε := by
  obtain ⟨_,hd,ha⟩ := perturbation_threshold hz he he1 hη ht
  have hh := (h.2.2 (hd.trans (by linarith only [he1]))).2.trans_lt hd
  have hl := ha.trans_le h.1
  exact ⟨hh,hl,doubled_run hz he he1 hl h.2.1 hh hw.2.2⟩

end Amplification

section FixedHistory
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The matrix Δ exists independently of the inverse budget. The same
operator is used in the representation, inverse estimate and perturbed
readout. The solve estimates hold for all right-hand sides f. -/
@[expose] def GeneratorStability (s : Scheme) (τ : ℝ) (H : Module.End ℝ E)
    (e : History E m d ≃L[ℝ] History E m d) (π₁ : E →ₗ[ℝ] V)
    (v : E) (target : V) (z ε : ℝ) : Prop :=
  let w := copies π₁ (solvedState e v)
  ∀ P : E →L[ℝ] E, ∃ Δ : History E m d →L[ℝ] History E m d,
    (∀ x : Rows E, Δ (x.pack m d) = (piece s m d (clock m) τ P.toLinearMap x 1).pack m d) ∧
    ‖Δ‖ ≤ perturbationFactor s*τ*‖P‖ ∧
    ∀ U, inverseNorm e ≤ U →
      let η := perturbationFactor s*τ*U*‖P‖
      (η ≤ ε/(100*z) → η < 1) ∧
      (η < 1 → ∃ g : History E m d ≃L[ℝ] History E m d,
        (∀ x, g x = e x + Δ x) ∧
        Represents s (clock m) τ (H+P.toLinearMap) g ∧
        inverseNorm g ≤ U/(1-η) ∧
        (∀ f, SolveChange (e.symm f) (g.symm f) η) ∧
        let y := copies π₁ (solvedState g v)
        ProjectedChange w y z η ∧
        (η ≤ ε/(100*z) → ‖direction y-direction w‖ < 0.061*ε ∧
          1/(6*z) < ‖y‖ ∧ DoubledRun y target z ε))

variable [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

/-- Main fixed-history result. There is no commutation or sign restriction
on the generator perturbation. The input vector is held fixed. -/
theorem fixed_generator_perturbation (hm : 1 ≤ m) (hd : 1 ≤ d) (ht : 0 < τ)
    {e : History E m d ≃L[ℝ] History E m d} {H : Module.End ℝ E}
    (hL : Represents s (clock m) τ H e) {π₁ : E →ₗ[ℝ] V}
    (hπ : ∀ x, ‖π₁ x‖ ≤ ‖x‖) {v : E} {target : V}
    (hz : 1 ≤ z) (he : 0 < ε) (he1 : ε ≤ 1)
    (hr : Readable (copies π₁ (solvedState e v)) target z ε) :
    GeneratorStability s τ H e π₁ v target z ε := by
  unfold GeneratorStability
  intro w P
  obtain ⟨Δ,hrows,hΔ⟩ := generator_change s hm hd ht P
  refine ⟨Δ,hrows,hΔ,?_⟩
  intro U hi η
  have hu := (show 0 ≤ inverseNorm e from e.symm.toContinuousLinearMap.opNorm_nonneg).trans hi
  have hb : U*‖Δ‖ ≤ η := (mul_le_mul_of_nonneg_left hΔ hu).trans_eq (by unfold η; ring)
  have hη := (mul_nonneg hu Δ.opNorm_nonneg).trans hb
  refine ⟨fun h => (perturbation_threshold hz he he1 hη h).1,?_⟩
  intro h1
  obtain ⟨g,hg,hI,hf⟩ := inverse_change (e := e) Δ hi hb h1
  have hrep : Represents s (clock m) τ (H+P.toLinearMap) g := by
    intro x
    rw [hg,hL,hrows,changed_rows]
  refine ⟨g,hg,hrep,hI,hf,?_⟩
  intro y
  have hz0 := zero_lt_one.trans_le hz
  have ha : 1/(3*z) ≤ ‖w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [div_pow,mul_pow,one_pow,show (3:ℝ)^2 = 9 by norm_num]
    exact hr.1
  let f := direction ((startRows m v).pack m d)
  have hh : ProjectedChange w y z η := projected_change (copyMap m d π₁)
    (copyMap_contract hm hπ) (hf f) hz0 hη h1 ha
  exact ⟨hh,fun h => small_perturbation hz he he1 hη h hh hr⟩

end FixedHistory

section Grid
variable [NeZero n] {v : Sites ℝ n} {u : Curve n}

/-- Attach the perturbation estimates to the same preconditioned matrix
and physical endpoint already certified by Theorem 12.1. -/
@[expose] def StableComparison (s : Scheme) (m d N : ℕ) [NeZero N] (hD : 0 < D)
    (a T R ε ζ : ℝ) (v : Sites ℝ n) (u : Curve n) : Prop :=
  let H := G n N hD a R + ζ • 1
  let y := initial N (√R) v
  ∃ e : History (Lift ℂ n N) m d ≃L[ℝ] History (Lift ℂ n N) m d,
    Represents s (clock m) (T/m) H e ∧
    RowResult false s m d N R ε y (embed (u T)) e ∧
    GeneratorStability s (T/m) H e project y (embed (u T)) (Z (liftCost R N) R) ε

/-- This also applies when the starting comparison already has a
permitted scalar shift. There is no scalar cancellation for the new P. -/
theorem stable_comparison [NeZero N] {hD : 0 < D} (ht : 0 < T) (ha : 0 < α)
    (hR : 0 < R) (hr : R < 1) (he : 0 < ε) (he1 : ε ≤ 1)
    (h : Comparison s m d N hD a T α R ε α₀ ζ v u) :
    StableComparison s m d N hD a T R ε ζ v u := by
  obtain ⟨hm,hd,hτ,_⟩ := mesh_bounds h.1 ht ha
  obtain ⟨e,hL,_,_,hrow,_⟩ := h.2.2
  have hc := (lift_bounds hR.le hr (NeZero.pos N)).1
  have hz : 1 ≤ Z (liftCost R N) R :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hc)
      (by linarith : 1 ≤ 1+R)
  refine ⟨e,hL,hrow,?_⟩
  exact fixed_generator_perturbation hm hd hτ hL project_norm hz he he1 hrow.2.2.2.2.1

@[expose] def StableMesh (s : Scheme) (d : ℕ) (hD : 0 < D) (a R ε α₀ : ℝ)
    (v : Sites ℝ n) (u : Curve n) : Prop :=
  let N := order R ε
  let A := normalization n N D a R
  IsLeast {j | eligible s (accuracy R ε α₀) j} d ∧
    ∃ hN : NeZero N, letI := hN; ∀ T, 0 < T →
      let m := ⌈T*A/budget s⌉₊
      Comparison s m d N hD a T A R ε α₀ 0 v u ∧
      StableComparison s m d N hD a T R ε 0 v u

theorem stable_mesh {hD : 0 < D} (hδ : 0 < gap n D a) (hR : 0 < R)
    (hr : R < 1) (he : 0 < ε) (he1 : ε ≤ 1) (h : ExactMesh s d hD a R ε α₀ v u) :
    StableMesh s d hD a R ε α₀ v u := by
  obtain ⟨hd,hN,run⟩ := h
  exact ⟨hd,hN,fun T ht => ⟨run T ht,stable_comparison ht
    (normalized _ hD hδ R).1 hR hr he he1 (run T ht)⟩⟩

/-- Other generator perturbations, the resource comparison. Each mesh
and input is fixed before quantifying over arbitrary generator changes
and inverse bounds. Both runs approximate the same classical solution. -/
theorem other_generator_perturbations (x : Sites ℝ n) (hx : ∀ i, 0 ≤ x i) (hne : x ≠ 0)
    (hD : 0 < D) (hβ : 0 < β) (hδ : 0 < gap n D a)
    (hr : β*‖x‖ / gap n D a < 1) :
    let R := β*‖x‖ / gap n D a
    let v := direction x
    ∃ u : Curve n, Solution D a β ‖x‖ v u ∧ (∀ i, u 0 i = x i) ∧
      (∀ T, 0 ≤ T → 0 < ‖embed (u T)‖) ∧
      ∀ α₀, 0 < α₀ → α₀ ≤ transform n v 0 →
      ∀ ε, 0 < ε → ε ≤ 1 →
        ∃ k r, StableMesh .taylor k hD a R ε α₀ v u ∧
          StableMesh .chebyshev r hD a R ε α₀ v u := by
  intro R v
  obtain ⟨u,sol,start,hn,run⟩ := query_constants x hx hne hD hβ hδ hr
  refine ⟨u,sol,start,hn,?_⟩
  intro α₀ ha hav ε he he1
  have hR : 0 < R := div_pos (mul_pos hβ (norm_pos_iff.mpr hne)) hδ
  obtain ⟨_,_,k,r,ht,hc,_⟩ := run α₀ ha hav ε he he1
  exact ⟨k,r,stable_mesh hδ hR hr he he1 ht,stable_mesh hδ hR hr he he1 hc⟩

end Grid

#print axioms perturbationFactor
#print axioms perturbationFactor_pos
#print axioms perturbation_profile
#print axioms perturbation_M
#print axioms local_change
#print axioms changed_rows
#print axioms changed_rows_norm
#print axioms generator_change
#print axioms SolveChange
#print axioms solve_change_of_back
#print axioms inverse_change
#print axioms direction_le_one
#print axioms undo_direction
#print axioms normalization_change
#print axioms copyMap
#print axioms copyMap_contract
#print axioms project_norm_div
#print axioms projected_direction
#print axioms ProjectedChange
#print axioms projected_change
#print axioms perturbation_threshold
#print axioms generator_allowance
#print axioms change_triangle
#print axioms doubled_error
#print axioms DoubledRun
#print axioms doubled_run
#print axioms small_perturbation
#print axioms GeneratorStability
#print axioms fixed_generator_perturbation
#print axioms StableComparison
#print axioms stable_comparison
#print axioms StableMesh
#print axioms stable_mesh
#print axioms other_generator_perturbations

end
end
end FisherKPP.Physical
