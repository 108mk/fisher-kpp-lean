module

public import FisherKPP.LongTaylor
public import FisherKPP.GeneratorPerturbations
import Mathlib.Analysis.Complex.ExponentialBounds
import all FisherKPP.LongTaylor
import all FisherKPP.TaylorLocal
import all FisherKPP.Theorem11_2
import all FisherKPP.Theorem12_1

/-!
# Long-step Taylor histories after Proposition 12.2

The polynomial takes a full step X = τH of norm at most two.
The orbit norm controlling its powers still uses the half step.
The stage and selector bounds here apply to the scaled Taylor system
and the polynomial link, respectively.
-/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.TrialHistory FisherKPP.InverseBounds FisherKPP.Stages
open FisherKPP.Theorem11_2 FisherKPP.ShiftRobustness FisherKPP.TaylorLocal
open FisherKPP.LongTaylor FisherKPP.Physical
open FisherKPP.ChebyshevLocal (B)

namespace FisherKPP.LongStep
public section
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X H : Module.End ℝ E} {τ K C R ε Λ α : ℝ} {k m n N : ℕ}

/-! ### The divided auxiliary shift -/

/-- On the first k+1 coordinates this is the strictly lower shift J.
Keeping a sequence avoids casts between successive finite index types. -/
@[expose] def J (X : Module.End ℝ E) : Module.End ℝ (ℕ → E) where
  toFun f
    | 0 => 0
    | i+1 => TaylorLocal.alpha (i+1) • X (f i)
  map_add' f g := by ext i; cases i <;> simp [smul_add]
  map_smul' c f := by ext i; cases i <;> simp [smul_comm c]

@[expose] def cut (k : ℕ) : (ℕ → E) →ₗ[ℝ] Stack E k where
  toFun f := WithLp.toLp 2 fun i => f i.val
  map_add' f g := by apply PiLp.ext; intro i; rfl
  map_smul' c f := by apply PiLp.ext; intro i; rfl

theorem cut_sq (k : ℕ) (f : ℕ → E) :
    ‖cut k f‖^2 = ∑ i ∈ range (k+1), ‖f i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem early_zero (X : Module.End ℝ E) (f : ℕ → E) (q i : ℕ) (hi : i < q) :
    ((J X ^ q) f) i = 0 := by
  induction q generalizing i with
  | zero => omega
  | succ q ih =>
    rw [pow_succ', mul_apply_eq_comp]
    cases i with
    | zero => rfl
    | succ i =>
      change TaylorLocal.alpha (i+1) • X (((J X ^ q) f) i) = 0
      rw [ih i (by omega), map_zero, smul_zero]

theorem shifted_row (hx : ∀ v, ‖X v‖ ≤ 2 * ‖v‖) (f : ℕ → E) (q i : ℕ) :
    ‖((J X ^ q) f) (q+i)‖ ≤ (4^q / (q.factorial:ℝ)) * ‖f i‖ := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.succ_add]
    let j := q+i
    have hp := (alpha_bounds j).1
    have hj : (0:ℝ) < ↑(j+1:ℕ) := by positivity
    have ht := dyadic_pos (j+1)
    have hq : (0:ℝ) < ↑(q+1:ℕ) := by positivity
    have ha : TaylorLocal.alpha (j+1) ≤ 2 / (↑(q+1:ℕ):ℝ) := by
      apply le_trans (b := 2 / (↑(j+1:ℕ):ℝ))
      · rw [TaylorLocal.alpha, div_le_div_iff₀ (by positivity) hj]
        exact (mul_le_mul_of_nonneg_right (dyadic_step j) hj.le).trans_eq (by ring1)
      · exact div_le_div_of_nonneg_left (by norm_num) hq
          (Nat.cast_le.mpr (by unfold j; omega))
    change ‖TaylorLocal.alpha (j+1) • X (((J X ^ q) f) (q+i))‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hp.le]
    apply (mul_le_mul ha ((hx _).trans (mul_le_mul_of_nonneg_left ih
      (by norm_num : (0:ℝ) ≤ 2))) (norm_nonneg _) (by positivity)).trans_eq
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring1

/-- Euclidean operator bound on every finite stage stack. -/
theorem shift_power (hx : ∀ v, ‖X v‖ ≤ 2 * ‖v‖) (k q : ℕ) (f : ℕ → E) :
    ‖cut k ((J X ^ q) f)‖ ≤ (4^q / (q.factorial:ℝ)) * ‖cut k f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, cut_sq, cut_sq, mul_sum]
  apply (sum_le_sum_of_subset_of_nonneg (range_mono (show k+1 ≤ q+(k+1) by omega))
    (fun _ _ _ => sq_nonneg _)).trans
  rw [sum_range_add, sum_eq_zero (fun i hi => by
    rw [early_zero X f q i (mem_range.mp hi), norm_zero, zero_pow (by decide : 2 ≠ 0)]),
    zero_add]
  apply sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (shifted_row hx f q i) 2

theorem solve_stack (hx : ∀ v, ‖X v‖ ≤ 2 * ‖v‖) (k : ℕ) (f : ℕ → E) :
    ‖cut k f‖ ≤ Real.exp 4 * ‖cut k (f - J X f)‖ := by
  have h : ∑ q ∈ range (k+1), cut k ((J X ^ q) (f - J X f)) = cut k f := by
    simp_rw [map_sub, ← mul_apply_eq_comp, ← pow_succ]
    rw [sum_range_sub', pow_zero, one_apply_eq_self]
    have hz : cut k ((J X ^ (k+1)) f) = 0 := by
      apply PiLp.ext
      intro i
      exact early_zero X f (k+1) i.val i.isLt
    rw [hz, sub_zero]
  calc
    _ = ‖∑ q ∈ range (k+1), cut k ((J X ^ q) (f - J X f))‖ := congrArg norm h.symm
    _ ≤ _ := by
      apply (norm_sum_le _ _).trans
      apply (sum_le_sum (fun q _ => shift_power hx k q (f - J X f))).trans
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (by norm_num) _)
        (norm_nonneg _)

theorem local_stack (hx : ∀ v, ‖(τ • H) v‖ ≤ 2 * ‖v‖) (k : ℕ) (v : E) (g : ℕ → E) :
    block k v g ≤ Real.exp 4 * block k v (auxRow .taylor k τ H v g) := by
  let f := TaylorLocal.join v g
  let r := auxRow .taylor k τ H v g
  have h : ‖cut k f‖ = block k v g := by
    apply (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ block k v g from Real.sqrt_nonneg _)).mp
    rw [cut_sq]
    exact stack_energy k v g
  rw [← h]
  apply (solve_stack hx k f).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ block k v r from Real.sqrt_nonneg _)).mp
  rw [cut_sq, ← stack_energy]
  apply sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  cases i with
  | zero => simp [f, J, TaylorLocal.join]
  | succ i =>
    change ‖g (i+1) - TaylorLocal.alpha (i+1) • (τ • H) (f i)‖ ≤ ‖r (i+1)‖
    unfold f r
    rw [← row_division τ H k v g i, norm_smul, Real.norm_of_nonneg (beta_bounds _).1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (beta_bounds _).2

theorem free_stack (hx : ∀ v, ‖(τ • H) v‖ ≤ 2 * ‖v‖) (k : ℕ) (v : E) :
    ‖stackMap (τ • H) k v‖ ≤ Real.exp 4 * ‖v‖ := by
  rw [stackMap_norm]
  apply (local_stack hx k v _).trans
  simp [block, homogeneous_rows]

/-- The scale sum σₖ of the Taylor inverse estimate. -/
@[expose] def sigma (k : ℕ) := Real.sqrt (∑ i ∈ range (k+1), (TaylorLocal.s i)⁻¹ ^ 2)

theorem sigma_bounds (k : ℕ) : 1 ≤ sigma k ∧ sigma k ≤ Real.sqrt 2 := by
  refine ⟨Real.one_le_sqrt.mpr ?_, Real.sqrt_le_sqrt (scale_sum k)⟩
  rw [sum_range_succ', s_zero, inv_one, one_pow]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

theorem finish_bound (k : ℕ) (v : E) (g : ℕ → E) :
    ‖endpoint .taylor k v g‖ ≤ sigma k * block k v g := by
  rw [endpoint_sum]
  apply (norm_sum_le _ _).trans
  simp only [scaled, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (s_pos _)).le]
  apply (Real.sum_mul_le_sqrt_mul_sqrt (range (k+1))
    (fun j => (TaylorLocal.s j)⁻¹) (fun j => ‖TaylorLocal.join v g j‖)).trans
  rw [stack_energy, Real.sqrt_sq (show 0 ≤ block k v g from Real.sqrt_nonneg _)]
  exact le_rfl

/-- A source pays one local factor to reach its endpoint and one more
to fill the final stage stack. The power bound is charged only once. -/
theorem response_window (hx : ∀ v, ‖(τ • H) v‖ ≤ 2 * ‖v‖)
    (hK : 1 ≤ K) (hp : ∀ j v, ‖(Q (τ • H) k 0 ^ j) v‖ ≤ K * ‖v‖) (m : ℕ) :
    Nonempty (Window .taylor m k τ (Real.exp 8*K*sigma k)
      (Real.exp 4*K*sigma k) H (Stack E k)) := by
  apply window_of_response (Q (τ • H) k 0) (stackMap (τ • H) k)
  · intro v
    refine ⟨fun i => stage (τ • H) i v, homogeneous_endpoint τ H k v,
      (stackMap_norm _ _ _).symm, ?_⟩
    intro j hj _
    cases j with
    | zero => omega
    | succ i => exact homogeneous_rows τ H k v i
  intro v g
  let r := block k v (auxRow .taylor k τ H v g)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs := (sigma_bounds k).1
  have hf := local_stack hx k v g
  constructor
  · apply hf.trans
    apply mul_le_mul_of_nonneg_right _ hr
    exact (Real.exp_le_exp.mpr (by norm_num : (4:ℝ) ≤ 8)).trans
      ((le_mul_of_one_le_right (Real.exp_pos _).le hK).trans
        (le_mul_of_one_le_right (by positivity) hs))
  intro j _
  have hu : ‖(Q (τ • H) k 0 ^ j) (endpoint .taylor k v g)‖ ≤ Real.exp 4*K*sigma k*r := by
    apply (hp j _).trans
    apply (mul_le_mul_of_nonneg_left ((finish_bound k v g).trans
      (mul_le_mul_of_nonneg_left hf (zero_le_one.trans hs))) (zero_le_one.trans hK)).trans_eq
    unfold r
    ring1
  refine ⟨hu, (free_stack hx k _).trans ?_⟩
  apply (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans_eq
  rw [show Real.exp 8 = Real.exp 4 * Real.exp 4 by rw [← Real.exp_add]; norm_num]
  ring1

theorem inverse_square (hK : 1 ≤ K) (k : ℕ) :
    1 + (Real.exp 8*K*sigma k)^2 + (Real.exp 4*K*sigma k)^2 ≤
      (Real.sqrt 2 * Real.exp 8*K*sigma k)^2 := by
  have ht : 2 ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  have hk := one_le_mul_of_one_le_of_one_le hK (sigma_bounds k).1
  have hy : 1 ≤ Real.exp 4 * K * sigma k := by
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hk
  have hz : 2*(Real.exp 4 * K * sigma k) ≤ Real.exp 8 * K * sigma k := by
    rw [show Real.exp 8 = Real.exp 4 * Real.exp 4 by rw [← Real.exp_add]; norm_num,
      mul_assoc (Real.exp 4) (Real.exp 4), mul_assoc (Real.exp 4) (Real.exp 4 * K)]
    exact mul_le_mul_of_nonneg_right ht (zero_le_one.trans hy)
  rw [show (Real.sqrt 2 * Real.exp 8*K*sigma k)^2 = 2 * (Real.exp 8*K*sigma k)^2 by
    rw [mul_assoc (Real.sqrt 2), mul_assoc (Real.sqrt 2), mul_pow (Real.sqrt 2),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]]
  nlinarith only [pow_le_pow_left₀ (by linarith : 0 ≤ 2*(Real.exp 4*K*sigma k)) hz 2,
    one_le_pow₀ hy (n := 2)]

variable [FiniteDimensional ℝ E]

theorem power_constant (hk : 4 ≤ k) (hc : 1 ≤ C) :
    1 ≤ C/(1-defect k) ∧ C/(1-defect k) ≤ 4*C := by
  have hp := sub_pos.mpr (defect_lt_one hk)
  have h := (le_mul_of_one_le_left (defect_pos k).le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k-4))).trans (LongTaylor.geometric hk)
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · linarith [defect_pos k]
  · linarith only [mul_le_mul_of_nonneg_left h (zero_le_one.trans hc),hc]

theorem step_and_power (hk : 4 ≤ k) (hc : 1 ≤ C)
    (hb : PowerBound (-(B τ H)) C) (hl : ∀ v, ‖B τ H v‖ ≤ ‖v‖) :
    (∀ v, ‖(τ • H) v‖ ≤ 2*‖v‖) ∧
    ∀ j v, ‖(Q (τ • H) k 0 ^ j) v‖ ≤ C/(1-defect k) * ‖v‖ := by
  have he : (-2:ℝ) • B τ H = τ • H := by
    rw [B, smul_smul, show (-2:ℝ)*(-τ/2) = τ by ring1]
  constructor
  · intro v
    rw [← he, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos
      (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hl v) (by norm_num)
  intro j v
  have hy (n : ℕ) (w : E) :
      PoissonFour.orbitNorm hb ((LongTaylor.exactStep (B τ H)^n) w) ≤
        PoissonFour.orbitNorm hb w := by
    rw [exact_endpoint, PoissonFour.transfer_power]
    exact PoissonFour.flow_contract (dagger_le hb) (PoissonFour.orbit_shift hb) (by positivity) w
  have h := (power_bounds (defect_lt_one hk) hy (accumulated_defect hk hc hb hl) j v).1
  rw [← he]
  apply (norm_le_dagger hb _).trans
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (dagger_le hb v)
    (div_nonneg zero_le_one (sub_pos.mpr (defect_lt_one hk)).le)).trans_eq
  ring1

/-! ### Generator and polynomial access -/

section Access
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The normalized generator contributes twice the short-step weight.
Only selector value 1 uses the oracle. -/
@[expose] def longWeight (i : Fin 4) : ℝ := if i = 1 then 4 else 2

theorem weights : (∑ i, longWeight i) = 10 ∧
    ∑ i, Real.sqrt (longWeight i / 10) ^ 2 = 1 := by
  have h (i : Fin 4) : 0 ≤ longWeight i / 10 := by unfold longWeight; split <;> norm_num
  simp_rw [Real.sq_sqrt (h _), ← sum_div]
  norm_num [Fin.sum_univ_succ, longWeight]

@[expose] def combined (p : Ports V U) (o : U ≃ₗᵢ[ℝ] U) : Module.End ℝ V :=
  ∑ i, longWeight i • (p.get.comp ((p.after i).toLinearIsometry.toLinearMap.comp
    ((query o i).toLinearIsometry.toLinearMap.comp
      ((p.before i).toLinearIsometry.toLinearMap.comp p.put.toLinearMap))))

theorem combined_bound (p : Ports V U) (o : U ≃ₗᵢ[ℝ] U) (v : V) :
    ‖combined p o v‖ ≤ 10 * ‖v‖ := by
  rw [combined, LinearMap.sum_apply, ← weights.1, sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  have h : 0 ≤ longWeight i := by unfold longWeight; split <;> norm_num
  change ‖longWeight i • p.get (p.after i (query o i (p.before i (p.put v))))‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg h]
  apply mul_le_mul_of_nonneg_left _ h
  apply (p.contract _).trans_eq
  simp

omit [FiniteDimensional ℝ E] in
theorem combined_rows {p : Ports (History E m k) U} {o : U ≃ₗᵢ[ℝ] U}
    (hp : Primitives .taylor (clock m) (τ/2) H p o) (x : Rows E) :
    combined p o (x.pack m k) = (L .taylor m k (clock m) τ H x).pack m k := by
  rw [combined, LinearMap.sum_apply, ← assemble_rows]
  apply sum_congr rfl
  intro i _
  let y := p.get (p.after i (query o i (p.before i (p.put (x.pack m k)))))
  change longWeight i • y = _
  have h : (2:ℝ) • y = _ := hp x i
  by_cases hi : i = 1
  · subst i
    rw [longWeight, ite_eq_left rfl, show (4:ℝ) = 2*2 by norm_num, mul_smul, h]
    apply PiLp.ext
    intro a
    rcases a with ((a | ⟨a,b⟩) | a)
    · simp [piece, Rows.pack]
    · simp [piece, Rows.pack, L, auxRow, smul_smul]
      module
    · simp [piece, Rows.pack]
  · rw [longWeight, ite_eq_right hi, h]
    fin_cases i <;> first | contradiction | rfl

end Access

section Complex
variable [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E]

omit [FiniteDimensional ℝ E] [IsScalarTower ℝ ℂ E] in
theorem full_step_oracle {o : Pair E ≃ₗᵢ[ℂ] Pair E} (ho : Oracle α H o)
    (ht : 0 < τ) (ha : 0 < α) (hs : τ * α ≤ 2) (v : E) :
    τ • H v = (2:ℝ) • ((τ*α/2) • o (zeroAnc v) 0) ∧
    0 ≤ τ*α/2 ∧ τ*α/2 ≤ 1 := by
  refine ⟨?_, by positivity, by linarith⟩
  rw [← ho, smul_smul, smul_smul, show (2:ℝ)*(τ*α/2) = τ*α by ring1]

theorem long_selector {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 2) (k : ℕ) :
    1 ≤ selectorSum a k ∧ selectorSum a k ≤ Real.exp 2 ∧
    ∑ j ∈ range (k+1), selectorAmp a k j ^ 2 = 1 := by
  have hl : 1 ≤ selectorSum a k := by
    have h := single_le_sum (s := range (k+1)) (f := fun j => a^j / (j.factorial : ℝ))
      (fun j _ => by positivity) (mem_range.mpr (Nat.succ_pos k))
    simpa [selectorSum] using h
  refine ⟨hl,(Real.sum_le_exp_of_nonneg ha _).trans (Real.exp_le_exp.mpr hu),?_⟩
  have hp := zero_lt_one.trans_le hl
  unfold selectorAmp
  have hh (j : ℕ) : 0 ≤ a^j / (j.factorial : ℝ) / selectorSum a k := by positivity
  simp_rw [Real.sq_sqrt (hh _)]
  rw [← sum_div]
  exact div_self hp.ne'

omit [FiniteDimensional ℝ E] [IsScalarTower ℝ ℂ E] in
theorem polynomial_link {o : Pair E ≃ₗᵢ[ℂ] Pair E} (ho : Oracle α H o)
    (hd : 0 ≤ τ*α) (hu : τ*α ≤ 2) (k : ℕ) (x : E) :
    selectorSum (τ*α) k • (∑ j ∈ range (k+1),
      selectorAmp (τ*α) k j ^ 2 • controlledPrefix o j x k) =
      Q (τ • H) k 0 x := by
  have hp := zero_lt_one.trans_le (long_selector hd hu k).1
  rw [Finset.smul_sum,Q,Nat.sub_zero,LinearMap.sum_apply]
  apply sum_congr rfl
  intro j hj
  have hx := prefix_action ho τ x j k
  rw [min_eq_right (Nat.le_of_lt_succ (mem_range.mp hj))] at hx
  rw [selectorAmp,Real.sq_sqrt (by positivity),smul_smul,mul_div_cancel₀ _ hp.ne',
    LinearMap.smul_apply,← hx,smul_smul]
  simp [taylorWeight,div_eq_mul_inv,mul_comm]

end Complex

/-! ### The actual packed histories -/

/-- Long-step preconditioned system. The unitaries chosen at half step
are reused with a different selector, prior to choosing a generator oracle.
The direct inverse is obtained by eliminating the auxiliary rows. -/
theorem histories [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    (hm : 1 ≤ m) (hk : 4 ≤ k) (ht : 0 < τ) (ha : 0 < α) (hs : τ * α ≤ 2)
    (hc : 1 ≤ C) (hb : PowerBound (-(B τ H)) C) (hl : ∀ v, ‖B τ H v‖ ≤ ‖v‖) :
    let K := C/(1-defect k)
    ∃ gates : Fin 4 → Work E m k ≃ₗᵢ[ℂ] Work E m k,
    ∀ o : Pair E ≃ₗᵢ[ℂ] Pair E, Oracle α H o →
    ∃ e : History E m k ≃L[ℝ] History E m k,
      (∀ z, e z = combined (ports gates) (call m k o) z) ∧
      Represents .taylor (clock m) τ H e ∧ ‖e.toContinuousLinearMap‖ ≤ 10 ∧
      inverseNorm e ≤ (m:ℝ) * clockCost (clock m) m * (Real.sqrt 2 * Real.exp 8 * K * sigma k) ∧
      ∃ f, DirectRows .taylor m k τ H f ∧ inverseNorm f ≤ 4 * inverseNorm e := by
  intro K
  have h1 : 1 ≤ k := by omega
  have hs' : τ/2 * α ≤ budget .taylor := by rw [budget]; linarith
  obtain ⟨gates, hg⟩ := primitives (E := E) hm h1 (half_pos ht) ha hs'
  refine ⟨gates, fun o ho => ?_⟩
  obtain ⟨hx, hp⟩ := step_and_power hk hc hb hl
  have hK : 1 ≤ K := (power_constant hk hc).1
  have hσ := (sigma_bounds k).1
  obtain ⟨w⟩ := response_window hx hK hp m
  obtain ⟨hω,hend⟩ := clock_weights m
  obtain ⟨e, he, hL, hi⟩ := invertible (by positivity) (inverse_square hK k) w
    (combined_rows (hg H o ho)) hm (by positivity) hω hend
  refine ⟨e, he, hL, ?_, hi, direct_inverse h1 hL⟩
  apply e.toContinuousLinearMap.opNorm_le_bound (by norm_num)
  intro x
  change ‖e x‖ ≤ _
  rw [he]
  exact combined_bound _ _ x

/-! ### Clock-weighted solution and probability -/

@[expose] def stages (m k : ℕ) (X : Module.End ℝ E) (v : E) : Rows E where
  start j := clock m j • (Q X k 0 ^ (j-1)) v
  aux j i := stage X i (clock m j • (Q X k 0 ^ (j-1)) v)
  copy _ := (Q X k 0 ^ m) v

omit [FiniteDimensional ℝ E] in
theorem stage_solution (hm : 1 ≤ m) (k : ℕ) (τ : ℝ) (H : Module.End ℝ E) (v : E) :
    let y := L .taylor m k (clock m) τ H (stages m k (τ • H) v)
    (∀ i < m, y.start (i+1) = if i = 0 then clock m 1 • v else 0) ∧
    (∀ i j, y.aux i (j+1) = 0) ∧ (∀ j, y.copy (j+1) = 0) := by
  have hc (i : ℕ) : 0 < clock m i :=
    div_pos (pow_pos (zero_lt_one.trans_le base_bounds.1) _)
      (pow_pos (zero_lt_one.trans_le base_bounds.1) _)
  refine ⟨?_, fun i j => homogeneous_rows τ H k _ j, ?_⟩
  · intro i _
    cases i with
    | zero => simp [L, stages]
    | succ i =>
      simp only [L, stages, Nat.add_sub_cancel, Nat.succ_ne_zero, Nat.succ.injEq,
        ite_false, homogeneous_endpoint τ H, pow_succ' (Q (τ • H) k 0) i, mul_apply_eq_comp]
      rw [map_smul, smul_smul, div_mul_cancel₀ _ (hc _).ne', sub_self]
  · intro j
    cases j with
    | succ j => simp [L, stages]
    | zero =>
      simp only [L, stages, Nat.zero_add, ite_true, homogeneous_endpoint τ H,
        (clock_weights m).2, one_smul]
      rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hm, sub_self]

theorem exp_budget : 1 + Real.exp 8 * 1024^2 < 65536^2 := by
  have h : Real.exp 1 ≤ 11/4 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h8 := pow_le_pow_left₀ (Real.exp_pos _).le h 8
  rw [← Real.exp_nat_mul] at h8
  norm_num at h8
  linarith only [h8]

@[expose] def longZ (C R : ℝ) := 65536*C*(1+R)

omit [FiniteDimensional ℝ E] in
theorem mass_bound (hx : ∀ v, ‖(τ • H) v‖ ≤ 2 * ‖v‖)
    {v : E} {b : ℝ} {d : ℕ → ℝ}
    (htraj : ∀ i < m, ‖(Q (τ • H) k 0 ^ i) v‖ ≤ b * d i)
    (hend : ‖(Q (τ • H) k 0 ^ m) v‖ ≤ b * d m)
    (hw : ∑ i ∈ range m, clock m (i+1)^2 * d i ^ 2 ≤ 1024^2 * m * d m ^ 2) :
    ‖(stages m k (τ • H) v).pack m k‖^2 ≤ 65536^2 * m * (b*d m)^2 := by
  have hs (i : ℕ) (hi : i < m) :
      stack k (stages m k (τ • H) v) (i+1) ≤ Real.exp 4 * (clock m (i+1) * (b*d i)) := by
    let w := clock m (i+1) • (Q (τ • H) k 0 ^ i) v
    have h := free_stack hx k w
    rw [stackMap_norm] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    unfold w
    rw [norm_smul, Real.norm_of_nonneg ((clock_weights m).1 _ (Nat.succ_pos i) hi).1.le]
    exact mul_le_mul_of_nonneg_left (htraj i hi) ((clock_weights m).1 _ (Nat.succ_pos i) hi).1.le
  rw [packed_energy]
  have h1 : ∑ i ∈ range m, stack k (stages m k (τ • H) v) (i+1)^2 ≤
      Real.exp 8 * b^2 * (1024^2*m*d m^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ Real.exp 8 * b^2))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    apply (pow_le_pow_left₀ (stack_nn _ _ _) (hs i (mem_range.mp hi)) 2).trans_eq
    rw [show Real.exp 8 = Real.exp 4 * Real.exp 4 by rw [← Real.exp_add]; norm_num]
    ring1
  simp only [stages, sum_const, card_range, nsmul_eq_mul]
  apply (add_le_add h1 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hend 2)
    (Nat.cast_nonneg m))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right exp_budget.le (Nat.cast_nonneg m)) (sq_nonneg (b*d m)))
  exact le_of_eq (by ring1)

section Probability
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {v : E} {u : V} {proj : E →ₗ[ℝ] V} {α₀ : ℝ}

/-- Use the exact samples on the shared mesh. The numerator is the
mass of the uniform terminal copy after first-block projection.
The same estimate applies after discarding the auxiliary rows. -/
theorem readout (a : Simulation .chebyshev m τ R C α₀ (order R ε) H proj v u)
    (hproj : ∀ w, ‖proj w‖ ≤ ‖w‖) (hm : 1 ≤ m)
    (hk : sufficient (C^2*(1+R)/(ε*α₀)) k) (hC : 1 ≤ C)
    (hr : 0 < R) (hr1 : R < 1) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α₀)
    (hb : PowerBound (-(B τ H)) C) (hl : ∀ w, ‖B τ H w‖ ≤ ‖w‖) :
    let P := Q (τ • H) k 0
    let w := (P^m) v
    let x := stages m k (τ • H) v
    0 < ‖proj w‖ ∧ ‖direction (proj w) - direction u‖ ≤ ε/2 ∧
    (∀ i < m, ‖(P^i) v‖ ≤ (1+ε/8)*(Real.sqrt R*C)*a.decay i) ∧
    ∀ M : ℝ, 0 < M → M ≤ ‖x.pack m k‖^2 →
      1/(9 * longZ C R ^ 2) ≤ m * ‖proj w‖^2 / M := by
  intro P w x
  let c := Real.sqrt R
  let b := c * a.decay m / (1+R)
  let Y := reference .chebyshev τ H
  have hc : 0 < c := Real.sqrt_pos.mpr hr
  have hc' := zero_lt_one.trans_le hC
  have hd := ha.trans_le a.lower
  have hb0 : 0 < b := by unfold b; positivity
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hX : (-2:ℝ) • B τ H = τ • H := by
    rw [B, smul_smul, show (-2:ℝ)*(-τ/2) = τ by ring1]
  have herr (i : ℕ) : ‖(P^i) v - (Y^i) v‖ ≤ ε/8*b := by
    have h := (long_powers hk.1 hC hb hl i).2.2 v
    rw [polynomial, hX, exact_endpoint, a.initial] at h
    apply h.trans
    apply (full_lift_budget hr he ha hc.le a.lower hC hk).trans_eq
    unfold b c
    field_simp
  have hb1 : b ≤ c*C*a.decay m :=
    (div_le_self (mul_pos hc hd).le (le_add_of_nonneg_right hr.le)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hC) hd.le)
  have htarget : 0 < ‖a.target‖ := hb0.trans_le a.signal
  have hrel : ‖proj w - a.target‖ ≤ 5*ε/16 * ‖a.target‖ := by
    rw [← sub_add_sub_cancel (proj w) (proj ((Y^m) v)) a.target]
    apply (norm_add_le _ _).trans
    rw [← map_sub]
    have h1 := (herr m).trans (mul_le_mul_of_nonneg_left a.signal (by positivity))
    have h2 := a.trunc.trans (mul_le_mul_of_nonneg_right (truncation hr hr1 he) htarget.le)
    apply (add_le_add ((hproj _).trans h1) h2).trans
    linarith only [mul_pos he htarget]
  obtain ⟨hlo, hdir⟩ := direction_close htarget he he1 hrel
  rw [a.same, positive_scale a.positive] at hdir
  have hlow : b/2 ≤ ‖proj w‖ :=
    (div_le_div_of_nonneg_right a.signal (by norm_num : (0:ℝ) ≤ 2)).trans hlo
  have hp := (half_pos hb0).trans_le hlow
  let A := (1+ε/8)*(c*C)
  have hnum (i : ℕ) (hi : a.decay m ≤ a.decay i)
      (hy : ‖(Y^i) v‖ ≤ c*C*a.decay i) : ‖(P^i) v‖ ≤ A*a.decay i := by
    have h1 := hb1.trans (mul_le_mul_of_nonneg_left hi (by positivity))
    have h2 := (herr i).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    apply (norm_le_norm_sub_add _ ((Y^i) v)).trans
    exact (add_le_add h2 hy).trans_eq (by unfold A; ring1)
  have htraj (i : ℕ) (hi : i < m) : ‖(P^i) v‖ ≤ A*a.decay i := by
    apply hnum i (a.decreasing i hi)
    have ht := a.trajectory i hi 0
    simpa only [sample, DirectDefect.transfer, Real.cos_zero, sub_self,
      ContinuousLinearMap.coe_coe, DirectDefect.flow_zero, ContinuousLinearMap.id_apply]
      using ht
  refine ⟨hp,hdir,htraj,?_⟩
  intro M hpos hM
  have hz : 0 < longZ C R := by unfold longZ; positivity
  rw [div_le_div_iff₀ (by positivity) hpos, one_mul]
  apply hM.trans
  apply (mass_bound (step_and_power hk.1 hC hb hl).1 htraj (hnum m le_rfl a.endpoint) a.heat).trans
  have hsig : c*C*a.decay m ≤ ‖proj w‖*(2*C*(1+R)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hlow (by positivity : 0 ≤ 2*C*(1+R)))
    unfold b
    exact le_of_eq (by field_simp)
  have hA : A*a.decay m ≤ ‖proj w‖*(3*C*(1+R)) := by
    unfold A
    rw [mul_assoc]
    apply (mul_le_mul (show 1+ε/8 ≤ 3/2 by linarith only [he1]) hsig
      (by positivity) (by norm_num)).trans_eq
    ring1
  have hsq := pow_le_pow_left₀ (by unfold A; positivity) hA 2
  apply (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 65536^2*(m:ℝ))).trans_eq
  unfold longZ
  ring1

end Probability

/-! ### Resource orders for both Taylor representations -/

/-- Upper budgets for the implemented scales, independent of k. -/
@[expose] def longScale (direct : Bool) : ℝ :=
  if direct then 2 + base * Real.exp 2 else 10

theorem scale_cap (direct : Bool) (k : ℕ) :
    0 ≤ longScale direct ∧ longScale direct ≤ 2*scaleEnvelope direct .taylor k := by
  have hp := base_bounds.1
  have he : Real.exp 2 ≤ 9 := by
    rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    exact (mul_le_mul Real.exp_one_lt_three.le Real.exp_one_lt_three.le
      (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  cases direct with
  | false => norm_num [longScale, scaleEnvelope, scale]
  | true =>
    simp only [longScale, scaleEnvelope, extraWork, ite_true]
    refine ⟨by positivity, ?_⟩
    have h := mul_le_mul base_bounds.2 he (Real.exp_pos _).le (by norm_num)
    linarith only [h]

/-- A uniform bound covers even the direct inverse, which costs at most
four times the stage inverse. The numerical envelope is deliberately loose. -/
theorem uniform_inverse (hk : 4 ≤ k) (hc : 1 ≤ C) :
    4 * (Real.sqrt 2 * Real.exp 8 * (C/(1-defect k)) * sigma k) ≤ 256*(512*C) := by
  have he : Real.exp 8 ≤ 4096 := by linarith only [exp_budget]
  have hp := power_constant hk hc
  have hs := sigma_bounds k
  have h := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg 2))
    hp.2 (zero_le_one.trans hp.1) (by positivity)) hs.2 (zero_le_one.trans hs.1) (by positivity)
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  rw [show Real.sqrt 2 * 4096 * (4*C) * Real.sqrt 2 =
    Real.sqrt 2 ^ 2 * 4096 * (4*C) by ring1, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring1

@[expose] def longCondition (direct : Bool) (m k : ℕ) (C : ℝ) :=
  longScale direct * ((m:ℝ) * clockCost (clock m) m *
    (4 * (Real.sqrt 2 * Real.exp 8 * (C/(1-defect k)) * sigma k)))

theorem compare_condition (hm : 1 ≤ m) (hk : 4 ≤ k) (hc : 1 ≤ C) (direct : Bool) :
    longCondition direct m k C ≤ 512 * conditionBudget direct .taylor m k C := by
  have hw := clockCost_pos _ hm (clock_weights m).1
  have hp := (power_constant hk hc).1
  have hs := (sigma_bounds k).1
  have h := scale_cap direct k
  have h0 := h.1.trans h.2
  apply (mul_le_mul h.2 (mul_le_mul_of_nonneg_left (uniform_inverse hk hc)
    (by positivity : 0 ≤ (m:ℝ) * clockCost (clock m) m)) (by positivity) h0).trans_eq
  unfold conditionBudget
  ring1

/-- Reuse Theorem 12.1's query factors, work, register costs, precision
and final counts. The enlarged solver constant is absolute. -/
theorem resource_orders [NeZero n] [NeZero N] (direct : Bool) (hm : 1 ≤ m)
    (hk : 4 ≤ k) (hc : 1 ≤ C) (hr : 0 < R) (he : 0 < ε) (he1 : ε ≤ 1)
    {A Q₀ uses : ℝ} (hA : 0 < A) (hq : 0 ≤ Q₀) (hu : 0 ≤ uses)
    (hsolve : Q₀ ≤ A * (longCondition direct m k C * Real.log (2*longZ C R/ε)))
    (huses : uses ≤ 128*longZ C R) :
    Counts (queryFactor direct .taylor k) N (rowWork direct .taylor m k C R ε)
      (rowGates direct .taylor n N m k) ε (16384*A) (uses * Q₀) := by
  have hd : 1 ≤ k := by omega
  obtain ⟨hκ,_,_,_,ha⟩ := accounting (n := n) (N := N) direct .taylor hm hd hc hr he he1
  let x := 2*Z C R/ε
  have hz : longZ C R = 8 * Z C R := by unfold longZ Z; ring1
  have h2 : 2 ≤ x := by
    unfold x Z
    rw [le_div_iff₀ he]
    linarith only [he1, hc, mul_pos (zero_lt_one.trans_le hc) hr]
  have hx : 0 < x := by linarith
  have hlog : Real.log (2*longZ C R/ε) ≤ 4*Real.log x := by
    rw [show 2*longZ C R/ε = (2:ℝ)^3 * x by unfold x; rw [hz]; ring1,
      Real.log_mul (by positivity) hx.ne', Real.log_pow]
    norm_num
    linarith only [Real.log_le_log (by norm_num) h2]
  have hl : 0 ≤ Real.log (2*longZ C R/ε) := by
    apply Real.log_nonneg
    rw [show 2*longZ C R/ε = 8*x by unfold x; rw [hz]; ring1]
    linarith only [h2]
  have ht := mul_le_mul (compare_condition hm hk hc direct) hlog hl
    (by linarith only [hκ])
  have h8 : 8*Q₀ ≤ (16384*A) * (conditionBudget direct .taylor m k C * Real.log x) := by
    apply (mul_le_mul_of_nonneg_left (hsolve.trans (mul_le_mul_of_nonneg_left ht hA.le))
      (by norm_num : (0:ℝ) ≤ 8)).trans_eq
    ring1
  have hu' : uses/8 ≤ 128*Z C R := by rw [hz] at huses; linarith only [huses]
  have h := ha (16384*A) (8*Q₀) (uses/8) (by positivity) (by positivity) (by positivity) h8 hu'
  rwa [show uses/8*(8*Q₀) = uses*Q₀ by ring1] at h

/-! ### Specialisation to the physical grid -/

open FisherKPP.GridSpectrum FisherKPP.ShiftedPower
open FisherKPP.LiftedGenerator (Lift project project_norm)

omit [FiniteDimensional ℝ E] in
/-- The same starts and copies solve the scaled system and the direct
endpoint equations. Only the former stores auxiliary coordinates. -/
theorem solve_images (hm : 1 ≤ m) (v : E)
    {e : History E m k ≃L[ℝ] History E m k}
    {f : History E m (width .taylor k) ≃L[ℝ] History E m (width .taylor k)}
    (he : Represents .taylor (clock m) τ H e) (hf : DirectRows .taylor m k τ H f) :
    let y := stages m k (τ • H) v
    e.symm ((startRows m v).pack m k) = y.pack m k ∧
    f.symm ((startRows m v).pack m 0) = y.pack m 0 := by
  intro y
  have h (d : ℕ) : (startRows m v).pack m d =
      (L .taylor m k (clock m) τ H y).pack m d := by
    obtain ⟨h₁,h₂,h₃⟩ := stage_solution hm k τ H v
    apply PiLp.ext
    rintro ((i | ⟨i,j⟩) | i)
    · change (if i.val + 1 = 1 then clock m 1 • v else 0) = _
      simp only [show i.val + 1 = 1 ↔ i.val = 0 by omega]
      exact (h₁ i.val i.isLt).symm
    · exact (h₂ (i.val+1) j.val).symm
    · exact (h₃ i.val).symm
  constructor
  · apply e.injective
    rw [e.apply_symm_apply, he]
    exact h k
  · apply f.injective
    change f (f.symm ((startRows m v).pack m (width .taylor k))) =
      f (y.pack m (width .taylor k))
    rw [f.apply_symm_apply,hf]
    exact h 0

omit [FiniteDimensional ℝ E] in
theorem pack_mass (hm : 1 ≤ m) (v : E) (X : Module.End ℝ E)
    (hp : 0 < ‖(Q X k 0 ^ m) v‖) (d : ℕ) (hd : d ≤ k) :
    let y := stages m k X v
    0 < ‖y.pack m d‖^2 ∧ ‖y.pack m d‖^2 ≤ ‖y.pack m k‖^2 := by
  intro y
  rw [packed_energy,packed_energy]
  constructor
  · apply add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => sq_nonneg _)
    change 0 < ∑ _i ∈ range m, ‖(Q X k 0 ^ m) v‖^2
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr hm) (pow_pos hp 2)
  · apply add_le_add_left
    apply sum_le_sum
    intro i _
    unfold stack block
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_sqrt (add_le_add_right
      (sum_le_sum_of_subset_of_nonneg (range_mono hd) (fun _ _ _ => sq_nonneg _)) _)

/-- Starting with a nonnegative nonzero grid vector, the long-step
probability bound applies to the full scaled stack (d = k) and to the
polynomial link (d = 0). The shared mesh uses m = ⌈T α_H / 2⌉. -/
theorem common_mesh [NeZero n] {D a β T α₀ : ℝ}
    (x : Sites ℝ n) (hx : ∀ i, 0 ≤ x i) (hne : x ≠ 0)
    (hD : 0 < D) (hβ : 0 < β) (hδ : 0 < gap n D a)
    (hr : β*‖x‖ / gap n D a < 1) (hT : 0 < T) (he : 0 < ε) (he1 : ε ≤ 1)
    (ha : 0 < α₀) (hov : α₀ ≤ transform n (direction x) 0) :
    let R := β*‖x‖ / gap n D a
    let v := direction x
    let N := order R ε
    let C := liftCost R N
    let A := normalization n N D a R
    let m := ⌈T*A/2⌉₊
    let τ := T/(m:ℝ)
    let H := G n N hD a R
    let k := degree (accuracy R ε α₀)
    let y := initial N (Real.sqrt R) v
    let w := (Q (τ • H) k 0 ^ m) y
    1 ≤ m ∧ 4 ≤ k ∧ τ*A ≤ 2 ∧
    (∀ z, ‖(τ • H) z‖ ≤ 2*‖z‖) ∧
    (∀ j z, ‖(Q (τ • H) k 0 ^ j) z‖ ≤ C/(1-defect k)*‖z‖) ∧
    ∃ u : Curve n, Solution D a β ‖x‖ v u ∧ (∀ i, u 0 i = x i) ∧
    ∃ _ : NeZero N,
      ‖direction (project w) - direction (embed (u T))‖ ≤ ε/2 ∧
      ∀ d ≤ k, 1/(9*longZ C R^2) ≤
        m*‖project w‖^2 / ‖(stages m k (τ • H) y).pack m d‖^2 := by
  intro R v N C A m τ H k y w
  obtain ⟨hR,hv,_,_,u,hu,hinit,_⟩ := theorem11_3 x hx hne hD hβ hδ hr
  have hN : 1 ≤ N := order_pos hR hr he he1
  let hNZ : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hc := (lift_bounds hR.le hr hN).1
  have hA : 0 < A := (normalized N hD hδ R).1
  obtain ⟨_,r,_,_,hd,_⟩ := mesh_exists .chebyshev T A (accuracy R ε α₀)
  have hmesh : Mesh .chebyshev T A (accuracy R ε α₀) m r τ := ⟨rfl, hd, rfl⟩
  obtain ⟨hm,_,_,hs⟩ := mesh_bounds hmesh hT hA
  obtain ⟨hb,hl⟩ := half_step (N := N) hD hδ hR.le hT
  have hk := (degree_least (accuracy R ε α₀)).1
  obtain ⟨hX,hP⟩ := step_and_power hk.1 hc hb hl
  refine ⟨hm,hk.1,hs,hX,hP,u,hu,hinit,hNZ,?_⟩
  have hM := norm_pos_iff.mpr hne
  have hv0 : ∀ i, 0 ≤ v i := fun i => mul_nonneg (inv_pos.mpr hM).le (hx i)
  let γ := ‖x‖ / Real.sqrt R
  have hc0 : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hγ : 0 < γ := div_pos hM hc0
  have heq : β*γ = Real.sqrt R * gap n D a := by
    have hdef : R = β*‖x‖ / gap n D a := rfl
    unfold γ
    rw [← mul_div_assoc, div_eq_iff hc0.ne', ← (eq_div_iff hδ.ne').mp hdef,
      mul_right_comm (Real.sqrt R), ← sq, Real.sq_sqrt hR.le]
  have hu' : Solution D a β (γ*Real.sqrt R) v u := by
    unfold γ
    rw [div_mul_cancel₀ _ hc0.ne']
    exact hu
  obtain ⟨sim⟩ := physicalSimulation (N := N) hD hδ hR hr hγ heq hv0 hv hov hu' hT hmesh le_rfl
  obtain ⟨hp,hdir,_,hprob⟩ := readout sim project_norm hm hk hc hR hr he he1 ha hb hl
  refine ⟨hdir, fun d hd' => ?_⟩
  have hw : 0 < ‖w‖ := hp.trans_le (project_norm w)
  have h := pack_mass (k := k) hm y (τ • H) hw d hd'
  exact hprob _ h.1 h.2

#print axioms J
#print axioms cut
#print axioms cut_sq
#print axioms early_zero
#print axioms shifted_row
#print axioms shift_power
#print axioms solve_stack
#print axioms local_stack
#print axioms free_stack
#print axioms sigma
#print axioms sigma_bounds
#print axioms finish_bound
#print axioms response_window
#print axioms inverse_square
#print axioms power_constant
#print axioms step_and_power
#print axioms longWeight
#print axioms weights
#print axioms combined
#print axioms combined_bound
#print axioms combined_rows
#print axioms full_step_oracle
#print axioms long_selector
#print axioms polynomial_link
#print axioms histories
#print axioms stages
#print axioms stage_solution
#print axioms exp_budget
#print axioms longZ
#print axioms mass_bound
#print axioms readout
#print axioms longScale
#print axioms scale_cap
#print axioms uniform_inverse
#print axioms longCondition
#print axioms compare_condition
#print axioms resource_orders
#print axioms solve_images
#print axioms pack_mass
#print axioms common_mesh

end
end
end FisherKPP.LongStep
