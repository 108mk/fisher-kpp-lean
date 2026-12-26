module

public import FisherKPP.Theorem11_2
public import FisherKPP.PerturbedLower
import all FisherKPP.StageSystems

/-!
# Theorem 11.3. Finite histories, encoding and downward rounding
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.TrialHistory FisherKPP.InverseBounds FisherKPP.Stages
open FisherKPP.Theorem11_2
open FisherKPP.LiftedGenerator (Lift)

namespace FisherKPP.ShiftRobustness
public section
noncomputable section

variable {s : Scheme} {m d n N : ℕ} {T τ ζ α Λ R C : ℝ}

/-- Growth over the entire horizon. -/
@[expose] def growth (T ζ : ℝ) := Real.exp (T * |ζ|)

theorem growth_bounds (ht : 0 < T) (hz : T * |ζ| ≤ 1/8) :
    1 ≤ growth T ζ ∧ growth T ζ ≤ 8/7 := by
  refine ⟨Real.one_le_exp (by positivity), ?_⟩
  have h := Real.add_one_le_exp (-(T * |ζ|))
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
  unfold growth
  linarith only [h, mul_le_mul_of_nonneg_right hz (Real.exp_pos (T * |ζ|)).le]

@[expose] def pad (α T : ℝ) := α + 1 / (8*T)

theorem extra_interval (s : Scheme) (α : ℝ) (ht : 0 < T) :
    ⌈T * α / budget s⌉₊ ≤ ⌈T * pad α T / budget s⌉₊ ∧
    ⌈T * pad α T / budget s⌉₊ ≤ ⌈T * α / budget s⌉₊ + 1 := by
  have hb : 1 ≤ budget s := by cases s <;> norm_num [budget]
  have hp := zero_lt_one.trans_le hb
  rw [pad, mul_add, show T * (1/(8*T)) = 1/8 by field_simp, add_div]
  refine ⟨Nat.ceil_mono (le_add_of_nonneg_right (by positivity)), Nat.ceil_le.mpr ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add (Nat.le_ceil _) ((div_le_one hp).mpr ((by norm_num : (1:ℝ)/8 ≤ 1).trans hb))

/-- Shell majorant for the reciprocal squared clock weights. -/
private theorem shells (k : ℕ) :
    ∑ i ∈ range (2^(k+1)-1), (base^k / base^(Nat.log 2 (i+1)))^2 ≤ 8 * (2:ℝ)^k := by
  have hp := zero_lt_one.trans_le base_bounds.1
  induction k with
  | zero => norm_num
  | succ k ih =>
    have ht := pow_pos (by decide : 0 < (2:ℕ)) (k+1)
    have e : 2^(k+1+1)-1 = (2^(k+1)-1) + 2^(k+1) := by rw [pow_succ 2 (k+1)]; omega
    rw [e, sum_range_add]
    have h1 : (∑ i ∈ range (2^(k+1)-1), (base^(k+1) / base^(Nat.log 2 (i+1)))^2) ≤
        (13/10:ℝ)^2 * (8 * 2^k) := by
      apply le_trans _ (mul_le_mul (pow_le_pow_left₀ hp.le base_bounds.2 2) ih
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      rw [mul_sum]
      apply le_of_eq
      apply sum_congr rfl
      intro i _
      rw [pow_succ base k, mul_comm (base^k), mul_div_assoc, mul_pow]
    refine le_trans (b := (13/10:ℝ)^2 * (8 * 2^k) + ∑ _i ∈ range (2^(k+1)), (1:ℝ)) (add_le_add h1 ?_) ?_
    · apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [Nat.log_eq_of_pow_le_of_lt_pow
        (show 2^(k+1) ≤ 2^(k+1)-1+i+1 by omega)
        (show 2^(k+1)-1+i+1 < 2^(k+1+1) by rw [pow_succ 2 (k+1)]; omega),
        div_self (pow_pos hp _).ne', one_pow]
    · rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ (2:ℝ) k]
      linarith only [show (0:ℝ) ≤ 2^k by positivity]

theorem clock_le (hm : 1 ≤ m) : clockCost (clock m) m ≤ 4 := by
  let k := Nat.log 2 m
  have hw : W (clock m) m ≤ 8 * (m:ℝ) := by
    apply le_trans _ ((shells k).trans (mul_le_mul_of_nonneg_left
      (show (2:ℝ)^k ≤ m by exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)) (by norm_num)))
    have hl : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) m
    simp only [W, clock, inv_div, k]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by unfold k at hl; omega))
      fun _ _ _ => sq_nonneg _
  rw [W_clockCost _ hm] at hw
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h := (mul_le_mul_iff_right₀ hp).mp (hw.trans_eq (mul_comm _ _))
  nlinarith only [h]

theorem tolerance (ht : 0 < T) (hm : 1 ≤ m) (hz : T * |ζ| ≤ 1/8) :
    |ζ| ≤ 1 / (2 * T * clockCost (clock m) m) := by
  have hc := clockCost_pos _ hm (clock_weights m).1
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul hz (clock_le hm) hc.le (by norm_num)]


section History
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ω : ℕ → ℝ} {H : Module.End ℝ E} {A D U : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The loss can depend on the number of steps left. Source and propagation
are bounded together, including the local stack when no propagation occurs. -/
structure Window (s : Scheme) (m d : ℕ) (τ A D : ℝ) (H : Module.End ℝ E)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  P : Module.End ℝ E
  Z : E →ₗ[ℝ] F
  source : ∀ (a v : E) (g : ℕ → E),
    let r := block d (v - a) (auxRow s d τ H v g)
    let u := endpoint s d v g - P a
    block d v g ≤ ‖Z a‖ + A * r ∧
    ∀ n < m, ‖(P ^ n) u‖ ≤ D * r ∧ ‖Z ((P ^ n) u)‖ ≤ A * r

theorem window_of_response (P : Module.End ℝ E) (Z : E →ₗ[ℝ] F)
    (hfree : ∀ v, ∃ g, endpoint s d v g = P v ∧ block d v g = ‖Z v‖ ∧
      ∀ j, 1 ≤ j → j ≤ d → auxRow s d τ H v g j = 0)
    (hresp : ∀ v g,
      let r := block d v (auxRow s d τ H v g)
      let u := endpoint s d v g
      block d v g ≤ A * r ∧
      ∀ n < m, ‖(P ^ n) u‖ ≤ D * r ∧ ‖Z ((P ^ n) u)‖ ≤ A * r) :
    Nonempty (Window s m d τ A D H F) := by
  refine ⟨⟨P, Z, ?_⟩⟩
  intro a v g
  obtain ⟨h, he, hz, hzero⟩ := hfree a
  have hend : endpoint s d (v-a) (g-h) = endpoint s d v g - P a := by
    rw [← he]
    simp only [endpoint, Pi.sub_apply, smul_sub, sum_sub_distrib, sub_add_sub_comm]
  have hr : block d (v-a) (auxRow s d τ H (v-a) (g-h)) =
      block d (v-a) (auxRow s d τ H v g) := by
    unfold block
    congr 2
    apply sum_congr rfl
    intro j hj
    rw [aux_sub, hzero _ (Nat.succ_pos _) (mem_range.mp hj), sub_zero]
  have hs := hresp (v-a) (g-h)
  dsimp only at hs
  rw [hend, hr] at hs
  exact ⟨(block_sub d v a g h).trans (add_le_add hz.le hs.1), hs.2⟩

private theorem source_step (loc : Window s m d τ A D H F)
    (ω : ℕ → ℝ) (x : Rows E) (i : ℕ) :
    let y := L s m d ω τ H x
    let a := incoming s d ω x i
    let u := finish s d x (i+1) - loc.P a
    stack d x (i+1) ≤ ‖loc.Z a‖ + A * stack d y (i+1) ∧
    ∀ n < m, ‖(loc.P ^ n) u‖ ≤ D * stack d y (i+1) ∧
      ‖loc.Z ((loc.P ^ n) u)‖ ≤ A * stack d y (i+1) := by
  simpa [stack, L, incoming, finish] using
    loc.source (incoming s d ω x i) (x.start (i+1)) (x.aux (i+1))

/-- Finite-horizon variant of Stages.propagate. -/
theorem propagate {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (loc : Window s m d τ A D H F) (g : E →ₗ[ℝ] G) (x : Rows E)
    (hω : ∀ j, 1 ≤ j → j ≤ m → 0 < ω j ∧ ω j ≤ 1)
    {k : ℝ}
    (hg : ∀ i n, n < m → ‖g ((loc.P ^ n)
      (finish s d x (i+1) - loc.P (incoming s d ω x i)))‖ ≤
      k * stack d (L s m d ω τ H x) (i+1))
    (i : ℕ) (hi : i ≤ m) (hi0 : 1 ≤ i) (n : ℕ) (hn : i+n ≤ m) :
    ‖g ((loc.P ^ n) (finish s d x i))‖ ≤ k * ω i * mass ω d (L s m d ω τ H x) i := by
  induction i generalizing n with
  | zero => omega
  | succ i ih =>
    let a := incoming s d ω x i
    let y := L s m d ω τ H x
    let v := finish s d x (i+1) - loc.P a
    have hprev : ‖g ((loc.P ^ (n+1)) a)‖ ≤ k * ω (i+1) * mass ω d y i :=
      incoming_est (s := s) (d := d) (g.comp (loc.P ^ (n+1))) x y k hi hω
        (fun h => ih (Nat.le_of_succ_le hi) h (n+1) (by omega))
    have hnew : ‖g ((loc.P ^ n) v)‖ ≤ k * stack d y (i+1) := by
      exact hg i n (by omega)
    have he : finish s d x (i+1) = loc.P a + v := (add_sub_cancel _ _).symm
    rw [he, map_add, map_add, mass_step d _ i (hω _ hi0 hi).1]
    rw [pow_succ, mul_apply_eq_comp] at hprev
    exact (norm_add_le _ _).trans (add_le_add hprev hnew)

theorem stack_bound (loc : Window s m d τ A D H F) (x : Rows E)
    (ha : 0 ≤ A) (hω : ∀ j, 1 ≤ j → j ≤ m → 0 < ω j ∧ ω j ≤ 1)
    {i : ℕ} (hi : i < m) :
    stack d x (i+1) ≤ A * mass ω d (L s m d ω τ H x) m := by
  let y := L s m d ω τ H x
  have hp := hω (i+1) (Nat.succ_pos _) hi
  have hg : ‖loc.Z (incoming s d ω x i)‖ ≤ A * ω (i+1) * mass ω d y i := by
    apply incoming_est loc.Z x y _ hi hω
    intro h
    simpa only [pow_zero, one_apply_eq_self] using
      propagate loc loc.Z x hω (k := A)
        (fun j n hn => ((source_step loc ω x j).2 n hn).2) i hi.le h 0 (by omega)
  apply (source_step loc ω x i).1.trans
  apply (add_le_add hg le_rfl).trans
  rw [← mass_step d y i hp.1, mul_assoc (A)]
  apply mul_le_mul_of_nonneg_left _ ha
  exact (mul_le_of_le_one_left (mass_nn (m := i+1)
    (fun j hj hji => hω j hj (hji.trans hi)) d y) hp.2).trans (mass_mono hω d y hi)

theorem copies_bound (loc : Window s m d τ A D H F) (x : Rows E) (hm : 1 ≤ m)
    (hω : ∀ j, 1 ≤ j → j ≤ m → 0 < ω j ∧ ω j ≤ 1)
    (hEnd : ω m = 1) {j : ℕ} (hj : j < m) :
    let y := L s m d ω τ H x
    ‖x.copy (j+1)‖ ≤ D * mass ω d y m + ∑ i ∈ range m, ‖y.copy (i+1)‖ := by
  have he := propagate loc (LinearMap.id : E →ₗ[ℝ] E) x hω (k := D)
    (fun j n hn => ((source_step loc ω x j).2 n hn).1) m le_rfl hm 0 (by omega)
  rw [pow_zero, one_apply_eq_self, LinearMap.id_apply, hEnd, mul_one] at he
  rw [copy_prefix s m d ω τ H x j]
  exact (norm_add_le _ _).trans (add_le_add he ((norm_sum_le _ _).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono hj) fun _ _ _ => norm_nonneg _)))

/-- An a priori bound on every history, before assuming invertibility. -/
theorem history_bound (hu : 0 ≤ U) (hsq : 1 + A^2 + D^2 ≤ U^2) (loc : Window s m d τ A D H F) (x : Rows E) (hm : 1 ≤ m)
    (ha : 0 ≤ A) (hω : ∀ j, 1 ≤ j → j ≤ m → 0 < ω j ∧ ω j ≤ 1) (hEnd : ω m = 1) :
    ‖x.pack m d‖ ≤ (m : ℝ) * clockCost ω m * U *
      ‖(L s m d ω τ H x).pack m d‖ := by
  let y := L s m d ω τ H x
  let u := mass ω d y m
  let v := ∑ i ∈ range m, ‖y.copy (i+1)‖
  let a := A
  let b := D
  have hc := clockCost_pos ω hm hω
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
    (mul_nonneg (mul_nonneg hm' hc.le) hu) (norm_nonneg _))).mp
  calc
    ‖x.pack m d‖ ^ 2 ≤ (∑ _i ∈ range m, (a * u) ^ 2) +
        ∑ _j ∈ range m, (b * u + v) ^ 2 := by
      rw [packed_energy]
      exact add_le_add
        (sum_le_sum fun i hi => pow_le_pow_left₀ (stack_nn _ _ _)
          (stack_bound loc x ha hω (mem_range.mp hi)) 2)
        (sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _)
          (copies_bound loc x hm hω hEnd (mem_range.mp hj)) 2)
    _ = (m : ℝ) * ((a * u) ^ 2 + (b * u + v) ^ 2) := by
      rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, mul_add]
    _ ≤ (m : ℝ) * (U ^ 2 * (W ω m * ‖y.pack m d‖ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hm'
      exact (two_column a b u v).trans (mul_le_mul hsq (residual_energy y d hω)
        (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    _ = ((m : ℝ) * clockCost ω m * U * ‖y.pack m d‖) ^ 2 := by
      rw [W_clockCost ω hm]
      ring1

variable {M : History E m d →ₗ[ℝ] History E m d}
  {e : History E m d ≃L[ℝ] History E m d}

/-- A square realization of the rows is invertible by the a priori estimate. -/
theorem invertible (hu : 0 ≤ U) (hsq : 1 + A^2 + D^2 ≤ U^2) [FiniteDimensional ℝ E] (loc : Window s m d τ A D H F)
    (hM : ∀ x : Rows E, M (x.pack m d) = (L s m d ω τ H x).pack m d)
    (hm : 1 ≤ m) (ha : 0 ≤ A)
    (hω : ∀ j, 1 ≤ j → j ≤ m → 0 < ω j ∧ ω j ≤ 1) (hEnd : ω m = 1) :
    ∃ e : History E m d ≃L[ℝ] History E m d,
      (∀ z, e z = M z) ∧ Represents s ω τ H e ∧
      inverseNorm e ≤ (m : ℝ) * clockCost ω m * U := by
  have hest (z : History E m d) :
      ‖z‖ ≤ (m : ℝ) * clockCost ω m * U * ‖M z‖ := by
    obtain ⟨x, rfl⟩ := pack_surjective m d z
    rw [hM x]
    exact history_bound hu hsq loc x hm ha hω hEnd
  have hinj : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro z hz
    have h := hest z
    rw [hz, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  let e := (LinearEquiv.ofInjectiveEndo M hinj).toContinuousLinearEquiv
  refine ⟨e, fun _ => rfl, hM, ?_⟩
  apply e.symm.toContinuousLinearMap.opNorm_le_bound
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (clockCost_pos ω hm hω).le) hu)
  intro z
  have hh := hest (e.symm z)
  change ‖e.symm z‖ ≤ _ * ‖e (e.symm z)‖ at hh
  rwa [e.apply_symm_apply] at hh

end History

section Encoding
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {H : Module.End ℝ E} {U : ℝ}

@[expose] def Certified (s : Scheme) (m d : ℕ) (τ α U : ℝ) (H : Module.End ℝ E) : Prop :=
  ∃ B : Fin 4 → Work E m d ≃ₗᵢ[ℂ] Work E m d,
    ∀ o : Pair E ≃ₗᵢ[ℂ] Pair E, Oracle α H o →
      ∃ e : History E m d ≃L[ℝ] History E m d,
        (∀ z, e z = scale s • (input s m d).toLinearMap.adjoint (unitary B o (input s m d z))) ∧
        Represents s (clock m) τ H e ∧
        1 ≤ ‖e.toContinuousLinearMap‖ ∧ ‖e.toContinuousLinearMap‖ ≤ scale s ∧
        scale s ≤ 30 ∧
        1 ≤ inverseNorm e / ((m : ℝ) * clockCost (clock m) m) ∧
        inverseNorm e / ((m : ℝ) * clockCost (clock m) m) ≤ U

variable [Nontrivial E] [FiniteDimensional ℝ E]

private theorem certify (mesh : Mesh s T α Λ m d τ) (hT : 0 < T) (ha : 0 < α)
    (hz : T * |ζ| ≤ 1/8) {u : E} (hu : ‖u‖ = 1) (hHu : H u = 0)
    (solve : ∀ M : History E m d →ₗ[ℝ] History E m d, (∀ x : Rows E,
      M (x.pack m d) = (L s m d (clock m) τ (H + ζ • 1) x).pack m d) →
      ∃ e : History E m d ≃L[ℝ] History E m d,
        (∀ z, e z = M z) ∧ Represents s (clock m) τ (H + ζ • 1) e ∧
        inverseNorm e ≤ (m : ℝ) * clockCost (clock m) m * U) :
    Certified s m d τ α U (H + ζ • 1) := by
  obtain ⟨hm, hd, ht, hs⟩ := mesh_bounds mesh hT ha
  obtain ⟨B, hB⟩ := primitives (E := E) hm hd ht ha hs
  refine ⟨B, fun o ho => ?_⟩
  obtain ⟨e, he, hL, hInv⟩ := solve _ (one_query_rows (hB _ o ho))
  obtain ⟨hω, hEnd⟩ := clock_weights m
  have hUp : ‖e.toContinuousLinearMap‖ ≤ scale s := by
    apply e.toContinuousLinearMap.opNorm_le_bound (scale_bounds s).1.le
    intro z
    change ‖e z‖ ≤ _
    rw [he]
    exact decoded_bound s (ports B) (call m d o) z
  have hpos : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hp := mul_pos hpos (clockCost_pos (clock m) hm hω)
  have htime : T = (m:ℝ)*τ := by rw [mesh.2.2, mul_div_cancel₀ _ hpos.ne']
  have hlo := PerturbedLower.scalar_lower hL htime hT hm hd hω hEnd hu hHu (tolerance hT hm hz)
  exact ⟨e, fun z => (he z).trans (compression s B o z), hL, forward_lower hL hm,
    hUp, (scale_bounds s).2.1, (one_le_div hp).mpr hlo,
    (div_le_iff₀ hp).mpr (hInv.trans_eq (mul_comm _ _))⟩

theorem finite_certificate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A D : ℝ} (mesh : Mesh s T α Λ m d τ) (hT : 0 < T) (ha : 0 < α)
    (hz : T * |ζ| ≤ 1/8) {u : E} (hu : ‖u‖ = 1) (hHu : H u = 0)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hsq : 1 + A^2 + D^2 ≤ U^2)
    (w : Nonempty (Window s m d τ A D (H + ζ • 1) F)) :
    Certified s m d τ α U (H + ζ • 1) := by
  obtain ⟨loc⟩ := w
  exact certify mesh hT ha hz hu hHu fun _ h =>
    invertible hU hsq loc h (mesh_bounds mesh hT ha).1 hA (clock_weights m).1 (clock_weights m).2

theorem bounded_certificate (mesh : Mesh s T α Λ m d τ) (hT : 0 < T) (ha : 0 < α)
    (hz : T * |ζ| ≤ 1/8) {u : E} (hu : ‖u‖ = 1) (hHu : H u = 0) (hC : 1 ≤ C)
    (hb : TaylorLocal.PowerBound ((τ / budget s) • (H + ζ • 1)) C)
    (hsmall : ∀ z, ‖((τ / budget s) • (H + ζ • 1)) z‖ ≤ ‖z‖) :
    Certified s m d τ α (upper s C) (H + ζ • 1) := by
  refine certify mesh hT ha hz hu hHu ?_
  intro M hM
  have hm := (mesh_bounds mesh hT ha).1
  obtain ⟨hω, he⟩ := clock_weights m
  cases s with
  | taylor =>
    simp only [budget, div_one] at hsmall hb
    exact Stages.invertible (interval_estimates
      (TaylorLocal.intervalData hsmall hb (zero_le_one.trans hC) d) hC) hM hm hC hω he
  | chebyshev =>
    have h4 : 4 ≤ d := mesh.2.1.1.1
    have heq : -(ChebyshevLocal.B τ (H + ζ • 1)) =
        (τ / budget .chebyshev) • (H + ζ • 1) := by
      rw [ChebyshevLocal.B, neg_div, neg_smul, neg_neg, budget]
    rw [← heq] at hb
    have hB (z : E) : ‖ChebyshevLocal.B τ (H + ζ • 1) z‖ ≤ ‖z‖ := by
      simpa only [← heq, LinearMap.neg_apply, norm_neg] using hsmall z
    exact Stages.invertible (interval_estimates (ChebyshevLocal.chebyshevIntervalData
      (PoissonFour.chebyshevAnalysis h4 hC hb hB)) hC) hM hm hC hω he

end Encoding

section Concrete
open GridSpectrum ShiftedPower
open scoped RealInnerProductSpace
variable [NeZero n] {D a : ℝ}

/-- Shifting each negative diagonal block by δ cannot increase its norm.
This saves the δ term in the normalization, enough for downward rounding. -/
theorem spare (hD : 0 < D) (hδ : 0 < gap n D a) (R : ℝ) (x : Lift ℂ n N) :
    ‖G n N hD a R x‖ ≤ (normalization n N D a R - gap n D a) * ‖x‖ := by
  let S := gridSite (W := ℂ) n hD a
  let δ := gap n D a
  have hs : ‖LiftedGenerator.diagPart S x + δ • x‖ ≤ ‖LiftedGenerator.diagPart S x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply sum_le_sum
    intro i _
    rw [PiLp.add_apply, PiLp.smul_apply, LiftedGenerator.diag_apply, norm_add_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg hδ.le]
    have h := tensor_gap S (x i)
    change ⟪tensorDiagonal S i.val (x i), x i⟫ ≤ -((i.val:ℝ)+1) * δ * ‖x i‖^2 at h
    have ht : 0 ≤ δ := hδ.le
    linarith only [mul_le_mul_of_nonneg_left h ht,
      show 0 ≤ (i.val:ℝ)*δ^2*‖x i‖^2 by positivity, sq_nonneg (δ*‖x i‖)]
  have hd := LiftedGenerator.diag_norm S (hδ.le.trans (LiftedGenerator.gap_le_scale hD a))
    (LiftedGenerator.grid_norm hD hδ.le) x
  rw [G, LiftedGenerator.H_apply, LiftedGenerator.A, LinearMap.add_apply, add_right_comm]
  apply (norm_add_le _ _).trans
  apply (add_le_add (hs.trans hd) (LiftedGenerator.upper_norm (Real.sqrt_nonneg R) hδ.le x)).trans_eq
  rw [normalization, LiftedGenerator.alpha]
  ring1

theorem shifted_oracle (hD : 0 < D) (ha : 0 < α)
    (hn : ∀ x : Lift ℂ n N, ‖(G n N hD a R + ζ • 1) x‖ ≤ α * ‖x‖) :
    ∃ o : Pair (Lift ℂ n N) ≃ₗᵢ[ℂ] Pair (Lift ℂ n N),
      Oracle α (G n N hD a R + ζ • 1) o := by
  let A : Module.End ℂ (Lift ℂ n N) := LiftedGenerator.complexH hD a (Real.sqrt R) + ζ • 1
  have hA (x) : A x = (G n N hD a R + ζ • 1) x := by
    simp only [A, LinearMap.add_apply, LiftedGenerator.complexH_apply, G,
      LinearMap.smul_apply, one_apply_eq_self]
  have hs (x : Lift ℂ n N) : ‖(α⁻¹ • A) x‖ ≤ ‖x‖ := by
    rw [LinearMap.smul_apply, hA, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le,
      inv_mul_le_iff₀ ha]
    exact hn x
  obtain ⟨o, ho⟩ := dilation (α⁻¹ • A) hs
  exact ⟨o, fun x => by rw [ho, LinearMap.smul_apply, smul_inv_smul₀ ha.ne', hA]⟩

theorem shifted_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Module.End ℝ E} {b : ℝ} (hn : ∀ x, ‖H x‖ ≤ b * ‖x‖)
    (hb : b + |ζ| ≤ α) (x : E) : ‖(H + ζ • 1) x‖ ≤ α * ‖x‖ := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  exact (add_le_add (hn x) le_rfl).trans ((add_mul _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))

theorem step_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Module.End ℝ E} (ht : 0 ≤ τ) (hs : τ * α ≤ 1)
    (hn : ∀ x, ‖H x‖ ≤ α * ‖x‖) (x : E) : ‖(τ • H) x‖ ≤ ‖x‖ := by
  rw [LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg ht]
  apply (mul_le_mul_of_nonneg_left (hn x) ht).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) hs

theorem downward [NeZero N] (hD : 0 < D) (hδ : 0 < gap n D a) (hR : 0 ≤ R) (hr : R < 1)
    (hT : 0 < T) (hz : ζ ≤ 0) (hdown : -ζ ≤ min (gap n D a) (1/(8*T)))
    (mesh : Mesh s T (normalization n N D a R) Λ m d τ) :
    (∃ o, Oracle (normalization n N D a R) (G n N hD a R + ζ • 1) o) ∧
    Certified s m d τ (normalization n N D a R) (upper s (liftCost R N))
      (G n N hD a R + ζ • 1) := by
  let t := τ / budget s
  let H := G n N hD a R
  let b := normalization n N D a R
  have ha := (normalized N hD hδ R).1
  obtain ⟨hm, _, ht, hs⟩ := mesh_bounds mesh hT ha
  have hν : 1 ≤ budget s := by cases s <;> norm_num [budget]
  have hp := zero_lt_one.trans_le hν
  have ht0 : 0 < t := div_pos ht hp
  have ht1 : t * b ≤ 1 := by
    rw [show t = τ / budget s by rfl, div_mul_eq_mul_div, div_le_iff₀ hp, one_mul]
    exact hs
  obtain ⟨h1,h2⟩ := le_min_iff.mp hdown
  have hz' : T * |ζ| ≤ 1/8 := by
    rw [abs_of_nonpos hz]
    linarith only [(le_div_iff₀ (by positivity)).mp h2]
  have hn := shifted_bound (ζ := ζ) (α := b) (spare (N := N) hD hδ R)
    (by rw [abs_of_nonpos hz]; unfold b; linarith only [h1])
  obtain ⟨hu,hHu⟩ := LiftedGenerator.stationary n N hD a (Real.sqrt R)
  have hC := (lift_bounds hR hr (Nat.pos_of_ne_zero (NeZero.ne N))).1
  refine ⟨shifted_oracle hD ha hn, bounded_certificate mesh hT ha hz' hu
    (show H _ = 0 from hHu) hC ?_ (step_small ht0.le ht1 hn)⟩
  let w := 1 + t * ζ
  have htm : τ ≤ T := by
    rw [mesh.2.2]
    exact div_le_self hT.le (by exact_mod_cast hm)
  have hw : 0 < w := by
    have htT := (show t ≤ τ from div_le_self ht.le hν).trans htm
    have hh := mul_le_mul_of_nonneg_right htT (abs_nonneg ζ)
    rw [abs_of_nonpos hz] at hz' hh
    unfold w
    linarith only [hh,hz']
  have hw1 : w ≤ 1 := by unfold w; exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht0.le hz)
  have hsmall := step_small (div_pos ht0 hw).le (α := b - gap n D a)
    (by rw [div_mul_eq_mul_div, div_le_iff₀ hw]; unfold w
        linarith only [ht1, mul_le_mul_of_nonneg_left h1 ht0.le]) (spare (N := N) hD hδ R)
  have hpow : TaylorLocal.PowerBound ((t/w) • H) (liftCost R N) := by
    unfold H G
    unfold G at hsmall
    rw [LiftedGenerator.H_eq_generator hD (Real.sqrt_nonneg R) hδ.le] at hsmall ⊢
    exact ordered_power (gridSite n hD a) N hδ.le hR (div_pos ht0 hw).le hsmall
  have he : TaylorLocal.V (t • (H + ζ • 1)) = w • TaylorLocal.V ((t/w) • H) := by
    rw [TaylorLocal.V, TaylorLocal.V, smul_add, smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ _ hw.ne']
    unfold w
    rw [add_smul, one_smul]
    abel
  intro j x
  change ‖(TaylorLocal.V (t • (H + ζ • 1)) ^ j) x‖ ≤ _
  rw [he, smul_pow, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (pow_pos hw j).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hw.le hw1)).trans (hpow j x)

end Concrete

#print axioms growth
#print axioms growth_bounds
#print axioms pad
#print axioms extra_interval
#print axioms shells
#print axioms clock_le
#print axioms tolerance
#print axioms Window
#print axioms window_of_response
#print axioms source_step
#print axioms propagate
#print axioms stack_bound
#print axioms copies_bound
#print axioms history_bound
#print axioms invertible
#print axioms Certified
#print axioms certify
#print axioms finite_certificate
#print axioms bounded_certificate
#print axioms spare
#print axioms shifted_oracle
#print axioms shifted_bound
#print axioms step_small
#print axioms downward

end
end
end FisherKPP.ShiftRobustness
