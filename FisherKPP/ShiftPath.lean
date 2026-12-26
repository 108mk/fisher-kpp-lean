module

public import FisherKPP.ShiftTaylor

/-!
# Theorem 11.3. Numerical trajectories for the two sets of rows
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.TrialHistory FisherKPP.Stages FisherKPP.ChebyshevLocal
open FisherKPP.Theorem11_2
namespace FisherKPP.ShiftRobustness
public section
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {m d : ℕ} {s : Scheme} {τ C ζ T α Λ : ℝ} {H : Module.End ℝ E}

@[expose] def err : Scheme → ℕ → ℝ
  | .taylor, k => 7 / ((k+1).factorial:ℝ)
  | .chebyshev, r => 36 / (2^r * (r.factorial:ℝ))

@[expose] def reference (s : Scheme) (τ : ℝ) (H : Module.End ℝ E) : Module.End ℝ E :=
  match s with
  | .taylor => exactStep (-(τ • H))
  | .chebyshev => DirectDefect.transfer (B τ H) Real.pi

/-- Taylor needs only the start. Chebyshev uses the entire partial interval. -/
@[expose] def sample (s : Scheme) (τ : ℝ) (H : Module.End ℝ E) (i : ℕ) (θ : ℝ) (v : E) : E :=
  let w := (reference s τ H ^ i) v
  match s with
  | .taylor => w
  | .chebyshev => DirectDefect.transfer (B τ H) θ w

/-- The endpoint map and the auxiliary coordinates act on the actual
shifted generator. The same positive rescaling is used for all stack bounds. -/
structure Path (s : Scheme) (m d : ℕ) (τ C ζ : ℝ) (H : Module.End ℝ E) where
  P : Module.End ℝ E
  coeff : E →ₗ[ℝ] (ℕ → E)
  free : ∀ v j, 1 ≤ j → j ≤ d → auxRow s d τ (H + ζ • 1) v (coeff v) j = 0
  link : ∀ v, endpoint s d v (coeff v) = P v
  accuracy : ∀ v, ‖Real.exp (-((m:ℝ) * τ * ζ)) • (P^m) v - (reference s τ H ^ m) v‖ ≤
    err s d * (C * ‖v‖)
  stack_le : ∀ v i, i < m → ∀ b : ℝ, (∀ θ, ‖sample s τ H i θ v‖ ≤ b) →
    Real.exp (-((m:ℝ) * τ * ζ)) * block d ((P^i) v) (coeff ((P^i) v)) ≤
      4 * (b + err s d * (C * ‖v‖))

/-- Physical history, including m identical terminal copies. -/
@[expose] def history (p : Path s m d τ C ζ H) (v : E) : Rows E where
  start j := clock m j • (p.P ^ (j-1)) v
  aux j := p.coeff (clock m j • (p.P ^ (j-1)) v)
  copy _ := (p.P ^ m) v

theorem history_rows (p : Path s m d τ C ζ H) (hm : 1 ≤ m) (v : E) :
    let y := L s m d (clock m) τ (H + ζ • 1) (history p v)
    (∀ i < m, y.start (i+1) = if i = 0 then clock m 1 • v else 0) ∧
    (∀ i j, 1 ≤ j → j ≤ d → y.aux i j = 0) ∧ (∀ j, y.copy (j+1) = 0) := by
  have hc (i : ℕ) : 0 < clock m i :=
    div_pos (pow_pos (zero_lt_one.trans_le base_bounds.1) _)
      (pow_pos (zero_lt_one.trans_le base_bounds.1) _)
  refine ⟨?_, fun _ _ h h' => p.free _ _ h h', ?_⟩
  · intro i hi
    cases i with
    | zero => simp [L, history]
    | succ i =>
      simp only [L, history, Nat.add_sub_cancel, Nat.succ_ne_zero, Nat.succ.injEq, ite_false,
        p.link, pow_succ' p.P i, mul_apply_eq_comp]
      rw [map_smul, smul_smul, div_mul_cancel₀ _ (hc _).ne', sub_self]
  · intro j
    cases j with
    | succ j => simp [L, history]
    | zero =>
      simp only [L, history, Nat.zero_add, ite_true, p.link, (clock_weights m).2, one_smul,
        ← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hm, sub_self]

omit [FiniteDimensional ℝ E] in
private theorem rescale_stack {b t u : ℝ} (ht : |t-u| ≤ 1/8) {w : E}
    (h : ‖Real.exp (-u) • w‖ ≤ b) :
    Real.exp (-t) * ‖w‖ ≤ 8/7 * b := by
  have he : Real.exp (u-t) ≤ 8/7 := by
    have hm : u-t ≤ 1/8 := by linarith only [(abs_le.mp ht).1]
    have hx := Real.add_one_le_exp (-(u-t))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at hx
    linarith only [hx, mul_le_mul_of_nonneg_right hm (Real.exp_pos (u-t)).le]
  apply le_trans _ (mul_le_mul he h (norm_nonneg _) (by norm_num))
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
    show u-t + -u = -t by ring1]

theorem taylor_path (hd : 4 ≤ d) (hc : 1 ≤ C)
    (hb : TaylorLocal.PowerBound (τ • H) C) (hs : ∀ v, ‖(τ • H) v‖ ≤ ‖v‖)
    (hx : ∀ v, ‖(τ • (H + ζ • 1)) v‖ ≤ ‖v‖)
    (hz : (m:ℝ)*|τ*ζ| ≤ 1/8) : Nonempty (Path .taylor m d τ C ζ H) := by
  let X := τ • (H + ζ • 1)
  let P := TaylorLocal.Q X d 0
  have hpow : TaylorLocal.PowerBound (-(-(τ • H))) C := by rwa [neg_neg]
  have he : -X = -(τ • H) - (τ*ζ) • 1 := by
    unfold X
    rw [smul_add, smul_smul, neg_add, sub_eq_add_neg]
  have herr (v : E) (i : ℕ) (hi : i ≤ m) :
      ‖Real.exp (-((i:ℝ) * τ * ζ)) • (P^i) v - (reference .taylor τ H ^ i) v‖ ≤
        err .taylor d * (C * ‖v‖) := by
    have h := taylor_products hc hpow he (fun w => by simpa using hs w) hx hd hz hi v
    rw [smul_pow, LinearMap.smul_apply, ← Real.exp_nat_mul, mul_neg, ← mul_assoc] at h
    exact h
  let Z : E →ₗ[ℝ] (ℕ → E) := LinearMap.pi (TaylorLocal.stage X)
  refine ⟨⟨P, Z, ?_, TaylorLocal.homogeneous_endpoint τ (H + ζ • 1) d,
    fun v => herr v m le_rfl, ?_⟩⟩
  · intro v j hj _
    cases j with
    | zero => omega
    | succ i => exact TaylorLocal.homogeneous_rows τ (H + ζ • 1) d v i
  intro v i hi b h
  have ht : |(m:ℝ)*τ*ζ - (i:ℝ)*τ*ζ| ≤ 1/8 := by
    rw [← sub_mul, ← sub_mul, mul_assoc, abs_mul, abs_of_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr hi.le))]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (abs_nonneg _)).trans hz
  have hv := norm_le_norm_sub_add (Real.exp (-((i:ℝ)*τ*ζ)) • (P^i) v)
    ((reference .taylor τ H ^ i) v)
  rw [add_comm] at hv
  have hu := rescale_stack ht (hv.trans (add_le_add (h 0) (herr v i hi.le)))
  have hh := TaylorLocal.homogeneous_stack hx d ((P ^ i) v)
  apply (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)).trans
  have hpos := (norm_nonneg _).trans (h 0)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by rw [err]; positivity)
  linarith only [show Real.sqrt (20/3) ≤ 3 by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩]

theorem chebyshev_path (a : Collocation d m τ C (τ/2*ζ) (H + ζ • 1) (B τ H)) :
    Nonempty (Path .chebyshev m d τ C ζ H) := by
  let P := numerical a Real.pi
  let t := fun (i : ℕ) (θ : ℝ) => i * τ * ζ + (1 - Real.cos θ) * (τ/2*ζ)
  have he (i : ℕ) (hi : i < m) (θ : ℝ) (v : E) :
      ‖Real.exp (-(t i θ)) • numerical a θ ((P^i) v) -
        sample .chebyshev τ H i θ v‖ ≤ err .chebyshev d * (C*‖v‖) := by
    have h := ((control a).lower _).trans ((chebyshev_products a hi θ v).1.trans
      (mul_le_mul_of_nonneg_left ((control a).upper v) (by positivity)))
    rw [rescaled, rescaled, smul_pow, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul (numerical a θ), smul_smul, gain, gain, Real.cos_pi, ← Real.exp_neg,
      ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add,
      show -((1-Real.cos θ)*(τ/2*ζ)) + (i:ℝ) * -((1- -1)*(τ/2*ζ)) = -(t i θ) by
        unfold t; ring1] at h
    exact h
  refine ⟨⟨P, freeCoeffs a, freeCoeffs_rows a, fun v => (profile_end _ _ _).symm, ?_, ?_⟩⟩
  · intro v
    have hm := a.count
    have hp := he (m-1) (by omega) Real.pi v
    have ht : t (m-1) Real.pi = (m:ℝ)*τ*ζ := by
      unfold t
      rw [Real.cos_pi, Nat.cast_sub hm, Nat.cast_one]
      ring1
    rw [ht] at hp
    simp only [sample, reference] at hp
    change ‖Real.exp _ • P ((P^(m-1)) v) -
      DirectDefect.transfer (B τ H) Real.pi ((DirectDefect.transfer (B τ H) Real.pi ^ (m-1)) v)‖ ≤ _ at hp
    rw [← mul_apply_eq_comp, ← pow_succ', ← mul_apply_eq_comp, ← pow_succ',
      Nat.sub_add_cancel hm] at hp
    exact hp
  intro v i hi b h
  have hg (θ : ℝ) : |(m:ℝ)*τ*ζ - t i θ| ≤ 1/8 := by
    have hl : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
    have hn : 0 ≤ 2*(m:ℝ) - (2*i + (1 - Real.cos θ)) := by
      linarith only [hl, Real.neg_one_le_cos θ]
    rw [show (m:ℝ)*τ*ζ - t i θ =
      (2*(m:ℝ) - (2*i + (1 - Real.cos θ))) * (τ/2*ζ) by unfold t; ring1,
      abs_mul, abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ (add_nonneg (by positivity)
      (sub_nonneg.mpr (Real.cos_le_one θ)))) (abs_nonneg _)).trans a.horizon
  let u := b + err .chebyshev d * (C * ‖v‖)
  let e := Real.exp (-((m:ℝ)*τ*ζ))
  have hpos : 0 < e := Real.exp_pos _
  have hb := (norm_nonneg _).trans (h 0)
  have hu : 0 ≤ u := by
    have hc := a.cost
    unfold u
    rw [err]
    positivity
  have hp (θ : ℝ) : ‖profile d ((P^i) v) (freeCoeffs a ((P^i) v)) θ‖ ≤ (8/7*u)/e := by
    rw [le_div_iff₀ hpos, mul_comm]
    have hv := norm_le_norm_sub_add (Real.exp (-(t i θ)) • numerical a θ ((P^i) v))
      (sample .chebyshev τ H i θ v)
    rw [add_comm (‖_‖ : ℝ)] at hv
    exact rescale_stack (hg θ) (hv.trans (add_le_add (h θ) (he i hi θ v)))
  rw [← stackTransfer_norm]
  apply (mul_le_mul_of_nonneg_left (freeCoeffs_stack a _ hp).2 hpos.le).trans
  change e * (Real.sqrt 5 * (8/7*u/e)) ≤ 4 * u
  rw [mul_left_comm, mul_div_cancel₀ _ hpos.ne', ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hu
  linarith only [show Real.sqrt 5 ≤ 3 by exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩]

theorem history_energy (p : Path s m d τ C ζ H) (v : E) :
    ‖(history p v).pack m d‖^2 =
      (∑ i ∈ range m, clock m (i+1)^2 *
        block d ((p.P^i) v) (p.coeff ((p.P^i) v)) ^ 2) +
          (m:ℝ)*‖(p.P^m) v‖^2 := by
  rw [packed_energy]
  congr 1
  · apply sum_congr rfl
    intro i _
    simp only [stack, history, Nat.add_sub_cancel, block, map_smul, Pi.smul_apply, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt
        (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)), mul_add, mul_sum]
    exact Real.sq_sqrt (add_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity))
  · simp [history]

#print axioms err
#print axioms reference
#print axioms sample
#print axioms Path
#print axioms history
#print axioms history_rows
#print axioms rescale_stack
#print axioms taylor_path
#print axioms chebyshev_path
#print axioms history_energy

end
end
end FisherKPP.ShiftRobustness
