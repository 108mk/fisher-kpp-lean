module

public import FisherKPP.GridSpectrum
import all FisherKPP.GridSpectrum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Heat kernel comparison on the Dirichlet path
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.GridSpectrum FisherKPP.ShiftedPower
namespace FisherKPP.Physical
public section
noncomputable section

open Filter Topology

variable {n : ℕ} {D a t s : ℝ}

/-- A finite system cannot enter the negative orthant in any coordinate
if every negative minimum has strictly positive derivative. -/
private theorem minimum_principle {I : Type*} [Fintype I]
    (f : I → ℝ → ℝ) (hc : ∀ i, Continuous (f i)) (h0 : ∀ i, 0 ≤ f i 0)
    (hd : ∀ i u, 0 < u → f i u < 0 → (∀ j, f i u ≤ f j u) →
      ∃ r : ℝ, 0 < r ∧ HasDerivAt (f i) r u)
    (i : I) (ht : 0 ≤ t) : 0 ≤ f i t := by
  by_contra! h
  have hmin (j : I) := (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_isMinOn
    ⟨0, le_rfl, ht⟩ (hc j).continuousOn
  choose u hu hmu using hmin
  obtain ⟨k, _, hk⟩ := exists_min_image (univ : Finset I) (fun j => f j (u j)) ⟨i,mem_univ _⟩
  have hlo (j : I) (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) t) : f k (u k) ≤ f j v :=
    (hk j (mem_univ _)).trans (hmu j hv)
  have hneg := lt_of_le_of_lt (hlo i t ⟨ht,le_rfl⟩) h
  have hp : 0 < u k := lt_of_le_of_ne (hu k).1 (by
    intro e; rw [← e] at hneg; exact (h0 k).not_gt hneg)
  obtain ⟨r,hr,he⟩ := hd k (u k) hp hneg (fun j => hlo j _ (hu k))
  have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp he).1
  have : r ≤ 0 := by
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with v hv hv0
    have hv' : v < u k := hv
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hlo k v ⟨le_of_lt hv0,hv'.le.trans (hu k).2⟩)) (sub_nonpos.mpr hv'.le)
  exact hr.not_ge this

/-- Spectral kernel of the grid with an arbitrary common rate offset. -/
@[expose] def ker (D a b t : ℝ) (i j : Fin n) :=
  ∑ k : Fin n, exp ((2 * rate D a k + b)*t) * mode k i * mode k j

theorem ker_symm (D a b t : ℝ) (i j : Fin n) : ker D a b t i j = ker D a b t j i :=
  sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem ker_zero (D a b : ℝ) (i j : Fin n) :
    ker D a b 0 i j = if i = j then 1 else 0 := by
  have ho := sine_orthogonal i j
  simp only [PiLp.inner_apply, Real.inner_apply] at ho
  apply Eq.trans _ ho
  apply sum_congr rfl
  intro k _
  rw [mul_zero, Real.exp_zero, one_mul, mode_symm k i, mode_symm k j]

private def edge (D : ℝ) (i j : Fin n) := if i.val+1 = j.val ∨ j.val+1 = i.val then 2*meshRate D n else 0
private def damp (D : ℝ) (n : ℕ) := 2*meshRate D n * n + 1
private def offset (D a : ℝ) (n : ℕ) := -damp D n - 2*(a - 2*meshRate D n)
private def K (D a t : ℝ) (i j : Fin n) := ker D a (offset D a n) t i j

private theorem edge_mode (D a : ℝ) (k i : Fin n) :
    ∑ j, edge D i j * mode k j =
      (2*rate D a k + offset D a n + damp D n) * mode k i := by
  have he (j : Fin n) : edge D i j = 2*entry D a i j -
      (if j = i then 2*(a-2*meshRate D n) else 0) := by
    rw [entry, edge]
    split_ifs <;> first | omega | ring1
  simp only [he, sub_mul, mul_assoc, ite_mul, zero_mul, sum_sub_distrib, ← mul_sum,
    row_mode, sum_ite_eq', ite_eq_left (mem_univ i)]
  unfold offset
  ring1

private def row (D a t : ℝ) (i j : Fin n) :=
  -damp D n * K D a t i j + ∑ l, edge D i l * K D a t l j

private theorem row_deriv (D a t : ℝ) (i j : Fin n) :
    HasDerivAt (fun u => K D a u i j) (row D a t i j) t := by
  let w := fun k : Fin n => 2*rate D a k + offset D a n
  have hd (k : Fin n) (_ : k ∈ univ) :
      HasDerivAt (fun x => exp (w k*x)*mode k i*mode k j)
        (exp (w k*t)*w k*mode k i*mode k j) t := by
    simpa using ((((hasDerivAt_id' t).const_mul (w k)).exp).mul_const (mode k i)).mul_const (mode k j)
  convert HasDerivAt.fun_sum hd using 1 <;> try rfl
  unfold row K ker
  simp only [mul_sum]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have hh : ∑ l, edge D i l * (exp (w k*t)*mode k l*mode k j) =
      exp (w k*t) * (∑ l, edge D i l * mode k l) * mode k j := by
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => by ring1
  unfold w at hh ⊢
  rw [hh, edge_mode D a]
  ring1

private def minor (D a t : ℝ) (i j k l : Fin n) :=
  K D a t i k * K D a t j l - K D a t i l * K D a t j k

private theorem minor_deriv (D a t : ℝ) (i j k l : Fin n) :
    HasDerivAt (fun u => minor D a u i j k l)
      (-2*damp D n * minor D a t i j k l +
        ∑ p, (edge D i p * minor D a t p j k l + edge D j p * minor D a t i p k l)) t := by
  convert ((row_deriv D a t i k).mul (row_deriv D a t j l)).sub
    ((row_deriv D a t i l).mul (row_deriv D a t j k)) using 1 <;> try rfl
  have hh (p : Fin n) :
      edge D i p * minor D a t p j k l + edge D j p * minor D a t i p k l =
        edge D i p * K D a t p k * K D a t j l - edge D i p * K D a t p l * K D a t j k +
        (K D a t i k * (edge D j p * K D a t p l) - K D a t i l * (edge D j p * K D a t p k)) := by
    unfold minor
    ring1
  simp only [hh, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
  unfold row minor
  ring1

private theorem minors (hD : 0 < D) (a : ℝ) {i j k l : Fin n}
    (hi : i ≤ j) (hk : k < l) (ht : 0 ≤ t) : 0 ≤ minor D a t i j k l := by
  let I := {p : Fin n × Fin n // p.1 ≤ p.2}
  let f := fun p : I => fun u => minor D a u p.val.1 p.val.2 k l
  have hc (p : I) : Continuous (f p) := continuous_iff_continuousAt.mpr
    fun _ => (minor_deriv D a _ _ _ k l).continuousAt
  have hz (p : I) : 0 ≤ f p 0 := by
    have hp := p.property
    unfold f minor K
    simp only [ker_zero]
    split_ifs <;> first | omega | norm_num
  have hh : 0 < meshRate D n := mul_pos hD (pow_pos (q_pos n) _)
  apply minimum_principle f hc hz _ ⟨(i,j),hi⟩ ht
  intro p u _ hneg hmin
  let x := p.val.1
  let y := p.val.2
  have hxy : x < y := lt_of_le_of_ne p.property (by
    intro e
    change minor D a u x y k l < 0 at hneg
    rw [e, minor, mul_comm, sub_self] at hneg
    exact lt_irrefl _ hneg)
  refine ⟨_, ?_, minor_deriv D a u x y k l⟩
  have h1 (r : Fin n) : 2*meshRate D n * f p u ≤ edge D x r * minor D a u r y k l := by
    rw [edge]
    split
    · exact mul_le_mul_of_nonneg_left (hmin ⟨(r,y),by change r ≤ y; omega⟩) (by positivity)
    · rw [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
  have h2 (r : Fin n) : 2*meshRate D n * f p u ≤ edge D y r * minor D a u x r k l := by
    rw [edge]
    split
    · exact mul_le_mul_of_nonneg_left (hmin ⟨(x,r),by change x ≤ r; omega⟩) (by positivity)
    · rw [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
  have hsum := sum_le_sum (s := univ) (fun r _ => add_le_add (h1 r) (h2 r))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  change 0 < -2*damp D n * f p u + _
  unfold damp
  linarith only [hsum,hneg]

variable [NeZero n]

private theorem K_pos (D a t : ℝ) : 0 < K D a t (0 : Fin n) 0 := by
  unfold K ker
  refine sum_pos' ?_ ⟨0, mem_univ _, ?_⟩
  case refine_2 => exact mul_pos (mul_pos (exp_pos _) (principal_pos _)) (principal_pos _)
  intro k _
  rw [mul_assoc, ← sq]
  positivity

private theorem first_ratio (hD : 0 < D) (a : ℝ) (j : Fin n)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    K D a s 0 j / K D a s (0:Fin n) 0 ≤ K D a t 0 j / K D a t (0:Fin n) 0 := by
  by_cases hj : j = 0
  · subst j
    rw [div_self (K_pos _ _ _).ne', div_self (K_pos _ _ _).ne']
  let f := fun u => K D a u 0 j / K D a u (0:Fin n) 0
  have hd (u : ℝ) := (row_deriv D a u 0 j).div (row_deriv D a u (0:Fin n) 0)
    (K_pos _ _ _).ne'
  apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    (show ContinuousOn f (Set.Ici 0) from fun u _ => (hd u).continuousAt.continuousWithinAt)
    (fun u _ => (hd u).differentiableAt.differentiableWithinAt) _ hs (hs.trans hst) hst
  intro u hu
  have hu' : 0 ≤ u := interior_subset hu
  change 0 ≤ deriv ((fun u => K D a u 0 j) / fun u => K D a u (0:Fin n) 0) u
  rw [(hd u).deriv]
  apply div_nonneg _ (sq_nonneg _)
  have h (r : Fin n) : 0 ≤ edge D 0 r * minor D a u 0 r 0 j := by
    have hh := mul_pos hD (pow_pos (q_pos n) 2)
    apply mul_nonneg _ (minors hD a (Fin.zero_le _) (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hj)) hu')
    unfold edge meshRate
    split <;> positivity
  have he (r : Fin n) : edge D 0 r * minor D a u 0 r 0 j =
      edge D 0 r * K D a u r j * K D a u (0:Fin n) 0 -
        K D a u 0 j * (edge D 0 r * K D a u r 0) := by unfold minor; ring1
  have hsum := sum_nonneg (s := univ) (fun r _ => h r)
  simp only [he, sum_sub_distrib, ← sum_mul, ← mul_sum] at hsum
  unfold row
  linarith only [hsum]

private theorem mode_step (k : Fin n) {i j : Fin n}
    (hi : i.val+1 < n) (hj : j.val+1 < n) (hij : i.val+j.val+2 < n) :
    mode k ⟨i.val+1,hi⟩ * mode k ⟨j.val+1,hj⟩ =
      mode k i * mode k j + mode k 0 * mode k ⟨i.val+j.val+2,hij⟩ := by
  let x := phase k
  have h (p r t : ℝ) :
      sin (p+t)*sin (r+t) = sin p*sin r + sin t*sin (p+r+t) := by
    have hs (u v : ℝ) : sin u * sin v = (cos (u-v)-cos (u+v))/2 := by
      rw [Real.cos_sub, Real.cos_add]
      ring1
    rw [hs, hs, hs, show p+t-(r+t) = p-r by ring1,
      show t-(p+r+t) = -(p+r) by ring1, Real.cos_neg, show t+(p+r+t)=p+t+(r+t) by ring1]
    ring1
  simp only [mode, GridSpectrum.sample, WithLp.ofLp_toLp, Fin.val_zero, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, zero_add, mul_one]
  have he := h (x*(i.val+1)) (x*(j.val+1)) x
  rw [show x * (i.val+1) + x = x * (i.val+1+1) by ring1,
    show x * (j.val+1) + x = x * (j.val+1+1) by ring1,
    show x*(i.val+1)+x*(j.val+1)+x = x*(i.val+j.val+2+1) by ring1] at he
  unfold x at he
  linarith only [congrArg (fun v => amplitude n ^ 2 * v) he]

omit [NeZero n] in
private theorem reflect_mode (k i : Fin n) :
    mode k i.rev = -Real.cos ((↑(k.val+1:ℕ):ℝ)*π) * mode k i := by
  have hi : (↑(i.rev.val+1:ℕ):ℝ) = q n - (↑(i.val+1:ℕ):ℝ) := by
    rw [eq_sub_iff_add_eq, q, ← Nat.cast_add]
    congr 1
    simp only [Fin.val_rev]
    omega
  change amplitude n * sin (phase k * (↑(i.rev.val+1:ℕ):ℝ)) = _ *
    (amplitude n * sin (phase k * (↑(i.val+1:ℕ):ℝ)))
  rw [hi, mul_sub, phase_pi, Real.sin_sub, Real.sin_nat_mul_pi]
  ring1

private theorem small_triangle (hD : 0 < D) (a : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (i j : Fin n) (hij : i.val+j.val < n) :
    K D a s i j / K D a s (0:Fin n) 0 ≤ K D a t i j / K D a t (0:Fin n) 0 := by
  induction h : i.val generalizing i j with
  | zero =>
    have hi : i = 0 := Fin.ext h
    rw [hi]
    exact first_ratio hD a j hs hst
  | succ u ih =>
    by_cases hj : j = 0
    · rw [hj, K, ker_symm D a _ s i 0, show K D a t i 0 = K D a t 0 i from ker_symm ..]
      exact first_ratio hD a i hs hst
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    let x : Fin n := ⟨u,by omega⟩
    let y : Fin n := ⟨j.val-1,by omega⟩
    have hx : x.val = u := rfl
    have hy : y.val = j.val-1 := rfl
    have hl : x.val+y.val+2 < n := by omega
    let r : Fin n := ⟨x.val+y.val+2,hl⟩
    have he (v : ℝ) : K D a v i j = K D a v x y + K D a v 0 r := by
      unfold K ker
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      have ht := mode_step k (i := x) (j := y) (by omega) (by omega) hl
      have hi : (⟨x.val+1,by omega⟩ : Fin n) = i := Fin.ext (by change x.val+1=i.val; omega)
      have hj' : (⟨y.val+1,by omega⟩ : Fin n) = j := Fin.ext (by change y.val+1=j.val; omega)
      rw [hi,hj'] at ht
      rw [mul_assoc, ht, mul_add, ← mul_assoc, ← mul_assoc _ (mode k 0)]
    rw [he,he,add_div,add_div]
    exact add_le_add (ih x y (by omega) hx) (first_ratio hD a r hs hst)

omit [NeZero n] in
private theorem reflect_K (D a t : ℝ) (i j : Fin n) : K D a t i.rev j.rev = K D a t i j := by
  unfold K ker
  apply sum_congr rfl
  intro k _
  rw [reflect_mode, reflect_mode]
  have hc := Real.sin_sq_add_cos_sq ((↑(k.val+1:ℕ):ℝ)*π)
  rw [Real.sin_nat_mul_pi, zero_pow (by decide : 2 ≠ 0), zero_add] at hc
  rw [mul_assoc, mul_mul_mul_comm (-Real.cos _) (mode k i), ← sq, neg_sq, hc, one_mul, mul_assoc]

theorem ker_pos (D a b t : ℝ) : 0 < ker D a b t (0 : Fin n) 0 := by
  unfold ker
  refine sum_pos' ?_ ⟨0, mem_univ _, ?_⟩
  case refine_2 => exact mul_pos (mul_pos (exp_pos _) (principal_pos _)) (principal_pos _)
  intro k _
  rw [mul_assoc, ← sq]
  positivity

theorem kernel_ratio (hD : 0 < D) (a b : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (i j : Fin n) :
    ker D a b s i j / ker D a b s (0:Fin n) 0 ≤ ker D a b t i j / ker D a b t (0:Fin n) 0 := by
  have hshift (v : ℝ) (x y : Fin n) : ker D a b v x y =
      exp ((b-offset D a n)*v) * K D a v x y := by
    unfold K ker
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, show
      (b-offset D a n)*v + (2*rate D a k + offset D a n)*v = (2*rate D a k+b)*v by ring1]
  rw [hshift,hshift,hshift,hshift, mul_div_mul_left _ _ (exp_pos _).ne',
    mul_div_mul_left _ _ (exp_pos _).ne']
  by_cases hij : i.val+j.val < n
  · exact small_triangle hD a hs hst i j hij
  rw [← reflect_K _ _ _ i j, ← reflect_K _ _ t i j]
  exact small_triangle hD a hs hst _ _ (by simp only [Fin.val_rev]; omega)

/-- Shifted grid heat acting on the unit real input v, in the sine basis. -/
@[expose] def heat (D a t : ℝ) (v : Sites ℝ n) : Sites ℝ n :=
  transform n (WithLp.toLp 2 fun k => exp ((rate D a k + gap n D a)*t) * transform n v k)

theorem heat_zero (D a : ℝ) (v : Sites ℝ n) : heat D a 0 v = v := by
  unfold heat
  rw [show (WithLp.toLp 2 fun k => exp ((rate D a k + gap n D a)*0) * transform n v k :
      Sites ℝ n) = transform n v by ext; simp, transform_twice]

theorem heat_energy (D a t : ℝ) (v : Sites ℝ n) :
    ‖heat D a t v‖^2 = ∑ k : Fin n, exp ((2*rate D a k + 2*gap n D a)*t) * (transform n v k)^2 := by
  rw [norm_energy, heat, transform_twice]
  apply sum_congr rfl
  intro k _
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, sq (exp _),
    ← Real.exp_add, show (rate D a k + gap n D a)*t+(rate D a k + gap n D a)*t =
      (2*rate D a k+2*gap n D a)*t by ring1]

theorem decay (hD : 0 < D) (a : ℝ) (v : Sites ℝ n) :
    Antitone (fun t => ‖heat D a t v‖) := by
  intro u w huw
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [heat_energy, heat_energy]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left huw (by linarith only [rate_top hD a k])))
    (sq_nonneg _)

theorem overlap (D a t : ℝ) (v : Sites ℝ n) :
    transform n v 0 ≤ ‖heat D a t v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [heat_energy]
  have he : 2*rate D a (0:Fin n)+2*gap n D a = 0 := by rw [gap]; ring1
  apply le_trans _ (single_le_sum (f := fun k : Fin n =>
    exp ((2*rate D a k+2*gap n D a)*t) * (transform n v k)^2)
    (fun _ _ => by positivity) (mem_univ (0:Fin n)))
  rw [he,zero_mul,exp_zero,one_mul]

theorem quadratic (D a t : ℝ) (v : Sites ℝ n) :
    ‖heat D a t v‖^2 =
      ∑ i, ∑ j, ker D a (2*gap n D a) t i j * v i * v j := by
  rw [heat_energy]
  simp only [ker, sum_mul]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [transform, action_apply, smul_eq_mul, sq, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun j _ => by ring1

@[expose] def boundary (n : ℕ) [NeZero n] (D a t : ℝ) :=
  ker D a (2*gap n D a) t (0:Fin n) 0

theorem extremal (hD : 0 < D) (a : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    {v : Sites ℝ n} (hv : ∀ i, 0 ≤ v i) :
    ‖heat D a s v‖^2 / boundary n D a s ≤ ‖heat D a t v‖^2 / boundary n D a t := by
  rw [quadratic, quadratic, sum_div, sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [sum_div,sum_div]
  refine sum_le_sum fun j _ => ?_
  rw [mul_div_right_comm, mul_div_right_comm _ (v i), mul_div_right_comm _ (v j),
    mul_div_right_comm _ (v i)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (kernel_ratio hD a _ hs hst i j)
    (hv i)) (hv j)

#print axioms minimum_principle
#print axioms ker
#print axioms ker_symm
#print axioms ker_zero
#print axioms edge
#print axioms damp
#print axioms offset
#print axioms K
#print axioms edge_mode
#print axioms row
#print axioms row_deriv
#print axioms minor
#print axioms minor_deriv
#print axioms minors
#print axioms K_pos
#print axioms first_ratio
#print axioms mode_step
#print axioms reflect_mode
#print axioms small_triangle
#print axioms reflect_K
#print axioms ker_pos
#print axioms kernel_ratio
#print axioms heat
#print axioms heat_zero
#print axioms heat_energy
#print axioms decay
#print axioms overlap
#print axioms quadratic
#print axioms boundary
#print axioms extremal

end
end
end FisherKPP.Physical
