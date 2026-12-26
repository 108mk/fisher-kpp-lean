module

public import FisherKPP.GlobalExistence

/-!
# Uniqueness of the global classical Fisher–KPP grid solution
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open FisherKPP.GridSpectrum FisherKPP.ShiftedPower
namespace FisherKPP.Physical
public section
noncomputable section

variable {n : ℕ} {D a β M P : ℝ} {v w : Sites ℝ n} {u y : Curve n}

/-- Subtract the two nonlinear equations before applying grid comparison.
The difference of squares gives the time-dependent diagonal -β(u + y).
No sign or global bound on that diagonal is needed. -/
private theorem difference_nonneg (hD : 0 < D) (eu : Solution D a β M v u)
    (ey : Solution D a β P w y) (h0 : u 0 = y 0) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    0 ≤ u t i - y t i := by
  apply compare_grid hD a (fun s j => u s j - y s j) (fun s j => -β * (u s j + y s j))
    (fun j => (eu.cont j).sub (ey.cont j))
    (fun j => continuous_const.mul ((eu.cont j).add (ey.cont j)))
    (fun j => sub_nonneg.mpr (congrFun h0.symm j).le) _ ht i
  intro s hs j
  refine ⟨_,le_of_eq ?_,(eu.diff s hs j).sub (ey.diff s hs j)⟩
  rw [row_sub]
  ring1

/-- Equal physical initial vectors suffice, even with different
factorizations of the amplitude and site vector. -/
theorem Solution.unique_of_initial_eq (eu : Solution D a β M v u)
    (ey : Solution D a β P w y) (hD : 0 < D) (h0 : u 0 = y 0) :
    Set.EqOn u y (Set.Ici (0:ℝ)) := by
  intro t ht
  funext i
  exact le_antisymm (sub_nonneg.mp (difference_nonneg hD ey eu h0.symm ht i))
    (sub_nonneg.mp (difference_nonneg hD eu ey h0 ht i))

/-- Uniqueness in the original Solution interface, including time zero. -/
theorem Solution.unique (eu : Solution D a β M v u) (ey : Solution D a β M v y)
    (hD : 0 < D) : Set.EqOn u y (Set.Ici (0:ℝ)) :=
  eu.unique_of_initial_eq ey hD (funext fun i => (eu.start i).trans (ey.start i).symm)

/-- There is exactly one forward trajectory among all classical solutions.
The existence witness comes from global_exists. -/
theorem global_exists_unique (hD : 0 < D) (a : ℝ) (hβ : 0 < β) (hM : 0 ≤ M)
    (hv : ∀ i, 0 ≤ v i) :
    ∃! p : Set.Ici (0:ℝ) → FieldAt n,
      ∃ u : Curve n, Solution D a β M v u ∧ p = (fun t => u t.val) := by
  obtain ⟨u,eu,_⟩ := global_exists hD a hβ hM hv
  refine ⟨fun t => u t.val,⟨u,eu,rfl⟩,?_⟩
  rintro p ⟨y,ey,rfl⟩
  exact funext fun t => ey.unique eu hD t.property

open FisherKPP.TrialHistory FisherKPP.Stages FisherKPP.Theorem11_2
open FisherKPP.ShiftRobustness

/-- The exact normalized endpoint used by both history schemes depends
only on the grid initial data, for every T ≥ 0. -/
theorem Solution.unique_target (eu : Solution D a β M v u)
    (ey : Solution D a β M v y) (hD : 0 < D) {T : ℝ} (hT : 0 ≤ T) :
    direction (embed (u T)) = direction (embed (y T)) := by
  rw [eu.unique ey hD (show T ∈ Set.Ici (0:ℝ) from hT)]

/-- The solution used by global11_3 is unique on the forward half-line
among all solutions of the same IVP. The same curve works simultaneously
for both schemes, all admissible shifts and every terminal time. -/
theorem unique11_3 [NeZero n] (hD : 0 < D) (hδ : 0 < gap n D a)
    (hM : 0 < M) (hβ : 0 < β) {R : ℝ} (hdef : R = β*M / gap n D a) (hr : R < 1)
    (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1) :
    ∃ u : Curve n, Solution D a β M v u ∧ ContDiff ℝ 1 u ∧
      (∀ y : Curve n, Solution D a β M v y → Set.EqOn y u (Set.Ici (0:ℝ))) ∧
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
  obtain ⟨u,eu,hc,hb,hrun⟩ := global11_3 hD hδ hM hβ hdef hr hv hv1
  exact ⟨u,eu,hc,fun _ ey => ey.unique eu hD,hb,hrun⟩

#print axioms difference_nonneg
#print axioms Solution.unique_of_initial_eq
#print axioms Solution.unique
#print axioms global_exists_unique
#print axioms Solution.unique_target
#print axioms unique11_3

end
end
end FisherKPP.Physical
