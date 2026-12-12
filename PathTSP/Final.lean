import PathTSP.Comparisons
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
namespace Exact

theorem optimal_factor {α : ℝ} (h : α < 3/2) :
    ∃ (V : Type) (_ : Fintype V) (s t : V) (w : V → V → ℚ) (x : PairE V → ℝ),
      let d := Alg.distances w
      s ≠ t ∧ Distances d ∧ (∀ v z, v ≠ z → 0 < d v z) ∧
      Minimum (HK (completeGraph V) s t) (cost (priced (completeGraph V) d)) x ∧
      α * cost (priced (completeGraph V) d) x < lengthOf d s t (program s t w).1 := by
  simp only [refinement]
  exact sharp h

theorem zero_case {V : Type} [Fintype V] {s t : V} {w : V → V → ℚ}
    (ne : s ≠ t) (hd : Distances (Alg.distances w)) {y : PairE V → ℝ}
    (h : HK (completeGraph V) s t y)
    (z : cost (priced (completeGraph V) (Alg.distances w)) y = 0) :
    lengthOf (Alg.distances w) s t (program s t w).1 = 0 := by
  have u := (result ne hd).1.relative _ h
  rw [z,mul_zero] at u
  exact le_antisymm u (nonnegative_length hd _)

theorem uniform : ∃ C k : ℕ, ∀ (V : Type) [Fintype V] (s t : V) (w : V → V → ℚ)
    (ne : s ≠ t) (hd : Distances (Alg.distances w)),
    let z := program s t w
    Alg.Result ne hd (Alg.digitsOf w) (C*(Alg.inputLength w+1)^k) z.1 ∧
    z.2 ≤ C*(Alg.inputLength w+1)^k := by
  obtain ⟨C,k,h⟩ := Alg.poly_dominating.bound
  refine ⟨C,k,?_⟩
  intro V _ s t w ne hd
  obtain ⟨r,hz⟩ := result ne hd
  exact ⟨Alg.Result.increase ne hd r (h _),hz.trans (h _)⟩

end Exact

/-- End-to-end statement. Costs are measured in the finite-array
model of Charges, TableTime and GraphLoops. Exact.uniform additionally
provides the stage-by-stage invariants and nested solver accounts. -/
theorem verified :
    IsLUB allRatios (3/2:ℝ) ∧ IsLUB ratios (3/2:ℝ) ∧ IsLUB rationalRatios (3/2:ℝ) ∧
    ∃ C k : ℕ, ∀ (V : Type) [Fintype V] (s t : V) (w : V → V → ℚ),
    s ≠ t → Distances (Alg.distances w) →
    let z := Exact.program s t w
    let d := Alg.distances w
    Hamilton s t z.1 ∧
    (∀ y, HK (completeGraph V) s t y →
      lengthOf d s t z.1 ≤ 3/2 * cost (priced (completeGraph V) d) y) ∧
    (∀ l, Hamilton s t l → lengthOf d s t z.1 ≤ 3/2 * lengthOf d s t l) ∧
    z.2 ≤ C*(Alg.inputLength w+1)^k := by
  obtain ⟨C,k,h⟩ := Exact.uniform
  refine ⟨all_gap,path_tsp_gap,rational_gap,C,k,?_⟩
  intro V _ s t w ne hd
  obtain ⟨r,hz⟩ := h V s t w ne hd
  refine ⟨r.ham,r.relative,fun l u => ?_,hz⟩
  have z := r.relative _ (Alg.path_hk u)
  rw [Alg.incidence_cost _ _ _ _ hd.self hd.symm] at z
  exact z

end PathTSP
