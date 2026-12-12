import PathTSP.RoundEval
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


/-- Rational input, explicitly costed finite-array program. No proof of
feasibility, LP constraint collection, oracle or optimal solution is an
input. The first component lists only internal vertices. -/
def program (s t : V) (d : V → V → ℚ) : List V × ℕ :=
  let g := completeGraph V
  let c := priced g (distances d)
  let B := digitsOf d
  let h := hkEval g s t B c
  let L := vertexBits (Fintype.card (PairE V)) 1
  let r := roundEval (copies g) s t (original h.1) (prices c) (priorities c) B L
  (r.1,h.2+r.2)

variable {d : V → V → ℚ}

def bill (ne : s ≠ t) (hd : Distances (distances d)) :=
  totalBill ne hd (digitsOf d) (denominators (priced (completeGraph V) (distances d)))
    (denominators (wTree (source ne hd)))

theorem program_eq (ne : s ≠ t) (hd : Distances (distances d)) :
    program s t d = (algorithm ne hd,bill ne hd) := by
  have z : inputOK (digitsOf d) (priced (completeGraph V) (distances d)) :=
    fun _ => sized_matrix d _ _
  have z' : inputOK (digitsOf d) (prices (priced (completeGraph V) (distances d))) :=
    fun i => z i.1
  have r := (total ne hd (sized_matrix d)).second
  have e := round_eval (source ne hd) r.input z'
  simp only [program,hk_eval s t z]
  rw [e]
  rfl

theorem program_result (ne : s ≠ t) (hd : Distances (distances d)) :
    let z := program s t d
    Result ne hd (digitsOf d) (dominating (inputLength d)) z.1 ∧
      z.2 ≤ dominating (inputLength d) := by
  have r := total ne hd (sized_matrix d)
  have p := Result.increase ne hd r (poly_dominating.mono (encoded d))
  rw [program_eq ne hd]
  exact ⟨p,p.time _ _ p.first.1.denoms p.second.treePhase.1.denoms⟩

/-- An unconditional bound on the simultaneous outputs of the program.
All coefficients in the time bound are independent of the finite type,
endpoints and costs. -/
theorem verified_program : ∃ C k : ℕ, ∀ (V : Type) [Fintype V] (s t : V)
    (d : V → V → ℚ), s ≠ t → Distances (distances d) →
    let z := program s t d
    Hamilton s t z.1 ∧
    (∀ y, HK (completeGraph V) s t y →
      lengthOf (distances d) s t z.1 ≤ 3/2 * cost (priced (completeGraph V) (distances d)) y) ∧
    z.2 ≤ C*(inputLength d+1)^k := by
  obtain ⟨C,k,u⟩ := poly_dominating.bound
  refine ⟨C,k,?_⟩
  intro V _ s t d ne hd
  obtain ⟨r,h⟩ := program_result ne hd
  exact ⟨r.ham,r.relative,h.trans (u _)⟩

end PathTSP.Alg
