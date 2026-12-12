import PathTSP.QTrace
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Opt DP
variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℚ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


/-- Number of scalar comparisons in the all-pairs implementation of
the lexicographic tie-breaking pass. -/
def comparisons {I A β : Type} [LinearOrder β] (f : A → I → β) :
    List I → Finset A → ℕ
  | [], _ => 0
  | i::l, S => S.card*S.card + comparisons f l (Scan.minima S (fun a => f a i))

theorem comparisons_le {I A β : Type} [LinearOrder β] (f : A → I → β) (l : List I)
    (S : Finset A) :
    comparisons f l S ≤ l.length * (S.card*S.card) := by
  induction l generalizing S with
  | nil => simp [comparisons]
  | cons i l ih =>
    let U := Scan.minima S (fun a => f a i)
    have c : U.card ≤ S.card := card_filter_le ..
    rw [comparisons,List.length_cons,add_mul,one_mul,Nat.add_comm]
    exact Nat.add_le_add_right ((ih U).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul c c))) _

theorem selector {I A β : Type} [Fintype I] [LinearOrder β] {S : Finset A}
    (f : A → I → β) (inj : Function.Injective f) (m : S.Nonempty) :
    Scan.screen f univ.toList S = {Scan.lex f m} ∧
      comparisons f univ.toList S ≤ Fintype.card I * (S.card*S.card) := by
  refine ⟨Scan.lex_unique inj m,?_⟩
  simpa only [length_toList,card_univ] using comparisons_le f univ.toList S

theorem rows_compare {I : Type} [Fintype I] (A : Finset (LP.Row I))
    (h : A.Nonempty) (p : A.card ≤ n) :
    Scan.screen signature univ.toList A = {selectRow h} ∧
    comparisons signature univ.toList A ≤ (Fintype.card I+1)*(n*n) := by
  have s := selector signature signature_inj h
  rw [Fintype.card_option] at s
  exact ⟨s.1,s.2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul p p))⟩

theorem sets_compare (A : Finset (Finset E)) (h : A.Nonempty) (p : A.card ≤ n) :
    Scan.screen Scan.bits univ.toList A = {Scan.pickSet h} ∧
    comparisons Scan.bits univ.toList A ≤ Fintype.card E*(n*n) := by
  have s := selector Scan.bits Scan.bits_inj h
  exact ⟨s.1,s.2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul p p))⟩

def writes (g : Graph V E) (M : Finset (Finset V)) (p : E → ℕ) (x : E → ℚ) :=
  ∑ k ∈ range (Fintype.card E + 1), (roundsQ g M p x k).card

theorem writes_eq (g : Graph V E) (M : Finset (Finset V)) (p : E → ℕ) (x : E → ℚ) :
    writes g M p x = Fintype.card E * (Fintype.card E+1) := by
  have z (k) : (roundsQ g M p x k).card = Fintype.card E := by
    cases k <;> simp [roundsQ,Tables.entries]
  simp [writes,z,Nat.mul_comm]

def pivotWrites {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℚ) (d : I → ℚ) :=
  ∑ k ∈ range (Fintype.card I+1), (array P d (univ.toList.drop k)).card

theorem pivot_eq {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℚ) (d : I → ℚ) :
    pivotWrites P d = linCells (Fintype.card I) := by
  simp [pivotWrites,array_card,linCells,mul_assoc]

end PathTSP.Exact
