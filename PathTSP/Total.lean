import PathTSP.Rounding
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


variable {d : V → V → ℝ}

def source (ne : s ≠ t) (hd : Distances d) :=
  prepared (c := priced (completeGraph V) d) (chosen_opt ne d).valid
    (fun _ => hd.nn _ _) (complete_ok V)

def ticketWidth (V : Type) [Fintype V] (B : ℕ) :=
  treeBits (Fintype.card V) (Fintype.card (PairE V × Bool)) B

def totalBill (ne : s ≠ t) (hd : Distances d) (B : ℕ)
    (v : PairE V → ℝ) (w : PairE V × Bool → ℝ) :=
  graphBill (completeGraph V) (hkProbe (completeGraph V) s t) 1 B (priced (completeGraph V) d) v +
    roundingBill (source ne hd) B (vertexBits (Fintype.card (PairE V)) 1) (prices v) w

theorem prices_denoms {v : E → ℝ} (a : Denoms B c v) : Denoms B (prices c) (prices v) :=
  fun i => a i.1

structure Result (ne : s ≠ t) (hd : Distances d) (B T : ℕ) (l : List V) : Prop where
  path : l = algorithm ne hd
  ham : Hamilton s t l
  relative : ∀ y, HK (completeGraph V) s t y →
    lengthOf d s t l ≤ 3/2 * cost (priced (completeGraph V) d) y
  optimum : Minimum (HK (completeGraph V) s t) (cost (priced (completeGraph V) d)) (vector s t d)
  first : HKTime (completeGraph V) s t B (priced (completeGraph V) d)
  second : Rounding (source ne hd) B (vertexBits (Fintype.card (PairE V)) 1)
  presentations : (∃ v, Denoms B (priced (completeGraph V) d) v) ∧
    (∃ w, Denoms (ticketWidth V B) (wTree (source ne hd)) w)
  time : ∀ v w, Denoms B (priced (completeGraph V) d) v →
    Denoms (ticketWidth V B) (wTree (source ne hd)) w → totalBill ne hd B v w ≤ T

theorem total (ne : s ≠ t) (hd : Distances d) (rat : ∀ i j, Size B (d i j)) :
    Result ne hd B (dominating (Fintype.card V+B)) (algorithm ne hd) := by
  have z : inputOK B (priced (completeGraph V) d) := fun i => rat _ _
  have z' : inputOK B (prices (priced (completeGraph V) d)) := fun i => z i.1
  have a := hk_time (completeGraph V) s t z
  have b := rounding (source ne hd) (grid_copy (vec_lattice ne d)) z'
  obtain ⟨h,l⟩ := algorithm_spec ne hd
  refine ⟨rfl,h,l,chosen_opt ne d,a,b,⟨denoms_iff.mp z,denoms_iff.mp b.treePhase.1⟩,?_⟩
  intro v w f k
  have i : Fintype.card (PairE V × Bool) = Fintype.card (PairE V)*2 := by simp
  have y := b.time _ _ (prices_denoms f) k
  rw [i] at y
  have m : Fintype.card V ≤ Fintype.card V+B := Nat.le_add_right ..
  exact (Nat.add_le_add (graphBill_le a f) y).trans
    (poly_wholeWork.mono m ((small_graph V).trans (Nat.mul_le_mul m m)) (Nat.le_add_left B (Fintype.card V)))

theorem Result.increase {k z : ℕ} (ne : s ≠ t) (hd : Distances d) {l : List V}
    (r : Result ne hd B k l) (a : k ≤ z) : Result ne hd B z l :=
  ⟨r.path,r.ham,r.relative,r.optimum,r.first,r.second,r.presentations,
    fun _ _ b c => (r.time _ _ b c).trans a⟩

/-- One pair of constants simultaneously bounds every finite instance.
The model charges the finite array operations specified in Charges,
TableTime and GraphLoops, with bit-size invariants on stored rationals. -/
theorem polynomial_algorithm : ∃ C k : ℕ, ∀ (V : Type) [Fintype V] (s t : V)
    (d : V → V → ℝ) (ne : s ≠ t) (hd : Distances d) (B : ℕ),
    (∀ i j, Size B (d i j)) →
    Result ne hd B (C*(Fintype.card V+B+1)^k) (algorithm ne hd) := by
  obtain ⟨C,k,p⟩ := poly_dominating.bound
  exact ⟨C,k,fun V _ s t d ne hd B rat =>
    Result.increase ne hd (total ne hd rat) (p _)⟩

end PathTSP.Alg
