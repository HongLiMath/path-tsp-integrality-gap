import PathTSP.GraphLoops
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


def roundWork (n m b h : ℕ) := otherWork n m b h + treeWork n m b + dpWork n m b
theorem poly_roundWork : Poly₄ roundWork :=
  fun a b c d => (Poly.add (Poly.add (poly_otherWork a b c d) (poly_treeWork a b c)) (poly_dpWork a b c))

def wholeWork (n m b : ℕ) := hkWork n m b + roundWork n (m*2) b (vertexBits m 1)
theorem poly_wholeWork : Poly₃ wholeWork :=
  fun a b c => (Poly.add (poly_hkWork a b c) (poly_roundWork a (Poly.mul b (Poly.num 2)) c (poly_vertexBits b (Poly.num 1))))

def dominating (N : ℕ) := wholeWork N (N*N) N
theorem poly_dominating : Poly dominating :=
  ((fun a : Poly (fun i => i) => (poly_wholeWork a (Poly.mul a a) a)) Poly.id)

def wTree (D : Setup g s t x u c p) := weight (buildGrid c D.nn) (anchors D)

def roundingBill (D : Setup g s t x u c p) (B H : ℕ) (v w : E → ℝ) :=
  let n := Fintype.card V
  let m := Fintype.card E
  otherBill D B H +
    graphBill g (treeProbe g (blocks g s t x u)) (n+1) (treeBits n m B) (wTree D) w +
    tableBill g (target g s t (trimmed D)) (boundaries D) B c v

/-- Specification of all variable-depth phases following the input LP.
A denominator vector is supplied for the input prices, the induced tree
objective may use any presentation meeting its proved size bound. -/
structure Rounding (D : Setup g s t x u c p) (B H : ℕ) : Prop where
  input : inputOK H x
  costs : inputOK B c
  narrow : Child g H (degrees g x) (twice x)
  listed : ListOf g s t x u (boundaries D)
  blocksByTests : ∀ v z, SameBlock g s t x u v z ↔ ∀ A ∈ boundaries D, v ∈ A ↔ z ∈ A
  levels : (buildGrid c D.nn).levels.card ≤ Fintype.card E
  widths : ∀ h ∈ (buildGrid c D.nn).levels,
    (buildGrid c D.nn).width h = h - prev (buildGrid c D.nn) h
  stages : ∀ k, inputOK H (rounds g (narrowList (findCut g x D.hk.nn) s t) p x k)
  complement : rounds g (narrowList (findCut g x D.hk.nn) s t) p x (Fintype.card E) = u
  anchorsSmall : ∀ A, Size (anchorBits (Fintype.card V) (Fintype.card E) H)
    (gain g x (budget g s t x u) A)
  groups : ∀ h, Fintype.card (Hubs g s t x u c h) ≤ Fintype.card V ∧
    Fintype.card (Nodes g (trimmed D) c h) ≤ Fintype.card V
  directionTests : ∀ h,
    floodTests (roots (anchors D h) (trimmed D)) (stepNode g s t x u c (trimmed D) h) ≤
      waveWork (Fintype.card V)
  treePhase : TreeTime g s t x u B (wTree D)
  correction : JoinTime g B c
  pricesSmall : ∀ A J, Size (costBits (Fintype.card V) (Fintype.card E) B)
    (regionCost (buildGrid c D.nn) (dirs D) A J)
  traverse : (pathLog D).calls ≤ 8*Fintype.card E + 1 ∧
    (pathLog D).walk.length ≤ 8*Fintype.card E
  time : ∀ v w, Denoms B c v → Denoms (treeBits (Fintype.card V) (Fintype.card E) B) (wTree D) w →
    roundingBill D B H v w ≤ roundWork (Fintype.card V) (Fintype.card E) B H

theorem rounding (D : Setup g s t x u c p) (b : GridAt H x) (z : inputOK B c) :
    Rounding D B H := by
  have a := fits_box b (fun i => ⟨D.hk.nn i,D.hk.edge_bound i⟩)
  have k : ListOf g s t x u (boundaries D) := boundary_list _ D.hk u
  have r := tree_time D z
  have j := join_time g z
  refine ⟨a,z,(cuts_run _ (a.up (Nat.le_succ _))).pay,k,block_list k,
    number_levels _,fun _ e => width_eq e,rounds_sized D.hk _ b p,compute D _,
    anchor_size _ _ g a (complement_sized D b),
    fun _ => ⟨parts_bound ..,parts_bound ..⟩,fun h => flood_tests _ _ (parts_bound ..),
    r,j,cost_size _ _ z,path_count D,?_⟩
  intro v w hv hw
  exact Nat.add_le_add (Nat.add_le_add (other_le D B H) (graphBill_le r hw))
    (tableBill_le k _ j hv)

end PathTSP.Alg
