import PathTSP.Account
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell Opt DP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


open Alg

/-- Every call for pinned shores has this bound, irrespective of which
vertices have already been identified. -/
def Child (g : Graph V E) (b : ℕ) (d : V → ℝ) (x : E → ℝ) :=
  ∀ (I : Finset (V × V)) (A C : Finset V),
    let M := arcs g I
    let w := cweight d x
    let U := pins E A
    let W := pins E C
    Account (explicitRows (orderRows M U W)) 0 (subBits (Fintype.card E) b)
      (explicitLimit (Fintype.card (V ⊕ E))) 0 (childWork (Fintype.card V) (Fintype.card E) b) w
      ((closure _).run M U W w) (fun _ => True)

theorem Nested.pay {d : V → ℝ} (a : Nested g B d x) : Child g B d x := by
  intro I A C
  have t := Certified.account (a I A C) 0 (Y := fun _ => True) (fun _ h => h)
  unfold childWork orderWork
  rw [← Fintype.card_sum]
  exact t

def GraphAccount (g : Graph V E) {R : Finset (Row E)} (o : Probe R) (H B : ℕ)
    (w : E → ℝ) (Y : (E → ℝ) → Prop) :=
  let n := Fintype.card V
  let m := Fintype.card E
  let D := inputSize m H B
  Account o H B (graphLimit n m) (probeWork n m D) (programWork n m D) w (ideal R w) Y

def HKTime (g : Graph V E) (s t : V) (B : ℕ) (c : E → ℝ) :=
  GraphAccount g (hkProbe g s t) 1 B c (fun y =>
    Child g (peak (Fintype.card E) (inputSize (Fintype.card E) 1 B)) (degrees g y) (twice y) ∧
    1 + Fintype.card (V × V) ≤ graphLimit (Fintype.card V) (Fintype.card E))

def TreeTime (g : Graph V E) (s t : V) (x u : E → ℝ) (B : ℕ) (c : E → ℝ) :=
  let n := Fintype.card V
  let m := Fintype.card E
  GraphAccount g (treeProbe g (blocks g s t x u)) (n+1) (treeBits n m B) c (fun y =>
    Child g (peak m (inputSize m (n+1) (treeBits n m B))) (fun _ => 1) y ∧ n ≤ graphLimit n m)

def JoinTime (g : Graph V E) (B : ℕ) (c : E → ℝ) :=
  let n := Fintype.card V
  let m := Fintype.card E
  ∀ U Q, GraphAccount g (joinProbe g U Q) m B c (fun y =>
    Child g (peak m (inputSize m m B)) (degrees g (Opt.dist y)) (twice (Opt.dist y)) ∧
    ∀ k : Box y, (oddCuts (findCut g (Opt.dist y) (dist_nonneg k))
      (flip Q (odds g (near y)))).calls + m ≤ graphLimit n m)

theorem hk_time (g : Graph V E) (s t : V) (a : inputOK B c) : HKTime g s t B c := by
  apply Certified.account (hk_run g s t a)
  exact fun y k => ⟨k.pay,by rw [Fintype.card_prod];unfold graphLimit;omega⟩

theorem tree_time (D : Setup g s t x u c p) (a : inputOK B c) :
    TreeTime g s t x u B (weight (buildGrid c D.nn) (anchors D)) := by
  apply Certified.account (tree_run g s t x u (tree_size _ _ a))
  exact fun y k => ⟨k.pay,by unfold graphLimit;omega⟩

theorem join_time (g : Graph V E) (a : inputOK B c) : JoinTime g B c := by
  intro U Q
  apply Certified.account (join_run g a U Q)
  exact fun y k => ⟨k.1.pay,fun v => (k.2 v).trans (by unfold graphLimit;omega)⟩

theorem small_graph (V : Type) [Fintype V] :
    Fintype.card (PairE V) ≤ Fintype.card V * Fintype.card V := by
  let g := completeGraph V
  let f := fun K : PairE V => (g.src K,g.dst K)
  have inj : Function.Injective f := by
    intro i j e
    apply Subtype.ext
    rw [pair_repr i,pair_repr j,(Prod.mk.inj e).1,(Prod.mk.inj e).2]
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective f inj

end PathTSP.LP
