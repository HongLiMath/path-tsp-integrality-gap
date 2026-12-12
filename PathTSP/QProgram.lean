import PathTSP.QFinish
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Opt DP
variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℚ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


def finishRounds (g : Graph V E) (s t : V) (x u c : E → ℚ) (B H : ℕ)
    (N : Finset (Finset V)) :=
  let M := marked g N x u
  let a := treeQ g (univ.image (Alg.classAt M)) B (weightQ g s t x u c M)
  let F := a.1 \ Alg.crossList g M
  let j := repairQ g s t B c F M (paymentQ g s t x u c M F)
  let z := combineQ g s t c F j.1
  (z.1,preQ g c B H N M + z.2 + a.2 + j.2)

theorem finish_eq (g : Graph V E) (s t : V) (x u c : E → ℚ) (B H : ℕ)
    (N : Finset (Finset V)) :
    finishRounds g s t x u c B H N =
      Alg.afterRounds g s t (vector x) (vector u) (vector c) B H N := by
  simp only [finishRounds,marked_eq,tree_eq,weightQ_eq,repair_eq,payment_cast,combine_cast,pre_cast,
    Alg.afterRounds]

def rounding (g : Graph V E) (s t : V) (x c : E → ℚ) (p : E → ℕ) (B H : ℕ) :=
  let N := list g s t x H
  let u := recallQ (roundsQ g N p x (Fintype.card E))
  finishRounds g s t x u c B H N

theorem rounding_eq (g : Graph V E) (s t : V) (x c : E → ℚ) (p : E → ℕ) (B H : ℕ) :
    rounding g s t x c p B H = Alg.roundEval g s t (vector x) (vector c) p B H := by
  simp only [rounding,finish_eq,rounds_eq,list_eq,Alg.roundEval]

def double (x : E → ℚ) (e : E × Bool) := if e.2 then x e.1 else 0
def twiceCost (c : E → ℚ) (e : E × Bool) := c e.1
theorem double_eq (x : E → ℚ) : vector (double x) = original (vector x) := by
  funext i
  simp only [vector,double,original]
  split <;> simp

/-- All scalar data on this evaluation path are rational or integral.
The returned list omits the two prescribed endpoints. -/
def program (s t : V) (d : V → V → ℚ) : List V × ℕ :=
  let g := completeGraph V
  let c := fun i => d (g.src i) (g.dst i)
  let B := Alg.digitsOf d
  let h := first g s t B c
  let L := vertexBits (Fintype.card (PairE V)) 1
  let r := rounding (copies g) s t (double h.1) (twiceCost c) (order c) B L
  (r.1,h.2+r.2)

/-- Both components agree on every input, even if it is not a metric. -/
theorem refinement (s t : V) (d : V → V → ℚ) :
    program s t d = Alg.program s t d := by
  let g := completeGraph V
  have e : priced g (Alg.distances d) = vector (fun i => d (g.src i) (g.dst i)) := rfl
  unfold g at e
  simp only [program,rounding_eq,double_eq,order_eq,Alg.program,e,first_eq]
  rfl

theorem result {d : V → V → ℚ} (ne : s ≠ t) (hd : Distances (Alg.distances d)) :
    let z := program s t d
    Alg.Result ne hd (Alg.digitsOf d) (Alg.dominating (Alg.inputLength d)) z.1 ∧
      z.2 ≤ Alg.dominating (Alg.inputLength d) := by
  rw [refinement]
  exact Alg.program_result ne hd

end PathTSP.Exact
