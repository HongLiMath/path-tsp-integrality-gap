import PathTSP.Points
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


def combineEval (g : Graph V E) (s t : V) (c : E → ℝ) (F J : Finset E) :=
  let B := connectAt g c (Fintype.card V) (F ∪ J)
  let A := layers F J B
  let z := visit (copies (copies g)) A.card A s
  let n := Fintype.card V
  let m := Fintype.card E
  let spent := (n+1)*(componentWork n m + m+1) + z.calls*(8*m+1) + z.walk.length+1
  (unique z.walk (fun v => v ≠ s ∧ v ≠ t),spent)

def preEval (g : Graph V E) (c : E → ℝ) (B H : ℕ) (N M : Finset (Finset V)) :=
  let n := Fintype.card V
  let m := Fintype.card E
  let pre := 2*n*n*(1+childWork n m H) + m*(m+1) + m*m*(N.card+1)*(m+1) + n*n*(M.card+1)
  dataWidth n m B H + pre + (pricesList c).card * levelWork n m

def afterRounds (g : Graph V E) (s t : V) (x u c : E → ℝ) (B H : ℕ) (N : Finset (Finset V)) :=
  let M := N.filter fun A => cap g (x+u) A = 2
  let a := treeEval g (univ.image (classAt M)) B (weightAt g s t x u c M)
  let F := a.1 \ crossList g M
  let j := repairEval g s t B c F M (payment g s t x u c M F)
  let z := combineEval g s t c F j.1
  (z.1,preEval g c B H N M + z.2 + a.2 + j.2)

def roundEval (g : Graph V E) (s t : V) (x c : E → ℝ) (p : E → ℕ) (B H : ℕ) :=
  let N := generateNarrow g s t x H
  let u := rounds g N p x (Fintype.card E)
  afterRounds g s t x u c B H N

def rounded (D : Setup g s t x u c p) :=
  finish g s t (trimmed D) (augmentParity D) (bridge D)

theorem after_eval (D : Setup g s t x u c p) (z : inputOK B c) (H : ℕ) :
    afterRounds g s t x u c B H (narrowList (findCut g x D.hk.nn) s t) =
    (rounded D,roundingBill D B H (denominators c) (denominators (wTree D))) := by
  have k : ListOf g s t x u (boundaries D) := boundary_list _ D.hk u
  have a : univ.image (classAt (boundaries D)) = blocks g s t x u := by rw [class_eq k];rfl
  have f : tree D \ Interblock g s t x u = trimmed D := rfl
  have m : ((narrowList (findCut g x D.hk.nn) s t).filter fun A => cap g (x+u) A = 2) =
      boundaries D := rfl
  simp only [afterRounds,m,a,weight_eq D k,tree_eval D z,cross_eq k,f,
    payment_eq D k,repair_eval D z,combineEval,connect_eq]
  rfl

theorem round_eval (D : Setup g s t x u c p) (a : inputOK H x) (z : inputOK B c) :
    roundEval g s t x c p B H =
    (rounded D,roundingBill D B H (denominators c) (denominators (wTree D))) := by
  dsimp only [roundEval]
  rw [gen_narrow D.hk a,compute D]
  exact after_eval D z H

end PathTSP.Alg
