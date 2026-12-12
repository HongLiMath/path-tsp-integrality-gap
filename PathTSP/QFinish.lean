import PathTSP.QGroups
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Opt DP
variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℚ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


def rewardQ (g : Graph V E) (s t : V) (x u c : E → ℚ) (M : Finset (Finset V))
    (F : Finset E) (S : Finset V) (J : Finset E) (h : ℚ) :=
  let L := groupQ g s t x u c M h
  let f := Alg.partAt g (F ∪ cheapQ c h)
  (Alg.earnedAt g s f (Alg.partitionRel M) L F S J : ℚ) +
     Alg.seenAt g s t (Alg.crossList g M) L S J

theorem reward_cast (g : Graph V E) (s t : V) (x u c : E → ℚ) (M : Finset (Finset V))
    (F : Finset E) (S : Finset V) (J : Finset E) (h : ℚ) :
    (rewardQ g s t x u c M F S J h:ℝ) =
    Alg.rewardEval g s t (vector x) (vector u) (vector c) M F S J h := by
  rw [rewardQ,cheap_eq,groups_eq]
  simp only [Alg.rewardEval,prior,Rat.cast_add,Rat.cast_natCast]

def paymentQ (g : Graph V E) (s t : V) (x u c : E → ℚ) (M : Finset (Finset V))
    (F : Finset E) (S : Finset V) (J : Finset E) :=
  (∑ i ∈ keep J g.src S, c i) - 2 * total c (rewardQ g s t x u c M F S J)

theorem payment_cast (g : Graph V E) (s t : V) (x u c : E → ℚ) (M : Finset (Finset V))
    (F : Finset E) :
    costs (paymentQ g s t x u c M F) =
      Alg.payment g s t (vector x) (vector u) (vector c) M F := by
  funext S J
  change (paymentQ g s t x u c M F S J:ℝ) = _
  rw [paymentQ,Rat.cast_sub,Rat.cast_mul,cast_sum,total_eq c (reward_cast g s t x u c M F S J)]
  simp only [Rat.cast_ofNat,Alg.payment]

def connectQ (g : Graph V E) (c : E → ℚ) : ℕ → Finset E → Finset E
  | 0, _ => ∅
  | n+1, A =>
    let F := univ.filter fun e => g.dst e ∉ Alg.partAt g A (g.src e)
    if ne : F.Nonempty then
      let e := Scan.best ne c
      insert e (connectQ g c n (insert e A))
    else ∅

theorem connect_cast (g : Graph V E) (c : E → ℚ) (n : ℕ) (A : Finset E) :
    connectQ g c n A = Alg.connectAt g (vector c) n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => simp only [connectQ,Alg.connectAt,ih,best_eq]

def combineQ (g : Graph V E) (s t : V) (c : E → ℚ) (F J : Finset E) :=
  let B := connectQ g c (Fintype.card V) (F ∪ J)
  let A := layers F J B
  let z := Alg.visit (copies (copies g)) A.card A s
  let n := Fintype.card V
  let m := Fintype.card E
  let spent := (n+1)*(Alg.componentWork n m + m+1) + z.calls*(8*m+1) + z.walk.length+1
  (Alg.unique z.walk (fun v => v ≠ s ∧ v ≠ t),spent)

theorem combine_cast (g : Graph V E) (s t : V) (c : E → ℚ) (F J : Finset E) :
    combineQ g s t c F J = Alg.combineEval g s t (vector c) F J := by
  rw [combineQ,connect_cast];rfl

def preQ (g : Graph V E) (c : E → ℚ) (B H : ℕ) (N M : Finset (Finset V)) :=
  let n := Fintype.card V
  let m := Fintype.card E
  let pre := 2*n*n*(1+childWork n m H) + m*(m+1) + m*m*(N.card+1)*(m+1) + n*n*(M.card+1)
  Alg.dataWidth n m B H + pre + (levels c).card * Alg.levelWork n m

theorem pre_cast (g : Graph V E) (c : E → ℚ) (B H : ℕ) (N M : Finset (Finset V)) :
    preQ g c B H N M = Alg.preEval g (vector c) B H N M := by
  simp only [preQ,Alg.preEval,← levels_eq,card_image_of_injective _ coe_inj]

end PathTSP.Exact
