import PathTSP.Parameters
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


/-- One feasibility test. The original constraint collection is supplied by
a local generator. Only the additional rows are materialized. -/
structure Ticket (I : Type) where
  bits : ℕ
  rows : Finset (Row I)

def fire (o : Probe R) (j : Ticket I) := askFeas (o.add j.rows) j.bits

theorem first_test (o : Probe R) (B : ℕ) : fire o ⟨B,∅⟩ = askFeas o B := by
  have k : query (o.add ∅) B = query o B := by
    funext x
    simp only [query,Probe.add,union_empty]
  unfold fire askFeas
  rw [k]

def testAt (B : ℕ) (U : Finset (Row I)) (w : I → ℤ) (i : ℕ) : Ticket I :=
  ⟨queryBits (Fintype.card I) B, insert (over B w i (factor (vertexBits (Fintype.card I) B))) U⟩

variable {o : Probe R} {w : I → ℤ} {k i : ℕ}

def GoodTicket (R : Finset (Row I)) (B : ℕ) (j : Ticket I) :=
  j.bits ≤ queryBits (Fintype.card I) B ∧ j.rows.card ≤ Fintype.card I+1 ∧
  Bounds (R ∪ j.rows) j.bits

theorem test_ok (h : Stage R U B) (c : U.card ≤ Fintype.card I) (f : Fits w B)
    (m : i ≤ bound (digits (Fintype.card I) B) (vertexBits (Fintype.card I) B)) :
    GoodTicket R B (testAt B U w i) := by
  let a := vertexBits (Fintype.card I) B
  have z := over_fits f (index_size _ _ m)
    (by simp [factor] : (factor a:ℝ) ≤ 2^precisionBits a)
  exact ⟨le_rfl,(card_insert_le ..).trans (Nat.add_le_add_right c 1),
    (h.original.mono (Nat.le_add_right ..)).join
      (h.extraRows.append (z.up (Nat.le_add_left ..)))⟩

def bisections (n B : ℕ) := stages (digits n B) (vertexBits n B)

def trialRun (o : Probe R) (B : ℕ) (U : Finset (Row I)) (w : I → ℤ) :
    ℕ → ℕ → ℕ × List (Ticket I)
  | 0, start => (start,[])
  | k+1, start =>
    let mid := start + 2^k
    let j := testAt B U w mid
    let t := trialRun o B U w k (if (fire o j).1 then start else mid)
    (t.1,j :: t.2)

theorem trialRun_ok (o : Probe R) (h : Stage R U B) (c : U.card ≤ Fintype.card I)
    (f : Fits w B) (m : i + 2^k ≤ bound (digits (Fintype.card I) B) (vertexBits (Fintype.card I) B)) :
    let t := trialRun o B U w k i
    t.1 = bisect (pinTest o B U w) k i ∧ t.2.length = k ∧ ∀ j ∈ t.2, GoodTicket R B j := by
  induction k generalizing i with
  | zero => simp [trialRun,bisect]
  | succ k ih =>
    rw [pow_succ] at m
    have inc : i + 2^k ≤ bound (digits (Fintype.card I) B) (vertexBits (Fintype.card I) B) := by omega
    let z := if pinTest o B U w (i+2^k) then i else i + 2^k
    have t := ih (i:=z) (by unfold z;split <;> omega)
    have val : bisect (pinTest o B U w) (k+1) i = bisect (pinTest o B U w) k z := by
      unfold z;rw [bisect];split <;> rfl
    rw [trialRun,val]
    exact ⟨t.1,congrArg Nat.succ t.2.1,fun j a => (List.mem_cons.mp a).elim
      (fun e => e.symm ▸ test_ok h c f inc) (t.2.2 _)⟩

def selectRun (o : Probe R) (B : ℕ) (U : Finset (Row I)) (w : I → ℤ) :=
  let n := Fintype.card I
  let d := factor (vertexBits n B)
  let t := trialRun o B U w (bisections n B) d
  (recover (bisections n B) (t.1/(d:ℝ)) (((t.1:ℝ)+1)/d), t.2)

theorem select_ok (o : Probe R) (h : Stage R U B) (c : U.card ≤ Fintype.card I) (f : Fits w B) :
    let t := selectRun o B U w
    t.1 = selectRat o B U w ∧ t.2.length = bisections (Fintype.card I) B ∧
      ∀ j ∈ t.2, GoodTicket R B j := by
  obtain ⟨e,a⟩ := trialRun_ok o h c f (i:=factor (vertexBits (Fintype.card I) B))
    (k:=bisections (Fintype.card I) B) le_rfl
  refine ⟨?_,a⟩
  dsimp only [selectRun]
  rw [e];rfl

end PathTSP.LP
