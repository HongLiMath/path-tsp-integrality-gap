import PathTSP.Execute
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {o : Probe R} {f : Generator I} {D L C k i : ℕ} {w : I → ℤ} {l : List I}

def fee (o : Probe R) (C : ℕ) (l : List (Ticket I)) :=
  (Fintype.card I+1) * l.length + (l.map (chargeTest o C)).sum

theorem fee_append (o : Probe R) (C : ℕ) (u v : List (Ticket I)) :
    fee o C (u++v) = fee o C u + fee o C v := by
  simp only [fee,List.length_append,List.map_append,List.sum_append,mul_add];omega
theorem fee_cons (o : Probe R) (C : ℕ) (j : Ticket I) (l : List (Ticket I)) :
    fee o C (j::l) = Fintype.card I+1+chargeTest o C j+fee o C l := by
  simp only [fee,List.length_cons,List.map_cons,List.sum_cons,mul_add,mul_one];omega

def bisectEval (f : Generator I) (D C : ℕ) (U : Finset (Row I)) (w : I → ℤ) : ℕ → ℕ → ℕ × ℕ
  | 0, start => (start,0)
  | k+1, start =>
    let mid := start + 2^k
    let a := test f C (testAt D U w mid)
    let r := bisectEval f D C U w k (if a.1 then start else mid)
    (r.1, a.2 + r.2)

theorem bisect_eval (a : Agrees o D f) (C : ℕ)
    (h : ∀ j ∈ (trialRun o D U w k i).2, GoodTicket R D j) :
    bisectEval f D C U w k i =
      ((trialRun o D U w k i).1,fee o C (trialRun o D U w k i).2) := by
  induction k generalizing i with
  | zero => simp [bisectEval,trialRun,fee]
  | succ k ih =>
    simp only [trialRun] at h
    have e := test_eq a (h _ (List.mem_cons_self ..)) C
    have t := ih (fun j m => h j (List.mem_cons_of_mem _ m))
    simp only [bisectEval,e,t,trialRun,fee_cons]

def selectEval (f : Generator I) (D C : ℕ) (U : Finset (Row I)) (w : I → ℤ) :=
  let n := Fintype.card I
  let d := factor (vertexBits n D)
  let t := bisectEval f D C U w (bisections n D) d
  (recover (bisections n D) (t.1/(d:ℝ)) (((t.1:ℝ)+1)/d), t.2)

theorem select_eval (a : Agrees o D f) (C : ℕ)
    (h : ∀ j ∈ (selectRun o D U w).2, GoodTicket R D j) :
    selectEval f D C U w = ((selectRun o D U w).1,fee o C (selectRun o D U w).2) := by
  dsimp only [selectRun] at h
  rw [selectEval,bisect_eval a C h];rfl

def fillEval (f : Generator I) (D C : ℕ) : List I → Finset (Row I) → (I → ℝ) × ℕ
  | [], _ => (0,0)
  | i :: l, U =>
    let w := coordinate i
    let z := selectEval f D C U w
    let t := fillEval f D C l (pinned D U w z.1)
    (Function.update t.1 i (scalar (Fintype.card I) D z.1),z.2 + t.2)

theorem fill_eval (a : Agrees o D f) (C : ℕ)
    (h : ∀ j ∈ (fillRun o D l U).2, GoodTicket R D j) :
    fillEval f D C l U = ((fillRun o D l U).1,fee o C (fillRun o D l U).2) := by
  induction l generalizing U with
  | nil => simp [fillEval,fillRun,fee]
  | cons i l ih =>
    simp only [fillRun] at h
    have z := select_eval a C (U:=U) (w:=coordinate i)
      (fun j m => h j (List.mem_append.mpr (Or.inl m)))
    have t := ih (U:=pinned D U (coordinate i) (selectRun o D U (coordinate i)).1)
      (fun j m => h j (List.mem_append.mpr (Or.inr m)))
    simp only [fillEval,fillRun,z,t,fee_append]

def launch (f : Generator I) (D C : ℕ) (w : I → ℤ) :=
  let a := test f C ⟨D,∅⟩
  if a.1 then
    let z := selectEval f D C ∅ w
    let t := fillEval f D C univ.toList (pinned D ∅ w z.1)
    (some t.1,a.2+(z.2+t.2))
  else (none,a.2)

theorem launch_ok (a : Agrees o D f) (C : ℕ)
    (h : ∀ j ∈ (record o D w).2, GoodTicket R D j) :
    launch f D C w = ((record o D w).1,fee o C (record o D w).2) := by
  let j : Ticket I := ⟨D,∅⟩
  have m : j ∈ (record o D w).2 := by dsimp only [record];split <;> exact List.mem_cons_self ..
  have e := test_eq a (h _ m) C
  dsimp only [record] at h
  dsimp only [record,launch]
  unfold j at e
  rw [e]
  split at h
  · rename_i k
    have z := select_eval a C (U:=∅) (w:=w) (fun r g =>
      h r (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl g))))
    have t := fill_eval a C (l:=univ.toList) (U:=pinned D ∅ w (selectRun o D ∅ w).1)
      (fun r g => h r (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr g))))
    simp only [k,if_true,z,t,fee_append,fee_cons]
  · rename_i k
    simp [k,fee_cons,show fee o C [] = 0 by simp [fee]]

/-- Only local rows and the objective are supplied as data. -/
def numeric (f : Generator I) (H B L C : ℕ) (c : I → ℝ) :=
  let n := Fintype.card I
  let D := inputSize n H B
  let z := launch f D C (encode c (denominators c))
  (z.1,storeSize n D L + recoveryWork n D + z.2)

theorem numeric_eq {r : Option (I → ℝ)} {Y : (I → ℝ) → Prop} {time : ℕ}
    (p : Account o H B L C time c r Y) (a : Agrees o (inputSize (Fintype.card I) H B) f) :
    numeric f H B L C c = (r,billed o (inputSize (Fintype.card I) H B) L C
      (encode c (denominators c))) := by
  have k := (p.2.1 _ p.1.denoms).1
  have e := launch_ok a C (w:=encode c (denominators c)) (fun j m => (k.individual j m).1)
  simp only [numeric,e,k.result,billed,fee,add_assoc]

def orderEval (B : ℕ) (M : Finset (I × I)) (A C : Finset I) (c : I → ℝ) :=
  numeric (fun _ => orderRows M A C) 0 B (explicitLimit (Fintype.card I)) 0 c

theorem order_eval (h : inputOK B c) (M : Finset (I × I)) (A C : Finset I) :
    let z := orderEval B M A C c
    z.1 = (closure I).run M A C c ∧ z.2 ≤ orderWork (Fintype.card I) B := by
  have p := Certified.account (ordinary_run h M A C) 0 (Y:=fun _ => True) (fun _ _ => trivial)
  have m := numeric_eq p (f:=fun _ => orderRows M A C) (fun _ _ _ => rfl)
  rw [orderEval,m]
  exact ⟨rfl,(p.2.1 _ h.denoms).2.1⟩

end PathTSP.LP
