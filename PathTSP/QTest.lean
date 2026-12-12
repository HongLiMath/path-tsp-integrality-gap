import PathTSP.QShape
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B D L k : ℕ}


inductive Action (I : Type) where
  | yes
  | no
  | plane (q : I → ℚ) (d : ℚ)

def view : Action I → Response I
  | .yes => .yes
  | .no => .no
  | .plane q d => .plane (vector q) d

def toPlane (t : ℕ) (r : LP.Row I) : Action I :=
  if ∀ i, r.a i = 0 then .no
  else .plane (fun i => r.a i) (r.b + 1/2^t)

theorem toPlane_eq (t : ℕ) (r : LP.Row I) :
    view (toPlane t r) = respond t r := by
  have e : (∀ i, r.a i = 0) ↔ r.normal = 0 := by simp [funext_iff,LP.Row.normal]
  rw [toPlane,respond,if_congr e rfl rfl]
  split
  · rfl
  simp [view,vector,LP.Row.normal,radius,funext_iff]

def answer (B : ℕ) (x : I → ℚ) (U : Finset (LP.Row I)) : Action I :=
  let t := tolerance (Fintype.card I) B
  if h : (violated (border I) x t).Nonempty then toPlane t (selectRow h)
  else if k : (violated U (clamp x) (precision (Fintype.card I) B)).Nonempty then
    toPlane t (selectRow k)
  else .yes

theorem answer_eq (B : ℕ) (x : I → ℚ) (U : Finset (LP.Row I)) :
    view (answer B x U) = answerAt B (vector x) U := by
  simp only [answer,answerAt,violated_eq,clamp_eq]
  split
  · exact toPlane_eq .. 
  split
  · exact toPlane_eq ..
  rfl

abbrev Gen (I : Type) := (I → ℚ) → Finset (LP.Row I)

def iter (f : Gen I) (C : ℕ) (j : Ticket I) (k : ℕ) (m : State I) :=
  let n := Fintype.card I
  let y := linear m m.r
  let A := f (clamp y) ∪ j.rows
  let fee := stepWork n + (2 * height n j.bits k + 1) + (n+1)*(border I ∪ A).card + C
  (answer j.bits y A,fee)

def run (f : Gen I) (C : ℕ) (j : Ticket I) : ℕ → ℕ → State I → Bool × ℕ
  | 0, _, _ => (false,0)
  | t+1, k, m =>
    let a := iter f C j k m
    match a.1 with
    | .yes => (true,a.2)
    | .no => (false,a.2)
    | .plane q d =>
      let b := run f C j t (k+1) (update j.bits k m q d)
      (b.1, a.2+b.2)

variable {f : Gen I} {g : Generator I}

theorem iter_eq (e : ∀ q, f q = g (vector q)) (C : ℕ) (j : Ticket I) (k : ℕ) (m : State I) :
    roundStep g C j k (castState m) = (view (iter f C j k m).1,(iter f C j k m).2) := by
  simp only [roundStep,iter,answer_eq,e,clamp_eq,linear_eq]
  rfl

theorem run_eq (e : ∀ q, f q = g (vector q)) (C : ℕ) (j : Ticket I) (t k : ℕ) (m : State I) :
    run f C j t k m = cutLoop g C j t k (castState m) := by
  induction t generalizing k m with
  | zero => rfl
  | succ t ih =>
    simp only [run,cutLoop,iter_eq e]
    cases a : (iter f C j k m).1 with
    | yes | no => rfl
    | plane q d => simp only [view,ih,update_eq]

def decideRows (f : Gen I) (C : ℕ) (j : Ticket I) :=
  let z := run f C j (iterations (Fintype.card I) j.bits) 0 (init I)
  (z.1,Fintype.card I+1+z.2)

theorem test_eq (e : ∀ q, f q = g (vector q)) (C : ℕ) (j : Ticket I) :
    decideRows f C j = LP.test g C j := by
  rw [decideRows,run_eq e,init_eq];rfl

end PathTSP.Exact
