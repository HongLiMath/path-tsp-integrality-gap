import PathTSP.Encoding
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


/-- A generator here has no input R and no soundness proof. -/
abbrev Generator (I : Type) := (I → ℝ) → Finset (Row I)
variable {o : Probe R} {f : Generator I} {D L C k t : ℕ}
    {m : Shape I} {j : Ticket I} {w : I → ℤ}
def Agrees (o : Probe R) (D : ℕ) (f : Generator I) :=
  ∀ x, Box x → inputOK (peak (Fintype.card I) D) x → f x = o.localRows x

def gauss (m : Shape I) (q : I → ℝ) := systems m.P q univ.toList none
def nextShape (B k : ℕ) (m : Shape I) (q : I → ℝ) (d : ℝ) :=
  m.update q d (scale (height (Fintype.card I) B k) (q ⬝ᵥ gauss m q))

def answerAt (B : ℕ) (x : I → ℝ) (U : Finset (Row I)) : Response I :=
  let t := tolerance (Fintype.card I) B
  if h : (fails (border I) x t).Nonempty then respond t (selectRow h)
  else if k : (fails U (clip x) (precision (Fintype.card I) B)).Nonempty then
    respond t (selectRow k)
  else .yes

def roundStep (f : Generator I) (C : ℕ) (j : Ticket I) (k : ℕ) (m : Shape I) :=
  let n := Fintype.card I
  let y := gauss m m.r
  let A := f (clip y) ∪ j.rows
  let fee := stepWork n + (2 * height n j.bits k + 1) + (n+1)*(border I ∪ A).card + C
  (answerAt j.bits y A,fee)

def cutLoop (f : Generator I) (C : ℕ) (j : Ticket I) : ℕ → ℕ → Shape I → Bool × ℕ
  | 0, _, _ => (false,0)
  | t+1, k, m =>
    let a := roundStep f C j k m
    match a.1 with
    | .yes => (true,a.2)
    | .no => (false,a.2)
    | .plane q d =>
      let b := cutLoop f C j t (k+1) (nextShape j.bits k m q d)
      (b.1, a.2+b.2)

theorem next_eq (h : Proper m.P) (B k : ℕ) (q : I → ℝ) (d : ℝ) :
    nextShape B k m q d = move B k m q d := by
  unfold move axis beta nextShape gauss
  rw [solve_eq h q]

theorem round_eq (a : Agrees o D f) (b : GoodTicket R D j)
    (k : ℕ) (e : Reached (o.add j.rows) j.bits k m) (C : ℕ) :
    roundStep f C j k m = (query (o.add j.rows) j.bits m.center,cutWork o j C (k,m)) := by
  have y : gauss m m.r = m.center := (solve_eq (e.sized b.2.2).1.proper _).symm
  have z := a _ (clip_box m.center) (fun i => (e.clip b.2.2 i).mono
    (poly_querySize.mono le_rfl b.1))
  dsimp only [roundStep]
  rw [y,z];rfl

theorem loop_eq (a : Agrees o D f) (b : GoodTicket R D j)
    (e : Reached (o.add j.rows) j.bits k m)
    (l : t+k ≤ iterations (Fintype.card I) j.bits) (C : ℕ) :
    cutLoop f C j t k m =
      ((runCuts (query (o.add j.rows) j.bits) j.bits t k m).1,
       ((track (o.add j.rows) j.bits t k m).map (cutWork o j C)).sum) := by
  induction t generalizing k m with
  | zero => rfl
  | succ t ih =>
    rw [cutLoop,round_eq a b k e,runCuts,track]
    cases z : query (o.add j.rows) j.bits m.center with
    | yes | no => simp
    | plane q d =>
      have y := ih (.next e (by omega) z) (by omega)
      simp only [next_eq (e.sized b.2.2).1.proper,y,List.map_cons,List.sum_cons]

def test (f : Generator I) (C : ℕ) (j : Ticket I) :=
  let z := cutLoop f C j (iterations (Fintype.card I) j.bits) 0 (Shape.start I)
  (z.1,Fintype.card I+1+z.2)

theorem test_eq (a : Agrees o D f) (b : GoodTicket R D j) (C : ℕ) :
    test f C j = ((fire o j).1,Fintype.card I+1+chargeTest o C j) := by
  rw [test,loop_eq a b .initial (by simp)];rfl

end PathTSP.LP
