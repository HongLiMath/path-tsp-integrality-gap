import PathTSP.Ledger
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {o : Probe R} {w : I → ℤ}

def fillRun (o : Probe R) (B : ℕ) : List I → Finset (Row I) → (I → ℝ) × List (Ticket I)
  | [], _ => (0,[])
  | i :: l, U =>
    let w := coordinate i
    let z := selectRun o B U w
    let t := fillRun o B l (pinned B U w z.1)
    (Function.update t.1 i (scalar (Fintype.card I) B z.1),z.2 ++ t.2)

theorem fillRun_ok (o : Probe R) (h : Stage R U B) (l : List I)
    (c : U.card + l.length ≤ Fintype.card I + 1) :
    let t := fillRun o B l U
    t.1 = fill o B l U ∧ t.2.length = l.length * bisections (Fintype.card I) B ∧
      ∀ j ∈ t.2, GoodTicket R B j := by
  induction l generalizing U with
  | nil => simp [fillRun,fill]
  | cons i l ih =>
    simp only [List.length_cons] at c
    have f := coordinate_fit i B
    have z := select_ok o h (by omega) f
    have u := (pin_face o h f).1
    have y := ih u (by
      unfold pinned
      have k := card_insert_le (over B (coordinate i) (selectRat o B U (coordinate i)).1
        (selectRat o B U (coordinate i)).2) U
      omega)
    simp only [fillRun,fill,z.1,y.1,List.length_append,z.2.1,y.2.1,List.length_cons]
    exact ⟨trivial,by rw [add_mul,one_mul,add_comm],fun j m =>
      (List.mem_append.mp m).elim (z.2.2 _) (y.2.2 _)⟩

def tickets (n B : ℕ) := 1 + (n+1) * bisections n B

def record (o : Probe R) (B : ℕ) (w : I → ℤ) :=
  let j : Ticket I := ⟨B,∅⟩
  if (fire o j).1 then
    let z := selectRun o B ∅ w
    let t := fillRun o B univ.toList (pinned B ∅ w z.1)
    (some t.1,j :: (z.2 ++ t.2))
  else (none,[j])

theorem record_ok (o : Probe R) (h : Bounds R B) (f : Fits w B) :
    let t := record o B w
    t.1 = optimize o B w ∧ t.2.length ≤ tickets (Fintype.card I) B ∧
    ∀ j ∈ t.2, GoodTicket R B j := by
  have first : GoodTicket R B ⟨B,∅⟩ :=
    ⟨Nat.le_add_right ..,by simp,by simpa⟩
  simp only [record,first_test,optimize]
  split
  · rename_i k
    have m := Stage.start h ((ask_ok o h).1.mp k)
    have z := select_ok o m (by simp) f
    have u := (pin_face o m f).1
    have a := fillRun_ok o u univ.toList (by simp [pinned,add_comm])
    simp only [z.1,a.1,List.length_cons,List.length_append,z.2.1,a.2.1,
      length_toList,card_univ]
    refine ⟨trivial,by rw [tickets,add_mul,one_mul];omega,?_⟩
    intro j l
    rcases List.mem_cons.mp l with rfl|l
    · exact first
    exact (List.mem_append.mp l).elim (z.2.2 _) (a.2.2 _)
  · exact ⟨rfl,Nat.le_add_right ..,fun j l => (List.mem_singleton.mp l).symm ▸ first⟩

def queries (o : Probe R) (l : List (Ticket I)) :=
  (l.map (fun j => (fire o j).2)).sum

theorem query_time (o : Probe R) {l : List (Ticket I)} (k : ∀ j ∈ l, GoodTicket R B j) :
    queries o l ≤ l.length * iterations (Fintype.card I) (queryBits (Fintype.card I) B) := by
  induction l with
  | nil => simp [queries]
  | cons a l ih =>
    have p := k _ (List.mem_cons_self ..)
    have t := (ask_ok (o.add a.rows) p.2.2).2.trans (poly_iterations.mono le_rfl p.1)
    rw [List.length_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add t (ih fun j h => k j (List.mem_cons_of_mem _ h))

theorem poly_bisections : Poly₂ bisections :=
  fun a b => (poly_stages (poly_digits a b) (poly_vertexBits a b))

theorem poly_tickets : Poly₂ tickets :=
  fun a b => (Poly.add (Poly.num 1) (Poly.mul (Poly.add a (Poly.num 1)) (poly_bisections a b)))

def callsBound (n B : ℕ) := tickets n B * iterations n (queryBits n B)
theorem poly_callsBound : Poly₂ callsBound :=
  fun a b => (Poly.mul (poly_tickets a b) (poly_iterations a (poly_queryBits a b)))

end PathTSP.LP
