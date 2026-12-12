import PathTSP.QProgram
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B D L k : ℕ}


variable {R : Finset (LP.Row I)} {o : Probe R} {Z : (I → ℝ) → Prop}
  {j : Ticket I} {m : State I} {f : Gen I} {g : Generator I}
  {w : I → ℤ} {r : Option (I → ℝ)} {C : ℕ}

def history (f : Gen I) (C : ℕ) (j : Ticket I) :
    ℕ → ℕ → State I → List (ℕ × State I)
  | 0, _, _ => []
  | t+1, k, m =>
    (k,m) :: match (iter f C j k m).1 with
    | .plane q d => history f C j t (k+1) (update j.bits k m q d)
    | _ => []

def logQ (f : Gen I) (C : ℕ) (j : Ticket I) :=
  history f C j (iterations (Fintype.card I) j.bits) 0 (init I)

def lift (p : ℕ × State I) := (p.1,castState p.2)

theorem history_eq (e : ∀ q, f q = g (vector q)) (a : Agrees o D g) (b : GoodTicket R D j)
    (u : Reached (o.add j.rows) j.bits k (castState m)) {t : ℕ}
    (l : t+k ≤ iterations (Fintype.card I) j.bits) (C : ℕ) :
    (history f C j t k m).map lift = track (o.add j.rows) j.bits t k (castState m) := by
  induction t generalizing k m with
  | zero => rfl
  | succ t ih =>
    have z := congrArg Prod.fst ((round_eq a b k u C).symm.trans (iter_eq e C j k m))
    dsimp only at z
    rw [history,track,List.map_cons,z]
    cases y : (iter f C j k m).1 with
    | yes | no => rfl
    | plane q d =>
      rw [y,view] at z
      have r : castState (update j.bits k m q d) =
          move j.bits k (castState m) (vector q) d :=
        (update_eq ..).trans (next_eq (u.sized b.2.2).1.proper ..)
      have t' := ih (m:=update j.bits k m q d) (k:=k+1)
        (by rw [r];exact u.next (by omega) z) (by omega)
      rw [r] at t'
      simp only [view,t',lift]

theorem log_eq (e : ∀ q, f q = g (vector q)) (a : Agrees o D g) (b : GoodTicket R D j) (C : ℕ) :
    (logQ f C j).map lift = tour o j := by
  rw [logQ,history_eq e a b (by rw [init_eq];exact .initial) (by simp),init_eq];rfl

theorem log_charge (f : Gen I) (C : ℕ) (j : Ticket I) (t k : ℕ) (m : State I) :
    (run f C j t k m).2 =
      ((history f C j t k m).map (fun z => (iter f C j z.1 z.2).2)).sum := by
  induction t generalizing k m with
  | zero => rfl
  | succ t ih =>
    rw [run,history]
    dsimp only
    cases y : (iter f C j k m).1 <;> simp [ih]

theorem log_count (e : ∀ q, f q = g (vector q)) (a : Agrees o D g) (u : Run o D L Z w r)
    (C : ℕ) :
    ((record o D w).2.map fun j => (logQ f C j).length).sum ≤ callsBound (Fintype.card I) D := by
  refine le_trans (le_of_eq ?_) u.probes
  rw [queries]
  congr 1
  apply List.map_congr_left
  intro h v
  rw [← List.length_map (f:=lift),log_eq e a (u.individual _ v).1,(tour_count o h).1]

theorem actual_state (e : ∀ q, f q = g (vector q)) (a : Agrees o D g) (u : Run o D L Z w r)
    (v : j ∈ (record o D w).2) (z : (k,m) ∈ logQ f C j) :
    Reached (o.add j.rows) j.bits k (castState m) ∧ Frame o D L Z j k (castState m) ∧
    (∀ i l, fit (solveLevels (Fintype.card I) D) (m.p i l)) ∧
    (∀ i, fit (solveLevels (Fintype.card I) D) (m.r i)) ∧
    ∀ q : I → ℚ, inputOK (solveLevels (Fintype.card I) D) (vector q) →
      ∀ l : List I, l.Nodup → ∀ y ∈ array m.p q l, fit (tableBits (Fintype.card I) D) y.2 := by
  obtain ⟨b,p⟩ := u.individual _ v
  have j' := List.mem_map_of_mem (f:=lift) z
  rw [log_eq e a b] at j'
  have t : Reached (o.add j.rows) j.bits k (castState m) := (tour_count o j).2 _ j'
  have h := p _ _ t
  exact ⟨t,h,fun i l => fit_of_size (h.state.1 i l),fun i => fit_of_size (h.state.2 i),
    fun q q' l n => array_fit m.p q l n (t.sized b.2.2).1.proper h.state.1 q'⟩

end PathTSP.Exact
