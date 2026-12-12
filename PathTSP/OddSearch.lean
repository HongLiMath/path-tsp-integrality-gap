import PathTSP.MinShore
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Opt
open DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


variable {Q Z : Finset V} {C H : Finset E}

variable {a b : V} {I : Finset (V × V)} {N : Finset (Finset V)}

structure MinCut (g : Graph V E) (x : E → ℝ) where
  val : Finset (V × V) → V → V → Finset V
  ok : ∀ I a b, (∃ S, Shore I a b S) → Light g x I a b (val I a b)

structure Reply (V : Type) where
  sets : Finset (Finset V)
  calls : ℕ

def emptyReply (V : Type) : Reply V := ⟨∅,0⟩
def prepend (A : Finset V) (i : Reply V) : Reply V := ⟨insert A i.sets,i.calls+1⟩
def combine (i j : Reply V) : Reply V := ⟨i.sets ∪ j.sets,i.calls+j.calls+1⟩

variable (o : MinCut g x)

def search : ℕ → Finset (V × V) → Finset V → Reply V
  | 0, _, _ => emptyReply V
  | k+1, I, Q =>
    if h : Q.Nonempty then
      let a := Scan.label h
      if z : (Q.erase a).Nonempty then
        let b := Scan.label z
        let A := o.val I a b
        if OddSet Q A then
          prepend A (search k (insert (a,b) I) (dropPair Q a b))
        else
          combine (search k (freeze I A) (Q ∩ A))
            (search k (freeze I (univ \ A)) (Q ∩ (univ \ A)))
      else emptyReply V
    else emptyReply V

structure Good (g : Graph V E) (x : E → ℝ) (I : Finset (V × V)) (Q : Finset V)
    (m : Reply V) : Prop where
  ok : Finder g x I Q m.sets
  size : m.sets.card ≤ m.calls
  time : m.calls + 1 ≤ max 1 Q.card

theorem good_empty (g : Graph V E) (x : E → ℝ) (I : Finset (V × V)) :
    Good g x I ∅ (emptyReply V) := by
  refine ⟨⟨by simp [emptyReply],?_⟩,by simp [emptyReply],by simp [emptyReply]⟩
  intro S _ odd
  simp [OddSet] at odd

theorem Good.one (h : Light g x I a b A) (ha : a ∈ Q) (hb : b ∈ Q.erase a)
    (odd : OddSet Q A) {i : Reply V} (f : Good g x (insert (a,b) I) (dropPair Q a b) i) :
    Good g x I Q (prepend A i) := by
  refine ⟨Finder.contract h ha hb odd f.ok,
    (card_insert_le ..).trans (Nat.add_le_add_right f.size _),?_⟩
  simp only [prepend]
  have := f.time
  have := pair_len ha hb
  omega

theorem Good.two (h : Light g x I a b A) (nn : ∀ e, 0 ≤ x e)
    (even : Q.card % 2 = 0) (left : (Q ∩ A).card % 2 = 0)
    (right : (Q ∩ (univ \ A)).card % 2 = 0)
    (lpos : 0 < (Q ∩ A).card) (rpos : 0 < (Q ∩ (univ \ A)).card)
    {i j : Reply V} (l : Good g x (freeze I A) (Q ∩ A) i)
    (r : Good g x (freeze I (univ \ A)) (Q ∩ (univ \ A)) j) :
    Good g x I Q (combine i j) := by
  refine ⟨Finder.split h nn even left right l.ok r.ok,
    (card_union_le ..).trans ((Nat.add_le_add l.size r.size).trans (Nat.le_succ _)),?_⟩
  simp only [combine]
  have := l.time
  have := r.time
  have := split_count Q A
  omega

theorem search_good (nn : ∀ e, 0 ≤ x e) {k : ℕ} (free : Free I Q)
    (even : Q.card % 2 = 0) (len : Q.card ≤ k) : Good g x I Q (search o k I Q) := by
  induction k generalizing Q I with
  | zero =>
    have eq := card_eq_zero.mp (Nat.eq_zero_of_le_zero len)
    rw [eq,search]
    exact good_empty ..
  | succ k ih =>
    by_cases e : Q.Nonempty
    · let a := Scan.label e
      have ha : a ∈ Q := Scan.label_mem e
      have m := card_erase_add_one ha
      have z : (Q.erase a).Nonempty := card_pos.mp (by omega)
      let b := Scan.label z
      have hb : b ∈ Q.erase a := Scan.label_mem z
      let A := o.val I a b
      have h : Light g x I a b A :=
        o.ok I a b ⟨{a},free _ ha,mem_singleton_self _,by simp [(mem_erase.mp hb).1]⟩
      rw [search,dif_pos e]
      simp only [show Scan.label e = a from rfl,dif_pos z]
      by_cases q : OddSet Q A
      · have := pair_len ha hb
        rw [if_pos q]
        exact Good.one h ha hb q (ih (free.pair a b) (by omega) (by omega))
      · rw [if_neg q]
        have l : 0 < (Q ∩ A).card :=
          card_pos.mpr ⟨a,mem_inter.mpr ⟨ha,h.valid.left⟩⟩
        have r : 0 < (Q ∩ (univ \ A)).card :=
          card_pos.mpr ⟨b,mem_inter.mpr ⟨(mem_erase.mp hb).2,by simp [h.valid.right]⟩⟩
        have := split_count Q A
        unfold OddSet at q
        exact Good.two h nn even (by omega) (by omega) l r
          (ih (free.ice A) (by omega) (by omega))
          (ih (free.ice (univ \ A)) (by omega) (by omega))
    · rw [search,dif_neg e,not_nonempty_iff_eq_empty.mp e]
      exact good_empty ..

def oddCuts (Q : Finset V) : Reply V :=
  if Q.card % 2 = 0 then search o (Fintype.card V) ∅ Q else ⟨{univ},0⟩

theorem oddCuts_ok (nn : ∀ e, 0 ≤ x e) (Q : Finset V) :
    let r := oddCuts o Q
    r.calls ≤ Fintype.card V ∧ r.sets.card ≤ Fintype.card V + 1 ∧
    (∀ S ∈ r.sets, OddSet Q S) ∧
    ∀ S, OddSet Q S → ∃ U ∈ r.sets, cap g x U ≤ cap g x S := by
  have l := card_le_univ Q
  dsimp only [oddCuts]
  split
  · rename_i h
    have f := search_good o nn (I := ∅) (by simp [Free,Tied]) h l
    have := f.time
    have := f.size
    exact ⟨by omega,by omega,fun S s => (f.ok.valid S s).2,
      fun S => f.ok.covers S (by simp [Tied])⟩
  · rename_i h
    refine ⟨by simp,by simp,?_,?_⟩
    · intro S s
      rw [mem_singleton.mp s,OddSet,inter_univ];omega
    · intro S _
      refine ⟨univ,mem_singleton_self _,?_⟩
      rw [cap,show cut g univ = ∅ from by ext;simp]
      simpa [mass] using mass_nonneg nn (cut g S)

end PathTSP.Opt
