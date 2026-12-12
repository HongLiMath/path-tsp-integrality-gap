import PathTSP.Ties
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

structure Shore (I : Finset (V × V)) (a b : V) (S : Finset V) : Prop where
  tied : Tied I S
  left : a ∈ S
  right : b ∉ S

def Light (g : Graph V E) (x : E → ℝ) (I : Finset (V × V)) (a b : V) (A : Finset V) :=
  Minimum (Shore I a b) (cap g x) A

theorem cap_comp (g : Graph V E) (x : E → ℝ) (A : Finset V) :
    cap g x (univ \ A) = cap g x A := by rw [cap,cut_complement];rfl

theorem Shore.comp (h : Shore I a b A) : Shore I b a (univ \ A) :=
  ⟨h.tied.comp,by simp [h.right],by simp [h.left]⟩

theorem Light.comp (h : Light g x I a b A) : Light g x I b a (univ \ A) := by
  refine ⟨h.valid.comp,fun S s => ?_⟩
  rw [cap_comp]
  exact (h.le _ s.comp).trans_eq (cap_comp ..)

theorem Light.separate (h : Light g x I a b A) (k : Tied I S) (i : separates a b S) :
    cap g x A ≤ cap g x S := by
  by_cases z : a ∈ S
  · exact h.le S ⟨k,z,fun j => i (iff_of_true z j)⟩
  have m : b ∈ S := of_not_not (fun n => i (iff_of_false z n))
  exact (h.le _ (Shore.comp ⟨k,m,z⟩)).trans_eq (cap_comp ..)

structure Finder (g : Graph V E) (x : E → ℝ) (I : Finset (V × V)) (Q : Finset V)
    (N : Finset (Finset V)) : Prop where
  valid : ∀ S ∈ N, Tied I S ∧ OddSet Q S
  covers : ∀ S, Tied I S → OddSet Q S → ∃ U ∈ N, cap g x U ≤ cap g x S

theorem Light.smaller (h : Light g x I a b A) (nn : ∀ e, 0 ≤ x e)
    (k : Tied I S) (bs : b ∉ S) : Tied (freeze I A) (S ∩ A) ∧
      cap g x (S ∩ A) ≤ cap g x S := by
  have u : Shore I a b (S ∪ A) :=
    ⟨k.join h.valid.tied,mem_union_right _ h.valid.left,by simp [bs,h.valid.right]⟩
  exact ⟨(k.meet h.valid.tied).ice inter_subset_right,
    by linarith [h.le _ u,cap_inter g nn S A]⟩

theorem Finder.side (f : Finder g x (freeze I A) (Q ∩ A) N)
    (h : Light g x I a b A) (nn : ∀ e, 0 ≤ x e) (even : (Q ∩ A).card % 2 = 0)
    (k : Tied I S) (odd : OddSet (Q ∩ A) S) :
    ∃ U ∈ N, cap g x U ≤ cap g x S := by
  have aux (Z : Finset V) (t : Tied I Z) (o : OddSet (Q ∩ A) Z) (bZ : b ∉ Z) :
      ∃ U ∈ N, cap g x U ≤ cap g x Z := by
    obtain ⟨ice,val⟩ := h.smaller nn t bZ
    have m : OddSet (Q ∩ A) (Z ∩ A) := by
      unfold OddSet;rw [inter_comm Z A,← inter_assoc,inter_eq_left.mpr inter_subset_right]
      exact o
    obtain ⟨U,v,w⟩ := f.covers _ ice m
    exact ⟨U,v,w.trans val⟩
  by_cases z : b ∈ S
  · simpa only [cap_comp] using aux _ k.comp (odd.comp even) (by simp [z])
  exact aux _ k odd z

theorem Finder.split (h : Light g x I a b A) (nn : ∀ e, 0 ≤ x e)
    (even : Q.card % 2 = 0) (left : (Q ∩ A).card % 2 = 0)
    (right : (Q ∩ (univ \ A)).card % 2 = 0)
    (l : Finder g x (freeze I A) (Q ∩ A) N)
    (r : Finder g x (freeze I (univ \ A)) (Q ∩ (univ \ A)) M) :
    Finder g x I Q (N ∪ M) := by
  constructor
  · intro S s
    rcases mem_union.mp s with i|i
    · obtain ⟨k,o⟩ := l.valid S i
      exact ⟨k.unwrap,o.lift even left k⟩
    · obtain ⟨k,o⟩ := r.valid S i
      exact ⟨k.unwrap,o.lift even right k⟩
  · intro S s odd
    rcases split_odd odd A with i|i
    · obtain ⟨B,b,v⟩ := l.side h nn left s i
      exact ⟨B,mem_union_left _ b,v⟩
    · obtain ⟨B,b,v⟩ := r.side h.comp nn right s i
      exact ⟨B,mem_union_right _ b,v⟩

theorem Finder.contract (h : Light g x I a b A) (ha : a ∈ Q) (hb : b ∈ Q.erase a)
    (odd : OddSet Q A) (f : Finder g x (insert (a,b) I) (dropPair Q a b) N) :
    Finder g x I Q (insert A N) := by
  constructor
  · intro S s
    rcases mem_insert.mp s with rfl|i
    · exact ⟨h.valid.tied,odd⟩
    obtain ⟨k,o⟩ := f.valid S i
    exact ⟨fun j m => k j (mem_insert_of_mem m),
      (pair_odd ha hb (k (a,b) (mem_insert_self ..))).mp o⟩
  · intro S s m
    by_cases t : a ∈ S ↔ b ∈ S
    · have k : Tied (insert (a,b) I) S := by
        intro i hi
        rcases mem_insert.mp hi with rfl|j
        · exact t
        exact s _ j
      obtain ⟨U,u,v⟩ := f.covers _ k ((pair_odd ha hb t).mpr m)
      exact ⟨U,mem_insert_of_mem u,v⟩
    exact ⟨A,mem_insert_self ..,h.separate s t⟩

end PathTSP.Opt
