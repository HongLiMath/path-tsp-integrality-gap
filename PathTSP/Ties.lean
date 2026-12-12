import PathTSP.IntegerHull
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

def Tied (I : Finset (V × V)) (S : Finset V) := ∀ i ∈ I, i.1 ∈ S ↔ i.2 ∈ S
def Free (I : Finset (V × V)) (Q : Finset V) := ∀ v ∈ Q, Tied I {v}
def freeze (I : Finset (V × V)) (A : Finset V) := I ∪ (univ \ A) ×ˢ (univ \ A)
def dropPair (Q : Finset V) (a b : V) := (Q.erase a).erase b
def OddSet (Q S : Finset V) := (Q ∩ S).card % 2 = 1

theorem compl_twice (A : Finset V) : univ \ (univ \ A) = A := by ext;simp

theorem Tied.comp (h : Tied I A) : Tied I (univ \ A) := by
  intro i m
  simp [h i m]

theorem Tied.meet (h : Tied I A) (k : Tied I B) : Tied I (A ∩ B) := by
  intro i m
  simp [h i m,k i m]

theorem Tied.join (h : Tied I A) (k : Tied I B) : Tied I (A ∪ B) := by
  intro i m
  simp [h i m,k i m]

theorem Tied.ice (k : Tied I S) (s : S ⊆ A) : Tied (freeze I A) S := by
  intro i m
  rcases mem_union.mp m with m|m
  · exact k i m
  obtain ⟨x,y⟩ := mem_product.mp m
  exact iff_of_false (fun e => (mem_sdiff.mp x).2 (s e)) (fun e => (mem_sdiff.mp y).2 (s e))

theorem Tied.unwrap (k : Tied (freeze I A) S) : Tied I S :=
  fun i m => k i (mem_union_left _ m)

theorem Free.ice (h : Free I Q) (A : Finset V) : Free (freeze I A) (Q ∩ A) :=
  fun i m => (h i (mem_inter.mp m).1).ice (singleton_subset_iff.mpr (mem_inter.mp m).2)

theorem Free.pair (h : Free I Q) (a b : V) : Free (insert (a,b) I) (dropPair Q a b) := by
  intro v hv i m
  simp only [dropPair,mem_erase] at hv
  rcases mem_insert.mp m with rfl|k
  · simp [Ne.symm hv.1,Ne.symm hv.2.1]
  exact h v hv.2.2 i k

theorem split_count (Q A : Finset V) :
    (Q ∩ A).card + (Q ∩ (univ \ A)).card = Q.card := by
  rw [← card_union_of_disjoint (disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp (mem_inter.mp b).2).2 (mem_inter.mp a).2)]
  have e : Q ∩ A ∪ Q ∩ (univ \ A) = Q := by
    ext;simp only [mem_inter,mem_union,mem_sdiff,mem_univ];tauto
  rw [e]

theorem split_odd (m : OddSet Q S) (A : Finset V) :
    OddSet (Q ∩ A) S ∨ OddSet (Q ∩ (univ \ A)) S := by
  have k := split_count (Q ∩ S) A
  rw [inter_right_comm,inter_right_comm Q S (univ \ A)] at k
  unfold OddSet at *
  omega

theorem OddSet.comp (e : Q.card % 2 = 0) (m : OddSet Q S) : OddSet Q (univ \ S) := by
  have := split_count Q S
  unfold OddSet at *
  omega

theorem OddSet.lift (even : Q.card % 2 = 0) (h : (Q ∩ A).card % 2 = 0)
    (k : Tied (freeze I A) S) (m : OddSet (Q ∩ A) S) : OddSet Q S := by
  have eq : (Q ∩ (univ \ A)) ∩ S = ∅ ∨ (Q ∩ (univ \ A)) ∩ S = Q ∩ (univ \ A) := by
    rcases ((Q ∩ (univ \ A)) ∩ S).eq_empty_or_nonempty with e|⟨v,hv⟩
    · exact Or.inl e
    apply Or.inr
    apply inter_eq_left.mpr
    intro z hz
    obtain ⟨i,j⟩ := mem_inter.mp hv
    exact (k (v,z) (mem_union_right _ (mem_product.mpr
      ⟨(mem_inter.mp i).2,(mem_inter.mp hz).2⟩))).mp j
  have l := split_count (Q ∩ S) A
  have u := split_count Q A
  rw [inter_right_comm,inter_right_comm Q S (univ \ A)] at l
  unfold OddSet at *
  rcases eq with e|e <;> simp only [e,card_empty] at l <;> omega

theorem pair_len (ha : a ∈ Q) (hb : b ∈ Q.erase a) :
    (dropPair Q a b).card + 2 = Q.card := by
  have x := card_erase_add_one ha
  have y := card_erase_add_one hb
  unfold dropPair;omega

theorem pair_odd (ha : a ∈ Q) (hb : b ∈ Q.erase a) (same : a ∈ S ↔ b ∈ S) :
    OddSet (dropPair Q a b) S ↔ OddSet Q S := by
  have eq : Q = insert a (insert b (dropPair Q a b)) := by
    unfold dropPair;rw [insert_erase hb,insert_erase ha]
  unfold OddSet
  conv => rhs;rw [eq]
  by_cases i : a ∈ S
  · have j := same.mp i
    have va : a ∉ insert b (dropPair Q a b) := by simp [dropPair,Ne.symm (mem_erase.mp hb).1]
    have vb : b ∉ dropPair Q a b := by simp [dropPair]
    rw [insert_inter_of_mem i,card_insert_of_not_mem (fun m => va (mem_inter.mp m).1),
      insert_inter_of_mem j,card_insert_of_not_mem (fun m => vb (mem_inter.mp m).1)]
    omega
  rw [insert_inter_of_not_mem i,insert_inter_of_not_mem (mt same.mpr i)]

end PathTSP.Opt
