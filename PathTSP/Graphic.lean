import PathTSP.Floors
import PathTSP.Parity
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}


namespace Graph
theorem count_keep (g : Graph V E) (S : Finset E) (i : E) (h : g.Linked S (g.src i) (g.dst i)) :
    g.count (insert i S) = g.count S := by
  apply g.count_congr
  · intro e he
    rcases mem_insert.mp he with rfl|a
    · exact h
    · exact g.edge a
  · exact fun e he => g.edge (mem_insert_of_mem he)

theorem count_increment (g : Graph V E) (S T : Finset E) (sub : S ⊆ T) (i : E) :
    g.count S + g.count (insert i T) ≥ g.count (insert i S) + g.count T := by
  by_cases h : g.Linked S (g.src i) (g.dst i)
  · rw [g.count_keep _ _ h,g.count_keep _ _ (h.mono sub),add_comm]
  · have c := g.count_drop S i h
    have d := g.count_insert T i
    omega

theorem count_super (g : Graph V E) (S T : Finset E) :
    g.count S + g.count T ≤ g.count (S ∩ T) + g.count (S ∪ T) := by
  have step (X : Finset E) :
      g.count ((S ∩ T) ∪ X) + g.count T ≤ g.count (S ∩ T) + g.count (T ∪ X) := by
    induction X using Finset.induction_on with
    | empty => simp
    | @insert i X hi ih =>
      rw [union_insert,union_insert]
      have key := g.count_increment ((S ∩ T) ∪ X) (T ∪ X)
        (union_subset_union inter_subset_right (Subset.refl _)) i
      omega
  simpa [union_eq_right.mpr (show S ∩ T ⊆ S from inter_subset_left),union_comm T S]
    using step S

def treeRule (g : Graph V E) : FloorRule E where
  val A := (g.count (univ \ A) : ℝ) - 1
  int A := ⟨(g.count (univ \ A) : ℤ) - 1,by simp⟩
  super A B := by
    rw [show univ \ (A ∩ B) = (univ \ A) ∪ (univ \ B) by
      ext; simp only [mem_union,mem_inter,mem_sdiff]; tauto,
      show univ \ (A ∪ B) = (univ \ A) ∩ (univ \ B) by ext;simp [not_or]]
    have key := g.count_super (univ \ A) (univ \ B)
    have k : (g.count (univ \ A) : ℝ) + g.count (univ \ B) ≤
        g.count ((univ \ A) ∩ (univ \ B)) + (g.count ((univ \ A) ∪ (univ \ B)) : ℝ) := by
      exact_mod_cast key
    linarith

theorem disj_parts (g : Graph V E) (S : Finset E) :
    (↑(g.parts S) : Set (Finset V)).PairwiseDisjoint (fun x => x) := by
  intro A ha B hb ne
  obtain ⟨a,_,rfl⟩ := mem_image.mp ha
  obtain ⟨b,_,rfl⟩ := mem_image.mp hb
  exact disjoint_left.mpr fun i ia ib =>
    ne (part_eq.mpr ((part_mem.mp ia).trans (part_mem.mp ib).symm))

theorem parts_all (g : Graph V E) (S : Finset E) :
    (g.parts S).biUnion (fun x => x) = univ := by
  apply eq_univ_of_forall
  intro v
  exact mem_biUnion.mpr ⟨_,g.mem_parts S v,part_mem.mpr (Linked.refl _ _ _)⟩
end Graph

theorem inside_disj (g : Graph V E)
    {H : Finset (Finset V)} (hp : (↑H : Set (Finset V)).PairwiseDisjoint (fun x => x)) :
    (↑H : Set (Finset V)).PairwiseDisjoint (inside g) := by
  intro A ha B hb ne
  apply disjoint_left.mpr
  intro i h k
  exact disjoint_left.mp (hp ha hb ne) (mem_inside.mp h).1 (mem_inside.mp k).1

theorem HK.forest_edges (h : HK g s t x) (S : Finset E) :
    mass x S ≤ (Fintype.card V : ℝ) - g.count S := by
  have subs : S ⊆ (g.parts S).biUnion (inside g) := by
    intro i hi
    exact mem_biUnion.mpr ⟨_,g.mem_parts S (g.src i),
      mem_inside.mpr ⟨Graph.part_mem.mpr (Graph.Linked.refl _ _ _),
      Graph.part_mem.mpr (g.edge hi)⟩⟩
  have card : ∑ A ∈ g.parts S, (A.card : ℝ) = Fintype.card V := by
    have co := card_biUnion (g.disj_parts S)
    rw [g.parts_all,card_univ] at co
    exact_mod_cast co.symm
  calc
    _ ≤ mass x ((g.parts S).biUnion (inside g)) :=
      sum_le_sum_of_subset_of_nonneg subs (fun e _ _ => h.nn e)
    _ = ∑ A ∈ g.parts S, mass x (inside g A) := sum_biUnion (inside_disj g (g.disj_parts S))
    _ ≤ ∑ A ∈ g.parts S, ((A.card:ℝ)-1) := by
      apply sum_le_sum
      intro A ha
      obtain ⟨v,_,rfl⟩ := mem_image.mp ha
      exact h.forest _ ⟨v,Graph.part_mem.mpr (Graph.Linked.refl _ _ _)⟩
    _ = _ := by rw [sum_sub_distrib,card]; simp [Graph.count]

theorem HK.tree_floor (h : HK g s t x) (S : Finset E) :
    g.treeRule.val S ≤ mass x S := by
  have sum : mass x (univ \ S) + mass x S = mass x univ := sum_sdiff (subset_univ _)
  change (g.count (univ \ S):ℝ)-1 ≤ _
  linarith [h.total,h.forest_edges (univ \ S)]

end PathTSP
