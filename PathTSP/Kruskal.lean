import PathTSP.Flood
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


open Graph
def kruskal (g : Graph V E) (c : E → ℝ) : ℕ → Finset E → Finset E
  | 0, _ => ∅
  | n+1, A =>
    let F := univ.filter fun e => ¬g.Linked A (g.src e) (g.dst e)
    if ne : F.Nonempty then
      let e := Scan.best ne c
      insert e (kruskal g c n (insert e A))
    else ∅

theorem kruskal_spec [Nonempty V] (comp : g.Complete) (c : E → ℝ) (n : ℕ) :
    ∀ A : Finset E, g.count A ≤ n →
      let B := kruskal g c n A
      g.count (A ∪ B) = 1 ∧ Disjoint A B ∧
        ∀ h, (B.filter fun e => h ≤ c e).card + 1 = g.count (A ∪ cheap c h) := by
  induction n with
  | zero => intro A hn; have := g.count_pos A; omega
  | succ n ih =>
    intro A hn
    by_cases ha : g.count A = 1
    · have k : ¬ (univ.filter fun e => ¬g.Linked A (g.src e) (g.dst e)).Nonempty := by
        rintro ⟨e,he⟩
        exact (mem_filter.mp he).2 (Graph.linked_of_one ha _ _)
      rw [kruskal,dif_neg k]
      refine ⟨by simpa using ha, by simp, ?_⟩
      intro h
      rw [g.count_union_redundant (fun e _ => Graph.linked_of_one ha _ _),ha]
      simp
    let F := univ.filter fun e => ¬g.Linked A (g.src e) (g.dst e)
    have ne : F.Nonempty := by
      by_contra h
      apply ha
      apply g.one_of_linked
      intro a b
      by_cases eq : a = b
      · subst b; exact Graph.Linked.refl _ _ _
      obtain ⟨e,he⟩ := comp a b eq
      have he' : g.Linked A (g.src e) (g.dst e) := by
        by_contra hy
        exact h ⟨e,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact he'
      · exact he'.symm
    let e := Scan.best ne c
    have he : e ∈ F := (Scan.best_spec ne c).1
    have hm : ∀ i ∈ F, c e ≤ c i := (Scan.best_spec ne c).2
    let B := kruskal g c n (insert e A)
    rw [kruskal,dif_pos ne]
    have sep := (mem_filter.mp he).2
    have drop := g.count_drop A e sep
    obtain ⟨hb,db,eq⟩ := ih (insert e A) (by omega)
    have hn : e ∉ B := fun h => disjoint_left.mp db (mem_insert_self _ _) h
    have heA : e ∉ A := fun h => sep (g.edge h)
    change g.count (A ∪ insert e B) = 1 ∧ _
    refine ⟨?_,?_,?_⟩
    · rwa [union_insert, ← insert_union]
    · refine disjoint_left.mpr ?_
      intro i hi hi'
      rcases mem_insert.mp hi' with rfl | mem
      · exact heA hi
      · exact disjoint_left.mp db (mem_insert_of_mem hi) mem
    intro h
    have e1 := eq h
    rw [filter_insert]
    by_cases small : c e < h
    · have eq2 : insert e A ∪ cheap c h = A ∪ cheap c h := by
        rw [insert_union,insert_eq_of_mem (mem_union_right A (show e ∈ cheap c h from mem_filter.mpr ⟨mem_univ e,small⟩))]
      rw [eq2] at e1
      rw [if_neg (not_le_of_gt small)]
      exact e1
    · have covered (i : E) (hi : i ∈ cheap c h) : g.Linked A (g.src i) (g.dst i) := by
        apply Classical.byContradiction
        intro hno
        have ifs : i ∈ F := mem_filter.mpr ⟨mem_univ i,hno⟩
        exact small (lt_of_le_of_lt (hm i ifs) (mem_filter.mp hi).2)
      rw [g.count_union_redundant (fun i hi => (covered i hi).mono (subset_insert e A))] at e1
      rw [if_pos (le_of_not_gt small),card_insert_of_not_mem
        (fun h' => hn (mem_filter.mp h').1), g.count_union_redundant covered]
      unfold B
      exact (congrArg (· + 1) e1).trans drop


theorem kruskal_min [Nonempty V] (comp : g.Complete) (d : Grid E c)
    (F J : Finset E) (ok : g.count (F ∪ J) = 1) :
    g.count (F ∪ kruskal g c (Fintype.card V) F) = 1 ∧
    mass c (kruskal g c (Fintype.card V) F) ≤ mass c J := by
  obtain ⟨hl,_,he⟩ := kruskal_spec comp c _ _ (g.count_le F)
  refine ⟨hl,?_⟩
  rw [← d.count,← d.count]
  apply d.mono
  intro h _
  let R := J.filter (fun e => h ≤ c e)
  have incl : F ∪ J ⊆ (F ∪ cheap c h) ∪ R := by
    intro e k
    rcases mem_union.mp k with m|m
    · exact mem_union_left _ (mem_union_left _ m)
    rcases lt_or_ge (c e) h with a|a
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨m,a⟩)
  have ht := g.count_extend (F ∪ cheap c h) R
  rw [g.one_of_linked _ (fun i j => (Graph.linked_of_one ok i j).mono incl),← he,add_comm 1] at ht
  exact Nat.cast_le.mpr (Nat.le_of_add_le_add_right ht)

end PathTSP.Alg
