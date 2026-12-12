import PathTSP.Rewards
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}


variable {h : ℝ} {P : Anchors g s t x u c h}
abbrev post (F J : Finset E) (c : E → ℝ) (h : ℝ) := (F ∪ J) ∪ Graph.cheap c h

theorem hit_part (hit : Meets J (cut g (g.part F v))) :
    ∃ e ∈ J, ∃ y z, ((g.src e = y ∧ g.dst e = z) ∨ (g.src e = z ∧ g.dst e = y)) ∧
      g.Linked F v y ∧ ¬ g.Linked F v z := by
  obtain ⟨e,hj,hc⟩ := hit
  rw [mem_cut,Graph.part_mem,Graph.part_mem] at hc
  by_cases i : g.Linked F v (g.src e)
  · exact ⟨e,hj,_,_,Or.inl ⟨rfl,rfl⟩,i,fun k => hc (iff_of_true i k)⟩
  · have hh : g.Linked F v (g.dst e) := of_not_not (fun k => hc (iff_of_false i k))
    exact ⟨e,hj,_,_,Or.inr ⟨rfl,rfl⟩,hh,i⟩

theorem Admissible.advance (a : Admissible g s t x u F J)
    (hf : ∀ e ∈ F, Internal g s t x u e)
    (small : ∀ A ∈ blocks g s t x u, (g.touches F A).card ≤ 2)
    (hit : Meets J (cut g (g.part F v))) (same : SameBlock g s t x u v z)
    (diff : ¬ g.Linked F v z) :
    g.Linked (F ∪ J) v s ∨ g.Linked (F ∪ J) v z := by
  obtain ⟨e,he,y,w,pair,vy,vw⟩ := hit_part hit
  have ey : g.Linked (F ∪ J) v y := vy.mono subset_union_left
  have econn : g.Linked (F ∪ J) y w := by
    have e := g.edge (show e ∈ F ∪ J from mem_union_right _ he)
    rcases pair with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r] at e;exact e
    · rw [l,r] at e;exact e.symm
  by_cases hb : e ∈ Interblock g s t x u
  · left
    obtain ⟨l,r⟩ := a.par.cross_connected hf a.unique he hb
    rcases pair with ⟨k,_⟩|⟨_,k⟩
    · rw [k] at l;exact ey.trans l.symm
    · rw [k] at r;exact ey.trans r.symm
  right
  have i : Internal g s t x u e := of_not_not fun n => hb (mem_filter.mpr ⟨mem_univ _,n⟩)
  let A := block g s t x u v
  have ha := block_in g s t x u v
  have hv := block_self g s t x u v
  have yh : y ∈ A := (vy _ (block_closed ha hf)).mp hv
  have wh : w ∈ A := by
    have c := block_closed (F := {e}) ha (by intro j hj; rw [mem_singleton] at hj; rw [hj];exact i)
      e (mem_singleton_self _)
    rcases pair with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r] at c;exact c.mp yh
    · rw [l,r] at c;exact c.mpr yh
  have link := Graph.touches_pigeon (small _ ha) hv wh (block_mem.mpr same) vw diff
  exact ey.trans (econn.trans (link.mono subset_union_left))

namespace Directions
variable (R : Directions P F)
def dst (g : Graph V E) (s : V) (F J : Finset E) (c : E → ℝ) (h : ℝ) :
    Option (Nodes g F c h) → ↥(g.parts (post F J c h))
  | none => g.π (post F J c h) s
  | some i => g.send (prior F c h) (post F J c h) i

theorem prior_le : prior F c h ⊆ post F J c h :=
  union_subset_union subset_union_left (Subset.refl _)

theorem dst_node (v) :
    dst g s F J c h (some (node g F c h v)) = g.π (post F J c h) v :=
  g.send_π prior_le v

theorem dst_surj (g : Graph V E) (s : V) (F J : Finset E) (c : E → ℝ) (h : ℝ) :
    Function.Surjective (dst g s F J c h) := by
  intro i
  obtain ⟨v,rfl⟩ := g.π_surj _ i
  exact ⟨some (node g F c h v),dst_node _⟩

theorem actual (a : Admissible g s t x u F J) (hf : ∀ e ∈ F, Internal g s t x u e)
    (small : ∀ A ∈ blocks g s t x u, (g.touches F A).card ≤ 2) :
    (g.count (post F J c h) : ℝ) - 1 ≤ before g c F h - R.score J := by
  have rank : (R.earned J).card + (seen P J).card + Fintype.card ↥(g.parts (post F J c h))
      ≤ Fintype.card (Nodes g F c h) + 1 := by
    apply rank_count _ (dst_surj g s F J c h) R.depth (label g s t x u c F h) (roots P F)
    · intro i hi
      obtain ⟨nr,hit⟩ := (mem_filter.mp hi).2
      obtain ⟨eq,w,hw,lt⟩ := R.step i nr
      have sep : ¬ g.Linked F (R.point i) w := by
        intro e
        have key : node g F c h (R.point i) = node g F c h w :=
          Graph.π_eq.mpr (e.mono subset_union_left)
        rw [← key,eq] at lt;omega
      refine ⟨nr,?_⟩
      rcases a.advance hf small hit hw sep with l|r
      · left
        rw [← eq,dst_node]
        exact Graph.π_eq.mpr (l.mono subset_union_left)
      · right
        refine ⟨_,lt,?_⟩
        rw [← eq,dst_node,dst_node]
        exact Graph.π_eq.mpr (r.mono subset_union_left)
    · intro j hj
      obtain ⟨v,hv,ln⟩ := a.visited hf (mem_filter.mp hj).2
      refine ⟨node g F c h v,root_mem.mpr ⟨_,v,hv,rfl⟩,?_,?_⟩
      · rw [label_node hf,P.own _ _ hv]
      · rw [dst_node]; exact Graph.π_eq.mpr (ln.mono subset_union_left)
  simp only [Nodes,Fintype.card_coe] at rank
  have lr : ((R.earned J).card:ℝ) + (seen P J).card + g.count (post F J c h) ≤
      (g.count (prior F c h):ℝ) + 1 := by unfold Graph.count; exact_mod_cast rank
  change _ ≤ (g.count (prior F c h):ℝ) - _
  unfold score;linarith

end Directions
end PathTSP
