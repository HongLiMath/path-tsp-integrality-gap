import PathTSP.Components
import PathTSP.Capacity
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] (g : Graph V E)

def Meets (S : Finset E) (C : Finset E) : Prop := ∃ e ∈ S, e ∈ C

/-- Cut parity counts both copies of an edge used in both sets. -/
def Corrects (s t : V) (F J : Finset E) : Prop :=
  ∀ A : Finset V, ((F ∩ cut g A).card + (J ∩ cut g A).card) % 2 =
    if separates s t A then 1 else 0

def Boundary (s t : V) (x u : E → ℝ) (A : Finset V) : Prop :=
  Narrow g s t x A ∧ cap g (x+u) A = 2
def Internal (s t : V) (x u : E → ℝ) (e : E) : Prop :=
  SameBlock g s t x u (g.src e) (g.dst e)
def Interblock (s t : V) (x u : E → ℝ) : Finset E :=
  univ.filter fun e => ¬ Internal g s t x u e

def UniqueCross (s t : V) (x u : E → ℝ) (J : Finset E) : Prop :=
  ∀ A, Boundary g s t x u A → (J ∩ cut g A).card = 1

variable {g} {s t : V} {F J : Finset E} {x u : E → ℝ}

theorem closed_iff {B : Finset E} {S : Finset V} :
    g.Closed B S ↔ B ∩ cut g S = ∅ := by
  constructor
  · intro h
    apply eq_empty_of_forall_not_mem
    intro e he
    obtain ⟨hb,hc⟩ := mem_inter.mp he
    exact mem_cut.mp hc (h e hb)
  · intro h e he
    by_contra hn
    have m : e ∈ B ∩ cut g S := mem_inter.mpr ⟨he,mem_cut.mpr hn⟩
    simp [h] at m

theorem Corrects.endpoints (hc : Corrects g s t F J) : g.Linked (F ∪ J) s t := by
  intro S hS
  by_contra he
  have p := hc S
  have hF : g.Closed F S := fun _ ha => hS _ (mem_union_left _ ha)
  have hJ : g.Closed J S := fun _ ha => hS _ (mem_union_right _ ha)
  rw [closed_iff.mp hF,closed_iff.mp hJ,if_pos (show separates s t S from he)] at p
  norm_num at p

theorem internal_closed (hf : ∀ e ∈ F, Internal g s t x u e)
    {A : Finset V} (ha : Boundary g s t x u A) : g.Closed F A :=
  fun e he => hf e he A ha.1 ha.2

theorem interblock_boundary {e : E} (he : e ∈ Interblock g s t x u) :
    ∃ A, Boundary g s t x u A ∧ e ∈ cut g A := by
  have hn := (mem_filter.mp he).2
  unfold Internal SameBlock at hn
  push_neg at hn
  obtain ⟨A,hA,heq,hc⟩ := hn
  exact ⟨A,⟨hA,heq⟩,mem_cut.mpr (by tauto)⟩

theorem Corrects.cross_connected (hc : Corrects g s t F J)
    (hf : ∀ e ∈ F, Internal g s t x u e) (hj : UniqueCross g s t x u J)
    {e : E} (he : e ∈ J) (hb : e ∈ Interblock g s t x u) :
    g.Linked (F ∪ J) s (g.src e) ∧ g.Linked (F ∪ J) s (g.dst e) := by
  obtain ⟨A,ha,hea⟩ := interblock_boundary hb
  have eq : (F ∪ J) ∩ cut g A = {e} := by
    have one := hj A ha
    obtain ⟨k,hk⟩ := card_eq_one.mp one
    have he' : e ∈ J ∩ cut g A := mem_inter.mpr ⟨he,hea⟩
    rw [hk,mem_singleton] at he'
    rw [union_inter_distrib_right, closed_iff.mp (internal_closed hf ha), hk, he',empty_union]
  have stem : g.Linked (F ∪ J) s (g.src e) := by
    intro S hS
    by_contra h
    let U := if s ∈ S then S else univ \ S
    have hs : s ∈ U := by unfold U; split <;> simp_all only [mem_sdiff,mem_univ,true_and,not_false_eq_true]
    have hn : g.src e ∉ U := by
      unfold U
      by_cases m : s ∈ S
      · rw [if_pos m]; exact fun k => h (iff_of_true m k)
      · rw [if_neg m]; exact fun k => h (iff_of_false m (mem_sdiff.mp k).2)
    have hu : g.Closed (F ∪ J) U := by
      unfold U
      split
      · exact hS
      · rw [closed_iff,cut_complement]; exact closed_iff.mp hS
    have hv : g.Closed (F ∪ J) (A ∩ U) := by
      intro i hi
      simp only [mem_inter]
      by_cases h0 : i ∈ cut g A
      · have eqi := mem_inter.mpr ⟨hi,h0⟩
        rw [eq,mem_singleton] at eqi
        subst i
        have no : g.dst e ∉ U := fun h => hn ((hu _ hi).mpr h)
        simp [hn,no]
      · exact and_congr (not_not.mp (fun h1 => h0 (mem_cut.mpr h1))) (hu i hi)
    have ht := (hc.endpoints _ hv).mp (mem_inter.mpr ⟨ha.1.1,hs⟩)
    exact ha.1.2.1 (mem_inter.mp ht).1
  exact ⟨stem,stem.trans (g.edge (mem_union_right _ he))⟩

theorem first_count [Nonempty V] (T O : Finset E) (ht : g.count T = 1)
    (c : E → ℝ) (h : ℝ) :
    g.count (T \ O ∪ Graph.cheap c h) ≤ 1 + (T.filter fun i => i ∈ O ∧ h ≤ c i).card := by
  let B := T.filter fun i => i ∈ O ∧ h ≤ c i
  let A := T \ O ∪ Graph.cheap c h
  have inc : T ⊆ A ∪ B := by
    intro e he
    by_cases eo : e ∈ O
    · by_cases ec : h ≤ c e
      · exact mem_union_right _ (mem_filter.mpr ⟨he,eo,ec⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge ec⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨he,eo⟩))
  have cc := g.one_of_linked (A ∪ B) (fun v w => (Graph.linked_of_one ht v w).mono inc)
  have val := g.count_extend A B
  rw [cc] at val
  exact val

end PathTSP
