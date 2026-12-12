import PathTSP.Seam
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}


theorem block_part_subset (hf : ∀ e ∈ F, Internal g s t x u e)
    (ha : A ∈ blocks g s t x u) (hv : v ∈ A) : g.part F v ⊆ A :=
  fun _ h => (Graph.part_mem.mp h A (block_closed ha hf)).mp hv

theorem Setup.block_proper (D : Setup g s t x u c p) (ha : A ∈ blocks g s t x u) :
    proper A := by
  refine ⟨block_nonempty ha,?_⟩
  rintro rfl
  have same := block_same ha (mem_univ s) (mem_univ t)
  exact D.ends.1.1.2.1 ((same _ D.ends.1.1 D.ends.1.2).mp D.ends.1.1.1)

theorem Setup.part_proper (D : Setup g s t x u c p)
    (hf : ∀ e ∈ F, Internal g s t x u e) (v : V) : proper (g.part F v) := by
  have B := block_in g s t x u v
  have sub := block_part_subset hf B (block_self g s t x u v)
  refine ⟨⟨v,Graph.part_mem.mpr (Graph.Linked.refl _ _ _)⟩,fun eq => ?_⟩
  rw [eq] at sub
  exact (D.block_proper B).2 (Subset.antisymm (subset_univ _) sub)

theorem Setup.one_law (D : Setup g s t x u c p)
    (hf : ∀ e ∈ F, Internal g s t x u e)
    (ha : A ∈ blocks g s t x u) (small : (g.touches F A).card ≤ 2) :
    ∃ l, RepairLaw g s t x u F l ∧ ∀ v ∈ A, PaysHit g l (g.part F v) := by
  obtain ⟨v,hv⟩ := block_nonempty ha
  by_cases ex : ∃ z ∈ A, ¬ g.Linked F v z
  · obtain ⟨z,hz,hn⟩ := ex
    obtain ⟨l,hl,u,k⟩ := D.two F (D.part_proper hf v) (D.part_proper hf z)
    refine ⟨l,hl,fun i hi => ?_⟩
    by_cases e : g.Linked F v i
    · rw [← Graph.part_eq.mpr e];exact u
    · rw [← Graph.part_eq.mpr (Graph.touches_pigeon small hv hz hi hn e)];exact k
  · push_neg at ex
    obtain ⟨l,hl,u,_⟩ := D.two F (D.part_proper hf v) (D.part_proper hf v)
    refine ⟨l,hl,fun i hi => ?_⟩
    rw [← Graph.part_eq.mpr (ex i hi)]; exact u

theorem block_separate (ha : A ∈ blocks g s t x u) (hb : B ∈ blocks g s t x u)
    (ne : A ≠ B) :
    ∃ S, Boundary g s t x u S ∧
      ((A ⊆ S ∧ ¬ B ⊆ S) ∨ (B ⊆ S ∧ ¬ A ⊆ S)) := by
  obtain ⟨v,hv⟩ := block_nonempty ha
  obtain ⟨z,hz⟩ := block_nonempty hb
  have sep : ¬ SameBlock g s t x u v z := by
    intro same
    exact ne ((block_eq ha (forest_in hv ha same)).trans (block_eq hb hz).symm)
  unfold SameBlock at sep
  push_neg at sep
  obtain ⟨S,hS,ht,diff⟩ := sep
  refine ⟨S,⟨hS,ht⟩,?_⟩
  by_cases i : v ∈ S
  · have n : z ∉ S := by tauto
    exact Or.inl ⟨fun _ h => (block_same ha hv h _ hS ht).mp i,fun sub => n (sub hz)⟩
  · have j : z ∈ S := by tauto
    exact Or.inr ⟨fun _ h => (block_same hb hz h _ hS ht).mp j,fun sub => i (sub hv)⟩

theorem Setup.joint (D : Setup g s t x u c p)
    (hf : ∀ e ∈ F, Internal g s t x u e)
    (small : ∀ A ∈ blocks g s t x u, (g.touches F A).card ≤ 2)
    (H : Finset (Finset V)) (sub : H ⊆ blocks g s t x u) :
    ∃ l, RepairLaw g s t x u F l ∧ ∀ A ∈ H, ∀ v ∈ A, PaysHit g l (g.part F v) := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases ne : ∃ A ∈ H, ∃ B ∈ H, A ≠ B
    · obtain ⟨A,ha,B,hb,neq⟩ := ne
      obtain ⟨S,hs,k⟩ := block_separate (sub ha) (sub hb) neq
      let X := H.filter fun U => U ⊆ S
      let Y := H.filter fun U => ¬ U ⊆ S
      have left : X ⊂ H := by
        refine ⟨filter_subset ..,fun bad => ?_⟩
        exact k.elim (fun e => e.2 (mem_filter.mp (bad hb)).2)
          (fun e => e.2 (mem_filter.mp (bad ha)).2)
      have right : Y ⊂ H := by
        refine ⟨filter_subset ..,fun bad => ?_⟩
        exact k.elim (fun e => (mem_filter.mp (bad ha)).2 e.1)
          (fun e => (mem_filter.mp (bad hb)).2 e.1)
      obtain ⟨l,hl,pl⟩ := ih X left (left.1.trans sub)
      obtain ⟨r,hr,pr⟩ := ih Y right (right.1.trans sub)
      obtain ⟨m,hm,ml,mr⟩ := D.seam_law hl hr hf hs
      refine ⟨m,hm,fun U hu v hv => ?_⟩
      have inc := block_part_subset hf (sub hu) hv
      by_cases b : U ⊆ S
      · exact ml _ (inc.trans b) (pl U (mem_filter.mpr ⟨hu,b⟩) v hv)
      · have bb : U ⊆ univ \ S := by
          intro j hj
          refine mem_sdiff.mpr ⟨mem_univ _,fun js => b ?_⟩
          exact fun _ h => (block_same (sub hu) hj h _ hs.1 hs.2).mp js
        exact mr _ (inc.trans bb) (pr U (mem_filter.mpr ⟨hu,b⟩) v hv)
    · push_neg at ne
      by_cases non : H.Nonempty
      · obtain ⟨A,ha⟩ := non
        obtain ⟨m,hm,pay⟩ := D.one_law hf (sub ha) (small _ (sub ha))
        exact ⟨m,hm,fun B hb => by rw [ne B hb A ha];exact pay⟩
      · obtain ⟨m,hm,_⟩ := D.two F (D.part_proper hf s) (D.part_proper hf s)
        exact ⟨m,hm,fun A ha => False.elim (non ⟨A,ha⟩)⟩

structure Admissible (g : Graph V E) (s t : V) (x u : E → ℝ) (F J : Finset E) : Prop where
  par : Corrects g s t F J
  unique : UniqueCross g s t x u J

theorem Setup.repairs (D : Setup g s t x u c p)
    (ht : Candidate g (blocks g s t x u) T) :
    ∃ (l : Law (Finset E)) (f : Finset E → Finset E),
      (∀ J, Admissible g s t x u (forest g s t x u T) (f J)) ∧
      (∀ e, 2*l.pr (fun J => e ∈ f J) ≤ (x+u) e) ∧
      (∀ v, 1 ≤ 2*l.pr (fun J => Meets (f J) (cut g (g.part (forest g s t x u T) v)))) := by
  let F := forest g s t x u T
  let M := blocks g s t x u
  have hf : ∀ e ∈ F, Internal g s t x u e := fun _ h => forest_internal h
  have small : ∀ A ∈ M, (g.touches F A).card ≤ 2 :=
    fun _ ha => ht.at_most_two ha (block_sub ha _)
  obtain ⟨l,hl,pay⟩ := D.joint hf small M (Subset.refl _)
  have yes (J) (hj : 0 < l.w J) : Admissible g s t x u F J :=
    ⟨hl.par J hj,fun _ ha => (hl.sat hf ha).1 J hj⟩
  obtain ⟨f,hf',_,pr⟩ := restrict_law l _ yes
  refine ⟨l,f,hf',fun e => ?_,fun v => ?_⟩
  · rw [pr (fun K => e ∈ K)]; exact hl.dom e
  · rw [pr (fun K => Meets K (cut g (g.part (forest g s t x u T) v)))]
    exact pay _ (block_in g s t x u v) _ (block_self ..)

end PathTSP
