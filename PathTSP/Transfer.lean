import PathTSP.Passage
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Net

variable {V E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {a b : V} {w : E → ℝ} {r D : ℝ} {p q : Law (Finset E)}
    {A B S : Finset V} {K L J C : Finset E} {f : E}

variable {v z : V} {d : E → ℝ} {i j : E} {T : Finset (Finset V)}

theorem one_port (hn : ∀ i, 0 ≤ w i) (inc : (positive w C).card ≤ 1) (hi : i ∈ C)
    (hw : 0 < w i) : mass w C = w i := by
  have sub := singleton_subset_iff.mpr (show i ∈ positive w C from mem_positive.mpr ⟨hi,hw⟩)
  have eq := eq_of_subset_of_card_le sub (by rw [card_singleton];exact inc)
  rw [mass_pos_set hn,← eq]
  simp [mass]

theorem Gap.turn (s : G.Gap w A B v z) (h : G.EqualCase a b w r T)
    (sd : Supported (supp w) d) (de : G.val d A = G.val d B)
    (pv : G.Obey w d v) (pz : G.Obey w d z)
    (hf : f ∈ G.δ A) (inV : f ∈ G.δ {v}) (pos : 0 < w f) :
    ∃ j ∈ G.δ B, w j = w f ∧ d j = d f := by
  obtain ⟨i,hi,hj⟩ := s.both h
  have h₁ := s.swap w s.equal (hi.2.2.trans hj.2.2.symm)
  have h₂ := s.swap d de ((pv i hi).trans (pz i hj).symm)
  have nn := h.h.1.ok.nn
  have mem := mem_inter.mpr ⟨hf,inV⟩
  have val₁ := one_port nn (h.port s.left hi).2 mem pos
  have nz : (positive w (G.δ B ∩ G.δ {z})).Nonempty := by
    by_contra no
    rw [mass_pos_set nn (G.δ B ∩ G.δ {z}),not_nonempty_iff_eq_empty.mp no] at h₁
    rw [val₁] at h₁
    simp [mass] at h₁
    linarith
  obtain ⟨j,hj'⟩ := nz
  obtain ⟨m,p⟩ := mem_positive.mp hj'
  have val₂ := one_port nn (h.port s.exit hj).2 m p
  exact ⟨j,(mem_inter.mp m).1,by linarith,
    by linarith [mass_same sd nn m val₂,mass_same sd nn mem val₁]⟩

theorem Gap.transfer (s : G.Gap w A B v z) (h : G.EqualCase a b w r T)
    (sd : Supported (supp w) d) (de : G.val d A = G.val d B)
    (pv : G.Obey w d v) (pz : G.Obey w d z)
    (hf : f ∈ G.δ A) (pos : 0 < w f) :
    ∃ j ∈ G.δ B, w j = w f ∧ d j = d f := by
  by_cases m : f ∈ G.δ B
  · exact ⟨f,m,rfl,rfl⟩
  by_cases u : f ∈ G.δ {v}
  · exact s.turn h sd de pv pz hf u pos
  · have t : f ∈ G.δ (flip A {v}) := by
      rw [cut_xor]; exact mem_union_left _ (mem_sdiff.mpr ⟨hf,u⟩)
    rw [s.mid.xor,cut_xor] at t
    have y := mem_union.mp t
    have k := y.resolve_left (fun x => m (mem_sdiff.mp x).1)
    exact s.symm.turn h sd de pz pv hf (mem_sdiff.mp k).1 pos

theorem EqualCase.initial (h : G.EqualCase a b w r T) :
    {a} ∈ T ∧ ∃ B ∈ T, ∃ v z, G.Gap w {a} B v z := by
  have c := h.c
  obtain ⟨ha,k⟩ := c.head h.h.2.2 h.nofree h.len
  refine ⟨ha,?_⟩
  rcases k with e | ⟨B,hB,proper,card,next⟩
  · exact False.elim (h.h.two_impossible e)
  have eq : (B \ {a}).card = 2 := by rw [card_sdiff proper.1,card,card_singleton]
  obtain ⟨v,z,ne,vs⟩ := card_eq_two.mp eq
  have nv := (mem_sdiff.mp (show v ∈ B \ {a} by simp [vs])).2
  have nz := (mem_sdiff.mp (show z ∈ B \ {a} by simp [vs])).2
  have mid : middle {a} B v z := by
    refine ⟨ne,nv,nz,?_⟩
    calc
      B = (B \ {a}) ∪ {a} := (sdiff_union_of_subset proper.1).symm
      _ = _ := by rw [vs];ext; simp [or_assoc]
  exact ⟨B,hB,v,z,mid,(c.tight _ ha).2.2.trans (c.tight _ hB).2.2.symm,
    mid.strict c h.h.1.ok ha hB next,mid.symm.strict c h.h.1.ok ha hB next⟩

end PathTSP.Net
