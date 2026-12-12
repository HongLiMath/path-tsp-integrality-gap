import PathTSP.Uncross
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Net

variable {V E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {a b : V} {w : E → ℝ} {r D : ℝ} {p q : Law (Finset E)}
    {A B S : Finset V} {K L J C : Finset E} {f : E}

variable {T H : Finset (Finset V)} {U : Finset V}

def vol (U A : Finset V) : ℕ := A.card + (A ∩ U).card
def Free (T : Finset (Finset V)) (v : V) : Prop :=
  ∃ A ∈ T, v ∉ A ∧ insert v A ∈ T

theorem cmp.small (h : cmp A B) (le : A.card ≤ B.card) : A ⊆ B := by
  rcases h with sub|sub
  · exact sub
  · rw [eq_of_subset_of_card_le sub le]

theorem steps (ca : A ∈ T) (cb : B ∈ T) (s : A ⊂ B)
    (u : ∀ v, Free T v → v ∈ U) : vol U A + 2 ≤ vol U B := by
  have lt := card_lt_card s
  have incl : A ∩ U ⊆ B ∩ U := inter_subset_inter s.1 (Subset.refl _)
  have weak := card_le_card incl
  unfold vol
  by_cases e : B.card = A.card + 1
  · have one : (B \ A).card = 1 := by rw [card_sdiff s.1,e];omega
    obtain ⟨v,hv⟩ := card_eq_one.mp one
    obtain ⟨vb,va⟩ := mem_sdiff.mp (show v ∈ B \ A by rw [hv];simp)
    have eq : insert v A = B :=
      eq_of_subset_of_card_le (insert_subset vb s.1) (by rw [card_insert_of_not_mem va,e])
    have vu := u v ⟨A,ca,va,by rw [eq]; exact cb⟩
    have gt : (A ∩ U).card < (B ∩ U).card := card_lt_card
      ⟨incl,fun q => va (mem_inter.mp (q (mem_inter.mpr ⟨vb,vu⟩))).1⟩
    omega
  · omega

theorem Chain.first (c : G.Chain a b w r T) (sub : H ⊆ T) (ne : H.Nonempty) :
    ∃ A ∈ H, ∀ B ∈ H.erase A, A ⊂ B := by
  obtain ⟨A,ha,mi⟩ := exists_min_image H Finset.card ne
  refine ⟨A,ha,fun B hb => ?_⟩
  obtain ⟨n,k⟩ := mem_erase.mp hb
  have s := (c.sorted _ (sub ha) _ (sub k)).small (mi _ k)
  exact ⟨s,fun f => n (Subset.antisymm f s)⟩

theorem Chain.space (c : G.Chain a b w r T)
    (u : ∀ v, Free T v → v ∈ U) (ca : A ∈ T)
    (ht : H ⊆ T) (after : ∀ B ∈ H, A ⊂ B) :
    vol U A + 2 * H.card < Fintype.card V + U.card := by
  induction H using Finset.strongInductionOn generalizing A with
  | _ H ih =>
    by_cases ne : H.Nonempty
    · obtain ⟨B,hb,fst⟩ := c.first ht ne
      have next := ih (H.erase B) (erase_ssubset hb) (ht hb) ((erase_subset _ _).trans ht) fst
      have step := steps ca (ht hb) (after _ hb) u
      have len := card_erase_add_one hb
      omega
    · rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
      have hn := (c.tight A ca).2.1
      have l : A.card < Fintype.card V := by
        rw [← card_univ]; exact card_lt_card ⟨subset_univ _,fun q => hn (q (mem_univ _))⟩
      unfold vol
      have x : (A ∩ U).card ≤ U.card := card_le_card inter_subset_right
      omega

theorem Chain.length (c : G.Chain a b w r T)
    (u : ∀ v, Free T v → v ∈ U) :
    2 * T.card ≤ Fintype.card V + U.card := by
  by_cases ne : T.Nonempty
  · obtain ⟨A,ha,fst⟩ := c.first (Subset.refl _) ne
    have h := c.space u ha (erase_subset _ _) fst
    have pa := card_pos.mpr ⟨a,(c.tight _ ha).1⟩
    have eq := card_erase_add_one ha
    unfold vol at h; omega
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty]; omega

theorem Chain.head (c : G.Chain a b w r T) (hv : 1 < Fintype.card V)
    (u : ∀ v, ¬ Free T v) (len : 2 * T.card = Fintype.card V) :
    {a} ∈ T ∧ (Fintype.card V = 2 ∨ ∃ B ∈ T, {a} ⊂ B ∧ B.card = 3 ∧
      ∀ C ∈ T, C = {a} ∨ B ⊆ C) := by
  have ne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨A,ha,fst⟩ := c.first (Subset.refl _) ne
  have no : ∀ v, Free T v → v ∈ (∅ : Finset V) := fun v h => False.elim (u v h)
  have h := c.space no ha (erase_subset _ _) fst
  simp [vol] at h
  have ha' := (c.tight _ ha).1
  have eq := card_erase_add_one ha
  have one : A = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr ha')
    (by rw [card_singleton]; omega)).symm
  subst A
  refine ⟨ha,?_⟩
  by_cases more : (T.erase {a}).Nonempty
  · right
    obtain ⟨B,hb,sec⟩ := c.first (erase_subset _ _) more
    have sub := fst B hb
    have three := steps ha (mem_erase.mp hb).2 sub no
    have hB := c.space no (mem_erase.mp hb).2
      ((erase_subset _ _).trans (erase_subset _ _)) sec
    simp [vol] at three hB
    have eq' := card_erase_add_one hb
    refine ⟨B,(mem_erase.mp hb).2,sub,by omega,fun C hc => ?_⟩
    by_cases ac : C = {a}
    · exact Or.inl ac
    right
    by_cases bc : C = B
    · rw [bc]
    · exact (sec C (mem_erase.mpr ⟨bc,mem_erase.mpr ⟨ac,hc⟩⟩)).1
  · rw [not_nonempty_iff_eq_empty.mp more,card_empty] at eq
    exact Or.inl (by omega)
end PathTSP.Net
