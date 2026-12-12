import PathTSP.Basic

open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {E : Type} [Fintype E]

def Covers (C : Finset (Finset E)) (x : E → ℝ)
    (p : E → ℕ) (B : Finset E) (u : E → ℝ) : Prop :=
  (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
  (∀ S ∈ C, S ⊆ B → 2 ≤ mass (x+u) S) ∧
  ∀ i ∈ B, 0 < u i → ∃ S ∈ C, S ⊆ B ∧ i ∈ S ∧
    mass (x+u) S = 2 ∧ ∀ j ∈ S, p i ≤ p j

theorem greedy_exists (C : Finset (Finset E)) (x : E → ℝ) (p : E → ℕ)
    (lower : ∀ S ∈ C, 1 ≤ mass x S) (B : Finset E) :
    ∃ u, Covers C x p B u := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases hb : B.Nonempty
    · obtain ⟨i, hi, first⟩ := Finset.exists_min_image B p hb
      obtain ⟨u,hu,hcov,hwin⟩ := ih (B.erase i) (erase_ssubset hi)
      let D := C.filter fun S => S ⊆ B ∧ i ∈ S
      let f := fun S : Finset E => 2 - mass x S - mass u (S.erase i)
      let R := insert (0 : ℝ) (D.image f)
      let m := R.max' (by exact ⟨0, mem_insert_self ..⟩)
      have h0 : 0 ≤ m := le_max' R 0 (mem_insert_self ..)
      have hm : m ∈ R := max'_mem .. 
      have h1 : m ≤ 1 := by
        rcases mem_insert.mp hm with he | hmem
        · exact he.le.trans zero_le_one
        obtain ⟨S,hS,hf⟩ := mem_image.mp hmem
        rw [← hf]
        unfold f
        linarith [lower S (mem_filter.mp hS).1,
          mass_nonneg (fun j => (hu j).1) (S.erase i)]
      let v := Function.update u i m
      have outside : ∀ S : Finset E, i ∉ S → mass v S = mass u S := by
        intro S hs
        apply sum_congr rfl
        intro j hj
        exact Function.update_of_ne (fun h : j = i => hs (h ▸ hj)) _ _
      have at_i : ∀ S : Finset E, i ∈ S → mass (x+v) S = 2 - f S + m := by
        intro S hs
        rw [mass_add, show mass v S = mass v (S.erase i) + v i from
          (sum_erase_add _ _ hs).symm, outside _ (not_mem_erase i S)]
        simp only [v, Function.update_self, f]
        ring
      refine ⟨v, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst j
          simpa [v] using And.intro h0 h1
        · simpa [v,hj] using hu j
      · intro S hS hB
        by_cases hs : i ∈ S
        · have hle : f S ≤ m :=
            le_max' R _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hS,hB,hs⟩)))
          rw [at_i S hs]
          linarith
        · have hOld := hcov S hS (subset_erase.mpr ⟨hB,hs⟩)
          rw [mass_add, outside S hs, ← mass_add]
          exact hOld
      · intro j hj hpos
        by_cases he : j = i
        · subst j
          have hm' : 0 < m := by simpa [v] using hpos
          obtain ⟨S,hS,hf⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left (ne_of_gt hm'))
          obtain ⟨hs,hsub,hin⟩ := mem_filter.mp hS
          refine ⟨S,hs,hsub,hin,?_,fun k hk => first k (hsub hk)⟩
          rw [at_i S hin,hf]
          ring
        · have up : 0 < u j := by simpa [v,he] using hpos
          obtain ⟨S,hs,hsub,hin,ht,ho⟩ := hwin j (mem_erase.mpr ⟨he,hj⟩) up
          have hn : i ∉ S := fun h => not_mem_erase i B (hsub h)
          refine ⟨S,hs,hsub.trans (erase_subset ..),hin,?_,ho⟩
          rw [mass_add,outside S hn,← mass_add,ht]
    · rw [not_nonempty_iff_eq_empty.mp hb]
      refine ⟨0,by simp,?_,by simp⟩
      intro S hS hsub
      have := lower S hS
      have he : S = ∅ := subset_empty.mp hsub
      simp [he,mass] at this
      linarith

variable {V : Type} [Fintype V] {g : Graph V E} {s t : V} {x : E → ℝ}

def Witnessed (g : Graph V E) (s t : V) (x u : E → ℝ) (p : E → ℕ) : Prop :=
  (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
  (∀ S, proper S → 2 ≤ cap g (x+u) S) ∧
  ∀ i, 0 < u i → ∃ S, Narrow g s t x S ∧ i ∈ cut g S ∧
      cap g (x+u) S = 2 ∧ ∀ j ∈ cut g S, p i ≤ p j

theorem HK.witnessed (h : HK g s t x) (p : E → ℕ) :
    ∃ u, Witnessed g s t x u p := by
  let C := (univ.filter (Narrow g s t x)).image (cut g)
  have lower : ∀ S ∈ C, 1 ≤ mass x S := by
    intro S hS
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    have ha := (mem_filter.mp hA).2
    have val := h.cuts A (proper_of_in_out ha.1 ha.2.1)
    unfold cap at val
    split at val <;> linarith
  obtain ⟨u,hu,hcov,hw⟩ := greedy_exists C x p lower univ
  refine ⟨u,hu,?_,?_⟩
  · intro S hS
    have old := h.cuts S hS
    by_cases hbig : 2 ≤ cap g x S
    · unfold cap at *
      rw [mass_add]
      exact le_add_of_le_of_nonneg hbig (mass_nonneg (fun i => (hu i).1) _)
    have sep : separates s t S := by
      by_contra hn
      rw [if_neg hn] at old
      exact hbig old
    apply hcov _ _ (subset_univ _)
    by_cases hs : s ∈ S
    · have ht : t ∉ S := fun ht => sep (iff_of_true hs ht)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ S, hs, ht, lt_of_not_ge hbig⟩)
    · have ht : t ∈ S := by
        by_contra hn
        exact sep (iff_of_false hs hn)
      have hneg : Narrow g s t x (univ \ S) :=
        ⟨by simp [hs], by simp [ht], by simpa [cap,cut_complement] using lt_of_not_ge hbig⟩
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hneg⟩,cut_complement g S⟩
  · intro i hi
    obtain ⟨S,hS,_,hin,ht,ho⟩ := hw i (mem_univ _) hi
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    exact ⟨A,(mem_filter.mp hA).2,hin,ht,ho⟩

end PathTSP
