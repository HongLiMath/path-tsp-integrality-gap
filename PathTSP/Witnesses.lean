import PathTSP.Residual
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


variable {Q Z : Finset V} {H C : Finset E}

/-- Simultaneous witnesses are sets, so a common witness is charged just once. -/
theorem witnesses (g : Graph V E) (H : Finset E) (M : Finset (Finset V)) :
    ∃ W ⊆ H, W.card ≤ M.card ∧ ∀ B ∈ M, Meets H (cut g B) → Meets W (cut g B) := by
  induction M using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | @insert A M ha ih =>
    obtain ⟨W,sub,l,r⟩ := ih
    rw [card_insert_of_not_mem ha]
    by_cases h : Meets H (cut g A)
    · obtain ⟨e,eh,ea⟩ := h
      refine ⟨insert e W,insert_subset eh sub,(card_insert_le ..).trans (Nat.add_le_add_right l _),?_⟩
      intro B hb hit
      rcases mem_insert.mp hb with rfl|m
      · exact ⟨e,mem_insert_self ..,ea⟩
      obtain ⟨i,iw,ia⟩ := r _ m hit
      exact ⟨i,mem_insert_of_mem iw,ia⟩
    · refine ⟨W,sub,by omega,?_⟩
      intro B hb hit
      rcases mem_insert.mp hb with rfl|m
      · exact (h hit).elim
      exact r _ m hit

theorem keep_inside (g : Graph V E) (sub : H ⊆ inside g A) (C : Finset E) :
    keep (C ∪ H) g.src A = keep C g.src A ∪ H := by
  ext e
  by_cases k : e ∈ H
  · simp [keep,k,(mem_inside.mp (sub k)).1]
  · simp [keep,k]

theorem pay_internal (ha : A ∈ blocks g s t x u) (sub : H ⊆ inside g A)
    (ret : ∀ B ∈ g.touches F A, Meets H (cut g B) → Meets K (cut g B)) :
    PaysAtLeast g s t x u F A (C ∪ H) (C ∪ K) := by
  constructor
  · rintro v hv ⟨e,ej,ea⟩
    rcases mem_union.mp ej with m|m
    · exact ⟨e,mem_union_left _ m,ea⟩
    obtain ⟨i,ik,ii⟩ := ret _ (mem_image_of_mem _ hv) ⟨e,m,ea⟩
    exact ⟨i,mem_union_right _ ik,ii⟩
  · rintro B _ _ (h|h|⟨e,ej,i,a⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases mem_union.mp ej with m|m
      · exact Or.inr (Or.inr ⟨e,mem_union_left _ m,i,a⟩)
      obtain ⟨l,r⟩ := mem_inside.mp (sub m)
      exact ((mem_filter.mp i).2 (block_same ha l r)).elim

variable {P : ∀ h, Anchors g s t x u c h} (d : Grid E c) (Y : ∀ h, Directions (P h) F)

theorem improve_internal (ha : A ∈ blocks g s t x u) (cs : ClosedRegion g s t x u A)
    (dis : Disjoint C (inside g A)) (sh : H ⊆ inside g A) (sk : K ⊆ inside g A)
    (ret : ∀ B ∈ g.touches F A, Meets H (cut g B) → Meets K (cut g B))
    (pr : mass c K ≤ mass c H) :
    regionCost d Y A (C ∪ K) ≤ regionCost d Y A (C ∪ H) := by
  apply cheaper d Y cs (pay_internal ha sh ret)
  have sub : keep C g.src A ⊆ C := filter_subset _ _
  rw [keep_inside _ sh,keep_inside _ sk,mass,mass,sum_union (Disjoint.mono sub sh dis),
    sum_union (Disjoint.mono sub sk dis)]
  exact add_le_add le_rfl pr

def pool (E : Type) [Fintype E] : Finset (Finset E) := insert ∅ (univ.image fun e => {e})

theorem pool_size (E : Type) [Fintype E] : (pool E).card ≤ Fintype.card E + 1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans (le_of_eq card_univ)) _)

theorem pool_iff : W ∈ pool E ↔ W.card ≤ 1 := by
  simp only [pool,mem_insert,mem_image,mem_univ,true_and]
  constructor
  · rintro (rfl|⟨e,rfl⟩) <;> simp
  · intro h
    rcases lt_or_eq_of_le h with k|k
    · exact Or.inl (card_eq_zero.mp (by omega))
    obtain ⟨e,rfl⟩ := card_eq_one.mp k
    exact Or.inr ⟨e,rfl⟩

def pairs (E : Type) [Fintype E] :=
  (pool E ×ˢ pool E).image (fun z => z.1 ∪ z.2)

theorem pair_size (E : Type) [Fintype E] : (pairs E).card ≤ (Fintype.card E + 1)^2 := by
  apply card_image_le.trans
  rw [card_product,pow_two]
  exact Nat.mul_le_mul (pool_size E) (pool_size E)

theorem in_pairs (k : W.card ≤ 2) : W ∈ pairs E := by
  rcases W.eq_empty_or_nonempty with rfl|⟨e,he⟩
  · exact mem_image.mpr ⟨(∅,∅),mem_product.mpr ⟨pool_iff.mpr (by simp),pool_iff.mpr (by simp)⟩,by simp⟩
  refine mem_image.mpr ⟨({e},W.erase e),mem_product.mpr
    ⟨pool_iff.mpr (by simp),pool_iff.mpr (by rw [card_erase_of_mem he];omega)⟩,?_⟩
  change ({e} : Finset E) ∪ W.erase e = W
  ext i;by_cases q : i = e <;> simp [q,he]

end PathTSP.DP
