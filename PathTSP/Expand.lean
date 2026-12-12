import PathTSP.Suppress
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Net

variable {V E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {a b : V} {w : E → ℝ} {r D : ℝ} {p q : Law (Finset E)}
    {A B S : Finset V} {K L J C : Finset E} {f : E}

variable {v z : V}

theorem pin_xor (hz : z ≠ v) (hv : separates v z S) :
    v ∈ flip S {v} ↔ z ∈ flip S {v} := by
  simp [flip,hz]
  unfold separates at hv; tauto

theorem Valid.expand (h : G.Valid a b w r) (hz : z ≠ v) (hd : 0 < D)
    (small : (G.along (pin v z hz)).Packing (pin v z hz a) (pin v z hz b) w r D p)
    (k : G.LocalLift v z w D p q) : G.Packing a b w r D q := by
  refine ⟨?_,k.mg,?_⟩
  · intro K hk S
    by_cases m : separates v z S
    · have e := (contraction_ready hz small k (pin_xor hz m)).1 K hk
      rw [cut_xor,inter_comm] at e
      have com := flip_count (G.δ S) (G.δ {v}) K
      rw [inter_comm (G.δ S) K,inter_comm (G.δ {v}) K] at com
      have pt := k.point K hk
      omega
    · exact (contraction_ready hz small k (not_not.mp m)).1 K hk
  · intro S sep
    by_cases m : separates v z S
    · by_cases pt : separates a b {v}
      · linarith [h.term {v} pt,k.bound S m]
      have sep' : separates a b (flip S {v}) := by
        simp only [separates,flip,mem_union,mem_sdiff] at pt sep ⊢; tauto
      have e := (contraction_ready hz small k (pin_xor hz m)).2 sep'
      rw [cut_xor] at e
      refine e.trans (mul_le_mul_of_nonneg_left (q.pr_le ?_) hd.le)
      rintro K hk ⟨i,hi,hc⟩
      rcases mem_union.mp hc with hl|hr
      · exact ⟨i,hi,(mem_sdiff.mp hl).1⟩
      · exact k.force S m K hk ⟨i,hi,(mem_sdiff.mp hr).1⟩
    · exact (contraction_ready hz small k (not_not.mp m)).2 sep

theorem Valid.collapse (h : G.Valid a b w r) (ih : G.Smaller) (hz : z ≠ v)
    (lift : ∀ {D : ℝ} {p : Law (Finset E)}, 0 < D →
      (∀ e, D * p.pr (fun L => e ∈ L) = w e) → ∃ q, G.LocalLift v z w D p q) :
    G.Solved a b w r := by
  have small : Fintype.card (↥(univ.erase v)) < Fintype.card V := by
    rw [Fintype.card_coe]; exact pin_small v
  obtain ⟨M,hM⟩ := ih (pin v z hz) small _ _ _ _ (h.along _)
  refine ⟨M,fun D hd hm => ?_⟩
  obtain ⟨p,hp⟩ := hM D hd hm
  obtain ⟨q,hq⟩ := lift hd hp.edge
  exact ⟨q,h.expand hz hd hp hq⟩

theorem Valid.isolated (h : G.Valid a b w r) (ih : G.Smaller) (hz : z ≠ v)
    (no : positive w (G.δ {v}) = ∅) : G.Solved a b w r := by
  apply h.collapse ih hz
  intro D p hd m
  have emp (K) (hk : 0 < p.w K) : K ∩ G.δ {v} = ∅ :=
    subset_empty.mp ((support_only m hd hk _).trans (by rw [no]))
  refine ⟨p,m,fun K hk => by rw [emp K hk]; rfl,fun _ _ _ => rfl,?_,?_⟩
  · rintro S _ K hk ⟨e,he,hv⟩
    have he' := mem_inter.mpr ⟨he,hv⟩
    rw [emp K hk] at he'
    contradiction
  · intro S _
    rw [val,mass_pos_set h.nn,no]
    simp only [mass,sum_empty]
    exact mul_nonneg (by norm_num) (mul_nonneg hd.le
      (sum_nonneg (fun i _ => mul_nonneg (p.nonneg i) (by dsimp; split <;> norm_num))))

end PathTSP.Net
