import PathTSP.Stitch
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Net

variable {V E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {a b : V} {w : E → ℝ} {r D : ℝ} {p q : Law (Finset E)}
    {A B S : Finset V} {K L J C : Finset E} {f : E}

theorem project_inside {A S : Finset V} (h : f ∈ G.δ A) (sep : separates a b S)
    (ha : a ∈ A) (hb : b ∈ A) :
    ∃ U, G.δ U = G.δ S ∧ separates a b (U ∩ A) ∧ f ∉ G.δ (U ∩ A) := by
  by_cases ht : f ∈ G.δ (S ∩ A)
  · refine ⟨univ \ S,G.δ_compl _,?_,?_⟩
    · simp only [separates,mem_inter,mem_sdiff,mem_univ,true_and,ha,hb,and_true] at *
      tauto
    · simp only [mem_δ,mem_inter,mem_sdiff,mem_univ,true_and] at h ht ⊢
      tauto
  · exact ⟨S,rfl,by simpa only [separates,mem_inter,ha,hb,and_true] using sep,ht⟩

theorem project_cut (h : f ∈ G.δ A) (sep : separates a b S) :
    (separates a b A ∧ f ∈ G.δ S) ∨
    ∃ B, (B = A ∨ B = univ \ A) ∧ ∃ U, G.δ U = G.δ S ∧
      separates a b (U ∩ B) ∧ f ∉ G.δ (U ∩ B) := by
  by_cases ha : separates a b A
  · by_cases hf : f ∈ G.δ S
    · exact Or.inl ⟨ha,hf⟩
    right
    let U := if G.src f ∈ S then univ \ S else S
    have eq : G.δ U = G.δ S := by unfold U; split; exact G.δ_compl _; rfl
    have out : G.src f ∉ U ∧ G.dst f ∉ U := by
      simp only [mem_δ,not_not] at hf
      by_cases e : G.src f ∈ S
      · simp [U,e,hf.mp e]
      · simp [U,e,mt hf.mpr e]
    have sep' : separates a b U := by
      unfold U; split
      · simp only [separates,mem_sdiff,mem_univ,true_and] at sep ⊢; tauto
      · exact sep
    have he (B : Finset V) : f ∉ G.δ (U ∩ B) := by simp [out.1,out.2]
    have ab : separates a b (U ∩ A) ∨ separates a b (U ∩ (univ \ A)) := by
      simp only [separates,mem_inter,mem_sdiff,mem_univ,true_and] at sep' ⊢; tauto
    rcases ab with l|r
    · exact ⟨A,Or.inl rfl,U,eq,l,he _⟩
    · exact ⟨_,Or.inr rfl,U,eq,r,he _⟩
  · right
    have ab := not_not.mp ha
    by_cases ha : a ∈ A
    · exact ⟨A,Or.inl rfl,project_inside h sep ha (ab.mp ha)⟩
    · have h' : f ∈ G.δ (univ \ A) := by rw [G.δ_compl]; exact h
      exact ⟨_,Or.inr rfl,project_inside h' sep (by simp [ha]) (by simp [mt ab.mpr ha])⟩

theorem Side.project (hp : G.Side A a b w r D p) (hd : 0 < D)
    (hf : f ∈ G.δ A) (he : G.val w A = 2*w f)
    (sep : separates a b (S ∩ A)) (out : f ∉ G.δ (S ∩ A))
    (matchPr : ∀ T ⊆ A, q.pr (fun L => Meets L (G.δ T)) = p.pr (fun L => Meets L (G.δ T)))
    (par : ∀ K, 0 < q.w K → G.Eul K)
    (marg : ∀ e, D*q.pr (fun K => e ∈ K) = w e) :
    r ≤ D * q.pr (fun K => Meets K (G.δ S)) := by
  have st : S ∩ A ⊆ A := inter_subset_right
  have h₁ := hp.hits st sep
  rw [← matchPr _ st] at h₁
  have star : ∀ K, 0 < q.w K → Star (G.δ A) f K := by
    let pack : G.Packing a a w 0 D q := ⟨par,marg,fun _ h => False.elim (h Iff.rfl)⟩
    exact fun K h => pack.tight hd hf he K h
  refine h₁.trans (mul_le_mul_of_nonneg_left (q.pr_le ?_) hd.le)
  intro K hk hm
  obtain ⟨e,hk',hn⟩ := (star K hk).internal hf out (par K hk _) hm
  obtain ⟨hi,hc⟩ := mem_inter.mp hk'
  refine ⟨e,hi,?_⟩
  simp only [mem_δ,mem_inter] at hc hn ⊢
  tauto

end PathTSP.Net
