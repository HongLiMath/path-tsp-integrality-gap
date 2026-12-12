import PathTSP.Repairs
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}


def seam (g : Graph V E) (A : Finset V) (i : Finset E × Finset E) :=
  (Net.mk g.src g.dst).splice A i

theorem cut_net (g : Graph V E) (S : Finset V) : (Net.mk g.src g.dst).δ S = cut g S := by
  ext; simp

theorem seam_compat {i : Finset E × Finset E} (same : i.1 ∩ cut g A = i.2 ∩ cut g A) :
    (∀ S ⊆ A, seam g A i ∩ cut g S = i.1 ∩ cut g S) ∧
    (∀ S ⊆ univ \ A, seam g A i ∩ cut g S = i.2 ∩ cut g S) := by
  rw [← cut_net] at same
  simpa only [seam,cut_net] using Net.splice_agree same

theorem seam_join {Q : Finset V} {i : Finset E × Finset E}
    (same : i.1 ∩ cut g A = i.2 ∩ cut g A)
    (l : IsJoin g Q i.1) (r : IsJoin g Q i.2) : IsJoin g Q (seam g A i) := by
  intro S
  obtain ⟨p,q⟩ := seam_compat same
  have h := Net.parity_cut_split (Net.mk g.src g.dst) A S (seam g A i)
  simp only [cut_net] at h
  have m : S \ A ⊆ univ \ A := fun _ k => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp k).2⟩
  rw [h,p _ inter_subset_right,q _ m,Nat.add_mod,l,r,← Nat.add_mod]
  have eq : (Q ∩ (S ∩ A)).card + (Q ∩ (S \ A)).card = (Q ∩ S).card := by
    rw [← card_union_of_disjoint (show Disjoint (Q ∩ (S ∩ A)) (Q ∩ (S \ A)) from
      disjoint_left.mpr fun _ j k => (mem_sdiff.mp (mem_inter.mp k).2).2
        (mem_inter.mp (mem_inter.mp j).2).2)]
    congr 1
    ext e; simp only [mem_union,mem_inter,mem_sdiff];tauto
  rw [eq]

theorem meets_by_inter (J K C : Finset E) (e : J ∩ C = K ∩ C) :
    Meets J C ↔ Meets K C := by
  have u (L : Finset E) : Meets L C ↔ (L ∩ C).Nonempty := by simp [Meets,Finset.Nonempty]
  rw [u,u,e]

theorem Setup.seam_law (D : Setup g s t x u c p)
    {l q : Law (Finset E)} (h : RepairLaw g s t x u F l) (k : RepairLaw g s t x u F q)
    (hf : ∀ e ∈ F, Internal g s t x u e) (ha : Boundary g s t x u A) :
    ∃ r, RepairLaw g s t x u F r ∧
      (∀ S ⊆ A, PaysHit g l S → PaysHit g r S) ∧
      (∀ S ⊆ univ \ A, PaysHit g q S → PaysHit g r S) := by
  obtain ⟨m,hs,pl,pr⟩ := l.couple q (fun J => J ∩ cut g A) (fun J => J ∩ cut g A)
    (h.matching k hf ha)
  obtain ⟨Q,_,eq⟩ := demand g D.hk.distinct F
  refine ⟨m.push (seam g A),⟨?_,?_⟩,?_,?_⟩
  · intro J hj
    obtain ⟨i,hi,rfl⟩ := m.push_pos _ hj
    obtain ⟨a,b,e⟩ := hs i hi
    exact (eq _).mpr (seam_join e ((eq _).mp (h.par _ a)) ((eq _).mp (k.par _ b)))
  · intro e
    rw [Law.push_pr]
    by_cases a : g.src e ∈ A
    · rw [m.pr_eq (Q := fun i => e ∈ i.1) (by intros; simp [seam,Net.splice,a]),
        pl (fun K => e ∈ K)]
      exact h.dom e
    · rw [m.pr_eq (Q := fun i => e ∈ i.2) (by intros; simp [seam,Net.splice,a]),
        pr (fun K => e ∈ K)]
      exact k.dom e
  · intro S sub hit
    unfold PaysHit
    rw [Law.push_pr,m.pr_eq (Q := fun i => Meets i.1 (cut g S))
      (fun i hi => meets_by_inter _ _ _ ((seam_compat (hs i hi).2.2).1 _ sub)),
      pl (fun K => Meets K (cut g S))]
    exact hit
  · intro S sub hit
    unfold PaysHit
    rw [Law.push_pr,m.pr_eq (Q := fun i => Meets i.2 (cut g S))
      (fun i hi => meets_by_inter _ _ _ ((seam_compat (hs i hi).2.2).2 _ sub)),
      pr (fun K => Meets K (cut g S))]
    exact hit

end PathTSP
