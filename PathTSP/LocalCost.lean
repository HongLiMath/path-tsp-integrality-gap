import PathTSP.Region
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


def Agree (g : Graph V E) (S : Finset V) (J K : Finset E) :=
  ∀ e, g.src e ∈ S ∨ g.dst e ∈ S → (e ∈ J ↔ e ∈ K)

theorem Agree.symm (a : Agree g S J K) : Agree g S K J := fun e h => (a e h).symm

theorem incident {e : E} (m : e ∈ cut g A) : g.src e ∈ A ∨ g.dst e ∈ A := by
  rw [mem_cut] at m;tauto

theorem Agree.pay (a : Agree g S J K) (cs : ClosedRegion g s t x u S)
    (hf : ∀ e ∈ F, Internal g s t x u e) : PaysAtLeast g s t x u F S J K := by
  constructor
  · rintro v vs ⟨e,ej,h⟩
    have sub := (block_part_subset hf (block_in g s t x u v) (block_self ..)).trans
      (cs.contains (block_in ..) (block_self ..) vs)
    exact ⟨e,(a e ((incident h).imp (@sub _) (@sub _))).mp ej,h⟩
  · rintro A _ sub (h|h|⟨e,ej,i,k⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨e,(a e (k.imp (@sub _) (@sub _))).mp ej,i,k⟩)

theorem Agree.keep_eq (a : Agree g S J K) : keep J g.src S = keep K g.src S := by
  ext e
  by_cases h : g.src e ∈ S
  · simp [keep,h,a e (Or.inl h)]
  · simp [keep,h]

variable {P : ∀ h, Anchors g s t x u c h} (d : Grid E c) (Y : ∀ h, Directions (P h) F)

theorem Agree.eq (a : Agree g S J K) (cs : ClosedRegion g s t x u S)
    (hf : ∀ e ∈ F, Internal g s t x u e) : regionCost d Y S J = regionCost d Y S K := by
  apply le_antisymm
  · apply cheaper d Y cs (a.symm.pay cs hf);rw [a.keep_eq]
  · apply cheaper d Y cs (a.pay cs hf);rw [a.keep_eq]

theorem decomp (la : L ⊆ A) (ar : A ⊆ R) :
    R \ L = (A \ L) ∪ (R \ A) ∧ Disjoint (A \ L) (R \ A) := by
  constructor
  · ext v
    have : v ∈ L → v ∈ A := @la v
    have : v ∈ A → v ∈ R := @ar v
    simp only [mem_sdiff,mem_union]
    by_cases h : v ∈ A
    · simp [h,ar h]
    · have k : v ∉ L := fun a => h (la a)
      simp [h,k]
  · exact disjoint_left.mpr (fun _ i j => (mem_sdiff.mp j).2 (mem_sdiff.mp i).1)

theorem region_split (b : Between g s t x u L R A) (J : Finset E) :
    regionCost d Y (R \ L) J = regionCost d Y (A \ L) J + regionCost d Y (R \ A) J := by
  obtain ⟨e,w⟩ := decomp b.2.1.1 b.2.2.1
  rw [e,region_sum d Y w]

theorem seam_cost (m : Interval g s t x u L R) (b : Between g s t x u L R A)
    (hf : ∀ e ∈ F, Internal g s t x u e) (same : J ∩ cut g A = K ∩ cut g A) :
    regionCost d Y (R \ L) (seam g A (J,K)) =
      regionCost d Y (A \ L) J + regionCost d Y (R \ A) K := by
  have eq (e) (ce : e ∈ cut g A) : e ∈ J ↔ e ∈ K := by
    have a : e ∈ J ∩ cut g A ↔ e ∈ K ∩ cut g A := by rw [same]
    simpa [ce] using a
  have l : Agree g (A \ L) (seam g A (J,K)) J := by
    intro e i
    by_cases a : g.src e ∈ A
    · simp [seam,Net.splice,a]
    · have y := (mem_sdiff.mp (i.resolve_left (fun x => a (mem_sdiff.mp x).1))).1
      simp [seam,Net.splice,a,eq e (mem_cut.mpr (by tauto))]
  have r : Agree g (R \ A) (seam g A (J,K)) K := by
    intro e i
    by_cases a : g.src e ∈ A
    · have y := (mem_sdiff.mp (i.resolve_left (fun x => (mem_sdiff.mp x).2 a))).2
      simp [seam,Net.splice,a,eq e (mem_cut.mpr (by tauto))]
    · simp [seam,Net.splice,a]
  rw [region_split d Y b,l.eq d Y (m.split b).1.closed hf,r.eq d Y (m.split b).2.closed hf]

end PathTSP.DP
