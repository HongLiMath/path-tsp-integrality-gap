import PathTSP.Leaf
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


variable {Q : Finset V} {P : ∀ h, Anchors g s t x u c h}
    (d : Grid E c) (Y : ∀ h, Directions (P h) F) {l r : Table E}

/-- Merge only two cached answers having the same edge label. -/
def branches (g : Graph V E) (A : Finset V) (l r : Table E) (α β : Finset E) :=
  (cut g A).biUnion fun e => ((l α {e}) ×ˢ (r {e} β)).image (seam g A)

theorem branches_size (bl : Optimal d Y Q L A l) (br : Optimal d Y Q A R r)
    (α β : Finset E) : (branches g A l r α β).card ≤ Fintype.card E := by
  apply card_biUnion_le.trans
  refine (sum_le_sum (g := fun _ => 1) fun e _ => ?_).trans ?_
  · apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul (bl ..).small (br ..).small
  · simpa using card_le_univ (cut g A)

theorem branches_valid (D : Setup g s t x u c p) (b : Between g s t x u L R A)
    (bl : Optimal d Y Q L A l) (br : Optimal d Y Q A R r)
    (h : J ∈ branches g A l r α β) : Cell g s t x u Q L R α β J := by
  obtain ⟨e,_,h⟩ := mem_biUnion.mp h
  obtain ⟨⟨U,W⟩,i,rfl⟩ := mem_image.mp h
  obtain ⟨j,k⟩ := mem_product.mp i
  exact Cell.merge D b ((bl α {e}).sound U j) ((br {e} β).sound W k) (card_singleton _)

theorem branches_cover (m : Interval g s t x u L R) (b : Between g s t x u L R A)
    (hf : ∀ e ∈ F, Internal g s t x u e)
    (bl : Optimal d Y Q L A l) (br : Optimal d Y Q A R r)
    (j : Cell g s t x u Q L R α β J) :
    ∃ K ∈ branches g A l r α β, regionCost d Y (R \ L) K ≤ regionCost d Y (R \ L) J := by
  obtain ⟨e,eq⟩ := card_eq_one.mp (j.2.2.1 _ b)
  have ec := (mem_inter.mp (show e ∈ J ∩ cut g A from eq.symm ▸ mem_singleton_self _)).2
  obtain ⟨a,k⟩ := j.restrict b
  rw [eq] at a k
  obtain ⟨U,u,lu⟩ := (bl ..).covers _ a
  obtain ⟨W,w,lw⟩ := (br ..).covers _ k
  have same := ((bl ..).sound _ u).2.1.trans ((br ..).sound _ w).1.symm
  refine ⟨_,mem_biUnion.mpr ⟨e,ec,mem_image.mpr ⟨(U,W),mem_product.mpr ⟨u,w⟩,rfl⟩⟩,?_⟩
  rw [seam_cost d Y m b hf same,region_split d Y b]
  exact add_le_add lu lw

def branchTable (L A R : Finset V) (l r : Table E) : Table E :=
  fun α β => scan (branches g A l r α β) (regionCost d Y (R \ L))

theorem branch_best (D : Setup g s t x u c p) (m : Interval g s t x u L R)
    (b : Between g s t x u L R A) (hf : ∀ e ∈ F, Internal g s t x u e)
    (bl : Optimal d Y Q L A l) (br : Optimal d Y Q A R r) :
    Optimal d Y Q L R (branchTable d Y L A R l r) :=
  fun _ _ => scan_best (fun _ h => branches_valid d Y D b bl br h)
    fun _ j => branches_cover d Y m b hf bl br j

end PathTSP.DP
