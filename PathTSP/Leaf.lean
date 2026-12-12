import PathTSP.Choice
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


variable {Q : Finset V} {C H : Finset E} {P : ∀ h, Anchors g s t x u c h}
    (d : Grid E c) (Y : ∀ h, Directions (P h) F) (o : JoinSolver g c)

def leaves (o : JoinSolver g c) (Q L R : Finset V) (α β : Finset E) : Finset (Finset E) :=
  if Compat g L R α β then
    ((pairs E).filter fun W => W ⊆ inside g (R \ L)).biUnion
      fun W => trial (R \ L) Q (α ∪ β) W o
  else ∅

theorem leaves_size (Q L R : Finset V) (α β : Finset E) :
    (leaves o Q L R α β).card ≤ (Fintype.card E + 1)^2 := by
  unfold leaves
  split
  · apply card_biUnion_le.trans
    refine (sum_le_sum (g := fun _ => 1) fun w _ => trial_size ..).trans ?_
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact (card_filter_le ..).trans (pair_size E)
  · simp

theorem leaves_valid (leaf : ¬ ∃ A, Between g s t x u L R A)
    (h : J ∈ leaves o Q L R α β) : Cell g s t x u Q L R α β J := by
  unfold leaves at h
  split at h
  · rename_i k
    obtain ⟨W,hw,i⟩ := mem_biUnion.mp h
    have ds := (border_disj g L R).mono_left k.sub
    obtain ⟨par,K,sub,rfl⟩ := trial_valid o ds (mem_filter.mp hw).2 i
    have dis := (border_disj g L R).mono_right sub
    rw [disjoint_union_left] at dis
    refine ⟨?_,?_,fun S b => (leaf ⟨S,b⟩).elim,par⟩
    · rw [union_inter_distrib_right,k.1,disjoint_iff_inter_eq_empty.mp dis.1.symm,union_empty]
    · rw [union_inter_distrib_right,k.2,disjoint_iff_inter_eq_empty.mp dis.2.symm,union_empty]
  · simp at h

theorem leaves_cover (m : Interval g s t x u L R)
    (ha : R \ L ∈ blocks g s t x u) (hf : ∀ e ∈ F, Internal g s t x u e)
    (small : (g.touches F (R \ L)).card ≤ 2)
    (j : Cell g s t x u Q L R α β J) :
    ∃ K ∈ leaves o Q L R α β, regionCost d Y (R \ L) K ≤ regionCost d Y (R \ L) J := by
  let H := J ∩ inside g (R \ L)
  have hs : H ⊆ inside g (R \ L) := inter_subset_right
  obtain ⟨W,ws,wc,hit⟩ := witnesses g H (g.touches F (R \ L))
  have ds := (border_disj g L R).mono_left j.compat.sub
  have par : LocalParity g (R \ L) Q (α ∪ β ∪ H) := j.localize.parity j.2.2.2
  obtain ⟨K,ks,wk,h,l⟩ := trial_cover o ds hs ws par
  rw [leaves,if_pos j.compat]
  refine ⟨_,mem_biUnion.mpr ⟨W,mem_filter.mpr ⟨in_pairs (wc.trans small),ws.trans hs⟩,h⟩,?_⟩
  rw [j.localize.eq d Y m.closed hf]
  apply improve_internal d Y ha m.closed ds hs ks _ l
  intro B b e
  obtain ⟨a,aw,aa⟩ := hit B b e
  exact ⟨a,wk aw,aa⟩

def Table (E : Type) := Finset E → Finset E → Finset (Finset E)

def Optimal (Q L R : Finset V) (f : Table E) :=
  ∀ α β, Best (Cell g s t x u Q L R α β) (regionCost d Y (R \ L)) (f α β)

def leafTable (Q L R : Finset V) : Table E :=
  fun α β => scan (leaves o Q L R α β) (regionCost d Y (R \ L))

theorem leaf_best (D : Setup g s t x u c p) (m : Interval g s t x u L R)
    (leaf : ¬ ∃ A, Between g s t x u L R A) (hf : ∀ e ∈ F, Internal g s t x u e)
    (small : ∀ A ∈ blocks g s t x u, (g.touches F A).card ≤ 2) (Q : Finset V) :
    Optimal d Y Q L R (leafTable d Y o Q L R) := by
  have ha := m.leaf D leaf
  exact fun _ _ => scan_best (fun _ h => leaves_valid o leaf h)
    fun _ j => leaves_cover d Y o m ha hf (small _ ha) j

end PathTSP.DP
