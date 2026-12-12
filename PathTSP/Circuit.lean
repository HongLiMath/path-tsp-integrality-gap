import PathTSP.Upper
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Cycles
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t v a b : V} {K J L : Finset E} {e f : E} {w : E → ℝ} {A : Finset V}


/-- A nonempty connected 2-regular subgraph on its support.
Two distinct parallel labels are allowed. -/
structure Cycle (g : Graph V E) (K : Finset E) : Prop where
  nonempty : K.Nonempty
  connected : ∀ e ∈ K, ∀ f ∈ K, g.Linked K (g.src e) (g.src f)
  degree : ∀ v : V, (K ∩ cut g {v}).Nonempty → (K ∩ cut g {v}).card = 2

structure Circuit (g : Graph V E) (K : Finset E) : Prop where
  nonempty : K.Nonempty
  even : EvenCuts g K
  least : ∀ J ⊆ K, J.Nonempty → EvenCuts g J → J = K

theorem flip_sub (p : J ⊆ K) (q : L ⊆ K) : flip J L ⊆ K := by
  intro i m
  rcases mem_union.mp m with z|z
  · exact p (mem_sdiff.mp z).1
  exact q (mem_sdiff.mp z).1

theorem link_route (h : g.Linked K a b) : ∃ J ⊆ K, Route g J a b := by
  let S := univ.filter fun z => ∃ J ⊆ K, Route g J a z
  have hi : ∀ z, z ∈ S ↔ ∃ J ⊆ K, Route g J a z := by simp [S]
  have ma : a ∈ S := (hi a).mpr ⟨∅,empty_subset _,by intro A;simp [separates]⟩
  refine (hi b).mp ((h S ?_).mp ma)
  intro i hi'
  rw [hi,hi]
  constructor
  · rintro ⟨J,m,p⟩
    exact ⟨_,flip_sub m (singleton_subset_iff.mpr hi'),p.trans (route_edge g i)⟩
  rintro ⟨J,m,p⟩
  exact ⟨_,flip_sub m (singleton_subset_iff.mpr hi'),p.trans (route_edge g i).symm⟩

theorem Circuit.connected (h : Circuit g K) (e : E) (m : e ∈ K) (f : E) (p : f ∈ K) :
    g.Linked K (g.src e) (g.src f) := by
  let S := g.part K (g.src e)
  let J := K.filter fun i => g.src i ∈ S
  have ne : J.Nonempty := ⟨e,mem_filter.mpr ⟨m,Graph.part_mem.mpr (.refl _ _ _)⟩⟩
  have u : EvenCuts g J := by
    intro T
    have eq : J ∩ cut g T = K ∩ cut g (T ∩ S) := by
      ext i
      simp only [J,mem_inter,mem_filter,mem_cut]
      by_cases k : i ∈ K
      · rw [show g.src i ∈ S ↔ g.dst i ∈ S from g.part_closed _ _ _ k]
        tauto
      simp [k]
    rw [eq]
    exact h.even _
  have x : f ∈ J := (h.least J (filter_subset ..) ne u).symm ▸ p
  exact Graph.part_mem.mp (mem_filter.mp x).2

theorem one_end (hx : e ∈ cut g {v}) :
    ∃ a, v ≠ a ∧ Route g {e} v a ∧
      ∀ A : Finset V, (e ∈ cut g A ↔ ¬ (v ∈ A ↔ a ∈ A)) := by
  obtain ⟨z,q⟩ := enter hx
  rcases q with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,g.ne _,route_edge _ _,fun _ => mem_cut⟩
  refine ⟨_,(g.ne _).symm,(route_edge _ _).symm,fun A => ?_⟩
  rw [mem_cut,iff_comm (a:=g.src e ∈ A)]

theorem second_edge (h : EvenCuts g K) (m : e ∈ K ∩ cut g A) :
    ∃ f ∈ K ∩ cut g A, f ≠ e := by
  have p := card_pos.mpr (show (K ∩ cut g A).Nonempty from ⟨e,m⟩)
  have q := h A
  have r := card_erase_add_one m
  obtain ⟨f,k⟩ := card_pos.mp (show 0 < ((K ∩ cut g A).erase e).card by omega)
  exact ⟨_,(mem_erase.mp k).2,(mem_erase.mp k).1⟩


theorem Circuit.degree (h : Circuit g K) (v : V) (n : (K ∩ cut g {v}).Nonempty) :
    (K ∩ cut g {v}).card = 2 := by
  obtain ⟨e,m⟩ := n
  obtain ⟨ke,he⟩ := mem_inter.mp m
  obtain ⟨a,va,ra,ea⟩ := one_end he
  let L := K \ cut g {v}
  let S := g.part L a
  have ma : a ∈ S := Graph.part_mem.mpr (.refl _ _ _)
  have nv : v ∉ S := by
    have cl : g.Closed L {v} := fun i mi => of_not_not
      (fun k => (mem_sdiff.mp mi).2 (mem_cut.mpr k))
    intro k
    exact va (mem_singleton.mp ((Graph.part_mem.mp k _ cl).mpr (mem_singleton_self _))).symm
  have me : e ∈ cut g S := (ea S).mpr fun k => nv (k.mpr ma)
  obtain ⟨f,mf,ne⟩ := second_edge h.even (mem_inter.mpr ⟨ke,me⟩)
  obtain ⟨kf,sf⟩ := mem_inter.mp mf
  have hf : f ∈ cut g {v} := by
    by_contra z
    exact mem_cut.mp sf (g.part_closed L a f (mem_sdiff.mpr ⟨kf,z⟩))
  obtain ⟨b,_,rb,eb⟩ := one_end hf
  have mb : b ∈ S := of_not_not fun z => (eb S).mp sf (iff_of_false nv z)
  obtain ⟨J,sub,p⟩ := link_route (Graph.part_mem.mp mb)
  let T := flip (flip {e} J) {f}
  have k : T ⊆ K := flip_sub (flip_sub (singleton_subset_iff.mpr ke)
    (sub.trans sdiff_subset)) (singleton_subset_iff.mpr kf)
  have y : EvenCuts g T := by
    intro A
    simpa [T,separates] using ((ra.trans p).trans rb.symm A)
  have pair : T ∩ cut g {v} = {e,f} := by
    ext i
    by_cases t : i ∈ cut g {v}
    · have nj : i ∉ J := fun z => (mem_sdiff.mp (sub z)).2 t
      by_cases r : i = e
      · subst i;simp [T,flip,nj,he,ne.symm]
      simp [T,flip,nj,t,r]
    have r : i ≠ e := fun eq => t (eq.symm ▸ he)
    have s : i ≠ f := fun eq => t (eq.symm ▸ hf)
    simp [t,r,s]
  have nt : T.Nonempty := ⟨e,(mem_inter.mp (show e ∈ T ∩ cut g {v} by simp [pair])).1⟩
  rw [← h.least T k nt y,pair]
  simp [ne.symm]

theorem extract (k : EvenCuts g K) (h : K.Nonempty) : ∃ J ⊆ K, Circuit g J := by
  let D := K.powerset.filter fun L => L.Nonempty ∧ EvenCuts g L
  have m : D.Nonempty := ⟨K,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h,k⟩⟩
  obtain ⟨J,mj,mn⟩ := exists_min_image D Finset.card m
  obtain ⟨u,t,y⟩ := mem_filter.mp mj
  have j := mem_powerset.mp u
  exact ⟨J,j,t,y,fun L q z r => eq_of_subset_of_card_le q
    (mn L (mem_filter.mpr ⟨mem_powerset.mpr (q.trans j),z,r⟩))⟩

theorem Circuit.cycle (h : Circuit g K) : Cycle g K :=
  ⟨h.nonempty,h.connected,h.degree⟩

end PathTSP.Cycles
