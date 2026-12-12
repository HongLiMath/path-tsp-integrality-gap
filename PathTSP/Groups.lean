import PathTSP.Joint
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}


def hubEdges (g : Graph V E) (s t : V) (x u c : E → ℝ) (h : ℝ) :=
  (univ \ Interblock g s t x u) ∪ Graph.cheap c h

abbrev Hubs (g : Graph V E) (s t : V) (x u c : E → ℝ) (h : ℝ) :=
  ↥(g.parts (hubEdges g s t x u c h))

def budget (g : Graph V E) (s t : V) (x u : E → ℝ) (A : Finset V) : ℝ :=
  if s ∈ A ∨ t ∈ A then 2 else cap g (x+u) A / 2

theorem budget_mid (m : Window g s t x u A L) :
    budget g s t x u A = cap g (x+u) A / 2 := by
  have sn : s ∉ A := fun h => disjoint_left.mp m.mid.disj h m.mid.left
  have tn : t ∉ A := fun h => m.mid.right (mem_union_left _ h)
  simp [budget,sn,tn]

theorem Setup.gain_mid (D : Setup g s t x u c p) (m : Window g s t x u A L) :
    gain g x (budget g s t x u) A = cap g u A / 2 := by
  have k := (m.mid.balance D.hk D.witness).1
  rw [gain,budget_mid m]
  unfold slack at k;linarith

theorem gain_single (v : V) (hv : v = s ∨ v = t) :
    gain g x (budget g s t x u) {v} = 1 := by
  have e : inside g {v} = ∅ := by
    ext i
    simp
    intro h
    exact fun k => g.ne i (h.trans k.symm)
  have a : s ∈ ({v}:Finset V) ∨ t ∈ ({v}:Finset V) := by
    simpa only [mem_singleton,eq_comm] using hv
  rw [gain,budget,if_pos a,e];norm_num [mass]

theorem Setup.gain_nn (D : Setup g s t x u c p) (ha : A ∈ blocks g s t x u) :
    0 ≤ gain g x (budget g s t x u) A := by
  rcases D.cases ha with rfl|rfl|⟨L,m⟩
  · rw [gain_single s (Or.inl rfl)];norm_num
  · rw [gain_single t (Or.inr rfl)];norm_num
  · rw [D.gain_mid m];exact div_nonneg (mass_nonneg (fun i => (D.witness.1 i).1) _) (by norm_num)

theorem Setup.gain_edge (D : Setup g s t x u c p) {e : E}
    (hu : 0 < u e) (he : g.src e = v ∨ g.dst e = v) :
    u e ≤ 2 * gain g x (budget g s t x u) (block g s t x u v) := by
  have hc := (D.witness.1 e).2
  rcases D.cases (block_in g s t x u v) with eq|eq|⟨L,m⟩
  · rw [eq,gain_single s (Or.inl rfl)];linarith
  · rw [eq,gain_single t (Or.inr rfl)];linarith
  · rw [D.gain_mid m]
    obtain ⟨S,hn,cross,cap,_⟩ := D.witness.2.2 e hu
    have ex : e ∈ cut g (block g s t x u v) := by
      rw [mem_cut,block_mem,block_mem]
      intro same
      apply mem_cut.mp cross
      rcases he with h|h
      · rw [h] at same ⊢
        exact same.mp (fun _ _ _ => Iff.rfl) S hn cap
      · rw [h] at same ⊢
        exact (same.mpr (fun _ _ _ => Iff.rfl) S hn cap).symm
    have val : u e ≤ mass u (cut g (block g s t x u v)) :=
      single_le_sum (fun j _ => (D.witness.1 j).1) ex
    unfold PathTSP.cap;linarith

variable {h : ℝ}

theorem Setup.link_block (D : Setup g s t x u c p) (same : SameBlock g s t x u v z) :
    g.Linked (hubEdges g s t x u c h) v z := by
  by_cases e : v = z
  · rw [e];exact Graph.Linked.refl _ _ _
  obtain ⟨i,k⟩ := D.complete v z e
  have inside : Internal g s t x u i := by
    unfold Internal
    rcases k with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r];exact same
    · rw [l,r];exact fun S n k => (same S n k).symm
  have hi : i ∈ hubEdges g s t x u c h :=
    mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,fun m => (mem_filter.mp m).2 inside⟩)
  have y := g.edge hi
  rcases k with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r] at y;exact y
  · rw [l,r] at y;exact y.symm

theorem link_steps (link : g.Linked (hubEdges g s t x u c h) v z) :
    Relation.ReflTransGen (GroupStep g s t x u c h) v z := by
  let R := GroupStep g s t x u c h
  let S := univ.filter (Relation.ReflTransGen R v)
  have e (w) : w ∈ S ↔ Relation.ReflTransGen R v w := by simp [S]
  have clos : g.Closed (hubEdges g s t x u c h) S := by
    intro i hi
    rw [e,e]
    have step : R (g.src i) (g.dst i) ∧ R (g.dst i) (g.src i) := by
      rcases mem_union.mp hi with u|u
      · have inn : Internal g s t x _ i := of_not_not (fun n =>
          (mem_sdiff.mp u).2 (mem_filter.mpr ⟨mem_univ _,n⟩))
        exact ⟨Or.inl inn,Or.inl (fun A n t => (inn A n t).symm)⟩
      · exact ⟨Or.inr ⟨i,(mem_filter.mp u).2,Or.inl ⟨rfl,rfl⟩⟩,
          Or.inr ⟨i,(mem_filter.mp u).2,Or.inr ⟨rfl,rfl⟩⟩⟩
    exact ⟨fun k => k.tail step.1,fun k => k.tail step.2⟩
  exact (e z).mp ((link _ clos).mp ((e v).mpr .refl))

end PathTSP
