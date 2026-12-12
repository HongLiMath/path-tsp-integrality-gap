import PathTSP.Actual
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}


structure Minimum {I : Type} (P : I → Prop) (f : I → ℝ) (i : I) : Prop where
  valid : P i
  le : ∀ j, P j → f i ≤ f j

theorem attain {I : Type} [Fintype I] {P : I → Prop} (f : I → ℝ)
    (ex : ∃ i, P i) : ∃ i, Minimum P f i := by
  obtain ⟨j,hj⟩ := ex
  obtain ⟨i,hi,m⟩ := exists_min_image (univ.filter P) f ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  exact ⟨i,(mem_filter.mp hi).2,fun _ h => m _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

def treeObj (d : Grid E c) (P : ∀ h, Anchors g s t x u c h) :=
  treeScore g d (budget g s t x u) (fun h => (P h).set)
def repairObj (d : Grid E c) {P : ∀ h, Anchors g s t x u c h}
    (R : ∀ h, Directions (P h) F) := repairScore d (fun J h => (R h).score J)

theorem Setup.candidates (D : Setup g s t x u c p) : ∃ T, Candidate g (blocks g s t x u) T := by
  obtain ⟨l,_,hp⟩ := D.tree_law
  obtain ⟨t,h,_,_⟩ := restrict_law l _ hp
  exact ⟨_,h ∅⟩

theorem Setup.admissible (D : Setup g s t x u c p) (ht : Candidate g (blocks g s t x u) T) :
    ∃ J, Admissible g s t x u (forest g s t x u T) J := by
  obtain ⟨_,f,h,_⟩ := D.repairs ht
  exact ⟨_,h ∅⟩

theorem Setup.cost_bound (D : Setup g s t x u c p)
    (d : Grid E c) (P : ∀ h, Anchors g s t x u c h)
    (ht : Minimum (Candidate g (blocks g s t x u)) (treeObj d P) T)
    (R : ∀ h, Directions (P h) (forest g s t x u T))
    (hj : Minimum (Admissible g s t x u (forest g s t x u T)) (repairObj d R) J) :
    ∃ B : Finset E, g.count ((forest g s t x u T ∪ J) ∪ B) = 1 ∧
      2 * (mass c (forest g s t x u T) + mass c J + 2 * mass c B) ≤ 3 * cost c x := by
  letI : Nonempty V := ⟨s⟩
  let F := forest g s t x u T
  have hf : ∀ e ∈ F, Internal g s t x u e := fun _ h => forest_internal h
  obtain ⟨l,mg,hp⟩ := D.tree_law
  obtain ⟨tu,good,_,pr⟩ := restrict_law l _ hp
  have marg (e) : l.pr (fun i => e ∈ tu i) = x e := (pr (fun j => e ∈ j)).trans (mg e)
  obtain ⟨q,f,ok,dom,hit⟩ := D.repairs ht.valid
  exact two_stage_bound d (budget g s t x u) (fun h => (P h).set) D.nn l tu marg
    (fun h _ => (P h).pays D) T (Interblock g s t x u) ht.valid.conn
    (fun i => ht.le (tu i) (good i)) q f dom
    (fun J h => (R h).score J)
    (fun h _ => (R h).certificate D ht.valid hf (fun _ ha => block_sub ha _) q f ok dom hit)
    J (fun i => hj.le (f i) (ok i))
    (fun h _ => (R h).actual hj.valid hf (fun _ ha => ht.valid.at_most_two ha (block_sub ha _)))
    D.complete

theorem Setup.multigraph (D : Setup g s t x u c p) :
    ∃ F J B : Finset E, Corrects g s t F J ∧ g.count ((F ∪ J) ∪ B) = 1 ∧
      2 * (mass c F + mass c J + 2 * mass c B) ≤ 3 * cost c x := by
  let d := buildGrid c D.nn
  let P := fun h => Classical.choice (D.select h)
  obtain ⟨T,ht⟩ := attain (treeObj d P) D.candidates
  let F := forest g s t x u T
  let R := fun h => Classical.choice ((P h).orient F)
  obtain ⟨J,hj⟩ := attain (repairObj d R) (D.admissible ht.valid)
  obtain ⟨B,con,le⟩ := D.cost_bound d P ht R hj
  exact ⟨F,J,B,hj.valid.par,con,le⟩

def Connected (g : Graph V E) (F J B : Finset E) := g.count ((F ∪ J) ∪ B) = 1

theorem HK.connected_parity (h : HK g s t x) (hc : ∀ e, 0 ≤ c e) (cg : g.Complete) :
    ∃ F J B : Finset (E × Bool), Corrects (copies g) s t F J ∧
      Connected (copies g) F J B ∧
      2 * (mass (prices c) F + mass (prices c) J + 2 * mass (prices c) B) ≤ 3 * cost c x := by
  obtain ⟨u,p,D⟩ := h.setup hc cg
  rw [← copies_cost x c]
  exact D.multigraph
end PathTSP
