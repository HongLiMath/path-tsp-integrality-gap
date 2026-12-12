import PathTSP.Select
import PathTSP.Interval
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


def rep (P : Anchors g s t x u c h) (i : Hubs g s t x u c h) :=
  Scan.label (block_nonempty (P.inB i))
theorem rep_mem (P : Anchors g s t x u c h) (i : Hubs g s t x u c h) :
    rep P i ∈ P.pick i := Scan.label_mem (block_nonempty (P.inB i))

def keep {I : Type} (Z : Finset I) (f : I → V) (S : Finset V) :=
  Z.filter (fun i => f i ∈ S)

theorem keep_add {I : Type} (Z : Finset I) (f : I → V) (dis : Disjoint A B) :
    keep Z f (A ∪ B) = keep Z f A ∪ keep Z f B ∧ Disjoint (keep Z f A) (keep Z f B) := by
  constructor
  · ext i; simp only [keep,mem_filter,mem_union];tauto
  · exact disjoint_left.mpr fun _ a b => disjoint_left.mp dis (mem_filter.mp a).2 (mem_filter.mp b).2

theorem keep_count {I : Type} (Z : Finset I) (f : I → V) (dis : Disjoint A B) :
    ((keep Z f (A ∪ B)).card : ℝ) = (keep Z f A).card + ((keep Z f B).card : ℝ) := by
  obtain ⟨e,h⟩ := keep_add Z f dis
  rw [e,card_union_of_disjoint h,Nat.cast_add]

def rewardOn {P : Anchors g s t x u c h} (Y : Directions P F) (S : Finset V) (J : Finset E) : ℝ :=
  ((keep (Y.earned J) Y.point S).card : ℝ) + (keep (Directions.seen P J) (rep P) S).card

def regionCost (d : Grid E c) {P : ∀ h, Anchors g s t x u c h}
    (Y : ∀ h, Directions (P h) F) (S : Finset V) (J : Finset E) :=
  mass c (keep J g.src S) - 2 * d.integral (fun h => rewardOn (Y h) S J)

variable {P : ∀ h, Anchors g s t x u c h}
    (d : Grid E c) (Y : ∀ h, Directions (P h) F)

theorem region_sum (dis : Disjoint A B) (J : Finset E) :
    regionCost d Y (A ∪ B) J = regionCost d Y A J + regionCost d Y B J := by
  have val (h) : rewardOn (Y h) (A ∪ B) J = rewardOn (Y h) A J + rewardOn (Y h) B J := by
    simp only [rewardOn,keep_count _ _ dis];ring
  have price : mass c (keep J g.src (A ∪ B)) = mass c (keep J g.src A) + mass c (keep J g.src B) := by
    obtain ⟨a,b⟩ := keep_add J g.src dis
    rw [a,mass,sum_union b];rfl
  unfold regionCost
  simp only [val,price]
  rw [d.add];ring

theorem region_full : regionCost d Y univ = repairObj d Y := by
  funext J
  simp [regionCost,repairObj,Directions.score,repairScore,rewardOn,keep]

def ClosedRegion (g : Graph V E) (s t : V) (x u : E → ℝ) (S : Finset V) :=
  ∀ v ∈ S, ∀ z, SameBlock g s t x u v z → z ∈ S

theorem Interval.closed (a : Interval g s t x u L R) : ClosedRegion g s t x u (R \ L) := by
  intro v hv z same
  obtain ⟨vr,vl⟩ := mem_sdiff.mp hv
  exact mem_sdiff.mpr ⟨(a.right.closed same).mp vr,fun h => vl ((a.left.closed same).mpr h)⟩

theorem ClosedRegion.contains (k : ClosedRegion g s t x u S) (ha : A ∈ blocks g s t x u)
    (hv : v ∈ A) (m : v ∈ S) : A ⊆ S :=
  fun _ e => k v m _ (block_same ha hv e)

def PaysAtLeast (g : Graph V E) (s t : V) (x u : E → ℝ) (F : Finset E)
    (S : Finset V) (J K : Finset E) :=
  (∀ v ∈ S, Meets J (cut g (g.part F v)) → Meets K (cut g (g.part F v))) ∧
  (∀ A ∈ blocks g s t x u, A ⊆ S → Visited g s t x u A J → Visited g s t x u A K)

theorem cheaper (cs : ClosedRegion g s t x u S)
    (pay : PaysAtLeast g s t x u F S J K)
    (price : mass c (keep K g.src S) ≤ mass c (keep J g.src S)) :
    regionCost d Y S K ≤ regionCost d Y S J := by
  have le : d.integral (fun h => rewardOn (Y h) S J) ≤
      d.integral (fun h => rewardOn (Y h) S K) := by
    apply d.mono
    intro h _
    have a : keep ((Y h).earned J) (Y h).point S ⊆ keep ((Y h).earned K) (Y h).point S := by
      intro i hi
      obtain ⟨e,m⟩ := mem_filter.mp hi
      obtain ⟨nr,yes⟩ := (mem_filter.mp e).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,nr,pay.1 _ m yes⟩,m⟩
    have b : keep (Directions.seen (P h) J) (rep (P h)) S ⊆
        keep (Directions.seen (P h) K) (rep (P h)) S := by
      intro i hi
      obtain ⟨e,m⟩ := mem_filter.mp hi
      have ha := (P h).inB i
      have sub := cs.contains ha (rep_mem _ _) m
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,pay.2 _ ha sub (mem_filter.mp e).2⟩,m⟩
    unfold rewardOn
    exact add_le_add (Nat.cast_le.mpr (card_le_card a)) (Nat.cast_le.mpr (card_le_card b))
  unfold regionCost; linarith
end PathTSP.DP
