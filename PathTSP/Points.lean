import PathTSP.GroupsEval
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


variable {h : ℝ}

def starts (f : V → Finset V) (L : Finset (Finset V)) : Finset (Classes f) :=
  L.biUnion (fun A => A.image (code f))

def nearClass (f : V → Finset V) (rel : V → V → Prop) (i j : Classes f) :=
  ∃ v z : V, code f v = i ∧ code f z = j ∧ rel v z

def stepPoint (s : V) (f : V → Finset V) (rel : V → V → Prop)
    (R : Finset (Classes f)) (i : Classes f) :=
  let d := depth R (nearClass f rel)
  let S := univ.filter fun v => code f v = i ∧ ∃ z, rel v z ∧ d (code f z) < d i
  if k : i ∉ R then (if m : S.Nonempty then Scan.label m else s) else s

def earnedAt (g : Graph V E) (s : V) (f : V → Finset V) (rel : V → V → Prop)
    (L : Finset (Finset V)) (F : Finset E) (S : Finset V) (J : Finset E) :=
  let R := starts f L
  let p := stepPoint s f rel R
  let Z := univ.filter fun i =>
    i ∉ R ∧ Meets J (cut g (partAt g F (p i)))
  (keep Z p S).card

theorem starts_eq (P : Anchors g s t x u c h) (F : Finset E) :
    starts (g.part (prior F c h)) P.set = roots P F := by
  unfold starts Anchors.set
  rw [collect_union];rfl

theorem point_eq (P : Anchors g s t x u c h) (F : Finset E) :
    stepPoint s (g.part (prior F c h)) (SameBlock g s t x u) (roots P F) =
    (orient P F).point := by
  funext i
  let R := roots P F
  let d := depth R (stepNode g s t x u c F h)
  let S := univ.filter fun v => node g F c h v = i ∧
    ∃ z, SameBlock g s t x u v z ∧ d (node g F c h z) < d i
  change (if k : i ∉ R then (if m : S.Nonempty then Scan.label m else s) else s) = _
  by_cases k : i ∉ R
  · have w : S.Nonempty := ⟨(orient P F).point i,mem_filter.mpr
      ⟨mem_univ _,(orient P F).step i k⟩⟩
    rw [dif_pos k,dif_pos w]
    unfold orient
    dsimp only
    rw [dif_pos k]
  rw [dif_neg k]
  unfold orient
  dsimp only
  rw [dif_neg k]

theorem earned_eq (P : Anchors g s t x u c h) (F : Finset E) (S : Finset V) (J : Finset E) :
    earnedAt g s (g.part (prior F c h)) (SameBlock g s t x u) P.set F S J =
      (keep ((orient P F).earned J) (orient P F).point S).card := by
  dsimp only [earnedAt]
  rw [starts_eq,point_eq,partAt_eq]
  rfl

def representative (s : V) (A : Finset V) :=
  if k : A.Nonempty then Scan.label k else s

def touched (g : Graph V E) (s t : V) (Z : Finset E) (A : Finset V) (J : Finset E) :=
  s ∈ A ∨ t ∈ A ∨ ∃ e ∈ J, e ∈ Z ∧ (g.src e ∈ A ∨ g.dst e ∈ A)

def seenAt (g : Graph V E) (s t : V) (Z : Finset E) (L : Finset (Finset V))
    (S : Finset V) (J : Finset E) :=
  (L.filter fun A => touched g s t Z A J ∧ representative s A ∈ S).card

theorem seen_eq (P : Anchors g s t x u c h) (S : Finset V) (J : Finset E) :
    seenAt g s t (Interblock g s t x u) P.set S J =
      (keep (Directions.seen P J) (rep P) S).card := by
  unfold seenAt
  rw [← card_image_of_injective _ P.inj]
  congr 1
  ext A
  constructor
  · intro h
    obtain ⟨m,v,k⟩ := mem_filter.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    rw [representative,dif_pos (block_nonempty (P.inB i))] at k
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,v⟩,k⟩,rfl⟩
  intro a
  obtain ⟨i,m,rfl⟩ := mem_image.mp a
  have e := mem_filter.mp m
  refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),(mem_filter.mp e.1).2,?_⟩
  rw [representative,dif_pos (block_nonempty (P.inB i))]
  exact e.2

def rewardEval (g : Graph V E) (s t : V) (x u c : E → ℝ) (M : Finset (Finset V))
    (F : Finset E) (S : Finset V) (J : Finset E) (h : ℝ) :=
  let L := groupAt g s t x u c M h
  let f := partAt g (prior F c h)
  (earnedAt g s f (partitionRel M) L F S J : ℝ) + seenAt g s t (crossList g M) L S J

theorem reward_eval (D : Setup g s t x u c p) (k : ListOf g s t x u M) (F : Finset E)
    (S : Finset V) (J : Finset E) :
    rewardEval g s t x u c M F S J = fun h => rewardOn (orient (anchors D h) F) S J := by
  funext h
  dsimp only [rewardEval]
  rw [group_eq D k,partAt_eq,rel_eq k,cross_eq k,earned_eq,seen_eq]
  rfl

def payment (g : Graph V E) (s t : V) (x u c : E → ℝ) (M : Finset (Finset V))
    (F : Finset E) (S : Finset V) (J : Finset E) :=
  mass c (keep J g.src S) - 2 * integrate c (rewardEval g s t x u c M F S J)

theorem payment_eq (D : Setup g s t x u c p) (k : ListOf g s t x u M) :
    payment g s t x u c M (trimmed D) = regionCost (buildGrid c D.nn) (dirs D) := by
  funext S J
  rw [payment,reward_eval D k,integrate_eq D.nn];rfl

end PathTSP.Alg
