import PathTSP.Traverse
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


def rankByCost (c : E → ℝ) :=
  let idx := Fintype.equivFin E
  fun j => (univ.filter fun i => c i < c j ∨ (c i = c j ∧ idx i < idx j)).card

theorem rank_spec (c : E → ℝ) :
    let p := rankByCost c
    Function.Injective p ∧ ∀ i j, p i ≤ p j → c i ≤ c j := by
  let idx := Fintype.equivFin E
  let prior := fun i j => c i < c j ∨ (c i = c j ∧ idx i < idx j)
  let L := fun j => univ.filter fun i => prior i j
  let p := fun j => (L j).card
  have lt (i j) (h : prior i j) : p i < p j := by
    apply card_lt_card
    constructor
    · intro k hk
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases (mem_filter.mp hk).2 with e|⟨e,u⟩ <;> rcases h with f|⟨f,v⟩
      · exact Or.inl (e.trans f)
      · exact Or.inl (e.trans_eq f)
      · exact Or.inl (e.symm ▸ f)
      · exact Or.inr ⟨e.trans f,u.trans v⟩
    · intro sub
      have a := sub (show i ∈ L j from mem_filter.mpr ⟨mem_univ _,h⟩)
      simp [L,prior] at a
  have co (i j) (e : p i ≤ p j) : c i ≤ c j :=
    le_of_not_gt fun gt => (not_lt_of_ge e) (lt j i (Or.inl gt))
  refine ⟨?_,co⟩
  intro i j eq
  have same := le_antisymm (co _ _ eq.le) (co _ _ eq.ge)
  apply idx.injective
  exact le_antisymm (le_of_not_gt fun gt => eq.not_gt (lt j i (Or.inr ⟨same.symm,gt⟩)))
    (le_of_not_gt fun gt => eq.not_lt (lt i j (Or.inr ⟨same,gt⟩)))


def priorities (c : E → ℝ) :=
  fun e : E × Bool => 2*rankByCost c e.1 + if e.2 then 1 else 0

def augment (h : HK g s t x) (c : E → ℝ) :=
  let o := findCut (copies g) (original x) h.copies_ok.nn
  rounds (copies g) (narrowList o s t) (priorities c) (original x) (Fintype.card (E × Bool))

theorem prepared (h : HK g s t x) (hc : ∀ e, 0 ≤ c e) (comp : g.Complete) :
    Setup (copies g) s t (original x) (augment h c) (prices c) (priorities c) := by
  let o := rankByCost c
  obtain ⟨ho,sort⟩ := rank_spec c
  let p := fun e : E × Bool => 2*rankByCost c e.1 + if e.2 then 1 else 0
  have inj : Function.Injective p := by
    rintro ⟨i,b⟩ ⟨j,d⟩ he
    cases b <;> cases d <;> simp [p] at he ⊢ <;> first | omega | apply ho;omega
  have ord (i j : E × Bool) (le : p i ≤ p j) : prices c i ≤ prices c j := by
    apply sort
    unfold p at le
    split at le <;> split at le <;> omega
  obtain ⟨u,k⟩ := h.copies_ok.witnessed p
  suffices aux : Setup (copies g) s t (original x) u (prices c) p by
    have e : augment h c = u := compute aux (findCut _ _ h.copies_ok.nn)
    rw [e]; exact aux
  refine ⟨h.copies_ok,k,⟨?_,k.2.1⟩,inj,ord,fun _ => hc _,?_⟩
  · rintro ⟨i,b⟩
    rw [Pi.add_apply]
    refine ⟨add_nonneg (h.copies_ok.nn _) (k.1 _).1,?_⟩
    cases b
    · simpa [original] using (k.1 (i,false)).2
    · have z : u (i,true) = 0 := by
        refine le_antisymm (le_of_not_gt ?_) (k.1 _).1
        intro pos
        obtain ⟨S,_,hi,_,mi⟩ := k.2.2 _ pos
        have h' : (i,false) ∈ cut (copies g) S := by simpa [copies] using hi
        have bad := mi _ h'
        simp [p] at bad
      simpa [z] using h.copies_ok.edge_bound (i,true)
  · intro v z ne
    obtain ⟨e,he⟩ := comp v z ne
    exact ⟨(e,false),he⟩


def anchors (D : Setup g s t x u c p) (h : ℝ) :
    Anchors g s t x u c h := by
  let π := grp g s t x u c h
  let f := fun v => gain g x (budget g s t x u) (block g s t x u v)
  let S := fun i => univ.filter fun v => π v = i
  have ne (i) : (S i).Nonempty := by
    obtain ⟨w,hw⟩ := g.π_surj _ i
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  let b := fun i => Scan.best (ne i) (fun v => - f v)
  have hb (i) : π (b i) = i := (mem_filter.mp (Scan.best_spec (ne i) (fun v => - f v)).1).2
  have max (i) : ∀ z, π z = i → f z ≤ f (b i) := fun z h =>
    neg_le_neg_iff.mp ((Scan.best_spec (ne i) (fun v => - f v)).2 z (mem_filter.mpr ⟨mem_univ _,h⟩))
  refine ⟨fun i => block g s t x u (b i),fun _ => block_in ..,?_,fun v => max (π v) v rfl⟩
  intro i v hv
  exact (Graph.π_eq.mpr (D.link_block (block_mem.mp hv)).symm).trans (hb i)


def takeOne (N : Finset (Finset E)) := if h : N.Nonempty then Scan.pickSet h else ∅

theorem take_spec {P : Finset E → Prop} {a : Finset E → ℝ} {N : Finset (Finset E)}
    (b : Best P a N) (ex : ∃ J, P J) : Minimum P a (takeOne N) := by
  obtain ⟨j,k,l⟩ := b.chosen ex
  have m : N.Nonempty := ⟨_,k⟩
  rw [takeOne,dif_pos m,card_le_one.mp b.small _ (Scan.pickSet_mem m) _ k];exact l

variable (D : Setup g s t x u c p)

def tree (D : Setup g s t x u c p) :=
  takeOne (treeAlgorithm g (blocks g s t x u) (weight (buildGrid c D.nn) (anchors D)))

theorem tree_ok (D : Setup g s t x u c p) :
    Minimum (Candidate g (blocks g s t x u)) (treeObj (buildGrid c D.nn) (anchors D)) (tree D) := by
  letI : Nonempty V := ⟨s⟩
  exact tree_min _ _ (take_spec (tree_best g _ (blocks_disj ..)) D.candidates)

def trimmed (D : Setup g s t x u c p) := forest g s t x u (tree D)

def boundaries (D : Setup g s t x u c p) :=
  (narrowList (findCut g x D.hk.nn) s t).filter fun A => cap g (x+u) A = 2

def dirs (D : Setup g s t x u c p) := fun h => orient (anchors D h) (trimmed D)

def augmentParity (D : Setup g s t x u c p) :=
  takeOne (repair (buildGrid c D.nn) (dirs D) (joinAlgorithm s D.unit c) (boundaries D))

theorem parity_ok (D : Setup g s t x u c p) :
    Minimum (Admissible g s t x u (trimmed D)) (repairObj (buildGrid c D.nn) (dirs D))
      (augmentParity D) := by
  have ht := (tree_ok D).valid
  have hm : ListOf g s t x u (boundaries D) := boundary_list _ D.hk u
  exact take_spec (repair_best _ _ _ D (fun _ k => forest_internal k)
    (fun _ ha => ht.at_most_two ha (block_sub ha _)) hm) (D.admissible ht)

def bridge (D : Setup g s t x u c p) :=
  kruskal g c (Fintype.card V) (trimmed D ∪ augmentParity D)

theorem combined (D : Setup g s t x u c p) :
    Corrects g s t (trimmed D) (augmentParity D) ∧
      Connected g (trimmed D) (augmentParity D) (bridge D) ∧
      2 * (mass c (trimmed D) + mass c (augmentParity D) + 2 * mass c (bridge D)) ≤
        3 * cost c x := by
  letI : Nonempty V := ⟨s⟩
  obtain ⟨B,hb,le⟩ := D.cost_bound _ _ (tree_ok D) _ (parity_ok D)
  obtain ⟨hb',l⟩ := kruskal_min D.complete (buildGrid c D.nn) _ _ hb
  exact ⟨(parity_ok D).valid.par,hb',le_trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left l (by norm_num))) (by norm_num)) le⟩

def fromVector {d : V → V → ℝ} (hd : Distances d) (comp : g.Complete) (h : HK g s t x) :=
  let Z := prepared (c := priced g d) h (fun _ => hd.nn _ _) comp
  finish (copies g) s t (trimmed Z) (augmentParity Z) (bridge Z)

theorem fromVector_spec {d : V → V → ℝ} (hd : Distances d) (comp : g.Complete) (h : HK g s t x) :
    let l := fromVector hd comp h
    Hamilton s t l ∧ lengthOf d s t l ≤ 3 / 2 * cost (priced g d) x := by
  let Z := prepared (c := priced g d) h (fun _ => hd.nn _ _) comp
  obtain ⟨par,conn,le⟩ := combined Z
  obtain ⟨ham,w⟩ := finish_spec hd h.distinct par conn
  rw [copies_cost] at le
  change lengthOf d s t (fromVector hd comp h) ≤
    mass (prices (priced g d)) (trimmed Z) + mass (prices (priced g d)) (augmentParity Z)
      + 2 * mass (prices (priced g d)) (bridge Z) at w
  exact ⟨ham,by linarith⟩

end PathTSP.Alg
