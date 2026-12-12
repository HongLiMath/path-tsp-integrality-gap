import PathTSP.OddSearch
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Opt
open DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


variable {Q Z : Finset V} {C H : Finset E}

def near (x : E → ℝ) := univ.filter (fun e => 1 - x e ≤ x e)
def dist (x : E → ℝ) := deviation x (near x)
theorem dist_nonneg (box : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (e : E) : 0 ≤ dist x e := by
  unfold dist deviation
  split <;> linarith [(box e).1,(box e).2]

theorem closest (x : E → ℝ) (K : Finset E) (i : E) : dist x i ≤ deviation x K i := by
  simp only [dist,deviation,near,mem_filter,mem_univ,true_and]
  split <;> split <;> linarith

theorem wrong_odd (g : Graph V E) (Q S : Finset V) (J : Finset E) :
    Wrong g Q S J ↔ OddSet (flip Q (odds g J)) S := by
  have := flip_count Q (odds g J) S
  have := join_odds g J S
  unfold OddSet Wrong
  omega

theorem next_best (m : ¬ Wrong g Q S (near x)) (bad : Wrong g Q S K) :
    ∃ i ∈ cut g S, cap g (deviation x (flip (near x) {i})) S ≤ cap g (deviation x K) S := by
  have ex : ∃ i ∈ cut g S, ¬(i ∈ near x ↔ i ∈ K) := by
    by_contra! h
    have eq : near x ∩ cut g S = K ∩ cut g S := by
      ext e
      by_cases k : e ∈ cut g S
      · simp [h e k]
      · simp [k]
    exact m (by rw [Wrong,eq];exact bad)
  obtain ⟨i,u,h⟩ := ex
  refine ⟨i,u,sum_le_sum (fun e _ => ?_)⟩
  by_cases ne : e = i
  · subst e
    by_cases a : i ∈ near x <;> by_cases b : i ∈ K <;>
      simp [deviation,flip,a,b] at h ⊢
  · have q : e ∈ flip (near x) {i} ↔ e ∈ near x := by simp [flip,ne]
    simpa only [dist,deviation,q] using closest x K e

variable (o : MinCut g (dist x))

def edgeTest (Q : Finset V) (e : E) : Finset V × Finset E :=
  let A := o.val ∅ (g.src e) (g.dst e)
  (A, if Wrong g Q A (near x) then near x else flip (near x) {e})

theorem edge_min (e : E) :
    Light g (dist x) ∅ (g.src e) (g.dst e) (o.val ∅ (g.src e) (g.dst e)) :=
  o.ok _ _ _ ⟨{g.src e},by simp [Tied],by simp,by simp [Ne.symm (g.ne e)]⟩

theorem edge_wrong (Q : Finset V) (e : E) :
    Wrong g Q (edgeTest o Q e).1 (edgeTest o Q e).2 := by
  have k := edge_min o e
  have h : e ∈ cut g (o.val ∅ (g.src e) (g.dst e)) :=
    mem_cut.mpr fun eq => k.valid.right (eq.mp k.valid.left)
  dsimp only [edgeTest]
  split
  · assumption
  · rename_i m
    unfold Wrong at *
    rw [← not_not.mp m]
    exact flip_parity h _

theorem edge_le (Q : Finset V) {e : E} (h : e ∈ cut g S) :
    cap g (deviation x (edgeTest o Q e).2) (edgeTest o Q e).1 ≤
      cap g (deviation x (flip (near x) {e})) S := by
  have k := edge_min o e
  have m : e ∈ cut g (o.val ∅ (g.src e) (g.dst e)) :=
    mem_cut.mpr fun eq => k.valid.right (eq.mp k.valid.left)
  have v := k.separate (S := S) (by simp [Tied]) (mem_cut.mp h)
  unfold dist at v
  have le : cap g (deviation x (flip (near x) {e})) (o.val ∅ (g.src e) (g.dst e)) ≤
      cap g (deviation x (flip (near x) {e})) S := by
    rw [shift m,shift h];linarith
  apply le_trans _ le
  dsimp only [edgeTest]
  split
  · exact sum_le_sum fun i _ => closest _ _ _
  · exact le_rfl

def tests (Q : Finset V) : Finset (Finset V × Finset E) :=
  ((oddCuts o (flip Q (odds g (near x)))).sets.image fun A => (A,near x)) ∪
    (univ.image (edgeTest o Q))

theorem tests_size (box : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (Q : Finset V) :
    (tests o Q).card ≤ Fintype.card V + 1 + Fintype.card E ∧
    (oddCuts o (flip Q (odds g (near x)))).calls + Fintype.card E ≤
      Fintype.card V + Fintype.card E := by
  obtain ⟨time,len,_⟩ := oddCuts_ok o (dist_nonneg box) (flip Q (odds g (near x)))
  exact ⟨(card_union_le ..).trans (Nat.add_le_add (card_image_le.trans len)
    (card_image_le.trans (le_of_eq card_univ))),Nat.add_le_add_right time _⟩

theorem tests_wrong (box : ∀ e, 0 ≤ x e ∧ x e ≤ 1) {w : Finset V × Finset E}
    (k : w ∈ tests o Q) : Wrong g Q w.1 w.2 := by
  rcases mem_union.mp k with l|l
  · obtain ⟨A,a,rfl⟩ := mem_image.mp l
    exact (wrong_odd ..).mpr ((oddCuts_ok o (dist_nonneg box) _).2.2.1 A a)
  · obtain ⟨e,_,rfl⟩ := mem_image.mp l
    exact edge_wrong o Q e

theorem tests_le (box : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (bad : Wrong g Q S K) :
    ∃ w ∈ tests o Q, cap g (deviation x w.2) w.1 ≤ cap g (deviation x K) S := by
  by_cases h : Wrong g Q S (near x)
  · obtain ⟨A,m,v⟩ := (oddCuts_ok o (dist_nonneg box) _).2.2.2 S ((wrong_odd ..).mp h)
    exact ⟨_,mem_union_left _ (mem_image_of_mem _ m),v.trans (sum_le_sum fun e _ => closest ..)⟩
  obtain ⟨i,m,v⟩ := next_best h bad
  exact ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_univ i)),(edge_le o Q m).trans v⟩

theorem tests_iff (box : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (Q : Finset V) :
    ParityLP g Q x ↔ ∀ w ∈ tests o Q, 1 ≤ cap g (deviation x w.2) w.1 := by
  constructor
  · exact fun y _ m => y.rows _ _ (tests_wrong o box m)
  · intro h
    refine ⟨box,fun S K b => ?_⟩
    obtain ⟨w,m,v⟩ := tests_le o box b
    exact (h w m).trans v

end PathTSP.Opt
