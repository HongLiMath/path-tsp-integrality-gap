import PathTSP.Work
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

def deviation (x : E → ℝ) (K : Finset E) (i : E) := if i ∈ K then 1 - x i else x i

def Wrong (g : Graph V E) (Q S : Finset V) (K : Finset E) :=
  (K ∩ cut g S).card % 2 ≠ (Q ∩ S).card % 2

structure ParityLP (g : Graph V E) (Q : Finset V) (x : E → ℝ) : Prop where
  box : ∀ i, 0 ≤ x i ∧ x i ≤ 1
  rows : ∀ S K, Wrong g Q S K → 1 ≤ cap g (deviation x K) S

theorem integral_parity (h : IsJoin g Q J) : ParityLP g Q (EdgeVec J) := by
  refine ⟨fun i => by unfold EdgeVec;split <;> simp,?_⟩
  intro S K bad
  have d : deviation (EdgeVec J) K = EdgeVec (flip J K) := by
    funext e
    by_cases a : e ∈ J <;> by_cases b : e ∈ K <;> simp [deviation,flip,EdgeVec,a,b]
  rw [d,cap,vec_mass]
  have h1 := h S
  have h2 := flip_count J K (cut g S)
  unfold Wrong at bad
  exact_mod_cast (show 1 ≤ (flip J K ∩ cut g S).card from by omega)

theorem flip_parity {e : E} (h : e ∈ cut g S) (J : Finset E) :
    (flip J {e} ∩ cut g S).card % 2 ≠ (J ∩ cut g S).card % 2 := by
  have z := flip_count J {e} (cut g S)
  rw [inter_eq_left.mpr (singleton_subset_iff.mpr h),card_singleton] at z
  omega

theorem shift {e : E} (m : e ∈ cut g S) (x : E → ℝ) (J : Finset E) :
    cap g (deviation x (flip J {e})) S =
      cap g (deviation x J) S + 1 - 2 * deviation x J e := by
  have eq : mass (deviation x (flip J {e})) ((cut g S).erase e) =
      mass (deviation x J) ((cut g S).erase e) := by
    apply sum_congr rfl
    intro i hi
    simp [deviation,flip,(mem_erase.mp hi).1]
  unfold cap
  rw [show mass (deviation x (flip J {e})) (cut g S) = _ from
    (sum_erase_add _ _ m).symm,show mass (deviation x J) (cut g S) = _ from (sum_erase_add _ _ m).symm]
  unfold mass at eq
  rw [eq]
  by_cases a : e ∈ J <;> simp [deviation,flip,a] <;> ring

theorem ParityLP.cone (y : ParityLP g Q x) (j : IsJoin g Q J) :
    Cone g (deviation x J) := by
  refine ⟨fun i => ?_,?_⟩
  · unfold deviation;split <;> linarith [(y.box i).1,(y.box i).2]
  · intro S i h
    have k : Wrong g Q S (flip J {i}) := by
      rw [Wrong,← j S]
      exact flip_parity h _
    have b := y.rows S _ k
    rw [shift h] at b
    linarith

theorem price_shift (d x : E → ℝ) (J : Finset E) :
    cost (signedPrice d J) (deviation x J) = cost d x - mass d J := by
  rw [mass_univ]
  unfold cost
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ J <;> simp [signedPrice,deviation,wt,h] <;> ring

theorem cone_price (a : V) (y : Cone g x) (d : E → ℝ)
    (ok : ∀ K, EvenCuts g K → 0 ≤ mass d K) : 0 ≤ cost d x := by
  let G := Net.mk g.src g.dst
  have h : G.Valid a a x 0 := by
    refine ⟨y.1,le_rfl,?_,fun S hs => (hs Iff.rfl).elim⟩
    simpa only [G,Net.val,cut_net] using y.2
  obtain ⟨M,hM⟩ := Net.terminal G a a x 0 h
  let D := max M 1
  have pos : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨l,hl⟩ := hM D pos (le_max_left _ _)
  have val : D * l.avg (mass d) = cost d x := by
    rw [l.avg_mass (fun i => i) d]
    unfold cost
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    rw [mul_left_comm,hl.edge]
  rw [← val]
  apply mul_nonneg pos.le
  apply sum_nonneg
  intro K _
  rcases (l.nonneg K).eq_or_lt with z|z
  · simp [← z]
  · have m := hl.even K z
    simp only [G,Net.Eul,cut_net] at m
    exact mul_nonneg z.le (ok K m)

theorem ParityLP.dual (a : V) (y : ParityLP g Q x)
    (ex : ∃ J, IsJoin g Q J) (d : E → ℝ) : ∃ J, IsJoin g Q J ∧ mass d J ≤ cost d x := by
  obtain ⟨J,hj⟩ := attain (mass d) ex
  have z : 0 ≤ cost (signedPrice d J) (deviation x J) := by
    apply cone_price a (y.cone hj.valid)
    intro K k
    have u := hj.le _ (hj.valid.toggle k)
    rw [flip_cost] at u
    linarith
  rw [price_shift] at z
  exact ⟨J,hj.valid,sub_nonneg.mp z⟩

end PathTSP.Opt
