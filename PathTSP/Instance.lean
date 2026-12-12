import PathTSP.Compose
import PathTSP.Gap
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


open RingMetric
variable {v z : V} {d : V → V → ℝ} {l : List V}

def incidence (s t : V) (l : List V) := fun i : PairE V => lengthOf (flag i) s t l

theorem incidence_nn (s t : V) (l : List V) (i : PairE V) : 0 ≤ incidence s t l i := by
  unfold incidence
  have f (a b : V) : 0 ≤ flag i a b := by unfold flag;split <;> norm_num
  induction l generalizing s with
  | nil => exact f _ _
  | cons a l h => exact add_nonneg (f _ _) (h _)

theorem incidence_cost (s t : V) (l : List V) (d : V → V → ℝ)
    (self : ∀ v, d v v = 0) (sym : ∀ v w, d v w = d w v) :
    cost (priced (completeGraph V) d) (incidence s t l) = lengthOf d s t l := by
  unfold cost incidence
  induction l generalizing s with
  | nil => exact flags d self sym _ _
  | cons a l ih =>
    simp only [lengthOf,mul_add,sum_add_distrib,flags d self sym,ih]

theorem incidence_cap (s t : V) (l : List V) (S : Finset V) :
    cap (completeGraph V) (incidence s t l) S = lengthOf (crossing S) s t l := by
  rw [cut_price]
  exact incidence_cost _ _ _ _ (by simp [crossing,separates]) (crossing_symm _)

theorem point (v : V) (ne : s ≠ t) (n : l.Nodup) (a : s ∉ l) (b : t ∉ l) :
    lengthOf (crossing {v}) s t l =
    atPt v s + atPt v t + if v ∈ l then 2 else 0 := by
  induction l generalizing s with
  | nil => simp [lengthOf,cross_pt v ne]
  | cons z l ih =>
    obtain ⟨nz,nl⟩ := List.nodup_cons.mp n
    simp only [List.mem_cons,not_or] at a b
    rw [lengthOf,cross_pt v a.1,ih (Ne.symm b.1) nl nz b.2]
    by_cases e : v = z
    · subst v;simp [nz,atPt];ring
    simp [Ne.symm e,e,atPt];ring

theorem path_lower (S : Finset V) (s t : V) (l : List V) :
    crossing S s t ≤ lengthOf (crossing S) s t l := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons a l ih => exact (triangle_cross S s a t).trans (add_le_add le_rfl (ih a))

theorem pivot_bound (m : OnWalk s t l v) (S : Finset V) :
    crossing S s v + crossing S v t ≤ lengthOf (crossing S) s t l := by
  have z (u : V) : crossing S u u = 0 := by simp [crossing,separates]
  rcases m with e|e|k
  · subst v;rw [z,zero_add];exact path_lower ..
  · subst v;rw [z,add_zero];exact path_lower ..
  obtain ⟨a,b,rfl⟩ := List.append_of_mem k
  rw [length_append]
  exact add_le_add (path_lower ..) (path_lower ..)

theorem path_hk (h : Hamilton s t l) : HK (completeGraph V) s t (incidence s t l) := by
  have a : s ∉ l := fun k => ((h.2.2 s).mp k).1 rfl
  have b : t ∉ l := fun k => ((h.2.2 t).mp k).2 rfl
  refine ⟨h.1,incidence_nn s t l,fun v => ?_,fun S hs => ?_⟩
  · rw [incidence_cap,point _ h.1 h.2.1 a b]
    simp only [h.2.2]
    by_cases e : v = s
    · subst v;simp [atPt,Ne.symm h.1]
    by_cases k : v = t
    · subst v;simp [atPt,h.1]
    simp [atPt,e,k,Ne.symm e,Ne.symm k]
  rw [incidence_cap]
  have p : ∃ v, ¬ (s ∈ S ↔ v ∈ S) := by
    apply Classical.byContradiction
    intro no
    have bad (v : V) : s ∈ S ↔ v ∈ S := of_not_not (fun k => no ⟨_,k⟩)
    obtain ⟨z,hz⟩ := hs.1
    exact hs.2 (eq_univ_of_forall fun w => (bad w).mp ((bad z).mpr hz))
  obtain ⟨v,hv⟩ := p
  have m : OnWalk s t l v := by unfold OnWalk;rw [h.2.2];tauto
  refine le_trans ?_ (pivot_bound m S)
  by_cases i : s ∈ S <;> by_cases j : t ∈ S <;> by_cases k : v ∈ S <;>
    simp [i,j,k,crossing,separates] at hv ⊢ <;> norm_num

theorem hk_nonempty (ne : s ≠ t) : ∃ x, HK (completeGraph V) s t x := by
  let l := ((univ.erase s).erase t).toList
  have ham : Hamilton s t l := ⟨ne,nodup_toList _,fun v => by simp [l,and_comm]⟩
  exact ⟨_,path_hk ham⟩

def vector (s t : V) (d : V → V → ℝ) :=
  (ideal (hkRows (completeGraph V) s t) (priced (completeGraph V) d)).getD 0

theorem chosen_opt (ne : s ≠ t) (d : V → V → ℝ) :
    Minimum (HK (completeGraph V) s t) (cost (priced (completeGraph V) d)) (vector s t d) := by
  have h := ideal_ok (hkRows (completeGraph V) s t) (priced (completeGraph V) d)
  rw [hk_eq _ ne] at h
  unfold vector
  cases e : ideal (hkRows (completeGraph V) s t) (priced (completeGraph V) d) with
  | none => rw [e] at h;exact (h (hk_nonempty ne)).elim
  | some x => rw [e] at h;exact (show LexMin _ _ x from h).minimum

def algorithm (ne : s ≠ t) (hd : Distances d) : List V :=
  fromVector hd (complete_ok V) (chosen_opt ne d).valid

theorem algorithm_spec (ne : s ≠ t) (hd : Distances d) :
    Hamilton s t (algorithm ne hd) ∧
    ∀ y, HK (completeGraph V) s t y →
      lengthOf d s t (algorithm ne hd) ≤ 3/2 * cost (priced (completeGraph V) d) y := by
  obtain ⟨h,b⟩ := fromVector_spec hd (complete_ok V) (chosen_opt ne d).valid
  exact ⟨h,fun y k => b.trans (mul_le_mul_of_nonneg_left ((chosen_opt ne d).le y k) (by norm_num))⟩

theorem approximation (ne : s ≠ t) (hd : Distances d) (h : Hamilton s t l) :
    lengthOf d s t (algorithm ne hd) ≤ 3/2 * lengthOf d s t l := by
  have r := (algorithm_spec ne hd).2 _ (path_hk h)
  rw [incidence_cost _ _ _ d hd.self hd.symm] at r
  exact r

end PathTSP.Alg
