import PathTSP.GridBits
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


open Ell
variable {h : ℝ} {d : Grid E c}

def cheaperLevel (d : Grid E c) (h : ℝ) := insert (0:ℝ) (d.levels.filter fun a => a < h)

def prev (d : Grid E c) (h : ℝ) := (cheaperLevel d h).max' ⟨_,mem_insert_self ..⟩

theorem number_levels (d : Grid E c) : d.levels.card ≤ Fintype.card E := by
  have sub : d.levels ⊆ univ.image c := by
    intro a m
    obtain ⟨i,rfl⟩ := d.only a m
    exact mem_image_of_mem _ (mem_univ _)
  exact (card_le_card sub).trans (image_bound ..)

theorem prev_mem (d : Grid E c) (h : ℝ) : prev d h = 0 ∨ prev d h ∈ d.levels ∧ prev d h < h := by
  have k : prev d h ∈ cheaperLevel d h := max'_mem ..
  exact (mem_insert.mp k).imp_right mem_filter.mp

theorem width_eq (k : h ∈ d.levels) : d.width h = h - prev d h := by
  have prev_sum : (∑ a ∈ d.levels, if a ≤ prev d h then d.width a else 0) = prev d h := by
    rcases prev_mem d h with eq|⟨m,_⟩
    · rw [eq];exact sum_eq_zero fun a n => if_neg (not_le_of_gt (d.pos a n))
    obtain ⟨i,e⟩ := d.only _ m
    rw [← e];exact d.recovers i
  obtain ⟨i,e⟩ := d.only _ k
  have a : prev d h < h := (prev_mem d h).elim (fun m => m.trans_lt (d.pos _ k)) And.right
  have b := d.recovers i
  rw [e,← sum_erase_add _ _ k,if_pos le_rfl] at b
  rw [← sum_erase_add _ _ k,if_neg (not_le_of_gt a),add_zero] at prev_sum
  have lower (z : ℝ) (m : z ∈ d.levels) (l : z < h) : z ≤ prev d h := by
    have hz : z ∈ cheaperLevel d h := mem_insert_of_mem (mem_filter.mpr ⟨m,l⟩)
    exact le_max' (cheaperLevel d h) z hz
  have q : (∑ z ∈ d.levels.erase h, if z ≤ h then d.width z else 0) = prev d h := by
    refine Eq.trans (sum_congr rfl (fun z m => ?_)) prev_sum
    have iff : z ≤ h ↔ z ≤ prev d h :=
      ⟨fun l => lower z (mem_erase.mp m).2 (lt_of_le_of_ne l (mem_erase.mp m).1),fun l => l.trans a.le⟩
    simp only [iff]
  rw [q] at b;linarith

theorem width_size (z : inputOK B c) (k : h ∈ d.levels) : Size (B+B+1) (d.width h) := by
  have v (a) (m : a ∈ d.levels) : Size B a := by
    obtain ⟨i,rfl⟩ := d.only _ m;exact z i
  rw [width_eq k]
  apply (v _ k).sub
  rcases prev_mem d h with m|m
  · rw [m];exact Size.zero _
  exact v _ m.1

theorem parts_bound (g : Graph V E) (F : Finset E) :
    Fintype.card ↥(g.parts F) ≤ Fintype.card V := by
  rw [Fintype.card_coe];exact g.count_le _

theorem count_size {I : Type} [Fintype I] (a : Fintype.card I ≤ n) (S : Finset I) :
    Size n (S.card:ℝ) :=
  Size.natCast ((Nat.cast_le.mpr ((card_le_univ S).trans a)).trans (power_bound _))

theorem use_size (P : ∀ h, Anchors g s t x u c h) (h : ℝ) (i : E) :
    Size (Fintype.card V) (useAt P h i) := by
  have a : (P h).set.card ≤ Fintype.card V := (image_bound ..).trans (parts_bound ..)
  have b : ∀ A ∈ (P h).set, Size 0 (EdgeVec (inside g A) i) := by
    intro A m
    unfold EdgeVec
    split
    · exact Size.one _
    exact Size.zero _
  exact (sum_size b).mono (by simpa using a)

theorem reward_size {P : Anchors g s t x u c h} (Y : Directions P F) (A : Finset V) (J : Finset E) :
    Size (Fintype.card V+Fintype.card V+1) (rewardOn Y A J) :=
  (count_size (parts_bound ..) _).add (count_size (parts_bound ..) _)

theorem integral_size (d : Grid E c) (z : inputOK B c) {f : ℝ → ℝ}
    (v : ∀ h, Size H (f h)) : Size (Fintype.card E * (B+B+1+H+1)) (d.integral f) :=
  (sum_size (fun i m => (width_size z (d:=d) m).mul (v i))).mono
    (Nat.mul_le_mul_right _ (number_levels d))

def treeBits (n m b : ℕ) := b + m*(b+b+1+n+1)+1
theorem poly_treeBits : Poly₃ treeBits :=
  fun a b c => (Poly.add (Poly.add c (Poly.mul b (Poly.add (Poly.add (Poly.add (Poly.add c c) (Poly.num 1)) a) (Poly.num 1)))) (Poly.num 1))

def costBits (n m b : ℕ) := m*(b+1)+(1+m*(b+b+1+(n+n+1)+1))+1
theorem poly_costBits : Poly₃ costBits :=
  fun a b c => (Poly.add (Poly.add (Poly.mul b (Poly.add c (Poly.num 1))) (Poly.add (Poly.num 1) (Poly.mul b (Poly.add (Poly.add (Poly.add (Poly.add c c) (Poly.num 1)) (Poly.add (Poly.add a a) (Poly.num 1))) (Poly.num 1))))) (Poly.num 1))

def anchorBits (n m b : ℕ) := m*(b+b+1+1)+1+(n+m*(b+1)+1)+1
theorem poly_anchorBits : Poly₃ anchorBits :=
  fun a b c => (Poly.add (Poly.add (Poly.add (Poly.mul b (Poly.add (Poly.add (Poly.add c c) (Poly.num 1)) (Poly.num 1))) (Poly.num 1)) (Poly.add (Poly.add a (Poly.mul b (Poly.add c (Poly.num 1)))) (Poly.num 1))) (Poly.num 1))

theorem tree_size (d : Grid E c) (P : ∀ h, Anchors g s t x u c h) (z : inputOK B c) :
    inputOK (treeBits (Fintype.card V) (Fintype.card E) B) (weight d P) :=
  fun i => (z i).sub (integral_size d z (fun h => use_size P h i))

theorem cost_size (d : Grid E c) {P : ∀ h, Anchors g s t x u c h}
    (Y : ∀ h, Directions (P h) F) (z : inputOK B c) (S : Finset V) (J : Finset E) :
    Size (costBits (Fintype.card V) (Fintype.card E) B) (regionCost d Y S J) :=
  (z.sum _).sub (Size.two.mul (integral_size d z (fun h => reward_size (Y h) S J)))

theorem anchor_size (s t : V) (g : Graph V E) (b : inputOK B x) (w : inputOK B u) (A : Finset V) :
    Size (anchorBits (Fintype.card V) (Fintype.card E) B) (gain g x (budget g s t x u) A) := by
  have a : inputOK (B+B+1) (x+u) := fun i => (b i).add (w i)
  have k : Size (Fintype.card E * (B+B+1+1)+1) (budget g s t x u A) := by
    unfold budget
    split
    · exact Size.two.mono (Nat.le_add_left ..)
    exact (a.sum _).div Size.two
  exact k.sub ((count_size le_rfl A).sub (b.sum _))

end PathTSP.Alg
