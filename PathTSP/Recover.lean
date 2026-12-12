import PathTSP.Feasibility
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {l u v : ℝ} {a b k i j : ℕ}

structure Located (l u : ℝ) (a b : ℕ) : Prop where
  pos : 0 < b
  left : l * b ≤ a
  right : (a:ℝ) ≤ u * b

theorem Located.order (h : Located l u a b) : l ≤ u :=
  le_of_mul_le_mul_right (h.left.trans h.right) (by exact_mod_cast h.pos : (0:ℝ) < b)

theorem Located.num (h : Located l u a b) (p : 1 ≤ l) : b ≤ a := by
  exact_mod_cast (le_trans (le_mul_of_one_le_left (Nat.cast_nonneg b) p) h.left)

theorem Located.down (h : Located l u a b) (p : (k:ℝ) < l) (t : u < k+1) :
    0 < a - k*b ∧ a-k*b < b ∧
      Located (1 / (u-k)) (1 / (l-k)) b (a-k*b) := by
  have q : (0:ℝ) < b := by exact_mod_cast h.pos
  have m : k*b < a := by
    exact_mod_cast (mul_lt_mul_of_pos_right p q).trans_le h.left
  have e : ((a-k*b : ℕ):ℝ) = a-(k:ℝ)*b := by rw [Nat.cast_sub m.le,Nat.cast_mul]
  have z : (0:ℝ) < l-k := sub_pos.mpr p
  have z' : (0:ℝ) < u-k := sub_pos.mpr (p.trans_le h.order)
  have r : a-k*b < b := by
    have w := h.right.trans_lt (mul_lt_mul_of_pos_right t q)
    have s : ((a-k*b : ℕ):ℝ) < b := by rw [e];linarith
    exact_mod_cast s
  refine ⟨Nat.sub_pos_of_lt m,r,Nat.sub_pos_of_lt m,?_,?_⟩
  · rw [e,div_mul_eq_mul_div,div_le_iff₀ z'];linarith [h.right]
  · rw [e,div_mul_eq_mul_div,le_div_iff₀ z];linarith [h.left]

theorem Located.up (h : Located (1 / (u-k)) (1 / (l-k)) i j) (p : (k:ℝ) < l)
    (t : l ≤ u) : Located l u (k*i+j) i := by
  have z : (0:ℝ) < l-k := sub_pos.mpr p
  have z' : (0:ℝ) < u-k := sub_pos.mpr (p.trans_le t)
  have r := h.right
  have s := h.left
  rw [div_mul_eq_mul_div,le_div_iff₀ z] at r
  rw [div_mul_eq_mul_div,div_le_iff₀ z'] at s
  have q : (0:ℝ) < j := by exact_mod_cast h.pos
  refine ⟨?_,?_,?_⟩
  · have e : 0 < (i:ℝ) := by
      by_contra! no
      linarith [mul_nonpos_of_nonpos_of_nonneg no z'.le]
    exact_mod_cast e
  · push_cast;linarith
  · push_cast;linarith

def recover : ℕ → ℝ → ℝ → ℕ × ℕ
  | 0, _, _ => (0,1)
  | n+1, l, u =>
    if (⌈l⌉₊:ℝ) ≤ u then (⌈l⌉₊,1)
    else
      let k := ⌊l⌋₊
      let r := recover n (1 / (u-k)) (1 / (l-k))
      (k*r.1 + r.2,r.1)

theorem reciprocal (p : 1 ≤ l) (t : u < (⌈l⌉₊:ℝ)) (le : l ≤ u) :
    1 ≤ ⌊l⌋₊ ∧ (⌊l⌋₊:ℝ) < l ∧ u < (⌊l⌋₊:ℝ) + 1 := by
  have z := Nat.floor_le (zero_le_one.trans p)
  have k : ⌈l⌉₊ ≤ ⌊l⌋₊ + 1 := Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one l).le)
  have e : (⌈l⌉₊:ℝ) ≤ (⌊l⌋₊:ℝ) + 1 := by exact_mod_cast k
  refine ⟨Nat.le_floor (by simpa using p),lt_of_le_of_ne z (fun q => ?_),t.trans_le e⟩
  have a : ⌈l⌉₊ ≤ ⌊l⌋₊ := Nat.ceil_le.mpr q.ge
  exact not_le.mpr t ((show (⌈l⌉₊:ℝ) ≤ ⌊l⌋₊ by exact_mod_cast a).trans (z.trans le))

theorem recover_small (h : Located l u a b) (p : 1 ≤ l) (depth : a*b < 2^n) :
    let r := recover n l u
    Located l u r.1 r.2 ∧ r.1 ≤ a ∧ r.2 ≤ b := by
  induction n generalizing a b l u with
  | zero =>
    have := Nat.mul_pos (h.pos.trans_le (h.num p)) h.pos
    rw [pow_zero] at depth;omega
  | succ n ih =>
    rw [recover]
    split
    · rename_i m
      have z : l ≤ (a:ℝ) := (le_mul_of_one_le_right (by linarith : 0 ≤ l)
        (by exact_mod_cast h.pos : (1:ℝ) ≤ b)).trans h.left
      exact ⟨⟨by simp,by simpa using Nat.le_ceil l,by simpa using m⟩,Nat.ceil_le.mpr z,h.pos⟩
    · rename_i no
      let k := ⌊l⌋₊
      obtain ⟨pos,left,right⟩ := reciprocal p (not_le.mp no) h.order
      obtain ⟨nz,small,t⟩ := h.down left right
      have d : b*(a-k*b) < 2^n := by
        have eq : a-k*b + k*b = a := Nat.sub_add_cancel (by change 0 < a-k*b at nz;omega)
        have u : a-k*b < k*b := small.trans_le (Nat.le_mul_of_pos_left b pos)
        have m := Nat.mul_le_mul_left b (show 2*(a-k*b) ≤ a from by omega)
        rw [pow_succ] at depth
        rw [mul_left_comm,mul_comm b a] at m
        omega
      have low : 1 ≤ 1/(u-k) := (le_div_iff₀ (sub_pos.mpr (left.trans_le h.order))).mpr
        (by change u < (k:ℝ)+1 at right;linarith)
      obtain ⟨m,i,j⟩ := ih t low d
      refine ⟨m.up left h.order,?_,i⟩
      apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left k i) j)
      exact (Nat.add_sub_of_le (show k*b ≤ a from Nat.le_of_lt (Nat.sub_pos_iff_lt.mp nz))).le

end PathTSP.LP
