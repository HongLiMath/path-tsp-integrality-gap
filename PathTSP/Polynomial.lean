import PathTSP.Instance
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


/-- Only addition and multiplication of nonnegative integer polynomials.
In particular there is no exponentiation by the input size. -/
inductive Poly : (ℕ → ℕ) → Prop where
  | id : Poly (fun i => i)
  | num (n : ℕ) : Poly (fun _ => n)
  | add {u v} : Poly u → Poly v → Poly (fun i => u i + v i)
  | mul {u v} : Poly u → Poly v → Poly (fun i => u i * v i)

variable {u v w : ℕ → ℕ}

theorem Poly.pow (h : Poly u) (k : ℕ) : Poly (fun i => u i ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact num _
  | succ k ih => simp only [pow_succ];exact ih.mul h

theorem Poly.mono (h : Poly u) : Monotone u := by
  induction h with
  | id => exact monotone_id
  | num n => exact monotone_const
  | add _ _ a b => exact fun _ _ l => Nat.add_le_add (a l) (b l)
  | mul _ _ a b => exact fun _ _ l => Nat.mul_le_mul (a l) (b l)

theorem Poly.comp (f : Poly u) (g : Poly v) : Poly (fun i => u (v i)) := by
  induction f with
  | id => exact g
  | num n => exact num n
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem Poly.bound (h : Poly u) : ∃ a k : ℕ, ∀ i, u i ≤ a * (i+1)^k := by
  induction h with
  | id => exact ⟨1,1,fun i => by simp⟩
  | num n => exact ⟨n,0,by simp⟩
  | add _ _ a b =>
    obtain ⟨c,k,u⟩ := a
    obtain ⟨d,l,v⟩ := b
    refine ⟨c+d,k+l,fun i => ?_⟩
    rw [add_mul]
    exact Nat.add_le_add ((u i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (Nat.succ_pos _) (Nat.le_add_right ..)))) ((v i).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left ..))))
  | mul _ _ a b =>
    obtain ⟨c,k,u⟩ := a
    obtain ⟨d,l,v⟩ := b
    refine ⟨c*d,k+l,fun i => ?_⟩
    rw [pow_add,mul_mul_mul_comm c d]
    exact Nat.mul_le_mul (u i) (v i)

def Poly₂ (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ {u v}, Poly u → Poly v → Poly (fun i => f (u i) (v i))
def Poly₃ (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {u v w}, Poly u → Poly v → Poly w → Poly (fun i => f (u i) (v i) (w i))
def Poly₄ (f : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {u v w z}, Poly u → Poly v → Poly w → Poly z → Poly (fun i => f (u i) (v i) (w i) (z i))

def line (s t i : ℕ) := s + i*(t-s)
theorem linear (s t : ℕ) : Poly (line s t) := (Poly.num _).add (Poly.id.mul (.num _))
theorem endpoints {s t : ℕ} (h : s ≤ t) : line s t 0 = s ∧ line s t 1 = t := by simp [line,h]

theorem Poly₂.mono {f : ℕ → ℕ → ℕ} (h : Poly₂ f) {s S t T : ℕ}
    (a : s ≤ S) (b : t ≤ T) : f s t ≤ f S T := by
  have p := (h (linear s S) (linear t T)).mono (show 0 ≤ 1 by decide)
  simpa only [(endpoints a).1,(endpoints a).2,(endpoints b).1,(endpoints b).2] using p

theorem Poly₃.mono {f : ℕ → ℕ → ℕ → ℕ} (h : Poly₃ f) {s S t T r R : ℕ}
    (a : s ≤ S) (b : t ≤ T) (e : r ≤ R) : f s t r ≤ f S T R := by
  have p := (h (linear s S) (linear t T) (linear r R)).mono (show 0 ≤ 1 by decide)
  simpa only [(endpoints a).1,(endpoints a).2,(endpoints b).1,(endpoints b).2,
    (endpoints e).1,(endpoints e).2] using p

end PathTSP.LP
