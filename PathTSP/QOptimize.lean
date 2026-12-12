import PathTSP.QTest
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B D L k : ℕ}


variable {f : Gen I} {g : Generator I}

def reconstruct : ℕ → ℚ → ℚ → ℕ × ℕ
  | 0, _, _ => (0,1)
  | n+1, l, u =>
    if (⌈l⌉₊:ℚ) ≤ u then (⌈l⌉₊,1)
    else
      let k := ⌊l⌋₊
      let r := reconstruct n (1 / (u-k)) (1 / (l-k))
      (k*r.1 + r.2,r.1)

theorem reconstruct_eq (n : ℕ) (l u : ℚ) :
    reconstruct n l u = recover n l u := by
  induction n generalizing l u with
  | zero => rfl
  | succ n ih =>
    simp only [reconstruct,recover,ih]
    have e : ((⌈l⌉₊:ℚ) ≤ u) ↔ (⌈l⌉₊:ℝ) ≤ u := by rw [← Rat.cast_le (K:=ℝ)];push_cast;rfl
    rw [if_congr e rfl rfl]
    simp only [← Int.ceil_toNat,← Int.floor_toNat,Rat.ceil_cast,Rat.floor_cast,
      Rat.cast_div,Rat.cast_one,Rat.cast_sub,Rat.cast_natCast]

def binary (f : Gen I) (D C : ℕ) (U : Finset (LP.Row I)) (w : I → ℤ) : ℕ → ℕ → ℕ × ℕ
  | 0, start => (start,0)
  | k+1, start =>
    let mid := start + 2^k
    let a := decideRows f C (testAt D U w mid)
    let r := binary f D C U w k (if a.1 then start else mid)
    (r.1, a.2 + r.2)

theorem binary_eq (e : ∀ q, f q = g (vector q)) (D C : ℕ) (U : Finset (LP.Row I))
    (w : I → ℤ) (k i : ℕ) : binary f D C U w k i = bisectEval g D C U w k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [binary,bisectEval,test_eq e,ih]

def valueAt (f : Gen I) (D C : ℕ) (U : Finset (LP.Row I)) (w : I → ℤ) :=
  let n := Fintype.card I
  let d := factor (vertexBits n D)
  let t := binary f D C U w (bisections n D) d
  (reconstruct (bisections n D) (t.1/(d:ℚ)) (((t.1:ℚ)+1)/d), t.2)

theorem value_eq (e : ∀ q, f q = g (vector q)) (D C : ℕ) (U : Finset (LP.Row I)) (w : I → ℤ) :
    valueAt f D C U w = selectEval g D C U w := by
  simp [valueAt,selectEval,binary_eq e,reconstruct_eq]

def pinAll (f : Gen I) (D C : ℕ) : List I → Finset (LP.Row I) → (I → ℚ) × ℕ
  | [], _ => (0,0)
  | i :: l, U =>
    let w := coordinate i
    let z := valueAt f D C U w
    let t := pinAll f D C l (pinned D U w z.1)
    (Function.update t.1 i ((z.1.1:ℚ)/z.1.2 - offset (Fintype.card I) D),z.2 + t.2)

theorem pinAll_eq (e : ∀ q, f q = g (vector q)) (D C : ℕ) (l : List I) (U : Finset (LP.Row I)) :
    fillEval g D C l U = (vector (pinAll f D C l U).1,(pinAll f D C l U).2) := by
  induction l generalizing U with
  | nil => simp only [fillEval,pinAll,Prod.mk.injEq,and_true];funext i;simp [vector]
  | cons i l ih =>
    simp only [pinAll,fillEval,ih,value_eq e,Prod.mk.injEq,and_true]
    funext j
    by_cases m : j = i <;> simp [vector,m,Function.update,LP.scalar]

def integerize (c : I → ℚ) := fun i => ⌊|∏ j, ((c j).den:ℚ)| * c i⌋

theorem integerize_eq (c : I → ℚ) :
    integerize c = encode (vector c) (denominators (vector c)) := by
  funext i
  rw [integerize,← Rat.floor_cast (α := ℝ)]
  simp only [encode,denominators,vector,scaleBy,stored_cast,Rat.cast_mul,Rat.cast_abs,
    Rat.cast_prod,Rat.cast_natCast]

def solveQ (f : Gen I) (H B L C : ℕ) (c : I → ℚ) :=
  let n := Fintype.card I
  let D := inputSize n H B
  let w := integerize c
  let a := decideRows f C ⟨D,∅⟩
  let base := storeSize n D L + recoveryWork n D
  if a.1 then
    let z := valueAt f D C ∅ w
    let t := pinAll f D C univ.toList (pinned D ∅ w z.1)
    (some t.1,base+(a.2+(z.2+t.2)))
  else (none,base+a.2)

def liftPair (r : Option (I → ℚ) × ℕ) := (r.1.map vector,r.2)

theorem solveQ_eq (e : ∀ q, f q = g (vector q)) (H B L C : ℕ) (c : I → ℚ) :
    liftPair (solveQ f H B L C c) = numeric g H B L C (vector c) := by
  simp only [liftPair,solveQ,numeric,launch,test_eq e,value_eq e,integerize_eq,pinAll_eq e]
  split <;> rfl

end PathTSP.Exact
