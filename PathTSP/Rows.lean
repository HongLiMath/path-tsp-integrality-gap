import PathTSP.Basic
open Finset
open scoped Classical
noncomputable section
namespace PathTSP

structure Row (E : Type) where
  eval : (E → ℝ) → ℝ
  lin : ∀ (x y : E → ℝ) (t : ℝ),
    eval (fun i => x i + t * y i) = eval x + t * eval y
instance {E : Type} : CoeFun (Row E) (fun _ => (E → ℝ) → ℝ) := ⟨Row.eval⟩

variable {E : Type}

theorem mass_line (A : Finset E) (x y : E → ℝ) (t : ℝ) :
    mass (fun i => x i + t * y i) A = mass x A + t * mass y A := by
  simp only [mass,sum_add_distrib,mul_sum]

def measureRow (A : Finset E) : Row E := ⟨fun x => mass x A, mass_line A⟩
def balanceRow (A : Finset E) (f : E) : Row E where
  eval x := mass x A - 2*x f
  lin x y t := by rw [mass_line]; ring
def singleRow (f : E) : Row E where
  eval x := x f
  lin _ _ _ := rfl

def Supported (A : Finset E) (x : E → ℝ) : Prop := ∀ i, i ∉ A → x i = 0
def Determines (A : Finset E) (L : Finset (Row E)) : Prop :=
  ∀ x, Supported A x → (∀ j ∈ L, j x = 0) → ∀ e, x e = 0

def eliminate (j : Row E) (b : E → ℝ) (i : Row E) : Row E where
  eval x := i x + (-j x / j b) * i b
  lin x y t := by rw [i.lin,j.lin]; ring

/-- Elementary dimension bound, using one pivot at a time. -/
theorem Determines.bound {A : Finset E} {L : Finset (Row E)} (h : Determines A L) :
    A.card ≤ L.card := by
  induction A using Finset.induction_on generalizing L with
  | empty => simp
  | @insert f A hf ih =>
    let b := fun i => if i = f then (1:ℝ) else 0
    have sb : Supported (insert f A) b := by
      intro i hi
      have n : i ≠ f := fun e => hi (mem_insert.mpr (Or.inl e))
      simp [b,n]
    have ex : ∃ j ∈ L, j b ≠ 0 := by
      by_contra! no
      have z := h b sb no f
      simp [b] at z
    obtain ⟨j,hj,piv⟩ := ex
    let R := (L.erase j).image (eliminate j b)
    have k : Determines A R := by
      intro x sx hx e
      let t := - j x / j b
      let y := fun i => x i + t*b i
      have sy : Supported (insert f A) y := by
        intro i hi
        have hn : i ∉ A := fun a => hi (mem_insert_of_mem a)
        simp [y,sx i hn,sb i hi]
      have zy : ∀ i ∈ L, i y = 0 := by
        intro i hi
        unfold y; rw [i.lin]
        by_cases e : i = j
        · subst i; rw [show t*j b = -j x from div_mul_cancel₀ _ piv];ring
        · exact hx _ (mem_image_of_mem (eliminate j b) (mem_erase.mpr ⟨e,hi⟩))
      by_cases he : e = f
      · subst e; exact sx f hf
      · simpa [y,b,he] using h y sy zy e
    have lo := (ih k).trans card_image_le
    rw [card_insert_of_not_mem hf]
    have cnt := card_erase_add_one hj
    omega

end PathTSP
