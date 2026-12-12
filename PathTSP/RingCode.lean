import PathTSP.RingMetric
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.RingMetric
variable {n : ℕ}


abbrev Sites (n : ℕ) := Bool ⊕ (Bool × Fin (n+1))
abbrev Marks (n : ℕ) := Bool × Fin (n+2)
def start (n : ℕ) : Sites n := .inl false
def finish (n : ℕ) : Sites n := .inl true
def pt (k : Bool) (i : Fin (n+1)) : Sites n := .inr (k,i)

def code (n : ℕ) : Sites n → Finset (Marks n)
  | .inl false => ∅
  | .inl true => univ.filter fun e => e.1 = true
  | .inr (k,i) => univ.filter fun e => e.1 = k ∧ e.2.val ≤ i.val

theorem marks_card (n : ℕ) : Fintype.card (Marks n) = 2*(n+2) := by
  simp [Marks,Fintype.card_prod]

theorem finish_card (n : ℕ) : (code n (finish n)).card = n+2 := by
  have eq : code n (finish n) = univ.image (fun i : Fin (n+2) => (true,i)) := by
    ext ⟨i,j⟩;cases i <;> simp [code,finish]
  rw [eq,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  simp

theorem seg_size {E : Type} [Fintype E] {A B O : Finset E} (h : Segment A B O) :
    O.card = (flip A B).card ∨ O.card = Fintype.card E - (flip A B).card := by
  rcases h with rfl|rfl
  · exact Or.inl rfl
  · right; rw [card_sdiff (subset_univ _),card_univ]

theorem odd_size (n : ℕ) {O : Finset (Marks n)}
    (h : Segment (code n (start n)) (code n (finish n)) O) : O.card = n+2 := by
  have eq : flip (code n (start n)) (code n (finish n)) = code n (finish n) := by
    change flip ∅ _ = _
    simp [flip]
  have t := seg_size h
  rw [eq,finish_card,marks_card] at t;omega

theorem distinguish (i j : Marks n)
    (same : ∀ v, (i ∈ code n v ↔ j ∈ code n v)) : i = j := by
  obtain ⟨k,p⟩ := i
  obtain ⟨l,q⟩ := j
  have h := same (finish n)
  have e : k = l := by cases k <;> cases l <;> simp [finish,code] at h ⊢
  subst l
  have neq (a b : Fin (n+2))
      (s : ∀ v, ((k,a) ∈ code n v ↔ (k,b) ∈ code n v)) : b.val ≤ a.val := by
    by_contra! no
    let z : Fin (n+1) := ⟨a.val,by omega⟩
    have q := s (pt k z)
    simp [pt,code,z] at q
    omega
  exact Prod.ext rfl (Fin.ext (le_antisymm (neq q p (fun v => (same v).symm)) (neq p q same)))

theorem ring_lower {l : List (Sites n)} (h : Hamilton (start n) (finish n) l) :
    3 * ((n:ℝ) + 2) - 2 ≤ lengthOf (dist (code n)) (start n) (finish n) l := by
  obtain ⟨U,O,seg,_,le,vis⟩ := trace (code n) (start n) (finish n) l
  have unused : (univ \ U).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    apply distinguish
    intro v
    have cov : OnWalk (start n) (finish n) l v := by
      rw [OnWalk,h.2.2];tauto
    exact (vis i (mem_sdiff.mp hi).2 j (mem_sdiff.mp hj).2 v cov).mp (by simp [code,start])
  rw [card_sdiff (subset_univ _),card_univ,marks_card] at unused
  have u : 2 * (n+2) ≤ U.card + 1 := by omega
  have z : 2 * ((n:ℝ)+2) ≤ U.card + (1:ℝ) := by exact_mod_cast u
  rw [odd_size n seg,Nat.cast_add,Nat.cast_ofNat] at le
  linarith

theorem one_step {V E : Type} [Fintype E] (f : V → Finset E) (a b : V) (j : E)
    (h : (∀ i, i ≠ j → (i ∈ f a ↔ i ∈ f b)) ∨
         (∀ i, i ≠ j → ¬ (i ∈ f a ↔ i ∈ f b))) : dist f a b ≤ 1 := by
  rcases h with h|h
  · have sub : flip (f a) (f b) ⊆ {j} := by
      intro i hi
      rw [mem_singleton]
      by_contra ne
      have k := h _ ne
      simp only [flip,mem_union,mem_sdiff] at hi;tauto
    have le := card_le_card sub
    rw [card_singleton] at le
    exact (min_le_left _ _).trans (by exact_mod_cast le)
  · have sub : univ \ flip (f a) (f b) ⊆ {j} := by
      intro i hi
      rw [mem_singleton]
      by_contra ne
      have k := h _ ne
      simp only [flip,mem_union,mem_sdiff] at hi;tauto
    have le := card_le_card sub
    rw [card_singleton] at le
    exact (min_le_right _ _).trans (by exact_mod_cast le)

def first (n : ℕ) (k : Bool) := pt (n := n) k ⟨0,by omega⟩
def last (n : ℕ) (k : Bool) := pt (n := n) k ⟨n,by omega⟩

theorem at_start (n : ℕ) (k : Bool) : dist (code n) (start n) (first n k) ≤ 1 := by
  apply one_step _ _ _ (k,⟨0,by omega⟩)
  left
  rintro ⟨j,i⟩ h
  by_cases m : j = k
  · subst j
    have e : i.val ≠ 0 := fun a => h (Prod.ext rfl (Fin.ext a))
    simp [code,start,pt,first,e];exact fun t => e (by rw [t];rfl)
  · simp [code,start,pt,first,m]

theorem at_end (n : ℕ) (k : Bool) : dist (code n) (last n k) (finish n) ≤ 1 := by
  apply one_step _ _ _ (k,⟨n+1,by omega⟩)
  cases k
  · right
    rintro ⟨j,i⟩ h
    cases j
    · have e : i.val ≠ n+1 := fun a => h (Prod.ext rfl (Fin.ext a))
      simp [code,last,pt,finish,show i.val ≤ n by omega]
    · simp [code,last,pt,finish]
  · left
    rintro ⟨j,i⟩ h
    cases j
    · simp [code,last,pt,finish]
    · have e : i.val ≠ n+1 := fun a => h (Prod.ext rfl (Fin.ext a))
      simp [code,last,pt,finish,show i.val ≤ n by omega]

theorem step_cost (k : Bool) (i : Fin n) :
    dist (code n) (pt k i.castSucc) (pt k i.succ) ≤ 1 := by
  apply one_step _ _ _ (k,⟨i.val+1,by omega⟩)
  left
  rintro ⟨j,m⟩ h
  by_cases eq : j = k
  · subst j
    have e : m.val ≠ i.val+1 := fun a => h (Prod.ext rfl (Fin.ext a))
    simp [code,pt]
    omega
  · simp [code,pt,eq]

theorem connector_first (n : ℕ) : dist (code n) (first n false) (first n true) ≤ 2 := by
  have h := metric (code n)
  have a := h.tri (first n false) (start n) (first n true)
  linarith [h.symm (first n false) (start n),at_start n false,at_start n true]

theorem connector_last (n : ℕ) : dist (code n) (last n false) (last n true) ≤ 2 := by
  have h := metric (code n)
  have a := h.tri (last n false) (finish n) (last n true)
  linarith [h.symm (last n true) (finish n),at_end n false,at_end n true]

end PathTSP.RingMetric
