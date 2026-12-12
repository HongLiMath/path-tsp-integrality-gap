import PathTSP.EndsOfPair
import PathTSP.Upper
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}


variable {v z : V}

abbrev PairE (V : Type) := {P : Finset V // P.card = 2}

theorem pair_vertices (K : PairE V) : ∃ a b : V, a ≠ b ∧ K.val = {a,b} := card_eq_two.mp K.property

def completeGraph (V : Type) [Fintype V] : Graph V (PairE V) where
  src K := (Scan.ends K.property).1
  dst K := (Scan.ends K.property).2
  ne K := (Scan.ends_ok K.property).1

theorem pair_repr (K : PairE V) :
    K.val = {(completeGraph V).src K,(completeGraph V).dst K} :=
  (Scan.ends_ok K.property).2

theorem pair_ends (K : PairE V) (eq : K.val = {v,z}) :
    (completeGraph V).src K = v ∧ (completeGraph V).dst K = z ∨
    (completeGraph V).src K = z ∧ (completeGraph V).dst K = v := by
  have l : (completeGraph V).src K ∈ K.val := by rw [pair_repr K];simp
  have r : (completeGraph V).dst K ∈ K.val := by rw [pair_repr K];simp
  rw [eq,mem_insert,mem_singleton] at l r
  have n := (completeGraph V).ne K
  rcases l with a|a <;> rcases r with b|b <;>
    first | exact Or.inl ⟨a,b⟩ | exact Or.inr ⟨a,b⟩ | exact False.elim (n (a.trans b.symm))

theorem complete_ok (V : Type) [Fintype V] : (completeGraph V).Complete := by
  intro v z n
  let K : PairE V := ⟨{v,z},by simp [n]⟩
  refine ⟨K,?_⟩
  rcases pair_ends (v := v) (z := z) K rfl with h|h
  · exact Or.inl h
  · exact Or.inr h.symm

def flag (K : PairE V) (v z : V) : ℝ := if K.val = {v,z} then 1 else 0

def crossing (S : Finset V) (v z : V) : ℝ := if separates v z S then 1 else 0

theorem crossing_symm (S : Finset V) (v z : V) : crossing S v z = crossing S z v := by
  by_cases hv : v ∈ S <;> by_cases hz : z ∈ S <;> simp [crossing,separates,hv,hz]

theorem flags (d : V → V → ℝ) (di : ∀ v, d v v = 0) (sym : ∀ v z, d v z = d z v)
    (v z : V) :
    ∑ K : PairE V, priced (completeGraph V) d K * flag K v z = d v z := by
  by_cases h : v = z
  · subst z
    rw [di]
    apply sum_eq_zero
    intro K _
    have e : K.val ≠ {v,v} := by
      intro eq
      have hh := K.property
      simp [eq] at hh
    rw [flag,if_neg e,mul_zero]
  let P : PairE V := ⟨{v,z},by simp [h]⟩
  rw [sum_eq_single P]
  · have e : P.val = {v,z} := rfl
    rw [flag,if_pos e,mul_one,priced]
    rcases pair_ends P e with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
    · rw [a,b,sym]
  · intro K _ ne
    have n : K.val ≠ {v,z} := fun e => ne (Subtype.ext e)
    simp [flag,n]
  · simp

theorem cut_price (g : Graph V E) (x : E → ℝ) (S : Finset V) :
    cap g x S = cost (priced g (crossing S)) x := by
  rw [cap,mass_univ]
  apply sum_congr rfl
  intro i _
  by_cases h : separates (g.src i) (g.dst i) S
  · have hi : i ∈ cut g S := mem_cut.mpr h
    rw [wt,if_pos hi,priced,crossing,if_pos h,one_mul]
  · have hi : i ∉ cut g S := fun z => h (mem_cut.mp z)
    rw [wt,if_neg hi,priced,crossing,if_neg h,zero_mul]
end PathTSP
