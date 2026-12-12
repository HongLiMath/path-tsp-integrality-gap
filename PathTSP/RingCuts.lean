import PathTSP.RingDegree
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.RingMetric
variable {n : ℕ}


theorem tri_low {V : Type} [Fintype V] (S : Finset V) (a b c : V) :
    crossing S a b ≤ tri (crossing S) a b c ∧
    crossing S a c ≤ tri (crossing S) a b c ∧
    crossing S b c ≤ tri (crossing S) a b c := by
  unfold tri
  have l := triangle_cross S a c b
  have m := triangle_cross S a b c
  have h := triangle_cross S b a c
  rw [crossing_symm S c b] at l
  rw [crossing_symm S b a] at h
  constructor
  · linarith
  · constructor <;> linarith

theorem broken (S : Finset (Sites n)) (i j : Fin (n+1))
    (diff : separates (pt false i) (pt true j) S) : 2 ≤ rim (crossing S) := by
  have sep : crossing S (pt false i) (pt true j) = 1 := if_pos diff
  have side (v z : Sites n) :
      1 ≤ crossing S v (pt false i) + crossing S v z + crossing S z (pt true j) := by
    linarith [triangle_cross S (pt false i) v (pt true j),triangle_cross S v z (pt true j),
      crossing_symm S v (pt false i)]
  have pass (b : Bool) (u : Fin (n+1)) : crossing S (first n b) (pt b u) +
      crossing S (pt b u) (last n b) ≤ ridge (crossing S) b :=
    switches_lower S (pt b) u
  have l := (tri_low S (start n) (first n false) (first n true)).2.2
  have r := (tri_low S (finish n) (last n false) (last n true)).2.2
  unfold rim
  linarith [side (first n false) (first n true),side (last n false) (last n true),
    pass false i,pass true j,
    crossing_symm S (last n false) (pt false i),crossing_symm S (last n true) (pt true j)]

theorem unbroken (S : Finset (Sites n)) (properS : proper S)
    (same : ∀ i j : Fin (n+1), pt false i ∈ S ↔ pt true j ∈ S) :
    (if separates (start n) (finish n) S then 1 else 2 : ℝ) ≤ rim (crossing S) := by
  let v := first n false
  have eq (k : Bool) (i : Fin (n+1)) : pt k i ∈ S ↔ v ∈ S := by
    cases k
    · exact (same i 0).trans (same 0 0).symm
    · exact (same 0 i).symm
  have all (h : v ∈ S) (hs : start n ∈ S) (ht : finish n ∈ S) : False := by
    apply properS.2
    apply eq_univ_of_forall
    rintro (b|⟨k,i⟩)
    · cases b;exact hs;exact ht
    · exact (eq k i).mpr h
  have none (h : v ∉ S) (hs : start n ∉ S) (ht : finish n ∉ S) : False := by
    obtain ⟨b|⟨k,i⟩,u⟩ := properS.1
    · cases b;exact hs u;exact ht u
    · exact h ((eq k i).mp u)
  have rd (k : Bool) : 0 ≤ ridge (crossing S) k := by
    apply sum_nonneg
    intro i _
    unfold crossing; split <;> norm_num
  have l := (tri_low S (start n) (first n false) (first n true)).1
  have r := (tri_low S (finish n) (last n false) (last n true)).1
  have z : (if separates (start n) (finish n) S then 1 else 2 : ℝ) ≤
      crossing S (start n) (first n false) + crossing S (finish n) (last n false) := by
    have hv : last n false ∈ S ↔ v ∈ S := eq false _
    change _ ≤ crossing S (start n) v + _
    by_cases hv' : v ∈ S <;> by_cases hs : start n ∈ S <;> by_cases ht : finish n ∈ S <;>
      first | exact False.elim (all hv' hs ht) | exact False.elim (none hv' hs ht) |
        norm_num [crossing,separates,hv,hv',hs,ht]
  unfold rim; linarith [rd true,rd false]

theorem valid (n : ℕ) :
    HK (completeGraph (Sites n)) (start n) (finish n) (vector n) := by
  refine ⟨by simp [start,finish],vector_nn n,?_,?_⟩
  · intro v;rw [degree]; split <;> rename_i h <;> simp [h]
  intro S hs
  rw [vector_cap]
  by_cases h : ∃ i j : Fin (n+1), separates (pt false i) (pt true j) S
  · obtain ⟨i,j,h⟩ := h
    split <;> linarith [broken S i j h]
  · exact unbroken S hs (fun i j => of_not_not (fun e => h ⟨i,j,e⟩))

end PathTSP.RingMetric
