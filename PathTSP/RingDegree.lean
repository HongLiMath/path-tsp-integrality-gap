import PathTSP.RingVector
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.RingMetric
variable {n : ℕ}


def atPt {V : Type} (v a : V) : ℝ := if a = v then 1 else 0

theorem cross_pt {V : Type} (v : V) {a b : V} (ne : a ≠ b) :
    crossing {v} a b = atPt v a + atPt v b := by
  by_cases i : a = v
  · subst a;simp [crossing,separates,atPt,Ne.symm ne]
  · by_cases j : b = v <;> simp [crossing,separates,atPt,i,j]

theorem tri_pt {V : Type} (v : V) {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    tri (crossing {v}) a b c = atPt v a + atPt v b + atPt v c := by
  rw [tri,cross_pt v ab,cross_pt v ac,cross_pt v bc];ring

theorem ridge_pt (v : Sites n) (k : Bool) :
    ridge (crossing {v}) k + atPt v (first n k) + atPt v (last n k) =
      2 * ∑ i : Fin (n+1), atPt v (pt k i) := by
  let f := fun i : Fin (n+1) => atPt v (pt k i)
  have eq : ridge (crossing {v}) k =
      ∑ i : Fin n, (f i.castSucc + f i.succ) := by
    apply sum_congr rfl
    intro i _
    apply cross_pt
    intro h
    have z : i.castSucc = i.succ := (Prod.mk.inj (Sum.inr.inj h)).2
    have u := congrArg Fin.val z
    simp at u
  rw [eq,sum_add_distrib]
  change _ + f 0 + f (Fin.last n) = 2 * ∑ i, f i
  linarith [split_front f,split_back f]

theorem degree (v : Sites n) :
    cap (completeGraph (Sites n)) (vector n) {v} =
      if v = start n ∨ v = finish n then 1 else 2 := by
  rw [vector_cap,rim,tri_pt v (by simp [start,first,pt]) (by simp [start,first,pt])
    (by simp [first,pt]),tri_pt v (by simp [finish,last,pt]) (by simp [finish,last,pt])
    (by simp [last,pt])]
  have total : atPt v (start n) + atPt v (finish n) +
      2 * (∑ i : Fin (n+1), atPt v (pt false i)) +
      2 * (∑ i : Fin (n+1), atPt v (pt true i)) =
      if v = start n ∨ v = finish n then 1 else 2 := by
    rcases v with b|⟨b,i⟩ <;> cases b <;> simp [atPt,start,finish,pt,sum_ite_eq']
  rw [← total]
  linarith [ridge_pt v true,ridge_pt v false]
end PathTSP.RingMetric
