import PathTSP.Consecutive
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.RingMetric
variable {n : ℕ}


def ridge (f : Sites n → Sites n → ℝ) (k : Bool) :=
  ∑ i : Fin n, f (pt k i.castSucc) (pt k i.succ)
def tri {V : Type} (f : V → V → ℝ) (a b c : V) := (f a b + f a c + f b c)/2

def rim (f : Sites n → Sites n → ℝ) :=
  ridge f false + ridge f true +
  tri f (start n) (first n false) (first n true) +
  tri f (finish n) (last n false) (last n true)

def vector (n : ℕ) (e : PairE (Sites n)) := rim (n := n) (flag e)

theorem vector_nn (n) (K : PairE (Sites n)) : 0 ≤ vector n K := by
  have flag_nn (v z : Sites n) : 0 ≤ flag K v z := by unfold flag;split <;> norm_num
  have r (k) : 0 ≤ ridge (n := n) (flag K) k := sum_nonneg fun _ _ => flag_nn _ _
  have t (a b c) : 0 ≤ tri (flag K) a b c :=
    div_nonneg (add_nonneg (add_nonneg (flag_nn _ _) (flag_nn _ _)) (flag_nn _ _)) (by norm_num)
  exact add_nonneg (add_nonneg (add_nonneg (r _) (r _)) (t ..)) (t ..)

theorem vector_cost (d : Sites n → Sites n → ℝ) (self : ∀ v, d v v = 0)
    (sym : ∀ v w, d v w = d w v) :
    cost (priced (completeGraph (Sites n)) d) (vector n) = rim (n := n) d := by
  let c := priced (completeGraph (Sites n)) d
  have key (a b : Sites n) : ∑ K, c K * flag K a b = d a b := flags d self sym a b
  have tr (a b e : Sites n) : ∑ K, c K * tri (flag K) a b e = tri d a b e := by
    simp only [tri,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,key]
  have rd (k : Bool) : ∑ K, c K * ridge (n := n) (flag K) k = ridge d k := by
    simp only [ridge,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => key _ _
  change (∑ K, c K * rim (n := n) (flag K)) = rim d
  simp only [rim,mul_add,sum_add_distrib,tr,rd]

theorem vector_cap (S : Finset (Sites n)) :
    cap (completeGraph (Sites n)) (vector n) S = rim (crossing S) := by
  rw [cut_price]
  exact vector_cost _ (fun v => by simp [crossing,separates]) (crossing_symm _)

theorem vector_bound (n : ℕ) :
    cost (priced (completeGraph (Sites n)) (dist (code n))) (vector n) ≤ 2*((n:ℝ)+2) := by
  have h := metric (code n)
  rw [vector_cost _ h.self h.symm,rim,tri,tri]
  have rd (k : Bool) : ridge (dist (code n)) k ≤ (n:ℝ) := by
    have c := sum_le_sum (s := univ) (fun i _ => step_cost (n := n) k i)
    simpa [ridge] using c
  linarith [rd true,rd false,at_start n false,at_start n true,connector_first n,
    at_end n false,at_end n true,connector_last n,h.symm (finish n) (last n false),
    h.symm (finish n) (last n true)]

end PathTSP.RingMetric
