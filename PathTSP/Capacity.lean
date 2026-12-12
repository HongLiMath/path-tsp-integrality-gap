import PathTSP.Assign
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {E V : Type} [Fintype E] [Fintype V] {g : Graph V E}
  {s t : V} {x u : E → ℝ} {p : E → ℕ}

theorem degree_sum (g : Graph V E) (w : E → ℝ) (S : Finset V) :
    ∑ v ∈ S, cap g w {v} = 2 * mass w (inside g S) + cap g w S := by
  simp only [cap,mass_univ]
  rw [sum_comm,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have point (v : V) : wt w (cut g {v}) e =
      (if g.src e = v then w e else 0) + (if g.dst e = v then w e else 0) := by
    by_cases a : g.src e = v
    · have b : g.dst e ≠ v := fun h => g.ne e (a.trans h.symm)
      simp [wt,a,b]
    · simp [wt,a]
  simp only [point,sum_add_distrib,sum_ite_eq]
  simp only [wt,mem_cut,mem_inside]
  by_cases a : g.src e ∈ S <;> by_cases b : g.dst e ∈ S <;> simp [a,b,two_mul]

theorem HK.degree_sum (h : HK g s t x) (S : Finset V) :
    2 * mass x (inside g S) + cap g x S =
     2 * (S.card:ℝ) - (if s ∈ S then (1:ℝ) else 0) - (if t ∈ S then (1:ℝ) else 0) := by
  rw [← PathTSP.degree_sum]
  have aux (v : V) : cap g x {v} = (2:ℝ) - (if s = v then 1 else 0)
      - (if t = v then 1 else 0) := by
    rw [h.deg]
    by_cases a : s = v
    · subst v
      simp [h.distinct.symm]; norm_num
    · by_cases b : t = v <;> simp [a,b,Ne.symm a,eq_comm] <;> norm_num
  simp only [aux,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq]
  ring

theorem HK.total (h : HK g s t x) : mass x univ = (Fintype.card V:ℝ) - 1 := by
  have h1 : inside g univ = univ := by ext; simp
  have h2 : cut g univ = ∅ := by ext; simp
  have d := h.degree_sum univ
  simp only [h1,cap,h2,show mass x ∅ = 0 by simp [mass],mem_univ,ite_true,card_univ] at d
  linarith

theorem HK.forest (h : HK g s t x) (S : Finset V) (ne : S.Nonempty) :
    mass x (inside g S) ≤ (S.card:ℝ) - 1 := by
  by_cases he : S = univ
  · subst S
    rw [show inside g univ = univ by ext; simp,h.total,card_univ]
  have cs := h.cuts S ⟨ne,he⟩
  have ds := h.degree_sum S
  by_cases a : s ∈ S <;> by_cases b : t ∈ S <;>
    simp [a,b,separates] at cs ds <;> linarith

theorem HK.edge_bound (h : HK g s t x) (e : E) : x e ≤ 1 := by
  let S : Finset V := {g.src e, g.dst e}
  have he : e ∈ inside g S := by simp [S]
  have le : x e ≤ mass x (inside g S) :=
    single_le_sum (f := x) (fun i _ => h.nn i) he
  have c : S.card = 2 := by simp [S,g.ne e]
  have val := h.forest S (by simp [S])
  rw [c] at val
  norm_num at val
  exact le.trans val

def slack (g : Graph V E) (x : E → ℝ) (A : Finset V) :=
  (A.card:ℝ) - 1 - mass x (inside g A)

structure Middle (g : Graph V E) (s t : V) (x u : E → ℝ)
    (A L : Finset V) : Prop where
  nonempty : A.Nonempty
  left : s ∈ L
  right : t ∉ A ∪ L
  disj : Disjoint A L
  tightL : cap g (x + u) L = 2
  tightR : cap g (x + u) (A ∪ L) = 2
  block : ∀ v ∈ A, ∀ w ∈ A, SameBlock g s t x u v w

theorem Witnessed.no_internal (hw : Witnessed g s t x u p) {A : Finset V}
    (h : ∀ v ∈ A, ∀ w ∈ A, SameBlock g s t x u v w) :
    mass u (inside g A) = 0 := by
  apply sum_eq_zero
  intro e he
  obtain ⟨ha,hb⟩ := mem_inside.mp he
  apply le_antisymm _ (hw.1 e).1
  by_contra! hpos
  obtain ⟨S,hn,hc,ht,_⟩ := hw.2.2 e hpos
  exact mem_cut.mp hc (h _ ha _ hb S hn ht)

theorem Middle.balance {A L : Finset V} (ha : Middle g s t x u A L)
    (hk : HK g s t x) (hw : Witnessed g s t x u p) :
    cap g (x+u) A / 2 = 1 + slack g x A + cap g u A / 2 ∧
    cap g (x+u) A / 2 ≤ 2 ∧ 0 ≤ slack g x A ∧ slack g x A ≤ 1 := by
  have hs : s ∉ A := fun h => disjoint_left.mp ha.disj h ha.left
  have ht : t ∉ A := fun h => ha.right (mem_union_left L h)
  have ds := hk.degree_sum A
  simp only [if_neg hs,if_neg ht] at ds
  have eq : cap g (x+u) A / 2 = 1 + slack g x A + cap g u A / 2 := by
    unfold cap slack
    unfold cap at ds
    rw [mass_add]
    linarith
  have le : cap g (x+u) A / 2 ≤ 2 := by
    have cs := cap_diff g (x := x+u) (fun i => add_nonneg (hk.nn i) (hw.1 i).1)
      (A ∪ L) L
    have sd : (A ∪ L) \ L = A := by
      ext v
      have aux : v ∈ A → v ∉ L := fun hv => disjoint_left.mp ha.disj hv
      simp only [mem_sdiff,mem_union]
      tauto
    rw [sd,ha.tightL,ha.tightR] at cs
    have nn : 0 ≤ cap g (x+u) (L \ (A ∪ L)) :=
      mass_nonneg (fun i => add_nonneg (hk.nn i) (hw.1 i).1) _
    linarith
  have nn : 0 ≤ cap g u A := mass_nonneg (fun i => (hw.1 i).1) _
  exact ⟨eq,le,sub_nonneg.mpr (hk.forest A ha.nonempty),by linarith⟩

end PathTSP
