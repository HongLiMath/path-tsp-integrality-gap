import PathTSP.Extreme
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Net

variable {V E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {a b : V} {w : E → ℝ} {r D : ℝ} {p q : Law (Finset E)}
    {A B S : Finset V} {K L J C : Finset E} {f : E}

theorem atoms {D : ℝ} (hd : 0 < D) (hn : ∀ e, 0 ≤ w e) (hm : mass w univ ≤ D) :
    ∃ p : Law (Finset E), ∀ e, D * p.pr (fun K => e ∈ K) = w e := by
  let f := fun i => w i / D
  have fs : ∑ i, f i ≤ 1 := by
    unfold f
    rw [← sum_div,div_le_iff₀ hd,one_mul]
    exact hm
  let p : Law (Finset E) := {
    w := fun K => (if K = ∅ then 1 - ∑ i, f i else 0) +
      ∑ i, if K = {i} then f i else 0
    nonneg := fun K => by
      apply add_nonneg
      · split; exact sub_nonneg.mpr fs; exact le_rfl
      · apply sum_nonneg
        intro i _
        split; exact div_nonneg (hn i) hd.le; exact le_rfl
    one := by rw [sum_add_distrib,sum_comm]; simp }
  refine ⟨p,fun e => ?_⟩
  have k : p.pr (fun K => e ∈ K) = ∑ K ∈ univ.filter (fun K : Finset E => e ∈ K), p.w K := by
    rw [Law.pr_sum,sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases i : e ∈ j <;> simp [i]
  rw [k]
  simp only [p]
  rw [sum_add_distrib,sum_comm]
  simp [sum_ite_eq',f,mul_div_cancel₀ _ hd.ne']

theorem Valid.one (h : G.Valid a b w r) (hn : Fintype.card V ≤ 1) : G.Solved a b w r := by
  have small := Fintype.card_le_one_iff.mp hn
  refine ⟨mass w univ,fun D hd hm => ?_⟩
  obtain ⟨p,hp⟩ := atoms hd h.nn hm
  refine ⟨p,?_,hp,?_⟩
  · intro K _ S
    have eq : G.δ S = ∅ := by ext e; simp [small (G.src e) (G.dst e)]
    simp [eq]
  · intro S sep
    exact False.elim (sep (by rw [small a b]))

def deg (G : Net V E) (w : E → ℝ) (v : V) := (positive w (G.δ {v})).card

theorem handshake (G : Net V E) (w : E → ℝ) :
    ∑ v, G.deg w v ≤ 2 * (supp w).card := by
  have eq (v : V) : G.deg w v = ∑ i ∈ supp w, if i ∈ G.δ {v} then 1 else 0 := by
    have sub : (supp w).filter (fun i => i ∈ G.δ {v}) = positive w (G.δ {v}) := by
      ext; simp [and_comm]
    rw [← sum_filter,sub]; simp [deg]
  simp only [eq]
  rw [sum_comm]
  have b (i : E) (hi : i ∈ supp w) :
      (∑ v, if i ∈ G.δ {v} then 1 else 0 : ℕ) ≤ 2 := by
    calc
      _ ≤ ∑ v, ((if G.src i = v then 1 else 0) + (if G.dst i = v then 1 else 0)) := by
        apply sum_le_sum
        intro v _
        by_cases j : G.src i = v <;> by_cases k : G.dst i = v <;> simp [j,k]
      _ = 2 := by rw [sum_add_distrib]; simp
  simpa [Nat.mul_comm] using sum_le_sum b

theorem small_twins (hv : Fintype.card V = 2) {u v : V} (ne : u ≠ v) :
    G.δ {u} = G.δ {v} := by
  have eq : univ = ({u,v} : Finset V) := (eq_of_subset_of_card_le (subset_univ _)
    (by simp [ne,hv])).symm
  have e : univ \ ({u} : Finset V) = {v} := by
    rw [eq]
    ext i
    by_cases k : i = u <;> simp [k,ne]
  rw [← G.δ_compl {u},e]

end PathTSP.Net
