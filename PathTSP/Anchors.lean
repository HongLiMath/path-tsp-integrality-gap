import PathTSP.Groups
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}


variable {h : ℝ}

abbrev grp (g : Graph V E) (s t : V) (x u c : E → ℝ) (h : ℝ) :=
  g.π (hubEdges g s t x u c h)

structure Anchors (g : Graph V E) (s t : V) (x u c : E → ℝ) (h : ℝ) where
  pick : Hubs g s t x u c h → Finset V
  inB : ∀ i, pick i ∈ blocks g s t x u
  own : ∀ i, ∀ v ∈ pick i, grp g s t x u c h v = i
  best : ∀ v, gain g x (budget g s t x u) (block g s t x u v) ≤
    gain g x (budget g s t x u) (pick (grp g s t x u c h v))

theorem Setup.select (D : Setup g s t x u c p) (h : ℝ) :
    Nonempty (Anchors g s t x u c h) := by
  let π := grp g s t x u c h
  let f := fun v => gain g x (budget g s t x u) (block g s t x u v)
  have ex (i : Hubs g s t x u c h) : ∃ v, π v = i ∧ ∀ z, π z = i → f z ≤ f v := by
    obtain ⟨w,hw⟩ := g.π_surj _ i
    let S := univ.filter fun v => π v = i
    obtain ⟨v,hv,m⟩ := exists_max_image S f ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
    exact ⟨v,(mem_filter.mp hv).2,fun z hz => m z (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩
  choose b hb max using ex
  refine ⟨fun i => block g s t x u (b i),fun _ => block_in ..,?_,fun v => max (π v) v rfl⟩
  intro i v hv
  exact (Graph.π_eq.mpr (D.link_block (block_mem.mp hv)).symm).trans (hb i)

namespace Anchors
variable (P : Anchors g s t x u c h)

def set := univ.image P.pick

theorem inj : Function.Injective P.pick := by
  intro i j eq
  obtain ⟨v,hv⟩ := block_nonempty (P.inB i)
  exact (P.own _ _ hv).symm.trans (P.own _ _ (eq ▸ hv))

theorem sum (f : Finset V → ℝ) : ∑ A ∈ P.set, f A = ∑ i, f (P.pick i) :=
  sum_image P.inj.injOn

theorem pays (D : Setup g s t x u c p) :
    2 + mass u (univ.filter (fun e => h ≤ c e)) ≤
    2 * ∑ A ∈ P.set, gain g x (budget g s t x u) A := by
  let π := grp g s t x u c h
  let q := fun i => gain g x (budget g s t x u) (P.pick i)
  have nn (i) : 0 ≤ q i := D.gain_nn (P.inB i)
  have root : 1 ≤ q (π s) := by
    have b := P.best s
    rw [D.endblocks.1,gain_single s (Or.inl rfl)] at b
    exact b
  obtain ⟨f,hf,inj⟩ := D.witness.orient D.inj c D.order h π
    (fun _ _ e => link_steps (Graph.π_eq.mp e))
  have pay (e) (he : e ∈ Big c u h) : u e ≤ 2 * q (f e) := by
    have hp := (mem_filter.mp he).2.2
    rcases (hf e he).1 with l|r
    · rw [l]
      exact (D.gain_edge hp (Or.inl rfl)).trans
        (mul_le_mul_of_nonneg_left (P.best _) (by norm_num))
    · rw [r]
      exact (D.gain_edge hp (Or.inr rfl)).trans
        (mul_le_mul_of_nonneg_left (P.best _) (by norm_num))
  have lo := assignment_budget u _ q nn root f inj (fun e he => (hf e he).2) pay
  have eq : mass u (Big c u h) = mass u (univ.filter (fun e => h ≤ c e)) := by
    apply sum_subset (fun i hi =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)
    intro i hi hno
    exact le_antisymm (le_of_not_gt fun e => hno
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2,e⟩)) (D.witness.1 i).1
  rw [eq] at lo
  rw [P.sum]
  change _ ≤ 2 * ∑ i, q i
  linarith

end Anchors
end PathTSP
