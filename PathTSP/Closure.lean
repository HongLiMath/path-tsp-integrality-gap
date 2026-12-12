import PathTSP.Lex
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Opt
open DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


variable {Q Z : Finset V} {C H : Finset E}

def ClosedSet (I : Finset (E × E)) (A B : Finset E) (J : Finset E) :=
  A ⊆ J ∧ Disjoint B J ∧ ∀ z ∈ I, z.1 ∈ J → z.2 ∈ J

structure OrderLP (I : Finset (E × E)) (A B : Finset E) (x : E → ℝ) : Prop where
  box : ∀ i, 0 ≤ x i ∧ x i ≤ 1
  pins : ∀ i ∈ A, x i = 1
  zeros : ∀ i ∈ B, x i = 0
  arcs : ∀ z ∈ I, x z.1 ≤ x z.2

theorem closure_formulation (I : Finset (E × E)) (A B : Finset E) (n : A.Nonempty) :
    Formulation (ClosedSet I A B) (OrderLP I A B) := by
  constructor
  · rintro J ⟨a,b,m⟩
    refine ⟨fun i => by unfold EdgeVec;split <;> simp,fun i h => if_pos (a h),
      fun i h => if_neg (disjoint_left.mp b h),?_⟩
    intro z h
    by_cases f : z.1 ∈ J
    · simp [EdgeVec,f,m z h f]
    · unfold EdgeVec;rw [if_neg f];split <;> simp
  · intro x ok
    let d := buildGrid x fun i => (ok.box i).1
    have low (v : ↥d.levels) : 0 < v.val := d.pos _ v.property
    have high (b) (k : b ∈ d.levels) : b ≤ 1 := by
      obtain ⟨i,rfl⟩ := d.only b k
      exact (ok.box i).2
    obtain ⟨i,hi⟩ := n
    have attach (f : ℝ → ℝ) : ∑ v : ↥d.levels, f v.val = ∑ v ∈ d.levels, f v := by
      rw [show (univ : Finset (↥d.levels)) = d.levels.attach from by ext;simp]
      exact Finset.sum_attach d.levels f
    have val : ∑ v : ↥d.levels, d.width v.val = 1 := by
      rw [attach d.width]
      have z := d.recovers i
      rw [ok.pins i hi] at z
      exact (sum_congr rfl fun b m => (if_pos (high b m)).symm).trans z
    let q : Law (↥d.levels) := ⟨fun v => d.width v.val,fun v => d.nn _ v.property,val⟩
    let f : ↥d.levels → Finset E := fun v => univ.filter fun e => v.val ≤ x e
    refine ⟨q.push f,fun e => ?_,fun J j => ?_⟩
    · rw [Law.push_pr,Law.pr_sum]
      refine Eq.trans ?_ ((attach (fun b => if b ≤ x e then d.width b else 0)).trans (d.recovers e))
      apply sum_congr rfl
      intro v _
      by_cases j : v.val ≤ x e <;> simp [q,f,j]
    obtain ⟨v,_,rfl⟩ := q.push_pos f j
    refine ⟨?_,disjoint_left.mpr ?_,?_⟩
    · exact fun a ha => mem_filter.mpr ⟨mem_univ _,by rw [ok.pins a ha];exact high _ v.property⟩
    · intro a ha m
      have z := (mem_filter.mp m).2
      rw [ok.zeros a ha] at z
      exact not_le_of_gt (low v) z
    · exact fun z h m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.trans (ok.arcs _ h)⟩

end PathTSP.Opt
