import PathTSP.ParityLP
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

/-- Facets will be accessed by separation, not by enumerating all edge subsets. -/
structure Formulation (D : Finset E → Prop) (P : (E → ℝ) → Prop) : Prop where
  unit : ∀ J, D J → P (EdgeVec J)
  decompose : ∀ x, P x → ∃ l : Law (Finset E),
    (∀ i, l.pr (fun J => i ∈ J) = x i) ∧ ∀ J, 0 < l.w J → D J

variable {D : Finset E → Prop} {P : (E → ℝ) → Prop}

theorem sum_parts (f : E ⊕ E → ℝ) :
    ∑ i, f i = (∑ e, f (.inl e)) + ∑ e, f (.inr e) := by
  have eq : (univ : Finset (E ⊕ E)) = (univ.image Sum.inl) ∪ (univ.image Sum.inr) := by
    ext i;rcases i with a|a <;> simp
  have dis : Disjoint (univ.image (Sum.inl : E → E ⊕ E)) (univ.image Sum.inr) := by
    apply disjoint_left.mpr
    intro i a b
    obtain ⟨e,_,rfl⟩ := mem_image.mp a
    simp at b
  rw [eq,sum_union dis,sum_image (fun _ _ _ _ h => Sum.inl.inj h),
    sum_image (fun _ _ _ _ h => Sum.inr.inj h)]

theorem ParityLP.hull (a : V) (y : ParityLP g Q x) (ex : ∃ J, IsJoin g Q J) :
    ∃ l : Law (Finset E), (∀ i, l.pr (fun J => i ∈ J) = x i) ∧
      ∀ J, 0 < l.w J → IsJoin g Q J := by
  let col := fun (J : Joins g Q) (i : E ⊕ E) => match i with
    | .inl e => EdgeVec J.val e - x e
    | .inr e => x e - EdgeVec J.val e
  have dual : ∀ w : E ⊕ E → ℝ, (∀ i, 0 ≤ w i) → ∃ J, ∑ i, w i * col J i ≤ 0 := by
    intro w _
    let d := fun e => w (.inl e) - w (.inr e)
    obtain ⟨J,j,h⟩ := y.dual a ex d
    let I : Joins g Q := ⟨J,j⟩
    refine ⟨I,?_⟩
    suffices (∑ i, w i * col I i) = mass d J - cost d x by rw [this];exact sub_nonpos.mpr h
    rw [sum_parts,mass_univ,cost,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ J <;> simp [EdgeVec,wt,col,I,d,he] <;> ring
  obtain ⟨l,hl⟩ := simplex_separate col dual
  let f := fun i : Joins g Q => i.val
  refine ⟨l.push f,fun i => ?_,?_⟩
  · rw [Law.push_pr]
    have h := hl (.inl i)
    have k := hl (.inr i)
    simp only [col,Law.sub,Law.const] at h k
    have eq : l.pr (fun j => i ∈ f j) = l.avg (fun j => EdgeVec j.val i) := by
      unfold Law.pr
      congr 1;funext j
      by_cases m : i ∈ j.val <;> simp [EdgeVec,f,m]
    rw [eq]
    exact le_antisymm (sub_nonpos.mp h) (sub_nonpos.mp k)
  · intro J hj
    obtain ⟨i,_,rfl⟩ := l.push_pos f hj
    exact i.property

def restricted (g : Graph V E) (U : Finset E) (Q : Finset V) (x : E → ℝ) :=
  ParityLP g Q x ∧ ∀ e ∉ U, x e = 0

theorem parity_formulation (a : V) (hy : UnitCover g u) (U : Finset E) (Q : Finset V) :
    Formulation (Allowed g U Q) (restricted g U Q) := by
  constructor
  · rintro J ⟨m,j⟩
    exact ⟨integral_parity j,fun i h => if_neg (fun e => h (m e))⟩
  · rintro x ⟨h,zero⟩
    have even : Q.card % 2 = 0 := by
      by_contra hn
      have w : Wrong g Q univ ∅ := by simp [Wrong,Ne.symm hn]
      have z := h.rows univ ∅ w
      norm_num [cap,show cut g univ = ∅ from by ext;simp,mass] at z
    obtain ⟨l,m,j⟩ := h.hull a (hy.join Q even)
    refine ⟨l,m,fun J p => ⟨?_,j J p⟩⟩
    intro i hi
    by_contra bad
    have le := l.pr_lower (P := fun K => i ∈ K) hi
    rw [m,zero _ bad] at le
    exact (not_lt_of_ge le) p

end PathTSP.Opt
