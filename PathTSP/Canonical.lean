import PathTSP.ReconBits
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


def first : List I → ((I → ℝ) → Prop) → (I → ℝ) → Prop
  | [], P, x => P x
  | i::l, P, x => Minimum P (fun y => y i) x ∧ first l (fun y => P y ∧ y i = x i) x

variable {P : (I → ℝ) → Prop} {l : List I}

theorem first_mem (a : first l P x) : P x := by
  cases l with
  | nil => exact a
  | cons _ _ => exact a.1.valid

theorem first_exists (h : Face R P) (k : ∃ x, P x) (l : List I) : ∃ x, first l P x := by
  induction l generalizing P with
  | nil => exact k
  | cons i l ih =>
    obtain ⟨z,m,_⟩ := h.optimal k (coeff (coordinate i))
    have t := h.restrict m
    have u : (fun y => coeff (coordinate i) ⬝ᵥ y) = (fun y => y i) :=
      funext (coordinate_dot i)
    rw [u] at m
    have eq : refineBy P (coeff (coordinate i)) (coeff (coordinate i) ⬝ᵥ z) =
        fun y => P y ∧ y i = z i := by funext y;rw [refineBy,coordinate_dot,coordinate_dot]
    rw [eq] at t
    obtain ⟨y,j⟩ := ih t ⟨z,m.valid,rfl⟩
    obtain ⟨v,e⟩ := first_mem j
    rw [← e] at j
    exact ⟨y,⟨v,fun w u => e.le.trans (m.le _ u)⟩,j⟩

theorem first_rank (no : l.Nodup) (h : first l P x) :
    ∃ p : I → ℕ, ∀ i ∈ l, ∀ y, P y →
      (∀ j ∈ l, p j < p i → y j = x j) → x i ≤ y i := by
  induction l generalizing P with
  | nil => exact ⟨fun _ => 0,by simp⟩
  | cons i l ih =>
    rw [first] at h
    obtain ⟨ne,n⟩ := List.nodup_cons.mp no
    obtain ⟨p,r⟩ := ih n h.2
    let f := fun j => if j = i then 0 else p j+1
    refine ⟨f,fun j m y u k => ?_⟩
    rcases List.mem_cons.mp m with e|e
    · rw [e];exact h.1.le _ u
    have ji : j ≠ i := fun z => ne (z ▸ e)
    have a := k _ (List.mem_cons_self ..) (by simp [f,ji])
    apply r _ e _ ⟨u,a⟩
    intro z w t
    have zi : z ≠ i := fun b => ne (b ▸ w)
    exact k z (List.mem_cons_of_mem _ w) (by simp [f,ji,zi,t])

def Canon (P : (I → ℝ) → Prop) (c x : I → ℝ) :=
  Minimum P (cost c) x ∧ first univ.toList (fun y => P y ∧ cost c y = cost c x) x

theorem Canon.ok (h : Canon P c x) : Opt.LexMin P c x := by
  obtain ⟨p,k⟩ := first_rank (nodup_toList _) h.2
  exact ⟨h.1,p,fun i y a b e => k i (by simp) y ⟨a,b⟩ (fun j _ l => e j l)⟩

theorem canonical (R : Finset (Row I)) (c : I → ℝ) (k : ∃ x, Feas R x) :
    ∃ x, Canon (Feas R) c x := by
  obtain ⟨x,m,_⟩ := (whole R).optimal k c
  obtain ⟨y,f⟩ := first_exists ((whole R).restrict m) ⟨x,m.valid,rfl⟩ univ.toList
  obtain ⟨v,e⟩ := first_mem f
  unfold refineBy at f
  rw [← e] at f
  exact ⟨y,⟨v,fun z u => e.le.trans (m.le z u)⟩,f⟩

def ideal (R : Finset (Row I)) (c : I → ℝ) : Option (I → ℝ) :=
  if h : ∃ x, Feas R x then some (canonical R c h).choose else none

theorem ideal_ok (R : Finset (Row I)) (c : I → ℝ) : Opt.Answer (Feas R) c (ideal R c) := by
  rw [ideal]
  split
  · rename_i k
    exact (canonical R c k).choose_spec.ok
  assumption

theorem first_fill (o : Probe R) (s : Stage R U B) (h : first l (Feas (R ∪ U)) x) :
    ∀ i ∈ l, fill o B l U i = x i := by
  induction l generalizing U with
  | nil => simp
  | cons j l ih =>
    rw [first] at h
    let v := coordinate j
    let z := selectRat o B U v
    let W := pinned B U v z
    let t := scalar (Fintype.card I) B z
    have a : Stage R W B ∧ (∀ y, Feas (R ∪ W) y ↔ Feas (R ∪ U) y ∧ y j = t) ∧
        ∀ y, Feas (R ∪ U) y → t ≤ y j := by
      simpa only [coordinate_dot] using pin_face o s (coordinate_fit j B)
    obtain ⟨y,m⟩ := a.1.existsPoint
    obtain ⟨u,e⟩ := (a.2.1 y).mp m
    have b : t = x j := le_antisymm (a.2.2 _ h.1.valid) ((h.1.le _ u).trans_eq e)
    have f : (fun y => Feas (R ∪ U) y ∧ y j = x j) = Feas (R ∪ W) := by
      funext y;rw [← b];exact propext (a.2.1 y).symm
    have k := h.2
    rw [f] at k
    intro i mi
    change Function.update (fill o B l W) j t i = _
    by_cases q : i = j
    · rw [q,Function.update_self,b]
    rw [Function.update_of_ne q]
    exact ih a.1 k _ ((List.mem_cons.mp mi).resolve_left q)

def Encodes (w : I → ℤ) (c : I → ℝ) := ∃ v : ℝ, 0 < v ∧ ∀ i, coeff w i = v*c i

theorem Encodes.dot {w : I → ℤ} (h : Encodes w c) (x y : I → ℝ) :
    coeff w ⬝ᵥ x ≤ coeff w ⬝ᵥ y ↔ cost c x ≤ cost c y := by
  obtain ⟨v,p,e⟩ := h
  simp only [cost,dotProduct,e,mul_assoc,← mul_sum]
  exact ⟨fun j => le_of_mul_le_mul_left j p,fun j => mul_le_mul_of_nonneg_left j p.le⟩

/-- All positive integer rescalings give *the same* answer, including ties. -/
theorem ideal_eq (o : Probe R) {w : I → ℤ} (h : Bounds R B) (f : Fits w B)
    (e : Encodes w c) : ideal R c = optimize o B w := by
  rw [ideal,optimize]
  split
  · rename_i a
    rw [if_pos ((ask_ok o h).1.mpr a)]
    let x := (canonical R c a).choose
    have k : Canon (Feas R) c x := (canonical R c a).choose_spec
    let z := selectRat o B ∅ w
    let V := pinned B ∅ w z
    let v := scalar (Fintype.card I) B z
    have p : Stage R V B ∧ (∀ y, Feas (R ∪ V) y ↔ Feas R y ∧ coeff w ⬝ᵥ y = v) ∧
        ∀ y, Feas R y → v ≤ coeff w ⬝ᵥ y := by
      simpa only [union_empty] using pin_face o (Stage.start h a) f
    obtain ⟨u,m⟩ := p.1.existsPoint
    obtain ⟨l,t⟩ := (p.2.1 u).mp m
    have val : coeff w ⬝ᵥ x = v := le_antisymm (((e.dot x u).mpr (k.1.le _ l)).trans_eq t)
      (p.2.2 x k.1.valid)
    have eq : (fun y => Feas R y ∧ cost c y = cost c x) = Feas (R ∪ V) := by
      funext y
      apply propext
      rw [p.2.1 y,← val,le_antisymm_iff,le_antisymm_iff (a := coeff w ⬝ᵥ y),e.dot,e.dot]
    have b := k.2
    rw [eq] at b
    exact congrArg some (funext fun i => (first_fill o p.1 b i (by simp)).symm)
  · rename_i a
    rw [if_neg (mt (ask_ok o h).1.mp a)]

end PathTSP.LP
