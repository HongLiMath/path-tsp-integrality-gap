import PathTSP.Poly
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {P : (I → ℝ) → Prop}

def refineBy (P : (I → ℝ) → Prop) (c : I → ℝ) (v : ℝ) (x : I → ℝ) := P x ∧ c ⬝ᵥ x = v

theorem Face.restrict (h : Face R P) (q : Minimum P (fun z => c ⬝ᵥ z) x) :
    Face R (refineBy P c (c ⬝ᵥ x)) := by
  refine ⟨fun z m => h.sub z m.1,?_,?_⟩
  · have hc : Continuous (fun z => c ⬝ᵥ z) := by unfold dotProduct;fun_prop
    exact h.compact.inter_right (isClosed_eq hc continuous_const)
  rintro z ⟨p,e⟩ d l r a b j k
  obtain ⟨t,u⟩ := h.ends z p d l r a b j k
  have v := q.le _ t
  have w := q.le _ u
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,e] at v w
  have neg : c ⬝ᵥ d ≤ 0 := by
    by_contra! m
    linarith [mul_neg_of_neg_of_pos a m]
  have pos : 0 ≤ c ⬝ᵥ d := by
    by_contra! m
    linarith [mul_neg_of_pos_of_neg b m]
  exact ⟨⟨t,by rw [dotProduct_add,dotProduct_smul,le_antisymm neg pos];simp [e]⟩,
    ⟨u,by rw [dotProduct_add,dotProduct_smul,le_antisymm neg pos];simp [e]⟩⟩

def slackAt (R : Finset (Row I)) (x : I → ℝ) (i : ↥(allRows R)) := -i.val.score x
def derivative (R : Finset (Row I)) (d : I → ℝ) (i : ↥(allRows R)) := -(i.val.normal ⬝ᵥ d)

theorem nonzero_slope (R : Finset (Row I)) (m : d ≠ 0) :
    (∃ i, derivative R d i < 0) ∧ (∃ i, 0 < derivative R d i) := by
  have ex : ∃ i, d i ≠ 0 := by
    by_contra! no;exact m (funext no)
  obtain ⟨i,h⟩ := ex
  let a : ↥(allRows R) := ⟨hi i,hi_in R i⟩
  let b : ↥(allRows R) := ⟨lo i,lo_in R i⟩
  have e : derivative R d a = -d i := by rw [derivative];exact congrArg Neg.neg (hi_dot i d)
  have f : derivative R d b = d i := by simp only [derivative,b,lo_dot,neg_neg]
  rcases lt_or_gt_of_ne h with t|t
  · exact ⟨⟨b,by linarith⟩,⟨a,by linarith⟩⟩
  exact ⟨⟨a,by linarith⟩,⟨b,by linarith⟩⟩

theorem Face.corner (h : Face R P) (ex : ∃ x, P x) : ∃ x, P x ∧ Corner R x := by
  obtain ⟨x,m,last⟩ := last_face (slackAt R) P ex
  refine ⟨x,m,fun d p => ?_⟩
  by_contra n
  have l (i) : 0 ≤ slackAt R x i :=
    neg_nonneg.mpr (feasible.mp (h.sub _ m) _ i.property)
  have k (i) (s : slackAt R x i = 0) : derivative R d i = 0 :=
    neg_eq_zero.mpr (p _ i.property (neg_eq_zero.mp s))
  have eq (t : ℝ) : slackAt R (x + t • d) =
      fun i => slackAt R x i + t * derivative R d i := by
    funext i
    simp only [slackAt,derivative,Row.score,dotProduct_add,dotProduct_smul,smul_eq_mul]
    ring
  have ok (t : ℝ) (w : ∀ i, 0 ≤ slackAt R x i + t * derivative R d i) :
      Feas R (x + t • d) := by
    rw [feasible]
    intro r u
    apply neg_nonneg.mp
    change 0 ≤ slackAt R (x + t • d) ⟨r,u⟩
    rw [eq];exact w _
  obtain ⟨j,o⟩ := nonzero_slope R n
  obtain ⟨a,b,ha,hb,y,z,r,_⟩ := segment l k j o
  rw [← eq] at r
  exact last _ r (h.ends x m d a b ha hb (ok a y) (ok b z)).1

theorem Face.optimal (h : Face R P) (ex : ∃ x, P x) (c : I → ℝ) :
    ∃ x, Minimum P (fun y => c ⬝ᵥ y) x ∧ Corner R x := by
  have hc : Continuous (fun z => c ⬝ᵥ z) := by unfold dotProduct;fun_prop
  obtain ⟨x,hx,k⟩ := h.compact.exists_isMinOn ex hc.continuousOn
  have q : Minimum P (fun z => c ⬝ᵥ z) x := ⟨hx,fun y hy => k hy⟩
  obtain ⟨y,⟨m,v⟩,z⟩ := (h.restrict q).corner ⟨x,hx,rfl⟩
  exact ⟨y,⟨m,fun w u => v.le.trans (q.le w u)⟩,z⟩

end PathTSP.LP
