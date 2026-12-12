import PathTSP.Canonical
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


def Denoms (B : ℕ) (c d : I → ℝ) :=
  ∀ i, Integral (d i) ∧ d i ≠ 0 ∧ |d i| ≤ 2^B ∧ Integral (d i*c i) ∧ |d i*c i| ≤ 2^B

theorem denoms_iff : (∀ i, Size B (c i)) ↔ ∃ d, Denoms B c d := by
  constructor
  · intro k
    unfold Size at k
    choose d h using k
    exact ⟨d,h⟩
  rintro ⟨d,h⟩ i
  exact ⟨d i,h i⟩

theorem iprod (d : I → ℝ) (m : ∀ i, Integral (d i)) (S : Finset I) : Integral (∏ i ∈ S, d i) := by
  induction S using Finset.induction_on with
  | empty => simpa using int_one
  | @insert i S k ih => rw [prod_insert k];exact int_mul (m _) ih

def scaleBy (d : I → ℝ) := |∏ i, d i|
def encode (c d : I → ℝ) := fun i => ⌊scaleBy d * c i⌋
def encBits (n B : ℕ) := n*B + B

theorem Denoms.valid (h : Denoms B c d) :
    Fits (encode c d) (encBits (Fintype.card I) B) ∧ Encodes (encode c d) c := by
  have ex : (∏ i, d i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => (h i).2.1)
  have v : scaleBy d ≤ 2^(Fintype.card I * B) := by
    rw [scaleBy,abs_prod,Nat.mul_comm,pow_mul]
    exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => (h i).2.2.1)).trans_eq (by simp)
  have e (i) : coeff (encode c d) i = scaleBy d * c i := by
    have k : Integral ((∏ j, d j) * c i) := by
      rw [← prod_erase_mul _ d (mem_univ i),mul_assoc]
      exact int_mul (iprod d (fun j => (h j).1) _) (h i).2.2.2.1
    have t : Integral (scaleBy d*c i) := by
      unfold scaleBy
      rcases le_total 0 (∏ j, d j) with l|l
      · rwa [abs_of_nonneg l]
      rw [abs_of_nonpos l,neg_mul]
      simpa using int_zero.sub k
    obtain ⟨a,z⟩ := t
    simp [coeff,encode,z]
  refine ⟨fun i => ?_,_,abs_pos.mpr ex,e⟩
  rw [e,encBits]
  exact prodBound (by simpa [scaleBy] using v) (Size.abs ⟨d i,h i⟩)

theorem implement (o : Probe R) (m : Bounds R H) (h : Denoms B c d) :
    ideal R c = optimize o (H + encBits (Fintype.card I) B) (encode c d) := by
  obtain ⟨f,e⟩ := h.valid
  exact ideal_eq o (m.mono (Nat.le_add_right ..))
    (fun i => (f i).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..))) e

theorem first_corner {P : (I → ℝ) → Prop} (h : Face R P) (f : first univ.toList P x) : Corner R x := by
  have e (l : List I) (P : (I → ℝ) → Prop) (a : Face R P) (k : first l P x) :
      ∃ y, P y ∧ Corner R y ∧ ∀ i ∈ l, x i = y i := by
    induction l generalizing P with
    | nil =>
      obtain ⟨y,j,z⟩ := a.corner ⟨x,k⟩
      exact ⟨y,j,z,by simp⟩
    | cons i l ih =>
      rw [first] at k
      have w : Minimum P (fun y => coeff (coordinate i) ⬝ᵥ y) x := by
        rw [show (fun y => coeff (coordinate i) ⬝ᵥ y) = fun y => y i from funext (coordinate_dot i)]
        exact k.1
      have m : Face R (fun y => P y ∧ y i = x i) := by
        have z := a.restrict w
        rw [show refineBy P (coeff (coordinate i)) (coeff (coordinate i) ⬝ᵥ x) =
          (fun y => P y ∧ y i = x i) from by funext y;rw [refineBy,coordinate_dot,coordinate_dot]] at z
        exact z
      obtain ⟨y,⟨t,u⟩,r,j⟩ := ih _ m k.2
      exact ⟨y,t,r,fun i mi => (List.mem_cons.mp mi).elim (fun z => by rw [z,u]) (j i)⟩
  obtain ⟨y,_,k,j⟩ := e _ P h f
  rw [show x = y from funext fun i => j _ (by simp)]
  exact k

theorem output_size (h : Bounds R B) (e : ideal R c = some x) (i : I) :
    Size (vertexBits (Fintype.card I) B) (x i) := by
  have a : Canon (Feas R) c x := by
    rw [ideal] at e
    split at e
    · rename_i k
      rw [← Option.some.inj e];exact (canonical R c k).choose_spec
    contradiction
  have m : Minimum (Feas R) (fun y => c ⬝ᵥ y) x := a.1
  have t := first_corner ((whole R).restrict m) a.2
  obtain ⟨v,j,l,u,f⟩ := t.grid h
  have z := zero_le_one.trans l
  refine ⟨v,j,ne_of_gt (zero_lt_one.trans_le l),by rwa [abs_of_nonneg z],f i,?_⟩
  obtain ⟨p,k⟩ := m.valid.1 i
  rw [abs_of_nonneg (mul_nonneg z p)]
  exact (mul_le_of_le_one_right z k).trans u

end PathTSP.LP
