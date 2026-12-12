import PathTSP.Dyadic
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Ell
variable {I : Type} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} {r c q x y z : I → ℝ} {a b d L : ℝ}

/-- Positive answers certify feasibility, without requiring the query itself
to be feasible. Negative answers can also be certified by a constant row. -/
inductive Response (I : Type) where
  | yes
  | no
  | plane (q : I → ℝ) (d : ℝ)

def Correct (W : (I → ℝ) → Prop) (C B : ℕ) (y : I → ℝ) : Response I → Prop
  | .yes => ∃ x, W x
  | .no => ¬∃ x, W x
  | .plane q d => sqBounds q C ∧ d ≤ q ⬝ᵥ y ∧
    ∀ x, W x → ∀ z, Around x B z → q ⬝ᵥ z ≤ d

structure Separator (W : (I → ℝ) → Prop) (C B : ℕ) where
  ask : (I → ℝ) → Response I
  sound : ∀ y, Correct W C B y (ask y)
  box : ∀ x, W x → ∀ i, 0 ≤ x i ∧ x i ≤ 1

variable {W : (I → ℝ) → Prop} {C B k : ℕ} {m : Shape I} (s : Separator W C B)

structure Invariant (W : (I → ℝ) → Prop) (B k : ℕ) (m : Shape I) : Prop where
  prog : m.Progress k
  took : k ≠ 0 → 0 < Fintype.card I
  keeps : ∀ x, W x → ∀ z, Around x B z → m.inside z

def move (C k : ℕ) (m : Shape I) (q : I → ℝ) (d : ℝ) :=
  m.update q d (axis m q C k)

def loop : ℕ → ℕ → Shape I → Bool × ℕ
  | 0, _, _ => (false,0)
  | t+1, k, m =>
    match s.ask m.center with
    | .yes => (true,1)
    | .no => (false,1)
    | .plane q d =>
      let v := loop t (k+1) (move C k m q d)
      (v.1,v.2+1)

theorem loop_time (t k : ℕ) (m : Shape I) : (loop s t k m).2 ≤ t := by
  induction t generalizing k m with
  | zero => simp [loop]
  | succ t ih =>
    rw [loop]
    split
    · simp
    · simp
    exact Nat.add_le_add_right (ih ..) _

theorem loop_ok (inv : Invariant W B k m) {t : ℕ} (time : t+k = budget (Fintype.card I) B + 1) :
    (loop s t k m).1 = true ↔ ∃ x, W x := by
  induction t generalizing k m with
  | zero =>
    have dim := inv.took (by omega)
    simp only [Nat.zero_add] at time
    rw [time] at inv
    have big := inv.prog.increasing
    have p := (params dim).1
    have l := enough dim B
    have high : 2 ^ detBits (Fintype.card I) (2*B) < m.P.det := by
      apply lt_of_lt_of_le l
      apply le_trans _ big
      exact div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by rw [growth];linarith) (Nat.le_succ _)) (by positivity)
    exact iff_of_false (by simp [loop]) (by
      rintro ⟨x,w⟩
      exact not_le.mpr high (Shape.bound inv.prog.proper (inv.keeps x w)))
  | succ t ih =>
    have e := s.sound m.center
    rw [loop]
    split <;> rename_i a <;> rw [a] at e
    · exact iff_of_true rfl e
    · exact iff_of_false (by simp) e
    · rename_i q d
      obtain ⟨b,v,f⟩ := e
      have st := inv.prog.step b v
      have nxt : Invariant W B (k+1) (move C k m q d) :=
        ⟨inv.prog.advance st,fun _ => st.dim,fun x w z a => st.contains (inv.keeps x w z a) (f x w z a)⟩
      exact ih nxt (by omega)

def decideLP := loop s (budget (Fintype.card I) B + 1) 0 (.start I)

theorem engine : ((decideLP s).1 = true ↔ ∃ x, W x) ∧
    (decideLP s).2 ≤ budget (Fintype.card I) B + 1 :=
  ⟨loop_ok s ⟨Shape.init I,fun k => (k rfl).elim,fun x w _ a => Shape.start_all (s.box x w) a⟩ rfl,loop_time ..⟩

end PathTSP.Ell
