import PathTSP.SmallSolve
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {k D : ℕ} {q : I → ℝ} {m : Shape I} {d₀ : ℝ}

def stateSize (m : Shape I) (D : ℕ) :=
  (∀ i j, Size D (m.P i j)) ∧ (∀ i, Size D (m.r i))

def initSize (n B : ℕ) := n + 2 + B
def invSize (n : ℕ) := 6+n
def shrinkSize (n : ℕ) := 3+(invSize n+invSize n)+1
def scaleSize (n B : ℕ) := 3 * height n B (iterations n B)
def addSize (n B : ℕ) :=
  let l := scaleSize n B
  let w := invSize n
  let a := shrinkSize n
  let f := tolerance n B
  a + (w+(l+l)+(B+B)) + 1 + ((w+(B+f+1)+(l+l))+(w+l)+1+B) + 1
def atSize (n B k : ℕ) := initSize n B + k*addSize n B
def engineBits (n B : ℕ) := atSize n B (iterations n B)

theorem initial_size (I : Type) [Fintype I] [DecidableEq I] (B : ℕ) :
    stateSize (Shape.start I) (initSize (Fintype.card I) B) := by
  refine ⟨?_,fun _ => Size.zero _⟩
  intro i j
  simp only [Shape.start,radius,smul_apply,smul_eq_mul,one_apply]
  split
  · rw [mul_one,one_div]
    exact (Size.pow _).inv.mono (Nat.le_add_right ..)
  rw [mul_zero];exact Size.zero _

theorem rate_small (n : ℕ) : Size (invSize n) (rate n) := by
  have s : Size 6 (64:ℝ) := Size.ofInt ⟨64,by norm_num⟩ (by norm_num)
  rw [rate,one_div]
  exact (s.mul (Size.natCast (power_bound n))).inv
theorem retain_small (n : ℕ) : Size (shrinkSize n) (retain n) := by
  have s : Size 3 (8:ℝ) := Size.ofInt ⟨8,by norm_num⟩ (by norm_num)
  exact ((Size.one 0).sub (s.mul (rate_small n).sq)).mono (by unfold shrinkSize;omega)

theorem axis_small (m : Shape I) (q : I → ℝ) (t : k ≤ iterations (Fintype.card I) B) :
    Size (scaleSize (Fintype.card I) B) (axis m q B k) := by
  let n := Fintype.card I
  let z := height n B k
  have v : z ≤ height n B (iterations n B) := by unfold z height n;omega
  have s := index_le z (beta m.P q)
  exact ((Size.pow _).div (Size.pow _)).mono (by
    change index z (beta m.P q) + z ≤ 3 * height n B (iterations n B)
    omega)

theorem update_size (a : stateSize m D) (t : k ≤ iterations (Fintype.card I) B)
    (u : ∀ i, Size B (q i)) (v : Size (B+tolerance (Fintype.card I) B+1) d₀) :
    stateSize (move B k m q d₀) (D + addSize (Fintype.card I) B) := by
  let n := Fintype.card I
  have l := axis_small m q t
  have w := rate_small n
  have e := retain_small n
  refine ⟨?_,?_⟩
  · intro i j
    simp only [move,Shape.update,bump,Matrix.add_apply,smul_apply,smul_eq_mul,outer_apply]
    exact ((e.mul (a.1 i j)).add ((w.div l.sq).mul ((u i).mul (u j)))).mono (by
      unfold addSize;dsimp only [n];omega)
  intro i
  simp only [move,Shape.update,adjust,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ((e.mul (a.2 i)).add ((((w.mul v).div l.sq).sub (w.div l)).mul (u i))).mono (by
    unfold addSize;dsimp only [n];omega)

def sizedResponse (B : ℕ) : Response I → Prop
  | .plane q d => (∀ i, Size B (q i)) ∧ Size (B+tolerance (Fintype.card I) B+1) d
  | _ => True

theorem respond_size (h : r.small B) :
    sizedResponse B (respond (tolerance (Fintype.card I) B) r) := by
  unfold respond
  split
  · trivial
  exact ⟨fun i => Size.ofInt ⟨r.a i,rfl⟩ (h.2 i),(Size.ofInt ⟨r.b,rfl⟩ h.1).add
    (by rw [radius,one_div];exact (Size.pow _).inv)⟩

theorem query_size (o : Probe R) (h : Bounds R B) (x : I → ℝ) :
    sizedResponse B (query o B x) := by
  dsimp only [query]
  split
  · rename_i e
    apply respond_size
    apply h.all
    rcases mem_union.mp (mem_filter.mp (selectRow_mem e)).1 with a|a
    · exact mem_union_left _ (mem_union_right _ a)
    exact mem_union_right _ a
  split
  · rename_i k
    exact respond_size (h _ (o.sound _ (clip_box x) (mem_filter.mp (selectRow_mem k)).1))
  trivial

/-- All successive query states of the loop, including the initial state. -/
inductive Reached (o : Probe R) (B : ℕ) : ℕ → Shape I → Prop where
  | initial : Reached o B 0 (.start I)
  | next {k : ℕ} {m : Shape I} {q : I → ℝ} {d : ℝ} :
      Reached o B k m → k < iterations (Fintype.card I) B →
      query o B m.center = .plane q d → Reached o B (k+1) (move B k m q d)

variable {o : Probe R}

theorem Reached.sized (h : Bounds R B) (e : Reached o B k m) :
    m.Progress k ∧ k ≤ iterations (Fintype.card I) B ∧ stateSize m (atSize (Fintype.card I) B k) := by
  induction e with
  | initial => exact ⟨Shape.init _,Nat.zero_le _,by simpa [atSize] using initial_size I B⟩
  | @next k m q d _ l eq ih =>
    have a := query_size o h m.center
    have b := query_ok o h m.center
    rw [eq,sizedResponse] at a
    rw [eq,Correct] at b
    refine ⟨ih.1.advance (ih.1.step b.1 b.2.1),l,?_⟩
    rw [atSize,add_mul,one_mul,← Nat.add_assoc]
    exact update_size ih.2.2 l.le a.1 a.2

def querySize (n B : ℕ) := solutionBits n (engineBits n B)

theorem Reached.uniform (h : Bounds R B) (e : Reached o B k m) :
    stateSize m (engineBits (Fintype.card I) B) := by
  obtain ⟨_,l,s⟩ := e.sized h
  have z : atSize (Fintype.card I) B k ≤ engineBits (Fintype.card I) B :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _
  exact ⟨fun i j => (s.1 i j).mono z,fun i => (s.2 i).mono z⟩

theorem Reached.center (h : Bounds R B) (e : Reached o B k m) (i : I) :
    Size (querySize (Fintype.card I) B) (m.center i) :=
  solve_small (e.sized h).1.proper (e.uniform h).1 (e.uniform h).2 i

theorem Reached.clip (h : Bounds R B) (e : Reached o B k m) (i : I) :
    Size (querySize (Fintype.card I) B) (PathTSP.LP.clip m.center i) := by
  unfold PathTSP.LP.clip
  rcases min_choice (max (m.center i) 0) 1 with t|t
  · rw [t]
    rcases max_choice (m.center i) 0 with z|z
    · rw [z];exact e.center h _
    rw [z];exact Size.zero _
  rw [t];exact Size.one _

end PathTSP.LP
