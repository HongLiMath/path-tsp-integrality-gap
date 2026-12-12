import PathTSP.Objective
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {w : I → ℤ} {a b : ℕ}

def queryBits (n B : ℕ) := B + extra n (vertexBits n B) B
def pinTest (o : Probe R) (B : ℕ) (U : Finset (Row I)) (w : I → ℤ) (i : ℕ) :=
  (askFeas (o.add (insert (over B w i (factor (vertexBits (Fintype.card I) B))) U))
    (queryBits (Fintype.card I) B)).1

def selectRat (o : Probe R) (B : ℕ) (U : Finset (Row I)) (w : I → ℤ) :=
  findRat (digits (Fintype.card I) B) (vertexBits (Fintype.card I) B) (pinTest o B U w)

def pinned (B : ℕ) (U : Finset (Row I)) (w : I → ℤ) (r : ℕ × ℕ) :=
  insert (over B w r.1 r.2) U

structure Stage (R U : Finset (Row I)) (B : ℕ) : Prop where
  original : Bounds R B
  extraRows : Bounds U (queryBits (Fintype.card I) B)
  face : Face R (Feas (R ∪ U))
  existsPoint : ∃ x, Feas (R ∪ U) x

theorem Stage.start (h : Bounds R B) (ex : ∃ x, Feas R x) : Stage R ∅ B :=
  ⟨h,fun r m => (not_mem_empty _ m).elim,by simpa using whole R,by simpa using ex⟩

variable (o : Probe R) {v : ℝ}

theorem index_size (n B : ℕ) {i : ℕ} (k : i ≤ bound n B) :
    (i:ℝ) ≤ 2^(stages n B + 1) := by
  have t : precisionBits B ≤ stages n B := Nat.le_add_left .. 
  have z : i ≤ (2:ℕ)^(stages n B + 1) := by
    have e := Nat.pow_le_pow_right (by norm_num : 0 < 2) t
    rw [pow_succ];unfold bound factor at k;omega
  exact_mod_cast z

theorem Row.small.up {D : ℕ} (h : r.small B) (k : B ≤ D) : r.small D := by
  have l := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) k
  exact ⟨h.1.trans l,fun i => (h.2 i).trans l⟩

theorem pin_test (h : Stage R U B) (f : Fits w B)
    (k : Minimum (Feas (R ∪ U)) (fun y => coeff w ⬝ᵥ y) x) {i : ℕ}
    (z : i ≤ bound (digits (Fintype.card I) B) (vertexBits (Fintype.card I) B)) :
    pinTest o B U w i = true ↔
      value B w x * factor (vertexBits (Fintype.card I) B) ≤ i := by
  let m := vertexBits (Fintype.card I) B
  have sz := over_fits f (index_size _ _ z)
    (by simp [factor] : ((factor m):ℝ) ≤ 2^precisionBits m)
  have e := h.original.mono (Nat.le_add_right B (extra (Fintype.card I) m B))
  have w1 := (e.join (h.extraRows.append
    (show (over B w i (factor m)).small (queryBits (Fintype.card I) B) from
      sz.up (Nat.le_add_left ..))))
  unfold pinTest
  refine Iff.trans (ask_ok _ w1).1 ?_
  constructor
  · rintro ⟨y,j⟩
    obtain ⟨a,b⟩ := append_iff.mp j
    have u := k.le y a
    exact (mul_le_mul_of_nonneg_right (show value B w x ≤ value B w y from add_le_add u le_rfl) (factor_pos m).le).trans
      ((over_score ..).mp b)
  exact fun p => ⟨x,append_iff.mpr ⟨k.valid,(over_score ..).mpr p⟩⟩

def scalar (n B : ℕ) (z : ℕ × ℕ) := (z.1:ℝ)/z.2 - offset n B

theorem pin_value (h : Stage R U B) (f : Fits w B)
    (k : Minimum (Feas (R ∪ U)) (fun y => coeff w ⬝ᵥ y) x) (m : Corner R x) :
    let z := selectRat o B U w
    0 < z.2 ∧ scalar (Fintype.card I) B z = coeff w ⬝ᵥ x ∧
      (over B w z.1 z.2).small (queryBits (Fintype.card I) B) := by
  let n := Fintype.card I
  let D := vertexBits n B
  let z := selectRat o B U w
  obtain ⟨l,r⟩ := value_bound f k.valid.1
  obtain ⟨a,b,bp,bl,e⟩ := value_grid (m.grid h.original) f k.valid.1
  obtain ⟨eq,p,i,j⟩ := findRat_ok l r bp bl e (fun _ t => pin_test o h f k t)
  change z.1*b = a*z.2 at eq
  change 0 < z.2 at p
  have val : (z.1:ℝ)/z.2 = value B w x := by
    have sq : (z.1:ℝ)*b = a*z.2 := by exact_mod_cast eq
    apply (div_eq_iff (by positivity : (z.2:ℝ) ≠ 0)).mpr
    apply mul_right_cancel₀ (by positivity : (b:ℝ) ≠ 0)
    rw [sq,mul_right_comm,e]
  refine ⟨p,?_,?_⟩
  · change scalar n B z = _
    rw [scalar,val,value,add_sub_cancel_right]
  have l1 : (z.1:ℝ) ≤ 2^(stages (digits n B) D+1) := by
    have a1 : (a:ℝ) ≤ 2^(digits n B + D) := by
      rw [← e,pow_add]
      exact mul_le_mul r bl (by positivity) (by positivity)
    exact (Nat.cast_le.mpr i).trans (a1.trans (pow_le_pow_right₀
      (by norm_num) (by unfold stages precisionBits;omega)))
  have l2 : (z.2:ℝ) ≤ 2^precisionBits D := (Nat.cast_le.mpr j).trans
    (bl.trans (pow_le_pow_right₀ (by norm_num) (by change D ≤ precisionBits D;unfold precisionBits;omega)))
  exact (over_fits f l1 l2).up (Nat.le_add_left ..)

theorem pin_face (h : Stage R U B) (f : Fits w B) :
    let z := selectRat o B U w
    let V := pinned B U w z
    Stage R V B ∧ (∀ y, Feas (R ∪ V) y ↔
      Feas (R ∪ U) y ∧ coeff w ⬝ᵥ y = scalar (Fintype.card I) B z) ∧
      ∀ y, Feas (R ∪ U) y → scalar (Fintype.card I) B z ≤ coeff w ⬝ᵥ y := by
  obtain ⟨x,m,k⟩ := h.face.optimal h.existsPoint (coeff w)
  let z := selectRat o B U w
  let V := pinned B U w z
  obtain ⟨p,v,bd⟩ := pin_value o h f m k
  change 0 < z.2 at p
  have e : Feas (R ∪ V) = refineBy (Feas (R ∪ U)) (coeff w) (coeff w ⬝ᵥ x) := by
    funext y
    apply propext
    rw [show V = insert (over B w z.1 z.2) U from rfl,append_iff,over_score,refineBy]
    rw [← le_div_iff₀ (by positivity : (0:ℝ) < z.2),value,← le_sub_iff_add_le]
    change (Feas _ _ ∧ coeff w ⬝ᵥ y ≤ scalar _ _ z) ↔ _
    rw [show scalar (Fintype.card I) B z = _ from v]
    exact ⟨fun t => ⟨t.1,le_antisymm t.2 (m.le y t.1)⟩,fun t => ⟨t.1,t.2.le⟩⟩
  refine ⟨⟨h.original,h.extraRows.append bd,?_,?_⟩,?_,?_⟩
  · rw [e];exact h.face.restrict m
  · rw [e];exact ⟨x,m.valid,rfl⟩
  · intro y;rw [e,refineBy,v]
  · intro y t;rw [v];exact m.le _ t

end PathTSP.LP
