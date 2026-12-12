import PathTSP.TreeLP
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

structure LexMin (P : (E → ℝ) → Prop) (c x : E → ℝ) : Prop where
  minimum : Minimum P (cost c) x
  first : ∃ p : E → ℕ, ∀ i y, P y → cost c y = cost c x →
    (∀ j, p j < p i → y j = x j) → x i ≤ y i

def Answer (P : (E → ℝ) → Prop) (c : E → ℝ) : Option (E → ℝ) → Prop
  | none => ¬ ∃ x, P x
  | some x => LexMin P c x

theorem flat {I : Type} [Fintype I] (l : Law I) (f : I → ℝ) (a : ℝ)
    (value : l.avg f = a) (h : ∀ i, 0 < l.w i → a ≤ f i) (i : I) (p : 0 < l.w i) : f i = a := by
  have k (j) : 0 ≤ l.w j * (f j - a) := by
    rcases (l.nonneg j).eq_or_lt with z|z
    · simp [← z]
    exact mul_nonneg z.le (sub_nonneg.mpr (h j z))
  have eq : l.avg (fun j => f j - a) = 0 := by rw [l.sub,value,l.const,sub_self]
  have le : l.w i * (f i - a) ≤ 0 := (single_le_sum
    (fun j _ => k j) (mem_univ i)).trans_eq eq
  exact le_antisymm (le_of_not_gt fun b => not_lt_of_ge le (mul_pos p (sub_pos.mpr b))) (h i p)

variable {D : Finset E → Prop} {P : (E → ℝ) → Prop}

theorem cost_vec (c : E → ℝ) (J : Finset E) : cost c (EdgeVec J) = mass c J := by
  simp [cost,mass,EdgeVec,mul_ite,← sum_filter]

theorem LexMin.binary (z : LexMin P c x) (h : Formulation D P) :
    ∃ J, D J ∧ EdgeVec J = x := by
  obtain ⟨p,b⟩ := z.first
  obtain ⟨l,m,k⟩ := h.decompose _ z.minimum.valid
  have val : l.avg (mass c) = cost c x := by
    rw [l.avg_mass (fun i => i)]
    simp only [m,cost]
  have eq (J) (q : 0 < l.w J) : cost c (EdgeVec J) = cost c x := by
    rw [cost_vec]
    exact flat l _ _ val (fun K r => by
      rw [← cost_vec];exact z.minimum.le _ (h.unit _ (k K r))) J q
  have em (i) : l.avg (fun J => EdgeVec J i) = x i := by
    rw [← m i]
    unfold Law.pr
    congr 1;funext J;by_cases j : i ∈ J <;> simp [EdgeVec,j]
  have fixed (i) : ∀ J, 0 < l.w J → EdgeVec J i = x i := by
    induction i using WellFounded.induction (measure p).wf with
    | h i ih =>
      apply flat l _ _ (em i)
      exact fun J j => b i _ (h.unit _ (k J j)) (eq J j) fun v lt => ih v lt J j
  have ne : ∃ J, 0 < l.w J := by
    by_contra! no
    have t := sum_nonpos (s := univ) (fun J _ => no J)
    rw [l.one] at t;norm_num at t
  obtain ⟨J,j⟩ := ne
  exact ⟨J,k J j,funext fun i => fixed i J j⟩

def decode : Option (E → ℝ) → Finset (Finset E)
  | none => ∅
  | some x => {near x}

theorem decoded (h : Formulation D P) {r : Option (E → ℝ)} (z : Answer P c r) :
    Best D (mass c) (decode r) := by
  cases r with
  | none =>
    exact ⟨by simp [decode],by simp [decode],fun J j => (z ⟨_,h.unit J j⟩).elim⟩
  | some x =>
    change LexMin P c x at z
    obtain ⟨J,j,rfl⟩ := z.binary h
    have eq : near (EdgeVec J) = J := by
      ext e;by_cases k : e ∈ J <;> simp [near,EdgeVec,k]
    rw [decode,eq]
    refine ⟨by simp,fun i m => (mem_singleton.mp m).symm ▸ j,fun K k => ?_⟩
    refine ⟨J,mem_singleton_self _,?_⟩
    rw [← cost_vec,← cost_vec]
    exact z.minimum.le _ (h.unit _ k)

end PathTSP.Opt
