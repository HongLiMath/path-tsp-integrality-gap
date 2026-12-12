import PathTSP.Translate
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell Opt DP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


def parityRow (g : Graph V E) (S : Finset V) (K : Finset E) : Row E :=
  ⟨fun i => if i ∈ cut g S then if i ∈ K then 1 else -1 else 0,
    ((K ∩ cut g S).card:ℤ) - 1⟩

theorem parity_score (g : Graph V E) (S : Finset V) (K : Finset E) (x : E → ℝ) :
    (parityRow g S K).score x = 1 - cap g (deviation x K) S := by
  have m : (parityRow g S K).normal ⬝ᵥ x =
      mass (EdgeVec K) (cut g S) - cap g (deviation x K) S := by
    simp only [dotProduct,cap,mass_univ,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases l : i ∈ cut g S <;> by_cases k : i ∈ K <;>
      simp only [wt,deviation,EdgeVec,Row.normal,parityRow,l,k,if_true,if_false] <;>
      push_cast <;> ring
  rw [Row.score,m,vec_mass]
  simp only [parityRow,Int.cast_sub,Int.cast_natCast,Int.cast_one]
  ring

def parRows (g : Graph V E) (Q : Finset V) :=
  (univ.filter (fun a : Finset V × Finset E => Wrong g Q a.1 a.2)).image
    (fun a => parityRow g a.1 a.2)

def banned (U : Finset E) := (univ \ U).image (fun i => upper {i} 0)
def joinRows (g : Graph V E) (U : Finset E) (Q : Finset V) := parRows g Q ∪ banned U

theorem par_iff (g : Graph V E) (Q : Finset V) (x : E → ℝ) :
    Feas (parRows g Q) x ↔ ParityLP g Q x := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,fun S K w => ?_⟩
    have hm : parityRow g S K ∈ parRows g Q :=
      mem_image.mpr ⟨(S,K),mem_filter.mpr ⟨mem_univ _,w⟩,rfl⟩
    have k := h _ hm
    rw [parity_score] at k
    exact sub_nonpos.mp k
  · intro h
    refine ⟨h.box,fun r m => ?_⟩
    obtain ⟨a,k,rfl⟩ := mem_image.mp m
    rw [parity_score]
    exact sub_nonpos.mpr (h.rows _ _ (mem_filter.mp k).2)

theorem join_eq (g : Graph V E) (U : Finset E) (Q : Finset V) :
    Feas (joinRows g U Q) = restricted g U Q := by
  funext x
  apply propext
  simp only [joinRows,restricted,← par_iff,Feas,forall_mem_union]
  constructor
  · rintro ⟨b,f,h⟩
    refine ⟨⟨b,f⟩,fun e m => le_antisymm ?_ (b e).1⟩
    have k := h _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ e,m⟩))
    simpa [up_score,mass] using k
  rintro ⟨⟨b,f⟩,h⟩
  refine ⟨b,f,fun i m => ?_⟩
  obtain ⟨e,k,rfl⟩ := mem_image.mp m
  simp [up_score,mass,h _ (mem_sdiff.mp k).2]

theorem join_bound (g : Graph V E) (U : Finset E) (Q : Finset V) :
    Bounds (joinRows g U Q) (Fintype.card E) := by
  intro r m
  have b := power_bound (Fintype.card E)
  have w : (1:ℝ) ≤ 2^Fintype.card E := one_le_pow₀ (by norm_num)
  rcases mem_union.mp m with h|h
  · obtain ⟨⟨S,K⟩,_,rfl⟩ := mem_image.mp h
    constructor
    · simp only [parityRow,Int.cast_sub,Int.cast_one,Int.cast_natCast,abs_le]
      have k : ((K ∩ cut g S).card:ℝ) ≤ Fintype.card E := by exact_mod_cast card_le_univ _
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (K ∩ cut g S).card]
    · intro i
      simp only [parityRow,Row.normal]
      split <;> try split
      all_goals norm_num <;> linarith
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact up_small _ (by simp)

def findCut (g : Graph V E) (x : E → ℝ) (b : ∀ i, 0 ≤ x i) :=
  cutOracle (closure (V ⊕ E)) g x b

def parityCheck (g : Graph V E) (Q : Finset V) (x : E → ℝ) :=
  if k : Box x then
    (tests (findCut g (dist x) (dist_nonneg k)) Q).image (fun a => parityRow g a.1 a.2)
  else ∅

def joinProbe (g : Graph V E) (U : Finset E) (Q : Finset V) : Probe (joinRows g U Q) :=
  Probe.add (R := parRows g Q) {
    localRows := parityCheck g Q
    sound := by
      intro x b
      rw [parityCheck,dif_pos b]
      intro r m
      obtain ⟨a,k,rfl⟩ := mem_image.mp m
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ a,tests_wrong _ b k⟩)
    detect := by
      intro x b r m _
      obtain ⟨a,k,rfl⟩ := mem_image.mp m
      rw [parityCheck,dif_pos b]
      obtain ⟨w,j,l⟩ := tests_le (findCut g (dist x) (dist_nonneg b)) b (mem_filter.mp k).2
      exact ⟨_,mem_image_of_mem _ j,by rw [parity_score,parity_score];linarith⟩
  } (banned U)

def joinAlgorithm (a : V) (h : UnitCover g u) (c : E → ℝ) : JoinSolver g c where
  solve U Q := decode (ideal (joinRows g U Q) c)
  best U Q := decoded (parity_formulation a h U Q)
    (by rw [← join_eq];exact ideal_ok ..)

end PathTSP.LP
