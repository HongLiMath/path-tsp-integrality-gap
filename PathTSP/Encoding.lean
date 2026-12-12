import PathTSP.Fraction
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


def pairAt (z : V × V) : Finset (PairE V) :=
  if k : z.1 ≠ z.2 then {⟨{z.1,z.2},by simp [k]⟩} else ∅

def enumeratePairs (V : Type) [Fintype V] := univ.biUnion (pairAt (V:=V))

theorem pair_univ (V : Type) [Fintype V] :
    enumeratePairs V = (univ : Finset (PairE V)) := by
  apply eq_univ_of_forall
  intro i
  let g := completeGraph V
  have a : g.src i ≠ g.dst i := g.ne i
  apply mem_biUnion.mpr
  refine ⟨(g.src i,g.dst i),mem_univ _,?_⟩
  rw [pairAt,dif_pos a,mem_singleton]
  exact Subtype.ext (pair_repr _)

theorem enum_visits (V : Type) [Fintype V] :
    (∑ z : V × V, (pairAt z).card) ≤ Fintype.card V * Fintype.card V := by
  refine (sum_le_sum (g:=fun _ => 1) (fun i _ => ?_)).trans ?_
  · unfold pairAt;split <;> simp
  simp

def bits (q : ℚ) := max (q.num.natAbs.log2 + 1) (q.den.log2 + 1)

theorem fraction_width (q : ℚ) : Size (bits q) (q:ℝ) :=
  rat_size (Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right ..)))
    (Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left ..)))

def distances (d : V → V → ℚ) := fun i j => (d i j : ℝ)

def digitsOf (d : V → V → ℚ) :=
  univ.sup (fun z : V × V => bits (d z.1 z.2))

def inputLength (d : V → V → ℚ) :=
  Fintype.card V + ∑ z : V × V, (bits (d z.1 z.2) + 1)

theorem sized_matrix (d : V → V → ℚ) (v z : V) :
    Size (digitsOf d) (distances d v z) :=
  (fraction_width (d v z)).mono (le_sup (f:=fun k : V × V => bits (d k.1 k.2)) (mem_univ (v,z)))

theorem encoded (d : V → V → ℚ) : Fintype.card V + digitsOf d ≤ inputLength d := by
  apply Nat.add_le_add_left
  unfold digitsOf
  apply Finset.sup_le
  intro z _
  exact (Nat.le_succ _).trans (single_le_sum (f := fun i : V × V => bits (d i.1 i.2)+1)
    (fun _ _ => Nat.zero_le _) (mem_univ z))

theorem same_prices (c : E → ℝ) : denominators (prices c) = prices (denominators c) := rfl

theorem choice_steps {I : Type} [Fintype I] {L : Type} {β : Type} [LinearOrder β]
    (f : L → I → β) {S : Finset L} (k : S.Nonempty) (inj : Function.Injective f) :
    Scan.screen f univ.toList S = {Scan.lex f k} ∧
    ∀ l : List I, l.Nodup → (Scan.screen f l S).card ≤ S.card ∧ l.length ≤ Fintype.card I := by
  refine ⟨Scan.lex_unique inj k,fun l m => ⟨card_le_card (Scan.screen_ok f _ k).2.1,?_⟩⟩
  rw [← List.toFinset_card_of_nodup m];exact card_le_univ _

end PathTSP.Alg
