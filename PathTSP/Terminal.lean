import PathTSP.Transfer
import PathTSP.Join
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Net

variable {V E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {a b : V} {w : E → ℝ} {r D : ℝ} {p q : Law (Finset E)}
    {A B S : Finset V} {K L J C : Finset E} {f : E}

variable {d : E → ℝ} {T : Finset (Finset V)}

/-- A dominant edge on the first cut propagates across just the next
two-vertex layer. On the new cut it must be dominant again, forcing the
far shore to be a singleton. Its equation therefore follows from the
other singleton equations and the two chain equations. -/
theorem EqualCase.redundant (h : G.EqualCase a b w r T)
    (sd : Supported (supp w) d) (ob : ∀ v, v ≠ a → G.Obey w d v)
    (ct : ∀ S ∈ T, G.val d S = 0) : G.Obey w d a := by
  obtain ⟨ha,B,hb,v,z,s⟩ := h.initial
  have va : v ≠ a := by simpa using s.mid.2.1
  have za : z ≠ a := by simpa using s.mid.2.2.1
  intro f hf
  have de := (ct _ ha).trans (ct _ hb).symm
  obtain ⟨j,hj,hjw,hjd⟩ := s.transfer h sd de (ob v va) (ob z za) hf.1 hf.2.1
  have big : G.val w B = 2 * w j := by rw [← s.equal,hjw,hf.2.2]
  have two : 2 ≤ B.card := by
    have sub : ({a,v} : Finset V) ⊆ B := by simp [s.mid.2.2.2,insert_subset_iff]
    simpa [Ne.symm va] using card_le_card sub
  have one : (univ \ B).card < 2 := by
    exact lt_of_not_ge (fun n => h.h.1.bad (h.h.1.ok.split h.h.2.1 two n hj big))
  have out := mem_sdiff.mpr ⟨mem_univ b,(h.c.tight _ hb).2.1⟩
  have eq : {b} = univ \ B := eq_of_subset_of_card_le (singleton_subset_iff.mpr out)
    (by rw [card_singleton];omega)
  have ne : b ≠ a := fun e => (h.c.tight _ hb).2.1 (e.symm ▸ (h.c.tight _ hb).1)
  have δe : G.δ {b} = G.δ B := by rw [eq,δ_compl]
  have hi : G.Half w b j := by
    unfold Half val
    rw [δe]
    exact ⟨hj,hjw.symm ▸ hf.2.1,big⟩
  have resp := ob b ne j hi
  rw [val,δe,hjd] at resp
  exact de.trans resp

theorem EqualCase.impossible (h : G.EqualCase a b w r T) : False := by
  have rank : (supp w).card ≤ (univ.erase a).card + T.card := by
    apply h.h.chain_count h.c
    intro d sd pts ct v
    have ob (u) (hu : u ≠ a) := pts u (mem_erase.mpr ⟨hu,mem_univ _⟩)
    by_cases hv : v = a
    · subst v;exact h.redundant sd ob ct
    · exact ob v hv
  have k := h.full
  have l := pin_small a
  omega

theorem terminal (G : Net V E) : G.TheoremAt := by
  suffices key : ∀ n : ℕ, ∀ (U : Type) [Fintype U] (H : Net U E),
      Fintype.card U = n → H.TheoremAt from key _ _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U u H nn
    by_contra bad
    obtain ⟨a,b,w,r,h⟩ := last_bad bad
    rcases le_or_gt (Fintype.card U) 1 with one|many
    · exact h.bad (h.ok.one one)
    have sm : H.Smaller := by
      intro W inst π lt
      exact ih (Fintype.card W) (lt.trans_eq nn) W (H.along π) rfl
    have red : H.Reduced a b w r := ⟨h,sm,many⟩
    obtain ⟨T,c⟩ := chain_exists H a b w r
    exact (red.equal c).impossible

end PathTSP.Net

namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E]

theorem terminal_cover (g : Graph V E) : TerminalLemma g :=
  Net.of_net g (Net.terminal _)

/-- Two specified cuts, possibly equal, under one and the same law. -/
theorem two_cut {g : Graph V E} {y : E → ℝ} (hy : UnitCover g y)
    (Q : Finset V) (even : Q.card % 2 = 0) {S T : Finset V} (hs : proper S) (ht : proper T) :
    ∃ p : Law (Joins g Q), (∀ e, 2 * p.pr (fun J => e ∈ J.val) ≤ y e) ∧
      1 ≤ 2 * p.pr (fun J => Meets J.val (cut g S)) ∧
      1 ≤ 2 * p.pr (fun J => Meets J.val (cut g T)) :=
  (terminal_cover g).law hy Q even hs ht
end PathTSP
