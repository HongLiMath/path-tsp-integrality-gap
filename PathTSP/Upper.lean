import PathTSP.Sweep
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}


variable {d : V → V → ℝ}

theorem euler_shortcut {B : Finset E} (hd : Distances d) (ne : s ≠ t)
    (par : Corrects g s t F J) (conn : Connected g F J B) :
    ∃ l, Hamilton s t l ∧ lengthOf d s t l ≤
      mass (priced g d) F + mass (priced g d) J + 2 * mass (priced g d) B := by
  obtain ⟨l,cov,cost⟩ := (layers_route (B := B) par).euler hd (layers_conn conn)
  obtain ⟨r,ham,le⟩ := shortcut hd ne l cov
  rw [← layers_cost]
  exact ⟨r,ham,le.trans cost⟩

/-- Upper bound with an arbitrary feasible path Held–Karp vector. -/
theorem HK.three_halves (h : HK g s t x) (hd : Distances d) (cg : g.Complete) :
    ∃ l : List V, Hamilton s t l ∧
      lengthOf d s t l ≤ 3 / 2 * cost (priced g d) x := by
  obtain ⟨F,J,B,par,con,le⟩ :=
    h.connected_parity (c := priced g d) (fun _ => hd.nn _ _) cg
  obtain ⟨l,ham,walk⟩ := euler_shortcut hd h.distinct par con
  change lengthOf d s t l ≤ mass (prices (priced g d)) F +
    mass (prices (priced g d)) J + 2 * mass (prices (priced g d)) B at walk
  exact ⟨l,ham,by linarith⟩

end PathTSP
