import PathTSP.Projection
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Net

variable {V E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {a b : V} {w : E → ℝ} {r D : ℝ} {p q : Law (Finset E)}
    {A B S : Finset V} {K L J C : Finset E} {f : E}

theorem Valid.fuse (h : G.Valid a b w r) (hd : 0 < D)
    (hf : f ∈ G.δ A) (he : G.val w A = 2*w f)
    (hp : G.Side A a b w r D p) (hq : G.Side (univ \ A) a b w r D q) :
    ∃ u, G.Packing a b w r D u := by
  have hfr : f ∈ G.δ (univ \ A) := by rw [G.δ_compl]; exact hf
  have her : G.val w (univ \ A) = 2*w f := by rw [val,G.δ_compl]; exact he
  have eq (e) : p.pr (fun L => e ∈ L) = q.pr (fun L => e ∈ L) :=
    mul_left_cancel₀ hd.ne' ((hp.edge e).trans (hq.edge e).symm)
  have h₁ (K) (hk : 0 < p.w K) : Star (G.δ A) f K := hp.star hd hf he hk
  have h₂ (K) (hk : 0 < q.w K) : Star (G.δ A) f K := by
    simpa only [δ_compl] using hq.star hd hfr her hk
  obtain ⟨u,hu,pl,pr⟩ := p.couple q (fun K => K ∩ G.δ A) (fun K => K ∩ G.δ A)
    (key_eq h₁ h₂ hf eq)
  obtain ⟨mg,ml,mr⟩ := splice_events hu pl pr eq
  let v := u.push (G.splice A)
  have m (e) : D * v.pr (fun L => e ∈ L) = w e := by unfold v; rw [mg,hp.edge]
  have ev (K) (hk : 0 < v.w K) : G.Eul K := splice_even hu hp hq hk
  refine ⟨v,ev,m,fun S sep => ?_⟩
  rcases project_cut hf sep with ⟨ha,hfS⟩|⟨B,hB,U,eqU,sepu,out⟩
  · have low : r ≤ w f := by linarith [h.term A ha]
    rw [← m f] at low
    exact low.trans (mul_le_mul_of_nonneg_left (v.pr_le (fun K _ hk => ⟨f,hk,hfS⟩)) hd.le)
  · rw [← eqU]
    rcases hB with rfl|rfl
    · exact hp.project hd hf he sepu out ml ev m
    · exact hq.project hd hfr her sepu out mr ev m

def Smaller (G : Net V E) : Prop :=
  ∀ {W : Type} [Fintype W] (π : V → W), Fintype.card W < Fintype.card V →
    (G.along π).TheoremAt

theorem Valid.split (h : G.Valid a b w r) (ih : G.Smaller)
    (left : 2 ≤ A.card) (right : 2 ≤ (univ \ A).card)
    (hf : f ∈ G.δ A) (he : G.val w A = 2*w f) :
    G.Solved a b w r := by
  obtain ⟨M,hM⟩ := ih (foldSide A) (fold_small A right) _ _ _ _ (h.along _)
  have hs : 2 ≤ (univ \ (univ \ A)).card := by
    rw [show univ \ (univ \ A) = A by ext; simp]
    exact left
  obtain ⟨N,hN⟩ := ih (foldSide (univ \ A)) (fold_small _ hs) _ _ _ _ (h.along _)
  refine ⟨max M N,fun D hd hm => ?_⟩
  obtain ⟨p,hp⟩ := hM D hd (le_trans (le_max_left _ _) hm)
  obtain ⟨q,hq⟩ := hN D hd (le_trans (le_max_right _ _) hm)
  exact h.fuse hd hf he hp hq

end PathTSP.Net
