import PathTSP.Degree
import PathTSP.Rows
import PathTSP.Segment
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Net

variable {V E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {a b : V} {w : E → ℝ} {r D : ℝ} {p q : Law (Finset E)}
    {A B S : Finset V} {K L J C : Finset E} {f : E}

abbrev Constraint (V E : Type) := E ⊕ Unit ⊕ (Finset V × E) ⊕ Finset V

def residuals (G : Net V E) (a b : V) (w : E → ℝ) (r : ℝ) : Constraint V E → ℝ
  | .inl e => w e
  | .inr (.inl _) => r
  | .inr (.inr (.inl (S,e))) => if e ∈ G.δ S then G.val w S - 2*w e else 0
  | .inr (.inr (.inr S)) => if separates a b S then G.val w S - 2*r else 0

theorem valid_rows : G.Valid a b w r ↔ ∀ i, 0 ≤ G.residuals a b w r i := by
  constructor
  · intro h i
    rcases i with e|_|⟨S,e⟩|S
    · exact h.nn e
    · exact h.pos
    · simp only [residuals]; split
      · exact sub_nonneg.mpr (h.cone _ _ ‹_›)
      · exact le_rfl
    · simp only [residuals]; split
      · exact sub_nonneg.mpr (h.term _ ‹_›)
      · exact le_rfl
  · intro h
    refine ⟨fun e => h (.inl e),h (.inr (.inl ())),?_,?_⟩
    · intro S e he
      simpa only [residuals,if_pos he,sub_nonneg] using h (.inr (.inr (.inl (S,e))))
    · intro S hs
      simpa only [residuals,if_pos hs,sub_nonneg] using h (.inr (.inr (.inr S)))

theorem res_lin (G : Net V E) (a b : V) (w d : E → ℝ) (r s t : ℝ) :
    G.residuals a b (fun e => w e + t*d e) (r+t*s) =
      fun i => G.residuals a b w r i + t * G.residuals a b d s i := by
  funext i
  rcases i with e|_|⟨S,e⟩|S
  · rfl
  · rfl
  · by_cases he : e ∈ G.δ S <;> simp [residuals,he,val,mass_line] <;> ring
  · by_cases h : separates a b S <;> simp [residuals,h,val,mass_line] <;> ring

def Tangent (G : Net V E) (a b : V) (w : E → ℝ) (r : ℝ) (d : E → ℝ) (s : ℝ) :=
  ∀ i, G.residuals a b w r i = 0 → G.residuals a b d s i = 0

structure LastBad (G : Net V E) (a b : V) (w : E → ℝ) (r : ℝ) : Prop where
  ok : G.Valid a b w r
  bad : ¬ G.Solved a b w r
  last : ∀ x t, G.Valid a b x t →
    (active (G.residuals a b w r)).card < (active (G.residuals a b x t)).card →
    G.Solved a b x t

theorem last_bad (no : ¬ G.TheoremAt) : ∃ a b w r, G.LastBad a b w r := by
  unfold TheoremAt at no
  push_neg at no
  obtain ⟨a,b,x,s,hx,bad⟩ := no
  let F := fun u : (E → ℝ) × ℝ => G.residuals a b u.1 u.2
  let B := fun u : (E → ℝ) × ℝ => G.Valid a b u.1 u.2 ∧ ¬ G.Solved a b u.1 u.2
  obtain ⟨⟨w,r⟩,⟨hw,hb⟩,m⟩ := last_face F B ⟨(x,s),hx,bad⟩
  refine ⟨a,b,w,r,hw,hb,fun y t hy gt => ?_⟩
  exact of_not_not fun hn => m (y,t) gt ⟨hy,hn⟩

theorem LastBad.one_sign (h : G.LastBad a b w r) {d : E → ℝ} {s : ℝ}
    (dir : G.Tangent a b w r d s)
    (neg : ∃ i, G.residuals a b d s i < 0) (pos : ∃ i, 0 < G.residuals a b d s i) : False := by
  obtain ⟨l,u,hl,hu,pl,pu,el,eu⟩ := segment (valid_rows.mp h.ok) dir neg pos
  rw [← res_lin] at el eu
  have hv (k : ℝ) (p : ∀ i, 0 ≤ G.residuals a b w r i + k*G.residuals a b d s i) :
      G.Valid a b (fun e => w e + k*d e) (r+k*s) := by
    rw [valid_rows,res_lin]; exact p
  obtain ⟨t,ht,ht',m⟩ := between hl hu
  have comb := (h.last _ _ (hv l pl) el).blend (h.last _ _ (hv u pu) eu) ht ht'
  simp only [m] at comb
  exact h.bad comb

theorem LastBad.rigid (h : G.LastBad a b w r) {d : E → ℝ}
    (dir : G.Tangent a b w r d 0) (scale : r = 0 → mass d univ = 0) (e : E) : d e = 0 := by
  by_contra hn
  change d e ≠ 0 at hn
  rcases h.ok.pos.eq_or_lt with hz|hr
  · have sum := scale hz.symm
    have hneg : ∃ i, G.residuals a b d 0 i < 0 := by
      by_contra! no
      have ge (i) : 0 ≤ d i := no (.inl i)
      have gt := sum_pos' (s := univ) (fun i _ => ge i) ⟨e,mem_univ _,(ge e).lt_of_ne hn.symm⟩
      exact gt.ne' sum
    have pos : ∃ i, 0 < G.residuals a b d 0 i := by
      by_contra hh
      have le (i) : d i ≤ 0 := le_of_not_gt (fun hp => hh ⟨.inl i,hp⟩)
      have gt := sum_pos' (s := univ) (f := fun i => -d i) (fun i _ => neg_nonneg.mpr (le i))
        ⟨e,mem_univ _,neg_pos.mpr ((le e).lt_of_ne hn)⟩
      unfold mass at sum
      simp [sum_neg_distrib,sum] at gt
    exact h.one_sign dir hneg pos
  · have hw : 0 < w e := (h.ok.nn e).lt_of_ne (fun z => hn (dir (.inl e) z.symm))
    let t := (-d e) / (2*w e)
    have eq : t * (2*w e) = -d e := div_mul_cancel₀ _ (by positivity)
    let y := fun i => d i + t*w i
    have k : G.Tangent a b w r y (0+t*r) := by
      unfold Tangent y
      rw [res_lin]
      intro i hi
      dsimp only
      rw [dir i hi,hi]; ring
    rcases lt_or_gt_of_ne hn with n|n
    · have p : 0 < t := div_pos (neg_pos.mpr n) (by positivity)
      exact h.one_sign k ⟨.inl e,show d e + t*w e < 0 by linarith⟩
        ⟨.inr (.inl ()),show 0 < 0+t*r by linarith [mul_pos p hr]⟩
    · have p : t < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
      exact h.one_sign k ⟨.inr (.inl ()),show 0+t*r < 0 by linarith [mul_neg_of_neg_of_pos p hr]⟩
        ⟨.inl e,show 0 < d e + t*w e by linarith⟩

def supp (w : E → ℝ) : Finset E := positive w univ
@[simp] theorem supp_mem {i : E} : i ∈ supp w ↔ 0 < w i := by simp [supp]

theorem zero_on {d : E → ℝ} (hd : Supported (supp w) d)
    (hn : ∀ e, 0 ≤ w e) (z : mass w C = 0) : mass d C = 0 := by
  apply sum_eq_zero
  intro i hi
  apply hd
  intro hin
  exact (not_lt_of_ge (show w i ≤ 0 from
    (single_le_sum (fun e _ => hn e) hi).trans z.le)) (supp_mem.mp hin)

def Tight (G : Net V E) (a b : V) (w : E → ℝ) (r : ℝ) (S : Finset V) :=
  a ∈ S ∧ b ∉ S ∧ G.val w S = 2*r

theorem Valid.tangent (h : G.Valid a b w r) {d : E → ℝ}
    (hd : Supported (supp w) d)
    (big : ∀ S, ∀ i ∈ G.δ S, 0 < w i → G.val w S = 2*w i → G.val d S = 2*d i)
    (term : ∀ S, G.Tight a b w r S → G.val d S = 0) : G.Tangent a b w r d 0 := by
  intro j hj
  rcases j with e|_|⟨S,e⟩|S
  · change w e = 0 at hj
    exact hd e (by simp [hj])
  · rfl
  · by_cases he : e ∈ G.δ S
    · simp only [residuals,if_pos he,sub_eq_zero] at hj ⊢
      rcases (h.nn e).eq_or_lt with z|z
      · rw [hd e (by simp [← z]),mul_zero]
        rw [← z,mul_zero] at hj
        exact zero_on hd h.nn hj
      · exact big S e he z hj
    · simp [residuals,he]
  · by_cases he : separates a b S
    · simp only [residuals,if_pos he,sub_eq_zero,mul_zero] at hj ⊢
      by_cases ha : a ∈ S
      · exact term S ⟨ha,fun hb => he (iff_of_true ha hb),hj⟩
      · have hb : b ∈ S := of_not_not (fun hn => he (iff_of_false ha hn))
        rw [val,← δ_compl]
        exact term _ ⟨by simp [ha],by simp [hb],by rw [val,δ_compl]; exact hj⟩
    · simp [residuals,he]

end PathTSP.Net
