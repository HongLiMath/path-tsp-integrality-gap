import PathTSP.Visit
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E Ω : Type} [Fintype V] [Fintype E] [Fintype Ω]
    {g : Graph V E} {s t : V} {c x u : E → ℝ}

def k (g : Graph V E) (T : Finset E) (A : Finset V) : ℝ :=
  A.card - ((T ∩ inside g A).card:ℝ)

def charge (g : Graph V E) (Y : Finset V → ℝ) (anchors : ℝ → Finset (Finset V))
    (T : Finset E) (h : ℝ) : ℝ :=
  ∑ A ∈ anchors h, (k g T A - Y A)

def treeScore (g : Graph V E) (d : Grid E c) (Y : Finset V → ℝ)
    (anchors : ℝ → Finset (Finset V)) (T : Finset E) :=
  mass c T + d.integral (fun h => 1 + charge g Y anchors T h)

def gain (g : Graph V E) (x : E → ℝ) (Y : Finset V → ℝ) (A : Finset V) :=
  Y A - (A.card - mass x (inside g A))

theorem tree_avg (d : Grid E c) (Y : Finset V → ℝ)
    (anchors : ℝ → Finset (Finset V)) (p : Law Ω) (T : Ω → Finset E)
    (marg : ∀ e, p.pr (fun i => e ∈ T i) = x e)
    (pay : ∀ h ∈ d.levels, 2 + mass u (univ.filter (fun e => h ≤ c e)) ≤
      2 * ∑ A ∈ anchors h, gain g x Y A) :
    2 * p.avg (fun i => treeScore g d Y anchors (T i)) ≤ 2 * cost c x - cost c u := by
  have av (A : Finset V) :
      p.avg (fun i => k g (T i) A - Y A) = - gain g x Y A := by
    unfold k gain
    rw [p.sub,p.const,p.sub,p.const,p.inter_count]
    simp only [marg,mass]
    ring
  have eq : p.avg (fun i => mass c (T i)) = cost c x := by
    rw [p.avg_mass]
    simp only [marg,cost]
  let f := fun i h => 1 + charge g Y anchors (T i) h
  have h1 : d.integral (fun h => 2 * p.avg (fun i => f i h)) ≤
      d.integral (fun h => (-1) * mass u (univ.filter fun e => h ≤ c e)) := by
    apply d.mono
    intro h hh
    unfold f charge
    rw [p.add,p.const,p.sum_avg _ (fun i A => k g (T i) A - Y A)]
    simp only [av,sum_neg_distrib]
    linarith [pay h hh]
  rw [d.scale,d.scale,d.price] at h1
  change 2 * p.avg (fun i => mass c (T i) + d.integral (f i)) ≤ _
  rw [p.add,eq,d.swap]
  unfold cost at *
  linarith

theorem cost_add (c x u : E → ℝ) : cost c (x+u) = cost c x + cost c u := by
  simp [cost,mul_add,sum_add_distrib]

def repairScore (d : Grid E c) (Z : Finset E → ℝ → ℝ) (J : Finset E) :=
  mass c J - 2 * d.integral (Z J)

def before (g : Graph V E) (c : E → ℝ) (F : Finset E) (h : ℝ) : ℝ :=
  (g.count (F ∪ Graph.cheap c h) : ℝ)

/-- Comparison with an arbitrary repair law, without assuming independence. -/
theorem repair_avg (d : Grid E c) (p : Law Ω) (J : Ω → Finset E) (Z : Finset E → ℝ → ℝ)
    (hc : ∀ e, 0 ≤ c e)
    (dom : ∀ e, 2 * p.pr (fun i => e ∈ J i) ≤ (x+u) e)
    (N R : ℝ → ℝ)
    (cert : ∀ h ∈ d.levels, N h - R h ≤ 2 * p.avg (fun i => Z (J i) h)) :
    p.avg (fun i => repairScore d Z (J i)) ≤
      cost c (x+u) / 2 - d.integral N + d.integral R := by
  have h1 := d.mono cert
  rw [d.sub,d.scale,← d.swap p (fun i h => Z (J i) h)] at h1
  unfold repairScore
  rw [p.sub,p.scale]
  linarith [p.marginal_cost (x+u) c hc J dom]

theorem before_bound [Nonempty V] (d : Grid E c) (T O : Finset E)
    (ht : g.count T = 1) :
    mass c (T \ O) + d.integral (before g c (T \ O)) ≤ mass c T + d.integral (fun _ => 1) := by
  have ineq : d.integral (before g c (T \ O)) ≤
      d.integral (fun h => 1 + (((T ∩ O).filter fun e => h ≤ c e).card : ℝ)) := by
    apply d.mono
    intro h _
    have eq : T.filter (fun i => i ∈ O ∧ h ≤ c i) = (T ∩ O).filter (fun e => h ≤ c e) := by
      ext; simp [and_assoc]
    have b := first_count T O ht c h
    rw [eq] at b
    unfold before
    exact_mod_cast b
  rw [d.add,d.count] at ineq
  have spl : mass c (T ∩ O) + mass c (T \ O) = mass c T := by
    unfold mass
    rw [← sum_union (disjoint_left.mpr (fun i hi hn => (mem_sdiff.mp hn).2 (mem_inter.mp hi).2)),
      show (T ∩ O) ∪ (T \ O) = T by ext; simp only [mem_union,mem_sdiff,mem_inter]; tauto]
  linarith

/-- A precise conditional composition lemma for §5. Both minimizations
may use a larger set of candidates than the support of the laws. -/
theorem two_stage_bound [Nonempty V] (d : Grid E c)
    (Y : Finset V → ℝ) (anchors : ℝ → Finset (Finset V))
    (hc : ∀ e, 0 ≤ c e)
    (trees : Law Ω) (Tu : Ω → Finset E) (marg : ∀ e, trees.pr (fun i => e ∈ Tu i) = x e)
    (pay : ∀ h ∈ d.levels, 2 + mass u (univ.filter (fun e => h ≤ c e)) ≤
      2 * ∑ A ∈ anchors h, gain g x Y A)
    (T O : Finset E) (ht : g.count T = 1)
    (best : ∀ i, treeScore g d Y anchors T ≤ treeScore g d Y anchors (Tu i))
    {W : Type} [Fintype W] (repairs : Law W) (Ju : W → Finset E)
    (dom : ∀ e, 2 * repairs.pr (fun i => e ∈ Ju i) ≤ (x+u) e)
    (Z : Finset E → ℝ → ℝ)
    (cert : ∀ h ∈ d.levels, before g c (T \ O) h - charge g Y anchors T h ≤
      2 * repairs.avg (fun i => Z (Ju i) h))
    (J : Finset E) (bestJ : ∀ i, repairScore d Z J ≤ repairScore d Z (Ju i))
    (rank : ∀ h ∈ d.levels, (g.count ((T \ O ∪ J) ∪ Graph.cheap c h) : ℝ) - 1 ≤
      before g c (T \ O) h - Z J h)
    (conn : g.Complete) :
    ∃ B : Finset E, g.count ((T \ O ∪ J) ∪ B) = 1 ∧
      2 * (mass c (T \ O) + mass c J + 2 * mass c B) ≤ 3 * cost c x := by
  obtain ⟨B,hB,_,price⟩ := g.reconnect_price conn d (T \ O ∪ J)
  refine ⟨B,hB,?_⟩
  have a := tree_avg d Y anchors trees Tu marg pay
  have b := trees.min_le best
  have t : 2 * treeScore g d Y anchors T ≤ 2 * cost c x - cost c u := by linarith
  have j := (repairs.min_le bestJ).trans
    (repair_avg d repairs Ju Z hc dom _ _ cert)
  have k1 := d.mono rank
  rw [← price,d.sub] at k1
  unfold treeScore at t
  rw [d.add] at t
  unfold repairScore at j
  rw [cost_add] at j
  linarith [before_bound d T O ht]

end PathTSP
