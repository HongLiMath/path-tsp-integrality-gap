import PathTSP.Nested
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


open Ell

theorem vec_lattice (ne : s ≠ t) (d : V → V → ℝ) :
    GridAt (vertexBits (Fintype.card (PairE V)) 1) (vector s t d) := by
  let R := hkRows (completeGraph V) s t
  let w := priced (completeGraph V) d
  have k : ∃ y, Feas R y := by unfold R;rw [hk_eq _ ne];exact hk_nonempty ne
  have h : Canon (Feas R) w (vector s t d) := by
    change Canon _ w ((ideal R w).getD 0)
    rw [ideal,dif_pos k];exact (canonical R w k).choose_spec
  have m : Minimum (Feas R) (fun y => w ⬝ᵥ y) (vector s t d) := h.1
  exact (first_corner ((whole R).restrict m) h.2).grid (hk_bound _ _ _)

theorem grid_copy (b : GridAt B x) : GridAt B (original x) := by
  obtain ⟨a,h,l,r,k⟩ := b
  refine ⟨a,h,l,r,fun i => ?_⟩
  rw [original];split
  · exact k _
  rw [mul_zero];exact int_zero

theorem fits_box (b : GridAt B x) (k : Box x) : inputOK B x := by
  obtain ⟨a,h,l,r,j⟩ := b
  have p := zero_lt_one.trans_le l
  intro i
  refine ⟨a,h,p.ne',by rw [abs_of_pos p];exact r,j i,?_⟩
  rw [abs_of_nonneg (mul_nonneg p.le (k i).1)]
  exact (mul_le_of_le_one_right p.le (k i).2).trans r

theorem mass_grid {v : ℝ} (h : ∀ i, Integral (v*x i)) (F : Finset E) :
    Integral (v*mass x F) := by
  rw [mass,mul_sum]
  exact sum_int _ (fun i _ => h i)

theorem rounds_sized (h : HK g s t x) (o : MinCut g x) (b : GridAt B x) (p : E → ℕ) (n : ℕ) :
    inputOK B (rounds g (narrowList o s t) p x n) := by
  obtain ⟨a,q,l,r,k⟩ := b
  let M := narrowList o s t
  have aux (j : ℕ) : let y := rounds g M p x j
      Box y ∧ ∀ i, Integral (a*y i) := by
    induction j with
    | zero => exact ⟨fun i => ⟨le_rfl,zero_le_one⟩,fun i => by simp [rounds,int_zero]⟩
    | succ j ih =>
      let y := rounds g M p x j
      have chk (i : E) :
          let z := rounds g M p x (j+1) i
          (0 ≤ z ∧ z ≤ 1) ∧ Integral (a*z) := by
        let f := fun S => 2 - cap g x S - mass y ((cut g S).erase i)
        let D := insert (0:ℝ) ((applicable g M p i).image f)
        have mem : 0 ∈ D := mem_insert_self ..
        let v := D.max' ⟨_,mem⟩
        have z : v ∈ D := max'_mem ..
        have pos : 0 ≤ v := le_max' _ _ mem
        change (0 ≤ v ∧ v ≤ 1) ∧ Integral (a*v)
        rcases mem_insert.mp z with eq|m
        · rw [eq,mul_zero];exact ⟨⟨le_rfl,zero_le_one⟩,int_zero⟩
        obtain ⟨A,e,fv⟩ := mem_image.mp m
        have hA := (list_narrow o h).mp (mem_filter.mp e).1
        have low : 1 ≤ cap g x A := by
          have b := h.cuts A (proper_of_in_out hA.1 hA.2.1)
          split at b <;> linarith
        refine ⟨⟨pos,?_⟩,?_⟩
        · have nn : 0 ≤ mass y ((cut g A).erase i) := mass_nonneg (fun j => (ih.1 j).1) _
          unfold f at fv;linarith
        rw [← fv]
        unfold f
        rw [mul_sub,mul_sub,mul_two]
        exact ((q.add q).sub (mass_grid k _)).sub (mass_grid ih.2 _)
      exact ⟨fun i => (chk i).1,fun i => (chk i).2⟩
  exact fits_box ⟨a,q,l,r,(aux n).2⟩ (aux n).1

theorem complement_sized (D : Setup g s t x u c p) (b : GridAt B x) :
    inputOK B u := by
  have k := rounds_sized D.hk (findCut g _ D.hk.nn) b p (Fintype.card E)
  rw [compute D] at k;exact k

end PathTSP.Alg
