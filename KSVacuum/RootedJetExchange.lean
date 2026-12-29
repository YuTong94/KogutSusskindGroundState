import KSVacuum.RootedJetSeries

/-!
# Absolute convergence of the mixed derivative series after a smooth substitution
-/

noncomputable section
open Filter Topology Metric Finset
open scoped ContDiff Classical Quaternion
namespace KSVacuum.Haar.Forest.Rect.Jets

open Atlas TreeChart TreeChart.Series Perturbed.Variance.Roots
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N M T d r : ℕ} {α C : ℝ} {P : Coefficient d}
  {u : E} {W : E → Edge N M T → GroupQ}
  (h : ∀ n, ∃ D, ∀ e, Link n (fun t => W t e) D)
  (v : Energy.Lattice) (s : Controlled P α C) (p : 0 < α) (z : W u = 1)

variable {F I : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {f : I → F → ℝ} {a : ℕ → I → ℝ} {g : E → F}

theorem Majorized.mixed (b : Majorized n f a) (c : ContDiffAt ℝ n g u)
    (V : Fin n → E) :
    HasSum (fun i => iteratedFDeriv ℝ n (f i ∘ g) u V)
      (iteratedFDeriv ℝ n ((fun x => ∑' i, f i x) ∘ g) u V) := by
  have y (r : ℕ) (hr : r ≤ n) (W : Fin r → F) :
      HasSum (fun i => ftaylorSeries ℝ (f i) (g u) r W)
        (ftaylorSeries ℝ (fun x => ∑' i, f i x) (g u) r W) := by
    have j := (b.absolute hr (g u)).of_norm.hasSum
    rw [← b.exchange hr] at j
    exact (ContinuousMultilinearMap.apply ℝ _ ℝ W).hasSum j
  have e (i : I) := iteratedFDeriv_comp ((b.smooth i).contDiffAt (x := g u)) c
    (i := n) le_rfl
  simp only [iteratedFDeriv_comp b.regular.contDiffAt c (i := n) le_rfl,e,
    FormalMultilinearSeries.taylorComp,_root_.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  exact hasSum_sum fun j _ => y _ j.length_le _

variable [NeZero N] [NeZero M] [NeZero T]
  {Y : F → E} {y : F} (w : ∀ i, FamilyAt (Y y) (fun t => W t i)) (b : ContDiffAt ℝ ∞ Y y)

include w b in
theorem flat_component (i : Slot) (z : W (Y y) = 1) :
    FlatJet y 1 (fun t => Series.component v (W (Y t)) i) := by
  have e : FlatJet (Y y) 1 (fun t => Series.component v (W t) i) := by
    apply FlatJet.first
    · refine contDiffAt_infty.mpr fun n => ?_
      obtain ⟨D,_,k⟩ := retract_bound n
      obtain ⟨A,l⟩ := logs n
      exact transfer (H := fun V => Series.component v V i) w
        (chi_bound (fun e => chart_bound (W (Y y)) e k) _ _ _ (in_radius v i.1) l i.2).smooth
    rw [Series.component,z,chi_flat _ _ _ (Mesh.trivial N M T)]
    rfl
  exact e.precompose b

include w s p b in
theorem mixed_family (V : Fin r → F) :
    HasSum (fun I => iteratedFDeriv ℝ r (fun t => contribution P v (W (Y t)) I) y V)
      (iteratedFDeriv ℝ r (fun t => evaluate P v (W (Y t))) y V) := by
  obtain ⟨D,_,k⟩ := retract_bound r
  obtain ⟨A,l⟩ := logs r
  let Z := chart (W (Y y))
  let j := input W (Y y) ∘ Y
  have d : ContDiffAt ℝ r j y :=
    ((input_smooth w).of_le (by simp)).comp y (b.of_le (by simp))
  have c := dominated (fun i => chart_bound (W (Y y)) i k) v l p s
  have t := c.mixed d V
  have e := (family_recovers w).comp_tendsto b.continuousAt
  have u : (fun t => evaluate P v (W (Y t))) =ᶠ[𝓝 y]
      (fun x => evaluate P v (Z x)) ∘ j :=
    e.mono fun _ h => congrArg (evaluate P v) h
  rw [(u.iteratedFDeriv ℝ r).eq_of_nhds]
  refine t.congr_fun ?_
  intro I
  have q : (fun t => contribution P v (W (Y t)) I) =ᶠ[𝓝 y]
      (fun x => contribution P v (Z x) I) ∘ j :=
    e.mono fun _ h => congrArg (fun B => contribution P v B I) h
  rw [(q.iteratedFDeriv ℝ r).eq_of_nhds]

end KSVacuum.Haar.Forest.Rect.Jets
