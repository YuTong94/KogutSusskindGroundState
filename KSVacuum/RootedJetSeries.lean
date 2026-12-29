import KSVacuum.RootedJetSubstitution
import KSVacuum.RectJetAction
import KSVacuum.RectTensorFlat

/-!
# The first permitted degree of an absolutely summable rooted series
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

include h z

theorem flat_slot (i : Slot) :
    FlatJet u 1 (fun t => Series.component v (W t) i) := by
  apply FlatJet.first
  · refine contDiffAt_infty.mpr fun n => ?_
    obtain ⟨D,b⟩ := h n
    obtain ⟨A,l⟩ := logs n
    exact (chi_bound b _ _ _ (in_radius v i.1) l i.2).smooth.contDiffAt
  rw [Series.component,z,chi_flat _ _ _ (Mesh.trivial N M T)]
  rfl

theorem flat_term (P : Coefficient d) (I : Slots d) :
    FlatJet u d (fun t => contribution P v (W t) I) := by
  have a := FlatJet.product (u := fun i t => Series.component v (W t) (I i))
    (s := univ) (fun i _ => flat_slot h v z (I i))
  rw [card_univ,Fintype.card_fin] at a
  exact a.scalar (P v I)

include p s in
theorem flat_rooted : FlatJet u d (fun t => evaluate P v (W t)) := by
  refine ⟨contDiffAt_infty.mpr fun n => ?_,fun i hi => ?_⟩
  · obtain ⟨D,b⟩ := h n
    obtain ⟨A,l⟩ := logs n
    exact (rooted b v l p s).contDiffAt
  obtain ⟨D,b⟩ := h i
  obtain ⟨A,l⟩ := logs i
  rw [rooted_derivative b v l p s le_rfl]
  refine HasSum.tsum_eq (hasSum_zero.congr_fun ?_)
  exact fun I => (flat_term h v z P I).zero i hi

omit h
variable [NeZero N] [NeZero M] [NeZero T] (a : ∀ i, FamilyAt u (fun t => W t i))

include a s p in
theorem flat_family :
    FlatJet u d (fun t => evaluate P v (W t)) := by
  let Z := chart (W u)
  have q (n : ℕ) : ∃ D, ∀ e, Link n (fun t => Z t e) D := by
    obtain ⟨D,_,k⟩ := retract_bound n
    exact ⟨_,fun i => chart_bound (W u) i k⟩
  have e := family_recovers a
  have l : Z (input W u u) = 1 := e.eq_of_nhds.symm.trans z
  have j := (flat_rooted q v s p l).precompose ((input_smooth a).of_le (by simp))
  have g : (fun t => evaluate P v (W t)) =ᶠ[𝓝 u]
      (fun t => evaluate P v (Z t)) ∘ input W u :=
    e.mono fun _ b => congrArg (evaluate P v) b
  refine ⟨j.smooth.congr_of_eventuallyEq g,fun i hi => ?_⟩
  rw [(g.iteratedFDeriv ℝ i).eq_of_nhds]
  exact j.zero i hi

end KSVacuum.Haar.Forest.Rect.Jets
