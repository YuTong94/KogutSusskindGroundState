import KSVacuum.ExponentialDensityIsolate

/-!
# A common neighborhood in the two Haar parameterizations
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff Quaternion Classical
namespace KSVacuum.Atlas.ExponentialDensity

open Set Real
open scoped Haar unitInterval
variable (p : Parameters) (x y : Color)
open Metric
open scoped ENNReal
variable {d : ℝ} (h : LinkBox d) {V S : Set Color}

structure Sheet (d : ℝ) (V : Set Color) : Prop where
  inside : V ⊆ cube
  local_gap : ∀ x ∈ V, ‖atMid x - 1‖ < Chart.width/4
  chart : ∀ x ∈ V, ‖fromCube x‖ < d
  unique : ∀ x ∈ V, ∀ p, ambient (project p) = ambient x → project p = x
  injective : InjOn fromCube V
  smooth : ∀ x ∈ V, ContDiffAt ℝ 1 fromCube x

include h in
theorem local_sheet : ∃ V ∈ 𝓝 center, Sheet d V := by
  obtain ⟨U,o,i⟩ := injective_near
  have a : ∀ᶠ x in 𝓝 center, ‖atMid x - 1‖ < Chart.width/4 :=
    (atMid_smooth.continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (by simp [Chart.width_pos]))
  have b : ∀ᶠ x in 𝓝 center, ‖fromCube x‖ < d :=
    fromCube_smooth.continuousAt.norm.eventually (gt_mem_nhds (by simpa using h.pos))
  have t := fromCube_smooth.eventually (by simp)
  have v : ∀ᶠ x in 𝓝 center, x ∈ cube ∧ x ∈ U ∧
      (∀ p, ambient (project p) = ambient x → project p ∈ U) ∧
      ‖atMid x - 1‖ < Chart.width/4 ∧ ‖fromCube x‖ < d ∧ ContDiffAt ℝ 1 fromCube x :=
    (eventually_mem_set.mpr center_open).and ((eventually_mem_set.mpr o).and
      ((compact_exclusion o).and (a.and (b.and t))))
  let V := {x | x ∈ cube ∧ x ∈ U ∧
      (∀ p, ambient (project p) = ambient x → project p ∈ U) ∧
      ‖atMid x - 1‖ < Chart.width/4 ∧ ‖fromCube x‖ < d ∧ ContDiffAt ℝ 1 fromCube x}
  refine ⟨V,v,fun _ e => e.1,fun _ e => e.2.2.2.1,fun _ e => e.2.2.2.2.1,?_,
    i.mono (fun _ e => e.2.1),fun _ e => e.2.2.2.2.2⟩
  intro x e p t
  apply i (e.2.2.1 _ t) e.2.1
  rw [fromCube,fromCube,atMid,atMid,t]

end KSVacuum.Atlas.ExponentialDensity
