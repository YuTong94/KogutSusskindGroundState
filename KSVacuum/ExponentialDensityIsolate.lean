import KSVacuum.ExponentialDensityCalibration

/-!
# Isolating the regular Hopf sheet by compactness and local inversion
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

theorem project_mem : project p ∈ cube := fun i _ => (p i).property

theorem project_onto (e : x ∈ cube) : ∃ p, project p = x :=
  ⟨fun i => ⟨x i,e i (mem_univ _)⟩,rfl⟩

theorem ambient_cont : Continuous ambient := by
  rw [assemble_eq]
  unfold assembled
  fun_prop

theorem compact_exclusion (v : V ∈ 𝓝 center) :
    ∀ᶠ x in 𝓝 center, ∀ p, ambient (project p) = ambient x → project p ∈ V := by
  obtain ⟨W,s,o,t⟩ := _root_.mem_nhds_iff.mp v
  have k : IsCompact (ambient '' project '' (project ⁻¹' W)ᶜ) :=
    ((o.preimage project_cont).isClosed_compl.isCompact.image project_cont).image ambient_cont
  have u : ambient center ∉ ambient '' project '' (project ⁻¹' W)ᶜ := by
    rintro ⟨_,⟨b,hb,rfl⟩,e⟩
    have w := sample_unique b (Subtype.ext e)
    exact hb (by rw [w]; exact t)
  filter_upwards [ambient_cont.continuousAt.eventually (k.isClosed.isOpen_compl.mem_nhds u)]
    with x hx
  intro b hb
  by_contra a
  exact hx ⟨_,⟨b,fun w => a (s w),rfl⟩,hb⟩

theorem injective_near :
    ∃ V ∈ 𝓝 center, InjOn fromCube V := by
  let D := fderiv ℝ fromCube center
  have n : D.det ≠ 0 := by unfold D; rw [fromCube_det]; positivity
  let e := D.toContinuousLinearEquivOfDetNeZero n
  have d : HasFDerivAt fromCube e.toContinuousLinearMap center := by
    unfold e
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (fromCube_smooth.differentiableAt (by simp)).hasFDerivAt
  let f := fromCube_smooth.toOpenPartialHomeomorph fromCube (f' := e) d (by simp)
  exact ⟨f.source,f.open_source.mem_nhds
    (fromCube_smooth.mem_toOpenPartialHomeomorph_source (f' := e) d (by simp)),f.injOn⟩

end KSVacuum.Atlas.ExponentialDensity
