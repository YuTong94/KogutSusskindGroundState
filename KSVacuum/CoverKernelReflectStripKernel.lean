import KSVacuum.CoverKernelReflectStrip

/-!
# Measurable strip kernels including marks on both boundary planes
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

abbrev rowLaw {X : Type} [MeasurableSpace X] (μ : Measure X) (n : ℕ) :=
  Measure.pi fun _ : Fin n => μ

theorem BoundedMark.kernel {Ω : Type} [MeasurableSpace Ω] {f : Ω → Ω → ℝ}
    (h : BoundedMark (uncurry f)) : Mark f := by
  obtain ⟨C,c⟩ := h.bounded
  exact ⟨h.measurable,fun x y => h.nonneg (x,y),C,fun x y => c (x,y)⟩

variable {N M n : ℕ} [NeZero N] [NeZero M] {K : Layer N M → Layer N M → ℝ}
  {F : Strip N M n → ℝ}

def stripIntegral (F : Strip N M n → ℝ) (A B : Layer N M) :=
  ∫ x, ∫ g, F (withEnds A B x,g) ∂rowLaw (normalLaw N M) (n+1)
    ∂rowLaw (planeLaw N M) n

def stripKernel (K : Layer N M → Layer N M → ℝ) (F : Strip N M n → ℝ) :=
  stripIntegral fun z => F z * stripDensity K z

theorem strip_integral_mark (h : BoundedMark F) : Mark (stripIntegral F) := by
  let L (p : (Layer N M × Layer N M) × (Fin n → Layer N M))
      (g : Fin (n+1) → Frames N M) := F (withEnds p.1.1 p.1.2 p.2,g)
  have a : BoundedMark (uncurry L) := by
    apply h.comp (u := fun p : ((Layer N M × Layer N M) × (Fin n → Layer N M)) ×
      (Fin (n+1) → Frames N M) => (withEnds p.1.1.1 p.1.1.2 p.1.2,p.2))
    exact (ends_measurable measurable_fst.fst.fst measurable_fst.fst.snd
      measurable_fst.snd).prodMk measurable_snd
  let W (p : Layer N M × Layer N M) (x : Fin n → Layer N M) :=
    ∫ g, L (p,x) g ∂rowLaw (normalLaw N M) (n+1)
  have b : BoundedMark (uncurry W) := a.average _
  exact BoundedMark.kernel (f := stripIntegral F) (b.average _)

theorem strip_mark (p : Mark K) (h : BoundedMark F) : Mark (stripKernel K F) :=
  strip_integral_mark (h.mul (strip_bounded p))

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
