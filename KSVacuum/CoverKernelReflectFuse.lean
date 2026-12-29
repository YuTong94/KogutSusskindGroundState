import KSVacuum.CoverKernelReflectFrame

/-!
# Fusing two consecutive links and changing the intervening plane frame
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

abbrev Shot (N M : ℕ) := Layer N M × Frames N M
abbrev shotLaw (N M : ℕ) [NeZero N] [NeZero M] :=
  (planeLaw N M).prod (normalLaw N M)

theorem swap_ends {A G : Type} [MeasurableSpace A] [MeasurableSpace G]
    (μ : Measure A) (ν : Measure G) [SFinite μ] [SFinite ν] :
    MeasurePreserving (fun z : G × (A × G) => (z.2.2,(z.2.1,z.1)))
      (ν.prod (μ.prod ν)) (ν.prod (μ.prod ν)) := by
  have a : MeasurePreserving (fun z : G × (A × G) => ((z.1,z.2.2),z.2.1))
      (ν.prod (μ.prod ν)) ((ν.prod ν).prod μ) :=
    ((measurePreserving_prodAssoc ν ν μ).symm MeasurableEquiv.prodAssoc).comp
      ((MeasurePreserving.id ν).prod Measure.measurePreserving_swap)
  have b : MeasurePreserving (fun z : (G × G) × A => (z.1.1,(z.2,z.1.2)))
      ((ν.prod ν).prod μ) (ν.prod (μ.prod ν)) :=
    ((MeasurePreserving.id ν).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc ν ν μ)
  exact b.comp ((Measure.measurePreserving_swap.prod (MeasurePreserving.id μ)).comp a)

theorem swap_frames {A G : Type} [MeasurableSpace A] [MeasurableSpace G]
    (μ : Measure A) (ν : Measure G) [SFinite μ] [SFinite ν] :
    MeasurePreserving (fun z : (A × G) × (A × G) => ((z.1.1,z.2.2),(z.2.1,z.1.2)))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  have p := measurePreserving_prodAssoc μ ν (μ.prod ν)
  exact (p.symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod (swap_ends μ ν)).comp p)

variable {N M : ℕ} [NeZero N] [NeZero M]

def fuse (z : Shot N M × Shot N M) : Shot N M × Shot N M :=
  ((z.1.1,z.1.2*z.2.2),(twist z.1.2 z.2.1,z.1.2))

theorem fuse_law : MeasurePreserving (@fuse N M)
    ((shotLaw N M).prod (shotLaw N M)) ((shotLaw N M).prod (shotLaw N M)) := by
  let r (x y : Shot N M) := (twist x.2 y.1,x.2*y.2)
  have m : Measurable (uncurry r) := by
    unfold uncurry r twist
    fun_prop
  have h (x) : MeasurePreserving (r x) (shotLaw N M) (shotLaw N M) :=
    (twist_law x.2).prod (frames_left x.2)
  exact (swap_frames (planeLaw N M) (normalLaw N M)).comp
    (Haar.fiber (μ := shotLaw N M) (F := r) m h)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
