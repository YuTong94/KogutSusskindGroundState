import KSVacuum.WeakGaussianShear

/-!
# Dropping a measure-preserving parameter block
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume

open scoped ENNReal

open Set

namespace Separated

variable {P X Y : Type} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]

/-- A full change of variables which acts trivially on an auxiliary
coordinate and independently of it on the quotient. -/
structure Chart (P X Y : Type) [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y] where
  full : P × X ≃ᵐ P × Y
  base : X → Y
  over : ∀ p x, full (p,x) = (p,base x)

namespace Chart

variable (e : Chart P X Y)

/-- Restricting the inverse at a single auxiliary point constructs the
inverse on the complementary coordinates. -/
def reduce (o : P) : X ≃ᵐ Y where
  toFun := e.base
  invFun y := (e.full.symm (o,y)).2
  left_inv x := by
    change (e.full.symm (o,e.base x)).2 = x
    rw [← e.over o x,MeasurableEquiv.symm_apply_apply]
  right_inv y := by
    have t := e.full.apply_symm_apply (o,y)
    exact congrArg Prod.snd
      ((e.over (e.full.symm (o,y)).1 (e.full.symm (o,y)).2).symm.trans t)
  measurable_toFun := by
    have h : Measurable (fun x => e.full (o,x)) :=
      e.full.measurable.comp (measurable_const.prodMk measurable_id)
    change Measurable e.base
    simpa only [e.over] using h.snd
  measurable_invFun := (e.full.symm.measurable.comp (measurable_const.prodMk measurable_id)).snd

/-- Test on a finite, positive measure rectangle. This avoids division
by the total volume of a noncompact gauge group. -/
theorem reduce_law {μ : Measure P} {ν : Measure X} {ρ : Measure Y}
    [SigmaFinite μ] [NeZero μ] [SFinite ν] [SFinite ρ] {c : ℝ≥0∞} (o : P)
    (h : MeasurePreserving e.full (μ.prod ν) (c • μ.prod ρ)) :
    MeasurePreserving (e.reduce o) ν (c • ρ) := by
  obtain ⟨A,a,_,b,t⟩ := Measure.exists_subset_measure_lt_top MeasurableSet.univ
    (Measure.measure_univ_pos.mpr (NeZero.ne μ))
  refine ⟨(e.reduce o).measurable,?_⟩
  ext B m
  have q := h.measure_preimage (a.prod m).nullMeasurableSet
  have r : e.full ⁻¹' (A ×ˢ B) = A ×ˢ ((e.reduce o) ⁻¹' B) := by
    ext ⟨p,x⟩
    rw [Set.mem_preimage,e.over]
    rfl
  rw [r,Measure.prod_prod,smul_apply,Measure.prod_prod,smul_eq_mul,
    mul_left_comm c] at q
  rw [Measure.map_apply (e.reduce o).measurable m,smul_apply,smul_eq_mul]
  exact (ENNReal.mul_right_inj b.ne' t.ne).mp q

end Chart

end Separated

end KSVacuum.QuotientVolume
