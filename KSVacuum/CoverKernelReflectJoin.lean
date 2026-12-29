import KSVacuum.CoverKernelReflectBounded

/-!
# Endpoints and reversal of a closed strip
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {X : Type} {n : ℕ} (A B : X) (x : Fin n → X)

/-- Both endpoints are available to the mark, including shared plane links. -/
def withEnds (A B : X) (x : Fin n → X) : Fin (n+2) → X :=
  Fin.cons A (Fin.snoc x B)

theorem ends_first : withEnds A B x 0 = A := by rw [withEnds,Fin.cons_zero]

theorem ends_inner (i : Fin n) : withEnds A B x (i.castSucc.succ) = x i := by
  rw [withEnds,Fin.cons_succ,Fin.snoc_castSucc]

theorem ends_last : withEnds A B x (Fin.last (n+1)) = B := by
  rw [withEnds,← Fin.succ_last,Fin.cons_succ,Fin.snoc_last]

theorem ends_rev : (withEnds A B x ∘ Fin.rev) = withEnds B A (x ∘ Fin.rev) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Function.comp_apply,Fin.rev_zero,ends_last,ends_first]
  refine Fin.lastCases ?_ (fun t => ?_) j
  · rw [Fin.succ_last,Function.comp_apply,Fin.rev_last,ends_first,ends_last]
  rw [Function.comp_apply,Fin.rev_succ,Fin.rev_castSucc]
  change withEnds A B x (t.rev.castSucc.succ) = _
  rw [ends_inner,ends_inner,Function.comp_apply]

theorem ends_measurable {Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {v w : Y → X} {z : Y → Fin n → X}
    (p : Measurable v) (q : Measurable w) (r : Measurable z) :
    Measurable (fun y => withEnds (v y) (w y) (z y)) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [ends_first] using p
  refine Fin.lastCases ?_ (fun t => ?_) j
  · simpa only [Fin.succ_last,ends_last] using q
  simp only [ends_inner]
  exact (measurable_pi_apply t).comp r

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
