import KSVacuum.MicroCovarianceBasis

/-!
# Contraction over the repeated color indices in the complexified transport source
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

namespace FrameShift

def mix (g : GroupQ) (i : Fin 3) (f : Fin 3 → ℂ) :=
  ∑ j, (rotation g i j : ℂ) * f j

theorem trace_mix (g : GroupQ) (f : Fin 3 → Fin 3 → ℂ) :
    ∑ i, mix g i (fun j => mix g i (f j)) = ∑ j, f j j := by
  simp only [mix,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← mul_assoc,← Finset.sum_mul,orthogonal]
  simp

theorem pair_mix (g : GroupQ) (f q : Fin 3 → ℂ) :
    ∑ i, mix g i f * mix g i q = ∑ j, f j * q j := by
  refine Eq.trans ?_ (trace_mix g (fun j k => f j * q k))
  refine sum_congr rfl fun i _ => ?_
  simp only [mix,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end FrameShift

end KSVacuum.Physical.MicroEuler
