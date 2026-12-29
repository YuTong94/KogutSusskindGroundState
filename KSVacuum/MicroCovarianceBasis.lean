import KSVacuum.MicroCovarianceAction
import KSVacuum.RectGaugeTriple

/-!
# The real orthogonal matrix rotating the three left-invariant angular directions
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

namespace FrameShift

open Haar.Forest.Rect Atlas

def unitColor (i : Fin 3) : Color := fun j => if j = i then 1 else 0

def rotation (g : GroupQ) (i j : Fin 3) : ℝ :=
  Mesh.turn g⁻¹ (unitColor i) j

theorem transpose (g : GroupQ) (i j : Fin 3) :
    rotation g i j = Mesh.turn g (unitColor j) i := by
  have t := Mesh.turn_dot g⁻¹ (unitColor i) (Mesh.turn g (unitColor j))
  rw [Mesh.turn_inverse] at t
  simpa [rotation,unitColor] using t

theorem orthogonal (g : GroupQ) (j k : Fin 3) :
    ∑ i, (rotation g i j : ℂ) * rotation g i k = if j = k then 1 else 0 := by
  have t := Mesh.turn_dot g (unitColor j) (unitColor k)
  simp only [transpose,← Complex.ofReal_mul,← Complex.ofReal_sum,t]
  by_cases a : j = k <;> simp [unitColor,a,eq_comm]

theorem unit_embed (i : Fin 3) : embed (unitColor i) = gen i := by
  rw [embed_apply]
  simp [unitColor,ite_smul]

theorem rotate_gen (g : GroupQ) (i : Fin 3) :
    rotateQ g g (gen i) = ∑ j, rotation g i j • gen j := by
  have h : (reprQ g⁻¹)⁻¹ = reprQ g := by
    apply mul_left_cancel₀ (show reprQ g⁻¹ ≠ 0 from unit_ne g⁻¹)
    rw [mul_inv_cancel₀ (show reprQ g⁻¹ ≠ 0 from unit_ne g⁻¹),← map_mul,inv_mul_cancel,map_one]
  have u := Mesh.turn_embed g⁻¹ (unitColor i)
  rw [unit_embed,embed_apply,adj] at u
  rw [rotate_apply,← h]
  exact u.symm

theorem rotate_direction (g h : GroupQ) (i : Fin 3) (q : ℍ) :
    rotateQ g h (gen i * q) = ∑ j, rotation g i j • (gen j * rotateQ g h q) := by
  rw [← rotate_mul g g h,rotate_gen,Finset.sum_mul]
  simp only [smul_mul_assoc]

end FrameShift

end KSVacuum.Physical.MicroEuler
