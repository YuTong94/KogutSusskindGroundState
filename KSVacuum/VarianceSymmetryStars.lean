import KSVacuum.RectGaugeFields
import KSVacuum.VarianceSymmetryChange

/-!
# Transport of the simultaneous star discrepancies by orthogonal colour changes
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Perturbed.Variance
variable {k n m l N M T : ℕ}
variable (P : Mesh k N M T n m l) (H : Vert n m l → GroupQ) (V B : Edge n m l → GroupQ)
variable (X : P.Slot → GroupQ) (Y Z : P.Star → Angles)
  (s : P.Star) (j : Fin 6)

theorem angle_conjugate (h g : GroupQ) :
    angle (h * g * h⁻¹) = turn h (angle g) := by
  apply embed_injective
  rw [angle_embed,turn_embed,angle_embed]
  exact (congrArg logQ (TreeChart.adjoint h g)).trans (logQ_equivariant _ _)

theorem outgoing_quotient (v : Vert n m l) (p : Port) :
    outgoingValue (changeFrame B H) v p * (outgoingValue (changeFrame V H) v p)⁻¹ =
      (H v)⁻¹ * (outgoingValue B v p * (outgoingValue V v p)⁻¹) * H v := by
  rcases p with ⟨i,b⟩
  cases b <;> simp only [outgoingValue,changeFrame,reverse_tip,Bool.false_eq_true,↓reduceIte]
  · change ((H v)⁻¹ * _ * _) * ((H v)⁻¹ * _ * _)⁻¹ = _
    group
  group

def starFrame : (P.Star → Angles) →L[ℝ] (P.Star → Angles) :=
  ContinuousLinearMap.pi fun s => ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj i).comp ((turn (H s.val)⁻¹).comp
      ((column j).comp (ContinuousLinearMap.proj s)))

theorem starFrame_apply : P.starFrame H Y = P.movedStar H Y := rfl

theorem starFrame_inverse :
    P.starFrame (fun v => (H v)⁻¹) (P.starFrame H Y) = Y := by
  rw [P.starFrame_apply,P.starFrame_apply]
  funext s i j
  change turn ((H s.val)⁻¹)⁻¹ (column j (P.movedStar H Y s)) i = _
  rw [P.moved_column,turn_inverse]
  rfl

theorem starFrame_det : (P.starFrame H).det ≠ 0 := by
  let S := P.starFrame (fun v => (H v)⁻¹)
  have a : S.comp (P.starFrame H) = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun Y => P.starFrame_inverse H Y
  have b : S.det * (P.starFrame H).det = 1 := by
    change S.toLinearMap.det * (P.starFrame H).toLinearMap.det = _
    rw [← LinearMap.det_comp]
    change (S.comp (P.starFrame H)).det = _
    rw [a]
    exact LinearMap.det_id
  intro t
  rw [t,mul_zero] at b
  exact zero_ne_one b

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ)

theorem discrepancy_frame :
    P.discrepancy (changeFrame V H) (P.onSlots H X) (P.starFrame H Y) (P.onFree H R) 1 =
      P.starFrame H (P.discrepancy V X Y R 1) := by
  rw [P.starFrame_apply]
  funext s i j
  change angle (P.target s j (P.block _) * (P.target s j (changeFrame V H))⁻¹) i =
    turn (H s.val)⁻¹ (angle (P.target s j (P.block _) * (P.target s j V)⁻¹)) i
  rw [← P.assemble_frame,P.child_block_frame,← angle_conjugate,inv_inv]
  unfold target
  rw [outgoing_quotient]

end KSVacuum.Haar.Forest.Rect.Mesh
