import KSVacuum.RectFiberCoordinates

/-!
# Equality between the actual group discrepancy and the normalized local equation
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)

theorem assemble_mean :
    P.raw (P.assemble X Y R H) s.val (ports j) * reprQ (P.target s j B)⁻¹ =
      mean (P.coefficients B X R s) (Y s) j := by
  rw [raw,← avg_mul_right,mean]
  exact congrArg avg (funext fun z => P.assemble_contribution s j z B X Y R H)

theorem normalize_mul (q : Q) (w h : GroupQ) :
    normalize (q * reprQ h) (w * h) = normalize q w * h := by
  simpa only [map_one,one_mul] using normalize_two q w 1 h

def straightError :=
  P.word (P.assemble X Y R H) 0 0 s.val (ports j) * (P.target s j B)⁻¹

theorem assemble_output :
    P.target s j (P.block (P.assemble X Y R H)) * (P.target s j B)⁻¹ =
      normalize (mean (P.coefficients B X R s) (Y s) j) (P.straightError s j B X Y R H) := by
  rw [target,outgoing_block,blockOut,← normalize_mul,assemble_mean]
  rfl

theorem assemble_angle (h : Good (P.coefficients B X R s) (Y s)) :
    angle (P.target s j (P.block (P.assemble X Y R H)) * (P.target s j B)⁻¹) =
      localLog (mean (P.coefficients B X R s) (Y s) j) := by
  rw [assemble_output,log_value (h.ne j) _ (h.chart j)]

theorem assemble_iff (h : Good (P.coefficients B X R s) (Y s)) :
    (∀ j, P.target s j (P.block (P.assemble X Y R H)) = P.target s j B) ↔
      equation (P.coefficients B X R s) (Y s) = 0 := by
  have t (j : Fin 6) :
      P.target s j (P.block (P.assemble X Y R H)) = P.target s j B ↔
        localLog (mean (P.coefficients B X R s) (Y s) j) = 0 := by
    rw [← mul_inv_eq_one,assemble_output,local_equation (h.ne j) _ (h.chart j)]
  constructor
  · intro e
    funext i j
    exact congrFun ((t j).mp (e j)) i
  intro e j
  apply (t j).mpr
  funext i
  exact congrFun (congrFun e i) j

end KSVacuum.Haar.Forest.Rect.Mesh
