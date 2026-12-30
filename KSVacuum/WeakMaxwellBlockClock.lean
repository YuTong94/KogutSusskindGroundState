import KSVacuum.WeakMaxwellPotential
import KSVacuum.WeakQuotientLost

/-!
# Each coarse time interval collects precisely the fine root shifts
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Haar.Forest.Rect.TreeChart.Twisted
open KSVacuum.QuotientVolume.Interval Weak.TerminalChart
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
open Physical.PW.Micro Oscillator.Colour KSVacuum.QuotientVolume.Circle
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable (Ω : GroupQ) (u : Parameters N S)
open Haar.Forest.Rect
variable (t x y : ℤ)

omit [NeZero d] in
theorem fine_slot (i : Fin d) :
    t*d+i.val = ((finProdFinEquiv (layer S t,i)).val:ℤ) + (t/S)*(S*d : ℕ) := by
  change t*d+i.val = ((i.val+d*(layer S t).val:ℕ):ℤ) + _
  push_cast
  rw [show ((layer S t).val:ℤ) = t%S from residue_cast _ _]
  linear_combination -(d:ℤ) * Int.emod_add_ediv_mul t (S:ℤ)

theorem fine_time (i : Fin d) :
    layer (S*d) (t*d+i.val) = finProdFinEquiv (layer S t,i) := by
  rw [fine_slot (S := S)]
  apply Fin.ext
  have u (a : ℤ) : ((layer (S*d) a).val:ℤ) = a % (S*d : ℕ) := residue_cast _ _
  apply Int.ofNat_inj.mp
  rw [u,Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by positivity)
    (by exact_mod_cast (finProdFinEquiv (layer S t,i)).isLt)]

theorem fine_sheet (i : Fin d) :
    sheet (S*d) Ω (t*d+i.val) = sheet S Ω t := by
  rw [fine_slot (S := S),sheet_period,sheet_first,mul_one]
  rfl

variable (w : Parameters N (S*d)) {P : Mesh d N N (S*d) M M S} (h : Aligned P)

theorem Aligned.collect :
    rate Ω (h.anchors.factor S (NeZero.pos d) w).2 t =
      ∑ i : Fin d, rate Ω w (t*d+i.val) := by
  simp only [rate,fine_time,fine_sheet,← map_sum]
  apply congrArg (Oscillator.Colour.turn _)
  simp only [rootAngle,← map_sum]
  apply congrArg Atlas.embed
  funext i
  rw [Finset.sum_apply,h.anchors.factor_root]

end KSVacuum.QuotientVolume.Torus
