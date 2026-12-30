import KSVacuum.WeakMaxwellUnwrapped
import KSVacuum.WeakMaxwellLinear
import KSVacuum.WeakMaxwellClipped

/-!
# The two evaluations of each signed route give the assigned data
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak Weak.TerminalChart Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {L n : ℕ} [NeZero n] (hl : 0 < L) (Ω : GroupQ) (z : Coordinates.Space hl (Fin n))
variable {k X Y : ℕ} {g f : Uneven.AxisMap k} {c γ J K B β : ℝ} {D : Responses g f c}

theorem coord_clipped (g : GroupQ) (a : Fin 3) :
    coord a ((2:ℝ) • Atlas.logQ (reprQ g)) = Atlas.angle g a := by
  rw [coord_eq,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul]
  fin_cases a <;> simp [Linearized.colour,Atlas.angle,Atlas.component,Atlas.axisQ,
    Quaternion.inner_def] <;> rfl

variable [NeZero L]

theorem route_clipped (x : Vert L L n) (a : Fin 3) :
    routeData hl Ω z (root x) a clipped = datum (root x) (chartLinks hl Ω z) a := by
  funext e
  rw [routeData,clipped,route_lift,coord_clipped,datum,chi,root_projects]

omit [NeZero L] in
theorem route_read (x : Vert L L n) (a : Fin 3) (h : Assignment D γ J K) (p : 0 < γ) :
    D.value (root x) (routeData hl Ω z (root x) a List.sum) =
      D.value (root x) (data hl Ω z a) :=
  route_value hl Ω z _ _ h p

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
