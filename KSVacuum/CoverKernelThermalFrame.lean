import KSVacuum.WeakTerminalEdges
import KSVacuum.CoverKernelFineReadout
import KSVacuum.MicroHeatSquare
import KSVacuum.RectWordGauge

/-!
# Identification of physical vertex frames with rectangular changes of gauge
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal Quaternion
namespace KSVacuum.Weak.TerminalChart

open Haar Physical PW.Micro Haar.Forest.Rect Haar.Forest.Rect.Mesh Slices

open Fin.CommRing
variable {L n : ℕ} [NeZero L] [NeZero n] (hl : 0 < L)
  (U : Terminal L n) (g : Vertex L n → GroupQ)

def vertex (x : Vert L L n) : Vertex L n :=
  ((ZMod.finEquiv n).symm x.2.2,spatialSiteEquiv L (x.1,x.2.1))

theorem vertex_tip (e : Haar.Forest.Rect.Edge L L n) :
    vertex (tip e) = dst hl (bonds L n e) := by
  obtain ⟨⟨x,y,t⟩,i⟩ := e
  fin_cases i
  · have a := spatial_target hl (x,y) .x
    apply Prod.ext
    · change (ZMod.finEquiv n).symm (t+0) = (ZMod.finEquiv n).symm t
      rw [add_zero]
    exact a
  · have a := spatial_target hl (x,y) .y
    apply Prod.ext
    · change (ZMod.finEquiv n).symm (t+0) = (ZMod.finEquiv n).symm t
      rw [add_zero]
    exact a
  simp [vertex,tip,bonds,step,dst,directions,spatialSiteEquiv,finRotate_apply]

theorem frame :
    latticeBonds L n (act hl U g) = changeFrame (latticeBonds L n U) (g ∘ vertex) := by
  funext e
  change (g (src (bonds L n e)))⁻¹ * U (bonds L n e) * g (dst hl (bonds L n e)) =
    (g (vertex e.1))⁻¹ * U (bonds L n e) * g (vertex (tip e))
  rw [vertex_tip hl]
  rfl

end KSVacuum.Weak.TerminalChart
