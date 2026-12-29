import KSVacuum.RegularActionDefect
import KSVacuum.RectTreeBound
import KSVacuum.RectTreeLoop

/-!
# Bounded change between two tree frames on the universal cover
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Atlas Finset Real
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T : ℕ} (U : Edge N M T → GroupQ)
  (v y b : Energy.Lattice) (e : Index) (i a : Fin 3)

def leg : GroupQ := ordered (project N M T v) (displace v b) U

def faceLink : GroupQ := loop U (project N M T v) (displace v (origin e)) e.2.1

def transport : GroupQ := leg U v y * leg U y b * (leg U v b)⁻¹

def rotated : Edge N M T → GroupQ := changeFrame U (fun _ => (leg U v y)⁻¹)

theorem leg_self : leg U v v = 1 := by
  have q : displace v v = 0 := by funext i; fin_cases i <;> simp [displace]
  rw [leg,q,ordered_zero]

theorem transport_self : transport U v y y = 1 := by
  rw [transport,leg_self,mul_one,mul_inv_cancel]

theorem faceLink_eq :
    faceLink U v e = leg U v (origin e) * U (project N M T (origin e),e.2.1) *
      (leg U v (Energy.Flow.tip e))⁻¹ := by
  rw [faceLink,loop,project_eq,at_tip]
  rfl

theorem rotated_face :
    faceLink (rotated U v y) y e = leg U v y * faceLink U y e * (leg U v y)⁻¹ := by
  rw [rotated,faceLink,loop_frame,inv_inv]
  rfl

theorem rotated_dist :
    dist (faceLink (rotated U v y) y e) 1 = dist (faceLink U y e) 1 := by
  rw [rotated_face,end_dist]
  simpa only [mul_one] using shift_left (faceLink U y e) 1 (leg U v y)

theorem transport_step :
    transport U v y (origin e) * faceLink U v e =
      faceLink (rotated U v y) y e * transport U v y (Energy.Flow.tip e) := by
  rw [rotated_face,faceLink_eq,faceLink_eq,transport,transport]
  group

theorem transport_tree (h : TreeEdge (displace y (origin e)) e.2.1) :
    dist (transport U v y (Energy.Flow.tip e)) (transport U v y (origin e)) =
      dist (faceLink U v e) 1 := by
  have q := transport_step U v y e
  have h1 : faceLink (rotated U v y) y e = 1 := loop_trivial _ _ _ _ h
  rw [h1,one_mul] at q
  rw [← q]
  simpa only [mul_one] using shift_left (faceLink U v e) 1 (transport U v y (origin e))

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
