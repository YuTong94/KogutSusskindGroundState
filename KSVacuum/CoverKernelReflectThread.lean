import KSVacuum.CoverKernelReflectThin

/-!
# Temporal words as functions of a sequence of normal links
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M R T : ℕ} (k : ℕ) (U : Edge N M R → GroupQ)

def strand (u : ZMod R → GroupQ) (t : ZMod R) : ℕ → GroupQ
  | 0 => 1
  | n+1 => u t * strand u (t+1) n

theorem strand_measurable (t : ZMod R) :
    Measurable (fun u : ZMod R → GroupQ => strand u t k) := by
  induction k generalizing t with
  | zero => exact measurable_const
  | succ n ih => exact (measurable_pi_apply t).mul (ih (t+1))

theorem strand_segment (x : SpatialSite N M) (t : ZMod R) :
    segment U (point x t) 2 k = strand (fun r => U (point x r,2)) t k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => rw [segment,← point_time,ih,strand]

theorem thin_plane (t : ZMod T) :
    plane (thin T k U) t = plane U (↑(t.val*k)) :=
  congrArg Prod.fst (congrFun (thin_shots (T := T) k U) t)

theorem thin_normal (t : ZMod T) (x : SpatialSite N M) :
    normal (thin T k U) t x = strand (fun r => U (point x r,2)) (↑(t.val*k)) k :=
  (congrFun (congrArg Prod.snd (congrFun (thin_shots (T := T) k U) t)) x).trans
    (strand_segment k U x (↑(t.val*k)))

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
