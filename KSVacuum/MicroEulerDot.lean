import KSVacuum.MicroEulerReal
import KSVacuum.MicroEulerPack

/-!
# Complex bilinear quaternion products acting on continuous paths
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace

abbrev Line := C(I,Biquat)

def flipL : Line →L[ℂ] Line := ContinuousLinearMap.compLeftContinuous ℂ I flipQ

def centerQ : Biquat →L[ℂ] Biquat := realQ.smulRight 1

def centerL : Line →L[ℂ] Line := ContinuousLinearMap.compLeftContinuous ℂ I centerQ

def dot (x y : Line) : Line := centerL (x * flipL y)

theorem flipL_apply (x : Line) (t : I) : flipL x t = star (x t) := rfl

theorem dot_apply (x y : Line) (t : I) :
    dot x y t = bilinear (x t) (y t) • (1 : Biquat) := rfl

theorem dot_smul (x y z : Line) (t : I) :
    (dot x y * z) t = bilinear (x t) (y t) • z t := by
  rw [_root_.mul_apply,dot_apply,smul_mul_assoc,one_mul]

theorem dot_swap (x y : Line) : dot x y = dot y x := by
  ext t : 1
  rw [dot_apply,dot_apply,bilinear_swap]

theorem dot_diff (x y z : Line) : dot x (y-z) = dot x y - dot x z := by
  rw [dot,map_sub,mul_sub,map_sub]
  rfl

theorem dot_change (x y z w : Line) : dot x y - dot z w = dot x (y-w) + dot w (x-z) := by
  rw [dot_diff,dot_diff,dot_swap w x,dot_swap w z]
  abel

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
  {f g : P → Line} {n : ℕ∞ω}

theorem dot_smooth (a : ContDiff ℂ n f) (b : ContDiff ℂ n g) :
    ContDiff ℂ n (fun p => dot (f p) (g p)) :=
  centerL.contDiff.comp (a.mul (flipL.contDiff.comp b))

end KSVacuum.Physical.MicroEuler
