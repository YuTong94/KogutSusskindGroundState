import KSVacuum.WeakMicroProjection
import KSVacuum.WeakMicroField
import KSVacuum.WeakGaussianModes

/-!
# The transverse bridge with a fixed initial tree gauge and a drifting based gradient
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped Classical Quaternion unitInterval
namespace KSVacuum.Weak.Gaussian.Micro

open Hodge Oscillator Physical Physical.MicroEuler PW.Micro Haar.Forest.Rect.TreeChart

variable {N M : ℕ} (hn : 0 < N) (r : Plan N M) (x c : ℝ)
  (a b : Mesh.Vector N) (g : Gauge hn) (i : Fin 3)

def start := Linear.gradient (Linear.primitive hn (Y hn r x a))

def drift := Linear.gradient (based hn g)

def motion (t : ℝ) := Y hn r x (path hn r a b (c/N) t) - start hn r x a - t • drift hn g

def tangent (t : ℝ) := Y hn r x (velocity hn r a b (c/N) t) - drift hn g

def accel (t : ℝ) := Y hn r x (modes hn r (c/N) (path hn r a b (c/N) t))

theorem motion_zero : motion hn r x c a b g 0 = Linear.treeMap hn (Y hn r x a) := by
  rw [motion,path_zero,zero_smul,sub_zero]
  rfl

theorem motion_one :
    motion hn r x c a b g 1 = Y hn r x b - start hn r x a - drift hn g := by
  rw [motion,path_one,one_smul]

theorem motion_periodic (t : ℝ) : Periodic N (motion hn r x c a b g t) := by
  intro v d
  simp only [motion,start,drift,Pi.sub_apply,Pi.smul_apply,Y_periodic hn r x _ v d,
    Linear.periodic_gradient (Linear.primitive_periodic hn _) v d,
    Linear.periodic_gradient (based_periodic hn g) v d]

theorem tangent_skew (t : ℝ) : Angular (tangent hn r x c a b g t) := by
  intro v d
  simp [tangent,drift,Linear.gradient,based_skew,Y_skew hn r x _ v d]

theorem motion_curl (t : ℝ) :
    curl (motion hn r x c a b g t) = curl (Y hn r x (path hn r a b (c/N) t)) := by
  funext v
  simp only [motion,start,drift,curl,fwd,component,Linear.gradient,Pi.sub_apply,Pi.smul_apply,
    smul_sub,move_swap v Axis.x Axis.y 1 1]
  abel

theorem motion_eq (t : ℝ) : accel hn r x c a b t = c^2 • force (motion hn r x c a b g t) := by
  rw [accel,Y_acceleration]
  have e := motion_curl hn r x c a b g t
  funext v d
  cases d <;> simp only [Pi.smul_apply,force,LinearMap.coe_mk,AddHom.coe_mk,e]

theorem tangent_mass (t : ℝ) :
    totalMass N (tangent hn r x c a b g t) = totalMass N (drift hn g) +
      totalMass N (Y hn r x (velocity hn r a b (c/N) t)) := by
  have e : -drift hn g = Linear.gradient (-based hn g) := by
    funext v d
    simp [drift,Linear.gradient,sub_eq_add_neg,add_comm]
  have h : Periodic N (-based hn g) := by
    intro v d
    simp [based_periodic hn g v d]
  rw [tangent,sub_eq_neg_add,e,Linear.mass_gradient_add (Y_orthogonal hn r _ _) h,← e,
    ← sample_norm,← sample_norm N (drift hn g)]
  have neg : sampleSpace N (-drift hn g) = -sampleSpace N (drift hn g) := rfl
  rw [neg,norm_neg]

end KSVacuum.Weak.Gaussian.Micro
