import KSVacuum.MicroEulerDot

/-!
# Joint size and difference bounds for two complex quaternion paths
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {d S R : ℝ} {x y z w : Line}

structure Pair (d : ℝ) (x y : Line) (R : ℝ) : Prop where
  left : ‖x‖ ≤ R
  right : ‖y‖ ≤ R
  change : ‖x-y‖ ≤ R*d

variable (h : Pair d x y R)
include h

theorem Pair.nonneg : 0 ≤ R := (norm_nonneg x).trans h.left

theorem Pair.enlarge (q : 0 ≤ d) (p : R ≤ S) : Pair d x y S :=
  ⟨h.left.trans p,h.right.trans p,h.change.trans (mul_le_mul_of_nonneg_right p q)⟩

theorem Pair.linear (f : Line →L[ℂ] Line) : Pair d (f x) (f y) (‖f‖*R) := by
  have t := norm_nonneg f
  refine ⟨(f.le_opNorm x).trans (mul_le_mul_of_nonneg_left h.left t),
    (f.le_opNorm y).trans (mul_le_mul_of_nonneg_left h.right t),?_⟩
  rw [← map_sub,mul_assoc]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left h.change t)

theorem Pair.smul {c : ℂ} (p : ‖c‖ ≤ S) :
    Pair d (c • x) (c • y) (S * R) := by
  have e := (norm_nonneg c).trans p
  constructor
  · rw [norm_smul]
    exact mul_le_mul p h.left (norm_nonneg _) e
  · rw [norm_smul]
    exact mul_le_mul p h.right (norm_nonneg _) e
  rw [← smul_sub c x y,norm_smul,mul_assoc]
  exact mul_le_mul p h.change (norm_nonneg _) e

variable (g : Pair d z w S)
include g

theorem Pair.add : Pair d (x+z) (y+w) (R+S) := by
  refine ⟨(norm_add_le ..).trans (add_le_add h.left g.left),
    (norm_add_le ..).trans (add_le_add h.right g.right),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le ..).trans (add_le_add h.change g.change)

theorem Pair.sub : Pair d (x-z) (y-w) (R+S) := by
  refine ⟨(norm_sub_le ..).trans (add_le_add h.left g.left),
    (norm_sub_le ..).trans (add_le_add h.right g.right),?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le ..).trans (add_le_add h.change g.change)

theorem Pair.mul : Pair d (x*z) (y*w) (2*R*S) := by
  have e : R*S ≤ 2*R*S := by linarith only [mul_nonneg h.nonneg g.nonneg]
  refine ⟨(norm_mul_le ..).trans ((mul_le_mul h.left g.left (norm_nonneg _) h.nonneg).trans e),
    (norm_mul_le ..).trans ((mul_le_mul h.right g.right (norm_nonneg _) h.nonneg).trans e),?_⟩
  rw [show x*z-y*w = (x-y)*z + y*(z-w) by rw [sub_mul,mul_sub]; abel]
  refine (norm_add_le ..).trans ((add_le_add ((norm_mul_le ..).trans
    (mul_le_mul h.change g.left (norm_nonneg _) ((norm_nonneg _).trans h.change)))
    ((norm_mul_le ..).trans (mul_le_mul h.right g.change (norm_nonneg _) h.nonneg))).trans_eq ?_)
  ring

theorem Pair.dot_bound : Pair d (dot x z) (dot y w)
    (‖centerL‖ * (2*R*(‖flipL‖*S))) := (h.mul (g.linear flipL)).linear centerL

end KSVacuum.Physical.MicroEuler
