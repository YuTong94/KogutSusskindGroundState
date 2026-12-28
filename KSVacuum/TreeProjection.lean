import KSVacuum.MovingFrame

/-!
# The linearized tree map as a coisometry followed by B₀
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

open Linear

def raw : Tangent N →ₗ[ℝ] Residual N := (pack N).comp ((treeMap hn).comp (twist hn g))

def project : Tangent N →ₗ[ℝ] Oscillator.Space N := (coordinates hn).symm.toLinearMap.comp (raw hn g)

theorem lift_project (a : Tangent N) :
    B₀ hn (project hn g a) = raw hn g a :=
  (coordinates hn).apply_symm_apply _

theorem same_tree (a : Tangent N) :
    treeMap hn (Oscillator.field hn (project hn g a)) = treeMap hn (twist hn g a) := by
  rw [← recover_tree,lift_project]
  exact unpack_pack hn (periodic_treeMap hn (twist_periodic hn g a))
    (treeMap_angular hn (twist_angular hn g a)) (treeMap_zeroTree hn (twist_angular hn g a))

theorem project_le (a : Tangent N) : ‖project hn g a‖ ≤ ‖a‖ := by
  have e : treeMap hn (twist hn g a - Oscillator.field hn (project hn g a)) = 0 := by
    rw [map_sub,same_tree,sub_self]
  obtain ⟨φ,hφ,d⟩ := (treeMap_eq_zero hn _).mp e
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← Oscillator.field_norm hn,← twist_mass hn g a,sub_eq_iff_eq_add.mp d,
    mass_gradient_add (Oscillator.field_orthogonal hn _) hφ]
  exact le_add_of_nonneg_left (totalMass_nonneg N _)

theorem project_onto (v : Oscillator.Space N) :
    ∃ a, project hn g a = v ∧ ‖a‖ = ‖v‖ := by
  obtain ⟨a,e⟩ := twist_onto hn g (Oscillator.field_periodic hn v) (Oscillator.field_angular hn v)
  refine ⟨a,?_,?_⟩
  · apply (bijective hn).1
    rw [lift_project]
    change pack N (treeMap hn (twist hn g a)) = _
    rw [e]
    rfl
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← twist_mass hn g a,e,Oscillator.field_norm]

def axis (i : Generator N) : Tangent N := EuclideanSpace.single i 1

@[simp] theorem axis_norm (i : Generator N) : ‖axis i‖ = 1 := by simp [axis]

theorem axis_coeff (i : Generator N) : (axis i).ofLp = Pi.single i 1 := rfl

theorem raw_bound (i : Generator N) :
    ‖raw hn g (axis i)‖^2 ≤ 50 * (N:ℝ)^4 := by
  rw [← lift_project]
  apply (forward hn _).2.trans
  apply mul_le_of_le_one_right (by positivity)
  have e := project_le hn g (axis i)
  rw [axis_norm] at e
  exact pow_le_one₀ (norm_nonneg _) e

end KSVacuum.Physical.Slice
