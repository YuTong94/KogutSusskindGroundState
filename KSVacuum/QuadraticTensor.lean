import KSVacuum.RegularAxis
import KSVacuum.UniformLift

/-!
# Uniform upper bounds for the scalar and vector averages with scaled counting measure
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


variable [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p : f.Regular m N)

variable {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    {L : (I → ℝ) →ₗ[ℝ] (A → ℝ)} {R : (J → ℝ) →ₗ[ℝ] (B → ℝ)} {c d : ℝ}

def BoundedSq (L : (I → ℝ) →ₗ[ℝ] (A → ℝ)) (c : ℝ) : Prop :=
  ∀ u, ∑ i, L u i ^ 2 ≤ c * ∑ j, u j ^ 2

theorem BoundedSq.product (l : BoundedSq L c) (r : BoundedSq R d) (hc : 0 ≤ c)
    (u : I → J → ℝ) :
    ∑ a, ∑ b, tensor L R u a b ^ 2 ≤ c*d * ∑ i, ∑ j, u i j ^ 2 := by
  rw [sum_comm]
  refine le_trans (sum_le_sum fun b _ => l (fun i => R (u i) b)) ?_
  rw [← mul_sum, sum_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [mul_sum]; exact sum_le_sum fun i _ => r (u i)) hc

include h in
theorem read_sq (e : Bool) : BoundedSq (g.read e N m) (3 * (k:ℝ)⁻¹) := by
  have := g.large
  intro u
  rw [mul_comm 3, mul_assoc, le_inv_mul_iff₀ (by positivity)]
  exact h.upper e u

include h p

theorem upper_plane (a b : Bool) (u : Plane N) :
    mass (average g f a b N m u) ≤ 9 * ((k:ℝ)⁻¹)^2 * mass u := by
  have v := (read_sq h a).product (read_sq p b) (by positivity) u
  exact v.trans_eq (by unfold mass; ring)

theorem upper_complex (a b : Bool) (u : CPlane N) :
    weight (complexify (average g f a b N m) u) ≤ 9 * ((k:ℝ)⁻¹)^2 * weight u := by
  rw [weight_split,weight_split u,mul_add,re_complexify,im_complexify]
  exact add_le_add (upper_plane h p a b _) (upper_plane h p a b _)

theorem upper_channels (u : Channels N) :
    ∑ i, weight (readout g f N m u i) ≤ 9 * ((k:ℝ)⁻¹)^2 * ∑ i, weight (u i) := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => upper_complex h p (decide (i = 0)) (decide (i = 1)) (u i)

end KSVacuum.Uneven
