import KSVacuum.EllipticCoverEnergyGeometry

/-!
# Uniform exponential budget for all translates of a cyclic cell
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {T M l : ℕ} {c B : ℝ} {g f : AxisMap k}
variable {α : ℝ} {U : Coeff} {a : Fin 3}
  [NeZero T] [NeZero N] [NeZero M]

def packet (α : ℝ) (d : Lattice) := exp (-(α/4) * distance 1 d)
def budget (α : ℝ) := ∑' d, packet α d

theorem packet_sum (h : 0 < α) : HasSum (packet α) (budget α) := by
  have t : 0 < α/4 := by positivity
  have r := (ray_sum t).mul_of_nonneg (box_sum t)
    (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
  apply Summable.hasSum
  refine r.congr fun x => ?_
  simp only [packet,ray,boxWeight,distance,Nat.cast_one,div_one,← exp_add,exp_eq_exp]
  ring

theorem budget_nonneg (α : ℝ) : 0 ≤ budget α := tsum_nonneg (fun _ => (exp_pos _).le)

theorem packet_le (u : 0 < α) (hk : 0 < k) (h : k ≤ N) (q : k ≤ M)
    (v : Rect T N M) (d : Lattice) :
    exp (-α * distance k (translated v d)) ≤
      exp (-(α/2) * cyclic k v) * packet α d := by
  rw [packet,← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (closest k v d) u.le,
    mul_le_mul_of_nonneg_left (grows hk h q v d) u.le]

theorem image_sum (X : VectorField Lattice 1) (a : Fin 3) (v : Rect T N M) :
    HasSum (fun d => X a (translated v d)) (descend (quotient T N M) X a v) := by
  have r := fiber (T := T) (N := N) (M := M) (X a) (representative v)
  rw [representative_eq] at r
  exact r

theorem point_estimate (u : 0 < α) (hk : 0 < k) (h : k ≤ N) (q : k ≤ M)
    (X : VectorField Lattice 1) (a : Fin 3) {C : ℝ} (n : 0 ≤ C)
    (b : ∀ w, (k:ℝ) * ‖X a w‖ ≤ C * exp (-α * distance k w)) (v : Rect T N M) :
    (k:ℝ) * ‖descend (quotient T N M) X a v‖ ≤
      C * budget α * exp (-(α/2) * cyclic k v) := by
  rw [mul_right_comm C,← Complex.norm_natCast (n := k),← norm_mul]
  apply ((image_sum X a v).mul_left (k:ℂ)).norm_le_of_bounded
    ((packet_sum u).mul_left (C * exp (-(α/2) * cyclic k v)))
  intro d
  rw [norm_mul,Complex.norm_natCast,mul_assoc]
  exact (b _).trans (mul_le_mul_of_nonneg_left (packet_le u hk h q v d) n)

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
