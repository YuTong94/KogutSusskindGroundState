import KSVacuum.ComplexPlane

/-!
# Scaled complex Sobolev estimate for the lift
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

variable [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Repeats m N) (p : f.Repeats m N)


def weight (u : CPlane N) := ∑ i, ∑ j, ‖u i j‖^2
def cost (k : ℕ) (u : CPlane N) :=
  ((k:ℝ)⁻¹)^2 * (weight u + weight (cdx k u) + weight (cdy k u))

theorem weight_split (u : CPlane N) : weight u = mass (realPart u) + mass (imaginary u) := by
  simp only [weight, mass, Complex.sq_norm, Complex.normSq_apply, realPart, imaginary,
    sum_add_distrib]
  simp only [sq]

theorem energy_split (u : CPlane N) : cost k u = energy k (realPart u) + energy k (imaginary u) := by
  simp only [cost, weight_split,re_cdx,im_cdx,re_cdy,im_cdy,mass,energy,dx,dy,diff,squareCost,
    sqCost,sum_add_distrib]
  ring

include h p

theorem complex_inverse (a b : Bool) (u : CPlane m) :
    complexify (average g f a b N m) (complexify (extend g f a b m N) u) = u := by
  apply parts <;> simp only [re_complexify,im_complexify,plane_inverse h p]

theorem complex_bound (a b : Bool) (u : CPlane m) :
    cost k (complexify (extend g f a b m N) u) ≤ 40000000^2 * weight u := by
  rw [energy_split,weight_split,mul_add,re_complexify,im_complexify]
  exact add_le_add (plane_bound h p a b _) (plane_bound h p a b _)

end KSVacuum.Uneven
