import KSVacuum.NodalStencil

/-!
# Oriented line sums and an antiderivative on the cover
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

def primitive (u : ℤ → ℝ) (i : ℤ) :=
  (∑ z ∈ range i.toNat, u z) - ∑ z ∈ range (-i).toNat, u (-(z:ℤ)-1)

theorem delta_primitive (u : ℤ → ℝ) : delta (primitive u) = u := by
  funext i
  rw [delta,primitive,primitive]
  rcases le_or_gt 0 i with h|h
  · rw [show (i+1).toNat = i.toNat+1 by omega,sum_range_succ,
      show (-(i+1)).toNat = (-i).toNat by omega,Int.toNat_of_nonneg h]
    ring
  rw [show i.toNat = (i+1).toNat by omega,show (-i).toNat = (-(i+1)).toNat+1 by omega,
    sum_range_succ,show -((-(i+1)).toNat:ℤ) - 1 = i by omega]
  ring

def segment (u : ℤ → ℝ) (x y : ℤ) :=
  ∑ i ∈ range (y-x).toNat, u (x+i)

theorem telescope (u : ℤ → ℝ) (h : x ≤ y) :
    segment (delta u) x y = u y - u x := by
  have b := sum_range_sub (fun i : ℕ => u (x+i)) (y-x).toNat
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,← add_assoc,
    show x + ((y-x).toNat:ℤ) = y by omega] at b
  exact b

namespace AxisMap
variable (g : AxisMap k)

theorem ordered (j : ℤ) (a : Draw k) : g.pos j a < g.pos (j+1) a := by
  have p := (g.span j).1
  have h := g.large
  have t := g.close j a
  have w := g.close (j+1) a
  linarith [le_abs_self (g.pos j a - g.t j - shift a),
    neg_le_abs (g.pos (j+1) a - g.t (j+1) - shift a)]

def L (u : ℤ → ℝ) (j : ℤ) :=
  avg (fun a => (k:ℝ)⁻¹ * segment u (g.pos j a) (g.pos (j+1) a))

theorem gradient (u : ℤ → ℝ) :
    g.L (fun x => (k:ℝ) * delta u x) = delta (g.M u) := by
  have hk : (k:ℝ) ≠ 0 := by have := g.large; positivity
  funext j
  rw [L,delta,M,M,← avg_sub]
  apply congrArg avg
  funext a
  rw [← telescope _ (g.ordered j a).le,segment,segment,← mul_sum,inv_mul_cancel_left₀ hk]

end AxisMap
end KSVacuum.Uneven
