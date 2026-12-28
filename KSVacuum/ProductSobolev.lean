import KSVacuum.ProductStencil

/-!
# First-order Sobolev control under a tensor lift

There is no mixed second derivative in the output norm.
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

variable {M : ℕ} [NeZero m] [NeZero N] [NeZero b] [NeZero M]
    {P : (ZMod m → ℝ) →ₗ[ℝ] (ZMod N → ℝ)}
    {Q : (ZMod b → ℝ) →ₗ[ℝ] (ZMod M → ℝ)} {C : ℝ}

def sqCost (k : ℕ) (v w : ℝ) := v^2 + (k*(w-v))^2
def squareCost (k : ℕ) (u : ZMod N → ZMod M → ℝ) (i : ZMod N) (j : ZMod M) :=
  sqCost k (u i j) (u (i+1) j) + (k*(u i (j+1)-u i j))^2

def Stable (P : (ZMod m → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (k : ℕ) (C : ℝ) : Prop :=
  ∀ u, ∑ i, sqCost k (P u i) (P u (i+1)) ≤ C * ∑ j, u j^2

namespace Stable
variable (a : Stable P k C) (d : Stable Q k C)
include a

theorem value (u : ZMod m → ℝ) :
    ∑ i, P u i ^ 2 ≤ C * ∑ j, u j^2 := by
  exact le_trans (sum_le_sum fun _ _ => le_add_of_nonneg_right (sq_nonneg _)) (a u)

omit [NeZero b] [NeZero M] in
theorem difference (v w : ZMod m → ℝ) :
    ∑ i, (k*(P w i-P v i))^2 ≤ C * ∑ j, (k*(w j-v j))^2 := by
  simpa only [map_smul,map_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] using
    a.value ((k:ℝ) • (w-v))

omit [NeZero b] [NeZero M] in
theorem slice (u : ZMod m → ZMod b → ℝ) (j : ZMod M) :
    ∑ i, squareCost k (tensor P Q u) i j ≤
      C * ∑ x, sqCost k (Q (u x) j) (Q (u x) (j+1)) := by
  unfold squareCost
  rw [sum_add_distrib]
  conv_rhs => unfold sqCost; rw [sum_add_distrib,mul_add]
  exact add_le_add (a (fun x => Q (u x) j))
    (a.difference (fun x => Q (u x) j) (fun x => Q (u x) (j+1)))

include d in
theorem product (hC : 0 ≤ C) (u : ZMod m → ZMod b → ℝ) :
    ∑ i, ∑ j, squareCost k (tensor P Q u) i j ≤ C^2 * ∑ x, ∑ y, u x y^2 := by
  rw [sum_comm]
  apply le_trans (sum_le_sum fun j _ => a.slice u j)
  rw [← mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [mul_sum]
  exact sum_le_sum fun x _ => d (u x)

end Stable
end KSVacuum.Uneven
