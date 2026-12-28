import KSVacuum.StencilBound

/-!
# Inversion on a cycle, also for periods one and two
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

namespace Stencil
variable (p : Stencil) [NeZero m]

theorem injective : Function.Injective (p.op m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  have a := p.bound u
  rw [h] at a
  simp only [Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,
    mul_zero] at a
  funext j
  have b := (single_le_sum (f := fun i => u i^2) (fun i _ => sq_nonneg (u i)) (mem_univ j)).trans a
  exact sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _))

def inverse (m : ℕ) [NeZero m] : (ZMod m → ℝ) →ₗ[ℝ] (ZMod m → ℝ) :=
  (LinearEquiv.ofBijective (p.op m)
    ⟨p.injective,LinearMap.surjective_of_injective p.injective⟩).symm.toLinearMap

theorem solve (u : ZMod m → ℝ) : p.op m (p.inverse m u) = u :=
  (LinearEquiv.ofBijective (p.op m)
    ⟨p.injective,LinearMap.surjective_of_injective p.injective⟩).apply_symm_apply u

theorem inverse_bound (u : ZMod m → ℝ) :
    ∑ j, (p.inverse m u j)^2 ≤ 25 * ∑ j, u j ^2 := by
  simpa only [p.solve] using p.bound (p.inverse m u)

end Stencil
end KSVacuum.Uneven
