import KSVacuum.RectFlatVariation
import KSVacuum.HopfCoordinates

/-!
# Real colour coordinates of the tangent field and the exact factor of four
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas Folding
variable {k n m l r N M T : ℕ}
variable {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (x : Vert N M T) (i j : Fin 3)

theorem Tangent.skew (h : Tangent U A) (e : Edge N M T) :
    A e + star (A e) = 0 := by
  have p := (h.rate e).mul (conjugation.hasFDerivAt.comp_hasDerivAt 0 (h.rate e))
  have w : ((fun t => reprQ (U t e)) *
      (conjugation ∘ (fun t => reprQ (U t e)))) = fun _ => 1 := by
    funext t
    change reprQ (U t e) * reprQ (U t e)⁻¹ = _
    rw [← map_mul,mul_inv_cancel,map_one]
  rw [w] at p
  have b := p.unique (hasDerivAt_const _ _)
  simpa [h.at_zero,conjugation] using b

theorem Tangent.real_zero (h : Tangent U A) (e : Edge N M T) : (A e).re = 0 := by
  have p := congrArg (fun q : ℍ => q.re) (h.skew e)
  simp at p
  linarith

def colour (q : ℍ) (i : Fin 3) : ℝ := 2 * ![q.imI,q.imJ,q.imK] i

theorem colour_add (p q : ℍ) : colour (p+q) i = colour p i + colour q i := by
  fin_cases i <;> simp [colour] <;> ring

theorem colour_sub (p q : ℍ) : colour (p-q) i = colour p i - colour q i := by
  fin_cases i <;> simp [colour] <;> ring

theorem colour_sq (q : ℍ) (e : q.re = 0) :
    ∑ i, (colour q i)^2 = 4 * ‖q‖^2 := by
  rw [Quadrature.Hopf.norm_components,e]
  simp [Fin.sum_univ_succ,colour]
  ring

theorem Tangent.colours (h : Tangent U A) :
    ∑ a, (colour (curl x i j A) a)^2 = 4 * ‖curl x i j A‖^2 := by
  apply colour_sq
  simp [curl,h.real_zero]

end KSVacuum.Haar.Forest.Rect.Linearized
