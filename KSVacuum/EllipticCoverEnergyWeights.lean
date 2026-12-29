import KSVacuum.EllipticCoverEnergySquare

/-!
# Weighted square sums on the entire rectangle, uniformly in every period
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

theorem all_images (u : 0 < α) (hk : 0 < k) (h : k ≤ N) (q : k ≤ M)
    (X : Signal Lattice 1) (b : Summable (siteDensity k α X)) :
    (∑ v : Rect T N M, cellDensity k α (fold (quotient T N M) X) v) ≤
      budget α * ∑' w, siteDensity k α X w := by
  refine le_trans (sum_le_sum (fun v _ => image_density u hk h q X b v)) ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (budget_nonneg α)
  let R := Function.uncurry (translated (T := T) (N := N) (M := M))
  have hi : Function.Injective R := translated_inj
  have s : Summable (fun v => siteDensity k α X (R v)) := b.comp_injective hi
  have r := s.tsum_le_tsum_of_inj R hi (fun w _ => by unfold siteDensity; positivity)
    (fun v => le_rfl) b
  rw [s.tsum_prod,tsum_fintype] at r
  exact r

theorem axis_density (w : Summable U) (a : Fin 3) (b : Summable (density k α U)) :
    Summable (siteDensity k α (pack w a)) ∧
      (∑' z, siteDensity k α (pack w a) z) ≤ ∑' z, density k α U z := by
  have s := b.comp_injective (extract_injective a)
  exact ⟨s,s.tsum_le_tsum_of_inj _ (extract_injective a)
    (fun _ _ => by unfold density; positivity) (fun _ => le_rfl) b⟩

def fieldMass (k : ℕ) (α : ℝ) (Y : VectorField (Rect T N M) 2) :=
  ∑ a, ∑ v, cellDensity k α (Y a) v

theorem rectangle_bound (u : 0 < α) (hk : 0 < k) (h : k ≤ N) (q : k ≤ M)
    (w : Summable U) (b : Summable (density k α U)) :
    fieldMass k α (periodicField T N M w) ≤
      3 * (budget α * ∑' z, density k α U z) := by
  let C := budget α * ∑' z, density k α U z
  have r : (∑ _ : Fin 3, C) = 3 * C := by simp
  refine (sum_le_sum (fun a _ => ?_)).trans_eq r
  have d := axis_density w a b
  exact (all_images u hk h q (pack w a) d.1).trans
    (mul_le_mul_of_nonneg_left d.2 (budget_nonneg _))

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
