import KSVacuum.EllipticCoverSums

/-!
# Comparing a fixed finite set on the cover with its injective reduction
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open Fin.CommRing
variable {B c α R : ℝ} {z x y t : ℤ} {a i₀ : Fin 3} {σ : ℕ → ℕ}

abbrev Place := Fin 3 × ℤ × ℤ

def project (N : ℕ) (v : Place) : Link N := (v.1,v.2.1,v.2.2)

theorem eventually_unique {f : ℕ → ℕ} [∀ d, NeZero (f d)]
    (h : ∀ z : ℤ, ∀ᶠ d in atTop, 2*z.natAbs ≤ f d) (S : Finset Place) :
    ∀ᶠ d : ℕ in atTop, Set.InjOn (project (f d)) S := by
  change ∀ᶠ d : ℕ in atTop, ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S →
    project (f d) x = project (f d) y → x = y
  apply (eventually_all_finite S.finite_toSet).mpr
  intro x _
  apply (eventually_all_finite S.finite_toSet).mpr
  intro y _
  filter_upwards [h (x.2.1-y.2.1),h (x.2.2-y.2.2)] with d a b e
  simp only [project,Prod.mk.injEq] at e
  have z := (mod_zero a).mp (by rw [Int.cast_sub,sub_eq_zero]; exact e.2.1)
  have w := (mod_zero b).mp (by rw [Int.cast_sub,sub_eq_zero]; exact e.2.2)
  exact Prod.ext e.1 (Prod.ext (sub_eq_zero.mp z) (sub_eq_zero.mp w))

theorem eventual_radius {f : ℕ → ℕ} [∀ d, NeZero (f d)]
    (h : ∀ z : ℤ, ∀ᶠ d in atTop, 2*z.natAbs ≤ f d) (S : Finset Place) :
    ∀ᶠ d : ℕ in atTop, ∀ z ∈ S,
      (PlaneGrid (f d)).d (0,0) (project (f d) z).2 = radius z.2.1 z.2.2 := by
  apply (eventually_all_finite S.finite_toSet).mpr
  intro z _
  filter_upwards [h z.2.1,h z.2.2] with d a b
  exact plane_distance a b

theorem scale_norm {I : Type} [Fintype I] (ω : I → ℝ) (X : EuclideanSpace ℂ I) (i : I) :
    ‖scaleMap ω X i‖ = exp (ω i) * ‖X i‖ := by
  change ‖(exp (ω i):ℂ) * X i‖ = _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]

theorem window_sum [NeZero N] (S : Finset Place) (ω : Link N → ℝ)
    (X : Fields N) (u : Place → ℝ) (inj : Set.InjOn (project N) S)
    (w : ∀ i ∈ S, u i ≤ ω (project N i)) :
    ∑ i ∈ S, (exp (u i) * ‖X (project N i)‖)^2 ≤ ‖scaleMap ω X‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (S.image (project N)))
    (fun _ _ _ => sq_nonneg _))
  rw [sum_image inj]
  refine sum_le_sum fun i h => ?_
  rw [scale_norm]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (w i h)) (norm_nonneg _)) _

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
