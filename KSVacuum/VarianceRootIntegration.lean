import KSVacuum.VarianceRootCalculus
import KSVacuum.LocalJetIntegration

/-!
# Operator bounds for all derivatives of a parameter integral
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {E F H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : E} {n r : ℕ}
  {u v : E → F} {p : E → H} {f g : E → ℝ}
  {K L M : ℕ → ℝ} {A B C D : ℝ}

def IntegrableFamily (S : Set E) (u : E → ℝ → F) :=
  ∀ y ∈ S, ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ ∞ u.uncurry (y,t)

namespace IntegrableFamily
variable {S : Set E} {u : E → ℝ → F} (a : IntegrableFamily S u)
  (s : IsOpen S) (e : z ∈ S)
include a

theorem joint_on : ContDiffOn ℝ ∞ u.uncurry (S ×ˢ Set.uIcc (0:ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  rintro ⟨y,t⟩ ⟨hy,ht⟩
  exact (a y hy t ht).contDiffWithinAt

theorem next : IntegrableFamily S (fun y t => fderiv ℝ (fun w => u w t) y) := by
  intro y hy t ht
  apply ContDiffAt.fderiv (f := fun (p : E × ℝ) w => u w p.2)
    (g := Prod.fst) (n := ∞) _ contDiffAt_fst (by simp)
  exact (a y hy t ht).comp (f := fun p : (E × ℝ) × E => (p.2,p.1.2)) ((y,t),y) (by fun_prop)

include s e

theorem smooth : ContDiffAt ℝ ∞ (fun y => ∫ t in (0:ℝ)..1, u y t) z :=
  (a.joint_on.parametric_intervalIntegral (μ := volume) s).contDiffAt (s.mem_nhds e)

theorem bound (n : ℕ)
    (v : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ n (fun y => u y t) z‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun y => ∫ t in (0:ℝ)..1, u y t) z‖ ≤ C := by
  induction n generalizing F with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have d (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) : ‖u z t‖ ≤ C := by
      rw [Set.uIoc_of_le zero_le_one] at ht
      simpa only [norm_iteratedFDeriv_zero] using v t (Set.Ioc_subset_Icc_self ht)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const d
  | succ n ih =>
    have d : fderiv ℝ (fun y => ∫ t in (0:ℝ)..1, u y t) =ᶠ[𝓝 z]
        fun y => ∫ t in (0:ℝ)..1, fderiv ℝ (fun w => u w t) y := by
      filter_upwards [s.mem_nhds e] with y hy
      exact (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
        (s.mem_nhds hy) (a.joint_on.of_le (by simp))).fderiv
    rw [← norm_iteratedFDeriv_fderiv,(d.iteratedFDeriv ℝ n).eq_of_nhds]
    exact ih a.next (fun t ht => by rw [norm_iteratedFDeriv_fderiv]; exact v t ht)

theorem costed (v : ∀ t ∈ Set.Icc (0:ℝ) 1, Costed K z (fun y => u y t)) :
    Costed K z (fun y => ∫ t in (0:ℝ)..1, u y t) :=
  ⟨a.smooth s e,fun n => a.bound s e n (fun t ht => (v t ht).bound n)⟩

end IntegrableFamily

end KSVacuum.Perturbed.Variance.Roots
