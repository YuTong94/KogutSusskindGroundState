import KSVacuum.VarianceSymmetryMatrix

/-!
# Hessian conjugation at arbitrary points and under the radial integral
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Hessian.Coordinates
variable {I : Type} [Fintype I] {T : (I → ℝ) →L[ℝ] (I → ℝ)}
open Matrix Hessian
open scoped MatrixOrder
variable {A B : Mat I} {f g : (I → ℝ) → ℝ} {x : I → ℝ}
open Haar.Forest.Rect
open intervalIntegral

theorem frame_hessian (T : (I → ℝ) →L[ℝ] (I → ℝ))
    (e : f =ᶠ[𝓝 x] g ∘ T) (b : ContDiffAt ℝ 2 g (T x)) :
    matrix f x = (frameMatrix T)ᴴ * matrix g (T x) * frameMatrix T := by
  have q (u v : I → ℝ) :
      fderiv ℝ (fderiv ℝ (g ∘ T)) x u v = fderiv ℝ (fderiv ℝ g) (T x) (T u) (T v) := by
    refine (iteratedFDeriv_two_apply (𝕜 := ℝ) (g ∘ T) x ![u,v]).symm.trans ?_
    rw [Jets.compose_right T (n := 2) (by simpa using b),
      ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_two_apply]
    rfl
  rw [matrix_germ e,Matrix.mul_assoc]
  ext i j
  change fderiv ℝ (fderiv ℝ (g ∘ T)) x (axis j) (axis i) = _
  rw [q,← matrix_form]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,frameMatrix,Matrix.of_apply]
  rfl

theorem frame_integral {Q S : ℝ → Mat I} (B : Mat I) (r : Hessian.Regular Q)
    (d : ∀ t ∈ Set.Icc (0:ℝ) 1, S t = Bᴴ * Q t * B) :
    Hessian.integral S = Bᴴ * Hessian.integral Q * B := by
  ext i j
  let u (k l : I) (t : ℝ) := Q t k l * B l j
  have a (k l) : ContinuousOn (u k l) (Set.uIcc 0 1) := (r k l).mul continuousOn_const
  have b (k) : ContinuousOn (fun t => Bᴴ i k * ∑ l, u k l t) (Set.uIcc 0 1) :=
    continuousOn_const.mul (continuousOn_finsetSum _ (fun l _ => a k l))
  change (∫ t in (0:ℝ)..1, S t i j) = _
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ k, Bᴴ i k * ∑ l, u k l t := by
      apply integral_congr
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      dsimp only
      rw [d t ht,Matrix.mul_assoc]
      simp only [Matrix.mul_apply,u]
    _ = _ := by
      rw [integral_finsetSum (fun k _ => (b k).intervalIntegrable),Matrix.mul_assoc,
        Matrix.mul_apply]
      refine sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul,integral_finsetSum (fun l _ => (a k l).intervalIntegrable)]
      simp only [u,intervalIntegral.integral_mul_const,Matrix.mul_apply,Hessian.integral,Matrix.of_apply]

end KSVacuum.Perturbed.Variance
