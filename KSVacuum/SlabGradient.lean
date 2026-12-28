import KSVacuum.SlabApproximation

/-!
# Control of the gradient part by an admissible change of gauge
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

def grad (k : ℕ) (D : ℂ) (N : ℕ) : CPlane N →ₗ[ℂ] Channels N where
  toFun := gradient k D
  map_add' u v := by
    funext a i j
    fin_cases a <;> simp [gradient,cdx,cdy] <;> ring
  map_smul' d u := by
    funext a i j
    fin_cases a <;> simp [gradient,cdx,cdy] <;> ring

theorem gradient_size (k : ℕ) (D : ℂ) (u : CPlane N) :
    volume (gradient k D u) = weight (cdx k u) + weight (cdy k u) + weight (D • u) := by
  rw [volume,Fin.sum_univ_three]
  rfl

theorem scaled_lift_norm (u : Channels m) (k : ℕ) :
    ∑ i, cost k (u i) = ((k:ℝ)⁻¹)^2 * (volume u + variation k u) := by
  simp only [cost,volume,variation,← mul_sum,sum_add_distrib,add_assoc]

def liftCost : ℝ := 40000000^2

theorem liftCost_pos : 0 < liftCost := by unfold liftCost; positivity

include h p'

theorem kernel_poincare (D : ℂ) (u : CPlane N) (a : complexify (average g f false false N m) u = 0) :
    weight u ≤ 7100 * volume (gradient k D u) := by
  rw [gradient_size]
  linarith only [poincare h p' u a,weight_nonneg (D • u)]

theorem extension_size (u : Channels m) :
    volume (extension g f m N u) + variation k (extension g f m N u) ≤
      liftCost * (k:ℝ)^2 * volume u := by
  have t := scaled_bound h.toRepeats p'.toRepeats u
  rw [scaled_lift_norm,inv_pow] at t
  have kp := g.large
  rw [inv_mul_le_iff₀ (by positivity)] at t
  unfold liftCost volume
  exact t.trans_eq (by ring)

theorem read_write (u : Channels N) :
    volume (extension g f m N (readout g f N m u)) ≤ 9*liftCost*volume u := by
  have q := extension_size h p' (readout g f N m u)
  have a : volume (readout g f N m u) ≤ 9 * ((k:ℝ)⁻¹)^2 * volume u := upper_channels h p' u
  have kp := g.large
  have b := mul_le_mul_of_nonneg_left a (show 0 ≤ liftCost * (k:ℝ)^2 by
    exact mul_nonneg liftCost_pos.le (sq_nonneg _))
  rw [show liftCost * (k:ℝ)^2 * (9 * ((k:ℝ)⁻¹)^2 * volume u) =
    9*liftCost*volume u by field_simp] at b
  exact le_trans (le_add_of_nonneg_right (variation_nonneg _)) (q.trans b)

end KSVacuum.Uneven.Slab
