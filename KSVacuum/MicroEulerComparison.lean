import KSVacuum.MicroEulerEndpoint

/-!
# Coercivity of the action relative to the real Euler branch
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

variable {A B : RealField N M} {p w v : RealPath N M} {z : SpeedField N M}
  {m : ℝ}

def separation (p v : RealPath N M) (t : ℝ) :=
  (1/4:ℝ) * mass (extend v t - extend p t)

theorem separation_cont (p v : RealPath N M) : Continuous (separation p v) :=
  continuous_const.mul (mass_continuous.comp ((extend_cont v).sub (extend_cont p)))

theorem mass_nonneg (w : RealField N M) : 0 ≤ mass w := sum_nonneg fun _ _ => sq_nonneg _

section
variable {C : RealField N M} (b : Competitor A B p (extend w)) (h : Competitor A C v z)
  (x : Rate p w) (y : Rate w (realForce (uniform N M m) p w))
  (m₀ : 0 ≤ m) (m₁ : m ≤ 1/24)
  (l : ∀ t e, |radial (uniform N M m) (p t) (w t) e| ≤ 1/8)
include b h x y m₀ m₁ l

theorem comparison_with_boundary :
    (∫ t in (0:ℝ)..1, charge p w v t) +
      (∫ t in (0:ℝ)..1, separation p v t) ≤ action m v z - action m p (extend w) := by
  let D := charge p w v
  have g := (separation_cont p v).intervalIntegrable (μ := volume) 0 1
  have u := charge_integrable x y h
  have e := h.integrable m
  have f := b.integrable m
  have r : (fun t => D t + separation p v t) ≤ᵐ[volume.restrict (Set.Icc (0:ℝ) 1)]
      (fun t => lagrangian m (extend v t) (z t) -
        lagrangian m (extend p t) (extend w t)) := by
    filter_upwards [x.ae,y.ae,h.rate,ae_restrict_mem measurableSet_Icc] with t dx dy dz ht
    let i : I := ⟨t,ht⟩
    have H := support (b.sphere i) (h.sphere i) m₀ m₁ i (w i) (z t) (l i)
    change charge p w v t + separation p v t ≤ _
    rw [charge_apply dx dy dz]
    have j : extend (realForce (uniform N M m) p w) t = ambient (uniform N M m) (p i) (w i) :=
      by
        change extend _ (i:ℝ) = _
        rw [extend_val]
        exact funext fun e => realForce_apply _ _ _ _ _
    rw [j]
    unfold separation
    change comparison i (extend p i) (extend w i) _ (extend v i) _ +
      1/4 * mass (extend v i - extend p i) ≤ lagrangian m (extend v i) _ -
        lagrangian m (extend p i) (extend w i)
    simp only [extend_val]
    exact (add_le_add (le_add_of_nonneg_right (mass_nonneg (z t-w i))) le_rfl).trans H
  have d := intervalIntegral.integral_mono_ae_restrict zero_le_one (u.add g) (e.sub f) r
  rw [intervalIntegral.integral_add u g,intervalIntegral.integral_sub e f] at d
  exact d

end

variable (b : Competitor A B p (extend w)) (h : Competitor A B v z)
  (x : Rate p w) (y : Rate w (realForce (uniform N M m) p w))
  (m₀ : 0 ≤ m) (m₁ : m ≤ 1/24)
  (l : ∀ t e, |radial (uniform N M m) (p t) (w t) e| ≤ 1/8)
include b h x y m₀ m₁ l

theorem action_comparison :
    (∫ t in (0:ℝ)..1, separation p v t) ≤ action m v z - action m p (extend w) := by
  have d := comparison_with_boundary b h x y m₀ m₁ l
  rw [charge_zero x y h b.first b.last,zero_add] at d
  exact d

end KSVacuum.Physical.MicroEuler
