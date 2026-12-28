import KSVacuum.EllipticBalance

/-!
# Cancellation of the longitudinal part in the one-sided velocities
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}

theorem Temporal.filter (v : Temporal k c i Q U) (t : ℝ) (A F : ℝ → ℝ)
    (e : ∀ p : ℝ, p^2*F p = t-A p) :
    radial k N A (velocity k i Q U) - (c:ℂ) • longitudinal k F i Q =
    (t:ℂ) • velocity k i Q U - rotate k i N (radial k N F
      (magneticCurl k N U.field - magneticCurl k N Q.field)) := by
  unfold Temporal at v
  apply (freq N).injective
  funext a b
  have g := congrArg (fun u => freq N u a b) v
  have d : (fineWave k a b:ℂ)^2 * (F (fineWave k a b):ℂ) =
      (t:ℂ) - (A (fineWave k a b):ℂ) := by exact_mod_cast e _
  simp only [map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    longitudinal,diff_freq,rotate_at,radial_freq,Complex.ofReal_pow] at g ⊢
  linear_combination freq N (velocity k i Q U) a b * d -
    (F (fineWave k a b):ℂ) * g

theorem Temporal.damped (v : Temporal k c i Q U) :
    radial k N (fun p => damp (c*p)) (velocity k i Q U) -
      (c:ℂ) • longitudinal k (slopeDamp c) i Q =
    velocity k i Q U - rotate k i N (radial k N (slopeDamp c)
      (magneticCurl k N U.field - magneticCurl k N Q.field)) := by
  simpa only [Complex.ofReal_one,one_smul] using
    v.filter 1 (fun p => damp (c*p)) (slopeDamp c) (damp_identity c)

theorem Temporal.bridged (v : Temporal k c i Q U) (t : ℝ) :
    radial k N (fun p => bridge t (c*p)) (velocity k i Q U) -
      (c:ℂ) • longitudinal k (slopeBridge c t) i Q =
    (t:ℂ) • velocity k i Q U - rotate k i N (radial k N (slopeBridge c t)
      (magneticCurl k N U.field - magneticCurl k N Q.field)) :=
  v.filter t (fun p => bridge t (c*p)) (slopeBridge c t) (bridge_all_identity c t)

/-- Electric velocity of the interpolating potential for arbitrary endpoint data. -/
def slabVelocity (k : ℕ) (c t : ℝ) (i : Fin 3) (Q U : Slice N) :=
  velocity k i Q U + rotate k i N
    (radial k N (slopeJet c t) (magneticCurl k N U.field) -
      radial k N (slopeJet c (1-t)) (magneticCurl k N Q.field))

theorem radial_jet_zero (k N : ℕ) [NeZero N] (c : ℝ) :
    radial k N (slopeJet c 0) = -radial k N (slopeDamp c) := by
  apply LinearMap.ext
  intro x
  apply (freq N).injective
  funext a b
  rw [LinearMap.neg_apply,map_neg,Pi.neg_apply,Pi.neg_apply,radial_freq,radial_freq,jet_zero,
    Complex.ofReal_neg,neg_mul]

theorem slab_velocity_zero (k : ℕ) (c : ℝ) (i : Fin 3) (Q U : Slice N) :
    slabVelocity k c 0 i Q U = velocity k i Q U -
      rotate k i N (radial k N (slopeDamp c) (magneticCurl k N U.field) +
        radial k N (slopeCosh c) (magneticCurl k N Q.field)) := by
  rw [slabVelocity,sub_zero,radial_jet_zero,LinearMap.neg_apply,funext (jet_one c)]
  simp only [map_sub,map_neg,map_add]
  abel

theorem slab_velocity_one (k : ℕ) (c : ℝ) (i : Fin 3) (Q U : Slice N) :
    slabVelocity k c 1 i Q U = velocity k i Q U +
      rotate k i N (radial k N (slopeCosh c) (magneticCurl k N U.field) +
        radial k N (slopeDamp c) (magneticCurl k N Q.field)) := by
  rw [slabVelocity,sub_self,radial_jet_zero,LinearMap.neg_apply,funext (jet_one c),sub_neg_eq_add]

end KSVacuum.Uneven.Slab.Elliptic
