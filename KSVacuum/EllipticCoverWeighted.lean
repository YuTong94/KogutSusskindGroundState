import KSVacuum.EllipticCoverBounds

/-!
# Uniform exponentially weighted square summability of the infinite-volume columns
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
variable [NeZero b] (s r : Pattern n) (hb : 0 < b) (hc : 0 < c) (e : scale c ≤ B) (a : Fin 3)
variable {D : Pair} (q : Tendsto σ atTop atTop)
  (h : Tendsto (sequence s r hb hc e a ∘ σ) atTop (𝓝 D))
  (s₀ : s.p 0 = 0) (r₀ : r.p 0 = 0)

def Windows (B α : ℝ) (U : Coeff) :=
  ∀ t S, ∑ i ∈ S, squared α U t i ≤ cost B t

def weighted (B α : ℝ) (U : Coeff) (z : Index) :=
  exp (timeRate B * z.1.natAbs) * squared α U z.1 z.2

def totalBound (B : ℝ) := ∑' t, (jointBound B)^2 * ray (timeRate B) t

theorem window_limit {F : ℕ → Coeff} {U : Coeff}
    (h : ∀ z, Tendsto (fun d => F d z) atTop (𝓝 (U z)))
    (a : ∀ S t, ∀ᶠ d in atTop, ∑ i ∈ S, squared α (F d) t i ≤ cost B t) : Windows B α U := by
  intro t S
  apply le_of_tendsto _ (a S t)
  exact tendsto_finsetSum S (fun i _ =>
    (tendsto_const_nhds.mul (h (t,i)).norm).pow 2)

include q h s₀ r₀ in
theorem fine_windows : Windows B (spatialExponent B / (b*n:ℕ)) (potential D) :=
  window_limit (potential_limit h) (fun S t =>
    q.eventually (eventual_fine_sq s r hb hc e a s₀ r₀ S t))

include q h in
theorem coarse_windows : Windows B (spatialExponent B) (multiplier D) :=
  window_limit (multiplier_limit h) (fun S t =>
    q.eventually (eventual_coarse_sq s r hb hc e a S t))

namespace Windows
variable {U : Coeff} (H : Windows B α U)
include H

theorem at_time (t : ℤ) : Summable (fun i => weighted B α U (t,i)) :=
  (summable_of_sum_le (f := squared α U t) (fun _ => sq_nonneg _) (H t)).mul_left
    (exp (timeRate B * t.natAbs))

theorem at_time_le (t : ℤ) :
    ∑' i, weighted B α U (t,i) ≤ (jointBound B)^2 * ray (timeRate B) t := by
  rw [show (fun i => weighted B α U (t,i)) =
    (fun i => exp (timeRate B * t.natAbs) * squared α U t i) from rfl,tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (H t))
    (exp_pos _).le).trans_eq
  rw [cost,ray,mul_pow,← exp_natCast_mul,← mul_assoc,mul_comm _ ((jointBound B)^2),
    mul_assoc,← exp_add]
  congr 2
  push_cast
  ring

theorem weighted_time : Summable (fun t => ∑' i, weighted B α U (t,i)) :=
  Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => mul_nonneg (exp_pos _).le
    (sq_nonneg _)) H.at_time_le ((ray_sum (timeRate_pos B)).mul_left _)

theorem summable : Summable (weighted B α U) :=
  (summable_prod_of_nonneg (fun _ => mul_nonneg (exp_pos _).le (sq_nonneg _))).mpr
    ⟨H.at_time,H.weighted_time⟩

theorem bound : ∑' z, weighted B α U z ≤ totalBound B := by
  rw [H.summable.tsum_prod,totalBound]
  exact H.weighted_time.tsum_le_tsum H.at_time_le ((ray_sum (timeRate_pos B)).mul_left _)

end Windows

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
