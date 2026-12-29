import KSVacuum.EllipticPeriodicFilter

/-!
# Spatial and temporal face bounds with constants independent of both periods
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {r o : ℕ} [NeZero o] {D : Nodes L →ₗ[ℂ] Nodes o} {j₀ : Site o} {z : Site L}
  {v : Nodes L}

def spacePrice (B α : ℝ) := 16 * coverCost * imageCost B α
def timePrice (B α : ℝ) := 256 * exp 1 * imageCost B α

theorem spacePrice_nonneg (p : 0 < B) (α : ℝ) : 0 ≤ spacePrice B α :=
  mul_nonneg (mul_nonneg (by norm_num) coverCost_pos.le) (imageCost_nonneg p _)

theorem timePrice_nonneg (p : 0 < B) (α : ℝ) : 0 ≤ timePrice B α :=
  mul_nonneg (by positivity) (imageCost_nonneg p _)

variable {U₀ : Coeff} (p : Energy.Source k c B α U₀)
    (hN : k ≤ N) (hM : k ≤ M) (hc : 0 < c) (e : scale c ≤ B) (r₀ : Rate B α)
    (s : Level k r R) (u : Supported D r z j₀) (d : Fin T) (ht : t ∈ Set.Icc (0:ℝ) 1)
include hN hM hc e r₀ s u ht

theorem space_filter :
    let S := history k c (liftSquare h q (periodicField T N M p.abs))
    ‖(R:ℂ) * D (Elliptic.magnetic k c t (S d) (S (d-1))) j₀‖ ≤
      spacePrice B α * R^2 * loss R * exp (-(α/2/2) * cyclic k (clock d,projection h q z)) := by
  have w := hN.trans (Nat.le_of_dvd (NeZero.pos L) h)
  have a := r₀.smaller (half_pos r₀.pos) (half_le_self r₀.pos.le)
  have b := (estimates s.fine w hc e a (origin_nonneg B α) (controls p r₀.pos s.fine w hc)
    (stationary _ k hc) d ht).1
  have f := squareCost_nonneg r₀.positive α
  have g := loss_pos s.base s.le
  have y := coverCost_pos
  dsimp only
  rw [square_mag h q p.abs k c t d]
  refine (gather_filter h q (D := (R:ℂ) • D) (j₀ := j₀) (z := z)
    s.fine hN hM a.pos d _ (16*coverCost*squareCost B α*R^2*loss R) (by positivity) ?_).trans_eq ?_
  · intro y
    apply expose
    simp only [LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul]
    exact ((support_shift u y).spatial s a b).trans_eq (by unfold squareCost; ring)
  unfold spacePrice imageCost
  ring

theorem time_filter (w : a ≠ 2) :
    let S := history k c (liftSquare h q (periodicField T N M p.abs))
    ‖D (slabVelocity k c t a (S d) (S (d-1))) j₀‖ ≤
      timePrice B α * R * exp (-(α/2/2) * cyclic k (clock d,projection h q z)) := by
  have l := hN.trans (Nat.le_of_dvd (NeZero.pos L) h)
  have v := r₀.smaller (half_pos r₀.pos) (half_le_self r₀.pos.le)
  have b := (estimates s.fine l hc e v (origin_nonneg B α) (controls p r₀.pos s.fine l hc)
    (stationary _ k hc) d ht).2 a w
  have f := squareCost_nonneg r₀.positive α
  have g := s.radius
  dsimp only
  rw [square_speed h q p.abs k c t d w]
  refine (gather_filter h q (z := z) s.fine hN hM v.pos d _
    (256*exp 1*squareCost B α*R) (by positivity) ?_).trans_eq ?_
  · intro y
    apply expose
    exact ((support_shift u y).temporal s v b (mul_nonneg f (exp_pos _).le)).trans_eq
      (by unfold squareCost; ring)
  unfold timePrice imageCost
  ring

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
