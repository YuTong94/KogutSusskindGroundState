import KSVacuum.EllipticPeriodicLift

/-!
# A uniform bound at every time inside the periodized slab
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
variable {X Y : VectorField (Rect T N N) 2}
variable {U₀ : Coeff}

def squareCost (B α : ℝ) := cost B (originCost B α)

theorem squareCost_nonneg (p : 0 < B) (α : ℝ) : 0 ≤ squareCost B α :=
  cost_nonneg p (origin_nonneg _ _)

theorem source_column (p : Energy.Source k c B α U₀) (hk : 0 < k)
    (w : k ≤ N) (hc : 0 < c) (e : scale c ≤ B) (r : Rate B α)
    (d : Fin T) (ht : t ∈ Set.Icc (0:ℝ) 1) (z : Site N) :
    let S := history k c (periodicField T N N p.abs)
    let A := squareCost B α
    let E := exp (-(α/2 * separation k (0,0) z d))
    (∀ i, i ≠ 2 → (k:ℝ) * ‖slabVelocity k c t i (S d) (S (d-1)) z‖ ≤ A * E) ∧
    (∀ R, 1 ≤ (k:ℝ)*R → R ≤ 1 →
      window (box k R z) (Elliptic.magnetic k c t (S d) (S (d-1))) ≤ A * R * loss R * E) := by
  have q := r.smaller (half_pos r.pos) (half_le_self r.pos.le)
  have b := estimates hk w hc e q (origin_nonneg B α) (controls p r.pos hk w hc)
    (stationary _ k hc) d ht
  dsimp only [squareCost]
  constructor
  · intro i hi
    have l := b.2 i hi z
    rw [le_div_iff₀ (by positivity : 0 < (k:ℝ))] at l
    apply expose
    exact le_trans (le_of_eq (by ring)) l
  intro R h u
  have l := b.1 h u z
  rw [cut_norm] at l
  exact expose _ _ _ _ (l.trans_eq (by ring))

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
