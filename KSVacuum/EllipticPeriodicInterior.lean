import KSVacuum.EllipticPeriodicColumn

/-!
# Rectangular forms of the electric pointwise and magnetic local square estimates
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

def Interior (k : ℕ) (c β C : ℝ) (X : VectorField (Rect T N M) 2) :=
  let S := history k c (liftSquare h q X)
  ∀ (d : Fin T) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 → ∀ z : Site L,
    let E := exp (-β * cyclic k (clock d,projection h q z))
    (∀ i, i ≠ 2 → (k:ℝ) * ‖slabVelocity k c t i (S d) (S (d-1)) z‖ ≤ C*E) ∧
    (∀ R, 1 ≤ (k:ℝ)*R → R ≤ 1 →
      window (box k R z) (Elliptic.magnetic k c t (S d) (S (d-1))) ≤ C * R * loss R * E)

def imageCost (B α : ℝ) := squareCost B α * budget (α/2)

theorem imageCost_nonneg (p : 0 < B) (α : ℝ) : 0 ≤ imageCost B α :=
  mul_nonneg (squareCost_nonneg p _) (budget_nonneg _)

theorem interior {U₀ : Coeff} (p : Energy.Source k c B α U₀)
    (hk : 0 < k) (hN : k ≤ N) (hM : k ≤ M) (hc : 0 < c) (e : scale c ≤ B) (r : Rate B α) :
    Interior h q k c (α/2/2) (imageCost B α) (periodicField T N M p.abs) := by
  intro d t ht z
  have w := hN.trans (Nat.le_of_dvd (NeZero.pos L) h)
  have a := source_column p hk w hc e r d ht
  have v := image_weight h q hk hN hM (half_pos r.pos) d z
  have b := squareCost_nonneg r.positive α
  dsimp only [imageCost]
  constructor
  · intro i hi
    rw [square_speed h q p.abs k c t d hi,gather_at]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)) ?_
    rw [mul_sum]
    refine (sum_le_sum (fun y _ => (a (z+y)).1 i hi)).trans ?_
    rw [← mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left v b
  intro R p₁ p₂
  rw [square_mag h q p.abs k c t d]
  refine (gather_norm _ _ _ _ _).trans ((sum_le_sum (fun y _ => (a (z+y)).2 R p₁ p₂)).trans ?_)
  have dR : 0 < R := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one p₁) (Nat.cast_nonneg _)
  have dL := loss_pos p₁ p₂
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left v
    (show 0 ≤ squareCost B α * R * loss R by positivity)).trans_eq (by ring)

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
