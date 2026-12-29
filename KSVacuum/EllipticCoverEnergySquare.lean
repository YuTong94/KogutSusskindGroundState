import KSVacuum.EllipticCoverEnergyImages

/-!
# Cauchy estimates for the field with the summation over translates inside the norm
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {T M l : ℕ} {c B : ℝ} {g f : AxisMap k}
variable {α : ℝ} {U : Coeff} {a : Fin 3}
  [NeZero T] [NeZero N] [NeZero M]

def siteDensity (k : ℕ) (α : ℝ) (X : Signal Lattice 1) (w : Lattice) :=
  exp (2*α * distance k w) * ‖X w‖^2

def cellDensity (k : ℕ) (α : ℝ) (Y : Signal (Rect T N M) 2) (v : Rect T N M) :=
  exp (α * cyclic k v) * ‖Y v‖^2

theorem finite_images (u : 0 < α) (hk : 0 < k) (h : k ≤ N) (q : k ≤ M)
    (X : Signal Lattice 1) (v : Rect T N M) (S : Finset Lattice) :
    exp (α * cyclic k v) * ‖∑ d ∈ S, X (translated v d)‖^2 ≤
      (∑ d ∈ S, packet α d) * ∑ d ∈ S, siteDensity k α X (translated v d) := by
  let f := fun d => exp (-(α/8) * distance 1 d)
  let g := fun d => exp (α * distance k (translated v d)) * ‖X (translated v d)‖
  have f₂ (d) : f d ^ 2 = packet α d := by
    unfold f
    rw [packet,← exp_natCast_mul]
    push_cast
    congr 1
    ring
  have g₂ (d) : g d ^ 2 = siteDensity k α X (translated v d) := by
    unfold g
    rw [siteDensity,mul_pow,← exp_natCast_mul]
    push_cast
    ring_nf
  have r := sum_mul_sq_le_sq_mul_sq S f g
  simp only [f₂,g₂] at r
  refine le_trans ?_ r
  rw [show exp (α * cyclic k v) = exp (α/2 * cyclic k v)^2 by
    rw [← exp_natCast_mul]; push_cast; congr 1; ring,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (exp_pos _).le) ?_
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  unfold f g
  rw [← mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [exp_le_exp]
  have r₀ : 0 ≤ distance 1 d := by unfold distance radius; positivity
  nlinarith [mul_le_mul_of_nonneg_left (closest k v d) u.le,
    mul_le_mul_of_nonneg_left (grows hk h q v d) u.le]

theorem image_density (u : 0 < α) (hk : 0 < k) (h : k ≤ N) (q : k ≤ M)
    (X : Signal Lattice 1) (b : Summable (siteDensity k α X)) (v : Rect T N M) :
    cellDensity k α (fold (quotient T N M) X) v ≤
      budget α * ∑' d, siteDensity k α X (translated v d) := by
  have s := fiber (T := T) (N := N) (M := M) X (representative v)
  rw [representative_eq] at s
  have t : Summable (fun d => siteDensity k α X (translated v d)) :=
    b.comp_injective (stride_inj (representative v))
  apply le_of_tendsto_of_tendsto
    ((s.norm.pow 2).const_mul (exp (α * cyclic k v))) (Tendsto.mul (packet_sum u) t.hasSum)
  exact Eventually.of_forall (finite_images u hk h q X v)

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
