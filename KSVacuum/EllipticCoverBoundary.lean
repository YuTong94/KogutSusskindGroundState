import KSVacuum.EllipticCoverForce

/-!
# Joint statement of the two equations and the boundary estimates at one rate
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

def density (k : ℕ) (α : ℝ) (U : Coeff) (v : Index) :=
  exp (2*α * length k v) * ‖U v‖^2

theorem density_le (u : 2*α ≤ jointExponent B) (hp : 0 < α) (U : Coeff) (k : ℕ)
    (v : Index) : density k α U v ≤ weighted B (spatialExponent B/k) U v := by
  have a := u.trans (min_le_left _ _ : jointExponent B ≤ spatialExponent B)
  have h := u.trans (min_le_right _ _ : jointExponent B ≤ timeRate B)
  rw [density,weighted,squared,mul_pow,← mul_assoc,← exp_natCast_mul,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [exp_le_exp,length,mul_add,add_comm]
  apply add_le_add (mul_le_mul_of_nonneg_right h (by positivity))
  have r : 0 ≤ radius v.2.2.1 v.2.2.2 := Nat.cast_nonneg _
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right
    (by linarith : 2*α ≤ 2*spatialExponent B)
    (div_nonneg r (Nat.cast_nonneg k))) ?_
  exact le_of_eq (by ring)

/-- Uniform in both words, the retained pitch, and the position and direction of the pulse. -/
theorem boundary (p : 0 < B) :
    ∃ α, 0 < α ∧ ∀ {n b : ℕ} [NeZero b] (s r : Pattern n) (hb : 0 < b) {c : ℝ}
      (hc : 0 < c) (e : scale c ≤ B) (a : Fin 3) (x y : ℤ),
      let g := (center s x).axis hb
      let f := (center r y).axis hb
      ∃ D, Limit (center s x) (center r y) hb hc e a D ∧
        read g f (potential D) = unitAt a ∧
        elastic (b*n) c (potential D) = -pull g f (multiplier D) ∧
        Summable (density (b*n) α (potential D)) ∧
        (∑' v, density (b*n) α (potential D) v) ≤ totalBound B ∧
        ∀ v, ((b*n:ℕ):ℝ) * ‖elastic (b*n) c (potential D) v‖ ≤
          boundaryCost B * exp (-α * length (b*n) v) := by
  obtain ⟨α,u,l⟩ := rate_exists p (half_pos (joint_positive p))
  refine ⟨α,u.pos,?_⟩
  intro n b _ s r hb c hc e a x y
  obtain ⟨D,w⟩ := centered_limit s r hb hc e a x y
  have t := density_le (by linarith : 2*α ≤ jointExponent B) u.pos (potential D) (b*n)
  have d := Summable.of_nonneg_of_le (fun v => by unfold density; positivity) t w.fieldBound.summable
  exact ⟨D,w,w.constraint,w.stationary,d,(d.tsum_le_tsum t w.fieldBound.summable).trans
    w.fieldBound.bound,w.force (centered s x) (centered r y) u (by linarith [u.pos])⟩

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
