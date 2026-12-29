import KSVacuum.EllipticCoverEnergyWeights

/-!
# Uniform rectangular boundary estimates for the minimizing pulse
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

def ForceEstimate (k : ℕ) (c α C : ℝ) (X : VectorField (Rect T N M) 2) :=
  ∀ i v, (k:ℝ) * ‖operator (rectFrame T N M) k c X i v‖ ≤
    C * exp (-α * cyclic k v)

theorem force_estimate (u : 0 < α) (hk : 0 < k) (h : k ≤ N) (q : k ≤ M)
    (hc : 0 < c) (w : Summable U)
    (z : ∀ v, (k:ℝ) * ‖elastic k c U v‖ ≤ boundaryCost B * exp (-α * length k v)) :
    ForceEstimate k c (α/2) (boundaryCost B * budget α) (periodicField T N M w) := by
  intro i v
  unfold rectFrame periodicField
  rw [← descend_operator _ _ _ _ hc]
  apply point_estimate u hk h q _ _ (boundaryCost_nonneg _)
  intro b
  have t := congrFun (flat_operator (pack w) k hc) (extractAt i b)
  change operator axes k c (pack w) i b = elastic k c U (extractAt i b) at t
  rw [t]
  exact z (extractAt i b)

theorem rectangular_boundary (p : 0 < B) :
    ∃ β A C : ℝ, 0 < β ∧
    ∀ {T N M m l n b : ℕ} [NeZero T] [NeZero N] [NeZero M] [NeZero m] [NeZero l] [NeZero b]
      (s r : Pattern n) (hb : 0 < b) {c : ℝ} (_ : 0 < c) (_ : scale c ≤ B)
      (a : Fin 3) (x y : ℤ),
      (∀ i : ℤ, s.p (i+b*m) = s.p i + N) →
      (∀ i : ℤ, r.p (i+b*l) = r.p i + M) →
      ∃ X : VectorField (Rect T N M) 2,
        Minimizes ((center s x).axis hb) ((center r y).axis hb) m l c a X ∧
        fieldMass (b*n) (2*β) X ≤ A ∧ ForceEstimate (b*n) c β C X := by
  obtain ⟨α,u,sol⟩ := Exhaustion.boundary p
  refine ⟨α/2,3*(budget α * totalBound B),boundaryCost B * budget α,half_pos u,?_⟩
  intro T N M m l n b _ _ _ _ _ _ s r hb c hc e a x y h q
  obtain ⟨D,w,readout,operatorEq,d,t,f⟩ := sol s r hb hc e a x y
  have hx := center_period s hb h x
  have hy := center_period r hb q y
  have hp := period_lower hx
  have hq := period_lower hy
  have hk : 0 < b*n := (s.axis hb).large
  refine ⟨periodicField T N M w.fieldSum,
    rectangular_minimum hx hy hc w.fieldSum w.multiplierSum readout operatorEq,?_,
    force_estimate u hk hp hq hc w.fieldSum f⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (rectangle_bound u hk hp hq w.fieldSum d).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t (budget_nonneg α)) (by norm_num))

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
