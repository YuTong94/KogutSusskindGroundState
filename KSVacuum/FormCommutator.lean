import KSVacuum.Symbol

/-!
# Double commutator on the form domain of equation (1)

The argument uses only one derivative of the multiplier and one
derivative of each state. No second derivative of a state is used.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector}
open Scalar


namespace Scalar

theorem commutes_potential (f : Scalar N) (x u : ℝ) (v : Hilbert N) :
    action f (multiplier hn hm x u v) = multiplier hn hm x u (action f v) := by
  rw [multiplier_apply,multiplier_apply,map_smul,map_add,map_smul,magneticOp,pinOp,
    commute_mult,commute_mult]

theorem two_products (f d : Scalar N) (a b v w : Hilbert N) :
    2 * ⟪action f a + action d v, action f b + action d w⟫_ℂ =
      ⟪action f (action f a + action d v) + action d (action f v), b⟫_ℂ +
      ⟪a,action f (action f b + action d w) + action d (action f w)⟫_ℂ +
      2 * ⟪v,action (d^2) w⟫_ℂ := by
  simp only [sq,action_mul,map_add,inner_add_left,inner_add_right,Scalar.symm,
    commute d f]
  ring

theorem action_sum {ι : Type*} [Fintype ι] (g : ι → Scalar N) (v : Hilbert N) :
    action (∑ i, g i) v = ∑ i, action (g i) v := by
  change bilinear N (∑ i, g i) v = _
  rw [map_sum,sum_apply]
  rfl

end Scalar

namespace Symbol
variable (s : Symbol hn) (v w : States hn j)

def gradient : Scalar N := ∑ i, s.d i ^ 2

theorem double_electric :
    2 * electric (s.apply v) (s.apply w) =
      electric (s.apply (s.apply v)) w + electric v (s.apply (s.apply w)) +
      2 * ⟪v.val,action s.gradient w.val⟫_ℂ := by
  simp only [electric,gradient,action_sum,inner_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    rule]
  exact Finset.sum_congr rfl fun i _ => two_products s.f (s.d i) _ _ _ _

theorem double_form (hm : 1 < m) (x u : ℝ) :
    2 * pair hm x u (s.apply v) (s.apply w) =
      pair hm x u (s.apply (s.apply v)) w + pair hm x u v (s.apply (s.apply w)) +
      (x:ℂ) * ⟪v.val,action s.gradient w.val⟫_ℂ := by
  have k := s.double_electric v w
  simp only [pair,show ∀ z : States hn j, (s.apply z).val = action s.f z.val from fun _ => rfl,
    Scalar.symm,commutes_potential]
  linear_combination (x:ℂ)/2 * k

theorem gradient_nonneg (U : Config N) : 0 ≤ s.gradient U := by
  simp only [gradient,sum_apply,pow_apply]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end Symbol
end KSVacuum.Physical
