import KSVacuum.EllipticCoverEnergyFlowCancellation

/-!
# The covering cell form is unchanged by two independent polynomially growing gradients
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

namespace Flow
open scoped ComplexOrder

variable {F G H : Coeff} {γ C : ℝ} {M : Matrix Index Index ℂ}
  {v : Energy.Lattice} {W V : Energy.Lattice → ℂ}

variable {g f : AxisMap k} {c J K : ℝ} {D : Responses g f c}

theorem Assignment.invariant (l : Assignment D γ J K) (p : 0 < γ)
    (b : Moderate v F) (a : Moderate v G)
    (w : PolynomialGrowth W) (u : PolynomialGrowth V) :
    pairing (D.matrix v) (F-gradient W) (G-gradient V) = pairing (D.matrix v) F G := by
  have d := l.weight v
  have tw := w.moderate v
  have tu := u.moderate v
  have sw := d.pair_sum p tw (a.sub tu)
  have su := d.pair_sum p b tu
  rw [pairing_sub_left (d.pair_sum p b (a.sub tu)) sw,
    left_zero sw (l.gradients v W w) (l.psd v).isHermitian,sub_zero,
    pairing_sub_right (d.pair_sum p b a) su,right_zero su (l.gradients v V u),sub_zero]

theorem Assignment.tree_value (l : Assignment D γ J K) (p : 0 < γ)
    (b : BoundedData F) (w : PolynomialGrowth W) (v : Energy.Lattice) :
    D.value v (F-gradient W) = D.value v F :=
  congrArg Complex.re (l.invariant p (b.moderate v) (b.moderate v) w w)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
