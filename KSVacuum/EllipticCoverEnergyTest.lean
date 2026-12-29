import KSVacuum.EllipticCoverEnergyQuotient

/-!
# The sign and normalization of the paired multiplier on two distinct quotients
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

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    (P : Lattice →+ G) (Q : Lattice →+ H) {g f : AxisMap k} {c : ℝ}

theorem test_both (F W : VectorField Lattice 1) (Z : VectorField G 2) (B : VectorField H 2)
    (u : read g f (inflate P Z) = inflate Q B) (v : flat F = -pull g f (flat W)) (a : Fin 3) :
    ⟪Z a,fold P (F a)⟫_ℂ = -⟪B a,fold Q (W a)⟫_ℂ := by
  have b := fold_work P (F a) (Z a)
  have d := fold_work Q (W a) (B a)
  rw [← b.tsum_eq,b.summable.tsum_prod,← d.tsum_eq,d.summable.tsum_prod,← tsum_neg]
  refine tsum_congr fun t => ?_
  have h (p : Point) : F a (t,p) = -(∑' z, entry g f a p z * W a (t,z)) := congrFun v (t,a,p)
  have r (p : Point) : ‖Z a (P (t,p))‖ ≤ ‖Z a‖ :=
    lp.norm_apply_le_norm (by norm_num) (Z a) _
  have q := mixed_pair g f a r ((absolute (W a)).of_norm.prod_factor t)
  have z (p : Point) : spatial g f a (fun x y => Z a (P (t,x,y))) p.1 p.2 = B a (Q (t,p)) :=
    congrFun u (t,a,p)
  simp only [h,mul_neg,tsum_neg,q,z]

theorem dual_work {X W : VectorField Lattice 1} (hc : 0 < c)
    (v : elastic k c (flat X) = -pull g f (flat W))
    (Z : VectorField G 2) (B : VectorField H 2) (u : read g f (inflate P Z) = inflate Q B) :
    work Z (operator (image P axes) k c (descend P X)) = -work B (descend Q W) := by
  rw [← descend_operator P axes k X hc,work,work,← sum_neg_distrib]
  exact sum_congr rfl fun a _ => test_both P Q (operator axes k c X) W Z B u
    ((flat_operator X k hc).trans v) a

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
