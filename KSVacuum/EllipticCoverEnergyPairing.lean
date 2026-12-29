import KSVacuum.EllipticCoverEnergyDescendField

/-!
# Bounded periodic variations pair with the absolutely summable cover force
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

variable {g f : AxisMap k} {U V : Point → ℂ} {C : ℝ}

theorem mixed_sum (g f : AxisMap k) (a : Fin 3)
    (u : ∀ p, ‖U p‖ ≤ C) (v : Summable V) :
    Summable (Function.uncurry (fun p z => conj (U p) * (entry g f a p z * V z))) := by
  have h : Summable (fun w : Point × Point => ‖entry g f a w.2 w.1‖ * ‖V w.1‖) := by
    refine (summable_prod_of_nonneg
      (f := fun w : Point × Point => ‖entry g f a w.2 w.1‖ * ‖V w.1‖)
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      ⟨fun z => (row_mass g f a z).1.mul_right (‖V z‖),?_⟩
    refine Summable.of_nonneg_of_le
      (fun _ => tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
      (v.norm.mul_left ((k:ℝ)*36))
    intro z
    simp only [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (row_mass g f a z).2 (norm_nonneg _)
  apply Summable.of_norm_bounded (((Equiv.prodComm Point Point).summable_iff.mpr h).mul_left C)
  rintro ⟨p,z⟩
  change ‖conj (U p) * (entry g f a p z * V z)‖ ≤ C * (‖entry g f a p z‖ * ‖V z‖)
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (u p) (by positivity)

theorem mixed_pair (g f : AxisMap k) (a : Fin 3) (u : ∀ p, ‖U p‖ ≤ C) (v : Summable V) :
    (∑' p, conj (U p) * ∑' z, entry g f a p z * V z) =
      ∑' z : Point, conj (spatial g f a (fun x y => U (x,y)) z.1 z.2) * V z := by
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_comm (mixed_sum g f a u v)]
  refine tsum_congr fun z => ?_
  have q : HasSum (fun p => conj (entry g f a p z * U p))
      (conj (spatial g f a (fun x y => U (x,y)) z.1 z.2)) :=
    (row_sum g f a (fun x y => U (x,y)) z).star
  refine HasSum.tsum_eq ((q.mul_right _).congr_fun fun p => ?_)
  rw [map_mul,entry_star]
  ring

variable {H : Type} [AddCommGroup H] [DecidableEq H] (P : Lattice →+ H)

theorem test (F W : VectorField Lattice 1) (Z : VectorField H 2)
    (u : read g f (inflate P Z) = 0) (v : flat F = -pull g f (flat W)) (a : Fin 3) :
    ⟪Z a,fold P (F a)⟫_ℂ = 0 := by
  have b := fold_work P (F a) (Z a)
  rw [← b.tsum_eq,b.summable.tsum_prod]
  refine Eq.trans (b := ∑' _ : ℤ, (0:ℂ)) (tsum_congr fun t => ?_) tsum_zero
  have h (p : Point) : F a (t,p) = -(∑' z, entry g f a p z * W a (t,z)) := congrFun v (t,a,p)
  have r (p : Point) : ‖Z a (P (t,p))‖ ≤ ‖Z a‖ :=
    lp.norm_apply_le_norm (by norm_num) (Z a) _
  have c := mixed_pair g f a r ((absolute (W a)).of_norm.prod_factor t)
  have z (p : Point) : spatial g f a (fun x y => Z a (P (t,x,y))) p.1 p.2 = 0 :=
    congrFun u (t,a,p)
  simp only [h,mul_neg,tsum_neg,c,z,map_zero,zero_mul,tsum_zero,neg_zero]

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
