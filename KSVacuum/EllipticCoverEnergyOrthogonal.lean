import KSVacuum.EllipticCoverSchur

/-!
# An exact testing identity for square-summable fields satisfying the cover constraints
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

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  {a c : ℝ} {u v : Signal G p} {e : Frame G}
variable {g f : AxisMap k} {X Y V : VectorField Lattice 2}

theorem square_slice (X : VectorField Lattice 2) (a : Fin 3) (t : ℤ) :
    Square (fun p => X a (t,p)) := by
  have h : Summable (fun w => ‖X a w‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      ((X a).memℓp.summable (expo 2))
  exact h.prod_factor t

theorem read_sub (g f : AxisMap k) (X Y : Coeff) : read g f (X-Y) = read g f X - read g f Y := by
  funext ⟨t,i,x,y⟩
  refine (row_sum g f i (planeAt (X-Y) t i) (x,y)).unique ?_
  exact ((row_sum g f i (planeAt X t i) (x,y)).sub
    (row_sum g f i (planeAt Y t i) (x,y))).congr_fun (fun p => mul_sub _ _ _)

theorem transverse (w : Columns g f) (Z V F : VectorField Lattice 2)
    (u : read g f (flat Z) = 0) (v : flat F = -pull g f (flat V)) (a : Fin 3) :
    ⟪Z a,F a⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum,((lp.hasSum_inner (𝕜 := ℂ) (Z a) (F a)).summable.tsum_prod)]
  refine Eq.trans (b := ∑' _ : ℤ, (0:ℂ)) (tsum_congr fun t => ?_) tsum_zero
  have h (p : Point) : F a (t,p) = -(∑' z, entry g f a p z * V a (t,z)) := congrFun v (t,a,p)
  have b := transpose w a (square_slice Z a t) (square_slice V a t)
  have e : (∑' p : Point, ⟪Z a (t,p),F a (t,p)⟫_ℂ) =
      -(∑' p : Point, conj (Z a (t,p)) * ∑' z, entry g f a p z * V a (t,z)) := by
    rw [← tsum_neg]
    exact tsum_congr fun p => by rw [RCLike.inner_apply,h,mul_comm, mul_neg]
  rw [e,b]
  have z (p : Point) : spatial g f a (fun x y => Z a (t,x,y)) p.1 p.2 = 0 :=
    congrFun u (t,a,p)
  simp only [z,map_zero,zero_mul,tsum_zero,neg_zero]

theorem orthogonal (w : Columns g f) (u : read g f (flat Y) = read g f (flat X))
    (v : elastic k c (flat X) = -pull g f (flat V)) (hc : 0 < c) :
    work (Y-X) (operator axes k c X) = 0 := by
  have d : read g f (flat (Y-X)) = 0 := by
    change read g f (flat Y - flat X) = 0
    rw [read_sub,u,sub_self]
  exact sum_eq_zero fun a _ =>
    transverse w (Y-X) V (operator axes k c X) d ((flat_operator X k hc).trans v) a

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
