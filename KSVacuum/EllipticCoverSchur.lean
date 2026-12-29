import KSVacuum.EllipticCoverColumnMass

/-!
# Schur estimates justifying the transpose on square-summable fields
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

variable {g f : AxisMap k} {e l : Bool} {H : ℝ} {z p : Point} {a : Fin 3}

def Square (U : Point → ℂ) := Summable (fun p => ‖U p‖^2)

theorem weighted_total {A : Point → Point → ℂ} {U : Point → ℂ} (h : Square U)
    (b : ∀ p, Summable (fun z => ‖A p z‖) ∧ (∑' z, ‖A p z‖) ≤ H) :
    Summable (fun w : Point × Point => ‖A w.1 w.2‖ * ‖U w.1‖^2) := by
  unfold Square at h
  refine (summable_prod_of_nonneg
    (f := fun w : Point × Point => ‖A w.1 w.2‖ * ‖U w.1‖^2)
    (fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))).mpr
    ⟨fun p => (b p).1.mul_right (‖U p‖^2),?_⟩
  refine Summable.of_nonneg_of_le
    (fun _ => tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) ?_ (h.mul_left H)
  intro p
  simp only [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (b p).2 (sq_nonneg _)

theorem entry_star (g f : AxisMap k) (a : Fin 3) (p z : Point) :
    conj (entry g f a p z) = entry g f a p z := by
  rw [entry,spatial,read_delta,map_mul,map_natCast,Complex.conj_ofReal]

theorem absolute_pairs (w : Columns g f) (a : Fin 3) {U V : Point → ℂ}
    (u : Square U) (v : Square V) :
    Summable (Function.uncurry (fun p z => conj (U p) * (entry g f a p z * V z))) := by
  have c := weighted_total u (w a)
  have b := weighted_total (A := fun z p => entry g f a p z) v (row_mass g f a)
  apply Summable.of_norm_bounded (c.add ((Equiv.prodComm Point Point).summable_iff.mpr b))
  rintro ⟨p,z⟩
  change ‖conj (U p) * (entry g f a p z * V z)‖ ≤
    ‖entry g f a p z‖ * ‖U p‖^2 + ‖entry g f a p z‖ * ‖V z‖^2
  rw [norm_mul,norm_mul,Complex.norm_conj,mul_left_comm,← mul_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖U p‖-‖V z‖)]) (norm_nonneg _)

theorem transpose (w : Columns g f) (a : Fin 3) {U V : Point → ℂ}
    (u : Square U) (v : Square V) :
    (∑' p, conj (U p) * ∑' z, entry g f a p z * V z) =
      ∑' z : Point, conj (spatial g f a (fun x y => U (x,y)) z.1 z.2) * V z := by
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_comm (absolute_pairs w a u v)]
  refine tsum_congr fun z => ?_
  have q : HasSum (fun p => conj (entry g f a p z * U p))
      (conj (spatial g f a (fun x y => U (x,y)) z.1 z.2)) :=
    (row_sum g f a (fun x y => U (x,y)) z).star
  refine HasSum.tsum_eq ((q.mul_right _).congr_fun fun p => ?_)
  rw [map_mul,entry_star]
  ring

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
