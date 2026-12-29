import KSVacuum.EllipticCoverEnergyFold

/-!
# Fiber summation intertwines the walk, the resolvent and both stiffness factors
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

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq H]
  (P : G →+ H) (e : Frame G) {a c : ℝ} (u : Signal G 1) (k : ℕ)

theorem fold_move (z : G) : fold P (move z u) = move (P z) (fold P u) := by
  apply lp.ext
  funext x
  rw [move_at]
  refine (fold_at P (move z u) x).unique ?_
  refine ((Equiv.addRight z).hasSum_iff.mpr (fold_at P u (x+P z))).congr_fun fun t => ?_
  simp [move_at]

theorem fold_hop : fold P (hop e u) = hop (image P e) (fold P u) := by
  simp only [hop_apply,map_smul,map_add,fold_move,map_neg,image]

theorem fold_hops (n : ℕ) : fold P (hops e n u) = hops (image P e) n (fold P u) := by
  induction n with
  | zero => rw [hops_zero,hops_zero]
  | succ n ih => rw [hops_succ,hops_succ,fold_hop,ih]

theorem fold_mass (ha : 0 < a) :
    fold P (invMass e k a u) = invMass (image P e) k a (fold P u) := by
  refine ((fold P).hasSum (invMass_sum e k ha u)).unique ?_
  refine (invMass_sum (image P e) k ha (fold P u)).congr_fun fun n => ?_
  rw [map_smul,fold_hops]

theorem fold_lift (hc : 0 < c) {A : ℕ → ℝ} (h : ∀ n, |A n| ≤ 2) :
    fold P (lift e k c A u) = lift (image P e) k c A (fold P u) := by
  refine ((fold P).hasSum (lift_sum e k hc h u)).unique ?_
  refine (lift_sum (image P e) k hc h (fold P u)).congr_fun fun n => ?_
  rw [map_smul,fold_mass P e _ k (Slab.mass_pos hc n)]

theorem fold_panel (hc : 0 < c) :
    fold P (panel e k c u) = panel (image P e) k c (fold P u) := by
  rw [panel,panel,map_add,map_smul,fold_lift P e _ k hc (A := fun _ => 2) (fun n => by norm_num),
    fold_lift P e _ k hc Spectrum.sign_bound]
  simp only [sides,map_add,fold_move,map_neg,image]

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
