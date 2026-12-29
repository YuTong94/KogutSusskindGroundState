import KSVacuum.EllipticCoverEnergyFlowHood

/-!
# Local control of the four kinds of readout on the cover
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

open PeriodicGrid Fin.CommRing
variable {r : ℕ} {g f g' f' : AxisMap k} {j : Index}
  {B c α R t : ℝ} {a : Fin 3} {x y τ u v : ℤ}
  {X Y : VectorField Energy.Lattice 2}
open PeriodicGrid.Forms
variable {S : Finset Point} {v : Energy.Lattice} {U : Coeff}
variable (g f : AxisMap k) (τ x y : ℤ) (a b₀ : Bool) (V : Signal Energy.Lattice 2)
variable (i j : ℤ) (h : (x-i).natAbs ≤ 1) (l : (y-j).natAbs ≤ 1)
include h l

theorem projected_patch [NeZero N] :
    ‖cut (box k 4 0) (centered g f τ x y V N)‖ ≤ patchNorm g f (τ,i,j) V := by
  let A := box k 4 (0 : Site N)
  let b (p : Site N) : Point := ((rep p).1+g.t x,(rep p).2+f.t y)
  let s (p : Site N) := selectPiece g f (b p)
  have e (p) : point g f τ (s p) = (τ,b p) := piece_at ..
  have m : Set.InjOn s A := by
    intro p _ q _ a
    have z := congrArg Prod.snd ((e p).symm.trans ((congrArg (point g f τ) a).trans (e q)))
    change b p = b q at z
    apply rep_injective
    exact Prod.ext (add_right_cancel (congrArg Prod.fst z)) (add_right_cancel (congrArg Prod.snd z))
  have u : A.image s ⊆ pieces g f (τ,i,j) := by
    rw [image_subset_iff]
    intro p r
    have d := mem_box.mp r
    change (PlaneGrid N).d (0,0) p ≤ (k:ℝ)*4 at d
    rw [rep_radius,radius,mul_comm] at d
    have q : max (rep p).1.natAbs (rep p).2.natAbs ≤ 4*k := by exact_mod_cast d
    apply piece_mem g f τ x y (b p) _ _ i j h l
    · simpa only [b,add_sub_cancel_right] using (max_le_iff.mp q).1
    · simpa only [b,add_sub_cancel_right] using (max_le_iff.mp q).2
  rw [cut_norm,window,patchNorm,← pieces_sum]
  apply sqrt_le_sqrt
  have r := sum_le_sum_of_subset_of_nonneg (f := fun z => ‖V (point g f τ z)‖^2) u
    (fun _ _ _ => sq_nonneg _)
  simp only [sum_image m,e] at r
  exact r

theorem reading_bound (q : Testable g f) :
    ‖reading g f a b₀ x y τ V‖ ≤ 16 * patchNorm g f (τ,i,j) V := by
  obtain ⟨N,w,t⟩ := q x y
  let U d := periodic g f τ x y V (N d)
  have b := read_limit (l := atTop) (F := fun d i j => node (N d) (U d) i j)
    (V := fun i j => V (τ,i,j)) g f a b₀ x y (fun i j =>
      tendsto_const_nhds.congr' ((periodic_agrees g f τ x y V w i j).mono (fun _ h => h.symm)))
  refine le_of_tendsto ((tendsto_const_nhds (x := (k:ℂ))).mul b).norm ?_
  filter_upwards [w.eventually (eventually_ge_atTop 1),t] with d p r
  let : NeZero (N d) := ⟨by omega⟩
  refine (r.bound g f x y a b₀ (U d)).trans ?_
  unfold U periodic
  rw [cut_shift,add_neg_cancel]
  exact mul_le_mul_of_nonneg_left (projected_patch g f τ x y V i j h l) (by norm_num)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
