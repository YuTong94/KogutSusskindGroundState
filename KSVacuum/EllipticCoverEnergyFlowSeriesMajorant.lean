import KSVacuum.EllipticCoverEnergyFlowSeriesLimit

/-!
# An integrable majorant uniform in all finite truncations of the covering data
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

open PeriodicGrid PeriodicGrid.Forms Fin.CommRing
variable {T M l : ℕ} {g f g' f' : AxisMap k} {j : Index} {v : Energy.Lattice}
  {B c α γ J K t : ℝ} {a : Fin 3} {x y τ : ℤ}
  {X Y : VectorField (Rect T N M) 2}
variable [NeZero T] [NeZero N] [NeZero M] [NeZero m] [NeZero l]
  (h : g.Repeats m N) (q : f.Repeats l M)
  (z : CompleteGrid g f c B α) (hc : 0 < c) (D : Responses g f c)
  (fam : Family g f m l N M c B α) (e : scale c ≤ B) (w : Rate B α)
  (U : Forms.Columns g f T m l N M c) (F : Data T m l)
variable (v : Energy.Lattice) (i : Fin 3) (t : ℝ)

include z hc e w

theorem Responses.trunc_norm (J : Finset Index) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖samples g f v c t (D.lift J (prescribed F)) i‖ ≤ ‖F‖ * (|sitePrice B α| * shell (α/2/2)) := by
  have u := (exp_sum (quarter_rate w).pos v).mul_left |sitePrice B α|
  have s := u.mul_left ‖F‖
  rw [show samples g f v c t (D.lift J (prescribed F)) =
    combine J (D.curve v) (prescribed F) t from congrFun (D.sample_sum v J _) t,
    combine,Finset.sum_apply]
  apply (norm_sum_le _ _).trans
  apply le_trans _ ((s.summable.sum_le_tsum J (fun x _ =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg _) (exp_pos _).le))).trans_eq s.tsum_eq)
  refine sum_le_sum (fun j _ => ?_)
  rw [Pi.smul_apply,norm_smul,prescribed_at]
  exact mul_le_mul (norm_le_pi_norm _ _) ((D.decay z hc e w v j t ht i).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)) (norm_nonneg _) (norm_nonneg _)

theorem Responses.trunc_power (J : Finset Index) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖powerAt g f (D.lift J (prescribed F)) c v t‖ ≤ B * ((‖F‖ * (|sitePrice B α| * shell (α/2/2)))^2) := by
  have h := density_bound hc e (U := samples g f v c t (D.lift J (prescribed F)))
    (fun i => D.trunc_norm z hc e w F v i t J ht) (fun i => D.trunc_norm z hc e w F v i t J ht)
  rwa [density_self,Complex.norm_real,← sq] at h

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
