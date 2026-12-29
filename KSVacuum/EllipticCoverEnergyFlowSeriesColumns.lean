import KSVacuum.EllipticCoverEnergyFlowSeriesFold

/-!
# Periodization of arbitrary bounded periodic inputs at a fine field entry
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

theorem target_decompose (j : Index) :
    prescribed F j = ∑ i : Label T m l, F i * target i.1 i.2 j := by
  have u (i : Label T m l) : target i.1 i.2 j = prescribed (Pi.single i 1) j :=
    congrFun (target_one i).symm j
  simp [u,prescribed_at,Pi.single_apply]

theorem prescribed_bounded : BoundedData (prescribed F) := by
  refine ⟨‖F‖,norm_nonneg _,fun i => ?_⟩
  rw [prescribed_at]
  exact norm_le_pi_norm _ _

include z hc fam

theorem Responses.image_column (i : Fin 3) (v : Energy.Lattice) (t : ℝ) (j : Label T m l) :
    HasSum (fun b => target j.1 j.2 b * inside axes k c t (D.field b) i v)
      (inside (rectFrame T N M) k c t (U.field j) i (Energy.quotient T N M v)) := by
  obtain ⟨g',f',p,r,s,l₀,⟨A⟩⟩ := fam.sources j.2.1 j.2.2.1.val j.2.2.2.val
  exact unfold_pulse (D.centered_image fam.east.toRepeats fam.north.toRepeats z hc
    p r A s l₀ (U.feasible j) (U.equilibrium j) i v t)

theorem Responses.image_sum (i : Fin 3) (v : Energy.Lattice) (t : ℝ) :
    HasSum (fun b => prescribed F b * inside axes k c t (D.field b) i v)
      (inside (rectFrame T N M) k c t (U.lift F) i (Energy.quotient T N M v)) := by
  have s := hasSum_sum (s := univ) fun j _ =>
    (D.image_column z hc fam U i v t j).mul_left (F j)
  change HasSum _ (frameMap (rectFrame T N M) k c t (∑ j, F j • U.field j) i _)
  rw [map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,FunLike.coe_sum,FunLike.coe_smul,smul_eq_mul]
  apply s.congr_fun
  intro j
  simp only [target_decompose,sum_mul,mul_assoc]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
