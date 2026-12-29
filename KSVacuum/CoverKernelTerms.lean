import KSVacuum.CoverKernelAtom
import KSVacuum.CoverKernelFiber
import KSVacuum.RectTensorList

/-!
# Restricting the clipped lift gives the physical action on the inner cube
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Physical
open KSVacuum.Haar KSVacuum.Haar.Forest KSVacuum.Haar.Forest.Rect
open TreeChart TreeChart.Series
open KSVacuum.Uneven.Slab.Elliptic.Exhaustion
open Energy (Lattice)
open Sheets
variable {N M T k d r : ℕ} {α C D R : ℝ}

variable {n m l : ℕ} (P : Mesh k N M T n m l)

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

variable (w : Mesh.Window k) (V : Edge n m l → GroupQ)
    {δ : ℝ} (h : 0 < δ) (p : δ < w.core)

open Filter Topology

def actionOn (A : Coefficient d) (u : P.Scalar → ℝ) :=
  Series.term A (P.fields w V (P.bundle u))

def extended (A : Coefficient d) (u : P.Scalar → ℝ) :=
  ∑' t, action (layout P d t) (monomials P (restored P w V h p) A t) u

def tiledAction (A : Coefficient d) (r : ℕ) [NeZero r] (u : Copies P.Scalar r → ℝ) :=
  ∑' t, repeated r (layout P d t) (monomials P (restored P w V h p) A t) u

def kernel (A : Coefficient d) (u : P.Scalar → ℝ) :=
  full (layout P d) (monomials P (restored P w V h p) A) u

variable {A : Coefficient d} (a : 0 < α) (s : Controlled A α R)
include a s

theorem extended_eq (u : P.Scalar → ℝ) (b : ‖u‖ ≤ δ) :
    extended P w V h p A u = actionOn P w V A u := by
  let U := P.fields w V (P.bundle u)
  have z : Summable (fun t : Atom N M T d =>
      contribution A (TreeChart.root t.1) U t.2) :=
    (show Summable (fun t : Atom N M T d => ‖contribution A (TreeChart.root t.1) U t.2‖) from
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun x => s.absolute (TreeChart.root x) a U,(hasSum_fintype _).summable⟩).of_norm
  have t (t : Atom N M T d) :
      action (layout P d t) (monomials P (restored P w V h p) A t) u =
        contribution A (TreeChart.root t.1) U t.2 := by
    rw [layout,monomials,term_eq,restored_eq P w V h p u b,contribution_eq]
  rw [extended,tsum_congr t,z.tsum_prod,tsum_fintype]
  rfl

theorem extended_germ {u : P.Scalar → ℝ} (b : ‖u‖ < δ) :
    extended P w V h p A =ᶠ[𝓝 u] actionOn P w V A := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds b)] with y hy
  exact extended_eq P w V h p a s y hy.le

theorem extended_matrix {u : P.Scalar → ℝ} (b : ‖u‖ < δ) :
    Coordinates.matrix (extended P w V h p A) u = Coordinates.matrix (actionOn P w V A) u := by
  have e := (extended_germ P w V h p a s b).fderiv (𝕜:=ℝ)
  rw [Coordinates.matrix,Coordinates.matrix,e.fderiv_eq]

end Physical

end KSVacuum.Hessian.Cover
