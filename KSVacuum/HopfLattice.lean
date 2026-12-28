import KSVacuum.HopfReadout
import KSVacuum.ProductBasis

/-!
# A single coupling for the full spin space and the tensor product midpoint code
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open Physical Physical.Tensor Finset
open scoped InnerProductSpace ComplexConjugate
variable {M n N : ℕ} [NeZero M]
open Physical.Poly
attribute [local instance] Physical.complete
variable {hn : 0 < N} {r : ℝ}

abbrev Points (N M : ℕ) := Edge N → Input M
abbrev JointLaw (N M : ℕ) := Haar.product (law M) (Edge N)
abbrev Space (N M : ℕ) := JointFor (law M) (Edge N)

def toConfig (p : Points N M) : Config N := fun e => sample (p e)
def atNodes (i : Edge N → Label M) : Config N := fun e => node (i e)

theorem toConfig_law : MeasurePreserving toConfig (JointLaw N M) (Physical.law N) :=
  measurePreserving_pi (fun _ => law M) (fun _ => probability) (fun _ => sample_law)

def pull (N M : ℕ) [NeZero M] : Hilbert N →ₗᵢ[ℂ] Space N M :=
  Lp.compMeasurePreservingₗᵢ ℂ _ toConfig_law

theorem exact_assembly (v : band hn .full n) :
    pull N M v.val = assembleIso (Edge N) (exactLink M n) ((fullBasis hn n).repr v) := by
  let z := (fullBasis hn n).repr v
  have e : wave N (∑ i, z i • psi i) = v.val := by
    rw [map_sum]
    have k : (∑ i, z i • fullBasis hn n i) = v := (fullBasis hn n).sum_repr v
    have b := congrArg Subtype.val k
    rw [Submodule.coe_sum] at b
    simp only [map_smul,fullBasis_apply] at b ⊢
    exact b
  have k (i : Idx n) : ⇑(exactLink M n (EuclideanSpace.basisFun (Idx n) ℂ i)) =ᵐ[law M]
      fun p => phi i (sample p) := by
    simpa only [synth_basis] using
      (exact_ae (M := M) (EuclideanSpace.basisFun (Idx n) ℂ i))
  have t := assemble_ae (exactLink M n) _ k z
  have a := wave_value (∑ i, z i • psi i)
  rw [e] at a
  apply Lp.ext
  refine ((Lp.coeFn_compMeasurePreserving v.val (toConfig_law (M := M))).trans
    ((toConfig_law (M := M)).quasiMeasurePreserving.ae_eq_comp a)).trans ?_
  refine Filter.EventuallyEq.trans ?_ t.symm
  exact ae_of_all _ fun x => by
    simp only [Function.comp_apply,sum_apply,smul_apply,smul_eq_mul,psi_apply,toConfig]

namespace Mesh
variable (h : Mesh M n r)

def encode (hn : 0 < N) : band hn .full n →ₗᵢ[ℂ] Register (Edge N) M :=
  (tensorIso (Edge N) h.polar.val).comp (fullBasis hn n).repr.toLinearIsometry

theorem tensor_error (v : band hn .full n) :
    ‖pull N M v.val - readGrid (Edge N) M (h.encode hn v)‖ ≤
      Fintype.card (Edge N) * (2*defect n r) * ‖v‖ := by
  rw [exact_assembly]
  change ‖_ - readGrid (Edge N) M (tensorIso (Edge N) h.polar.val ((fullBasis hn n).repr v))‖ ≤ _
  rw [read_tensor]
  have e := accumulated (fun _ : Edge N => exactLink M n) (fun _ => h.gridLink)
    (mul_nonneg (by norm_num) (defect_nonneg n h.nonneg)) (fun _ => h.corrected)
    ((fullBasis hn n).repr v)
  rw [LinearIsometryEquiv.norm_map] at e
  exact e

end Mesh

end KSVacuum.Quadrature.Hopf
