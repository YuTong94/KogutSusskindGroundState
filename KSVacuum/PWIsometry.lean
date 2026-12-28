import KSVacuum.PWPair

/-!
# Two-link isometry on arbitrary input superpositions
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor
variable {N n m k : ℕ}
open Initialization

abbrev Register (ι : Type) := EuclideanSpace ℂ ι

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def byColumns (f : ι → Register κ) : Register ι →ₗ[ℂ] Register κ where
  toFun v := ∑ i, v i • f i
  map_add' _ _ := by simp [add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum,mul_smul]

def isometry (f : ι → Register κ) (h : Orthonormal ℂ f) : Register ι →ₗᵢ[ℂ] Register κ :=
  (byColumns f).isometryOfInner fun v w => by
    change ⟪∑ i, v i • f i,∑ i, w i • f i⟫_ℂ = _
    rw [PiLp.inner_apply]
    exact synthesis_inner h v.ofLp w.ofLp

theorem image [DecidableEq ι] (f : ι → Register κ) (h : Orthonormal ℂ f) (i : ι) :
    isometry f h (EuclideanSpace.basisFun ι ℂ i) = f i := by
  change (∑ j, (EuclideanSpace.basisFun ι ℂ i) j • f j) = _
  simp [EuclideanSpace.basisFun_apply,PiLp.single_apply,ite_smul]

end

def gateColumn (b : Bool) (i : Pair m n) : Register (Pair (m+n) n) :=
  WithLp.toLp 2 (fun z => gate b z i)

theorem gate_inner (b : Bool) (i j : Pair m n) :
    ⟪gateColumn b i,gateColumn b j⟫_ℂ = (if i = j then 1 else 0) := by
  have h := orthonormal_iff_ite.mp ((pair_ortho m n).comp_linearIsometry (pullPair b)) i j
  rw [Function.comp_apply,Function.comp_apply,pair_output,pair_output,
    synthesis_inner (pair_ortho (m+n) n)] at h
  rw [PiLp.inner_apply]
  exact h

theorem gate_ortho (b : Bool) (m n : ℕ) : Orthonormal ℂ (gateColumn (m := m) (n := n) b) :=
  orthonormal_iff_ite.mpr (gate_inner b)

def twoLink (b : Bool) (m n : ℕ) :
    Register (Pair m n) →ₗᵢ[ℂ] Register (Pair (m+n) n) :=
  isometry _ (gate_ortho b m n)

theorem twoLink_apply (b : Bool) (i : Pair m n) :
    twoLink b m n (EuclideanSpace.basisFun _ ℂ i) = gateColumn b i := image _ _ _

end KSVacuum.Physical.PW
