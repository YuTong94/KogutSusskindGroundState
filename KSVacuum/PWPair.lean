import KSVacuum.PWGate
import KSVacuum.OrthonormalSum

/-!
# Product-Haar orthogonality of the two-link columns before and after translation
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor
variable {N n m k : ℕ}
open Quadrature.Hopf

abbrev Double := GroupQ × GroupQ
abbrev law₂ := probability.prod probability
abbrev Hilbert₂ := Lp ℂ 2 law₂

def pairMap (i : Pair m n) : C(Double,ℂ) :=
  ⟨fun z => pairValue i z.1 z.2, by unfold pairValue; fun_prop⟩

def pairWave (i : Pair m n) := ContinuousMap.toLp 2 law₂ ℂ (pairMap i)

theorem pair_ae (i : Pair m n) :
    ⇑(pairWave i) =ᵐ[law₂] fun z => pairValue i z.1 z.2 := ContinuousMap.coeFn_toLp _ _

theorem pair_ortho (m n : ℕ) : Orthonormal ℂ (pairWave (m := m) (n := n)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [L2.inner_def]
  calc
    _ = ∫ z : Double, (phi j.1 z.1 * conj (phi i.1 z.1)) *
          (phi j.2 z.2 * conj (phi i.2 z.2)) ∂law₂ := by
        apply integral_congr_ae
        filter_upwards [pair_ae i,pair_ae j] with z a b
        rw [a,b,RCLike.inner_apply,pairValue,pairValue,map_mul]
        ring
    _ = _ := by
      unfold law₂
      rw [integral_prod_mul (fun q => phi j.1 q * conj (phi i.1 q))
        (fun q => phi j.2 q * conj (phi i.2 q)),phi_ortho,phi_ortho]
      by_cases h : i.2 = j.2 <;> simp [Prod.ext_iff,h]

def shearMap (b : Bool) (z : Double) := (z.1,shear b z.1 z.2)

theorem measure_shear (b : Bool) : MeasurePreserving (shearMap b) law₂ law₂ := by
  cases b
  · exact MeasurePreserving.skew_product (g := fun x y => y * x⁻¹)
      (MeasurePreserving.id probability) (measurable_snd.mul measurable_fst.inv)
        (Filter.Eventually.of_forall fun x => map_mul_right_eq_self probability x⁻¹)
  · exact measurePreserving_prod_mul _ _

def pullPair (b : Bool) : Hilbert₂ →ₗᵢ[ℂ] Hilbert₂ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measure_shear b)

theorem pair_output (b : Bool) (i : Pair m n) :
    pullPair b (pairWave i) = ∑ z : Pair (m+n) n, gate b z i • pairWave z := by
  have a : ⇑(pullPair b (pairWave i)) =ᵐ[law₂] fun z => pairValue i z.1 (shear b z.1 z.2) :=
    (Lp.coeFn_compMeasurePreserving (pairWave i) (measure_shear b)).trans
      ((measure_shear b).quasiMeasurePreserving.ae_eq_comp (pair_ae i))
  have c (z : Pair (m+n) n) :
      ⇑(gate b z i • pairWave z) =ᵐ[law₂] fun p => gate b z i * pairValue z p.1 p.2 := by
    filter_upwards [Lp.coeFn_smul (gate b z i) (pairWave z),pair_ae z] with p t e
    rw [t,Pi.smul_apply,e,smul_eq_mul]
  apply Lp.ext
  filter_upwards [a,ae_all_iff.mpr c,Lp.coeFn_finsetSum univ
    (fun z : Pair (m+n) n => gate b z i • pairWave z)] with p w t e
  rw [w,e,Finset.sum_apply,← gate_value]
  exact sum_congr rfl fun z _ => (t z).symm

end KSVacuum.Physical.PW
