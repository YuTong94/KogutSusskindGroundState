import KSVacuum.Laplacian
import KSVacuum.LemmaTwo
import Mathlib.Algebra.BigOperators.Fin

/-!
# Angular directions of the finite configuration space

There are six real generators per site. The exponential curves below
use the radius-two metric. A single directional estimate, applied to
the vector of all first partials, controls their sum of squares with
no dimension factor.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum
open Axis

abbrev Generator (N : ℕ) := Axis × Sites N × Fin 3
abbrev Coeff (N : ℕ) := Generator N → ℝ

theorem generator_count (N : ℕ) : Fintype.card (Generator N) = 6*N^2 := by
  have hc : Fintype.card Axis = 2 := by decide
  simp only [Generator, Sites, Fintype.card_prod, Fintype.card_fin, hc]
  ring

variable {N : ℕ} (hn : 0 < N)

def angularField : Coeff N →ₗ[ℝ] Links where
  toFun z v i :=
    let j := (residue hn v.1,residue hn v.2)
    ⟨0,z (i,j,0),z (i,j,1),z (i,j,2)⟩
  map_add' z w := by
    funext v i
    ext <;> simp
  map_smul' c z := by
    funext v i
    ext <;> simp

theorem angularField_skew (z : Coeff N) : Angular (angularField hn z) := fun _ _ => rfl

theorem angularField_periodic (z : Coeff N) : Periodic N (angularField hn z) := by
  intro v i
  cases i <;> simp [angularField, move, residue_add]

theorem residue_nat (a : Fin N) : residue hn a.val = a := by
  apply Fin.ext
  simp [residue, Int.emod_eq_of_lt (show 0 ≤ (a.val:ℤ) by omega) (show (a.val:ℤ) < N by omega)]

theorem angularField_energy (z : Coeff N) : energy N (angularField hn z) = ∑ i, (z i)^2 := by
  have e (v : Sites N) (i : Axis) :
      ‖angularField hn z (liftSite v) i‖^2 = ∑ a : Fin 3, z (i,v,a)^2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [angularField, liftSite, residue_nat, Fin.sum_univ_three]
  rw [Fintype.sum_prod_type]
  change _ = ∑ i ∈ ({x,y} : Finset Axis), ∑ v : Sites N × Fin 3, z (i,v)^2
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [energy, Linear.linkEnergy, e, Fintype.sum_prod_type]

def angularChart (A : Links) (z : Coeff N) : Links := perturb A (angularField hn z) 1

theorem smooth_angularChart (A : Links) : SmoothLinks (angularChart hn A) := by
  intro v i
  let L : Coeff N →ₗ[ℝ] ℍ :=
    (LinearMap.proj i).comp ((LinearMap.proj v).comp (angularField hn))
  have he : ContDiff ℝ 4 (NormedSpace.exp : ℍ → ℍ) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic x).contDiffAt
  have hf := he.comp (L.toContinuousLinearMap.contDiff.const_smul (1/2:ℝ))
  simp only [angularChart, perturb, expLinks, one_smul]
  exact hf.mul contDiff_const

theorem angularChart_line (A : Links) (z : Coeff N) (t : ℝ) :
    angularChart hn A (t • z) = perturb A (angularField hn z) t := by
  funext v i
  simp only [angularChart, perturb, expLinks, map_smul, Pi.smul_apply, one_smul]
  rw [smul_comm]

def linkDirections (A : Links) : Directions (Generator N) Links where
  curve i := perturb A (angularField hn (Pi.single i 1))
  point := A
  at_zero _ := perturb_zero _ _

theorem chart_regular {F : Links → ℝ} {A : Links}
    (hf : ContDiff ℝ 2 (F ∘ angularChart hn A)) : (linkDirections hn A).Regular F := by
  intro i
  have hline : ContDiff ℝ 2 (fun t : ℝ => t • (Pi.single i 1 : Coeff N)) :=
    contDiff_id.smul contDiff_const
  have e := hf.comp hline
  simp only [Function.comp_def, angularChart_line] at e
  exact e

def angularDerivative (F : Links → ℝ) (A : Links) : Coeff N →L[ℝ] ℝ :=
  fderiv ℝ (F ∘ angularChart hn A) 0

theorem angular_derivative {F : Links → ℝ} {A : Links}
    (hf : DifferentiableAt ℝ (F ∘ angularChart hn A) 0) (z : Coeff N) :
    HasDerivAt (fun t => F (perturb A (angularField hn z) t)) (angularDerivative hn F A z) 0 := by
  have h₀ : HasDerivAt (fun t : ℝ => t • z) z 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).smul_const z
  have k : HasFDerivAt (F ∘ angularChart hn A) (angularDerivative hn F A)
      ((fun t : ℝ => t • z) 0) := by
    simp only [zero_smul]
    exact hf.hasFDerivAt
  simpa only [Function.comp_def, angularChart_line] using k.comp_hasDerivAt 0 h₀

theorem dual_vector (L : Coeff N →L[ℝ] ℝ) :
    let b := fun i => L (Pi.single i 1)
    L b = ∑ i, (b i)^2 := by
  let b := fun i => L (Pi.single i 1)
  have e : ∑ i, b i • (Pi.single i 1 : Coeff N) = b := by
    funext j
    simp only [Finset.sum_apply, ← Pi.single_smul, smul_eq_mul, mul_one]
    exact (Finset.sum_pi_single j b Finset.univ).trans (ite_eq_left (Finset.mem_univ _))
  change L b = _
  conv_lhs => rw [← e, map_sum]
  simp only [map_smul, smul_eq_mul, b, sq]

theorem partials_bound {F : Links → ℝ} {A : Links} {K : ℝ}
    (hf : DifferentiableAt ℝ (F ∘ angularChart hn A) 0)
    (hbound : ∀ V, Angular V → Periodic N V →
      (deriv (fun t => F (perturb A V t)) 0)^2 ≤ K * energy N V) :
    (linkDirections hn A).gradientSq F ≤ K := by
  let L := angularDerivative hn F A
  let b := fun i => L (Pi.single i 1)
  have e (z : Coeff N) := hbound (angularField hn z) (angularField_skew hn z)
    (angularField_periodic hn z)
  have g (z : Coeff N) : (L z)^2 ≤ K * ∑ i, (z i)^2 := by
    have h := e z
    rw [(angular_derivative hn hf z).deriv, angularField_energy] at h
    exact h
  have eb : L b = ∑ i, (b i)^2 := dual_vector L
  have eg : (linkDirections hn A).gradientSq F = ∑ i, (b i)^2 :=
    Finset.sum_congr rfl (fun i _ => congrArg (· ^ 2)
      (angular_derivative hn hf (Pi.single i 1)).deriv)
  rw [eg, ← eb]
  have h := g b
  rw [← eb, sq] at h
  by_cases hb : 0 < L b
  · exact le_of_mul_le_mul_right h hb
  · have hk : 0 ≤ K := by
      have i : Generator N := (x,(⟨0,hn⟩,⟨0,hn⟩),0)
      have p : 0 < ∑ j, ((Pi.single i 1 : Coeff N) j)^2 :=
        Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,by simp⟩
      exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans (g (Pi.single i 1))) p
    exact (le_of_not_gt hb).trans hk

end KSVacuum
