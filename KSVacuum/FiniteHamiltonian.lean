import KSVacuum.MultiplicationEnergy
import KSVacuum.FiniteLevels
import KSVacuum.Sandwich

/-!
# Finite compressions of equation (1)

The electric part is the sum of adjoint squares of restrictions of the
strong derivatives. The multiplication part is compressed after acting
in the full Hilbert space. We obtain the first two levels by the finite
spectral theorem, including in the presence of multiplicity.
-/

noncomputable section
open MeasureTheory Module Finset
open scoped InnerProductSpace
namespace KSVacuum.Physical
open Haar

variable {N m : ℕ} {hn : 0 < N} {j : Sector}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (U : E →ₗᵢ[ℂ] States hn j)

local instance complete (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] : CompleteSpace F := FiniteDimensional.completeSpace ℂ F

def inclusion := (domain hn j).subtypeₗᵢ.comp U

def fieldDerivative (i : Generator N) : E →L[ℂ] Hilbert N :=
  ((partialD hn j i).comp U.toLinearMap).toContinuousLinearMap

def kinetic : E →ₗ[ℂ] E :=
  ∑ i, ((ContinuousLinearMap.adjoint (fieldDerivative U i)).comp
    (fieldDerivative U i)).toLinearMap

theorem kinetic_form (v : E) : ⟪v,kinetic U v⟫_ℂ = (casimir (U v):ℂ) := by
  rw [kinetic,LinearMap.sum_apply,inner_sum,casimir,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  change ⟪v,ContinuousLinearMap.adjoint (fieldDerivative U i)
    (fieldDerivative U i v)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

theorem kinetic_symmetric : (kinetic U).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  rw [inner_conj_symm,← inner_conj_symm (kinetic U v) v,kinetic_form,Complex.conj_ofReal]

variable (hm : 1 < m) (x u : ℝ)

def compressed : E →ₗ[ℂ] E :=
  ((x:ℂ)/2) • kinetic U + (sandwich (inclusion U) (multiplier hn hm x u)).toLinearMap

def energy (v : E) := form hn hm j x u (U v)

theorem compressed_form (v : E) : ⟪v,compressed U hm x u v⟫_ℂ = (energy U hm x u v:ℂ) := by
  rw [compressed,LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,inner_smul_right,
    kinetic_form,ContinuousLinearMap.coe_coe,sandwich_right,multiplier_form,energy,form]
  push_cast
  rfl

theorem compressed_symmetric : (compressed U hm x u).IsSymmetric :=
  ((kinetic_symmetric U).smul (by simp [show (2:ℂ) = 1+1 by norm_num])).add
    (sandwich_symmetric _ _ (multiplier_symmetric hn hm x u))

theorem compressed_levels (hd : 2 ≤ finrank ℂ E) :
    let Q := energy U hm x u
    ∃ p : TwoLevels E (Variational.first Q) (Variational.second Q), p.form = Q ∧
      compressed U hm x u p.ground = (Variational.first Q:ℂ) • p.ground ∧
      compressed U hm x u p.excited = (Variational.second Q:ℂ) • p.excited := by
  exact Variational.finite_levels (compressed_symmetric U hm x u) hd
    (fun v => by rw [compressed_form,Complex.ofReal_re])

end KSVacuum.Physical
