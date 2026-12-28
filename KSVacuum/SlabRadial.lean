import KSVacuum.SlabMixture
import KSVacuum.SlabMasses

/-!
# Radial multipliers and the massive inverse on each spatial torus
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N m : ℕ} [NeZero N]
variable {a c t : ℝ}

abbrev freq (N : ℕ) [NeZero N] : Nodes N ≃ₗ[ℂ] CPlane N := (node N).trans (spectrum N)
def fineWave (k : ℕ) (i j : ZMod N) := momentum (symbol k 0 i j)

theorem fineWave_nonneg (k : ℕ) (i j : ZMod N) : 0 ≤ fineWave k i j := sqrt_nonneg _

theorem fineWave_sq (k : ℕ) (i j : ZMod N) :
    fineWave k i j ^ 2 = ‖phase k i‖^2 + ‖phase k j‖^2 := sq_sqrt (by positivity)

def radial (k N : ℕ) [NeZero N] (f : ℝ → ℝ) : Nodes N →ₗ[ℂ] Nodes N where
  toFun x := (freq N).symm (fun i j => (f (fineWave k i j):ℂ) * freq N x i j)
  map_add' x y := by
    rw [← map_add]
    apply congrArg (freq N).symm
    funext i j
    simp only [map_add,Pi.add_apply,mul_add]
  map_smul' z x := by
    rw [RingHom.id_apply, ← map_smul]
    apply congrArg (freq N).symm
    funext i j
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem radial_freq (f : ℝ → ℝ) (x : Nodes N) (i j : ZMod N) :
    freq N (radial k N f x) i j = (f (fineWave k i j):ℂ) * freq N x i j := by
  simp only [radial,coe_mk,AddHom.coe_mk,LinearEquiv.apply_symm_apply]

theorem freq_pair (x y : Nodes N) :
    (N:ℂ)^2 * ⟪x,y⟫_ℂ = ∑ i, ∑ j, conj (freq N x i j) * freq N y i j := by
  rw [node_inner,← spectrum_pair]
  rfl

theorem freq_grad_pair (k : ℕ) (x y : Nodes N) :
    (N:ℂ)^2 * ⟪G k 0 N x,G k 0 N y⟫_ℂ =
      ∑ i, ∑ j, (fineWave k i j : ℂ)^2 * (conj (freq N x i j)*freq N y i j) := by
  rw [field_frequency, G_apply, G_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [modes_gradient,modes_gradient,← Complex.ofReal_pow,fineWave_sq]
  simp only [dot,symbol,Pi.smul_apply,smul_eq_mul,map_mul,Complex.ofReal_add,
    Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  change conj (freq N x i j) * conj (phase k i) * (freq N y i j * phase k i) +
    conj (freq N x i j) * conj (phase k j) * (freq N y i j * phase k j) +
    conj (freq N x i j) * conj (0:ℂ) * (freq N y i j * 0) = _
  rw [map_zero]
  ring

end KSVacuum.Uneven.Slab
