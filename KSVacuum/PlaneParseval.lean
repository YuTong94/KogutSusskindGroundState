import KSVacuum.CycleParseval

/-!
# Two spatial dimensions with the forward phase convention
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero N]

def flip (N : ℕ) : CPlane N ≃ₗ[ℂ] CPlane N where
  toFun u i j := u j i
  invFun u i j := u j i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rowDft (N : ℕ) [NeZero N] : CPlane N ≃ₗ[ℂ] CPlane N :=
  LinearEquiv.piCongrRight fun _ => ZMod.dft

def spectrum (N : ℕ) [NeZero N] : CPlane N ≃ₗ[ℂ] CPlane N :=
  (rowDft N).trans ((flip N).trans ((rowDft N).trans (flip N)))

theorem spectrum_apply (u : CPlane N) (i j : ZMod N) :
    spectrum N u i j = ZMod.dft (fun x => ZMod.dft (u x) j) i := rfl

theorem spectrum_pair (u v : CPlane N) :
    ∑ i, ∑ j, conj (spectrum N u i j) * spectrum N v i j =
      (N:ℂ)^2 * ∑ i, ∑ j, conj (u i j)*v i j := by
  rw [sum_comm]
  simp_rw [spectrum_apply,pairing_parseval]
  rw [← mul_sum,sum_comm]
  simp_rw [pairing_parseval,← mul_sum]
  ring

theorem parseval (u : CPlane N) : weight (spectrum N u) = (N:ℝ)^2 * weight u := by
  apply Complex.ofReal_injective
  simp only [weight,Complex.sq_norm,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.normSq_eq_conj_mul_self,spectrum_pair]

theorem spectrum_dx (u : CPlane N) (i j : ZMod N) :
    spectrum N (cdx k u) i j = phase k i * spectrum N u i j := by
  have h (x : ZMod N) : ZMod.dft (cdx k u x) j =
      (k:ℂ) * (ZMod.dft (u (x+1)) j - ZMod.dft (u x) j) := by
    change ZMod.dft ((k:ℂ) • (u (x+1)-u x)) j = _
    rw [map_smul,map_sub]
    rfl
  simp_rw [spectrum_apply,h]
  exact diff_dft (fun x => ZMod.dft (u x) j) i

theorem spectrum_dy (u : CPlane N) (i j : ZMod N) :
    spectrum N (cdy k u) i j = phase k j * spectrum N u i j := by
  have h (x : ZMod N) : ZMod.dft (cdy k u x) j =
      phase k j * ZMod.dft (u x) j := diff_dft (u x) j
  simp_rw [spectrum_apply,h]
  exact congrFun (map_smul ZMod.dft (phase k j) (fun x => ZMod.dft (u x) j)) i

end KSVacuum.Uneven.Slab
