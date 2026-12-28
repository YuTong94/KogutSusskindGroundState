import KSVacuum.UnrestrictedGap
import KSVacuum.EndpointGap

/-!
# Spin cutoff eigenvectors below the gauge threshold

The gauge orbit stays inside the cutoff. Differences with a rotated
eigenvector have the same Rayleigh quotient and are orthogonal to all
gauge invariants. This argument allows degeneracy at the cutoff.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical

theorem hermitian_difference {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} (h : T.IsSymmetric) {a : ℝ} {v w : E}
    (hv : T v = (a:ℂ) • v) (hw : ⟪w,T w⟫_ℂ = (a:ℂ) * ⟪w,w⟫_ℂ) :
    ⟪w-v,T (w-v)⟫_ℂ = (a:ℂ) * ⟪w-v,w-v⟫_ℂ := by
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,← h v w,hv,
    inner_smul_left,inner_smul_right,inner_smul_right,hw,Complex.conj_ofReal,
    inner_sub_left,inner_sub_right,inner_sub_right]
  ring

namespace Poly

variable {N m n : ℕ} {hn : 0 < N} {hm : 1 < m} {x u a : ℝ}

def bandGauge (g : Gauge N) (v : band hn .full n) : band hn .full n :=
  ⟨pull hn g v.val,pull_mem hn g v.property.1,
    (gaugeAct hn g (embed hn .full n v)).property⟩

theorem band_difference {v : band hn .full n}
    (he : compressed (embed hn .full n) hm x u v = (a:ℂ) • v) (g : Gauge N) :
    energy (embed hn .full n) hm x u (bandGauge g v-v) = a*‖bandGauge g v-v‖^2 := by
  let U := embed hn .full n
  let T := compressed U hm x u
  let w := bandGauge g v
  have k : energy U hm x u w = energy U hm x u v := gauge_form hn hm g x u (U v)
  have l : ⟪w,T w⟫_ℂ = (a:ℂ) * ⟪w,w⟫_ℂ := by
    have e : ⟪w,w⟫_ℂ = ⟪v,v⟫_ℂ := (pull hn g).inner_map_map v.val v.val
    rw [compressed_form,k,← compressed_form,e,he]
    exact inner_smul_right (𝕜 := ℂ) v v (a:ℂ)
  have d := hermitian_difference (compressed_symmetric U hm x u) he l
  rw [compressed_form,inner_self_eq_norm_sq_to_K] at d
  apply Complex.ofReal_injective
  push_cast
  exact d

theorem low_fixed (hN : 2 ≤ N) (hx : 0 < x) (hu : 0 ≤ u)
    {v : band hn .full n} (he : compressed (embed hn .full n) hm x u v = (a:ℂ) • v)
    (hl : a < Variational.first (form hn hm .full x u) + 3*x/64) :
    v.val ∈ invariant hn := by
  intro g
  let z := bandGauge g v - v
  have k : 3*x/64 * ‖z‖^2 ≤ energy (embed hn .full n) hm x u z -
      Variational.first (form hn hm .full x u) * ‖z‖^2 :=
    charged_sector hn hN hm hx hu (embed hn .full n z) (orthogonal_difference hn g v.val)
  rw [show energy (embed hn .full n) hm x u z = a * ‖z‖^2 from band_difference he g,
    ← sub_mul] at k
  by_contra ne
  have h : z ≠ 0 := sub_ne_zero.mpr fun e => ne (congrArg Subtype.val e)
  linarith only [hl,le_of_mul_le_mul_right k (sq_pos_of_pos (norm_pos_iff.mpr h))]

end Poly
end KSVacuum.Physical
