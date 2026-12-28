import KSVacuum.GroundMean
import KSVacuum.PureState

/-!
# Simplicity and the fixed-volume gap of equation (1)

An injective mean on the bottom eigenspace forces a simple eigenvalue.
The result holds both with and without the gauge constraint.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace KSVacuum.Physical
open Haar

variable {N m : ℕ}

namespace Problem
variable (p : Problem N m)

theorem collinear {v : p.State} (hv : v ∈ p.bottom) :
    ∃ c : ℂ, v = c • p.vector 0 := by
  let M := mean p.pos p.j
  have e : M (p.vector 0) ≠ 0 := fun h => p.orth.ne_zero 0 (p.mean_zero p.ground_mem h)
  let c := M v / M (p.vector 0)
  refine ⟨c,sub_eq_zero.mp (p.mean_zero (p.bottom.sub_mem hv
    (p.bottom.smul_mem c p.ground_mem)) ?_)⟩
  change M _ = _
  rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ e,sub_self]

theorem strict : p.level 0 < p.level 1 := by
  apply lt_of_le_of_ne (p.ordered (by decide))
  intro e
  have h : p.vector 1 ∈ p.bottom := by
    intro w
    rw [p.eigen,e]
  obtain ⟨c,hc⟩ := p.collinear h
  have k := p.perp (show 0 < 1 by decide)
  rw [hc,inner_smul_right (𝕜 := ℂ) (p.vector 0) (p.vector 0) c,inner_self_eq_norm_sq_to_K,
    p.unit] at k
  have z : c = 0 := by simpa using k
  rw [z,zero_smul] at hc
  exact p.orth.ne_zero 1 hc

theorem gap_pos : 0 < Variational.gap p.Q := by
  rw [(Variational.spectrum p.diagonal).2.2]
  exact sub_pos.mpr p.strict

theorem positive_ground :
    ∃ v : p.State, v ∈ p.bottom ∧ ‖v‖ = 1 ∧ Nonnegative v ∧
      ∀ᵐ U ∂law N, v.val U ≠ 0 := by
  let v := modulus.act (p.vector 0)
  have h : v ∈ p.bottom := p.abs_mem p.ground_mem
  have e : ‖v‖ = 1 := by
    have k : ‖v.val‖^2 = ‖(p.vector 0).val‖^2 := by
      rw [← amplitude_mass,← amplitude_mass]
      apply integral_congr_ae
      filter_upwards [modulus.act_value (p.vector 0)] with U hu
      unfold v
      rw [hu]
      simp [modulus]
    change ‖v‖^2 = ‖p.vector 0‖^2 at k
    rw [p.unit] at k
    nlinarith [norm_nonneg v]
  exact ⟨v,h,e,abs_positive _,p.unique_continuation h (norm_ne_zero_iff.mp (by rw [e]; norm_num))⟩

end Problem

theorem positive_gap (hn : 0 < N) (hN : 2 ≤ N) (hm : 1 < m) (j : Sector)
    {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) :
    0 < Variational.gap (form hn hm j x u) :=
  (Problem.mk hN hm j x u hx hu).gap_pos

end KSVacuum.Physical
