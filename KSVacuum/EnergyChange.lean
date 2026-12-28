import KSVacuum.GroundResolvent

/-!
# Finite differences of the simple lowest eigenvalue

The mixed matrix element uses the projected ground vector at the
other parameter, so no continuous choice of phases is required.
-/

noncomputable section
open Filter Set Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Adiabatic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H K : E →L[ℂ] E} {a b g : ℝ} {v w : E}

def entry (v : E) (H : E →L[ℂ] E) (w : E) := (⟪v,H w⟫_ℂ).re

theorem entry_scale (v : E) (H : E →L[ℂ] E) (w : E) (s : ℝ) :
    entry v (s • H) w = s * entry v H w := by
  rw [entry,smul_apply,← Complex.coe_smul,inner_smul_right,Complex.mul_re]
  simp [entry]

theorem entry_unit_bound (H : E →L[ℂ] E) (h : ‖v‖ = 1) :
    ‖entry v H v‖ ≤ ‖H‖ := by
  have k := (norm_inner_le_norm (𝕜 := ℂ) v (H v)).trans
    (mul_le_mul_of_nonneg_left (H.le_opNorm v) (norm_nonneg v))
  rw [h,mul_one,one_mul] at k
  rw [entry,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans k

namespace IsGround
variable (h : IsGround H a g v)
include h

theorem entry_eq : entry v H v = a := by
  rw [entry,h.eigen,inner_smul_right,inner_self_eq_norm_sq_to_K,h.unit]
  simp

theorem left (z : E) : ⟪v,H z⟫_ℂ = (a:ℂ) * ⟪v,z⟫_ℂ := by
  have e : ⟪H v,z⟫_ℂ = ⟪v,H z⟫_ℂ := h.symm _ _
  rw [← e,h.eigen,inner_smul_left,Complex.conj_ofReal]

theorem mixed_change (k : IsGround K b g w) :
    entry v (K-H) (line w v) = (b-a) * (⟪v,line w v⟫_ℂ).re := by
  have e : K (line w v) = (b:ℂ) • line w v := by
    have r : center K b (line w v) = 0 := DFunLike.congr_fun k.killed v
    rw [center_apply] at r
    exact sub_eq_zero.mp r
  rw [entry,sub_apply,inner_sub_right,h.left,e,inner_smul_right,
    ← sub_mul,← Complex.ofReal_sub,Complex.mul_re]
  simp

theorem upper_diff (k : IsGround K b g w) : b-a ≤ ‖K-H‖ := by
  have l : b ≤ entry v K v := by simpa only [entry,h.unit,one_pow,mul_one] using k.lower v
  have e : entry v (K-H) v = entry v K v - a := by
    rw [← h.entry_eq,entry,sub_apply,inner_sub_right,Complex.sub_re]
    rfl
  exact (sub_le_sub l (le_refl a)).trans
    (e.ge.trans ((le_abs_self _).trans (entry_unit_bound (K-H) h.unit)))

theorem energy_lipschitz (k : IsGround K b g w) : ‖b-a‖ ≤ ‖K-H‖ := by
  rw [Real.norm_eq_abs,abs_sub_le_iff]
  exact ⟨h.upper_diff k,(k.upper_diff h).trans_eq (norm_sub_rev _ _)⟩

end IsGround

variable {A : ℝ → E →L[ℂ] E} {a : ℝ → ℝ} {v : ℝ → E} {S : Set ℝ} {t : ℝ}

theorem energy_continuous (f : ∀ y ∈ S, IsGround (A y) (a y) g (v y))
    (ht : t ∈ S) (hA : ContinuousWithinAt A S t) : ContinuousWithinAt a S t := by
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_iff_dist_tendsto_zero.mp hA)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [dist_eq_norm,dist_eq_norm]
  exact (f t ht).energy_lipschitz (f y hy)

end KSVacuum.Adiabatic
