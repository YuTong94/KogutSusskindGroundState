import KSVacuum.CompactEnergy

/-!
# The zero band consists of constants

In particular the full electric Poincaré constant is at least 3/4.
-/

noncomputable section
open Finset Module
open scoped InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar Test

variable {N : ℕ} {hn : 0 < N} {j : Sector}
attribute [local instance] complete

theorem constant_mem (N : ℕ) : one N ∈ space N 0 := of_cut (one_mem _ _)

theorem zero_band (N : ℕ) : space N 0 = Submodule.span ℂ {one N} := by
  refine (Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (constant_mem N))) ?_).symm
  have h : one N ≠ 0 := norm_ne_zero_iff.mp (by rw [one_unit]; norm_num)
  rw [finrank_span_singleton h]
  simpa using dimension N 0

theorem zero_coefficient {v : Hilbert N} (h : v ∈ space N 0) :
    ∃ c : ℂ, c • one N = v := Submodule.mem_span_singleton.mp ((zero_band N) ▸ h)

theorem poincare (v : States hn j) (h : ⟪one N,v.val⟫_ℂ = 0) :
    3/4 * ‖v‖^2 ≤ casimir v := by
  have k : v.val ∈ (space N 0)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro u hu
    obtain ⟨c,rfl⟩ := zero_coefficient hu
    rw [inner_smul_left,h,mul_zero]
  rw [← show weight (0+1) = 3/4 by norm_num [weight]]
  exact sector_floor k

theorem variation_zero (v : States hn j) :
    3/4 * ‖v.val - proj N 0 v.val‖^2 ≤ casimir v := by
  have e : weight (0+1) = 3/4 := by norm_num [weight]
  erw [← e,proj,projected 0 (asFull v)]
  exact estimate 0 (asFull v)

end KSVacuum.Physical.Poly
