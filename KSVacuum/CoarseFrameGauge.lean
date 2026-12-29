import KSVacuum.CoarseFrameSection
import KSVacuum.CoarseFrameRadial

/-!
# The global small-link gauge for a sufficiently regular spacetime torus
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

/-- The constant is absolute. Each coordinate length need only exceed six
patch radii, with no divisibility or aspect-ratio hypothesis. The argument
constructs an unnormalized almost parallel quaternion field first. It uses
the four-dimensional ambient space to avoid zeros in a three-dimensional
domain, then projects radially onto the unit quaternions. -/
theorem small_gauge :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N M T D : ℕ} [NeZero N] [NeZero M] [NeZero T] {δ : ℝ}
      (U : Edge N M T → GroupQ), 0 < D → 6*D < N → 6*D < M → 6*D < T →
      (D:ℝ)^2 * δ ≤ 1 → Curvature U δ →
      ∃ g : Vert N M T → GroupQ, ∀ e, dist (changeFrame U g e) 1 ≤ C / D := by
  obtain ⟨L,σ,_,p,k⟩ := nonvanishing
  refine ⟨max 1 (2*L/σ),le_max_left ..,?_⟩
  intro N M T D _ _ _ δ U h a b c s t
  obtain ⟨f,u,v⟩ := k (show Regime D δ U from ⟨h,a,b,c,s,t⟩)
  obtain ⟨g,d⟩ := u.normalize p v
  exact ⟨g,fun e => (d e).trans (div_le_div_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))⟩

end KSVacuum.Haar.Forest.Rect.CoarseFrame
