import KSVacuum.MicroLocalData
import KSVacuum.MicroLocalFamily

/-!
# Bounds in angle coordinates for a link and a temporally transported link
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Perturbed.Variance.Roots Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}
open Locality

abbrev TripleAngle := Color × Color × Color

def firstAngle (a : Color) := embedL (reprQ (rotate a))

def lastAngle (a : TripleAngle) :=
  embedL (reprQ (rotate a.1 * rotate a.2.1 * (rotate a.2.2)⁻¹))

theorem firstAngle_smooth : ContDiff ℝ ∞ firstAngle := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  have t : FamilyAt z (fun x : Color => rotate x) := FamilyAt.rotation contDiffAt_id
  exact embedL.contDiff.contDiffAt.comp z ((show ContDiffAt ℝ ω _ _ from t).of_le le_top)

theorem lastAngle_smooth : ContDiff ℝ ∞ lastAngle := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  have a : FamilyAt z (fun x : TripleAngle => rotate x.1) := FamilyAt.rotation contDiffAt_fst
  have b : FamilyAt z (fun x : TripleAngle => rotate x.2.1) :=
    FamilyAt.rotation (contDiffAt_fst.comp z contDiffAt_snd)
  have d : FamilyAt z (fun x : TripleAngle => rotate x.2.2) :=
    FamilyAt.rotation (contDiffAt_snd.comp z contDiffAt_snd)
  have q := (a.mul b).mul d.inv
  unfold FamilyAt at q
  exact embedL.contDiff.contDiffAt.comp z (q.of_le le_top)

theorem angle_cost {J : Type} [Fintype J] (u : J) {X : J → Color} (h : ‖X‖ ≤ 1) :
    Costed (fun _ => (1:ℝ)) X (fun Y => Y u) := by
  let L : (J → Color) →L[ℝ] Color := ContinuousLinearMap.proj u
  have d : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v => by
    rw [one_mul]
    exact norm_le_pi_norm v u
  exact (Costed.linear_map L ((norm_le_pi_norm X u).trans h) d).mono
    (fun _ => max_le le_rfl le_rfl)

def three {J : Type} (i j k : J) (X : J → Color) : TripleAngle := (X i,X j,X k)

theorem three_cost {J : Type} [Fintype J] (i j k : J) {X : J → Color} (h : ‖X‖ ≤ 1) :
    Costed (fun _ => (1:ℝ)) X (three i j k) :=
  ((angle_cost i h).prod ((angle_cost j h).prod (angle_cost k h))).mono
    (fun _ => by simp)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
