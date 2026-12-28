import KSVacuum.SlabHalfWeight

/-!
# Joint space and time decay by interpolation
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t ε δ : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ}

def timeRate (B : ℝ) := -log (decayRate B)/2
def jointBound (B : ℝ) := 30 * compareCost B * inverseBound B

theorem timeRate_pos (B : ℝ) : 0 < timeRate B := by
  obtain ⟨p,q⟩ := decay_range B
  exact half_pos (neg_pos.mpr (log_neg p q))

theorem timeRate_sq (B : ℝ) (n : ℕ) :
    exp (-timeRate B * n)^2 = decayRate B ^ n := by
  rw [sq,← exp_add,show -timeRate B * n + -timeRate B * n = n * log (decayRate B)
    by unfold timeRate; ring,exp_natCast_mul,exp_log (decay_range B).1]

theorem joint_ge (B : ℝ) : 6*inverseBound B ≤ jointBound B := by
  unfold jointBound
  exact mul_le_mul_of_nonneg_right (by linarith [compare_ge B]) (inverse_nonneg B)

theorem joint_nonneg (B : ℝ) : 0 ≤ jointBound B :=
  (mul_nonneg (by norm_num) (inverse_nonneg B)).trans (joint_ge B)

omit [NeZero N] in
theorem profile_pos (k : ℕ) {β : ℝ} (hp : 0 ≤ β) (z x : ZMod N × ZMod N) :
    0 ≤ profile k β z x :=
  mul_nonneg (by positivity) ((PlaneGrid N).nonneg _ _)

theorem half_weight (z : ZMod N × ZMod N) (β : ℝ) (u : System N m) :
    ‖(weights g f (β/2) z m).up u‖^2 ≤ ‖u‖ * ‖(weights g f β z m).up u‖ := by
  have e : profile k (β/2) z = fun x => profile k β z x/2 := by
    ext x
    unfold profile
    ring
  unfold weights coarseProfile
  rw [e]
  exact half_system u _ (fun i => profile k β z (anchor g f N i))

include h p' in
theorem spacetime (hc : 0 < c) (e : scale c ≤ B) (z : ZMod N × ZMod N)
    (b : System N m) (σ : ℝ) (d : Fin T) :
    ‖(weights g f (spatialRate B/2) z m).up (coefficient σ d (solution h p' hc e b))‖ ≤
      jointBound B * exp (-timeRate B * timeDistance d) *
        forceSize ((weights g f (spatialRate B) z m).up b) := by
  let w := weights g f (spatialRate B) z m
  have bp := spatialRate_pos ((scale_pos hc).trans_le e)
  have x : ‖b‖ ≤ forceSize (w.up b) :=
    scale_system b (profile_pos k bp.le z) (fun _ => profile_pos k bp.le z _)
  have y := (norm_nonneg _).trans x
  have j := joint_nonneg B
  have r := (decay_range B).1
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) y)
  apply (half_weight z (spatialRate B) _).trans
  have s := (spatial_time h p' hc e z b σ d).trans (mul_le_mul_of_nonneg_right (joint_ge B) y)
  have t := (temporal_decay h p' hc e b σ d).trans
    (mul_le_mul_of_nonneg_left x (mul_nonneg j (pow_nonneg r.le _)))
  apply (mul_le_mul t s (norm_nonneg _) ((norm_nonneg _).trans t)).trans
  rw [mul_pow,mul_pow,timeRate_sq]
  change jointBound B * _ * forceSize (w.up b) * (jointBound B * forceSize (w.up b)) ≤ _
  unfold w
  exact le_of_eq (by unfold weights; ring)

end KSVacuum.Uneven.Slab
