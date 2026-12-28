import KSVacuum.Average
import KSVacuum.Flat
import KSVacuum.Grid

/-!
# Quaternion blocking

The same reduction covers the exact rule with a straight-path fallback
and every allowed smoothing. No assumption of unit length is needed for
covariance. The equality of windings for flat inputs uses unitarity.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum

/-- Radial denominator. The zero case selects the straight transport. -/
structure Profile where
  denom : ℝ → ℝ
  ge : ∀ t, 0 ≤ t → t ≤ denom t
  high : ∀ t, 3/5 ≤ t → denom t = t

namespace Profile

def exactRule : Profile := ⟨id, fun _ _ => le_rfl, fun _ _ => rfl⟩

def clipped : Profile := ⟨fun t => max (1/2) t, fun _ _ => le_max_right _ _,
  fun _ h => max_eq_right (by linarith)⟩

def normalize (p : Profile) (q straight : ℍ) : ℍ :=
  if p.denom ‖q‖ = 0 then straight else (p.denom ‖q‖)⁻¹ • q

theorem normalize_high (p : Profile) (q straight : ℍ) (h : 3/5 ≤ ‖q‖) :
    p.normalize q straight = ‖q‖⁻¹ • q := by
  rw [normalize, p.high _ h, ite_eq_right (by linarith : ‖q‖ ≠ 0)]

theorem normalize_unit (p : Profile) {q : ℍ} (hq : ‖q‖ = 1) (straight : ℍ) :
    p.normalize q straight = q := by
  rw [p.normalize_high _ _ (by linarith), hq, inv_one, one_smul]

theorem normalize_twist (p : Profile) {g : Frame} (hg : IsFrame g)
    (v w : Site) (q straight : ℍ) :
    p.normalize (twist g v w q) (twist g v w straight) =
      twist g v w (p.normalize q straight) := by
  unfold normalize
  rw [twist_norm hg]
  split
  · rfl
  · rw [twist_smul]

theorem normalize_ball (p : Profile) (q straight : ℍ) (hs : ‖straight‖ ≤ 1) :
    ‖p.normalize q straight‖ ≤ 1 := by
  rw [normalize]
  split
  · exact hs
  · rename_i h
    have hd := p.ge ‖q‖ (norm_nonneg q)
    have hp := lt_of_le_of_ne ((norm_nonneg q).trans hd) (Ne.symm h)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hp, mul_one]
    exact hd

theorem exactRule_unit (q straight : ℍ) (hs : ‖straight‖ = 1) :
    ‖exactRule.normalize q straight‖ = 1 := by
  unfold normalize
  split
  · exact hs
  · rename_i h
    change ‖q‖ ≠ 0 at h
    change ‖‖q‖⁻¹ • q‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ h]

end Profile

theorem line_ball {U : Links} (h : Ball U) (v : Site) (i : Axis) (a : ℤ) :
    ‖line U v i a‖ ≤ 1 := by
  unfold line
  split
  · exact segment_ball h _ _ _
  · rw [Quaternion.norm_star]
    exact segment_ball h _ _ _

namespace Grid
variable {N K : ℕ} (s : Grid N K)

/-- Mean transport for one link, before radial normalization. -/
def mean (U : Links) (v : Site) (i : Axis) : ℍ :=
  avg (fun t : Sample s.pitch => detour U (s.anchor v) i (s.span v i) (offset t))

def straight (U : Links) (v : Site) (i : Axis) : ℍ :=
  line U (s.anchor v) i (s.span v i)

def block (p : Profile) (U : Links) : Links :=
  fun v i => p.normalize (s.mean U v i) (s.straight U v i)

theorem mean_gauge {g : Frame} (hg : IsFrame g) (U : Links) (v : Site) (i : Axis) :
    s.mean (gauge g U) v i =
      twist g (s.anchor v) (s.anchor (move v i 1)) (s.mean U v i) := by
  simp only [mean, detour_gauge hg, s.anchor_step, avg_twist]

theorem block_gauge (p : Profile) {g : Frame} (hg : IsFrame g) (U : Links) :
    s.block p (gauge g U) = gauge (g ∘ s.anchor) (s.block p U) := by
  funext v i
  rw [block, s.mean_gauge hg, straight, line_gauge hg, s.anchor_step, p.normalize_twist hg]
  rfl

theorem periodic_frame {g : Frame} (h : Periodic N g) : Periodic K (g ∘ s.anchor) := by
  intro v i
  rw [Function.comp_apply, s.anchor_period, h]
  rfl

theorem block_periodic (p : Profile) {U : Links} (h : Periodic N U) :
    Periodic K (s.block p U) := by
  intro v i
  funext j
  simp only [block, mean, straight, s.span_period, s.anchor_period,
    line_periodic h, detour_periodic h]

theorem block_ball (p : Profile) {U : Links} (h : Ball U) : Ball (s.block p U) :=
  fun _ _ => p.normalize_ball _ _ (line_ball h _ _ _)

theorem block_exact_unitary {U : Links} (h : Unitary U) :
    Unitary (s.block Profile.exactRule U) :=
  fun _ _ => Profile.exactRule_unit _ _ (line_unitary h _ _ _)

theorem mean_of_flat {U : Links} (h : Unitary U) (hf : Flat U) (v : Site) (i : Axis) :
    s.mean U v i = s.straight U v i := by
  have d := development_develops h hf
  have he (t : Sample s.pitch) :
      detour U (s.anchor v) i (s.span v i) (offset t) = s.straight U v i := by
    apply cancel_unit_left (development_isFrame h (s.anchor v))
    rw [straight, d.detour_eq h, d.line_eq h]
  have : NeZero s.pitch := ⟨s.pitch_pos.ne'⟩
  simp only [mean, he, avg_const]

theorem block_of_flat (p : Profile) {U : Links} (h : Unitary U) (hf : Flat U)
    (v : Site) (i : Axis) : s.block p U v i = s.straight U v i := by
  rw [block, s.mean_of_flat h hf, straight, p.normalize_unit (line_unitary h _ _ _)]

theorem block_flat_unitary (p : Profile) {U : Links} (h : Unitary U) (hf : Flat U) :
    Unitary (s.block p U) := by
  intro v i
  rw [s.block_of_flat p h hf]
  exact line_unitary h _ _ _

theorem block_develops (p : Profile) {U : Links} {g : Frame} (h : Unitary U)
    (hg : IsFrame g) (d : Develops U g) : Develops (s.block p U) (g ∘ s.anchor) := by
  intro v i
  rw [s.block_of_flat p h (d.flat hg), straight, Function.comp_apply, d.line_eq h, s.anchor_step]
  rfl

theorem block_flat (p : Profile) {U : Links} (h : Unitary U) (hf : Flat U) :
    Flat (s.block p U) :=
  (s.block_develops p h (development_isFrame h) (development_develops h hf)).flat
    (fun _ => development_isFrame h _)

theorem block_winding (p : Profile) {U : Links} (h : Unitary U) (hf : Flat U)
    (i : Axis) : winding (s.block p U) K i = winding U N i := by
  have d := development_develops h hf
  have e := (s.block_develops p h (development_isFrame h) d).segment_eq 0 i K
  simpa only [Function.comp_apply, s.anchor_period, s.anchor_zero, ← d.segment_eq,
    development_origin, one_mul, winding] using e

end Grid

namespace Plan

def reduce {N M : ℕ} (r : Plan N M) (p : Profile) (U : Links) : Links :=
  match r with
  | .done => U
  | .step s tail => tail.reduce p (s.block p U)

variable {N M : ℕ} (r : Plan N M) (p : Profile) {U : Links}

theorem reduce_ball (h : Ball U) : Ball (r.reduce p U) := by
  induction r generalizing U with
  | done => exact h
  | step s tail ih => exact ih (s.block_ball p h)

theorem reduce_exact_unitary (h : Unitary U) : Unitary (r.reduce Profile.exactRule U) := by
  induction r generalizing U with
  | done => exact h
  | step s tail ih => exact ih (s.block_exact_unitary h)

theorem reduce_periodic (h : Periodic N U) : Periodic M (r.reduce p U) := by
  induction r generalizing U with
  | done => exact h
  | step s tail ih => exact ih (s.block_periodic p h)

def period (U : Links) (i : Axis) := winding (r.reduce p U) M i

theorem period_ball (h : Ball U) (i : Axis) : ‖r.period p U i‖ ≤ 1 :=
  segment_ball (r.reduce_ball p h) _ _ _

theorem period_gauge {g : Frame} (hg : IsFrame g) (gp : Periodic N g) (U : Links)
    (i : Axis) : r.period p (gauge g U) i = twist g 0 0 (r.period p U i) := by
  induction r generalizing U g with
  | done => exact winding_gauge hg gp U i
  | step s tail ih =>
    change tail.period p (s.block p (gauge g U)) i =
      twist g 0 0 (tail.period p (s.block p U) i)
    rw [s.block_gauge p hg, ih (g := g ∘ s.anchor) (fun _ => hg _) (s.periodic_frame gp)]
    simp only [twist, Function.comp_apply, s.anchor_zero]

theorem period_of_flat (h : Unitary U) (hf : Flat U) (i : Axis) :
    r.period p U i = winding U N i := by
  induction r generalizing U with
  | done => rfl
  | step s tail ih =>
    exact (ih (s.block_flat_unitary p h hf) (s.block_flat p h hf)).trans
      (s.block_winding p h hf i)

end Plan
end KSVacuum
