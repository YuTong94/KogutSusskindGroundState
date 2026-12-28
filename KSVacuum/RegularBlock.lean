import KSVacuum.Curvature

/-!
# Small curvature and agreement of the two block rules

The estimates include a direct bound on the coarse plaquettes. Only the
lower bound on the mean radius needs a smallness hypothesis to normalize.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum
open Axis

theorem avg_sub {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] (f g : ι → E) :
    avg (fun i => f i - g i) = avg f - avg g := by
  rw [avg, Finset.sum_sub_distrib, smul_sub, avg, avg]

theorem norm_avg_sub_le {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ι → E} {p : E} {R : ℝ}
    (h : ∀ i, ‖f i - p‖ ≤ R) : ‖avg f - p‖ ≤ R := by
  have e := norm_avg_le (fun i => f i - p) R h
  rwa [avg_sub, avg_const] at e

theorem Profile.normalize_dist {q : ℍ} (p : Profile) (s : ℍ) (h : 3/5 ≤ ‖q‖) :
    ‖p.normalize q s - q‖ = |1 - ‖q‖| := by
  have hp : 0 < ‖q‖ := by linarith
  rw [p.normalize_high _ _ h, show ‖q‖⁻¹ • q - q = (‖q‖⁻¹ - 1) • q by rw [sub_smul, one_smul],
    norm_smul, Real.norm_eq_abs]
  have e : (‖q‖⁻¹-1)*‖q‖ = 1 - ‖q‖ := by rw [sub_mul, inv_mul_cancel₀ hp.ne', one_mul]
  rw [← e, abs_mul, abs_of_pos hp]

namespace Grid
variable {N K : ℕ} (s : Grid N K)

def length (v : Site) (i : Axis) : ℕ := (s.span v i).toNat

@[simp] theorem length_cast (v : Site) (i : Axis) : (s.length v i : ℤ) = s.span v i :=
  Int.toNat_of_nonneg (s.span_pos v i).le

theorem length_bound (v : Site) (i : Axis) : s.length v i ≤ 2 * s.pitch := by
  have := s.knot_step (index v i)
  have := s.pitch_pos
  unfold length span
  omega

theorem length_uniform {d : ℕ} (h : N = K*d) (v : Site) (i : Axis) :
    s.length v i = d := by rw [length, s.uniform_span h, Int.toNat_natCast]

theorem straight_eq (U : Links) (v : Site) (i : Axis) :
    s.straight U v i = segment U (s.anchor v) i (s.length v i) := by
  rw [straight, ← s.length_cast, line_nat]

theorem span_cross (v : Site) (i : Axis) : s.span (move v i.other 1) i = s.span v i := by
  cases i <;> rfl

def radiusError (δ : ℝ) : ℝ := 4 * (s.pitch : ℝ)^2 * δ

def Regular (δ : ℝ) : Prop := s.radiusError δ ≤ 1/4

variable {U : Links} {δ : ℝ} (hu : Unitary U) (hc : Curvature U δ)

include hu hc in
theorem detour_close (v : Site) (i : Axis) (t : Sample s.pitch) :
    ‖detour U (s.anchor v) i (s.span v i) (offset t) - s.straight U v i‖ ≤ s.radiusError δ := by
  have he := hc.detour_bound hu (s.anchor v) (offset t) i (s.span_pos v i).le
  apply he.trans
  have h1 : (s.span v i : ℝ) ≤ 2 * s.pitch := by
    rw [← s.length_cast, Int.cast_natCast]
    exact_mod_cast s.length_bound v i
  have h2 : ((offset t).1.natAbs : ℝ) + (offset t).2.natAbs ≤ 2*s.pitch := by
    have h := offset_support t
    exact_mod_cast (show (offset t).1.natAbs + (offset t).2.natAbs ≤ 2*s.pitch by omega)
  have hδ := hc.nonneg
  calc
    _ ≤ 2 * (s.pitch : ℝ) * (2*s.pitch*δ) := by gcongr
    _ = _ := by unfold radiusError; ring

include hu hc in
theorem mean_close (v : Site) (i : Axis) :
    ‖s.mean U v i - s.straight U v i‖ ≤ s.radiusError δ := by
  have : NeZero s.pitch := ⟨s.pitch_pos.ne'⟩
  exact norm_avg_sub_le (s.detour_close hu hc v i)

include hu hc in
theorem mean_radius (v : Site) (i : Axis) :
    |1 - ‖s.mean U v i‖| ≤ s.radiusError δ := by
  have e := abs_norm_sub_norm_le (s.straight U v i) (s.mean U v i)
  rw [norm_sub_rev, straight, line_unitary hu] at e
  exact e.trans (s.mean_close hu hc v i)

include hu hc in
theorem mean_lower (hs : s.Regular δ) (v : Site) (i : Axis) : 3/4 ≤ ‖s.mean U v i‖ := by
  linarith [(abs_le.mp ((s.mean_radius hu hc v i).trans hs)).2]

include hu hc in
theorem detour_mean (v : Site) (i : Axis) (t : Sample s.pitch) :
    ‖detour U (s.anchor v) i (s.span v i) (offset t) - s.mean U v i‖ ≤
      2*s.radiusError δ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (s.straight U v i) _).trans
  rw [norm_sub_rev (s.straight U v i)]
  linarith [s.detour_close hu hc v i t, s.mean_close hu hc v i]

include hu hc in
theorem block_agrees (hs : s.Regular δ) (p : Profile) :
    s.block p U = s.block Profile.exactRule U := by
  funext v i
  have hl : 3/5 ≤ ‖s.mean U v i‖ := by linarith [s.mean_lower hu hc hs v i]
  rw [block, block, p.normalize_high _ _ hl, Profile.exactRule.normalize_high _ _ hl]

include hu hc in
theorem block_regular_unitary (hs : s.Regular δ) (p : Profile) : Unitary (s.block p U) := by
  rw [s.block_agrees hu hc hs]
  exact s.block_exact_unitary hu

include hu hc in
theorem block_close (hs : s.Regular δ) (p : Profile) (v : Site) (i : Axis) :
    ‖s.block p U v i - s.straight U v i‖ ≤ 2 * s.radiusError δ := by
  have hl : 3/5 ≤ ‖s.mean U v i‖ := by linarith [s.mean_lower hu hc hs v i]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (s.mean U v i) _).trans
  rw [block, p.normalize_dist _ hl, two_mul]
  exact add_le_add (s.mean_radius hu hc v i) (s.mean_close hu hc v i)

include hu hc in
theorem straight_curvature (v : Site) :
    ‖s.straight U v x * s.straight U (move v x 1) y -
      s.straight U v y * s.straight U (move v y 1) x‖ ≤ s.radiusError δ := by
  have e := hc.rectangle hu (s.anchor v) x y (s.length v x) (s.length v y)
  rw [s.length_cast, s.length_cast, s.anchor_step, s.anchor_step] at e
  simp only [s.straight_eq]
  apply e.trans
  have hx : (s.length v x : ℝ) ≤ 2*s.pitch := by exact_mod_cast s.length_bound v x
  have hy : (s.length v y : ℝ) ≤ 2*s.pitch := by exact_mod_cast s.length_bound v y
  have hδ := hc.nonneg
  calc
    _ ≤ 2 * (s.pitch : ℝ) * (2*s.pitch*δ) := by gcongr
    _ = _ := by unfold radiusError; ring

include hu hc in
theorem block_curvature (hs : s.Regular δ) (p : Profile) :
    Curvature (s.block p U) (36 * (s.pitch : ℝ)^2 * δ) := by
  have b := s.block_regular_unitary hu hc hs p
  have a (v : Site) (i j : Axis) :
      ‖s.block p U v i * s.block p U (move v i 1) j -
        s.straight U v i * s.straight U (move v i 1) j‖ ≤ 4*s.radiusError δ := by
    have hd : ‖s.straight U (move v i 1) j‖ = 1 := line_unitary hu _ _ _
    apply (norm_chain (b v i).le hd.le).trans
    linarith [s.block_close hu hc hs p v i, s.block_close hu hc hs p (move v i 1) j]
  intro v
  rw [plaquette_norm b]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (s.straight U v x * s.straight U (move v x 1) y) _).trans
  apply (add_le_add (a v x y) (norm_sub_le_norm_sub_add_norm_sub _
    (s.straight U v y * s.straight U (move v y 1) x) _)).trans
  rw [norm_sub_rev (s.straight U v y * _)]
  have e := s.straight_curvature hu hc v
  have f := a v y x
  unfold radiusError at *
  linarith

end Grid
end KSVacuum
