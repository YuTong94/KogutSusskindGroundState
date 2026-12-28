import KSVacuum.SiteSums

/-!
# Summed derivative estimate for one reduction

A uniform step has leading constant one. The one uneven step costs at
most two in squared norm. Connector and radial corrections are kept
separate from the leading constant.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum
open Axis

theorem siteSum_add (N : ℕ) (f g : Site → ℝ) :
    siteSum N (fun v => f v + g v) = siteSum N f + siteSum N g := by
  simp only [siteSum, Finset.sum_add_distrib]

theorem siteSum_mul (N : ℕ) (c : ℝ) (f : Site → ℝ) :
    siteSum N (fun v => c * f v) = c * siteSum N f := by
  simp only [siteSum, Finset.mul_sum]

theorem siteSum_mono {N : ℕ} {f g : Site → ℝ} (h : ∀ v, f v ≤ g v) :
    siteSum N f ≤ siteSum N g := Finset.sum_le_sum fun _ _ => h _

theorem siteSum_avg {ι : Type*} [Fintype ι] (N : ℕ) (f : Site → ι → ℝ) :
    siteSum N (fun v => avg (f v)) = avg (fun i => siteSum N fun v => f v i) :=
  avg_swap _ (fun v => f (liftSite v))

theorem siteSum_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : Site → ι → ℝ) :
    siteSum N (fun v => ∑ i ∈ s, f v i) = ∑ i ∈ s, siteSum N (fun v => f v i) :=
  Finset.sum_comm

def energy (N : ℕ) (A : Links) := Linear.linkEnergy N A x + Linear.linkEnergy N A y

theorem energy_nonneg (N : ℕ) (A : Links) : 0 ≤ energy N A :=
  add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

namespace Moving
variable {N : ℕ} {U : Curve} {φ : Frame} (hu : Moving N U) (hg : GaugeRate N φ)
include hu hg

theorem periodic_sq (i : Axis) : Periodic N (fun v => ‖tangent U φ v i‖^2) := by
  intro v j
  simp only [hu.tangent_periodic hg v j]

theorem connectorSpeed_periodic (t : Site) : Periodic N (fun v => connectorSpeed U φ v t) := by
  intro v i
  have e : (fun z => connector (U z) (move v i N) t) = (fun z => connector (U z) v t) :=
    funext fun z => connector_periodic (hu.periodic z) v t i
  simp only [connectorSpeed, e, ← move_add, hg.periodic _ i]

end Moving

namespace Grid
variable {N K : ℕ} (s : Grid N K) {U : Curve} {φ : Frame} (hu : Moving N U) (hg : GaugeRate N φ)
include hu hg

theorem sum_middle {L : ℝ} (hl : 0 ≤ L)
    (hb : ∀ v i, (s.length v i : ℝ) ≤ L*s.pitch) (i : Axis) :
    siteSum K (fun v => s.middleEnergy U φ v i) ≤ L * Linear.linkEnergy N (tangent U φ) i := by
  let f := fun v => ‖tangent U φ v i‖^2
  have hp : Periodic N f := hu.periodic_sq hg i
  have hn (v : Site) : 0 ≤ f v := sq_nonneg _
  have hs (v : Site) (t : Sample s.pitch) :
      lineSpeed U φ (s.anchor v + offset t) i (s.span v i)^2 ≤
      L * s.pitch * ∑ a ∈ Finset.range (s.length v i), f (move (s.anchor v + offset t) i a) := by
    have e := hu.segment_energy φ (s.anchor v + offset t) i (s.length v i)
    rw [s.length_cast] at e
    unfold lineSpeed
    simp only [line, ite_eq_left (s.span_pos v i).le]
    exact e.trans (mul_le_mul_of_nonneg_right (hb v i) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  simp only [middleEnergy]
  rw [siteSum_avg]
  refine (avg_mono (fun t => siteSum_mono (N := K) (fun v => hs v t))).trans ?_
  simp only [siteSum_mul, avg_scale, mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.average_segments hp hn i) hl

theorem sum_line (t : Site) (i : Axis) (k : ℤ) (hk : k.natAbs ≤ s.pitch) :
    siteSum K (fun v => lineSpeed U φ (s.anchor v + t) i k^2) ≤
      (s.pitch : ℝ)^2 * Linear.linkEnergy N (tangent U φ) i := by
  let f := fun v => ‖tangent U φ v i‖^2
  have hp : Periodic N f := hu.periodic_sq hg i
  have hn (v : Site) : 0 ≤ f v := sq_nonneg _
  have hslot (a : ℕ) :
      siteSum K (fun v => f (move (Moving.lineStart (s.anchor v + t) i k) i a)) ≤
        siteSum N f := by
    have e (v : Site) : move (Moving.lineStart (s.anchor v + t) i k) i a =
        s.anchor v + move t i (min k 0 + a) := by
      rw [Moving.lineStart, move_move, add_comm (s.anchor v) t, move_add, add_comm]
    simp only [e]
    exact s.sum_shifted_anchors hp hn _
  refine (siteSum_mono (N := K) (fun v => hu.line_energy hg (s.anchor v+t) i k)).trans ?_
  rw [siteSum_mul, siteSum_sum]
  have e := Finset.sum_le_sum (s := Finset.range k.natAbs) fun a _ => hslot a
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (k.natAbs : ℝ))).trans ?_
  rw [← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show (k.natAbs : ℝ) ≤ s.pitch by exact_mod_cast hk) 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem sum_connector (t : Sample s.pitch) :
    siteSum K (fun v => connectorSpeed U φ (s.anchor v) (offset t)^2) ≤
      2*(s.pitch : ℝ)^2 * energy N (tangent U φ) := by
  have e := siteSum_mono (N := K) (fun v => hu.connector_energy φ (s.anchor v) (offset t))
  apply e.trans
  rw [siteSum_mul, siteSum_add]
  have move_x (v : Site) : move v x (offset t).1 = v + ((offset t).1,0) := by
    ext <;> simp [move]
  simp only [move_x]
  have hx := s.sum_line hu hg 0 x _ (offset_support t).1.le
  simp only [add_zero] at hx
  have hy := s.sum_line hu hg ((offset t).1,0) y _ (offset_support t).2.le
  rw [energy, mul_assoc, mul_add ((s.pitch : ℝ)^2)]
  exact mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num : (0 : ℝ) ≤ 2)

theorem sum_end :
    siteSum K (s.endEnergy U φ) ≤ 2*(s.pitch : ℝ)^2 * energy N (tangent U φ) := by
  have : NeZero s.pitch := ⟨s.pitch_pos.ne'⟩
  change siteSum K (fun v => avg (fun t : Sample s.pitch =>
    connectorSpeed U φ (s.anchor v) (offset t)^2)) ≤ _
  rw [siteSum_avg]
  exact (avg_mono (s.sum_connector hu hg)).trans_eq (avg_const _)

theorem end_periodic : Periodic K (s.endEnergy U φ) := by
  intro v i
  have e (t : Site) : connectorSpeed U φ (move (s.anchor v) i N) t =
      connectorSpeed U φ (s.anchor v) t := hu.connectorSpeed_periodic hg t (s.anchor v) i
  simp only [endEnergy, s.anchor_period, e]

theorem sum_tangent (p : Profile) {δ : ℝ} (hc : Curvature (U 0) δ) (hs : s.Regular δ)
    (i : Axis) :
    (1-s.radiusError δ)^2 *
      Linear.linkEnergy K (tangent (s.output p U) (s.nextRate U φ)) i ≤
    (1+4*s.radiusError δ) * (siteSum K (fun v => s.middleEnergy U φ v i) +
      2*s.radiusError δ * (siteSum K (s.endEnergy U φ) + siteSum K (s.endEnergy U φ))) := by
  have e := siteSum_mono (N := K) (s.tangent_bound p hu hg hc hs · i)
  rw [siteSum_mul, siteSum_mul, siteSum_add, siteSum_mul, siteSum_add,
    (s.end_periodic hu hg).sum_move s.pos i 1] at e
  exact e

/-- Before estimating the small scalar loss. L=1 on every uniform step. -/
theorem step_energy (p : Profile) {δ L : ℝ} (hc : Curvature (U 0) δ) (hs : s.Regular δ)
    (hl : 0 ≤ L) (hb : ∀ v i, (s.length v i : ℝ) ≤ L*s.pitch) :
    (1-s.radiusError δ)^2 * energy K (tangent (s.output p U) (s.nextRate U φ)) ≤
    (1+4*s.radiusError δ) * (L + 16*s.radiusError δ*s.pitch^2) * energy N (tangent U φ) := by
  have hδ := hc.nonneg
  have hr : 0 ≤ s.radiusError δ := by unfold radiusError; positivity
  let A := tangent U φ
  have hi (i : Axis) :
      (1-s.radiusError δ)^2 * Linear.linkEnergy K (tangent (s.output p U) (s.nextRate U φ)) i ≤
      (1+4*s.radiusError δ) * (L*Linear.linkEnergy N A i +
        2*s.radiusError δ * (2*(s.pitch : ℝ)^2 * energy N A + 2*(s.pitch : ℝ)^2 * energy N A)) := by
    apply (s.sum_tangent hu hg p hc hs i).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (s.sum_middle hu hg hl hb i) (mul_le_mul_of_nonneg_left
      (add_le_add (s.sum_end hu hg) (s.sum_end hu hg)) (by positivity))
  rw [energy, mul_add]
  apply (add_le_add (hi x) (hi y)).trans
  unfold energy A
  exact le_of_eq (by ring)

end Grid
end KSVacuum
