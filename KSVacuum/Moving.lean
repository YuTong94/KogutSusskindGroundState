import KSVacuum.ConnectorError

/-!
# Curves of periodic configurations

A motion is required to be on the unit sphere only near the time of
differentiation. This lets the proof iterate even when a distant point of
the curve activates a smoothing cutoff.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum
open Axis

abbrev Curve := ℝ → Links

structure Moving (N : ℕ) (U : Curve) : Prop where
  periodic : ∀ t, Periodic N (U t)
  link : ∀ v i, Motion (fun t => U t v i)

structure GaugeRate (N : ℕ) (φ : Frame) : Prop where
  periodic : Periodic N φ
  skew : ∀ v, Skew (φ v)

theorem GaugeRate.zero (N : ℕ) : GaugeRate N 0 :=
  ⟨fun _ _ => rfl, fun _ => Skew.zero⟩

def tangent (U : Curve) (φ : Frame) : Links :=
  fun v i => velocity (fun t => U t v i) (φ v) (φ (move v i 1))

def lineSpeed (U : Curve) (φ : Frame) (v : Site) (i : Axis) (k : ℤ) : ℝ :=
  ‖velocity (fun t => line (U t) v i k) (φ v) (φ (move v i k))‖

def connectorSpeed (U : Curve) (φ : Frame) (v s : Site) : ℝ :=
  ‖velocity (fun t => connector (U t) v s) (φ v) (φ (v+s))‖

namespace Moving
variable {N : ℕ} {U : Curve} {φ : Frame} (hu : Moving N U)
include hu

theorem unitary : Unitary (U 0) := fun v i => (hu.link v i).unit

theorem tangent_periodic (hg : GaugeRate N φ) : Periodic N (tangent U φ) := by
  intro v i
  funext j
  have he : (fun t => U t (move v i N) j) = (fun t => U t v j) :=
    funext fun t => congrFun (hu.periodic t v i) j
  rw [tangent, he, hg.periodic, move_swap v i j, hg.periodic]
  rfl

theorem on_segment (v : Site) (i : Axis) (n : ℕ) :
    Motion (fun t => segment (U t) v i n) := by
  induction n with
  | zero => exact Motion.one
  | succ n ih =>
    simp only [segment]
    exact ih.mul (hu.link _ _)

theorem on_line (v : Site) (i : Axis) (k : ℤ) : Motion (fun t => line (U t) v i k) := by
  by_cases hk : 0 ≤ k
  · simp only [line, hk, ↓reduceIte]
    exact hu.on_segment _ _ _
  · simp only [line, hk, ↓reduceIte]
    exact (hu.on_segment _ _ _).reverse

theorem on_connector (v s : Site) : Motion (fun t => connector (U t) v s) :=
  (hu.on_line _ _ _).mul (hu.on_line _ _ _)

theorem on_detour (v : Site) (i : Axis) (k : ℤ) (s : Site) :
    Motion (fun t => detour (U t) v i k s) :=
  motion_excursion (hu.on_connector _ _) (hu.on_line _ _ _) (hu.on_connector _ _)

theorem segment_speed (φ : Frame) (v : Site) (i : Axis) (n : ℕ) :
    ‖velocity (fun t => segment (U t) v i n) (φ v) (φ (move v i n))‖ ≤
      ∑ a ∈ Finset.range n, ‖tangent U φ (move v i a) i‖ := by
  induction n with
  | zero => simp [segment, velocity]
  | succ n ih =>
    simp only [segment, Finset.sum_range_succ, Nat.cast_succ]
    have h := (hu.on_segment v i n).velocity_mul_le (hu.link (move v i n) i)
      (φ v) (φ (move v i n)) (φ (move (move v i n) i 1))
    rw [move_move] at h
    apply h.trans
    rw [tangent, move_move]
    exact add_le_add ih le_rfl

theorem segment_energy (φ : Frame) (v : Site) (i : Axis) (n : ℕ) :
    ‖velocity (fun t => segment (U t) v i n) (φ v) (φ (move v i n))‖^2 ≤
      n * ∑ a ∈ Finset.range n, ‖tangent U φ (move v i a) i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (hu.segment_speed φ v i n) 2).trans ?_
  simpa using (Finset.range n).sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ))
    (fun a => ‖tangent U φ (move v i a) i‖)

/-- Start of the underlying positive segment for a signed line. -/
def lineStart (v : Site) (i : Axis) (k : ℤ) := move v i (min k 0)

theorem line_energy (hg : GaugeRate N φ) (v : Site) (i : Axis) (k : ℤ) :
    lineSpeed U φ v i k ^2 ≤
      k.natAbs * ∑ a ∈ Finset.range k.natAbs, ‖tangent U φ (move (lineStart v i k) i a) i‖^2 := by
  unfold lineSpeed lineStart
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    simp only [line_nat, min_eq_right (Int.natCast_nonneg k), move_zero, Int.natAbs_natCast]
    exact hu.segment_energy φ v i k
  · have he : k + ((-k).toNat : ℤ) = 0 := by omega
    simp only [line, hk, ↓reduceIte, min_eq_left (le_of_not_ge hk),
      show k.natAbs = (-k).toNat by omega]
    have hrev := (hu.on_segment (move v i k) i (-k).toNat).velocity_reverse
      (hg.skew (move v i k)) (hg.skew v)
    rw [hrev, Quaternion.norm_star]
    have h := hu.segment_energy φ (move v i k) i (-k).toNat
    rw [move_move, he, move_zero] at h
    exact h

theorem connector_energy (φ : Frame) (v s : Site) :
    connectorSpeed U φ v s ^2 ≤
      2 * (lineSpeed U φ v x s.1 ^2 + lineSpeed U φ (move v x s.1) y s.2 ^2) := by
  have h : connectorSpeed U φ v s ≤
      lineSpeed U φ v x s.1 + lineSpeed U φ (move v x s.1) y s.2 :=
    (hu.on_line v x s.1).velocity_mul_le (hu.on_line (move v x s.1) y s.2)
      (φ v) (φ (move v x s.1)) (φ (v+s))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg (lineSpeed U φ v x s.1 - lineSpeed U φ (move v x s.1) y s.2)]

end Moving

namespace Grid
variable {N K : ℕ} (s : Grid N K) {U : Curve} {φ : Frame}

def output (p : Profile) (V : Curve) : Curve := fun t => s.block p (V t)

def correction (V : Curve) (g : Frame) (v : Site) : ℍ :=
  avg (fun r : Sample s.pitch =>
    generator (fun t => connector (V t) (s.anchor v) (offset r))
      (g (s.anchor v)) (g (s.anchor v + offset r)))

def nextRate (V : Curve) (g : Frame) : Frame :=
  fun v => g (s.anchor v) + s.correction V g v

theorem on_rate (hu : Moving N U) (hg : GaugeRate N φ) : GaugeRate K (s.nextRate U φ) := by
  constructor
  · intro v i
    have e (r : Sample s.pitch) :
        (fun t => connector (U t) (move (s.anchor v) i N) (offset r)) =
        (fun t => connector (U t) (s.anchor v) (offset r)) :=
      funext fun t => connector_periodic (hu.periodic t) _ _ _
    simp only [nextRate, correction, s.anchor_period, ← move_add, hg.periodic _ i, e]
  · intro v
    exact (hg.skew _).add (Skew.average fun _ =>
      (hu.on_connector _ _).skew_generator (hg.skew _) (hg.skew _))

theorem on_mean (hu : Moving N U) (v : Site) (i : Axis) :
    DifferentiableAt ℝ (fun t => s.mean (U t) v i) 0 := by
  have h (r : Sample s.pitch) := hu.on_detour (s.anchor v) i (s.span v i) (offset r)
  exact (pathMean_deriv h).differentiableAt

theorem moving_output (p : Profile) (hu : Moving N U) {δ : ℝ}
    (hc : Curvature (U 0) δ) (hs : s.Regular δ) : Moving K (s.output p U) := by
  refine ⟨fun t => s.block_periodic p (hu.periodic t), fun v i => ?_⟩
  apply p.motion_normalize (fun t => s.straight (U t) v i) (s.on_mean hu v i)
  linarith [s.mean_lower hu.unitary hc hs v i]

def middleEnergy (V : Curve) (g : Frame) (v : Site) (i : Axis) : ℝ :=
  avg (fun r : Sample s.pitch => lineSpeed V g (s.anchor v + offset r) i (s.span v i)^2)

def endEnergy (V : Curve) (g : Frame) (v : Site) : ℝ :=
  avg (fun r : Sample s.pitch => connectorSpeed V g (s.anchor v) (offset r)^2)

theorem tangent_bound (p : Profile) (hu : Moving N U) (hg : GaugeRate N φ) {δ : ℝ}
    (hc : Curvature (U 0) δ) (hs : s.Regular δ) (v : Site) (i : Axis) :
    (1-s.radiusError δ)^2 * ‖tangent (s.output p U) (s.nextRate U φ) v i‖^2 ≤
      (1+4*s.radiusError δ) * (s.middleEnergy U φ v i +
        2*s.radiusError δ * (s.endEnergy U φ v + s.endEnergy U φ (move v i 1))) := by
  have : NeZero s.pitch := ⟨s.pitch_pos.ne'⟩
  let a := s.anchor v
  let w := s.anchor (move v i 1)
  let b := s.span v i
  let f := fun r : Sample s.pitch => fun t => connector (U t) a (offset r)
  let g := fun r : Sample s.pitch => fun t => line (U t) (a+offset r) i b
  let k := fun r : Sample s.pitch => fun t => connector (U t) w (offset r)
  let Y := fun t => s.mean (U t) v i
  have he : Y = pathMean (fun r => excursion (f r) (g r) (k r)) := by
    unfold Y mean pathMean f g k excursion detour w a b
    simp only [s.anchor_step]
  have hY : 3/5 < ‖Y 0‖ := by
    unfold Y
    linarith [s.mean_lower hu.unitary hc hs v i]
  have ht (r : Sample s.pitch) : ‖excursion (f r) (g r) (k r) 0 - Y 0‖ ≤ 2*s.radiusError δ := by
    have e := s.detour_mean hu.unitary hc v i r
    rw [detour, s.anchor_step] at e
    exact e
  have h := normalized_excursion_bound (f := f) (g := g) (k := k)
    (fun r => hu.on_connector a (offset r)) (fun r => hu.on_line (a+offset r) i b)
    (fun r => hu.on_connector w (offset r)) (hg.skew a) (hg.skew w)
    (fun r => hg.skew (a+offset r)) (fun r => hg.skew (w+offset r))
    p (fun t => s.straight (U t) v i) Y he hY ht
  rw [mul_pow, show (2:ℝ)*(2*s.radiusError δ) = 4*s.radiusError δ by ring] at h
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ 1 - s.radiusError δ by unfold Regular at hs; linarith)
      (show 1 - s.radiusError δ ≤ ‖Y 0‖ by
        unfold Y
        linarith [(abs_le.mp (s.mean_radius hu.unitary hc v i)).2]) 2)
    (sq_nonneg _)).trans ?_
  have hc' : s.middleEnergy U φ v i =
      avg (fun r : Sample s.pitch => ‖velocity (g r) (φ (a+offset r)) (φ (w+offset r))‖^2) := by
    simp only [middleEnergy, lineSpeed, move_add, s.anchor_step]
    rfl
  rw [hc']
  exact h

end Grid
end KSVacuum
