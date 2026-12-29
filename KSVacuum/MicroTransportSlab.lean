import KSVacuum.MicroTransportRegular

/-!
# A common time and radius for the whole short-time slab, in every volume
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}
variable {x : Input N M} {f g : Source N M}

structure Slab (r R c : ℝ) : Prop where
  short : Short r
  radius : 0 < R
  time : 0 < c
  small : c < r
  room : ‖embedL‖ * (2*R + magneticConstant*c^2) < r/4

variable {R c : ℝ}

theorem slabs_exist (u : Short r) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ c in 𝓝[>] (0:ℝ), Slab r R c := by
  have p : 0 < r/4 := div_pos u.pos (by norm_num)
  have a : ∀ᶠ R in 𝓝 (0:ℝ), ‖embedL‖*(2*R) < r/4 :=
    (show Continuous (fun R : ℝ => ‖embedL‖*(2*R)) from by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using p))
  filter_upwards [self_mem_nhdsWithin,a.filter_mono nhdsWithin_le_nhds] with R hr b
  have d : ∀ᶠ c in 𝓝 (0:ℝ), ‖embedL‖*(2*R + magneticConstant*c^2) < r/4 :=
    (show Continuous (fun c : ℝ => ‖embedL‖*(2*R + magneticConstant*c^2))
      from by fun_prop).continuousAt.eventually (gt_mem_nhds (by simpa using b))
  filter_upwards [self_mem_nhdsWithin,d.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds u.pos)] with c hc j k
  exact ⟨u,hr,hc,k,j⟩

theorem Slab.tube (b : Slab r R c) (d : s ∈ Set.Icc 0 c)
    (k : ‖actual Y - actual X‖ ≤ R) : Tube r s X Y := by
  have a := pow_le_pow_left₀ d.1 d.2 2
  have l : ‖embedL‖ * (2*‖actual Y - actual X‖ + magneticConstant*s^2) < r/4 :=
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left k zero_le_two)
      (mul_le_mul_of_nonneg_left a magneticConstant_nonneg)) (norm_nonneg embedL)).trans_lt b.room
  refine interior_of_close ⟨b.short.toSmall,actual_unit _,actual_unit _,?_,?_⟩ b.short l
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg embedL)) l
    linarith only [norm_nonneg (actual Y - actual X),mul_nonneg magneticConstant_nonneg (sq_nonneg s)]
  exact (square_weight N M s).trans_lt
    (pow_lt_pow_left₀ (d.2.trans_lt b.small) d.1 (by norm_num : 2 ≠ 0))

theorem ball_chord (h : Y ∈ Barrier.balls X R) (p : 0 ≤ R) : ‖actual Y - actual X‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg p).mpr fun e => ?_
  change ‖reprQ (Y e) - reprQ (X e)‖ ≤ _
  rw [← Haar.Forest.Rect.dist_repr,dist_comm]
  linarith only [(geodesic_chord (X e) (Y e)).1,(Barrier.balls_iff.mp h e),p]

theorem Slab.on_ball (b : Slab r R c) (d : s ∈ Set.Icc 0 c)
    (k : Y ∈ Barrier.balls X R) : Tube r s X Y :=
  b.tube d (ball_chord k b.radius.le)

end KSVacuum.Physical.MicroEuler
