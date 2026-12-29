import KSVacuum.VarianceSymmetryDistance
import KSVacuum.VarianceSymmetryShell
import KSVacuum.VarianceSymmetryAdmissible

/-!
# Exponential weighted error for a cover comparison from pointwise finite-label estimates
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {I : Type} {u : Filter I} {j d : ℕ} {α C : ℝ}
  {F : I → Coefficient d} {H : Coefficient d} {G : I → Entries} {A : Entries}

variable {δ E : ℝ} {T : ℕ} {L M : Coefficient d} (v : Energy.Lattice) (q : Slots d)

def differencePrice (α C E : ℝ) :=
  max |E| (2*|C|) * finitePrice 10 (slotPrice (α/4))

theorem differencePrice_nonneg (α C E : ℝ) : 0 ≤ differencePrice α C E :=
  mul_nonneg ((abs_nonneg E).trans (le_max_left ..)) (finitePrice_nonneg ..)

theorem tensor_difference (p : 0 < α) (a : Controlled L α C) (b : Controlled M α C)
    (near : ∀ v q, reach v q ≤ T → |L v q - M v q| ≤ E * exp (-δ*T)) :
    Controlled (L-M) (α/4)
      (max |E| (2*|C|) * exp (-entryRate α δ*T) * slotPrice (α/4) d) := by
  apply controlled_of_finset
  intro v s
  have u : 0 ≤ max |E| (2*|C|) := (abs_nonneg _).trans (le_max_left ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (slot_shell v s (by positivity : 0 < α/4))
    (mul_nonneg u (exp_pos _).le))
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  have t := entry_rate_bound v q p a b (near v q)
  change weight (α/4) v q * |L v q - M v q| ≤ _
  refine (mul_le_mul_of_nonneg_left t (Series.weight_pos (α := α/4) v q).le).trans_eq ?_
  rw [weight,mul_left_comm,← exp_add]
  ring_nf

variable {B : Entries}

theorem EntryClose.difference (h : EntryClose A B T δ E) (p : 0 < α)
    (a : Series.Admissible A α C) (b : Series.Admissible B α C) :
    Series.Admissible (A-B) (α/4) (differencePrice α C E * exp (-entryRate α δ*T)) := by
  intro j d l f
  have u : 0 ≤ max |E| (2*|C|) := (abs_nonneg _).trans (le_max_left ..)
  refine controlled_increase
    (tensor_difference p (a j d l f) (b j d l f) (h j d l f)) ?_
  rw [differencePrice,mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (finitePrice_bound l.orders.2 _) u) (exp_pos _).le

theorem EntryLimit.close [u.NeBot] (h : EntryLimit u G B)
    (a : ∀ᶠ i in u, EntryClose A (G i) T δ E) : EntryClose A B T δ E := by
  intro j d l f v q e
  exact le_of_tendsto ((h j d l f v q).const_sub _).abs
    (a.mono fun _ b => b j d l f v q e)

end KSVacuum.Haar.Forest.Rect.Mesh
