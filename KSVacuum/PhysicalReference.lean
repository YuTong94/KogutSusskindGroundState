import KSVacuum.ReferenceHistory
import KSVacuum.CircleEndpoints

/-!
# Assemble the two physical regular-history comparisons for a slab
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Physical
open Haar Transfer Bands TimeRing

variable {N m n k : ℕ} {x x₀ X δ t A : ℝ} {hm : 1 < m} {w : Costs}

namespace Microscopic
open Projection

variable (hN : 2 ≤ N) (hx : 0 < x) (hδ : 0 < δ) (ht : 0 < t)
local notation "Q" => physicalProblem hN hm hx (le_rfl : (0:ℝ) ≤ 0)
local notation "µ" => fineLaw hN hm hx (le_rfl : (0:ℝ) ≤ 0) hδ

variable (eq : duration k δ = t/x) {H : Set (Fine N 2 k)} (h : MeasurableSet H)
local notation "e₀" => ends (hm := hm) hN hx hδ ht eq h

def circle_matching (r : Reference e₀ w) :
    (Q).BoxMatching w ht ((e₀).rootFraction (e₀).left) ((e₀).rootFraction (e₀).right) := by
  let := fine_finite hN hm hx le_rfl hδ (by decide : 2 ≤ 2) k
  refine { toTower := r.tower, left := ?_,right := ?_,target := ?_ }
  · intro A hA
    exact ((Q).endpoint_source ht e₀ (e₀).first hA).le.trans (r.source hA).1
  · intro A hA
    exact ((Q).endpoint_source ht e₀ (e₀).last hA).le.trans (r.source hA).2
  intro A D hA hD
  exact (r.target hA hD).trans_eq
    ((Q).endpoint_target ht e₀ (half_pair hN hx hδ ht eq) hA hD).symm

/-- The first stopping scale supplies two terminal actions with a
common scalar. The second supplies a rare-failure event and a
descending comparison of reference measures. -/
structure Compact (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x) (w : Costs) (x₀ : ℝ) where
  δ : ℝ
  hδ : 0 < δ
  t : ℝ
  ht : 0 < t
  short : t ≤ 2
  k : ℕ
  eq : duration k δ = t/x
  A : ℝ
  twice : First (fineLaw hN hm hx le_rfl hδ 2 k) (2*t*A) w.E w.B
  four : First (fineLaw hN hm hx le_rfl hδ 4 k) (4*t*A) w.E w.B
  H : Set (Fine N 2 k)
  meas : MeasurableSet H
  discarded : (fineLaw hN hm hx le_rfl hδ 2 k).real Hᶜ ≤
    (fineLaw hN hm hx le_rfl hδ 2 k).real univ * tolerance w x₀
  ref : Reference (ends (hm := hm) hN hx hδ ht eq meas) w

theorem Compact.bare (d : Compact hN hm hx w x₀) : (Q).BareBox w x₀ := by
  obtain ⟨l,r⟩ := circle_loss hN hx d.hδ d.ht d.eq d.meas d.discarded
  refine ⟨d.t,d.A,d.ht,_,_,d.short,?_,?_,l,r,
    ⟨circle_matching hN hx d.hδ d.ht d.eq d.meas d.ref⟩⟩
  · exact first_trace hN hx d.hδ (by decide : 2 ≤ 2)
      (by rw [d.eq,mul_div_assoc]; norm_num) d.twice
  exact first_trace hN hx d.hδ (by decide : 2 ≤ 4)
    (by rw [d.eq,mul_div_assoc]; norm_num) d.four

end Microscopic
end KSVacuum.Physical
