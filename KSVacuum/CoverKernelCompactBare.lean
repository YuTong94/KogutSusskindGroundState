import KSVacuum.CoverKernelCompactReference

/-!
# Compact reduction using the ordinary mass and the measured endpoint laws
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

def general_matching (r : GeneralReference e₀ w) :
    (Q).BoxMatching w ht ((e₀).rootFraction (e₀).left) ((e₀).rootFraction (e₀).right) := by
  let := fine_finite hN hm hx le_rfl hδ (by decide : 2 ≤ 2) k
  refine { toTower := r.hierarchy, left := ?_,right := ?_,target := ?_ }
  · intro A hA
    exact ((Q).endpoint_source ht e₀ (e₀).first hA).le.trans (r.source hA).1
  · intro A hA
    exact ((Q).endpoint_source ht e₀ (e₀).last hA).le.trans (r.source hA).2
  intro A D hA hD
  exact (r.target hA hD).trans_eq
    ((Q).endpoint_target ht e₀ (half_pair hN hx hδ ht eq) hA hD).symm

theorem general_bare (short : t ≤ 2)
    (twice : Problem.RegularMass ((Q).spectrum.Z (2*t/x)) (2*t*A) w.E w.B)
    (four : Problem.RegularMass ((Q).spectrum.Z (4*t/x)) (4*t*A) w.E w.B)
    (discarded : (µ 2 k).real Hᶜ ≤ (µ 2 k).real univ * tolerance w x₀)
    (r : GeneralReference e₀ w) :
    (Q).BareBox w x₀ := by
  obtain ⟨l,b⟩ := circle_loss hN hx hδ ht eq h discarded
  exact ⟨t,A,ht,_,_,short,twice,four,l,b,⟨general_matching hN hx hδ ht eq h r⟩⟩

end Microscopic
end KSVacuum.Physical
