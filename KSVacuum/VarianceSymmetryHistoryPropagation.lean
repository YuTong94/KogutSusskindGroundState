import KSVacuum.VarianceSymmetryHistoryBounds
import KSVacuum.VarianceSymmetryHistoryPromote

/-!
# Exponential errors add in the exact pushforward through one regular step
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ z S W E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

namespace GridMove
variable {h : GridMove U V} (r : h.HistoryStep α A ρ z G F S W)
  {φ : U.Links → ℝ≥0∞} {ψ : V.Links → ℝ≥0∞}
  {x : U.Links} {y : V.Links}

open Set

def expense (U : GridLevel X Y c B β) (z W : ℝ) := W * U.sites * z^4

theorem promote_mono {f g : U.Links → ℝ≥0∞} (a : y ∈ V.good ρ (h.k*z))
    (b : ∀ x ∈ U.good ρ z, f x ≤ g x) :
    h.promote ρ z f y ≤ h.promote ρ z g y := by
  have t (x) : (U.good ρ z).indicator f x ≤ (U.good ρ z).indicator g x := by
    by_cases e : x ∈ U.good ρ z
    · simpa only [indicator_of_mem e] using b x e
    simp only [indicator_of_notMem e,le_refl]
  rw [promote_apply a,promote_apply a]
  exact lintegral_mono fun _ => mul_le_mul_right (t _) _

theorem promote_factor (a : y ∈ V.good ρ (h.k*z)) (R : ℝ) :
    h.promote ρ z (fun x => historyExp R * φ x) y = historyExp R * h.promote ρ z φ y := by
  rw [promote_apply a,promote_apply a,slice,slice,← lintegral_const_mul' _ _ (historyExp_ne R)]
  apply lintegral_congr
  intro x
  rw [indicator_mul_right,mul_left_comm]

include r

theorem HistoryStep.weight_interval (a : y ∈ V.good ρ (h.k*z)) :
    h.promote ρ z (U.weight G z) y ∈ Set.Icc
      (historyExp (S-expense U z W) * V.weight F (h.k*z) y)
      (historyExp (S+expense U z W) * V.weight F (h.k*z) y) := by
  rw [promote_apply a,r.child_eq,h.P.slice_mass h.w y r.measurable (r.domain a)
    r.child.le r.invariant]
  obtain ⟨_,_,n,p,_,b,_⟩ := r.prediction y a
  exact history_interval n p b

theorem HistoryStep.tracked {R : ℝ} (s : U.Tracked ρ z G R E φ) :
    V.Tracked ρ (h.k*z) F (R+S) (E+expense U z W) (h.promote ρ z φ) := by
  refine ⟨r.promote_measurable s.measurable,fun _ t => promote_outside t,?_⟩
  intro y a
  have e := r.weight_interval a
  have l := promote_mono (h := h) a (fun x q => (s.interval x q).1)
  have u := promote_mono (h := h) a (fun x q => (s.interval x q).2)
  rw [promote_factor a] at l u
  constructor
  · rw [show R+S-(E+expense U z W) = (R-E)+(S-expense U z W) by ring,
      historyExp_add,mul_assoc]
    exact (mul_le_mul_right e.1 _).trans l
  rw [show R+S+(E+expense U z W) = (R+E)+(S+expense U z W) by ring,historyExp_add,mul_assoc]
  exact u.trans (mul_le_mul_right e.2 _)

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh
