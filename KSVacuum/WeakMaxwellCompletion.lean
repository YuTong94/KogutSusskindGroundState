import KSVacuum.WeakMaxwellTranslate
import KSVacuum.WeakQuotientActual

/-!
# Completing the square for the physical twisted section with the exact blocking factor
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Haar.Forest.Rect Haar.Forest.Rect.TreeChart.Twisted
open KSVacuum.QuotientVolume.Circle KSVacuum.QuotientVolume.Star
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
variable {P : Mesh d N N (S*d) M M S} {K : Type} [Fintype K]
variable {p q : ℕ} {g f : Uneven.AxisMap p} {u v : Uneven.AxisMap q}
    {c C : ℝ} {D : Responses g f c} {E : Responses u v c}
variable (h : Aligned P) (Ω : GroupQ) (label : K ≃ Aligned.FreeSlots P)
  (clock : ∀ i : ℤ, P.time.axis.t i = i*d) (s : PeriodicStep P D E C)

include s

theorem Aligned.completed_inverse (b : ℝ) :
    ∃ R : Angles (NeZero.pos M) S → (K → ℝ), Measurable R ∧
      ∀ (y : Angles (NeZero.pos M) S) (z : K → ℝ),
      F (NeZero.pos N) D b Ω ((h.quotient Ω label clock).symm (y,z)) =
        F (NeZero.pos M) E (d*b) Ω y +
          circleCost D Ω ((h.physical Ω label).U d (NeZero.pos d) (z-R y))/b := by
  let a := h.actual Ω label clock
  obtain ⟨R,m,e⟩ := measurable_translation Ω a s (h.free_add Ω label)
  refine ⟨R,m,fun y z => ?_⟩
  have u := prices (p := b) (e y z)
  rw [← representative_energy,← representative_energy,Aligned.quotient,a.lift,
    advance_cycle,rotate_cycle,section_total Ω s.child]
  exact u

theorem Aligned.completion (b : ℝ) :
    ∃ R : Angles (NeZero.pos M) S → (K → ℝ), Measurable R ∧
      ∀ z, let w := h.quotient Ω label clock z
           F (NeZero.pos N) D b Ω z = F (NeZero.pos M) E (d*b) Ω w.1 +
             total D Ω (fromCircle ((h.physical Ω label).U d (NeZero.pos d)
               (w.2 - R w.1))) / b := by
  obtain ⟨R,m,e⟩ := h.completed_inverse Ω label clock s b
  refine ⟨R,m,fun z => ?_⟩
  have t := e (h.quotient Ω label clock z).1 (h.quotient Ω label clock z).2
  rw [Prod.mk.eta,MeasurableEquiv.symm_apply_apply] at t
  exact t

end KSVacuum.QuotientVolume.Torus
