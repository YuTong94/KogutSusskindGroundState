import KSVacuum.WeakQuotientScheduled
import KSVacuum.WeakQuotientStep

/-!
# Exact star and free row counts of the rectangular one-step chart
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep

open KSVacuum.QuotientVolume KSVacuum.QuotientVolume.Torus
variable (s : FreeStep) {k : ℕ}

variable [NeZero s.parent] [NeZero (s.parentClock k)] [NeZero s.child] [NeZero s.pitch]
    (P : Mesh s.pitch s.child s.child (s.parentClock k * s.pitch)
      s.parent s.parent (s.parentClock k))

omit [NeZero s.child] [NeZero s.pitch] in
theorem stars : Fintype.card P.Star = k*s.cells*s.parent^2 := by
  have t := P.star_count
  simp only [Vert,Fintype.card_prod,ZMod.card] at t
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (by rw [t,parentClock]; ring)

theorem residuals :
    Fintype.card P.Residual = k*s.cells*s.size := by
  have u := P.residual_count
  simp only [Vert,Fintype.card_prod,ZMod.card] at u
  rw [u,size,parentClock]
  simp only [Nat.mul_sub]
  congr 1 <;> ring

theorem labels {α M a b : ℝ} (p : CircleLog.Layer α M a b)
    (q : p.cells = s.cells) (t : p.size = s.size) :
    Nonempty ((CircleLog.Space (Fin p.size) (k*p.cells) × Fin 3) ≃
      (P.Residual × Fin 3)) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp only [CircleLog.Space,Fintype.card_prod,Fintype.card_fin,q,t,s.residuals P]
  ring

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep
