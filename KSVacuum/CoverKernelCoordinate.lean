import KSVacuum.CoverKernelDuplicate
import KSVacuum.SegmentAverage
import KSVacuum.MorseDensity

/-!
# Repetition commutes with the averaged Hessian, the Morse chart and its inverse
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets
variable {I A Ω : Type} {r : ℕ}

open Coordinates
variable [Fintype I] [Fintype A] [Fintype Ω]
variable {F : Ω → (A → ℝ) → ℝ} {p : Ω → A → Lift I} {v : I → ℝ}

variable [NeZero r]

open Metric
open scoped MatrixOrder
variable [DecidableEq I]
variable {R α c M V L : ℝ} {k : ℕ} {G : Grid I} {H : Grid (Copies I r)}
variable {Q : (I → ℝ) → Mat I} {U : (Copies I r → ℝ) → Mat (Copies I r)}

omit [DecidableEq I] in
theorem averaged_repeat (a : Regular (weighted Q v)) (b : Regular (weighted U (duplicate I r v)))
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, Intertwines Prod.fst (Q (t • v))
      (U (duplicate I r (t • v)))) :
    Intertwines Prod.fst (radial Q v) (radial U (duplicate I r v)) := by
  refine Intertwines.integrate a b fun t ht => ?_
  have e := (h t ht).smul (weight t)
  rw [map_smul] at e
  exact e

theorem repeated_radial (a : Regular (weighted (Coordinates.matrix (action p F)) v))
    (b : Regular (weighted (Coordinates.matrix (repeated r p F)) (duplicate I r v)))
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u, ContDiffAt ℝ 2 (F u) (sample (p u) (t • v))) :
    Intertwines Prod.fst (radial (Coordinates.matrix (action p F)) v)
      (radial (Coordinates.matrix (repeated r p F)) (duplicate I r v)) :=
  averaged_repeat a b (fun t ht => repeated_matrix r (h t ht))

theorem chart_repeat (p : (Q v).PosDef) (q : (U (duplicate I r v)).PosDef)
    (h : Intertwines Prod.fst (Q v) (U (duplicate I r v))) :
    chart U (duplicate I r v) = duplicate I r (chart Q v) :=
  h.root p q v

theorem back_repeat (a : Family G α c M V k R L Q) (b : Family H α c M V k R L U)
    (s : Small V α c M k L R) (t : 0 < R)
    (h : ∀ x ∈ ball 0 R, Intertwines Prod.fst (Q x) (U (duplicate I r x)))
    (w : v ∈ closedBall 0 (2*cutScale V α c M R k)) :
    back (chart U) (closedBall 0 R) (duplicate I r v) =
      duplicate I r (back (chart Q) (closedBall 0 R) v) := by
  obtain ⟨x,y⟩ := a.inner_inverse s t v w
  have l := ball_subset_closedBall x
  have d := duplicate_closed (r:=r) l
  have e := chart_repeat (a.definite l) (b.definite d) (h _ x)
  rw [y] at e
  rw [← e,back_eq (b.inverse s).1 d]

end Sheets

end KSVacuum.Hessian.Cover
