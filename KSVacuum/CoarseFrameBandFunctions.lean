import KSVacuum.CoarseFrameBandVisible
import KSVacuum.CoarseFrameBandCore
import KSVacuum.CoarseFrameBandInsert

/-!
# Continuous child readout functions on the pinned scalar and gauge products
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.Band

open Atlas
variable {k n m l r R N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh k N M T n m l) (w : Window k)
open Neumann MeasureTheory

abbrev rightAux (r : ℕ) := visible P r true
def leftAux (r : ℕ) (i : Neumann.Free (rightAux P r)) : Prop := visible P r false i.val

abbrev LeftGauge (r : ℕ) := Pins (leftAux P r) → GroupQ
abbrev RightGauge (r : ℕ) := Pins (rightAux P r) → GroupQ

def leftFunction (r : ℕ) (B : Edge n m l → GroupQ)
    (t : (Pins (leftPins P r) → ℝ) × LeftGauge P r) : Index N M r → GroupQ :=
  localField P w B (insertLeft (rightPins P r) (leftPins P r) 0 t.1,
    insertLeft (rightAux P r) (leftAux P r) 1 t.2) ∘ read N M T r false

def rightFunction (r : ℕ) (B : Edge n m l → GroupQ)
    (t : (Pins (rightPins P r) → ℝ) × RightGauge P r) : Index N M r → GroupQ :=
  localField P w B (insertRight (rightPins P r) 0 t.1,
    insertRight (rightAux P r) 1 t.2) ∘ read N M T r true

theorem left_meas (r : ℕ) {B : Edge n m l → GroupQ} (b : Curvature B w.parent) :
    Measurable (leftFunction P w r B) := by
  apply Continuous.measurable
  refine continuous_pi fun i => (continuous_apply (read N M T r false i)).comp ?_
  exact (localField_cont P w b).comp
    (((insertLeft_cont _ _ _).comp continuous_fst).prodMk
      ((insertLeft_cont _ _ _).comp continuous_snd))

theorem right_meas (r : ℕ) {B : Edge n m l → GroupQ} (b : Curvature B w.parent) :
    Measurable (rightFunction P w r B) := by
  apply Continuous.measurable
  refine continuous_pi fun i => (continuous_apply (read N M T r true i)).comp ?_
  exact (localField_cont P w b).comp
    (((insertRight_cont _ _).comp continuous_fst).prodMk
      ((insertRight_cont _ _).comp continuous_snd))

end KSVacuum.Haar.Forest.Rect.Mesh.Band
