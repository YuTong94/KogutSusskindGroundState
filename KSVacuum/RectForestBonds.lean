import KSVacuum.RectForestGrid
import KSVacuum.TerminalHaar

/-!
# Haar disintegration for the physical space-time bond indexing
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
open Physical

def directions : Fin 3 ≃ Option Axis where
  toFun := ![some .x,some .y,none]
  invFun
    | some .x => 0
    | some .y => 1
    | none => 2
  left_inv := by decide
  right_inv := by decide

variable [NeZero N] [NeZero T]

def bonds (N T : ℕ) [NeZero N] [NeZero T] : Edge N N T ≃ Bond N T where
  toFun e := ((ZMod.finEquiv T).symm e.1.2.2,
    ((ZMod.finEquiv N).symm e.1.1,(ZMod.finEquiv N).symm e.1.2.1),directions e.2)
  invFun e := ((ZMod.finEquiv N e.2.1.1,ZMod.finEquiv N e.2.1.2,ZMod.finEquiv T e.1),
    directions.symm e.2.2)
  left_inv := by intro e; simp
  right_inv := by intro e; simp

def bondField (U : Terminal N T) (e : Edge N N T) := U (bonds N T e)

theorem bond_law : MeasurePreserving bondField (product probability (Bond N T))
    (product probability (Edge N N T)) :=
  (measurePreserving_piCongrLeft (fun _ => probability) (bonds N T)).symm
    (MeasurableEquiv.piCongrLeft (fun _ => GroupQ) (bonds N T))

variable [NeZero n] [NeZero l] (P : Mesh k N N T n n l)

theorem physical_separation :
    MeasurePreserving (fun U : Terminal N T => P.separate (bondField U))
      (product probability (Bond N T)) ((product probability P.Internal).prod
        ((product probability P.Slot).prod (product probability P.Residual))) :=
  (P.separate_haar probability).comp bond_law

end KSVacuum.Haar.Forest.Rect
