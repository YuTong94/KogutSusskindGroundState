import KSVacuum.CoverKernelReflectMarked
import KSVacuum.CoverKernelReflectPhysical

/-!
# Marked mass under cyclic changes of the transfer direction
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M T : ℕ}

def eastView (U : Edge N M T → GroupQ) : Edge M T N → GroupQ :=
  relabel (rollEdges N M T) U

def northView (U : Edge N M T → GroupQ) : Edge T N M → GroupQ :=
  eastView (eastView U)

theorem east_measurable : Measurable (@eastView N M T) :=
  (relabel (rollEdges N M T)).measurable

theorem north_measurable : Measurable (@northView N M T) :=
  east_measurable.comp east_measurable

variable [NeZero N] [NeZero M] [NeZero T]

theorem roll_marked (A B C : Crossing) (F : (Edge M T N → GroupQ) → ℝ) :
    markedMass (bareStep C (walls A B)) (F ∘ eastView) =
      markedMass (bareStep A (walls B C)) F := by
  unfold markedMass
  rw [← (relabel_law (rollEdges N M T)).integral_comp'
    (fun V => F V * torus (bareStep A (walls B C)) V)]
  apply integral_congr_ae
  filter_upwards with U
  rw [← lattice_torus,← lattice_torus,roll_product]
  rfl

variable {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (h : a*s ≤ 1)

def eastKernel := bareStep (N := M) (M := T)
  (timeFace ha hs h) (walls (timeFace ha hs h) (spaceFace ha hs))

def northKernel := bareStep (N := T) (M := N)
  (timeFace ha hs h) (walls (spaceFace ha hs) (timeFace ha hs h))

theorem east_marked (F : (Edge M T N → GroupQ) → ℝ) :
    markedMass (magneticStep a s spatialPotential) (F ∘ eastView) =
      markedMass (eastKernel ha hs h) F := by
  rw [← physical_bare ha hs h]
  exact roll_marked _ _ _ F

theorem north_marked (F : (Edge T N M → GroupQ) → ℝ) :
    markedMass (magneticStep a s spatialPotential) (F ∘ northView) =
      markedMass (northKernel ha hs h) F := by
  change markedMass _ ((F ∘ eastView) ∘ eastView) = _
  rw [← physical_bare ha hs h,roll_marked,roll_marked]
  rfl

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
