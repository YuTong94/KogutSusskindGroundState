import KSVacuum.CoverKernelReflectArrange
import KSVacuum.CoverKernelReflectLong

/-!
# All three physical comparison inequalities for disjoint oriented strips
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Cut

variable {I : Type} [Fintype I] {N M T t m w : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero t] [NeZero m]
  {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (h : 36*(a*s) ≤ 1)
  (E : Cut t (2*m) (fun _ => w))

include ha hs h

theorem time_slot {x : I → ZMod T} (g : ((2*m:ℕ):ℝ) ≤ (T:ℝ)/(w+1))
    (p : Function.Injective (fun u : I × Fin (w+1) => x u.1 + ↑u.2.val))
    (r : I → Bool) (F : Strip N M w → ℝ) (b : BoundedMark F) :
    markedMass (kernelLimit a s spatialPotential) (slot x r F) ≤
      markedMass (kernelLimit a s spatialPotential) (E.test (alternate F)) ^
        ((Fintype.card I:ℝ)/((2*m:ℕ):ℝ)) *
      Z N M T a s ^ (1 - (Fintype.card I:ℝ)/((T:ℝ)/(w+1))) := by
  obtain ⟨J,v,o,D,c,q⟩ := Sparse.arrange p r F
  have d := D.time_long ha hs h E g F b
  rw [c,q] at d
  exact d

theorem east_slot {x : I → ZMod N} (g : ((2*m:ℕ):ℝ) ≤ (N:ℝ)/(w+1))
    (p : Function.Injective (fun u : I × Fin (w+1) => x u.1 + ↑u.2.val))
    (r : I → Bool) (F : Strip M T w → ℝ) (b : BoundedMark F) :
    markedMass (kernelLimit a s spatialPotential) (slot x r F ∘ eastView) ≤
      markedMass (kernelLimit a s spatialPotential) (E.test (alternate F) ∘ eastView) ^
        ((Fintype.card I:ℝ)/((2*m:ℕ):ℝ)) *
      Z N M T a s ^ (1 - (Fintype.card I:ℝ)/((N:ℝ)/(w+1))) := by
  obtain ⟨J,v,o,D,c,q⟩ := Sparse.arrange p r F
  have d := D.east_long ha hs h E g F b
  rw [c,q] at d
  exact d

theorem north_slot {x : I → ZMod M} (g : ((2*m:ℕ):ℝ) ≤ (M:ℝ)/(w+1))
    (p : Function.Injective (fun u : I × Fin (w+1) => x u.1 + ↑u.2.val))
    (r : I → Bool) (F : Strip T N w → ℝ) (b : BoundedMark F) :
    markedMass (kernelLimit a s spatialPotential) (slot x r F ∘ northView) ≤
      markedMass (kernelLimit a s spatialPotential) (E.test (alternate F) ∘ northView) ^
        ((Fintype.card I:ℝ)/((2*m:ℕ):ℝ)) *
      Z N M T a s ^ (1 - (Fintype.card I:ℝ)/((M:ℝ)/(w+1))) := by
  obtain ⟨J,v,o,D,c,q⟩ := Sparse.arrange p r F
  have d := D.north_long ha hs h E g F b
  rw [c,q] at d
  exact d

end Cut

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
