import KSVacuum.CoverKernelReflectUnequal
import KSVacuum.CoverKernelReflectPressure

/-!
# One-direction estimates with shortened reflected periods for the sampled law
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Cut

variable {N M T t J m w : ℕ} [NeZero N] [NeZero M] [NeZero T] [NeZero t] [NeZero J] [NeZero m]
  {r : ZMod J → Option Bool} {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (h : 36*(a*s) ≤ 1)

include ha hs h

theorem time_long (D : Cut T J (fun i => width w (r i))) (E : Cut t (2*m) (fun _ => w))
    (g : ((2*m:ℕ):ℝ) ≤ (T:ℝ)/(w+1)) (F : Strip N M w → ℝ) (b : BoundedMark F) :
    markedMass (kernelLimit a s spatialPotential) (D.test (fun i => orient (r i) F)) ≤
      markedMass (kernelLimit a s spatialPotential) (E.test (alternate F)) ^
        (((occupied r).card:ℝ)/((2*m:ℕ):ℝ)) *
      Z N M T a s ^ (1 - ((occupied r).card:ℝ)/((T:ℝ)/(w+1))) := by
  rw [sampled_partition ha hs h]
  exact D.unequal E g (sampled_plane ha hs h) F b

theorem east_long (D : Cut N J (fun i => width w (r i))) (E : Cut t (2*m) (fun _ => w))
    (g : ((2*m:ℕ):ℝ) ≤ (N:ℝ)/(w+1)) (F : Strip M T w → ℝ) (b : BoundedMark F) :
    markedMass (kernelLimit a s spatialPotential)
      (D.test (fun i => orient (r i) F) ∘ eastView) ≤
      markedMass (kernelLimit a s spatialPotential) (E.test (alternate F) ∘ eastView) ^
        (((occupied r).card:ℝ)/((2*m:ℕ):ℝ)) *
      Z N M T a s ^ (1 - ((occupied r).card:ℝ)/((N:ℝ)/(w+1))) := by
  refine le_of_tendsto_of_tendsto (D.east_limit ha hs h (fun i => orient (r i) F) (fun i => b.orient (r i)))
    (((E.east_limit ha hs h (alternate F) (fun j => b.alternate j)).rpow_const
      (.inr (by positivity))).mul ((east_unmarked ha hs h N M T).rpow_const
        (.inl (Z_positive N M T ha hs h).ne'))) ?_
  exact Eventually.of_forall fun n =>
    D.finer_unequal E g (bare_plane _ _) (eastAcross M (T*2^n) T (2^n)) F b

theorem north_long (D : Cut M J (fun i => width w (r i))) (E : Cut t (2*m) (fun _ => w))
    (g : ((2*m:ℕ):ℝ) ≤ (M:ℝ)/(w+1)) (F : Strip T N w → ℝ) (b : BoundedMark F) :
    markedMass (kernelLimit a s spatialPotential)
      (D.test (fun i => orient (r i) F) ∘ northView) ≤
      markedMass (kernelLimit a s spatialPotential) (E.test (alternate F) ∘ northView) ^
        (((occupied r).card:ℝ)/((2*m:ℕ):ℝ)) *
      Z N M T a s ^ (1 - ((occupied r).card:ℝ)/((M:ℝ)/(w+1))) := by
  refine le_of_tendsto_of_tendsto (D.north_limit ha hs h (fun i => orient (r i) F) (fun i => b.orient (r i)))
    (((E.north_limit ha hs h (alternate F) (fun j => b.alternate j)).rpow_const
      (.inr (by positivity))).mul ((north_unmarked ha hs h N M T).rpow_const
        (.inl (Z_positive N M T ha hs h).ne'))) ?_
  exact Eventually.of_forall fun n =>
    D.finer_unequal E g (bare_plane _ _) (northAcross N (T*2^n) T (2^n)) F b

end Cut

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
