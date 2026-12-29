import KSVacuum.CoverKernelReflectSpatial

/-!
# Equal-cut chessboard inequalities on both spatial axes of the sampled law
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Cut

variable {N M T m w : ℕ} [NeZero N] [NeZero M] [NeZero T] [NeZero m]

omit [NeZero N] [NeZero M] in
theorem finer_equal {X Y : ℕ} [NeZero X] [NeZero Y] (D : Cut T (2*m) (fun _ => w))
    {K : Layer X Y → Layer X Y → ℝ} (p : PlaneKernel K) (S : Across X Y N M)
    (F : ZMod (2*m) → Strip N M w → ℝ) (b : ∀ i, BoundedMark (F i)) :
    markedMass K (D.test (fun i => F i ∘ S.read)) ≤
      ∏ i, markedMass K (D.test (fun j => alternate (F i) j ∘ S.read)) ^
        (1/((2*m:ℕ):ℝ)) := by
  simp_rw [S.alternate_read]
  exact D.equal p _ (fun i => (b i).comp S.measurable)

variable {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (h : 36*(a*s) ≤ 1)
include ha hs h

theorem east_equal (D : Cut N (2*m) (fun _ => w))
    (F : ZMod (2*m) → Strip M T w → ℝ) (b : ∀ i, BoundedMark (F i)) :
    markedMass (kernelLimit a s spatialPotential) (D.test F ∘ eastView) ≤
      ∏ i, markedMass (kernelLimit a s spatialPotential)
        (D.test (alternate (F i)) ∘ eastView) ^ (1/((2*m:ℕ):ℝ)) := by
  refine le_of_tendsto_of_tendsto (D.east_limit ha hs h F b)
    (tendsto_finsetProd univ fun i _ =>
      (D.east_limit ha hs h (alternate (F i)) (fun j => (b i).alternate j)).rpow_const
        (.inr (by positivity))) ?_
  exact Eventually.of_forall fun n =>
    D.finer_equal (bare_plane _ _) (eastAcross M (T*2^n) T (2^n)) F b

theorem north_equal (D : Cut M (2*m) (fun _ => w))
    (F : ZMod (2*m) → Strip T N w → ℝ) (b : ∀ i, BoundedMark (F i)) :
    markedMass (kernelLimit a s spatialPotential) (D.test F ∘ northView) ≤
      ∏ i, markedMass (kernelLimit a s spatialPotential)
        (D.test (alternate (F i)) ∘ northView) ^ (1/((2*m:ℕ):ℝ)) := by
  refine le_of_tendsto_of_tendsto (D.north_limit ha hs h F b)
    (tendsto_finsetProd univ fun i _ =>
      (D.north_limit ha hs h (alternate (F i)) (fun j => (b i).alternate j)).rpow_const
        (.inr (by positivity))) ?_
  exact Eventually.of_forall fun n =>
    D.finer_equal (bare_plane _ _) (northAcross N (T*2^n) T (2^n)) F b

end Cut

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
