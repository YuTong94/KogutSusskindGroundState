import KSVacuum.RegularUpperChessGeometry

/-!
# Current transverse volumes in the three period corrections
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
namespace MicroSlice.Tile

variable {a b c N M T : ℕ}

variable {R w m : ℕ} [NeZero R] [NeZero N] [NeZero m] (D : Shorter N R w m) (d s : ℝ)

include D

theorem Shorter.volumeX :
    physicalVolume R M T d s = (((2*m:ℕ):ℝ) / ((N:ℝ)/(w+1))) * physicalVolume N M T d s := by
  unfold physicalVolume
  rw [← D.ratio]
  ring

theorem Shorter.volumeY :
    physicalVolume M R T d s = (((2*m:ℕ):ℝ) / ((N:ℝ)/(w+1))) * physicalVolume M N T d s := by
  unfold physicalVolume
  rw [← D.ratio]
  ring

theorem Shorter.volumeT :
    physicalVolume M T R d s = (((2*m:ℕ):ℝ) / ((N:ℝ)/(w+1))) * physicalVolume M T N d s := by
  unfold physicalVolume
  rw [← D.ratio]
  ring

omit D [NeZero N] in
theorem volume_le {N' M' T' : ℕ} {d s : ℝ} (p : 0 < d) (q : 0 < s)
    (x : N' ≤ N) (y : M' ≤ M) (t : T' ≤ T) :
    physicalVolume N' M' T' d s ≤ physicalVolume N M T d s := by
  unfold physicalVolume
  gcongr

end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
