import KSVacuum.MicroQuadraticData
import KSVacuum.MicroQuadraticBoundary
import KSVacuum.MicroQuadraticTrack

/-!
# The derivative and the Fourier interpolation give identical fields on every link and face
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

open Uneven.Slab.Elliptic.Exhaustion.Energy
open Uneven.Slab.Elliptic.PeriodicGrid.Forms (output)
open Haar.Forest.Rect.Linearized
open scoped ENNReal
variable {T : ℕ} [NeZero T] {r c : ℝ} {A : Haar.Forest.Rect.Edge N M T → ℍ}
  {τ : ZMod T} {p w : ℝ → RealPath N M} {P W Z : RealPath N M}
  (v : Variation c (firstAngle A τ) (lastAngle A τ) p w P W Z)
  (u : Short r) (hc : 0 < c) (d : c < r)

theorem shade_curl (P : RealPath N M) (i : Fin 3) (x : SpatialSite N M) (t : I) :
    shade i (curlLine x P t) = planeCurl (colorField i (P t)) x := by
  simp only [curlLine,_root_.add_apply,_root_.sub_apply,map_sub,map_add]
  rfl

include v u hc d

theorem Variation.matched (i : Fin 3) (t : I) :
    colorField i (P t) = corrected (output (data A i)) τ c t ∧
    colorField i (W t) = electric (output (data A i)) τ c t := by
  obtain ⟨Q,V,Y,k,b,y⟩ := periodic_boundary (output (data A i)) τ hc
  rw [fieldSlice_first,fieldSlice_last] at k
  obtain ⟨m,n⟩ := (v.balance i).unique k u hc d
  rw [← b,← y,← m,← n]
  exact ⟨rfl,rfl⟩

theorem Variation.magnetic (i : Fin 3) (x : SpatialSite N M) (t : I) :
    Flow.inside (rectFrame T N M) 1 c t (output (data A i)) 2 (τ,x) =
      shade i (curlLine x P t) := by
  rw [shade_curl,(v.matched u hc d i t).1,corrected_curl]

theorem Variation.electric (i : Fin 3) (x : SpatialSite N M) (t : I) (j : Axis) :
    Flow.inside (rectFrame T N M) 1 c t (output (data A i))
      (Haar.Forest.Rect.Mesh.MicroSlice.axis j) (τ,x) = shade i (W t (x,j)) :=
  (congrFun (v.matched u hc d i t).2 (x,j)).symm

omit u hc d [NeZero T] in
theorem Variation.curl_imaginary (x : SpatialSite N M) (t : I) : (curlLine x P t).re = 0 := by
  change (P t (x,.x) + P t (x + spatialStep .x,.y) -
    (P t (x,.y) + P t (x + spatialStep .y,.x))).re = 0
  simp [v.path_imaginary]

end KSVacuum.Physical.MicroEuler
