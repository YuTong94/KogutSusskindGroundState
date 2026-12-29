import KSVacuum.EllipticPeriodicFormReadLinear

/-!
# Apply the two weighted circulation bounds to non-impulse boundary data
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

variable {r o : ℕ} [NeZero o] (J : Readback r L o) (j : Site o)
  (h : N ∣ L) (q : M ∣ L) (D : Columns g f T m l N M c)
  (fam : Family g f m l N M c B α)
  (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)
  (s : Level k r R) (d₀ : Fin T) (F : Data T m l)
  (C : ℝ)

def RowData (F : Data T m l) (d₀ : Fin T) (x : Plane m l) (α C : ℝ) :=
  ∀ z, ‖F z‖ ≤ C * exp (α/2/2/2 * trip (d₀+z.1) z.2 x)

omit [NeZero N] [NeZero M] in
theorem Columns.row_apply {W : ℝ} {x : Plane m l} (b : 0 ≤ C)
    (p : RowData F d₀ x α C) (A : (Fin T → Slice L) →ₗ[ℂ] ℂ)
    (t : ∑ z, exp (α/2/2/2 * trip (d₀+z.1) z.2 x) * ‖A (D.column h q z)‖ ≤ W) :
    ‖A (track h q k c (D.lift F))‖ ≤ C * W := by
  rw [D.expand,map_sum]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left t b))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro z _
  rw [map_smul,norm_smul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (p z) (norm_nonneg _)

include fam hc e u s in
theorem Columns.row_bound (b : 0 ≤ C)
    (p : RowData F d₀ (inCell g f m l (projection h q (J.root j))) α C) :
    let V := track h q k c (D.lift F)
    (∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖J.spatialFace k c t (V d₀) (V (d₀-1)) j‖ ≤ C * (cost29 B α * R^2 * loss R)) ∧
    (∀ a, a ≠ 2 → ∀ t : ℝ, 0 ≤ t → t+R ≤ 1 →
      ‖J.temporalFace k c R t a (V d₀) (V (d₀-1)) j‖ ≤ C * (cost29 B α * R^2)) := by
  have y := D.shifted_rows J j h q fam hc e u s d₀
  exact ⟨fun t ht => D.row_apply h q d₀ F C b p (spaceMap J j d₀ k c t) (y.1 t ht),
    fun i hi t ht hr => D.row_apply h q d₀ F C b p (timeMap J j d₀ k c R t i)
      (y.2 i hi t ht hr)⟩

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
