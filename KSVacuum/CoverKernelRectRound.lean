import KSVacuum.CoverKernelRectBand
import KSVacuum.RegularUpperPressurePeriods

/-!
# Two rounded comparison cubes with explicit microscopic lengths
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RectPlan
open RunPlan MicroSlice MicroSlice.Tile

variable {x X P m j : ℕ} {z y U b : ℝ}

structure PressureCube (q P : ℕ) (z y U : ℝ) : Prop where
  pos : 0 < q
  count : 32 ∣ q
  low : 2*y ≤ ((q*P:ℕ):ℝ)*z
  high : ((q*P:ℕ):ℝ)*z ≤ 2*U

theorem cubes (p : 0 < z) (w : 0 < P) (l : 32*P ≤ x) (e : x ≤ X)
    (u : 4*y ≤ x*z) (v : X*z ≤ U) :
    PressureCube (roundBelow P x) P z y U ∧ PressureCube (roundAbove P X) P z y U := by
  have a := (enlarged_axis w l).1
  have d := (enlarged_axis w (l.trans e)).2
  have h := (round_axis w x).1
  have t := (round_axis w X).2
  have b : 2*y ≤ ((roundBelow P x * P:ℕ):ℝ)*z := by
    have r : (x:ℝ) ≤ 2*((roundBelow P x * P:ℕ):ℝ) := by exact_mod_cast a
    linarith only [mul_le_mul_of_nonneg_right r p.le,u]
  have f : ((roundAbove P X * P:ℕ):ℝ)*z ≤ 2*U := by
    have r : ((roundAbove P X * P:ℕ):ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast d
    linarith only [mul_le_mul_of_nonneg_right r p.le,v]
  have r : ((roundBelow P x * P:ℕ):ℝ)*z ≤ ((roundAbove P X * P:ℕ):ℝ)*z :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.trans (e.trans t.le))) p.le
  exact ⟨⟨lt_of_lt_of_le (by decide) (below_size w l),below_multiple _ _,b,r.trans f⟩,
    ⟨by unfold roundAbove; omega,above_multiple _ _,b.trans r,f⟩⟩

theorem rounded_cubes (p : 0 < z) (w : 0 < P) (s : (P:ℝ)*z ≤ b)
    (h : 32*b ≤ 4*y) (t : 0 ≤ U) (e : ⌈4*y/z⌉₊ ≤ ⌊U/z⌋₊) :
    PressureCube (roundBelow P ⌈4*y/z⌉₊) P z y U ∧
    PressureCube (roundAbove P ⌊U/z⌋₊) P z y U := by
  have l : 4*y ≤ (⌈4*y/z⌉₊:ℝ)*z := (div_le_iff₀ p).mp (Nat.le_ceil _)
  have r : ((32*P:ℕ):ℝ) ≤ (⌈4*y/z⌉₊:ℝ) := by
    apply le_of_mul_le_mul_right _ p
    push_cast
    linarith only [s,h,l]
  exact cubes p w (Nat.cast_le.mp r) e l
    ((le_div_iff₀ p).mp (Nat.floor_le (div_nonneg t p.le)))

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
