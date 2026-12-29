import KSVacuum.CoverKernelRectWidth
import KSVacuum.CoverKernelRectMoments

/-!
# Terminal volume and tile counts in the varying rectangular periods
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

variable {X Y q r l m n j i : ℕ}

namespace RectPlan
open RunPlan MicroSlice.Tile

theorem side_volume {X Y T : ℕ} {L U z b : ℝ} (p : 0 < z)
    (x : Band L U b z X) (y : Band L U b z Y) (t : Band L U b z T) :
    (X:ℝ)*Y*T*z^3 ≤ U^3 := by
  have h : 0 ≤ U := (mul_nonneg (Nat.cast_nonneg X) p.le).trans x.2
  rw [show (X:ℝ)*Y*T*z^3 = (X*z)*(Y*z)*(T*z) by ring,show U^3 = U*U*U by ring]
  exact mul_le_mul (mul_le_mul x.2 y.2 (by positivity) h) t.2 (by positivity) (mul_self_nonneg U)

variable (a : RectPlan X Y q r l m n j)
variable [NeZero X] [NeZero Y] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

theorem volume {L U z : ℝ} (p : 0 < z)
    (x : Band L U (spacing m n z (j+1)) z X)
    (y : Band L U (spacing m n z (j+1)) z Y)
    (t : Band L U (spacing m n z (j+1)) z (l*n*m^j)) :
    ((a.run hc sf r₀ small).level (j+1)).sites * spacing m n z (j+1)^3 ≤ U^3 := by
  have e := a.terminal_counts hc sf r₀ small
  have h := MicroSlice.Tile.Local.spacing_positive a.m_pos a.n_pos p (j+1)
  have ht : (l:ℝ) * spacing m n z (j+1) = ((l*n*m^j:ℕ):ℝ)*z := by
    rw [spacing,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    ring
  rw [GridLevel.site_count,e.1,e.2.1,e.2.2.1]
  refine le_trans ?_ (side_volume p x y t)
  calc
    _ = (q*spacing m n z (j+1))*(r*spacing m n z (j+1))*(l*spacing m n z (j+1)) := by ring
    _ ≤ (X*z)*(Y*z)*(((l*n*m^j:ℕ):ℝ)*z) := mul_le_mul
      (mul_le_mul (length_range a.east p).1 (length_range a.north p).1
        (by positivity) (by positivity)) ht.le (by positivity) (by positivity)
    _ = _ := by ring

theorem tiles {x y t : ℕ} (ex : q = x*8) (ey : r = y*8) (et : l = t*8) :
    ((x*y*t:ℕ):ℝ) = ((a.run hc sf r₀ small).level (j+1)).tiles := by
  have e := a.terminal_counts hc sf r₀ small
  rw [GridLevel.tiles,GridLevel.site_count,e.1,e.2.1,e.2.2.1,ex,ey,et]
  push_cast
  ring

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
