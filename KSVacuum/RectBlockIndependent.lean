import KSVacuum.RectBlockLeast
import KSVacuum.EllipticPeriodicFormChannel

/-!
# Independent comparison with arbitrary complex competitors in each color
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh Finset
variable {k n m l r N M T X Y L : ℕ}
  (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T] [NeZero X] [NeZero Y] [NeZero L]
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy.Flow
variable {d : ℕ} {g f : AxisMap d} {c B α : ℝ} (D : Responses g f c)
  (grid : CompleteGrid g f c B α) (fam : PeriodicGrid.Family g f N M X Y c B α)
  (hc : 0 < c) (sf : scale c ≤ B) (r₀ : Rate B α)
  (U : PeriodicGrid.Forms.Columns g f T N M X Y c)
  (h : X ∣ L) (q : Y ∣ L) (A : Edge N M T → ℍ)
variable [NeZero n] [NeZero m] [NeZero l]
  (i : Fin 3) (e : Edge n m l) (z : Sample k) (φ : Vert N M T → ℍ)
open Exhaustion.Energy
variable (Z : Edge N M T → ℍ) (F : Fin 3 → Data T N M)
variable (R : Edge n m l → Color)
open Exhaustion (Coeff)
variable {upper : Data T N M → Exhaustion.Coeff}

include grid fam hc sf r₀
theorem LeastLift.channel (p : LeastLift P D R Z) (b : Implements P upper) :
    ChannelLeast U upper (data (imaginary R) a) (data Z a) := by
  apply ChannelLeast.split U upper (data (imaginary R)) (data Z) _ _ a
  · intro i
    have q := b.full P i Z
    rwa [p.2.1] at q
  · intro H e
    refine (p.competitor P D grid fam hc sf r₀ U (realize H) Z R
      (realize_skew H) ?_).trans (leading_realize D grid fam hc sf r₀ U H)
    exact fun i => (b.full P i (realize H)).symm.trans (b.real P i H R (e i))

end KSVacuum.Haar.Forest.Rect.Linearized
