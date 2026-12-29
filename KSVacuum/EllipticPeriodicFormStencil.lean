import KSVacuum.EllipticPeriodicFormRowBound
import KSVacuum.EllipticBlockIntermediate

/-!
# A common finite square readback for two different spatial periods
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

variable {p r : ℕ} {u v : AxisMap r} {e w : AxisMap p}
  (hx : Cascade g u e) (hy : Cascade f v w)
  (i : Fin 3) (x y τ : ℤ)
open Blocking
variable [NeZero p] (h : N ∣ L) (q : M ∣ L)
  (J : VectorField (Rect (T*p) N M) 2) (t : Fin T)
  (F : Data (T*p) m l) (z : Site L)
  (lev : Level k r (p:ℝ)⁻¹) (hc : 0 < c)
variable {s b : ℕ} [NeZero s] [NeZero b]
  (D : Columns g f T s b N M c) (U : Columns u v (T*p) m l N M c)
  (G : Data T s b)
  (h₀ : g.Repeats s N) (h₁ : f.Repeats b M)
  (v₀ : u.Repeats m N) (v₁ : v.Repeats l M)
  (z₀ : ChannelLeast U (upper e w) G F)
variable {o : ℕ} [NeZero o] (j : ℕ)

/-- Realization of one period and its repetitions in a common square. -/
structure Tiling (u : AxisMap r) (m L o : ℕ) [NeZero L] where
  count : ℕ
  nz : NeZero count
  repeats : u.Repeats count L
  mass : ColumnMass u count L
  divides : count ∣ o
  room : m ≤ o

attribute [instance] Tiling.nz

variable (a₀ : Tiling u m L o) (a₁ : Tiling v l L o)

def tiled (a₀ : Tiling u m L o) (a₁ : Tiling v l L o) : Readback r L o :=
  repeatedRead a₀.repeats a₁.repeats a₀.mass a₁.mass a₀.divides a₁.divides

include hx hy hc h₀ h₁ v₀ v₁ z₀ in
theorem ChannelLeast.circulations (hj : j < p) (ha : (τ:Fin (T*p)) = address p t j) :
    let A := tiled a₀ a₁
    let W := track h q k c (D.lift G)
    spatialFace F τ x y =
      A.spatialFace k c (SplitTime.time p j) (W (-t)) (W (-t-1)) (x,y) ∧
    ∀ i, i ≠ 2 → timeFace F τ i x y =
      A.temporalFace k c (p:ℝ)⁻¹ (SplitTime.time p j) i (W (-t)) (W (-t-1)) (x,y) := by
  let A := tiled a₀ a₁
  have h₂ := z₀.readings hx hy h q F hc D U G h₀ h₁ v₀ v₁ A (identity_level u) t j hj
  constructor
  · have r₁ := congrArg (fun v : Nodes o => v (x,y)) (h₂.1 0 (by simp))
    simp only [Blocking.space,moment,mul_zero,add_zero,A,tiled,tiled_space] at r₁
    rw [← U.spatial_eq h q,ha]
    exact r₁
  intro i hi
  have r₂ := congrArg (fun v : Nodes o => v (x,y)) (h₂.2 i hi 0 le_rfl (by norm_num))
  simp only [Blocking.temporal,moment,mul_zero,add_zero,mul_one,A,tiled,tiled_time _ _ _ _ _ _ i x y _ _ _ hi] at r₂
  rw [← U.time_eq h q,ha]
  exact r₂

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
