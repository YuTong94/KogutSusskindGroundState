import KSVacuum.EllipticPeriodicObserve

/-!
# Exact translation of both types of continuous-time circulation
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
variable {g' f' : AxisMap k} {x y τ : ℤ}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
variable {r o : ℕ} [NeZero o] {i₀ : Fin 3} (J : Readback r L o)

omit [NeZero N] [NeZero M]

theorem reindex_prev (Y : VectorField (Rect T N M) 2) (d : Fin T) (τ x y : ℤ)
    (g f : AxisMap k) (c : ℝ) :
    Related {-(knotPair g f L x y)} (track h q k c Y (d-1))
      (track h q k c (reposition (base g f τ x y) Y) (d+(τ:Fin T)-1)) := by
  rw [add_sub_right_comm]
  exact reindex _ _ _ _ _ _ _ _

theorem translated_space (Y : VectorField (Rect T N M) 2) (d : Fin T) (τ x y : ℤ)
    (g f : AxisMap k) (c t : ℝ) (s : Level k r R) :
    let S := track h q k c Y
    let W := track h q k c (reposition (base g f τ x y) Y)
    let I := observe J (-knotPair g f L x y)
    J.spatialFace k c t (S d) (S (d-1)) =
      I.spatialFace k c t (W (d+(τ:Fin T))) (W (d+(τ:Fin T)-1)) := by
  dsimp only
  rw [J.spatial_read s,Readback.spatial_read _ s,
    (reindex (h := h) (q := q) Y d τ x y g f c).mag (reindex_prev (h := h) (q := q) Y d τ x y g f c) k c t]
  rfl

theorem translated_time (Y : VectorField (Rect T N M) 2) (d : Fin T) (τ x y : ℤ)
    (g f : AxisMap k) (c t : ℝ) (s : Level k r R) (p : i₀ ≠ 2) :
    let S := track h q k c Y
    let W := track h q k c (reposition (base g f τ x y) Y)
    let I := observe J (-knotPair g f L x y)
    J.temporalFace k c R t i₀ (S d) (S (d-1)) =
      I.temporalFace k c R t i₀ (W (d+(τ:Fin T))) (W (d+(τ:Fin T)-1)) := by
  dsimp only
  rw [J.temporal_read s c t p,Readback.temporal_read _ s c t p]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  rw [(reindex (h := h) (q := q) Y d τ x y g f c).speed (reindex_prev (h := h) (q := q) Y d τ x y g f c) k c v p]
  rfl

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
