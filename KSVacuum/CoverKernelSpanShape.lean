import KSVacuum.RootedJetEstimate
import KSVacuum.RootedJetCompression

/-!
# Keeping one fine circulation throughout a chain of minimizing lifts
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized.Span

open scoped Quaternion
open Atlas TreeChart Multiplicative Mesh
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy Exhaustion.Energy.Flow

variable {k n m l N M T : ℕ}
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] [NeZero k]
  {X Y L o d r p s : ℕ} [NeZero X] [NeZero Y] [NeZero L] [NeZero o]
  {u v : AxisMap r} {u' v' : AxisMap s} {c B β : ℝ}

/-- The same microscopic torus and weighted constants serve all levels. -/
structure Context (X Y L : ℕ) (c B β : ℝ) : Prop where
  hX : X ∣ L
  hY : Y ∣ L
  hc : 0 < c
  sf : scale c ≤ B
  rate : Rate B β

/-- The child and parent response families live in the same microscopic rectangle.
The physical map can be any choice of least lift, with no gauge normalization. -/
structure Step (child : PeriodicGrid.Family u v N M X Y c B β)
    (parent : PeriodicGrid.Family u' v' n m X Y c B β)
    (Q : Mesh k N M (l*k) n m l) (D : Responses u v c)
    (F : (Edge n m l → Color) → Edge N M (l*k) → ℍ) : Prop where
  east : Cascade u' u Q.east.axis
  north : Cascade v' v Q.north.axis
  ordEast : Ordinary Q.east
  ordNorth : Ordinary Q.north
  time : ∀ τ, Q.time.axis.t τ = τ*k
  grid : CompleteGrid u v c B β
  least : ∀ R, LeastLift Q D R (F R)

/-- Choose the same family of columns each time this level occurs. -/
def columns (parent : PeriodicGrid.Family u' v' n m X Y c B β)
    (hc : 0 < c) (l : ℕ) [NeZero l] : Columns u' v' l n m X Y c :=
  Classical.choice (exists_columns parent hc l)

/-- A spatial face and the two temporal faces read from the same point of one
microscopic solution. The time interval has length equal to the inverse pitch. -/
structure Signal (room : Context X Y L c B β)
    (parent : PeriodicGrid.Family u' v' n m X Y c B β)
    (p : ℕ) (J : Readback d L o) (z : Elliptic.Site o) (x : Vert n m l)
    (R : Edge n m l → Color) (a : Fin 3) (mag : ℂ) (elec : Fin 3 → ℂ) : Prop where
  center : inCell u' v' n m (projection room.hX room.hY (J.root z)) = (x.1,x.2.1)
  level : Level s d (p:ℝ)⁻¹
  reads : ∃ (t : Fin l) (τ : ℝ), x.2.2 = ZMod.finEquiv l t ∧ 0 ≤ τ ∧ τ+(p:ℝ)⁻¹ ≤ 1 ∧
    let W := track room.hX room.hY s c ((columns parent room.hc l).lift (data (imaginary R) a))
    mag = J.spatialFace s c τ (W (-t)) (W (-t-1)) z ∧
    ∀ i, i ≠ 2 → elec i = J.temporalFace s c (p:ℝ)⁻¹ τ i (W (-t)) (W (-t-1)) z

/-- Exact transmission of the bottom curls to a single coarse response.
No decay estimate or derivative estimate is included as a hypothesis. -/
structure Chain (room : Context X Y L c B β) (o d : ℕ) [NeZero o]
    (parent : PeriodicGrid.Family u' v' n m X Y c B β)
    (p : ℕ) (C : Vert N M T → Vert n m l)
    (F : (Edge n m l → Color) → Edge N M T → ℍ) : Prop where
  large : 2 ≤ p
  compress : Compression p C
  skew : ∀ R, Skew (F R)
  signals : ∀ (R : Edge n m l → Color) (x : Vert N M T) (a : Fin 3),
    ∃ (J : Readback d L o) (z : Elliptic.Site o),
      Signal room parent p J z (C x) R a (colour (curl x 0 1 (F R)) a)
        (fun i => colour (curl x 2 i (F R)) a)

end KSVacuum.Haar.Forest.Rect.Linearized.Span
