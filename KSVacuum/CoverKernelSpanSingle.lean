import KSVacuum.CoverKernelSpanShape

/-!
# Initializing the chain at its finest stencil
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
variable {child : PeriodicGrid.Family u v N M X Y c B β}
  {parent : PeriodicGrid.Family u' v' n m X Y c B β}
  {Q : Mesh k N M (l*k) n m l}
  {D : Responses u v c}
  {F : (Edge n m l → Color) → Edge N M (l*k) → ℍ}
  {room : Context X Y L c B β}

omit [NeZero L] in
/-- Splitting the physical minimizer into its three scalar channels. -/
theorem Step.channel (h : Step child parent Q D F) (room : Context X Y L c B β)
    (R : Edge n m l → Color) (a : Fin 3) :
    ChannelLeast (columns child room.hc (l*k)) (Forms.upper Q.east.axis Q.north.axis)
      (data (imaginary R) a) (data (F R) a) :=
  (h.least R).channel Q a D h.grid child room.hc room.sf room.rate
    (columns child room.hc (l*k)) (F R) R (implements Q h.ordEast h.ordNorth h.time)

/-- The first step fixes the readback stencil for the entire chain. -/
theorem Step.singleton (h : Step child parent Q D F) (room : Context X Y L c B β)
    (a₀ : Tiling u N L o) (a₁ : Tiling v M L o) :
    Chain room o r parent k Q.parentCell F := by
  refine ⟨by have := Q.east.large; omega,compression_step Q,fun R => (h.least R).1,?_⟩
  intro R x a
  obtain ⟨t,j,hj,e⟩ := time_index (k := k) (l := l) x.2.2.val
  have y := (h.channel room R a).circulations h.east h.north x.1.val x.2.1.val x.2.2.val
    room.hX room.hY t _ room.hc (columns parent room.hc l) (columns child room.hc (l*k)) _
    parent.east.toRepeats parent.north.toRepeats child.east.toRepeats child.north.toRepeats
    j a₀ a₁ hj e
  obtain ⟨lo,hi⟩ := Blocking.time_bounds hj
  refine ⟨tiled a₀ a₁,((x.1.val:ℤ),(x.2.1.val:ℤ)),?_,
    Level.of_ratio u'.large Q.east.axis.large h.east.units,t,SplitTime.time k j,
    time_owner Q h.time t x j hj e,lo,hi,?_⟩
  · exact stencil_parent h.east h.north room.hX room.hY child.east.toRepeats
      child.north.toRepeats a₀ a₁ Q.east.periodic Q.north.periodic (x.1,x.2.1)
  constructor
  · simpa only [spatial_data,Int.cast_natCast,ZMod.natCast_zmod_val] using y.1
  intro i hi
  simpa only [time_data i a _ _ _ hi,Int.cast_natCast,ZMod.natCast_zmod_val] using y.2 i hi

end KSVacuum.Haar.Forest.Rect.Linearized.Span
