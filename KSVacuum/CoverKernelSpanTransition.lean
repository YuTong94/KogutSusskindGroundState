import KSVacuum.CoverKernelSpanBound

/-!
# Physical steps with arbitrary presentations of the time periods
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
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
  {X Y L o d r p s : ℕ} [NeZero X] [NeZero Y] [NeZero L] [NeZero o]
  {u v : AxisMap r} {u' v' : AxisMap s} {c B β : ℝ}
variable {parent : PeriodicGrid.Family u' v' n m X Y c B β}
  {P : Mesh k N M T n m l}
  {D : Responses u v c}
  {F : (Edge n m l → Color) → Edge N M T → ℍ}

/-- A physical step with the specified parent axes. The equality of the time
periods is a consequence of the mesh data, so relabelled replicas are allowed. -/
structure Transition (parent : PeriodicGrid.Family u' v' n m X Y c B β)
    (P : Mesh k N M T n m l) (D : Responses u v c)
    (F : (Edge n m l → Color) → Edge N M T → ℍ) : Prop where
  input : P.StepData u v X Y c B β
  east : Cascade u' u P.east.axis
  north : Cascade v' v P.north.axis
  least : ∀ R, LeastLift P D R (F R)

/-- The auxiliary finite square and the starting stencil are chosen once. -/
def Realized (parent : PeriodicGrid.Family u' v' n m X Y c B β)
    (p : ℕ) (C : Vert N M T → Vert n m l)
    (F : (Edge n m l → Color) → Edge N M T → ℍ) : Prop :=
  ∃ (L o d : ℕ) (_ : NeZero L) (_ : NeZero o) (room : Context X Y L c B β),
    Chain room o d parent p C F

theorem Transition.first (h : Transition parent P D F) :
    Realized parent k P.parentCell F := by
  have eq := h.input.grids.count
  subst T
  let : NeZero k := ⟨by have := P.east.large; omega⟩
  obtain ⟨L,o,nL,no,hX,hY,⟨a₀⟩,⟨a₁⟩⟩ := h.input.grids.tiling
  let room : Context X Y L c B β :=
    ⟨hX,hY,h.input.aspect,h.input.scale_bound,h.input.rate⟩
  have st : Step h.input.grids.child parent P D F :=
    ⟨h.east,h.north,h.input.grids.east,h.input.grids.north,h.input.grids.time,
      h.input.cover,h.least⟩
  exact ⟨L,o,r,nL,no,room,st.singleton room a₀ a₁⟩

variable {N₀ M₀ T₀ : ℕ}
  {C : Vert N₀ M₀ T₀ → Vert N M T}
  {H : (Edge N M T → Color) → Edge N₀ M₀ T₀ → ℍ}

theorem Transition.snoc (h : Transition parent P D F)
    (w : Realized h.input.grids.child p C H) :
    Realized parent (p*k) (P.parentCell ∘ C) (fun R => H (colourField (F R))) := by
  have eq := h.input.grids.count
  subst T
  let : NeZero k := ⟨by have := P.east.large; omega⟩
  obtain ⟨L,o,d,nL,no,room,a⟩ := w
  have st : Step h.input.grids.child parent P D F :=
    ⟨h.east,h.north,h.input.grids.east,h.input.grids.north,h.input.grids.time,
      h.input.cover,h.least⟩
  exact ⟨L,o,d,nL,no,room,a.snoc st⟩

end KSVacuum.Haar.Forest.Rect.Linearized.Span
