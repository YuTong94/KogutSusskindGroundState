import KSVacuum.CoverKernelSpanShape

/-!
# The physical face readings are independent of the minimizing representative
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized Linearized.Span
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {k n m l N M T X Y d : ℕ} (P : Mesh k N M T n m l)
  [NeZero n] [NeZero m] [NeZero N] [NeZero M] [NeZero X] [NeZero Y]
  {g f : AxisMap d} {c B β : ℝ}
open TreeChart TreeChart.Series
open scoped Quaternion
variable [NeZero T] [NeZero l] {D : Responses g f c}
  {R : Edge n m l → Color} {A H : Edge N M T → ℍ}
  (s : P.StepData g f X Y c B β)
  (h : LeastLift P D R A) (t : LeastLift P D R H)

include s h t

theorem StepData.least_faces (x : Vert N M T) (a : Fin 3) :
    colour (curl x 0 1 A) a = colour (curl x 0 1 H) a ∧
    ∀ i, i ≠ 2 → colour (curl x 2 i A) a = colour (curl x 2 i H) a := by
  have sz := s.grids.count
  subst T
  let : NeZero k := ⟨by have := P.east.large; omega⟩
  obtain ⟨_,_,_,parent,east,north⟩ := s.grids.parent
  obtain ⟨_,_,_,_,hX,hY,⟨a₀⟩,⟨a₁⟩⟩ := s.grids.tiling
  obtain ⟨t₀,j,hj,e⟩ := time_index (k := k) (l := l) x.2.2.val
  obtain ⟨U⟩ := exists_columns s.grids.child s.aspect (l*k)
  obtain ⟨W⟩ := exists_columns parent s.aspect l
  have eq (Z : Edge N M (l*k) → ℍ) (q : LeastLift P D R Z) :=
    (q.channel P a D s.cover s.grids.child s.aspect s.scale_bound s.rate U Z R
      (implements P s.grids.east s.grids.north s.grids.time)).circulations
      east north x.1.val x.2.1.val x.2.2.val hX hY t₀ _ s.aspect W U _
      parent.east.toRepeats parent.north.toRepeats
      s.grids.child.east.toRepeats s.grids.child.north.toRepeats j a₀ a₁ hj e
  constructor
  · apply Complex.ofReal_injective
    simpa only [spatial_data,Int.cast_natCast,ZMod.natCast_zmod_val] using
      (eq A h).1.trans (eq H t).1.symm
  intro i hi
  apply Complex.ofReal_injective
  simpa only [time_data i a _ _ _ hi,Int.cast_natCast,ZMod.natCast_zmod_val] using
    ((eq A h).2 i hi).trans ((eq H t).2 i hi).symm

end KSVacuum.Haar.Forest.Rect.Mesh
