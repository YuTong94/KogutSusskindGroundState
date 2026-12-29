import KSVacuum.CoverKernelSpanTimeGeometry
import KSVacuum.RootedJetTiling

/-!
# Differentiating the translated word and tree circulation
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized
open Uneven
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
open scoped Quaternion
variable {k n m l N M T : ℕ} {P : Mesh k N M T n m l}
  {u z : Energy.Lattice}
open Filter Topology

theorem moved_tangent (z : Energy.Lattice)
    {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ} (h : Tangent U A) :
    Tangent (fun t => U t ∘ movedEdge N M T z) (A ∘ movedEdge N M T z) := by
  refine ⟨?_,fun e => h.rate (movedEdge N M T z e)⟩
  rw [h.at_zero]
  rfl

theorem TimeMove.read [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
    (a : TimeMove P u z) {A : Edge N M T → ℍ} (sk : Linearized.Skew A) :
    Linearized.read P (A ∘ movedEdge N M T z) =
      Linearized.read P A ∘ movedEdge n m l u := by
  have h := exponential_tangent (colourField A)
  rw [imaginary_colourField _ sk] at h
  exact Tangent.eq_of_near (block_tangent (moved_tangent z h) P)
    (moved_tangent u (block_tangent h P)) (Eventually.of_forall fun _ => a.block _)

theorem moved_reading (x z : Energy.Lattice) (i : Series.Slot)
    {A : Edge N M T → ℍ} (sk : Linearized.Skew A) :
    readSlot N M T x i (A ∘ movedEdge N M T z) =
      readSlot N M T (x+z) (Energy.offset z i.1,i.2) A := by
  have p := exponential_tangent (colourField A)
  rw [imaginary_colourField _ sk] at p
  let r := displace x (Energy.Flow.origin i.1)
  have a := chi_deriv (project N M T x) r i.1.2.1 (moved_tangent z p) i.2
  have b := chi_deriv (project N M T (x+z)) r i.1.2.1 p i.2
  rw [addProject] at b
  change _ = (TreeChart.reading (x+z) A i.2 (Energy.offset z i.1)).re
  rw [TreeChart.reading,offset_displacement,addProject]
  apply a.unique
  apply b.congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  exact congrFun ((moves_add (project N M T z)).angle (exponential (colourField A) t)
    (project N M T x) i.1.2.1 r) i.2

end KSVacuum.Haar.Forest.Rect.Mesh
