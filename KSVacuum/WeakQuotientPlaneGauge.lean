import KSVacuum.WeakQuotientPlane

/-!
# A change of tree section adds a periodic spatial gradient
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Circle

open Haar
open Weak
variable {N T : ℕ} (hn : 0 < N) (σ : Fin T → Fin T) (O : Twist T)

open scoped Quaternion
open Coordinates

def frameOn (g : Parameters N T) (t : Fin T) : Frame :=
  fun v => Atlas.embed (potential hn g t (Coordinates.index hn v))

theorem frameOn_periodic (g : Parameters N T) (t : Fin T) :
    Periodic N (frameOn hn g t) := by
  intro v i
  rw [frameOn,frameOn,index_periodic]

theorem index_tip (v : Site) (i : Axis) :
    target hn (Coordinates.index hn v,i) = Coordinates.index hn (move v i 1) := by
  have p : Periodic N (fun v => Coordinates.index hn (move v i 1)) := by
    intro w j
    dsimp only
    rw [move_swap,index_periodic]
  exact p.restrict hn v

theorem plane_shift (g : Parameters N T) (t : Fin T) :
    plane hn (shift hn σ O g) t = Linear.gradient (frameOn hn g t) := by
  funext v i
  change Atlas.embed (potential hn g t (target hn (Coordinates.index hn v,i)) -
    potential hn g t (Coordinates.index hn v)) = _
  rw [map_sub,index_tip]
  rfl

theorem plane_sections (A : Data N T) (t : Fin T) :
    plane hn A t =
      (1/2:ℝ) • spatial hn (sections hn σ O A).2 t +
      Linear.gradient (frameOn hn (sections hn σ O A).1 t) := by
  obtain ⟨⟨g,z⟩,rfl⟩ := (sections hn σ O).symm.surjective A
  rw [MeasurableEquiv.apply_symm_apply,sections_inverse,plane_add,
    plane_representative,plane_shift]

theorem B_plane {L : ℕ} (r : Plan N L) (A : Data N T) (t : Fin T) (i : Axis) :
    Linear.B r (plane hn A t) i =
      (1/2:ℝ) • Linear.B r (spatial hn (sections hn σ O A).2 t) i := by
  rw [plane_sections hn σ O,Linear.B_mod_gradient _ (frameOn_periodic _ _ _),Linear.B_smul]

end KSVacuum.QuotientVolume.Circle
