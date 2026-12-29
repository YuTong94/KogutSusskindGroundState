import KSVacuum.EllipticCoverEnergyFlowEmbed

/-!
# Moving the center of a slab response
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

variable {G : Type} [AddCommGroup G] {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  (e : Frame G) (k : ℕ) {c : ℝ} (z : G) (X : VectorField G p)

def moveMap (z : G) : VectorField G p →L[ℝ] VectorField G p :=
  (ContinuousLinearMap.pi fun i => (move z).comp (axis i)).restrictScalars ℝ

theorem move_generator (c : ℝ) :
    reposition z (generator e k c X) = generator e k c (reposition z X) := by
  funext i
  change move z (generator e k c X i) = _
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rw [generator_x,generator_x,map_smul,← moved_grad]
    rfl
  · rw [generator_y,generator_y,map_smul,← moved_grad]
    rfl
  rw [generator_mag,generator_mag,(moved_faces e k z X).2.2]

theorem move_plate (hc : 0 < c) :
    initialPlate e k c (reposition z X) = move z (initialPlate e k c X) := by
  rw [initialPlate,initialPlate,(moved_faces e k z X).2.2,move_comm e.time z,
    move_lift e k hc Spectrum.sign_bound,move_lift e k hc (A := fun _ => 2)
      (fun n => by norm_num),map_add]

theorem move_initial (hc : 0 < c) :
    reposition z (initial e k c X) = initial e k c (reposition z X) := by
  have h := moved_faces e k z X
  funext i
  change move z (initial e k c X i) = _
  fin_cases i <;> simp only [initial,h.1,h.2.1,h.2.2,move_plate e k z X hc,moved_grad] <;> rfl

theorem move_inside (hc : 0 < c) (t : ℝ) :
    reposition z (inside e k c t X) = inside e k c t (reposition z X) := by
  have a : Evolves (generator e k c) (fun t => reposition z (inside e k c t X)) :=
    (inside_deriv e k c X).intertwine (moveMap z) (fun U => move_generator e k z U c)
  rw [a.unique t,inside,start,move_initial e k z X hc]
  rfl

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
