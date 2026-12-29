import KSVacuum.EllipticCoverEnergyWork

/-!
# Translation invariance of the full bilinear action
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

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  {a c : ℝ} {u v : Signal G p} {e : Frame G}

def reposition (z : G) (X : VectorField G p) : VectorField G p :=
  fun i => move z (X i)

theorem undo (z : G) (X : VectorField G p) : reposition z (reposition (-z) X) = X := by
  funext i
  exact lp.ext (funext fun x => by simp [reposition,move_at])

theorem redo (z : G) (X : VectorField G p) : reposition (-z) (reposition z X) = X := by
  simpa using undo (-z) X

theorem move_lift (e : Frame G) (k : ℕ) (hc : 0 < c) {A : ℕ → ℝ} (h : ∀ n, |A n| ≤ 2)
    (z : G) (u : Signal G p) :
    lift e k c A (move z u) = move z (lift e k c A u) := by
  refine (lift_sum e k hc h _).unique ?_
  refine ((move z).hasSum (lift_sum e k hc h u)).congr_fun fun n => ?_
  rw [map_smul,invMass_comm e k (Slab.mass_pos hc n)]

theorem move_panel (e : Frame G) (k : ℕ) (hc : 0 < c) (z : G) (u : Signal G p) :
    panel e k c (move z u) = move z (panel e k c u) := by
  have w : sides e (move z u) = move z (sides e u) := by
    rw [sides,sides,map_add,move_comm _ z,move_comm e.time z]
  rw [panel,panel,w,map_add,map_smul,move_lift e k hc (A := fun _ => 2) (fun n => by norm_num),
    move_lift e k hc Spectrum.sign_bound]

theorem moved_grad (k : ℕ) (z x : G) (u : Signal G p) :
    grad k x (move z u) = move z (grad k x u) := by
  rw [grad,grad,map_smul,map_sub,move_comm x z]

theorem moved_faces (e : Frame G) (k : ℕ) (z : G) (W : VectorField G p) :
    electricX e k (reposition z W) = move z (electricX e k W) ∧
    electricY e k (reposition z W) = move z (electricY e k W) ∧
    magnetic e k (reposition z W) = move z (magnetic e k W) := by
  simp only [electricX,electricY,magnetic,reposition,moved_grad,map_sub]
  rw [move_comm e.time z,move_comm e.time z]
  exact ⟨rfl,rfl,True.intro⟩

theorem moved_work (e : Frame G) (k : ℕ) (hc : 0 < c) (z : G) (X Y : VectorField G 2) :
    work (reposition z X) (operator e k c (reposition z Y)) = work X (operator e k c Y) := by
  have h := moved_faces (p := 2) e k z
  rw [green,green,(h X).1,(h X).2.1,(h X).2.2,(h Y).1,(h Y).2.1,(h Y).2.2,
    move_panel e k hc,move_pair,move_pair,move_pair]

theorem moved_action (e : Frame G) (k : ℕ) (hc : 0 < c) (z : G) (X : VectorField G 2) :
    action e k c (reposition z X) = action e k c X := by
  rw [action,action,moved_work e k hc]

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
