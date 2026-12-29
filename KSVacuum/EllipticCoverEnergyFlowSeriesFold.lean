import KSVacuum.EllipticCoverEnergyFlowSeriesCenter

/-!
# Absolute periodic image sum for each component at arbitrary interior times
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

open PeriodicGrid PeriodicGrid.Forms Fin.CommRing
variable {T M l : ℕ} {g f g' f' : AxisMap k} {j : Index} {v : Energy.Lattice}
  {B c α γ J K t : ℝ} {a : Fin 3} {x y τ : ℤ}
  {X Y : VectorField (Rect T N M) 2}
variable [NeZero T] [NeZero N] [NeZero M] [NeZero m] [NeZero l]
  (h : g.Repeats m N) (q : f.Repeats l M)
  (z : CompleteGrid g f c B α) (hc : 0 < c) (D : Responses g f c)
  (fam : Family g f m l N M c B α) (e : scale c ≤ B) (w : Rate B α)
  (U : Forms.Columns g f T m l N M c) (F : Data T m l)
variable (p : Based g g' x) (r : Based f f' y) (A : Response g' f' c B α a)
  (hg : g'.Repeats m N) (hf : f'.Repeats l M)

include h q z hc

omit [NeZero T] [NeZero N] [NeZero M] [NeZero m] [NeZero l] in
theorem Responses.image_entry (i : Fin 3) (v : Energy.Lattice) (t : ℝ) (d : Energy.Lattice) (j : Index) :
    inside axes k c t (D.field (imageIndex T m l j d)) i v =
      inside axes k c t (D.field j) i (v+stride T N M d) := by
  have s := D.shift_inside h q T (-d) z hc j t i (v+stride T N M d)
  have u (N M : ℕ) : stride T N M (-d) = -(stride T N M d) := by simp [stride]
  simpa only [u,add_neg_cancel_right,imageIndex] using s

include p r hg hf A in
theorem Responses.centered_image {W : VectorField (Rect T m l) 2}
    (b : rectRead g f X = atLink T m l a τ x y) (u : Equilibrium g f c X W)
    (i : Fin 3) (v : Energy.Lattice) (t : ℝ) :
    HasSum (fun d => inside axes k c t (D.field (imageIndex T m l (τ,a,x,y) d)) i v)
      (inside (rectFrame T N M) k c t X i (Energy.quotient T N M v)) := by
  let o := (τ,g.t x,f.t y)
  have l := (D.minimum (τ,a,x,y)).fields p r (centered_columns z p r) hc A t
  have a₀ (b : Energy.Lattice) :
      inside axes k c t (D.field (τ,a,x,y)) i b = inside axes k c t (pack A.control.abs) i (b-o) := by
    rw [← embed_inside k hc,← l,reposition,move_at]
    exact congrArg _ (sub_add_cancel b o).symm
  rw [same_center hc p r A hg hf b u]
  have r₀ := descend_inside (Energy.quotient T N M) axes k (pack A.control.abs) hc t
  rw [Response.field,periodicField,rectFrame,← r₀]
  refine (Energy.fiber (inside axes k c t (pack A.control.abs) i) (v-o)).congr_fun ?_
  intro d
  rw [D.image_entry h q z hc,a₀,add_sub_right_comm]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
