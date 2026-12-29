import KSVacuum.EllipticCoverEnergyFlowSeriesColumns

/-!
# Convergence of finite impulse superpositions on every fine cell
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
variable (v : Energy.Lattice) (i : Fin 3) (t : ℝ)

def cellMass (g f : AxisMap k) (Y : VectorField (Rect T N M) 2)
    (v : Energy.Lattice) (c t : ℝ) (i : Fin 3) :=
  ∑ b ∈ offsets g f v, ‖inside (rectFrame T N M) k c t Y i (Energy.quotient T N M (atOffset (corner g f v) b))‖^2

def quotientPower (g f : AxisMap k) (Y : VectorField (Rect T N M) 2)
    (v : Energy.Lattice) (c t : ℝ) :=
  c⁻¹ * (cellMass g f Y v c t 0 + cellMass g f Y v c t 1) + c * cellMass g f Y v c t 2

include z hc fam

theorem Responses.entry_limit :
    Tendsto (fun J => inside axes k c t (D.lift J (prescribed F)) i v) atTop
      (𝓝 (inside (rectFrame T N M) k c t (U.lift F) i (Energy.quotient T N M v))) := by
  have h := D.image_sum z hc fam U F i v t
  apply Tendsto.congr' _ h
  apply Eventually.of_forall
  intro J
  change _ = insideMap k c t (∑ j ∈ J, prescribed F j • D.field j) i v
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,FunLike.coe_sum,FunLike.coe_smul,smul_eq_mul]
  rfl

theorem Responses.mass_limit :
    Tendsto (fun J => ‖samples g f v c t (D.lift J (prescribed F)) i‖^2) atTop
      (𝓝 (cellMass g f (U.lift F) v c t i)) := by
  simp only [samples_norm,cellMass]
  exact tendsto_finsetSum _ fun b _ =>
    (D.entry_limit z hc fam U F (atOffset (corner g f v) b) i t).norm.pow 2

theorem Responses.power_limit :
    Tendsto (fun J => powerAt g f (D.lift J (prescribed F)) c v t) atTop
      (𝓝 (quotientPower g f (U.lift F) v c t)) :=
  let r (i : Fin 3) := D.mass_limit z hc fam U F v i t
  (((r 0).add (r 1)).const_mul c⁻¹).add ((r 2).const_mul c)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
