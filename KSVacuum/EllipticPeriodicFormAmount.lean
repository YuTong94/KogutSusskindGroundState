import KSVacuum.EllipticPeriodicFormConnected
import KSVacuum.EllipticCoverEnergyProjection

/-!
# Energy of complex rectangular data and contraction to real physical competitors
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

variable (D : Columns g f T m l N M c) (F : Data T m l)
  (hc : 0 < c) (h₀ : g.Repeats m N) (h₁ : f.Repeats l M)
  (h : N ∣ L) (q : M ∣ L)

def realData (F : Data T m l) : Data T m l := fun j => (F j).re

theorem read_real (X : VectorField (Rect T N M) 2) (j : Index) :
    rectRead g f (realField X) j = ((rectRead g f X j).re:ℂ) := by
  have a := complex_sub g f (decide (j.2.1 = 0)) (decide (j.2.1 = 1)) 0 0 j.2.2.1 j.2.2.2
  rw [sub_self,sub_self] at a
  have b := congrArg Complex.im a
  simp only [readC,Pi.zero_apply,Complex.zero_im] at b
  apply Complex.ext <;>
    simp only [rectRead,Exhaustion.read,Exhaustion.spatial,planeAt,inflate,realField_at,readC,Complex.mul_re,Complex.mul_im,
      Complex.natCast_re,Complex.natCast_im,Complex.ofReal_re,Complex.ofReal_im,
      b,mul_zero,zero_mul,sub_zero,add_zero]

theorem prescribed_real (j : Index) :
    prescribed (realData F) j = ((prescribed F j).re : ℂ) := by
  rw [prescribed_at,prescribed_at,realData]

def Columns.amount := rectAction k c (D.lift F)

include hc

theorem Columns.amount_total :
    (∑ t, ∑ z, D.assigned h q F z t) = D.amount F :=
  (D.total_action h q F hc (D.solves F hc (flat_periodic h q k c (D.lift F)))).trans
    (arc_value h q hc _)

omit [NeZero N] [NeZero M] in
theorem Columns.amount_le (b : rectRead g f X = prescribed F) :
    D.amount F ≤ rectAction k c X :=
  ((D.dual F).minimum hc _ (b.trans (D.read F).symm)).1

theorem Columns.amount_real :
    D.amount (realData F) ≤ D.amount F := by
  apply le_trans _ (action_real _ k hc (D.lift F))
  apply D.amount_le _ hc (X := realField (D.lift F))
  funext j
  rw [read_real,D.read,prescribed_real]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
