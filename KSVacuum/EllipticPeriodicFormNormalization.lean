import KSVacuum.EllipticPeriodicFormMatrix

/-!
# Locality, total value, and the multiplier formula for the assigned cell forms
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

variable (D : Columns g f T m l N M c) (h : N ∣ L) (q : M ∣ L)
    (x : Plane m l) (d : Fin T) (U F : Data T m l)

theorem Columns.normalization (hc : 0 < c) :
    (∑ d, ∑ x, evaluateForm (D.matrix h q x d) U F) =
      -(1/2:ℂ) * Energy.work (output U) (D.force F) := by
  simp only [D.evaluate]
  rw [total_pair h q g f m l _ _ hc,D.pair,mul_neg,neg_mul]

def Columns.assigned (D : Columns g f T m l N M c) (h : N ∣ L) (q : M ∣ L)
    (F : Data T m l) (x : Plane m l) (d : Fin T) :=
  (evaluateForm (D.matrix h q x d) F F).re

theorem Columns.local_action (hc : 0 < c) {Y : VectorField (Rect T N M) 2}
    {A : RectPath h q k c Y} (v : Solves g f (prescribed F) A) :
    D.assigned h q F x d = (A.path d).localValue (tile g f N M L x) := by
  rw [Columns.assigned,D.evaluate,D.cell F hc v]
  change (cellPair k c _ _ _ _ _).re = _
  rw [cellPair_self,Complex.ofReal_re]

theorem Columns.total_action (hc : 0 < c) {Y : VectorField (Rect T N M) 2}
    {A : RectPath h q k c Y} (v : Solves g f (prescribed F) A) :
    ∑ d, ∑ x, D.assigned h q F x d = A.value := by
  have a := congrArg Complex.re (D.normalization h q F F hc)
  simp only [Complex.re_sum,neg_mul,Complex.neg_re,one_div,inv_mul_eq_div,Complex.div_ofNat_re] at a
  rw [D.value F hc v,neg_div]
  exact a

theorem Columns.nonneg (hc : 0 < c) : 0 ≤ D.assigned h q F x d := by
  rw [Columns.assigned,D.evaluate]
  change 0 ≤ (cellPair k c _ _ _ _ _).re
  rw [cellPair_self,Complex.ofReal_re]
  exact cellEnergy_nonneg hc ..

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
