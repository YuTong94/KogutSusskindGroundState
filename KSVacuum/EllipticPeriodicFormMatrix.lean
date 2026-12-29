import KSVacuum.EllipticPeriodicFormSum

/-!
# Positive semidefinite matrices for the action in each rectangular cell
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

open scoped ComplexOrder
variable (D : Columns g f T m l N M c) (h : N ∣ L) (q : M ∣ L)
    (x : Plane m l) (d : Fin T) (U F : Data T m l)

def trackMap (h : N ∣ L) (q : M ∣ L) (k : ℕ) (c : ℝ) :
    VectorField (Rect T N M) 2 →ₗ[ℂ] (Fin T → Slice L) where
  toFun := track h q k c
  map_add' X Y := by
    have b : liftSquare h q (X+Y) = liftSquare h q X + liftSquare h q Y := rfl
    funext j
    simp only [track,history,b,operator_add,Pi.add_apply]
    rfl
  map_smul' a X := by
    have b : liftSquare h q (a • X) = a • liftSquare h q X := rfl
    funext j
    simp only [track,history,b,operator_smul,Pi.smul_apply]
    rfl

def Columns.column (D : Columns g f T m l N M c) (h : N ∣ L) (q : M ∣ L) (i : Label T m l) :=
  track h q k c (D.field i)

omit [NeZero N] [NeZero M] in
theorem Columns.expand :
    track h q k c (D.lift F) = ∑ i, F i • D.column h q i := by
  change trackMap h q k c (∑ i, F i • D.field i) = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => map_smul (trackMap h q k c) (F i) (D.field i)

def Columns.matrix (D : Columns g f T m l N M c) (h : N ∣ L) (q : M ∣ L)
    (x : Plane m l) (d : Fin T) :=
  cellMatrix k c (tile g f N M L x) (fun i => D.column h q i d) (fun i => D.column h q i (d-1))

theorem Columns.psd (hc : 0 < c) : (D.matrix h q x d).PosSemidef :=
  cellMatrix_positive _ _ k hc _

omit [NeZero m] [NeZero l] in
theorem Columns.entry (i j : Label T m l) :
    D.matrix h q x d i j =
      cellLinear k c (tile g f N M L x) d (D.column h q i) (D.column h q j) := rfl

theorem Columns.mulVec (i : Label T m l) :
    (D.matrix h q x d).mulVec F i =
      cellLinear k c (tile g f N M L x) d (D.column h q i) (track h q k c (D.lift F)) := by
  rw [Matrix.mulVec,dotProduct,D.expand,map_sum]
  simp only [map_smul,smul_eq_mul,D.entry]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem Columns.evaluate :
    evaluateForm (D.matrix h q x d) U F =
      cellLinear k c (tile g f N M L x) d (track h q k c (D.lift U)) (track h q k c (D.lift F)) := by
  rw [← cellLinear_conj,D.expand h q U,map_sum,map_sum]
  simp only [evaluateForm,map_smul,smul_eq_mul,map_mul,cellLinear_conj,D.mulVec]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
