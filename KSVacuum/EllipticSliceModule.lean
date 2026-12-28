import KSVacuum.EllipticCellTrace

/-!
# Linear structure on physical endpoint and force data
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory
variable {Z : Finset (Site N)}

namespace Slice

def toPair (N : ℕ) : Slice N ≃ Fields N × Fields N where
  toFun Q := (Q.field,Q.force)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (N : ℕ) : AddCommGroup (Slice N) := (toPair N).addCommGroup

def toAdd (N : ℕ) : Slice N ≃+ Fields N × Fields N where
  toEquiv := toPair N
  map_add' _ _ := rfl

instance (N : ℕ) : Module ℂ (Slice N) := AddEquiv.module ℂ (toAdd N)

def first (N : ℕ) : Slice N →ₗ[ℂ] Fields N where
  toFun Q := Q.field
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def second (N : ℕ) : Slice N →ₗ[ℂ] Fields N where
  toFun Q := Q.force
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NeZero N] in
@[simp] theorem field_add (Q U : Slice N) : (Q+U).field = Q.field + U.field := rfl

omit [NeZero N] in
@[simp] theorem field_sub (Q U : Slice N) : (Q-U).field = Q.field - U.field := rfl

omit [NeZero N] in
@[simp] theorem field_smul (a : ℂ) (Q : Slice N) : (a • Q).field = a • Q.field := rfl

omit [NeZero N] in
@[simp] theorem field_zero : (0 : Slice N).field = 0 := rfl

omit [NeZero N] in
theorem field_sum {I : Type} (s : Finset I) (f : I → Slice N) :
    (∑ i ∈ s, f i).field = ∑ i ∈ s, (f i).field := map_sum (first N) f s

end Slice

theorem mag_add (k : ℕ) (c t : ℝ) (Q U Q' U' : Slice N) :
    magnetic k c t (Q+Q') (U+U') = magnetic k c t Q U + magnetic k c t Q' U' := by
  simp only [magnetic,joinTrace,Slice.field_add,map_add]
  abel

theorem mag_smul (k : ℕ) (c t : ℝ) (a : ℂ) (Q U : Slice N) :
    magnetic k c t (a • Q) (a • U) = a • magnetic k c t Q U := by
  simp only [magnetic,joinTrace,Slice.field_smul,map_smul,smul_add]

theorem speed_add (k : ℕ) (c t : ℝ) (i : Fin 3) (Q U Q' U' : Slice N) :
    slabVelocity k c t i (Q+Q') (U+U') =
      slabVelocity k c t i Q U + slabVelocity k c t i Q' U' := by
  simp only [slabVelocity,velocity,Slice.field_add,map_add,map_sub]
  abel

theorem speed_smul (k : ℕ) (c t : ℝ) (i : Fin 3) (a : ℂ) (Q U : Slice N) :
    slabVelocity k c t i (a • Q) (a • U) = a • slabVelocity k c t i Q U := by
  simp only [slabVelocity,velocity,Slice.field_smul,map_smul,map_sub,smul_sub,smul_add]

def magLinear (k : ℕ) (c t : ℝ) (N : ℕ) [NeZero N] : Slice N × Slice N →ₗ[ℂ] Nodes N where
  toFun x := magnetic k c t x.1 x.2
  map_add' _ _ := mag_add ..
  map_smul' _ _ := mag_smul ..

def speedLinear (k : ℕ) (c t : ℝ) (i : Fin 3) (N : ℕ) [NeZero N] :
    Slice N × Slice N →ₗ[ℂ] Nodes N where
  toFun x := slabVelocity k c t i x.1 x.2
  map_add' _ _ := speed_add ..
  map_smul' _ _ := speed_smul ..

end KSVacuum.Uneven.Slab.Elliptic
