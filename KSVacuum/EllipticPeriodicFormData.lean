import KSVacuum.EllipticPeriodicFormStationary
import KSVacuum.EllipticPeriodicUniform

/-!
# Finite rectangular output data and their oriented unit vectors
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

abbrev Label (T m l : ℕ) := Fin T × Edge m l
abbrev Data (T m l : ℕ) := Label T m l → ℂ

def index (v : Rect T m l) (a : Fin 3) : Label T m l :=
  ((ZMod.finEquiv T).symm v.1,a,v.2)

def output (F : Data T m l) : VectorField (Rect T m l) 2 :=
  fun a => ⟨fun v => F (index v a),Memℓp.of_summable (expo 2) (hasSum_fintype _).summable⟩

def outputMap : Data T m l →ₗ[ℂ] VectorField (Rect T m l) 2 where
  toFun := output
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def prescribed (F : Data T m l) := Energy.onCover T m l (output F)

theorem prescribed_at (F : Data T m l) (z : Index) :
    prescribed F z = F (z.1,z.2.1,z.2.2.1,z.2.2.2) := by
  change F ((ZMod.finEquiv T).symm (z.1:ZMod T),z.2.1,z.2.2.1,z.2.2.2) = _
  rw [map_intCast]

theorem target_one (j : Label T m l) :
    prescribed (Pi.single j 1) = target j.1 j.2 := by
  rcases j with ⟨d,a,x,y⟩
  funext z
  rw [prescribed_at,Pi.single_apply]
  simp only [target,atLink,pulseAt]
  have t : ((z.1:Fin T) = d) ↔ (z.1:ZMod T) = (d.val:ℤ) := by
    rw [← (ZMod.finEquiv T).injective.eq_iff,map_intCast,Int.cast_natCast]
    rw [show (ZMod.finEquiv T) d = (d.val:ZMod T) by
      rw [← map_natCast (ZMod.finEquiv T) d.val,Fin.cast_val_eq_self]]
  have u : Energy.quotient T m l (z.1,z.2.2) = Energy.quotient T m l (d.val,x.val,y.val) ↔
      (z.1:ZMod T) = (d.val:ℤ) ∧ (z.2.2.1:ZMod m) = x ∧ (z.2.2.2:ZMod l) = y := by
    change (((z.1:ZMod T),(z.2.2.1:ZMod m),(z.2.2.2:ZMod l)) =
      ((↑(d.val:ℤ):ZMod T),(↑(x.val:ℤ):ZMod m),(↑(y.val:ℤ):ZMod l))) ↔ _
    simp only [Prod.mk.injEq,Int.cast_natCast,ZMod.natCast_zmod_val]
  simp only [Prod.mk.injEq,t,u,and_left_comm]

omit [NeZero T] in
theorem basis_sum (F : Data T m l) : ∑ j, F j • Pi.single j (1:ℂ) = F := by
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
