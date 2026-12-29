import KSVacuum.EllipticPeriodicFormScalar

/-!
# Exact fields, zero energy and gradient data on rectangular cycles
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

variable {G : Type} [AddCommGroup G]

def exactForm (e : Energy.Frame G) (k : ℕ) (U : Signal G 2) : VectorField G 2 :=
  ![Energy.grad k e.x U,Energy.grad k e.y U,Energy.move e.time U - U]

theorem mixed {p : ENNReal} [Fact (1 ≤ p)] [Fact (p < ⊤)] (x y : G) (k : ℕ) (U : Signal G p) :
    Energy.grad k x (Energy.grad k y U) = Energy.grad k y (Energy.grad k x U) := by
  simp only [Energy.grad,map_smul,map_sub,← smul_sub]
  rw [move_comm x y]
  simp only [smul_sub]
  abel

theorem exact_zero (e : Energy.Frame G) (k : ℕ) (c : ℝ) (U : Signal G 2) :
    Energy.action e k c (exactForm e k U) = 0 := by
  have a : Energy.magnetic e k (exactForm e k U) = 0 := sub_eq_zero.mpr (mixed e.x e.y k U)
  have b : electricX e k (exactForm e k U) = 0 := by
    change Energy.move e.time (Energy.grad k e.x U) - Energy.grad k e.x U -
      Energy.grad k e.x (Energy.move e.time U - U) = 0
    rw [Energy.grad_sub,moved_grad,sub_self]
  have t : electricY e k (exactForm e k U) = 0 := by
    change Energy.move e.time (Energy.grad k e.y U) - Energy.grad k e.y U -
      Energy.grad k e.y (Energy.move e.time U - U) = 0
    rw [Energy.grad_sub,moved_grad,sub_self]
  rw [Energy.action,Energy.diagonal,a,b,t]
  simp

def gradients (U : Rect T m l → ℂ) (j : Label T m l) : ℂ :=
  let t := (j.1.val:ZMod T)
  let x := j.2.2.1
  let y := j.2.2.2
  ![U (t,x+1,y) - U (t,x,y), U (t,x,y+1) - U (t,x,y), U (t+1,x,y) - U (t,x,y)] j.2.1

omit [NeZero m] [NeZero l] in
theorem gradient_at (U : Rect T m l → ℂ) (τ : ℤ) (a : Fin 3) (x y : ℤ) :
    gradients U (τ,a,x,y) =
      ![U (τ,x+1,y) - U (τ,x,y), U (τ,x,y+1) - U (τ,x,y), U (τ+1,x,y) - U (τ,x,y)] a := by
  have t : ((τ:Fin T).val:ZMod T) = (τ:ZMod T) := by
    rw [Fin.val_intCast,← ZMod.val_intCast,Int.toNat_natCast,ZMod.natCast_zmod_val]
  simp only [gradients,t]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
