import KSVacuum.EllipticPeriodicFormDerivative

/-!
# Bounds on the oriented electric loop by the neighborhood norms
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

open Hessian
variable (w : g.Regular m N) (p : f.Regular l M) (b₁ : ColumnMass g m N)
    (b₂ : ColumnMass f l M) {v : Nodes L}
variable (h : N ∣ L) (q : M ∣ L) (Y : VectorField (Rect T N M) 2)
    (c : ℝ) (x y : ℤ) (d : Fin T)

def vicinity (g f : AxisMap k) (m l N M L : ℕ) [NeZero m] [NeZero l] [NeZero N] [NeZero M]
    (x y : ℤ) := zone g f N M L (neighbors ((x:ZMod m),(y:ZMod l)))

theorem step_x (x y : ℤ) :
    (grid m l).d ((↑(x+1):ZMod m),(y:ZMod l)) (x,y) ≤ 1 := by
  rw [Int.cast_add,Int.cast_one,Grid.flip,Grid.d]
  rw [← Nat.cast_one (R := ℝ),Nat.cast_le]
  exact max_le (one_step _) (by rw [Grid.self]; decide)

theorem step_y (x y : ℤ) :
    (grid m l).d ((x:ZMod m),(↑(y+1):ZMod l)) (x,y) ≤ 1 := by
  rw [Int.cast_add,Int.cast_one,Grid.flip,Grid.d]
  rw [← Nat.cast_one (R := ℝ),Nat.cast_le]
  exact max_le (by rw [Grid.self]; decide) (one_step _)

include w p b₁ b₂

theorem voltage_bound (t : ℝ) {i j : ℤ} (ha : a ≠ 2)
    (r : (grid m l).d ((i:ZMod m),(j:ZMod l)) (x,y) ≤ 1) :
    let S := track h q k c Y
    ‖voltage g f c t (S d) (S (d-1)) a i j‖ ≤
      16 * ‖cut (vicinity g f m l N M L x y) (slabVelocity k c t a (S d) (S (d-1)))‖ :=
  local_probe w p b₁ b₂ _ _ i j (invariant_elec h q Y k c t d ha) r

theorem around_bound (t : ℝ) :
    let S := track h q k c Y
    let Z := vicinity g f m l N M L x y
    ‖around g f x y c t (S d) (S (d-1))‖ ≤
      32*‖cut Z (slabVelocity k c t 0 (S d) (S (d-1)))‖ +
      32*‖cut Z (slabVelocity k c t 1 (S d) (S (d-1)))‖ := by
  have s : (grid m l).d ((x:ZMod m),(y:ZMod l)) (x,y) ≤ 1 := by simp [Grid.zero]
  have a {i j : ℤ} {b : Fin 3} (q' : b ≠ 2)
      (v : (grid m l).d ((i:ZMod m),(j:ZMod l)) (x,y) ≤ 1) :=
    voltage_bound w p b₁ b₂ h q Y c x y d t q' v
  dsimp only [around,turn]
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_sub_le ..) (norm_sub_le ..)).trans
  linarith only [a (by decide : (1:Fin 3) ≠ 2) (step_x x y),
    a (by decide : (1:Fin 3) ≠ 2) s,a (by decide : (0:Fin 3) ≠ 2) (step_y x y),
    a (by decide : (0:Fin 3) ≠ 2) s]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
