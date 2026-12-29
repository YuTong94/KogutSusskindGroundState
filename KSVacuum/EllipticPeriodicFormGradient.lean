import KSVacuum.EllipticPeriodicFormExact

/-!
# The scalar lift realizes every coarse gradient with zero microscopic energy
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

variable (w : g.Repeats m N) (p : f.Repeats l M) (U : Rect T m l → ℂ)

omit [NeZero N] [NeZero M] in
theorem exact_read (V : Signal (Rect T N M) 2) (b : ∀ τ x y : ℤ,
    (k:ℂ) * readC g f false false (slice (Energy.quotient T N M) V τ) x y = U (τ,x,y)) :
    rectRead g f (exactForm (rectFrame T N M) k V) =
      prescribed (gradients U) := by
  funext ⟨τ,a,x,y⟩
  rw [prescribed_at,gradient_at]
  let P := Energy.quotient T N M
  change (k:ℂ) * readC g f (decide (a = 0)) (decide (a = 1))
    (slice P (exactForm (image P axes) k V a) τ) x y = _
  fin_cases a
  · change (k:ℂ) * readC g f true false (slice P (Energy.grad k (image P axes).x V) τ) x y =
      U (τ,(x:ZMod m)+1,y) - U (τ,x,y)
    rw [grad_x,complex_east,mul_sub,b,b,Int.cast_add,Int.cast_one]
  · change (k:ℂ) * readC g f false true (slice P (Energy.grad k (image P axes).y V) τ) x y =
      U (τ,x,(y:ZMod l)+1) - U (τ,x,y)
    rw [grad_y,complex_north,mul_sub,b,b,Int.cast_add,Int.cast_one]
  change (k:ℂ) * readC g f false false (slice P (Energy.move (image P axes).time V - V) τ) x y =
    U ((τ:ZMod T)+1,x,y) - U (τ,x,y)
  rw [slice_sub,time_plus,complex_sub,mul_sub,b,b,
    Int.cast_add,Int.cast_one]

include w p in
theorem gradient_read :
    rectRead g f (exactForm (rectFrame T N M) k (scalarLift g f N M U)) =
      prescribed (gradients U) := by
  apply exact_read
  exact scalar_read w p U

variable (D : Columns g f T m l N M c) (h : N ∣ L) (q : M ∣ L) (hc : 0 < c)
include w p hc

theorem Columns.zero_gradient :
    Elliptic.energy k c (track h q k c (D.lift (gradients U))) = 0 := by
  have r := ((D.dual (gradients U)).minimum hc _
    ((gradient_read w p U).trans (D.read (gradients U)).symm)).1
  rw [rectAction,rectAction,exact_zero] at r
  rw [track_energy h q k hc,rectAction,le_antisymm r (action_nonneg _ _ hc _),mul_zero]

theorem Columns.gradient (x : Plane m l) (d : Fin T) :
    (D.matrix h q x d).mulVec (gradients U) = 0 := by
  funext i
  rw [D.mulVec]
  exact zero_pairing hc (D.zero_gradient w p U h q hc) _ _ _

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
