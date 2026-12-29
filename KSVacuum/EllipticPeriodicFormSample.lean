import KSVacuum.EllipticPeriodicFormGradient

/-!
# Periodic scalar average and evaluation at all output knots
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

variable (w : g.Repeats m N) (p : f.Repeats l M)
variable (U : Signal (Rect T N M) 2)

def meanR (g f : AxisMap k) (m l : ℕ) (U : Plane N M → ℝ) (j : Plane m l) :=
  g.read false N m (fun z => f.read false M l (fun v => U (z,v)) j.2) j.1

omit [NeZero N] [NeZero M] in
include w p in
theorem meanR_eq (V : Plane N M → ℝ) (x y : ℤ) :
    meanR g f m l V (x,y) = readR g f false false (fun i j => V (i,j)) x y := by
  change cycle (g.read false N m (fun z => cycle (f.read false M l (fun v => V (z,v))) y)) x = _
  simp_rw [Cascade.cover p]
  rw [Cascade.cover w]
  rfl

def scalarMean (g f : AxisMap k) (m l : ℕ) (U : Signal (Rect T N M) 2) (z : Rect T m l) :=
  (k:ℂ) * (⟨meanR g f m l (fun v => (U (z.1,v)).re) z.2,
    meanR g f m l (fun v => (U (z.1,v)).im) z.2⟩ : ℂ)

omit [NeZero T] [NeZero N] [NeZero M] in
include w p in
theorem mean_at (τ x y : ℤ) :
    (k:ℂ) * readC g f false false (slice (Energy.quotient T N M) U τ) x y =
      scalarMean g f m l U (τ,x,y) := by
  unfold scalarMean
  exact congrArg ((k:ℂ) * ·) (Complex.ext
    (meanR_eq w p (fun v => (U (τ,v)).re) x y).symm
    (meanR_eq w p (fun v => (U (τ,v)).im) x y).symm)

open Hessian

def rootValues (g f : AxisMap k) (m l : ℕ) (U : Signal (Rect T N M) 2) (z : Rect T m l) :=
  (k:ℂ)*U (z.1,anchorAt g f N M z.2)

def rootLift (g f : AxisMap k) (N M : ℕ) [NeZero N] [NeZero M] (V : Rect T m l → ℂ) :
    Signal (Rect T N M) 2 :=
  ⟨fun z => V (z.1,inCell g f m l z.2)/k,Memℓp.of_summable (expo 2) (hasSum_fintype _).summable⟩

include w p in
theorem roots_onto (V : Rect T m l → ℂ) :
    rootValues g f m l (rootLift g f N M V) = V := by
  funext z
  change (k:ℂ) * (V (z.1,cellIndex g m (knot g N z.2.1),cellIndex f l (knot f M z.2.2))/k) = _
  rw [cell_knot w,cell_knot p,mul_div_cancel₀ _ (k_ne g)]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
