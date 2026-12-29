import KSVacuum.EllipticPeriodicFormTelescope

/-!
# Right inverses of the scalar average at every retained plane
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

def realLift (g f : AxisMap k) (N M : ℕ) (U : Plane m l → ℝ) (z : Plane N M) :=
  f.write false l M (fun i => g.write false m N (fun j => U (j,i)) z.1) z.2

theorem realLift_read (w : g.Repeats m N) (p : f.Repeats l M)
    (U : Plane m l → ℝ) (x y : ℤ) :
    readR g f false false (fun i j => realLift g f N M U (i,j)) x y = U (x,y) := by
  have e (i : ℤ) :
      f.sample false (fun j => realLift g f N M U (i,j)) y =
        g.write false m N (fun j => U (j,y)) i := by
    change f.sample false (cycle (f.write false l M (fun v => g.write false m N (fun j => U (j,v)) i))) y = _
    rw [p.value,p.exact]
    rfl
  rw [readR]
  simp_rw [e]
  change g.sample false (cycle (g.write false m N (fun j => U (j,y)))) x = _
  rw [w.value,w.exact]
  rfl

def complexLift (g f : AxisMap k) (N M : ℕ) (U : Plane m l → ℂ) (z : Plane N M) : ℂ :=
  ⟨realLift g f N M (fun i => (U i).re) z,realLift g f N M (fun i => (U i).im) z⟩

theorem complexLift_read (w : g.Repeats m N) (p : f.Repeats l M)
    (U : Plane m l → ℂ) (x y : ℤ) :
    readC g f false false (fun i j => complexLift g f N M U (i,j)) x y = U (x,y) :=
  Complex.ext (realLift_read w p (fun i => (U i).re) x y) (realLift_read w p (fun i => (U i).im) x y)

def scalarLift (g f : AxisMap k) (N M : ℕ) [NeZero N] [NeZero M] (U : Rect T m l → ℂ) :
    Signal (Rect T N M) 2 :=
  ⟨fun z => complexLift g f N M (fun v => U (z.1,v) / k) z.2,
    Memℓp.of_summable (expo 2) (hasSum_fintype _).summable⟩

theorem scalar_read (w : g.Repeats m N) (p : f.Repeats l M) (U : Rect T m l → ℂ) (τ x y : ℤ) :
    (k:ℂ) * readC g f false false
      (slice (Energy.quotient T N M) (scalarLift g f N M U) τ) x y = U (τ,x,y) := by
  change (k:ℂ) * readC g f false false
      (fun i j => complexLift g f N M (fun v => U (τ,v) / k) (i,j)) x y = _
  have hk : (k:ℂ) ≠ 0 := by have := g.large; positivity
  rw [complexLift_read w p,mul_div_cancel₀ _ hk]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
