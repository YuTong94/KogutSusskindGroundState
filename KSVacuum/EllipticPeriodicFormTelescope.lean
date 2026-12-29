import KSVacuum.EllipticPeriodicFormBound

/-!
# The two averaged spatial differences on arbitrary cover planes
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

theorem nodal_sub (g : AxisMap k) (u v : ℤ → ℝ) (i : ℤ) :
    g.M (fun x => u x - v x) i = g.M u i - g.M v i := by
  rw [AxisMap.M,avg_sub]
  rfl

theorem sample_sub (g : AxisMap k) (b : Bool) (u v : ℤ → ℝ) (i : ℤ) :
    g.sample b (fun x => u x - v x) i = g.sample b u i - g.sample b v i := by
  cases b
  · exact nodal_sub g u v i
  simp only [AxisMap.sample,↓reduceIte,AxisMap.L,segment,sum_sub_distrib,mul_sub,avg_sub]

theorem sample_mul_sub (g : AxisMap k) (b : Bool) (u v : ℤ → ℝ) (i : ℤ) :
    g.sample b (fun x => (k:ℝ) * (u x - v x)) i =
      k * (g.sample b u i - g.sample b v i) := by
  simp_rw [mul_comm (k:ℝ)]
  rw [sample_scale,sample_sub]

theorem read_east (g f : AxisMap k) (b : Bool) (U : PlaneR) (x y : ℤ) :
    readR g f true b (fun i j => (k:ℝ) * (U (i+1) j - U i j)) x y =
      readR g f false b U (x+1) y - readR g f false b U x y := by
  simp only [readR,sample_mul_sub f b]
  exact congrFun (g.gradient (fun i => f.sample b (U i) y)) x

theorem read_north (g f : AxisMap k) (b : Bool) (U : PlaneR) (x y : ℤ) :
    readR g f b true (fun i j => (k:ℝ) * (U i (j+1) - U i j)) x y =
      readR g f b false U x (y+1) - readR g f b false U x y := by
  have a (i : ℤ) : f.sample true (fun j => (k:ℝ) * (U i (j+1) - U i j)) y =
      f.sample false (U i) (y+1) - f.sample false (U i) y :=
    congrFun (f.gradient (U i)) y
  simp only [readR,a]
  exact sample_sub g b (fun i => f.sample false (U i) (y+1)) (fun i => f.sample false (U i) y) x

theorem complex_east (g f : AxisMap k) (b : Bool) (U : PlaneC) (x y : ℤ) :
    readC g f true b (Exhaustion.diff k 0 1 U) x y =
      readC g f false b U (x+1) y - readC g f false b U x y := by
  apply Complex.ext <;> simp [readC,Exhaustion.diff,Exhaustion.shift]
  · exact read_east g f b (fun i j => (U i j).re) x y
  exact read_east g f b (fun i j => (U i j).im) x y

theorem complex_north (g f : AxisMap k) (b : Bool) (U : PlaneC) (x y : ℤ) :
    readC g f b true (Exhaustion.diff k 1 1 U) x y =
      readC g f b false U x (y+1) - readC g f b false U x y := by
  apply Complex.ext <;> simp [readC,Exhaustion.diff,Exhaustion.shift]
  · exact read_north g f b (fun i j => (U i j).re) x y
  exact read_north g f b (fun i j => (U i j).im) x y

theorem real_sub (g f : AxisMap k) (a b : Bool) (U V : PlaneR) (x y : ℤ) :
    readR g f a b (U - V) x y = readR g f a b U x y - readR g f a b V x y := by
  have r (i : ℤ) : f.sample b ((U - V) i) y = f.sample b (U i) y - f.sample b (V i) y :=
    sample_sub f b (U i) (V i) y
  simp only [readR,r]
  exact sample_sub g a (fun i => f.sample b (U i) y) (fun i => f.sample b (V i) y) x

theorem complex_sub (g f : AxisMap k) (a b : Bool) (U V : PlaneC) (x y : ℤ) :
    readC g f a b (U - V) x y = readC g f a b U x y - readC g f a b V x y := by
  apply Complex.ext <;> simp only [readC,Pi.sub_apply,Complex.sub_re,Complex.sub_im]
  · exact real_sub g f a b (fun i j => (U i j).re) (fun i j => (V i j).re) x y
  exact real_sub g f a b (fun i j => (U i j).im) (fun i j => (V i j).im) x y

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
