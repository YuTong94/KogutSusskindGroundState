import KSVacuum.EllipticCoverEnergyIdentify

/-!
# Expansion of every cover readout in its real nonnegative matrix coefficients
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

variable {g f : AxisMap k} {e l : Bool} {H : ℝ} {z p : Point} {a : Fin 3}

theorem sample_sum {I : Type} (g : AxisMap k) (e : Bool) (i : ℤ) {u : I → ℤ → ℝ}
    {U : ℤ → ℝ} (h : ∀ x, HasSum (fun j => u j x) (U x)) :
    HasSum (fun j => g.sample e (u j) i) (g.sample e U i) := by
  cases e
  · simp only [AxisMap.sample,Bool.false_eq_true,↓reduceIte,AxisMap.M,avg,smul_eq_mul]
    exact (hasSum_sum fun a _ => h _).mul_left _
  simp only [AxisMap.sample,↓reduceIte,AxisMap.L,avg,smul_eq_mul,segment]
  exact (hasSum_sum fun a _ => (hasSum_sum fun z _ => h _).mul_left _).mul_left _

theorem sample_scale (g : AxisMap k) (e : Bool) (i : ℤ) (u : ℤ → ℝ) (b : ℝ) :
    g.sample e (fun x => u x * b) i = g.sample e u i * b := by
  cases e <;>
    simp [AxisMap.sample,AxisMap.M,AxisMap.L,avg,segment,sum_mul,mul_assoc]

def basis (p : Point) : PlaneR := fun x y => if (x,y) = p then 1 else 0

theorem readR_sum (g f : AxisMap k) (e l : Bool) (U : PlaneR) (i j : ℤ) :
    HasSum (fun p : Point => readR g f e l (basis p) i j * U p.1 p.2)
      (readR g f e l U i j) := by
  have b (x y : ℤ) : HasSum (fun p : Point => basis p x y * U p.1 p.2) (U x y) := by
    refine (hasSum_ite_eq' (x,y) (U x y)).congr_fun fun p => ?_
    unfold basis
    split
    · subst p; exact one_mul _
    exact zero_mul _
  have h (x : ℤ) := sample_sum f l j (u := fun p y => basis p x y * U p.1 p.2) (b x)
  have q := sample_sum g e i (u := fun p x => f.sample l
    (fun y => basis p x y * U p.1 p.2) j) h
  simpa only [sample_scale,readR] using q

theorem read_delta (g f : AxisMap k) (e l : Bool) (p : Point) (i j : ℤ) :
    readC g f e l (delta p) i j = (readR g f e l (basis p) i j : ℂ) := by
  have b : (fun x y => (delta p x y).re) = basis p := by
    funext x y; simp [delta,basis,apply_ite Complex.re]
  have d : (fun x y => (delta p x y).im) = fun _ _ => (0:ℝ) := by
    funext x y; simp [delta,apply_ite Complex.im]
  have z := readR_sum g f e l (fun _ _ => 0) i j
  simp only [mul_zero] at z
  rw [readC,b,d,z.unique hasSum_zero]
  rfl

theorem row_sum (g f : AxisMap k) (a : Fin 3) (U : PlaneC) (z : Point) :
    HasSum (fun p : Point => entry g f a p z * U p.1 p.2) (spatial g f a U z.1 z.2) := by
  simp only [entry,spatial,read_delta,mul_assoc]
  apply HasSum.mul_left
  rw [Complex.hasSum_iff]
  simp only [Complex.re_ofReal_mul,Complex.im_ofReal_mul,readC]
  exact ⟨readR_sum ..,readR_sum ..⟩

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
