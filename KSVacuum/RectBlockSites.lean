import KSVacuum.RectBlockIndependent
import KSVacuum.EllipticPeriodicFormClock

/-!
# Spatial factors for the actual translated segment rule
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh Finset
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy
variable {k n m l N M T : ℕ}
  (g : Partition k N n) (f : Partition k M m)
  (x y τ : ℤ) (a : Fin 3) (U : Exhaustion.PlaneR)
  (P : Mesh k N M T n m l) (A : Edge N M T → ℍ)
  (i : Fin 3) (v : Vert N M T) (e : Edge n m l)

def Ordinary (g : Partition k N n) := ∀ x a, g.axis.pos x a = g.axis.t x + shift a

theorem ordinary_ofGrid (G : KSVacuum.Grid N n) (h : G.pitch = k) (e : 2 ∣ n) (p : 100 ≤ k) :
    Ordinary (ofGrid G h e p) := fun _ _ => rfl

theorem simple_length (h : Ordinary g) (s : Draw k) :
    (g.axis.pos (x+1) s - g.axis.pos x s).toNat =
      (g.axis.t (x+1) - g.axis.t x).toNat := by
  rw [h,h,add_sub_add_right_eq_sub]

theorem spatial_real (u w : AxisMap k) :
    Exhaustion.spatial u w i (fun z b => (U z b : ℂ)) x y =
      ((k * Exhaustion.readR u w (decide (i = 0)) (decide (i = 1)) U x y : ℝ) : ℂ) := by
  have q := congrArg Complex.im
    (complex_sub u w (decide (i = 0)) (decide (i = 1)) 0 0 x y)
  rw [sub_self,sub_self] at q
  simp only [Exhaustion.readC,Pi.zero_apply,Complex.zero_im] at q
  apply Complex.ext <;> simp [Exhaustion.spatial,Exhaustion.readC,q]

theorem read_east (h : Ordinary g) :
    k * Exhaustion.readR g.axis f.axis true false U x y =
      avg (fun z : Sample k => ∑ i ∈ range (g.axis.t (x+1) - g.axis.t x).toNat,
        U (g.axis.pos x z.1 + i) (f.axis.pos y z.2)) := by
  have w : (k:ℝ) ≠ 0 := by have := g.large; positivity
  simp only [Exhaustion.readR,AxisMap.sample,↓reduceIte,Bool.false_eq_true,
    AxisMap.L,AxisMap.M,Uneven.segment,simple_length g x h,avg_scale,mul_inv_cancel_left₀ w]
  rw [Cascade.average (Equiv.refl (Draw k × Draw k))]
  exact congrArg avg (funext fun u => avg_swap _ (fun (i : ℕ) z => U (g.axis.pos x u + i) (f.axis.pos y z)))

theorem read_north (h : Ordinary f) :
    k * Exhaustion.readR g.axis f.axis false true U x y =
      avg (fun z : Sample k => ∑ i ∈ range (f.axis.t (y+1) - f.axis.t y).toNat,
        U (g.axis.pos x z.1) (f.axis.pos y z.2 + i)) := by
  have w : (k:ℝ) ≠ 0 := by have := g.large; positivity
  simp only [Exhaustion.readR,AxisMap.sample,↓reduceIte,Bool.false_eq_true,
    AxisMap.L,AxisMap.M,Uneven.segment,simple_length f y h,avg_scale,mul_inv_cancel_left₀ w]
  rw [Cascade.average (Equiv.refl (Draw k × Draw k))]
  rfl

end KSVacuum.Haar.Forest.Rect.Linearized
