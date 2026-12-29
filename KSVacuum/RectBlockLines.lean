import KSVacuum.RectBlockSites

/-!
# Quaternion segments and physical displacement in each color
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

def colourLinear (a : Fin 3) : ℍ →ₗ[ℝ] ℝ where
  toFun q := colour q a
  map_add' := colour_add a
  map_smul' r q := by fin_cases a <;> simp [colour] <;> ring

theorem sum_line (d : ℕ) :
    colour (Rect.segment (TreeChart.linear A) v i d).toAdd a =
      ∑ j ∈ range d, colour (A (shiftAt v i j,i)) a := by
  induction d with
  | zero => fin_cases a <;> simp [Rect.segment,colour]
  | succ d h =>
    rw [segment_tail,toAdd_mul,colour_add,h,sum_range_succ]
    rfl

theorem mean_line :
    colour (plain P A e) a =
      avg (fun z : Sample k => ∑ j ∈ range (P.span e.1 e.2),
        colour (A (shiftAt (offsetAt (P.anchor e.1) (shift z.1) (shift z.2)) e.2 j,e.2)) a) := by
  change colourLinear a (plain P A e) = _
  rw [plain,avg,map_smul,_root_.map_sum,avg]
  exact congrArg _ (sum_congr rfl fun _ _ => sum_line a A _ _ _)

theorem read_time (V : ℕ → Exhaustion.PlaneR) :
    k * Exhaustion.readR g.axis f.axis false false
      (fun i j => (k:ℝ)⁻¹ * ∑ b ∈ range k, V b i j) x y =
      avg (fun z : Sample k => ∑ b ∈ range k, V b (g.axis.pos x z.1) (f.axis.pos y z.2)) := by
  have w : (k:ℝ) ≠ 0 := by have := g.large; positivity
  simp only [Exhaustion.readR,AxisMap.sample,Bool.false_eq_true,↓reduceIte,AxisMap.M,
    avg_scale,mul_inv_cancel_left₀ w]
  rw [Cascade.average (Equiv.refl (Draw k × Draw k))]
  rfl

end KSVacuum.Haar.Forest.Rect.Linearized
