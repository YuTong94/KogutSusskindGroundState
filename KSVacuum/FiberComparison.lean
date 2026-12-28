import KSVacuum.FiberChart
import KSVacuum.MicroReduction

/-!
# One cover kernel per scale for all three comparisons in Section 6
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Quaternion
namespace KSVacuum.Physical.Microscopic
open Haar Weak Oscillator TimeRing
set_option maxRecDepth 8000

variable {N L M m n k : ℕ} {x c α δ t a B b D A J : ℝ} {hm : 1 < m} {q : Threshold}
  {p : Constants m q c} {g : Split m hm N x} {hx : 0 < x} {hδ : 0 < c*g.b/x}
  {d : Size N}

abbrev Fixed (u : Conversion a B b D A x) (v : Regular d p g hx hδ n J) (k : ℕ) (α : ℝ) :=
  FiberChart u d.pos hm g.pos k n g.coarse p.chart g.b α c (v.inserted α)

structure FiberComparison (d : Size N) (p : Constants m q c) (g : Split m hm N x)
    (hx : 0 < x) (hδ : 0 < c*g.b/x) (J a B b D A : ℝ) where
  layers : Conversion a B b D A x
  short : Regular d p g hx hδ (q.periods (c*g.b/x)) J
  long : Regular d p g hx hδ (2*q.periods (c*g.b/x)) J
  first : Fixed layers short 1 1
  second : Fixed layers long 2 1
  half : Fixed layers long 2 (1/2)
  tails : ∃ j : Fin (2*q.periods (c*g.b/x)), Tail d g hx hδ p j

theorem FiberComparison.assemble (v : FiberComparison d p g hx hδ J a B b D A)
    (hA : 0 ≤ A) (hR : 6/CircleLog.exponent a B b D ≤ R x)
    (hf : Mesh.Fine m (c*g.b/x)) (he : defect a B b D A x ≤ p.chart.remainder x/2) :
    Nonempty (Comparison d p g hx hδ J) := by
  obtain ⟨z,h⟩ := v.layers.slope hA hx hR
  have ht : 0 < q.periods (c*g.b/x) := lt_of_lt_of_le (by decide) (periods_ge q hδ)
  obtain ⟨u⟩ := v.first.thermal h he ht (by decide) (by decide) (one_mul _).symm
    hδ hf (by norm_num) le_rfl
  obtain ⟨w⟩ := v.second.thermal h he ht (by decide) le_rfl rfl hδ hf (by norm_num) le_rfl
  obtain ⟨y⟩ := v.half.thermal h he ht (by decide) le_rfl rfl hδ hf le_rfl (by norm_num)
  exact ⟨⟨v.layers.shift _ _ z,v.short,v.long,u,w,y,v.tails⟩⟩

end KSVacuum.Physical.Microscopic
