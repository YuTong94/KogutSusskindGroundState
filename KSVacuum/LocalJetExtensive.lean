import KSVacuum.LocalJetIterate

/-!
# From eight local derivatives to an extensive fourth-order error
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {U : Fields I} {t : ℕ} (geo : G.Growth V s) (hV : 0 ≤ V)
  (p : 0 < α)

def bulkPrice (V α B : ℝ) (s : ℕ) :=
  let H := heatBill V α B s 2
  H+H*H

structure LocalData (G : Grid I) (α B : ℝ) (U : Fields I) : Prop where
  nonneg : 0 ≤ B
  estimates : ∀ x, ∀ i ≤ 3, Spatial G α 8 B x (U i)

namespace LocalData
variable (a : LocalData G α B U)
include a

theorem gradient : GradientPrice U B :=
  ⟨a.nonneg,fun n hn i x => (a.estimates x n hn).axis_bound (by decide) i⟩

include geo hV p

theorem spatial (x : I → ℝ) :
    Through G (α/4/4/4) 2 3 (heatBill V α B s 2) x U :=
  heat_derivatives geo hV p a.nonneg (a.estimates x)

theorem positive : 0 ≤ bulkPrice V α B s := by
  have q := (a.spatial geo hV p 0).pos
  unfold bulkPrice
  positivity

theorem extensive : Price U (Fintype.card I * bulkPrice V α B s) := by
  have b := a.positive geo hV p
  have c := Nat.cast_nonneg (α := ℝ) (Fintype.card I)
  refine ⟨mul_nonneg c b,?_,?_⟩
  · intro i hi x
    rw [layer,ite_eq_left hi]
    have v := a.spatial geo hV p x
    exact (v.previous i hi (3-i) (by omega)).trace_value.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg v.pos v.pos)) c)
  intro i hi j hj _ k hk l hl x
  simp only [layer]
  split
  · split
    · have v := a.spatial geo hV p x
      have y := v.previous k hk (i-k) (by omega)
      have z := v.previous l hl (j-l) (by omega)
      exact (y.join_value z (by decide) (by decide)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left v.pos) c)
    rw [join_zero]
    simpa only [abs_zero] using mul_nonneg c b
  rw [zero_join]
  simpa only [abs_zero] using mul_nonneg c b

theorem logarithm {q : (I → ℝ) → I → ℝ} (v : CompactRange q) (h : Data q U)
    {z : ℝ} (hz : 0 < z) (hu : z ≤ 1) :
    |-log (Perturbed.Variance.normalized z (cubic z U)) - polynomial U z| ≤
      82 * (Fintype.card I * bulkPrice V α B s) * z^4 :=
  (h.heat v (a.extensive geo hV p) hz hu).2

end LocalData

end KSVacuum.Hessian.Coordinates
