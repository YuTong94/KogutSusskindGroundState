import KSVacuum.RootedJetReadSlot
import KSVacuum.RectBlockPotential
import KSVacuum.RectBlockExponential

/-!
# Additive gauge directions and their vanishing tree readings
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas Mesh TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow hiding tip
variable {N M T n m l : ℕ}
  {φ : Vert N M T → ℍ} (p : ∀ x, (φ x).re = 0)
  (x : Vert N M T) (v : Energy.Lattice) (i : Series.Slot)

def gaugePath (φ : Vert N M T → ℍ) (t : ℝ) (x : Vert N M T) : GroupQ :=
  rotate (t • colour (φ x))

include p

theorem gaugePath_rate :
    TreeChart.Rate (fun t => gaugePath φ t x) (φ x) := by
  have h := exponential_tangent (N := N) (M := M) (T := T) (fun _ => colour (φ x))
  have a := edge_rate h (x,0)
  change TreeChart.Rate (fun t => gaugePath φ t x) (embed (colour (φ x))) at a
  have e : embed (colour (φ x)) = φ x :=
    congrFun (imaginary_colourField (fun _ : Edge N M T => φ x) (fun _ => p x)) (x,0)
  rw [e] at a
  exact a

theorem gradient_path :
    Tangent (fun t => changeFrame 1 (gaugePath φ t)) (gradQ φ) := by
  have h (e : Edge N M T) :
      TreeChart.Rate (fun t => changeFrame 1 (gaugePath φ t) e) (gradQ φ e) := by
    have u := ((gaugePath_rate p e.1).inv.mul TreeChart.Rate.one).mul (gaugePath_rate p (tip e))
    rw [add_zero,neg_add_eq_sub] at u
    exact u
  exact ⟨funext fun e => (h e).zero,fun e => (h e).deriv⟩

theorem read_gradient_zero : readSlot N M T v i (gradQ φ) = 0 := by
  let z := displace v (Energy.Flow.origin i.1)
  let x := project N M T v
  let j := i.1.2.1
  have a := chi_deriv x z j (gradient_path p) i.2
  have b : Tangent (fun _ => (1 : Edge N M T → GroupQ)) 0 :=
    ⟨rfl,fun _ => hasDerivAt_const _ _⟩
  have e : loop 1 x z j = 1 := (loop_rate x z j b).zero
  simp only [chi,loop_frame,e,mul_one,inv_mul_cancel] at a
  exact a.unique (hasDerivAt_const _ _)

def PreservesGradients (L : (Edge n m l → Color) →ₗ[ℝ] (Edge N M T → ℍ)) :=
  ∀ φ : Vert n m l → ℍ, (∀ x, (φ x).re = 0) →
    ∃ ψ : Vert N M T → ℍ, (∀ x, (ψ x).re = 0) ∧ L (colourField (gradQ φ)) = gradQ ψ

end KSVacuum.Haar.Forest.Rect.Linearized
