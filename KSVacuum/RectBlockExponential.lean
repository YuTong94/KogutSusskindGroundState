import KSVacuum.RectBlockAngles

/-!
# Realization of arbitrary skew link arrays and equality of measured tangents
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh StarBlock Finset
variable {k n m l r N M T : ℕ}
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A) (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
  (i : Fin 3) (a b d : ℤ) (p : Port)
open Metric

def exponential (X : Edge N M T → Color) (t : ℝ) : Edge N M T → GroupQ :=
  fun e => rotate (t • X e)

def imaginary (X : Edge N M T → Color) (e : Edge N M T) := embed (X e)

theorem exponential_tangent (X : Edge N M T → Color) : Tangent (exponential X) (imaginary X) := by
  refine ⟨by funext e; simp [exponential],fun e => ?_⟩
  have g : HasDerivAt (fun t : ℝ => t • X e) (X e) 0 := Hessian.radial_derivative (X e) _
  have d := exp_tangent.comp_hasDerivAt_of_eq 0 g (zero_smul ℝ (X e)).symm
  simp only [exponential,show ∀ a, reprQ (rotate a) = NormedSpace.exp (embed a) from rotate_val]
  exact d

theorem colour_embed (x : Color) : colour (embed x) = x := by
  funext i
  have c : colour (embed x) i = tangentCoord i (embed x) := by
    fin_cases i <;> simp [colour,tangentCoord,axisQ,Quaternion.inner_def]
  exact c.trans (embed_coord x i)

@[simp] theorem colourField_imaginary (X : Edge N M T → Color) :
    colourField (imaginary X) = X := funext fun e => colour_embed (X e)

theorem imaginary_colourField (A : Edge N M T → ℍ) (a : ∀ e, (A e).re = 0) :
    imaginary (colourField A) = A := by
  funext e
  have t := congrArg colour (from_imaginary (A e) (a e))
  rw [colour_embed] at t
  rw [imaginary,colourField,← t,from_imaginary _ (a e)]

include h in
theorem Tangent.eq_of_near {V : ℝ → Edge N M T → GroupQ} {B : Edge N M T → ℍ}
    (h' : Tangent V B) (e : U =ᶠ[𝓝 0] V) : A = B := by
  funext i
  exact (h.rate i).unique ((h'.rate i).congr_of_eventuallyEq
    (e.mono fun t q => by simp only [q]))

end KSVacuum.Haar.Forest.Rect.Linearized
