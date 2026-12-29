import KSVacuum.RectTreeDerivative

/-!
# The tangent of a signed tree transport is its additive line integral
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)

def linear (A : Edge N M T → ℍ) := fun e => ofAdd (A e)

def potential (A : Edge N M T → ℍ) :=
  (connector (linear A) x (z 0) (z 1)).toAdd +
  (walk (linear A) (offsetAt x (z 0) (z 1)) 2 (z 2)).toAdd

def circulation (A : Edge N M T → ℍ) :=
  potential x z A + A (arrive x z,i) - potential x (advanceAt i z 1) A

include h

theorem edge_rate (e : Edge N M T) : Rate (fun t => U t e) (A e) :=
  ⟨by simp [h.at_zero],h.rate e⟩

theorem segment_rate (q : ℕ) : Rate (fun t => segment (U t) x i q)
    (segment (linear A) x i q).toAdd := by
  induction q generalizing x with
  | zero => exact .one
  | succ q ih =>
    simp only [segment,toAdd_mul,linear,toAdd_ofAdd]
    exact (edge_rate h _).mul (ih _)

theorem walk_rate (d : ℤ) :
    Rate (fun t => walk (U t) x i d) (walk (linear A) x i d).toAdd := by
  cases d with
  | ofNat q => exact segment_rate _ _ h _
  | negSucc q =>
    simp only [walk,toAdd_inv]
    exact (segment_rate _ _ h _).inv

theorem potential_rate : Rate (fun t => ordered x z (U t)) (potential x z A) := by
  rw [potential,connector,toAdd_mul]
  exact ((walk_rate _ _ h _).mul (walk_rate _ _ h _)).mul (walk_rate _ _ h _)

theorem loop_rate : Rate (fun t => loop (U t) x z i) (circulation x z i A) := by
  rw [circulation,sub_eq_add_neg]
  exact ((potential_rate _ _ h).mul (edge_rate h _)).mul (potential_rate _ _ h).inv

theorem chi_deriv (j : Fin 3) :
    HasDerivAt (fun t => chi x z i (U t) j) (colour (circulation x z i A) j) 0 :=
  (loop_rate x z i h).angle_rate j

end KSVacuum.Haar.Forest.Rect.TreeChart
