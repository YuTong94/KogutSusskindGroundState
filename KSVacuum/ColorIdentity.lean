import KSVacuum.LinkSpin

/-!
# The three imaginary quaternion generators

The completeness relation for the three tangent directions gives the
trace contraction in the Casimir of a product of matrix elements.
-/

noncomputable section
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical
open Haar

def color (k : Fin 3) : ℍ :=
  ⟨0,if k = 0 then 1 else 0,if k = 1 then 1 else 0,if k = 2 then 1 else 0⟩

theorem axis_color {N : ℕ} (hn : 0 < N) (i : Generator N) :
    axisOf hn i = color i.2.2 := by
  obtain ⟨a,v,k⟩ := i
  fin_cases k <;> ext <;> simp [axisOf,color,angularField,edgeOf,liftSite,residue_nat]

def turn (k : Fin 3) (a : ℍ) := star (color k)*a

theorem turn_twice (k : Fin 3) (a : ℍ) : turn k (turn k a) = -a := by
  have e : star (color k) * star (color k) = -1 := by
    fin_cases k <;> ext <;> norm_num [color,Quaternion.re_mul]
  rw [turn,turn,← mul_assoc,e,neg_one_mul]

theorem cyclic (q r : ℍ) : (q*r).re = (r*q).re := by
  rw [Quaternion.re_mul,Quaternion.re_mul]
  ring

theorem inner_left (a q u : ℍ) : ⟪a,u*q⟫_ℝ = ⟪star u*a,q⟫_ℝ := by
  rw [Quaternion.inner_def,Quaternion.inner_def,star_mul,← mul_assoc,cyclic,mul_assoc]

theorem frame_complete (a b q : ℍ) :
    ⟪a,q⟫_ℝ * ⟪b,q⟫_ℝ + ∑ k, ⟪turn k a,q⟫_ℝ * ⟪turn k b,q⟫_ℝ =
      ⟪a,b⟫_ℝ * Quaternion.normSq q := by
  simp [Fin.sum_univ_three,Quaternion.inner_def,turn,color,Quaternion.normSq_def']
  ring

theorem color_contraction (a b q : ℍ) (h : ‖q‖ = 1) :
    ∑ k, ⟪turn k a,q⟫_ℝ * ⟪turn k b,q⟫_ℝ = ⟪a,b⟫_ℝ - ⟪a,q⟫_ℝ * ⟪b,q⟫_ℝ := by
  have e := frame_complete a b q
  rw [Quaternion.normSq_eq_norm_mul_self,h] at e
  linarith

end KSVacuum.Physical
