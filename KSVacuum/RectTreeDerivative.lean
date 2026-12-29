import KSVacuum.RectTreePath

/-!
# Differentiating group words and the smooth logarithm at the identity
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas Linearized Multiplicative

structure Rate (u : ℝ → GroupQ) (a : ℍ) : Prop where
  zero : u 0 = 1
  deriv : HasDerivAt (fun t => reprQ (u t)) a 0

namespace Rate

variable {u v : ℝ → GroupQ} {a b : ℍ}

theorem one : Rate (fun _ => 1) 0 := ⟨rfl,hasDerivAt_const _ _⟩

theorem mul (h : Rate u a) (p : Rate v b) : Rate (fun t => u t * v t) (a+b) := by
  refine ⟨by simp [h.zero,p.zero],?_⟩
  simpa only [h.zero,p.zero,map_one,one_mul,mul_one,Pi.mul_def,map_mul] using h.deriv.mul p.deriv

theorem inv (h : Rate u a) : Rate (fun t => (u t)⁻¹) (-a) := by
  have d : HasDerivAt (fun t => reprQ (u t)⁻¹) (star a) 0 :=
    conjugation.hasFDerivAt.comp_hasDerivAt 0 h.deriv
  have e : star a = -a := by
    have p : Rate (fun t => (u t)⁻¹) (star a) := ⟨by simp [h.zero],d⟩
    have q := h.mul p
    simp only [mul_inv_cancel] at q
    exact eq_neg_of_add_eq_zero_right (q.deriv.unique one.deriv)
  rw [e] at d
  exact ⟨by simp [h.zero],d⟩

theorem angle_rate (h : Rate u a) (i : Fin 3) :
    HasDerivAt (fun t => angle (u t) i) (colour a i) 0 := by
  have d : HasFDerivAt logQ (1 : Q →L[ℝ] Q) (reprQ (u 0)) := by
    rw [h.zero,map_one]
    exact logQ_deriv
  have q := d.comp_hasDerivAt 0 h.deriv
  have b := ((hasDerivAt_const (0:ℝ) (axisQ i)).inner ℝ q).const_mul (2:ℝ)
  simp only [inner_zero_left,add_zero,show (1: Q →L[ℝ] Q) a = a from rfl] at b
  have e : 2 * inner ℝ (axisQ i) a = colour a i := by
    fin_cases i <;> simp [axisQ,colour,Quaternion.inner_def]
  rw [e] at b
  exact b

end Rate

end KSVacuum.Haar.Forest.Rect.TreeChart
