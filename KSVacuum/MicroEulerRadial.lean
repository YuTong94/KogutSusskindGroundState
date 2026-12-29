import KSVacuum.MicroEulerRigidity
import KSVacuum.MicroEulerInvariant
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A unit sphere constraint from the radial second-derivative equation
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p q w z f : C(I,E)}

def pairing (p q : C(I,E)) : C(I,ℝ) :=
  ⟨fun t => ⟪p t,q t⟫,p.continuous.inner q.continuous⟩

theorem pairing_apply (p q : C(I,E)) (t : I) : pairing p q t = ⟪p t,q t⟫ := rfl

theorem Rate.pair (d : Rate p w) (e : Rate q z) :
    Rate (pairing p q) (pairing p z + pairing w q) := by
  intro t
  have h := (d t).inner ℝ (e t)
  rw [extend_val,extend_val] at h
  exact h

theorem sphere_criterion (d : Rate p w) (e : Rate w f) (a : ‖p 0‖ = 1) (b : ‖p 1‖ = 1)
    (h : ∀ t, ∃ l : ℝ, |l| ≤ 1/8 ∧
      ⟪f t,p t⟫ + ⟪w t,w t⟫ = l * (⟪p t,p t⟫ - 1)) (t : I) : ‖p t‖ = 1 := by
  let P := pairing p p - constantL ℝ (1:ℝ)
  have D : Rate P (pairing p w + pairing w p) :=
    fun t => ((d.pair d) t).sub_const 1
  have Y : Rate (pairing p w + pairing w p)
      ((pairing p f + pairing w w) + (pairing w w + pairing f p)) :=
    fun t => ((d.pair e) t).add ((e.pair d) t)
  have A : P 0 = 0 := by simp [P,pairing_apply,constantL_apply,a]
  have B : P 1 = 0 := by simp [P,pairing_apply,constantL_apply,b]
  have Z : P = 0 := by
    apply dirichlet_rigid D Y A B
    intro i
    obtain ⟨l,m,k⟩ := h i
    simp only [P,_root_.sub_apply,_root_.add_apply,pairing_apply,constantL_apply]
    rw [real_inner_comm (f i) (p i)]
    rw [show ⟪f i,p i⟫ + ⟪w i,w i⟫ + (⟪w i,w i⟫ + ⟪f i,p i⟫) =
      2*(l*(⟪p i,p i⟫-1)) by rw [← k]; ring,abs_mul,abs_mul,abs_of_pos zero_lt_two]
    linarith only [mul_le_mul_of_nonneg_right m (abs_nonneg (⟪p i,p i⟫-1))]
  have V : P t = 0 := by rw [Z]; rfl
  simp only [P,_root_.sub_apply,pairing_apply,constantL_apply,real_inner_self_eq_norm_sq] at V
  nlinarith [norm_nonneg (p t)]

end KSVacuum.Physical.MicroEuler
