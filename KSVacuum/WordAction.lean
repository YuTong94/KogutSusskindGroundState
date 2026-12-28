import KSVacuum.AngleWord

/-!
# Quadratic action of a summable family of rooted words

A third length moment of the coefficients suffices. Contributions
may be indexed by a countable cover and the two paths in one
bilinear term may have different lengths.
-/

noncomputable section
open scoped Quaternion
open Real
namespace KSVacuum.Weak
abbrev operator (U V : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] := U →L[ℝ] V

abbrev Tensor := operator ℍ (operator ℍ ℝ)

theorem tensor_bound (F : Tensor) (a b : ℍ) : ‖F a b‖ ≤ ‖F‖ * ‖a‖ * ‖b‖ :=
  ((F a).le_opNorm b).trans (mul_le_mul_of_nonneg_right (F.le_opNorm a) (norm_nonneg _))

def wordCost (u v : List ℍ) := 1 + (u.length:ℝ) + v.length

def taylorCost := (Real.pi^2+1)*(Real.pi+1)/2

theorem tensor_error (F : Tensor) {u v : List ℍ} (hu : skew u) (hv : skew v)
    {d : ℝ} (hd : 0 ≤ d) (a : ∀ z ∈ u, ‖z‖ ≤ d) (b : ∀ z ∈ v, ‖z‖ ≤ d) :
    ‖F (angularLog (word u)) (angularLog (word v)) - F u.sum v.sum‖ ≤
      ‖F‖ * wordCost u v ^ 3 * (taylorCost * d^3) := by
  obtain ⟨_,h₁,h₂⟩ := word_log hu a
  obtain ⟨h₃,_,h₄⟩ := word_log hv b
  let A := angularLog (word u)
  let B := angularLog (word v)
  let r := wordCost u v * d
  let c := (Real.pi^2+1)/2
  have hc : 0 ≤ c := by unfold c; positivity
  have hr : 0 ≤ r := by unfold r wordCost; positivity
  have h₅ : u.length * d ≤ r := by unfold r wordCost; gcongr; linarith
  have h₆ : v.length * d ≤ r := by unfold r wordCost; gcongr; linarith
  have h₇ : ‖A-u.sum‖ ≤ c*r^2 := h₂.trans (by unfold c; rw [div_mul_eq_mul_div]; gcongr)
  have h₈ : ‖B-v.sum‖ ≤ c*r^2 := h₄.trans (by unfold c; rw [div_mul_eq_mul_div]; gcongr)
  have h₉ := h₁.trans h₅
  have h₀ := h₃.trans (mul_le_mul_of_nonneg_left h₆ pi_pos.le)
  rw [show F A B - F u.sum v.sum = F (A-u.sum) B + F u.sum (B-v.sum) by
    simp [map_sub]]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ ‖F‖*(c*r^2)*(Real.pi*r) + ‖F‖*r*(c*r^2) := by
      apply add_le_add
      · apply (tensor_bound _ _ _).trans; gcongr
      · apply (tensor_bound _ _ _).trans; gcongr
    _ = _ := by unfold r c taylorCost; ring

variable {ι : Type*}

structure Terms (ι : Type*) where
  F : ι → Tensor
  u : ι → List ℍ
  v : ι → List ℍ
  left : ∀ i, skew (u i)
  right : ∀ i, skew (v i)
  moment : Summable (fun i => ‖F i‖ * wordCost (u i) (v i) ^ 3)

namespace Terms
variable (t : Terms ι)

def M := ∑' i, ‖t.F i‖ * wordCost (t.u i) (t.v i) ^ 3

def eval (f : List ℍ → ℍ) := ∑' i, t.F i (f (t.u i)) (f (t.v i))

def bounded (d : ℝ) := (∀ i, ∀ a ∈ t.u i, ‖a‖ ≤ d) ∧ (∀ i, ∀ a ∈ t.v i, ‖a‖ ≤ d)

theorem summable {f : List ℍ → ℍ} {C : ℝ} (hc : 0 ≤ C)
    (a : ∀ i, ‖f (t.u i)‖ ≤ (t.u i).length * C)
    (b : ∀ i, ‖f (t.v i)‖ ≤ (t.v i).length * C) :
    Summable (fun i => t.F i (f (t.u i)) (f (t.v i))) := by
  apply Summable.of_norm_bounded (g := fun i => ‖t.F i‖ * wordCost (t.u i) (t.v i) ^ 3 * C^2)
    (t.moment.mul_right (C^2))
  intro i
  refine (tensor_bound _ _ _).trans ?_
  let D := wordCost (t.u i) (t.v i)
  have hd : 1 ≤ D := by unfold D wordCost; linarith
  have h₁ : ‖f (t.u i)‖ ≤ D*C := (a i).trans (by unfold D wordCost; gcongr; linarith)
  have h₂ : ‖f (t.v i)‖ ≤ D*C := (b i).trans (by unfold D wordCost; gcongr; linarith)
  calc
    _ ≤ ‖t.F i‖*(D*C)*(D*C) := by gcongr
    _ = ‖t.F i‖*D^2*C^2 := by ring
    _ ≤ _ := by change _ ≤ ‖t.F i‖*D^3*C^2; gcongr; norm_num

theorem error {d : ℝ} (hd : 0 ≤ d) (h : t.bounded d) :
    |t.eval (angularLog ∘ word) - t.eval List.sum| ≤ t.M * (taylorCost * d^3) := by
  have a (i : ι) := word_log (t.left i) (h.1 i)
  have b (i : ι) := word_log (t.right i) (h.2 i)
  have ha := t.summable (f := angularLog ∘ word) (by positivity : 0 ≤ Real.pi*d)
    (fun i => (a i).1.trans_eq (by ring)) (fun i => (b i).1.trans_eq (by ring))
  have hb := t.summable (f := List.sum) hd (fun i => (a i).2.1) (fun i => (b i).2.1)
  rw [eval,eval,← ha.tsum_sub hb,← Real.norm_eq_abs,M,← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm (ha.sub hb).norm).trans ?_
  exact (ha.sub hb).norm.tsum_le_tsum (fun i =>
    tensor_error _ (t.left i) (t.right i) hd (h.1 i) (h.2 i)) (t.moment.mul_right _)

end Terms
end KSVacuum.Weak
