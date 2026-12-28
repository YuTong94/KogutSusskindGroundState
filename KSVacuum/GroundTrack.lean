import KSVacuum.EnergyDerivative

/-!
# Adiabatic transport from an ordinary finite-dimensional gap

All regularity of the spectral line is derived. A phase convention
for the eigenvectors is unnecessary, including at the endpoints.
-/

noncomputable section
open Set Module
open scoped InnerProductSpace
namespace KSVacuum.Adiabatic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H R U W V : ℝ → E →L[ℂ] E} {a : ℝ → ℝ} {v : ℝ → E}
  {S : Set ℝ} {t r g b M K T : ℝ}

theorem centered_derivative (f : ∀ y ∈ S, IsGround (H y) (a y) g (v y))
    (h : Separated (centered H a) (line ∘ v) R S g⁻¹)
    (ht : t ∈ S) (hd : HasDerivWithinAt H (r • H t + V t) S t) :
    HasDerivWithinAt (centered H a)
      (relative (centered H a t) (V t) r (entry (v t) (V t) (v t))) S t := by
  have k := energy_derivative f h ht hd
  have e : entry (v t) (r • H t + V t) (v t) = r * a t + entry (v t) (V t) (v t) := by
    have p := (f t ht).entry_eq
    rw [← p,← entry_scale,entry,add_apply,inner_add_right,Complex.add_re]
    rfl
  rw [e] at k
  have l : HasDerivWithinAt (centered H a)
      (r • H t + V t - (r*a t+entry (v t) (V t) (v t)) • (1 : E →L[ℂ] E)) S t :=
    hd.sub (k.smul_const (1 : E →L[ℂ] E))
  convert l using 1
  rw [relative,centered,center,smul_sub,smul_smul,add_smul]
  abel

variable [FiniteDimensional ℂ E]

theorem separated_exists (hg : 0 < g) (f : ∀ y ∈ S, IsGround (H y) (a y) g (v y)) :
    ∃ R, Separated (centered H a) (line ∘ v) R S g⁻¹ := by
  classical
  let R (y : ℝ) := if hy : y ∈ S then ((f y hy).reduced_exists hg).choose else 0
  have h (y) (hy : y ∈ S) : Reduced (centered H a y) ((line ∘ v) y) (R y) := by
    unfold R
    rw [dite_eq_left hy]
    exact ((f y hy).reduced_exists hg).choose_spec
  exact ⟨R,h,fun y hy => (f y hy).line_norm.le,fun y hy => (f y hy).resolvent_bound hg (h y hy)⟩

structure RampData (H V : ℝ → E →L[ℂ] E) (b M K : ℝ) : Prop where
  split : ∀ t ∈ interval, ∃ r : ℝ, ‖r‖ ≤ b ∧
    HasDerivWithinAt H (r • H t + V t) interval t
  speed : ∀ t ∈ interval, Speed V interval t M K

theorem track_exists (hg : 0 < g) (f : ∀ y ∈ interval, IsGround (H y) (a y) g (v y))
    (d : RampData H V b M K) :
    ∃ R, Track H (centered H a) (line ∘ v) R V g⁻¹ b M K := by
  obtain ⟨R,h⟩ := separated_exists hg f
  refine ⟨R,fun t _ => ⟨a t,(sub_add_cancel _ _).symm⟩,h,?_,d.speed⟩
  intro y hy
  obtain ⟨r,k,e⟩ := d.split y hy
  exact ⟨r,entry (v y) (V y) (v y),k,((entry_unit_bound _ (f y hy).unit).trans
    (d.speed y hy).norm),centered_derivative f h hy e⟩

theorem finite_transport (hg : 0 < g) (ht : 0 < T)
    (f : ∀ y ∈ interval, IsGround (H y) (a y) g (v y))
    (d : RampData H V b M K) (u : Evolution H U W (phase T)) :
    ‖W 1 * line (v 1) * U 1 - line (v 0)‖ ≤ loss T g⁻¹ b M K := by
  obtain ⟨R,h⟩ := track_exists hg f d
  have k := transport ht u h
  simp only [Function.comp_apply] at k
  exact k

end KSVacuum.Adiabatic
