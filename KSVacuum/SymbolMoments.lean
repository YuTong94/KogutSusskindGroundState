import KSVacuum.SymbolEnergy

/-!
# Uniform bounds for the cutoffs at fixed volume
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion

variable {N m : ℕ} (p : Problem N m)
open Scalar
namespace Problem
variable (s : Symbol p.pos)

theorem entries_bound (f : Scalar N) (i j : ℕ) : |p.entries f i j| ≤ ‖f‖ := by
  have u (k : ℕ) : ‖(p.vector k).val‖ = 1 := p.unit k
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  rw [u,one_mul]
  exact (norm_bound _ _).trans_eq (by rw [u,mul_one])

theorem entries_lower (f : Scalar N) {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ U, a ≤ f U) (i : ℕ) : a ≤ p.entries f i i := by
  let v := (p.vector i).val
  have h : ‖v‖ = 1 := p.unit i
  have t : ∀ U, 0 ≤ f U ∧ f U ≤ ‖f‖ := fun U =>
    ⟨ha.trans (hf _),(le_abs_self _).trans (f.norm_coe_le_norm U)⟩
  change _ ≤ (⟪v,(mult f).op (law N) v⟫_ℂ).re
  rw [Multiplier.quadratic,Complex.ofReal_re]
  have e := integral_mono ((amplitude_integrable v).const_mul a)
    (integrable f.continuous.measurable t v)
    (fun U => mul_le_mul_of_nonneg_right (hf U) (sq_nonneg _))
  rw [integral_const_mul,amplitude_mass,h] at e
  simpa only [one_pow,mul_one,Scalar.mult] using e

def symbolCost := 1+p.x*‖s.gradient‖

theorem symbol_moments {a : ℝ} (ha : 0 < a) (hf : ∀ U, s.f U ∈ Set.Icc a 1) :
    Moments p.level (p.entries s.f) (p.entries (s.f^2)) (p.energyEntries s) (p.symbolCost s) := by
  have hx := p.hx
  have h : ‖s.f‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun U => ?_
    rw [Real.norm_eq_abs,abs_of_pos (ha.trans_le (hf U).1)]
    exact (hf U).2
  have b (i : ℕ) : p.entries (s.f^2) i i ≤ 1 :=
    (le_abs_self _).trans ((p.entries_bound _ _ _).trans
      ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) h)))
  refine ⟨p.nonneg,le_add_of_nonneg_right (by positivity),p.entries_symm s.f,
    (ha.trans_le (p.entries_lower s.f ha.le (fun U => (hf U).1) 0)).ne',
    p.norm_product s,p.energy_product s,b,?_⟩
  intro i
  have e := p.double_entries s i i
  have t := p.nonneg i
  have v := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (p.entries_bound s.gradient i i)) hx.le
  have u := mul_le_of_le_one_right t (b i)
  unfold symbolCost
  linarith only [e,u,v,mul_nonneg hx.le (norm_nonneg s.gradient),
    mul_nonneg (mul_nonneg hx.le (norm_nonneg s.gradient)) t]

end Problem
end KSVacuum.Physical
