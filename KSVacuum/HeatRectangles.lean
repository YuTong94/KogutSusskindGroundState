import KSVacuum.HeatRows
import KSVacuum.CompactGap

/-!
# Recovering positivity of spectral rows by testing rectangles
-/

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
open scoped InnerProductSpace
namespace KSVacuum.Transfer

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Expansion
variable (e : Expansion μ)

theorem mass (v : Space μ) : ∫ x, v x ^2 ∂μ = ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp [sq]

theorem mass_row : (∫ x, ∫ y, e.row x y ^2 ∂μ ∂μ) = ‖e.row‖^2 := by
  simp_rw [mass]
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

variable [IsFiniteMeasure μ]

def mark (μ : Measure Ω) [IsFiniteMeasure μ] {B : Set Ω} (h : MeasurableSet B) : Space μ :=
  indicatorConstLp 2 h (measure_ne_top μ B) 1

theorem mark_pos {B : Set Ω} (h : MeasurableSet B) : 0 ≤ mark μ h := by
  apply (Lp.coeFn_nonneg _).mp
  have k : ⇑(mark μ h) =ᵐ[μ] B.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  filter_upwards [k] with x hx
  rw [hx]
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem test_mark {B : Set Ω} (h : MeasurableSet B) (v : Space μ) :
    ⟪v,mark μ h⟫_ℝ = ∫ x in B, v x ∂μ := by
  rw [real_inner_comm,mark,L2.inner_indicatorConstLp_eq_setIntegral_inner]
  simp

theorem mark_action {B : Set Ω} (h : MeasurableSet B) :
    ⇑(e.op (mark μ h)) =ᵐ[μ] fun x => ∫ y in B, e.row x y ∂μ := by
  simpa only [test_mark] using e.action (mark μ h)

theorem rectangle {A B : Set Ω} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    ⟪e.op (mark μ hb),mark μ ha⟫_ℝ =
      ∫ x in A, ∫ y in B, e.row x y ∂μ ∂μ := by
  rw [test_mark]
  exact integral_congr_ae (ae_restrict_of_ae (e.mark_action hb))

def Positive := ∀ {f g : Space μ}, 0 ≤ f → 0 ≤ g → 0 ≤ ⟪e.op f,g⟫_ℝ

theorem row_pos [MeasureTheory.IsSeparable μ] (hp : e.Positive) : ∀ᵐ x ∂μ, 0 ≤ e.row x := by
  have r := rectangle_ae (μ := μ) (f := fun _ _ => 0) (g := fun x y => e.row x y)
    (fun _ => integrable_zero _ _ _) (fun _ => (Lp.memLp _).integrable (by norm_num))
    (fun _ _ => by simp) (fun B h => ((Lp.memLp _).integrable (by norm_num)).congr (e.mark_action h))
    (fun _ _ a b => by
      rw [← e.rectangle a b,integral_zero,integral_zero]
      exact hp (mark_pos b) (mark_pos a))
  exact r.mono fun _ a => (Lp.coeFn_nonneg _).mp a

def rows (g : Ω → Space μ) (hg : MemLp g 2 μ) (h : ∀ᵐ x ∂μ, 0 ≤ g x)
    (r : ∀ᵐ x ∂μ, g x ≤ e.row x) : Rows μ where
  K := e.op
  full := e.row
  good := g
  fullL2 := Lp.memLp _
  goodL2 := hg
  action := e.action
  nonneg := h
  restrict := r

end Expansion
end KSVacuum.Transfer
