import KSVacuum.ShiftComparison

/-!
# The first-scale trace estimate needs only the unpinned model
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Transfer

variable {N m : ℕ} (p : Problem N m) {t : ℝ}

namespace Problem
variable {s : ℝ} {v : Hilbert N}

open Set Real
variable {x₀ : ℝ} (ht : 0 < t) (w : Retention (Config N))

def rawRows : Rows (law N) := (p.heatExpansion ht 0).rows (p.kernel ht) (Lp.memLp _)
  (p.heat_rows_positive _ _) (Eventually.of_forall fun _ => le_rfl)

theorem raw_total : (p.rawRows ht).joint univ univ = p.spectrum.Z (2*t) := by
  simp only [rawRows,Rows.joint,Expansion.rows,setIntegral_univ]
  rw [Expansion.mass_row,p.heat_mass,mul_zero,exp_zero,one_mul]

include ht in
theorem ring_bounds : p.spectrum.Z (2*t) ∈ Icc (exp (-(2*t)*p.shift)*p.bare.spectrum.Z (2*t))
    (p.bare.spectrum.Z (2*t)) := by
  have k : (p.bare.rawRows ht).Below (p.rawRows ht) (exp (-t*p.shift)) :=
    (p.kernel_bounds ht).mono fun _ e => e.mono fun _ f => f.1
  have b : (p.rawRows ht).Below (p.bare.rawRows ht) 1 := by
    filter_upwards [p.kernel_bounds ht] with U e
    filter_upwards [e] with V f
    rw [one_mul]
    exact f.2
  rw [← p.raw_total ht,← p.bare.raw_total ht,show exp (-(2*t)*p.shift) = exp (-t*p.shift)^2
    by rw [sq,← exp_add]; congr 1; ring]
  exact ⟨k.joint_le (exp_pos _).le _ MeasurableSet.univ,
    by simpa only [one_pow,one_mul] using b.joint_le zero_le_one univ MeasurableSet.univ⟩

include ht in
theorem trace_bounds : p.spectrum.Z t ∈ Icc (exp (-t*p.shift)*p.bare.spectrum.Z t)
    (p.bare.spectrum.Z t) := by
  simpa only [show 2*(t/2)=t by ring]
    using p.ring_bounds (half_pos ht)

def RegularMass (Z U E B : ℝ) := ∃ W : ℝ, W ∈ Icc (exp (U-E-B)) (exp (U+E)) ∧
    W ≤ Z ∧ Z/2 ≤ W

include ht in
theorem first_scale {U E B : ℝ} (ht' : t ≤ 8) (hx : 0 < x₀) (h : x₀ ≤ p.x) (hu : p.u ≤ 1)
    (k : RegularMass (p.bare.spectrum.Z (t/p.x)) U E B) :
    FirstScale (p.spectrum.Z (t/p.x)) U E B (128/x₀^2) := by
  have a := p.trace_bounds (div_pos ht p.hx)
  obtain ⟨W,hW,b,c⟩ := k
  refine ⟨_,W,hW,b,c,le_trans ?_ a.1,a.2⟩
  apply mul_le_mul_of_nonneg_right _ (p.bare.spectrum.Z_pos (div_pos ht p.hx)).le
  rw [exp_le_exp,neg_mul,neg_le_neg_iff]
  have g := p.hu
  have e := p.hx
  calc
    _ = 16*t*p.u/p.x^2 := by unfold shift; field_simp
    _ ≤ 128/x₀^2 := div_le_div₀ (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hu ht.le]) (by positivity) (by gcongr)

end Problem
end KSVacuum.Physical
