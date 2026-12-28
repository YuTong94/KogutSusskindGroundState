import KSVacuum.HopfDiameter

/-!
# Uniform bins and the exact affine change of variables on one interval
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open scoped ENNReal
variable {M : ℕ}

def binLaw (M : ℕ) : Measure (Fin M) := (M:ℝ≥0∞)⁻¹ • Measure.count

instance [NeZero M] : IsProbabilityMeasure (binLaw M) := by
  constructor
  have h : M ≠ 0 := NeZero.ne _
  simp [binLaw,Measure.count_apply_finite _ (finite_univ),ENNReal.inv_mul_cancel,h]

def split (i : Fin M) (u : I) : I :=
  ⟨((i.val:ℝ)+u)/M,by
    have h : (i.val:ℝ)+1 ≤ M := by exact_mod_cast i.isLt
    have e : 0 < M := Nat.pos_of_ne_zero (by have := i.isLt; omega)
    exact ⟨div_nonneg (add_nonneg (by positivity) u.2.1) (by positivity),
      (div_le_one (by positivity)).mpr ((add_le_add_right u.2.2 _).trans h)⟩⟩

abbrev Slice (M : ℕ) := Fin M × I
def spread (v : Slice M) := split v.1 v.2

@[fun_prop] theorem continuous_spread : Continuous (spread (M := M)) := by
  have h : Continuous (fun i : Fin M => (i.val:ℝ)) := continuous_of_discreteTopology
  apply Continuous.subtype_mk
  exact ((h.comp continuous_fst).add (continuous_subtypeVal.comp continuous_snd)).div_const _

def sliceLaw (M : ℕ) := (binLaw M).prod (volume : Measure I)
instance [NeZero M] : IsProbabilityMeasure (sliceLaw M) := by unfold sliceLaw; infer_instance

theorem bin_integral (i : Fin M) (f : ℝ → ℝ) :
    (M:ℝ)⁻¹ * (∫ x : I, f (split i x)) =
      ∫ y in (i.val:ℝ)/M..((i.val:ℝ)+1)/M, f y := by
  change (M:ℝ)⁻¹ * (∫ x : I, f (((i.val:ℝ)+x)/M)) = _
  rw [unit_integral (fun x => f (((i.val:ℝ)+x)/M)),
    intervalIntegral.integral_comp_add_left (fun x => f (x/M)),add_zero,
    ← smul_eq_mul,intervalIntegral.inv_smul_integral_comp_div]

theorem spread_integral [NeZero M] (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p, f (spread p) ∂sliceLaw M) = ∫ v : I, f v := by
  have k : Continuous (fun p : Slice M => f (spread p)) :=
    hf.comp (continuous_subtypeVal.comp continuous_spread)
  have l := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => (i:ℝ)/M) (n := M) (μ := volume) (fun _ _ => hf.intervalIntegrable _ _)
  rw [← Fin.sum_univ_eq_sum_range,Nat.cast_zero,zero_div,div_self
    (by exact_mod_cast (NeZero.ne M) : (M:ℝ) ≠ 0)] at l
  rw [unit_integral f,sliceLaw,integral_prod _ (int_compact k),
    binLaw,integral_smul_measure,integral_count,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    smul_eq_mul,Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) l
  rw [Nat.cast_add,Nat.cast_one]
  exact bin_integral i f

theorem spread_law [NeZero M] : MeasurePreserving spread (sliceLaw M) volume := by
  refine ⟨continuous_spread.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map continuous_spread.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  let g (x : ℝ) := f (projIcc 0 1 zero_le_one x)
  have he (u : I) : g u = f u := by unfold g; rw [projIcc_of_mem zero_le_one u.2]
  have k := spread_integral (M := M) g (f.continuous.comp continuous_projIcc)
  simpa only [he] using k

def half : I := ⟨1/2,by constructor <;> norm_num⟩
def mid (i : Fin M) := split i half

theorem spread_dist (x : Slice M) : dist (spread x) (mid x.1) ≤ 1/(M:ℝ) := by
  rw [Subtype.dist_eq,Real.dist_eq]
  change |((x.1.val:ℝ)+x.2)/M-((x.1.val:ℝ)+1/2)/M| ≤ _
  rw [← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_nonneg (by positivity : 0 ≤ (M:ℝ))]
  exact div_le_div_of_nonneg_right
    (abs_le.mpr (by constructor <;> linarith only [x.2.2.1,x.2.2.2])) (by positivity)

end KSVacuum.Quadrature.Hopf
