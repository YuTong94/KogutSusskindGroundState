import KSVacuum.WeakTerminalCube

/-!
# The exact normalized product of squared sinc factors
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

open scoped ENNReal

def logScale (L n : ℕ) := 2*((L:ℝ)^2*n)*log (16*π^2)

theorem labels_count : Fintype.card (Labels hl n) = n*(2*L^2) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,free_count hl,time_count]
  have : 0 < L^2 := by positivity
  congr 1
  omega

theorem scale_power :
    (1/(16*π^2)) ^ Fintype.card (Labels hl n) = exp (-logScale L n) := by
  have e : (Fintype.card (Labels hl n) : ℝ) = 2*((L:ℝ)^2*n) := by
    rw [labels_count]
    push_cast
    ring
  rw [logScale,← e,exp_neg,exp_natCast_mul,exp_log (by positivity),one_div,inv_pow]

variable {d : ℝ}

theorem haarJac_factor (h : Atlas.LinkBox d) (z : Space hl (Fin n)) (i : Labels hl n) :
    (ENNReal.ofReal (Atlas.haarJac d (triples hl z i))).toReal =
      1/(16*π^2) * sinc (‖angle hl z i.1 i.2‖/2)^2 := by
  have e : (triples hl z i 0)^2+(triples hl z i 1)^2+(triples hl z i 2)^2 =
      ‖angle hl z i.1 i.2‖^2 := by
    simp [angle_sq,Fin.sum_univ_three,triples,Real.norm_eq_abs]
  rw [Atlas.ExponentialDensity.formula (triples hl z i) h,e,Real.sqrt_sq (norm_nonneg _),
    ENNReal.toReal_ofReal (by positivity)]

theorem weight_finite (d : ℝ) (z : Space hl (Fin n)) : localWeight hl d z ≠ ∞ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem weight_product (h : Atlas.LinkBox d) (s : 3*d ≤ 1)
    {z : Space hl (Fin n)} (a : z ∈ cube hl d) :
    (localWeight hl d z).toReal = exp (-logScale L n) * exp (-volumeCost hl z) := by
  rw [localWeight,Atlas.ArrayChart.weight,ENNReal.toReal_prod]
  simp_rw [haarJac_factor hl h]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,scale_power,
    volume_product z (cube_small hl s a),Fintype.prod_prod_type]

def Ready {m : ℕ} (p : ChartScale m) (x : ℝ) : Prop :=
  ∃ d, Atlas.LinkBox d ∧ 3*d ≤ 1 ∧ p.d x < d ∧ 1 ≤ R x

theorem ready {m : ℕ} (p : ChartScale m) : small (Ready p) := by
  obtain ⟨d,h,s⟩ := small_link_box
  have e : small (fun x => p.d x ≤ d/2) := eventual_decay eta_pos _ _ (half_pos h.pos)
  apply (e.and (log_large 1)).mono
  rintro x _ _ ⟨a,b⟩
  exact ⟨d,h,s,a.trans_lt (half_lt_self h.pos),(le_max_left _ _).trans b⟩

end KSVacuum.Weak.TerminalChart
