import KSVacuum.SelectionTails

/-!
# A linear-size clock for the accuracy of one energy estimate
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection
open Fourier

set_option maxRecDepth 8000

variable {M : ℕ} {B d x : ℝ}

def radius (M : ℕ) (y j : ℝ) := min |y-j| (M-|y-j|)
def majorant (M : ℕ) (y j : ℝ) :=
  tail (y-j) + tail (j-y) + tail ((y+M)-j) + tail (j-(y-M))

theorem majorant_bound (M : ℕ) (y j : ℝ) :
    tail (radius M y j) ≤ majorant M y j := by
  have e := tail_nonneg (y-j)
  have f := tail_nonneg (j-y)
  have g := tail_nonneg ((y+M)-j)
  have h := tail_nonneg (j-(y-M))
  unfold radius majorant
  rcases min_choice |y-j| ((M:ℝ)-|y-j|) with k|k <;> rw [k]
  · rcases le_total j y with l|l
    · rw [abs_of_nonneg (sub_nonneg.mpr l)]
      linarith
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
    linarith
  rcases le_total j y with l|l
  · rw [abs_of_nonneg (sub_nonneg.mpr l),show (M:ℝ)-(y-j) = j-(y-M) by ring]
    linarith
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l),show (M:ℝ)-(j-y) = (y+M)-j by ring]
  linarith

theorem majorant_sum (M : ℕ) (y : ℝ) :
    (∑ j : Fin M, majorant M y j.val) ≤ 1/255 := by
  simp only [majorant,sum_add_distrib]
  exact (add_le_add (add_le_add (add_le_add (left_tail M y)
    (right_tail M y)) (left_tail M (y+M))) (right_tail M (y-M))).trans_eq (by norm_num)

theorem scaled_offset (x : ℝ) (j : Fin M) :
    (M:ℝ)*|Fourier.offset x j| = |M*x-j.val| := by
  have a : 0 < (M:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  rw [← abs_of_pos a,← abs_mul,Fourier.offset,abs_of_pos a,mul_sub,mul_div_cancel₀ _ a.ne']

theorem amplitude_bound (x : ℝ) (j : Fin M) (h : 256 ≤ radius M (M*x) j.val) :
    ‖amplitude x j‖^2 ≤ majorant M (M*x) j.val := by
  let r := radius M (M*x) j.val
  have a : 0 < (M:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have p : 0 < r := lt_of_lt_of_le (by norm_num) h
  have u : r/M ≤ |Fourier.offset x j| := by
    rw [div_le_iff₀ a,mul_comm,scaled_offset]
    exact min_le_left _ _
  have v : |Fourier.offset x j| ≤ 1-r/M := by
    rw [le_sub_comm,div_le_iff₀ a,sub_mul,one_mul,mul_comm _ (M:ℝ),scaled_offset]
    exact min_le_right _ _
  apply le_trans _ (majorant_bound _ _ _)
  rw [tail,ite_eq_left h,amplitude,norm_div,Complex.norm_natCast]
  exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (packet_bound j (by positivity) u v) a.le) 2).trans_eq (by
      change _ = 1/(4*r^2)
      field_simp
      ring)

theorem far_scaled (j : Fin M) (hb : 0 < B) (hd : d ≤ B)
    (hM : 1024*B ≤ d*M) (hx : 0 ≤ x) (hx' : x ≤ B) (h : ¬ |read B j-x| ≤ d) :
    256 ≤ radius M (M*phase B x) j.val := by
  have a : 0 < (M:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  obtain ⟨l,u⟩ := far j hb hd hx hx' h
  have k : 256 ≤ (M:ℝ)*(d/(4*B)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hM]
  have p := k.trans (mul_le_mul_of_nonneg_left l a.le)
  have q := k.trans (mul_le_mul_of_nonneg_left (le_sub_comm.mp u) a.le)
  rw [scaled_offset] at p
  rw [mul_sub,mul_one,scaled_offset] at q
  exact le_min p q

theorem single_failure (hm : 0 < M) (hb : 0 < B) (hd : d ≤ B)
    (hM : 1024*B ≤ d*M) (hx : 0 ≤ x) (hx' : x ≤ B) :
    ((detector hm B).law x).prob (fun i => ¬ |(detector hm B).value i - x| ≤ d) ≤ 1/255 := by
  rw [Law.prob_sum]
  apply le_trans _ (majorant_sum M (M*phase B x))
  refine sum_le_sum fun j _ => ?_
  split
  · next h => exact amplitude_bound _ j (far_scaled j hb hd hM hx hx' h)
  exact (tail_nonneg _).trans (majorant_bound _ _ _)

theorem linear_accuracy (hm : 0 < M) (hb : 0 < B) (hd : d ≤ B)
    (hM : 1024*B ≤ d*M) (hx : 0 ≤ x) (hx' : x ≤ B) :
    (detector hm B).Accurate x d := by
  have k := single_failure hm hb hd hM hx hx'
  rw [Law.complement] at k
  unfold Detector.Accurate
  linarith only [k]

end KSVacuum.Measurement.Selection
