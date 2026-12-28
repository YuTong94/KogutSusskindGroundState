import KSVacuum.GroundPositive

/-!
# A ground state of mean zero is zero

First treat real waves. The positive and negative parts are ground
states with disjoint supports. Then apply the real result to the two
components of a general complex wave.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar

variable {N m : ℕ} {hn : 0 < N} {j : Sector}

def mean (hn : 0 < N) (j : Sector) := innerₛₗ ℂ (ones hn j)

theorem mean_integral (v : States hn j) : mean hn j v = ∫ U, v.val U ∂law N := by
  change ⟪(ones hn j).val,v.val⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ones_value hn j] with U e
  rw [RCLike.inner_apply,e,map_one,mul_one]

theorem mean_reflect (v : States hn j) : mean hn j (reflect.act v) = conj (mean hn j v) := by
  rw [mean_integral,mean_integral,← integral_conj]
  exact integral_congr_ae (reflect.act_value v)

theorem mean_modulus {v : States hn j} (h : v ≠ 0) : mean hn j (modulus.act v) ≠ 0 := by
  intro hz
  rw [mean_integral,integral_congr_ae (modulus.act_value v)] at hz
  change (∫ U, (‖v.val U‖:ℂ) ∂law N) = 0 at hz
  rw [integral_complex_ofReal,Complex.ofReal_eq_zero] at hz
  have e : Integrable (fun U => ‖v.val U‖) (law N) := ((Lp.memLp v.val).integrable
    (by norm_num)).norm
  have k := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun U => norm_nonneg _) e).mp hz
  apply h
  exact ae_zero (k.mono fun _ he => norm_eq_zero.mp he)

def IsReal (v : States hn j) := ∀ᵐ U ∂law N, conj (v.val U) = v.val U

theorem real_sum (v : States hn j) : IsReal (v + reflect.act v) := by
  unfold IsReal
  rw [Submodule.coe_add]
  filter_upwards [Lp.coeFn_add v.val (reflect.act v).val,reflect.act_value v] with U k e
  rw [k,Pi.add_apply,e]
  simp [reflect,add_comm]

theorem real_difference (v : States hn j) : IsReal (Complex.I • (v - reflect.act v)) := by
  unfold IsReal
  rw [Submodule.coe_smul_of_tower,Submodule.coe_sub]
  filter_upwards [Lp.coeFn_smul Complex.I (v.val - (reflect.act v).val),
    Lp.coeFn_sub v.val (reflect.act v).val,reflect.act_value v] with U k e f
  rw [k,Pi.smul_apply,smul_eq_mul,e,Pi.sub_apply,f]
  simp [reflect]
  ring

theorem sign_choice {z : ℂ} (e : conj z = z) : (‖z‖:ℂ) + z = 0 ∨ (‖z‖:ℂ) - z = 0 := by
  rw [← Complex.conj_eq_iff_re.mp e,Complex.norm_real,Real.norm_eq_abs]
  rcases le_total 0 z.re with l|l
  · right; rw [abs_of_nonneg l,sub_self]
  · left; rw [abs_of_nonpos l,Complex.ofReal_neg,neg_add_cancel]

namespace Problem
variable (p : Problem N m) {v : p.State}

theorem real_mean_zero (h : v ∈ p.bottom) (r : IsReal v) (e : mean p.pos p.j v = 0) :
    v = 0 := by
  by_contra ne
  let u := modulus.act v
  have b : u ∈ p.bottom := p.abs_mem h
  have k : mean p.pos p.j u ≠ 0 := mean_modulus ne
  have hp : u+v ≠ 0 := fun l => k (by rw [← add_zero (mean _ _ u),← e,← map_add,l,map_zero,e])
  have hm : u-v ≠ 0 := fun l => k (by rw [sub_eq_zero.mp l,e])
  have a := p.unique_continuation (p.bottom.add_mem b h) hp
  have d := p.unique_continuation (p.bottom.sub_mem b h) hm
  rw [Submodule.coe_add] at a
  rw [Submodule.coe_sub] at d
  have f : ∀ᵐ U ∂law N, u.val U = (‖v.val U‖:ℂ) := modulus.act_value v
  have t : ∀ᵐ _ ∂law N, False := by
    filter_upwards [r,a,d,f,Lp.coeFn_add u.val v.val,Lp.coeFn_sub u.val v.val]
      with U he h₁ h₂ h₃ h₄ h₅
    rw [h₄,Pi.add_apply,h₃] at h₁
    rw [h₅,Pi.sub_apply,h₃] at h₂
    exact (sign_choice he).elim h₁ h₂
  exact t.exists.choose_spec

theorem mean_zero (h : v ∈ p.bottom) (e : mean p.pos p.j v = 0) : v = 0 := by
  have r := p.reflect_mem h
  have l := p.real_mean_zero (p.bottom.add_mem h r) (real_sum v)
    (by rw [map_add,mean_reflect,e,map_zero,add_zero])
  have d := p.real_mean_zero (p.bottom.smul_mem Complex.I (p.bottom.sub_mem h r))
    (real_difference v) (by rw [map_smul,map_sub,mean_reflect,e,map_zero,sub_zero,smul_zero])
  have k : v = reflect.act v := sub_eq_zero.mp ((smul_eq_zero.mp d).resolve_left Complex.I_ne_zero)
  rw [← k,← two_smul ℂ v] at l
  exact (smul_eq_zero.mp l).resolve_left (by norm_num)

end Problem
end KSVacuum.Physical
