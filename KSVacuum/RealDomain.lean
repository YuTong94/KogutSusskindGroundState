import KSVacuum.ConstrainedStates
import KSVacuum.FormContraction

/-!
# Complex conjugation and the real form domain
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar

variable {N n m : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector} {x u : ℝ}
  {f : Fin n → States hn j} {v w : States hn j}

def reflect : Contraction where
  f z := conj z
  zero := map_zero _
  lip := LipschitzWith.of_dist_le_mul fun z w => by
    simp [dist_eq_norm,← map_sub]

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

theorem IsReal.normalized (h : IsReal v) : IsReal (unitVector v) := by
  unfold unitVector IsReal
  rw [Submodule.coe_smul_of_tower]
  filter_upwards [Lp.coeFn_smul (‖v‖:ℂ)⁻¹ v.val,h] with U k e
  rw [k,Pi.smul_apply,smul_eq_mul,map_mul,map_inv₀,Complex.conj_ofReal,e]

theorem IsReal.flip (h : IsReal w) (v : States hn j) :
    ⟪w,reflect.act v⟫_ℂ = conj ⟪w,v⟫_ℂ := by
  change ⟪w.val,(reflect.act v).val⟫_ℂ = conj ⟪w.val,v.val⟫_ℂ
  rw [L2.inner_def,L2.inner_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards [reflect.act_value v,h] with U a b
  rw [a]
  simp [RCLike.inner_apply,reflect,b]

theorem constant_modulus (c : Contraction) (h : ∀ z, ‖c.f z‖ = ‖z‖)
    (hx : 0 < x) (hm : 1 < m) (u : ℝ) (v : States hn j) :
    ‖c.act v‖ = ‖v‖ ∧ form hn hm j x u (c.act v) ≤ form hn hm j x u v := by
  have e : ∀ᵐ U ∂law N, ‖(c.act v).val U‖ = ‖v.val U‖ := by
    filter_upwards [c.act_value v] with U he
    rw [he,h]
  have k (g : Config N → ℝ) : expectation g (c.act v).val = expectation g v.val := by
    apply integral_congr_ae
    filter_upwards [e] with U he
    rw [he]
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(c.act v).val‖^2 = ‖v.val‖^2
    rw [← amplitude_mass,← amplitude_mass]
    exact integral_congr_ae (e.mono fun _ he => congrArg (·^2) he)
  unfold form
  rw [k (mag hn),k (pin hn hm)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (c.bound v) (half_pos hx).le) _

theorem form_scale (hm : 1 < m) (x u : ℝ) (c : ℂ) (v : States hn j) :
    form hn hm j x u (c • v) = ‖c‖^2 * form hn hm j x u v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,← pair_diag,← pair_diag,pair_smul,pair_scale,← mul_assoc,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

end KSVacuum.Physical
