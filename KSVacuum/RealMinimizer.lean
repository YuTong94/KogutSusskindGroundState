import KSVacuum.RealDomain

/-!
# A real Rayleigh minimizer after any real orthogonality constraints
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar

variable {N n m : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector} {x u : ℝ}
  {f : Fin n → States hn j} {v w : States hn j}

def Minimal (hm : 1 < m) (x u : ℝ) (f : Fin n → States hn j) (v : States hn j) :=
  Feasible f v ∧ ∀ w, Feasible f w → form hn hm j x u v ≤ form hn hm j x u w

namespace Minimal

theorem lower (p : Minimal hm x u f v) (w : States hn j) (hw : ∀ i, ⟪f i,w⟫_ℂ = 0) :
    form hn hm j x u v * ‖w‖^2 ≤ form hn hm j x u w := by
  by_cases hz : w = 0
  · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    have e := form_scale hm x u 0 (0 : States hn j)
    simp only [zero_smul,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at e
    exact e.ge
  have h : Feasible f (unitVector w) := by
    refine ⟨unitVector_unit hz,fun i => ?_⟩
    rw [unitVector,inner_smul_right (𝕜 := ℂ) (f i) w,hw,mul_zero]
  have t := p.2 _ h
  rw [unitVector,form_scale,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_pow,inv_mul_eq_div] at t
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hz) _)).mp t

theorem combine (p : Minimal hm x u f v) (q : Minimal hm x u f w) (t : ℝ) :
    form hn hm j x u (v+(t:ℂ) • w) = form hn hm j x u v * ‖v+(t:ℂ) • w‖^2 := by
  let a := form hn hm j x u v
  have r : form hn hm j x u w = a := le_antisymm (q.2 _ p.1) (p.2 _ q.1)
  have l (y : ℝ) : 0 ≤ (shifted hm x u a (v+(y:ℂ) • w) (v+(y:ℂ) • w)).re := by
    rw [shifted_diag,Complex.ofReal_re]
    apply sub_nonneg.mpr (p.lower _ ?_)
    intro i
    rw [inner_add_right,inner_smul_right (𝕜 := ℂ) (f i) w,p.1.2 i,q.1.2 i,mul_zero,add_zero]
  have b : (shifted hm x u a w v).re = 0 := by
    apply linear_zero (show (0:ℝ) ≤ 0 by exact le_rfl)
    intro z
    have g := l z
    rw [shifted_line,shifted_diag,shifted_diag,Complex.ofReal_re,Complex.ofReal_re,p.1.1,
      q.1.1,r] at g
    unfold a at g
    linarith
  have k := shifted_line hm x u a t v w
  rw [b,shifted_diag,shifted_diag,shifted_diag,Complex.ofReal_re,Complex.ofReal_re,
    Complex.ofReal_re,p.1.1,q.1.1,r] at k
  unfold a at k
  linarith

theorem prefer (p : Minimal hm x u f v) (hx : 0 < x) (hr : ∀ i, IsReal (f i)) :
    ∃ z, Minimal hm x u f z ∧ IsReal z := by
  obtain ⟨a,b⟩ := constant_modulus reflect (fun z => by simp [reflect]) hx hm u v
  let w := reflect.act v
  have k : Feasible f w := ⟨a.trans p.1.1,fun i => by
    unfold w; rw [(hr i).flip,p.1.2 i,map_zero]⟩
  have q : Minimal hm x u f w := ⟨k,fun y hy => b.trans (p.2 y hy)⟩
  by_cases hz : v + w = 0
  · have r : reflect.act v = -v := eq_neg_of_add_eq_zero_right hz
    have h : IsReal (Complex.I • v) := by
      unfold IsReal
      rw [Submodule.coe_smul_of_tower]
      have d := reflect.act_value v
      rw [r,Submodule.coe_neg] at d
      filter_upwards [d,Lp.coeFn_neg v.val,Lp.coeFn_smul Complex.I v.val] with U e m s
      have f : conj (v.val U) = -(v.val U) := e.symm.trans m
      rw [s,Pi.smul_apply,smul_eq_mul,map_mul,Complex.conj_I,f,neg_mul_neg]
    refine ⟨_,⟨⟨by rw [norm_smul,Complex.norm_I,p.1.1,one_mul],fun i => ?_⟩,fun z e => ?_⟩,h⟩
    · rw [inner_smul_right (𝕜 := ℂ) (f i) v,p.1.2 i,mul_zero]
    · rw [form_scale,Complex.norm_I,one_pow,one_mul]
      exact p.2 z e
  have he := p.combine q 1
  rw [Complex.ofReal_one,one_smul] at he
  refine ⟨unitVector (v+w),⟨⟨unitVector_unit hz,fun i => ?_⟩,fun z h => ?_⟩,
    (real_sum v).normalized⟩
  · rw [unitVector,inner_smul_right (𝕜 := ℂ) (f i) (v+w),inner_add_right,p.1.2 i,k.2 i,add_zero,mul_zero]
  · rw [unitVector,form_scale,he,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_pow,mul_left_comm,inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)),mul_one]
    exact p.2 z h

end Minimal

theorem preferred_minimum (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x) (hu : 0 ≤ u)
    (f : Fin n → States hn j) :
    ∃ v, Minimal hm x u f v ∧ ((∀ i, IsReal (f i)) → IsReal v) := by
  obtain ⟨v,p⟩ := exists_minimum hN hm hx hu f
  by_cases r : ∀ i, IsReal (f i)
  · obtain ⟨w,q,s⟩ := Minimal.prefer p hx r
    exact ⟨w,q,fun _ => s⟩
  exact ⟨v,p,fun k => (r k).elim⟩

end KSVacuum.Physical
