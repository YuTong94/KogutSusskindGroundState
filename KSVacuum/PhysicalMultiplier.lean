import KSVacuum.PhysicalOrder

/-!
# Comparison by the full magnetic and pin budget
-/

noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Transfer

set_option maxRecDepth 8000

variable {N m : ℕ} (p : Problem N m) {t : ℝ}

theorem mag_paired {hn : 0 < N} {j : Sector}
    {v w : States hn j} (hv : Nonnegative v) (hw : Nonnegative w) :
    (⟪v.val,magneticOp hn w.val⟫_ℂ).re ∈ Set.Icc (0:ℝ) ((8*(N:ℝ)^4) * (⟪v.val,w.val⟫_ℂ).re) := by
  have h : ∀ᵐ U ∂law N, magneticOp hn w.val U = (mag hn U : ℂ) * w.val U :=
    Multiplier.value (⟨mag hn,mag_measurable hn,fun z =>
      (abs_of_nonneg (mag_bounds hn z).1).le.trans
        (mag_bounds hn z).2⟩ : Multiplier (Config N) (8*(N:ℝ)^4)) w.val
  have e : ∀ᵐ U ∂law N, (⟪v.val U,magneticOp hn w.val U⟫_ℂ).re ∈
      Set.Icc (0:ℝ) ((8*(N:ℝ)^4)*(⟪v.val U,w.val U⟫_ℂ).re) := by
    filter_upwards [h,hv,hw] with U a b c
    rw [a,← smul_eq_mul (mag hn U:ℂ) (w.val U),inner_smul_right,Complex.re_ofReal_mul]
    have t : 0 ≤ (⟪v.val U,w.val U⟫_ℂ).re := by
      rw [b,c,RCLike.inner_apply,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
      positivity
    exact ⟨mul_nonneg (mag_bounds hn U).1 t,mul_le_mul_of_nonneg_right (mag_bounds hn U).2 t⟩
  rw [real_integral_pair,real_integral_pair,← integral_const_mul]
  exact ⟨integral_nonneg_of_ae (e.mono fun _ k => k.1),integral_mono_ae
    (L2.integrable_inner (𝕜 := ℂ) v.val (magneticOp hn w.val)).re
    ((L2.integrable_inner (𝕜 := ℂ) v.val w.val).re.const_mul _) (e.mono fun _ k => k.2)⟩

namespace Problem

def height : ℝ := (8*(N:ℝ)^4 + 16*p.u)/p.x^2

theorem height_nonneg : 0 ≤ p.height := by
  have h := p.hu
  unfold height
  positivity

theorem physical_split (v w : p.State) :
    (pair p.hm p.x p.u v w).re / p.x = (electric v w).re / 2 +
      ((⟪v.val,magneticOp p.pos w.val⟫_ℂ).re +
        p.u * (⟪v.val,pinOp p.pos p.hm w.val⟫_ℂ).re) / p.x^2 := by
  have hx := p.hx.ne'
  rw [pair,multiplier_apply,inner_smul_right,inner_add_right,inner_smul_right,
    ← Complex.ofReal_inv,show (p.x:ℂ)/2 = ((p.x/2:ℝ):ℂ) by push_cast; rfl,
    Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.add_re,
    Complex.re_ofReal_mul]
  field_simp

theorem physical_sandwich (v w : p.State) (hv : Nonnegative v) (hw : Nonnegative w) :
    (pair p.hm p.x p.u v w).re / p.x ∈ Set.Icc ((electric v w).re / 2)
      ((electric v w).re / 2 + p.height * (⟪v.val,w.val⟫_ℂ).re) := by
  rw [physical_split]
  have a := mag_paired hv hw
  have b := pin_paired p.hm hv hw
  refine ⟨le_add_of_nonneg_right (div_nonneg (add_nonneg a.1 (mul_nonneg p.hu b.1))
    (sq_nonneg _)),add_le_add_right ?_ _⟩
  refine (div_le_div_of_nonneg_right
    (add_le_add a.2 (mul_le_mul_of_nonneg_left b.2 p.hu)) (sq_nonneg p.x)).trans_eq ?_
  unfold height
  ring

theorem height_order {q : Problem N m} (h : p.j = q.j) : p.PhysicalOrder q p.height := by
  cases p with | mk hN hm j x u hx hu =>
  cases q with | mk hN' hm' j' y v hy hv =>
  change j = j' at h
  subst j'
  let r : Problem N m := ⟨hN,hm,j,x,u,hx,hu⟩
  let s : Problem N m := ⟨hN',hm',j,y,v,hy,hv⟩
  intro z w hz hw
  refine ⟨z,w,rfl,rfl,?_⟩
  rw [← pair_flip hm x u z w,Complex.conj_re]
  exact (r.physical_sandwich z w hz hw).2.trans
    (add_le_add_left (s.physical_sandwich z w hz hw).1 _)

theorem physical_bounds {q : Problem N m} (h : p.j = q.j)
    (ht : 0 < t) {f g : RealSpace N} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    exp (-t*p.height) * ⟪(q.physicalHeat ht).op f,g⟫_ℝ ≤ ⟪(p.physicalHeat ht).op f,g⟫_ℝ ∧
    exp (-t*q.height) * ⟪(p.physicalHeat ht).op f,g⟫_ℝ ≤ ⟪(q.physicalHeat ht).op f,g⟫_ℝ :=
  ⟨p.physical_compare (p.height_order h) ht p.height_nonneg hg hf,
   q.physical_compare (q.height_order h.symm) ht q.height_nonneg hg hf⟩

end Problem

end KSVacuum.Physical
