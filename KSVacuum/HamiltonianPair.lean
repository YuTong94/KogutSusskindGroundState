import KSVacuum.ElectricPair

/-!
# Polarization of the physical Hamiltonian

For any normalized form minimizer, testing in the form domain gives
the weak eigenvalue equation. The argument uses real lines through the
minimizer and also their multiples by the imaginary unit.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical

variable {N m : ℕ} {hn : 0 < N} (hm : 1 < m) {j : Sector} (x u : ℝ)

def pair (w v : States hn j) : ℂ :=
  (x:ℂ)/2 * electric w v + ⟪w.val,multiplier hn hm x u v.val⟫_ℂ

theorem pair_diag (v : States hn j) : pair hm x u v v = (form hn hm j x u v:ℂ) := by
  rw [pair,electric_diag,multiplier_form,form]
  push_cast
  rfl

theorem pair_flip (v w : States hn j) : conj (pair hm x u v w) = pair hm x u w v := by
  have e : ⟪multiplier hn hm x u w.val,v.val⟫_ℂ =
    ⟪w.val,multiplier hn hm x u v.val⟫_ℂ := multiplier_symmetric hn hm x u _ _
  rw [pair,pair,map_add,map_mul,map_div₀,Complex.conj_ofReal,electric_flip,inner_conj_symm,e]
  simp [show (2:ℂ) = 1+1 by norm_num]

theorem pair_add (v w z : States hn j) : pair hm x u v (w+z) =
    pair hm x u v w + pair hm x u v z := by
  simp only [pair,electric_add,Submodule.coe_add,map_add,inner_add_right]
  ring

theorem pair_smul (v w : States hn j) (c : ℂ) :
    pair hm x u v (c • w) = c * pair hm x u v w := by
  simp only [pair,electric_smul,Submodule.coe_smul_of_tower,map_smul,inner_smul_right]
  ring

theorem pair_sum (v w z : States hn j) :
    pair hm x u (v+w) z = pair hm x u v z + pair hm x u w z := by
  simp only [pair,electric_sum,Submodule.coe_add,inner_add_left]
  ring

theorem pair_scale (v w : States hn j) (c : ℂ) :
    pair hm x u (c • v) w = conj c * pair hm x u v w := by
  rw [← pair_flip,pair_smul,map_mul,pair_flip]

def shifted (a : ℝ) (v w : States hn j) := pair hm x u v w - (a:ℂ) * ⟪v,w⟫_ℂ

theorem shifted_diag (a : ℝ) (v : States hn j) : shifted hm x u a v v =
    ((form hn hm j x u v - a * ‖v‖^2 : ℝ):ℂ) := by
  rw [shifted,pair_diag,inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem shifted_line (a t : ℝ) (v w : States hn j) :
    (shifted hm x u a (v+(t:ℂ) • w) (v+(t:ℂ) • w)).re =
      (shifted hm x u a v v).re + 2*t*(shifted hm x u a w v).re +
      t^2*(shifted hm x u a w w).re := by
  simp only [shifted,pair_sum,pair_add,pair_scale,pair_smul,inner_add_left,inner_add_right,
    inner_smul_left (𝕜 := ℂ) (E := States hn j),inner_smul_right (𝕜 := ℂ) (E := States hn j),Complex.conj_ofReal]
  rw [← pair_flip hm x u w v,← inner_conj_symm w v]
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.conj_re,
    Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem linear_zero {A b : ℝ} (ha : 0 ≤ A) (h : ∀ t : ℝ, 0 ≤ 2*t*b + t^2*A) :
    b = 0 := by
  have e := h (-b/(A+1))
  have hp : 0 < A+1 := by positivity
  field_simp at e
  nlinarith [mul_nonneg ha (sq_nonneg b)]

variable {hm x u} {a b : ℝ} {h : TwoLevels (States hn j) a b}

theorem weak_real (e : h.form = form hn hm j x u) (w : States hn j) :
    (shifted hm x u a w h.ground).re = 0 := by
  have k (v : States hn j) : 0 ≤ (shifted hm x u a v v).re := by
    rw [shifted_diag,Complex.ofReal_re,← e]
    exact sub_nonneg.mpr (h.first _)
  apply linear_zero (k w)
  intro t
  have z := k (h.ground + (t:ℂ) • w)
  rwa [shifted_line,shifted_diag _ _ _ _ h.ground,Complex.ofReal_re,← e,h.ground_energy,
    h.unit,one_pow,mul_one,sub_self,zero_add] at z

theorem weak_equation (e : h.form = form hn hm j x u) (w : States hn j) :
    pair hm x u w h.ground = (a:ℂ) * ⟪w,h.ground⟫_ℂ := by
  apply sub_eq_zero.mp
  change shifted hm x u a w h.ground = 0
  have k := weak_real e (Complex.I • w)
  have z : shifted hm x u a (Complex.I • w) h.ground =
      -Complex.I * shifted hm x u a w h.ground := by
    rw [shifted,pair_scale,inner_smul_left (𝕜 := ℂ) w h.ground Complex.I,Complex.conj_I,shifted]
    ring
  rw [z,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] at k
  exact Complex.ext (weak_real e w) k

end KSVacuum.Physical
