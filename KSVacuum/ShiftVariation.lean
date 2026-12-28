import KSVacuum.HorizontalForm
import KSVacuum.LinkSpin
import KSVacuum.QuaternionError

/-!
# Local differences imply bounds for the electric form
-/

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped InnerProductSpace
namespace KSVacuum.Physical
open Haar Poly

variable {N : ℕ} (hn : 0 < N)

theorem rotation_distance (i : Generator N) (t : ℝ) (e : Edge N) :
    ‖reprQ (rotation hn i t e) - 1‖ ≤ |t| := by
  by_cases he : edgeOf i = e
  · subst e
    let a := t • ((1/2:ℝ) • axisOf hn i)
    have ha : a.re = 0 := by simp [a,axisOf,angularField]
    have h := angular_exp_dist ha (t := 1) zero_le_one
    rw [one_smul,mul_one] at h
    apply h.trans
    rw [show ‖a‖ = _ from norm_smul t ((1/2:ℝ) • axisOf hn i),norm_smul,axis_norm,mul_one,
      Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (by norm_num)
  rw [rotate_inactive hn i e he t,sub_self,norm_zero]
  exact abs_nonneg _

theorem shift_distance (i : Generator N) (t : ℝ) (e : Edge N) (U : Config N) :
    ‖reprQ (shift hn i t U e) - reprQ (U e)‖ ≤ |t| := by
  rw [shift,Pi.mul_apply,map_mul,← sub_one_mul,norm_mul,repr_unit,mul_one]
  exact rotation_distance hn i t e

theorem modulus_bound (u : Hilbert N) : ‖modulus.apply u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [modulus.value u] with U e
  rw [e]
  simp [modulus]

theorem dominated_by_pair (u w z : Hilbert N) {D : ℝ} (hp : 0 ≤ D)
    (h : ∀ᵐ U ∂law N, ‖u U‖ ≤ D * (‖w U‖ + ‖z U‖)) :
    ‖u‖ ≤ D * (‖w‖ + ‖z‖) := by
  have q := (norm_add_le (modulus.apply w) (modulus.apply z)).trans
    (add_le_add (modulus_bound w) (modulus_bound z))
  apply le_trans _ (mul_le_mul_of_nonneg_left q hp)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_add (modulus.apply w) (modulus.apply z),modulus.value w,
    modulus.value z,h] with U a b c hU
  rw [a,Pi.add_apply,b,c]
  change _ ≤ D * ‖(‖w U‖:ℂ) + (‖z U‖:ℂ)‖
  rwa [← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

def Variation (u : Hilbert N) (M : ℝ) :=
  ∀ i, ∀ᶠ t in 𝓝 (0:ℝ), ‖orbit hn i u t - u‖ ≤ M*|t|

variable {hn} {u : Hilbert N} {M : ℝ}

theorem Variation.bound (h : Variation hn u M) (i : Generator N) (n : ℕ) :
    ‖projectedD hn i n u‖ ≤ M := by
  apply le_of_tendsto (deriv_projected hn i n u).tendsto_slope_zero.norm
  filter_upwards [(h i).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht h0
  have ht' : t ≠ 0 := h0
  simp only [orbit_zero,zero_add,norm_smul]
  have eq : orbit hn i (proj N n u) t = proj N n (orbit hn i u t) :=
    (flow_projection hn n i t u).symm
  rw [eq,← map_sub,norm_inv,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (((space N n).norm_starProjection_apply_le _).trans ht)
    (by positivity : 0 ≤ |t|⁻¹)).trans_eq
  field_simp

theorem Variation.state (h : Variation hn u M) :
    ∃ v : States hn .full, v.val = u ∧ casimir v ≤ (6*N^2:ℝ)*M^2 := by
  have k (n : ℕ) : probe hn n u ≤ (6*N^2:ℝ)*M^2 := by
    apply (sum_le_card_nsmul univ _ (M^2) (fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h.bound i n) 2)).trans_eq
    rw [card_univ,generator_count]
    simp
  let v : States hn .full := ⟨u,probe_domain k⟩
  exact ⟨v,rfl,le_of_tendsto (probe_limit v) (Eventually.of_forall k)⟩

end KSVacuum.Physical
