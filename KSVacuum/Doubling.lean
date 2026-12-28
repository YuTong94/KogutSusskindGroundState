import KSVacuum.HeatTrace
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The trace tangent and geometric bootstrap in §§5–6

The interlaced trace has equal endpoint values. The exact input to the
tangent argument is recorded here, including its one-sided derivative
before taking a logarithm. The limit of an insertion scheme is kept as
an explicit analytic hypothesis when identifying it with a heat trace.
-/

noncomputable section
open Real Set Filter Topology
namespace KSVacuum

/-- M includes κ. L and L' are the logarithms before and after doubling. -/
def Interlaced (t δ α M L L' : ℝ) : Prop :=
  ∃ F : ℝ → ℝ,
    F 0 = exp L ∧ F δ = F 0 ∧ F (δ/2) = exp L' ∧
    ConvexOn ℝ (Icc 0 δ) (fun s => log (F s)) ∧
    HasDerivWithinAt F (-(t*δ*α^2*M/8) * F 0) (Icc 0 δ) 0

theorem Interlaced.doubling {t δ α M L L' : ℝ} (h : Interlaced t δ α M L L') (hd : 0 < δ) :
    0 ≤ L - L' ∧ L - L' ≤ t * α^2 * δ^2 * M / 16 := by
  obtain ⟨F,h₀,h₁,hm,hc,hf⟩ := h
  have he : F 0 ≠ 0 := h₀ ▸ (exp_pos _).ne'
  have ha := hc.2 (left_mem_Icc.mpr hd.le) (right_mem_Icc.mpr hd.le)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  dsimp only at ha
  rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add, show 1/2 * δ = δ/2 by ring,
    h₁, h₀, hm, log_exp, log_exp, smul_eq_mul] at ha
  have mid : δ / 2 ∈ Icc (0:ℝ) δ := ⟨by positivity, by linarith⟩
  have hb := hc.le_slope_of_hasDerivWithinAt (left_mem_Icc.mpr hd.le) mid
    (by positivity) (hf.log he)
  rw [mul_div_cancel_right₀ _ he, slope_def_field, sub_zero, le_div_iff₀ (by positivity)] at hb
  rw [hm, h₀, log_exp, log_exp] at hb
  constructor <;> linarith

theorem half_strength {α t P : ℝ} {f : ℝ → ℝ} (ha : 0 < α)
    (hc : ConvexOn ℝ (Icc (α/2) α) f)
    (hd : HasDerivWithinAt f (-t*P) (Icc (α/2) α) α) :
    t * α * P / 2 ≤ f (α/2) - f α := by
  have k : α/2 < α := by linarith
  have h := hc.slope_le_of_hasDerivWithinAt (left_mem_Icc.mpr k.le)
    (right_mem_Icc.mpr k.le) k hd
  rw [slope_def_field, div_le_iff₀ (by linarith)] at h
  linarith

namespace Dyadic

def mesh (δ : ℝ) (j : ℕ) := δ / 2^j

theorem mesh_pos {δ : ℝ} (hd : 0 < δ) (j : ℕ) : 0 < mesh δ j := by
  unfold mesh
  positivity

theorem mesh_sq (δ : ℝ) (j : ℕ) : mesh δ j ^ 2 = δ^2 * (1/4:ℝ)^j := by
  rw [mesh, div_pow, pow_right_comm, div_pow, one_pow, div_eq_mul_inv, div_eq_mul_inv]
  norm_num

theorem drop_step (C : ℝ) (j : ℕ) :
    4/3 * C * (1-(1/4:ℝ)^j) + C * (1/4:ℝ)^j =
      4/3 * C * (1-(1/4:ℝ)^(j+1)) := by
  rw [pow_succ]
  ring

/-- A bound on increments only while the trace loss is at most one
suffices. The proof checks the condition at every induction step. -/
theorem bootstrap {D : ℕ → ℝ} {C : ℝ} (h₀ : D 0 = 0)
    (hc : 0 ≤ C) (hs : 4/3*C ≤ 1)
    (h : ∀ j, D j ≤ 1 → D (j+1) - D j ≤ C * (1/4:ℝ)^j) (j : ℕ) :
    D j ≤ 4/3*C * (1-(1/4:ℝ)^j) ∧ D j ≤ 4/3*C := by
  induction j with
  | zero => rw [h₀, pow_zero, sub_self, mul_zero]; exact ⟨le_rfl, by positivity⟩
  | succ j ih =>
    have e := h j (ih.2.trans hs)
    have b : D (j+1) ≤ 4/3*C * (1-(1/4:ℝ)^(j+1)) := by
      rw [← drop_step]
      linarith [ih.1]
    refine ⟨b, b.trans ?_⟩
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

theorem limit_error {L : ℕ → ℝ} {Z C : ℝ} (hlim : Tendsto L atTop (𝓝 Z))
    (hc : 0 ≤ C) (hs : 4/3*C ≤ 1)
    (h : ∀ j, 0 ≤ L j - L (j+1) ∧
      (L 0 - L j ≤ 1 → L j - L (j+1) ≤ C * (1/4:ℝ)^j)) :
    0 ≤ L 0 - Z ∧ L 0 - Z ≤ 4/3*C := by
  have hm : Antitone L := antitone_nat_of_succ_le (fun j => sub_nonneg.mp (h j).1)
  have e := bootstrap (D := fun j => L 0 - L j) (sub_self _) hc hs (fun j hj => by
    rw [sub_sub_sub_cancel_left]
    exact (h j).2 hj)
  have h' := (tendsto_const_nhds (x := L 0)).sub hlim
  exact ⟨ge_of_tendsto h' (Eventually.of_forall (fun j => sub_nonneg.mpr (hm (Nat.zero_le _)))),
    le_of_tendsto h' (Eventually.of_forall (fun j => (e j).2))⟩

theorem unconditional {L : ℕ → ℝ} {Z C : ℝ} (hlim : Tendsto L atTop (𝓝 Z))
    (hc : 0 ≤ C) (h : ∀ j, 0 ≤ L j - L (j+1) ∧ L j - L (j+1) ≤ C * (1/4:ℝ)^j) :
    0 ≤ L 0 - Z ∧ L 0 - Z ≤ 4/3*C := by
  have hm : Antitone L := antitone_nat_of_succ_le (fun j => sub_nonneg.mp (h j).1)
  have aux (j : ℕ) : L 0 - L j ≤ 4/3*C * (1-(1/4:ℝ)^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← drop_step]
      linarith [(h j).2]
  have h' := (tendsto_const_nhds (x := L 0)).sub hlim
  refine ⟨ge_of_tendsto h' (Eventually.of_forall (fun j => sub_nonneg.mpr (hm (Nat.zero_le _)))),
    le_of_tendsto h' (Eventually.of_forall (fun j => (aux j).trans ?_))⟩
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

end Dyadic
end KSVacuum
