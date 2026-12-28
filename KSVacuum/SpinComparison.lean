import KSVacuum.SpinProjection
import KSVacuum.Fidelity

/-!
# Accuracy of the low levels and the compressed vacuum, §7.3
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum.Physical
open Module

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : E →ₗᵢ[ℂ] States hn j} {x u x₀ X J ζ a b r t g : ℝ}
  {h : TwoLevels (States hn j) a b} {k : TwoLevels E r t}

theorem upwards (hf : h.form = form hn hm j x u) (hk : k.form = energy U hm x u) :
    a ≤ r ∧ b ≤ t := by
  simpa only [one_mul,add_zero] using (liftTransfer hf hk).lower zero_le_one (by simp)

def LowTrial (U : E →ₗᵢ[ℂ] States hn j) : Prop :=
  ∀ w : E, ∃ v : E, 0 < ‖v‖^2 ∧ ⟪w,v⟫_ℂ = 0 ∧ casimir (U v) ≤ 3*‖v‖^2

theorem LowTrial.ceiling (l : LowTrial U) (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hx' : x ≤ X)
    (hu' : u ≤ 1) (hk : k.form = energy U hm x u) : t ≤ budget N x₀ + 3*X/2 := by
  obtain ⟨v,hv,ho,he⟩ := l k.ground
  apply le_of_mul_le_mul_right _ hv
  have hv' := k.higher ho
  rw [hk,energy] at hv'
  have hh := upper hn hm (hx₀.trans_le hx) hu' (U v)
  rw [U.norm_map] at hh
  have hb : budget N x ≤ budget N x₀ :=
    div_le_div_of_nonneg_left (by positivity) hx₀ hx
  unfold budget at hb ⊢
  linarith only [hv',hh,mul_le_mul_of_nonneg_right hb hv.le,
    mul_le_mul_of_nonneg_left he (hx₀.trans_le hx).le,
    mul_le_mul_of_nonneg_right hx' hv.le]

structure Comparison (a b r t ζ : ℝ) : Prop where
  ground : a ≤ r
  excited : b ≤ t
  upper : r ≤ a + ζ
  upper' : t ≤ b + ζ

theorem Comparison.gap (e : Comparison a b r t ζ) (hg : g ≤ b-a) :
    g-ζ ≤ t-r := by linarith [e.excited,e.upper]

theorem SpinFloor.compare [FiniteDimensional ℂ E] (f : SpinFloor U J) (l : LowTrial U) (hx₀ : 0 < x₀)
    (hx : x₀ ≤ x) (hx' : x ≤ X) (hu : 0 ≤ u) (hu' : u ≤ 1) (hζ : 0 < ζ)
    (hJ : budget N x₀ + 3*X/2 ≤ threshold N x₀ J ζ)
    (hf : h.form = form hn hm j x u) (hk : k.form = energy U hm x u) :
    Comparison a b r t ζ := by
  obtain ⟨er,et⟩ := upwards hf hk
  have h₁ := (l.ceiling hx₀ hx hx' hu' hk).trans hJ
  have h₂ := (f.transfer hx₀ hx hu hu' hζ hf hk).lower zero_le_one (by simpa using h₁)
  simp only [one_mul] at h₂
  exact ⟨er,et,h₂.1,h₂.2⟩

theorem normalized_embedding (w : E) (hw : ‖w‖ = 1) : unitVector (U w) = U w := by
  simp [unitVector,U.norm_map,hw]

theorem compression_angle (hf : h.form = form hn hm j x u) (hk : k.form = energy U hm x u)
    (hg : 0 < g) (hg' : g ≤ b-a) (he : r ≤ a + ζ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • h.ground - U k.ground‖^2 ≤ 2*ζ/g := by
  have hu : U k.ground ≠ 0 := norm_ne_zero_iff.mp (by rw [U.norm_map,k.unit]; norm_num)
  have e : h.form (U k.ground) ≤ (a+ζ)*‖U k.ground‖^2 := by
    have h₁ := k.ground_energy
    rw [hk,energy] at h₁
    rwa [hf,U.norm_map,k.unit,one_pow,mul_one,h₁]
  simpa only [normalized_embedding k.ground k.unit] using h.approx hu hg hg' e

end KSVacuum.Physical
