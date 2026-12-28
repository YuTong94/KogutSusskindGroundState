import KSVacuum.ClosureRatio
import KSVacuum.MeshIntegral
import KSVacuum.MeshComparison
import KSVacuum.ThermalChart

/-!
# Conversion from the terminal Gaussian to the sampled oscillator

The relation at fixed closure still requires a quadratic identification.
Here the common additive shift and its error follow from that relation.
-/

noncomputable section
open MeasureTheory Real
open scoped Quaternion
namespace KSVacuum.Weak
open Haar Oscillator
open CircleLog (Rotation stack)

variable {N m L M n k : ℕ} {hm : 1 < m} {hn : 0 < N} {hl : 0 < L}
  {δ x A B C α a b r D z₀ I Y : ℝ} {p : ChartScale m} {q : Threshold}
  {R₀ : Plan L M}

structure Conversion (a B b D A x : ℝ) where
  steps : Finset ℕ
  data : ℕ → CircleLog.Layer a B b D
  periods : CircleLog.Periods steps data (Fin 3) x A
  physical : ℝ
  microscopic : ℝ

def amplitude (hn : 0 < N) (hm : 1 < m) (n : ℕ) (δ α : ℝ) (g : GroupQ) :=
  ∫ z : Fin (n.pred+1) → Mesh.Vector N, Mesh.twisted hn (Plan.manuscript m hm N).2 δ α g z

def defect (a B b D A x : ℝ) :=
  CircleLog.loss b D * CircleLog.fee A (CircleLog.exponent a B b D) * x

namespace Conversion
variable (u : Conversion a B b D A x)

def factor (k : ℕ) (O : ℕ → Rotation (Fin 3)) := stack u.steps u.data k O

def Controlled (z₀ : ℝ) := ∀ k : ℕ, 0 < k → k ≤ 2 → ∀ O : ℕ → Rotation (Fin 3),
  |log (u.factor k O) - k*z₀| ≤ defect a B b D A x

theorem slope (hA : 0 ≤ A) (hx : 0 < x)
    (hR : 6/CircleLog.exponent a B b D ≤ R x) : ∃ z₀, u.Controlled z₀ := by
  obtain ⟨z₀,e⟩ := CircleLog.uniform_slope u.periods hA hx hR
  refine ⟨z₀,fun k hk hk' O => (e k hk O).trans ?_⟩
  have v := (u.data 0).control.positive
  have g : 0 < 1 - exp (-(CircleLog.exponent a B b D/2)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by linarith [v.1]))
  have hp : 0 ≤ CircleLog.fee A (CircleLog.exponent a B b D) := by
    have := v.1
    unfold CircleLog.fee CircleLog.charge
    positivity
  have c : (k:ℝ) ≤ 2 := by exact_mod_cast hk'
  rw [defect,mul_assoc (CircleLog.loss b D)]
  exact mul_le_mul_of_nonneg_right (by nlinarith [v.2]) (mul_nonneg hp hx.le)

theorem sampled (hd : 0 < δ) (hf : Mesh.Fine m δ) (ha : 1/2 ≤ α)
    (hu : α ≤ 1) (ht : 0 < n) :
    0 < (∫ g, amplitude hn hm n δ α g ∂probability) ∧
    gaussianLog hn hm n δ α = log (∫ g, amplitude hn hm n δ α g ∂probability) := by
  let v := (Plan.manuscript m hm N).2
  have hw (i : Index N) : 0 < Mesh.rate hn v δ α i :=
    lt_of_lt_of_le (by norm_num) (Mesh.floor hn hm hd hf ha hu i)
  have h₀ : 0 ≤ α := by linarith
  have e : Mesh.sampled hn v δ α n = ∫ g, amplitude hn hm n δ α g ∂probability :=
    Mesh.sampled_eq hn v hd h₀ hw n
  rw [← e]
  exact ⟨(div_pos (exp_pos _) (Mesh.partition_pos hw (by positivity))).trans_le
    (Mesh.sampled_bounds hn v hd h₀ ht hw).1,rfl⟩

end Conversion
end KSVacuum.Weak
