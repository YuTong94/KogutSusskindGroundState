import KSVacuum.PositiveBlocks

/-!
# Positivity of the real periodization for every orthogonal color twist
-/

noncomputable section
open Finset Matrix
namespace KSVacuum.CircleLog
open Uneven.Slab _root_.Unitary
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {T : ℕ} {α M a b r : ℝ}

variable {O : Rotation J} {U : unitary (Square J)} {θ : J → ℝ} {z : ℤ → ℝ}
variable {H : Kernel I}
open scoped ComplexOrder ComplexConjugate

theorem char_neg (n : ℤ) (t : ℝ) : character (-n) t = conj (character n t) := by
  simp [character,wave,← Complex.exp_conj]

theorem backward_eq (I : Type) [DecidableEq I] (T : ℕ) (s : ℝ) :
    backward I T s = ((T:ℝ)⁻¹) • (forward I T s)ᴴ := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases e : i = j
  · simp [backward,forward,e,char_neg,Complex.real_smul]
  simp [backward,forward,e,Ne.symm e]

namespace Fiber

theorem positive_symbol {K : ℤ → Square I} (g : Fiber α M a b K) (t : ℝ) :
    (symbol K t).PosDef :=
  (g.symmetry t).posDef_iff_eigenvalues_pos.mpr fun i => g.gap.trans_le (g.window t i).1

theorem positive_twisted {K : ℤ → Square I} (g : Fiber α M a b K) (ht : 0 < T) (s : ℝ) :
    (twisted T s K).PosDef := by
  rw [periodize ht s g.decay.le g.localize,fourier,backward_eq,mul_smul_comm]
  exact (congruence (positive_blocks _ (fun j : Fin T => g.positive_symbol (angle s j)))
    (CircleLog.inverse I ht s)).smul (show 0 < (T:ℝ)⁻¹ by positivity)

theorem positive_spatial (h : Fiber α M a b (complexKernel H)) (ht : 0 < T) (O : Rotation J) :
    (spatial T O H).PosDef := by
  obtain ⟨U,θ,q⟩ := oriented O
  change BasisOf O U θ at q
  apply real_positive
  rw [q.diagonalize ht h.decay.le h.localize]
  exact congruence (positive_blocks _ (fun i => h.positive_twisted ht (θ i/T)))
    (frame_unitary _ U).2

end Fiber
end KSVacuum.CircleLog
