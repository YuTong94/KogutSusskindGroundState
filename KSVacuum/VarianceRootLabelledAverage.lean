import KSVacuum.VarianceRootLabelledShift

/-!
# Fixed-rate mixed jets of the averaged Hessian
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I A J : Type} [Fintype A] [Fintype J] [DecidableEq J]
    {G : Hessian.Grid I} {c : A → I} {ρ : J → I} {n r s : ℕ}
    {α β B C D L V R : ℝ} {T : (A → ℝ) → (J → ℝ) → ℝ}
variable [Fintype I] (p : 0 < β) (l : β < α)
    (a : Packed G ρ V D s) (u : Packed G c V L s)

def meanJetPrice (V D L δ B : ℝ) (s n : ℕ) :=
  2 * chainPrice V (D+L) (δ/2) B (shiftJetPrice V L (δ/2) B s n) s n

theorem meanJet_nonneg (b : 0 ≤ B) (V D L δ : ℝ) (s n : ℕ) :
    0 ≤ meanJetPrice V D L δ B s n :=
  mul_nonneg (by norm_num) (b.trans (chain_floor ..))

namespace MorseJet
variable (h : MorseJet G c ρ α n B C R T)
include p l a u h

theorem radial {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    KernelJet G (Sum.elim ρ c) ρ β n (meanJetPrice V D L (α-β) B s n)
      0 ∅ (fun y => radialMatrix R T y t) := by
  let γ := β + (α-β)/2
  have k : β < γ := by unfold γ; linarith
  have m : γ < α := by unfold γ; linarith
  have e : KernelJet G (Sum.elim ρ c) ρ γ n B (radialSite R T t 0) ∅
      (mix (fun y => matrix (T y))) := by
    rw [radialSite_zero h.smooth.centered]
    exact h.hessian.reduce m.le
  have d := e.compose p k (a.both u) (shiftJet_nonneg ..) (h.shift (p.trans k) m u ht)
  rw [show γ-β = (α-β)/2 by unfold γ; ring,show α-γ = (α-β)/2 by unfold γ; ring] at d
  have v := weight_range ht
  exact (d.scale (Hessian.weight t)).enlarge
    (mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg v.1]; exact v.2)
      (h.price.trans (chain_floor ..)))

theorem average :
    KernelJet G (Sum.elim ρ c) ρ β n (meanJetPrice V D L (α-β) B s n)
      0 ∅ (meanMatrix R T) :=
  KernelJet.integrate (F := radialMatrix R T) h.smooth.weight
    (fun _ ht => h.radial p l a u ht)

end MorseJet

end KSVacuum.Perturbed.Variance.Roots
