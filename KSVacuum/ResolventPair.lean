import KSVacuum.HessianDifference

/-!
# Stability of averaged resolvents under a change of background
-/

noncomputable section
open Finset Real intervalIntegral
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]
open _root_.Unitary
variable {s : H.IsHermitian} {f g : ℝ → ℝ}
open scoped MatrixOrder
variable {A : ℝ → Mat I}

structure Pair (G : Grid I) (α c M η V L : ℝ) (k : ℕ) (H K : Mat I) : Prop where
  left : Localized G α c M H
  right : Localized G α c M K
  symH : H.IsHermitian
  symK : K.IsHermitian
  growth : G.Growth V k
  volume : 0 ≤ V
  positive : 0 ≤ η
  rate : η ≤ decay α c M/2
  nonneg : 0 ≤ L
  diff : G.Bound η L (H-K)

def inverseSlope (V α c M : ℝ) (k : ℕ) := 2/π * (2 * bill V α c M k ^ 2)

theorem inverseSlope_nonneg (V α c M : ℝ) (k : ℕ) : 0 ≤ inverseSlope V α c M k := by
  unfold inverseSlope
  positivity

namespace Pair
variable (p : Pair G α c M η V L k H K)
include p

omit [DecidableEq I] in
theorem positive_left : H.PosDef := posdef p.left.positive p.left.gap p.symH

omit [DecidableEq I] in
theorem positive_right : K.PosDef := posdef p.right.positive p.right.gap p.symK

theorem averaged (e : Path f g) (ha : ∀ t ∈ Set.Icc (0:ℝ) 1, f t ≤ 1) :
    G.Bound η ((bill V α c M k)^2 * L)
      (p.symH.cfc (average f g) - p.symK.cfc (average f g)) := by
  rw [e.eval p.positive_left,e.eval p.positive_right,
    Hessian.integral_sub (e.regular p.positive_left) (e.regular p.positive_right)]
  apply integral_bound
  · exact fun i j =>
      (e.regular p.positive_left i j).sub (e.regular p.positive_right i j)
  intro t ht
  obtain ⟨u,v,w⟩ := e.positive t ht
  exact pencil_difference p.left p.right p.growth p.volume u v w (ha t ht)
    p.positive p.rate p.nonneg p.diff

theorem inverse : G.Bound η (inverseSlope V α c M k * L)
    ((CFC.sqrt H)⁻¹ - (CFC.sqrt K)⁻¹) := by
  have u := p.averaged first_path (fun _ _ => le_rfl)
  have v := p.averaged second_path (fun t ht => by nlinarith [ht.1,ht.2])
  rw [root_expansion p.positive_left,root_expansion p.positive_right,← smul_sub,
    add_sub_add_comm]
  convert (u.add v).smul (show 0 ≤ 2/π by positivity) using 1
  · unfold inverseSlope
    ring
  rfl

end Pair
end KSVacuum.Hessian
