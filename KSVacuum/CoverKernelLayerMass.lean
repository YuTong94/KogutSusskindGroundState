import KSVacuum.CoverKernelLayerSheets
import KSVacuum.WeakQuotientObserve
import KSVacuum.WeakMaxwellLower
import KSVacuum.WeakGaussianReduction

/-!
# Retained-plane Gaussian integrals, independent of the presentation of the lattice counts
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan

open Uneven.Slab Uneven.Slab.Elliptic Exhaustion Energy.Flow
variable {c B β : ℝ} {X N q l m n j i : ℕ}

open Weak Weak.Gaussian TreeChart
namespace Sheet

variable (U : Sheet c) {T M N' T' M' K K' : ℕ}

/-- The mass at a physical quotient, retaining l marked time planes at
stride K. The positive count proofs do not enter the result. -/
def amount (hn : 0 < N) (ht : 0 < T) (r : Plan N M) (l K : ℕ) (z σ δ x : ℝ) (Ω : GroupQ) :=
  let : NeZero N := ⟨hn.ne'⟩
  let : NeZero T := ⟨ht.ne'⟩
  Weak.Gaussian.mass (fun y : Coordinates.Space hn (Fin T) =>
    Twisted.F hn U.form z Ω y + planePin hn r l K σ δ x y)

theorem amount_eq {hn : 0 < N} {ht : 0 < T} {hn' : 0 < N'} {ht' : 0 < T'}
    {r : Plan N M} {r' : Plan N' M'} (l : ℕ)
    {z z' : ℝ} (σ δ x : ℝ) (Ω : GroupQ)
    (n : N = N') (t : T = T') (a : K = K') (b : z = z')
    (f : ∀ A : Links, Linear.B r A = Linear.B r' A) :
    U.amount hn ht r l K z σ δ x Ω = U.amount hn' ht' r' l K' z' σ δ x Ω := by
  subst N' T' K' z'
  let : NeZero N := ⟨hn.ne'⟩
  let : NeZero T := ⟨ht.ne'⟩
  unfold amount
  apply congrArg Weak.Gaussian.mass
  funext y
  simp only [planePin,linearPin,Hodge.pinMass,f]

end Sheet

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan
