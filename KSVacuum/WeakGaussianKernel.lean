import KSVacuum.WeakGaussianTerms
import KSVacuum.EllipticCoverEnergyFlowAllCells
import KSVacuum.EllipticCoverEnergyFlowPeriod

/-!
# Hessian on pairs of parent layers, before temporal periodization
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open KSVacuum.Hessian.Cover
open CircleLog

namespace Cells

variable {P I J : Type} {α B : ℝ}

open Uneven.Slab.Elliptic.Exhaustion
open Energy.Flow Matrix
open scoped ComplexOrder
variable {k : ℕ} {L : Type} {g f : Uneven.AxisMap k}
  {c γ C R A W : ℝ} {D : Responses g f c}
  {roots : L → Energy.Lattice} {U : Index → I × ℤ → ℝ}

abbrev Atom (L I : Type) := (Index × Index) × (L × I × ℤ) × (I × ℤ)

/-- A child link recorded relative to the chosen root of an assigned form. -/
def link (roots : L → Energy.Lattice) (p : Index) (v : L) := Energy.offset (roots v) p

def response (D : Responses g f c) (roots : L → Energy.Lattice)
    (u : Index × Index) (v : L) :=
  (D.matrix (roots v) (link roots u.1 v) (link roots u.2 v)).re

def terms (D : Responses g f c) (roots : L → Energy.Lattice)
    (U : Index → I × ℤ → ℝ) : Terms (Atom L I) I where
  left z := z.2.1.2
  right z := z.2.2
  weight z := 2*response D roots z.1 z.2.1.1 *
    (U (link roots z.1.1 z.2.1.1) z.2.1.2 * U (link roots z.1.2 z.2.1.1) z.2.2)

def kernel (D : Responses g f c) (roots : L → Energy.Lattice)
    (U : Index → I × ℤ → ℝ) : Kernel I :=
  (terms D roots U).H

def reverse (L I : Type) : Atom L I ≃ Atom L I where
  toFun z := ((z.1.2,z.1.1),(z.2.1.1,z.2.2),z.2.1.2)
  invFun z := ((z.1.2,z.1.1),(z.2.1.1,z.2.2),z.2.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem response_symm (s : Assignment D γ C A) (p q : Index) (v : L) :
    response D roots (p,q) v = response D roots (q,p) v := by
  have h := congrArg (fun m : Matrix Index Index ℂ => (m (link roots q v) (link roots p v)).re)
    (s.psd (roots v)).isHermitian.eq
  simp only [Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re] at h
  exact h

theorem kernel_symmetric (s : Assignment D γ C A) (roots : L → Energy.Lattice)
    (U : Index → I × ℤ → ℝ) (m : ℤ) : (kernel D roots U (-m))ᵀ = kernel D roots U m := by
  ext i j
  refine (terms D roots U).symmetric (reverse L I) (fun _ => rfl) (fun _ => rfl) ?_ m j i
  rintro ⟨⟨p,q⟩,⟨v,b⟩,d⟩
  change 2*response D roots (q,p) v *
      (U (link roots q v) d * U (link roots p v) b) =
    2*response D roots (p,q) v * (U (link roots p v) b * U (link roots q v) d)
  rw [response_symm s p q,mul_comm (U (link roots q v) d)]

end Cells

end KSVacuum.Weak.Gaussian
