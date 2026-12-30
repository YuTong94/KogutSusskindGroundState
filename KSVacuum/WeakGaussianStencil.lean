import KSVacuum.WeakGaussianKernel

/-!
# The stencil bounds used by a temporal Hessian row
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
open Energy.Flow
variable {k : ℕ} {L : Type} {g f : Uneven.AxisMap k}
  {c γ C R A W : ℝ} {D : Responses g f c}
  {roots : L → Energy.Lattice} {U : Index → I × ℤ → ℝ}

def column (roots : L → Energy.Lattice) (U : Index → I × ℤ → ℝ)
    (p : Index) (i : I) (z : L × I × ℤ) :=
  if z.2.1 = i then |U (link roots p z.1) z.2| else 0

/-- Row and translated column norms of the free map. The temporal bound
is relative to one cell of child roots. -/
structure Stencil (roots : L → Energy.Lattice) (U : Index → I × ℤ → ℝ) (A R : ℝ) : Prop where
  nonneg : 0 ≤ A
  rows : ∀ p, Mass (fun z => |U p z|) A
  columns : ∀ p i, Mass (column roots U p i) A
  time : ∀ v p z, U (link roots p v) z ≠ 0 → |(z.2:ℝ)| ≤ R + rootDist 0 p

def damping (γ : ℝ) (p : Index) := exp (-γ * rootDist 0 p)

def charge (γ : ℝ) (roots : L → Energy.Lattice) (U : Index → I × ℤ → ℝ) (i : I)
    (z : Atom L I) :=
  (damping γ z.1.1 * damping γ z.1.2) *
    (column roots U z.1.1 i z.2.1 * |U (link roots z.1.2 z.2.1.1) z.2.2|)

theorem damping_mass (p : 0 < γ) : Mass (damping γ) (shell γ) :=
  ⟨fun _ => (exp_pos _).le,(exp_sum p 0).summable,(exp_sum p 0).tsum_eq.le⟩

theorem Stencil.charge_mass (u : Stencil roots U A R) (p : 0 < γ) (i : I) :
    Mass (charge γ roots U i) (A*A*(shell γ*shell γ)) := by
  have h := damping_mass p
  exact (h.pairs h.pos (fun _ => h)).pairs (mul_nonneg u.nonneg u.nonneg)
    (fun z => (u.columns z.1 i).pairs u.nonneg (fun v => u.rows (link roots z.2 v.1)))

theorem root_link (p : Index) (v : L) :
    rootDist (roots v) (link roots p v) = rootDist 0 p := by
  simp [link,Energy.offset,rootDist]

theorem Stencil.time_diff (u : Stencil roots U A R) (v : L) (p q : Index)
    (b d : I × ℤ) (hb : U (link roots p v) b ≠ 0) (hd : U (link roots q v) d ≠ 0) :
    |((d.2 - b.2 : ℤ):ℝ)| ≤ 2*R + rootDist 0 p + rootDist 0 q := by
  rw [Int.cast_sub]
  exact (abs_sub _ _).trans ((add_le_add (u.time _ _ _ hd) (u.time _ _ _ hb)).trans_eq
    (by ring))

end Cells

end KSVacuum.Weak.Gaussian
