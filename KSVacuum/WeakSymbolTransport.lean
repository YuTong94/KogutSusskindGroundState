import KSVacuum.WeakSymbolNumbers

/-!
# A common slot numbering for all clock lengths and twists
-/

noncomputable section
open Finset Matrix Filter Topology Real
open scoped Classical ComplexConjugate
namespace KSVacuum.CircleLog.Probe
open Uneven.Slab Uneven.Slab.Elliptic Exhaustion Energy.Flow
open Haar.Forest.Rect Haar.Forest.Rect.TreeChart
open Weak.Gaussian.Cells

open Haar Haar.Forest Haar.Forest.Rect.Mesh
variable {k d N M W n m l q T : ℕ} [NeZero N] [NeZero M] [NeZero W]
  [NeZero n] [NeZero m] [NeZero l] [NeZero T]
  {I : Type} [Fintype I] {g f : Uneven.AxisMap k} {X Y : ℕ}
  {c γ C A R B β : ℝ} {D : Responses g f c}
  {U : Index → I × ℤ → ℝ}

variable {J : Type} [Fintype J] (E : I ≃ J)

omit [NeZero W] [Fintype I] [Fintype J] in
theorem Reads.number (Q : Mesh d N M T n m l) (w : Window d)
    (e : Q.Residual ≃ Space I q) (h : 0 < q) (a : Reads Q w e W h U) :
    Reads Q w (e.trans (numbers E q)) W h (numbered E U) := by
  intro z j b
  rw [numbered_field]
  exact a (pull E z) j b

omit [NeZero W] [Fintype I] [Fintype J] in
theorem Tests.number (t : Tests d N M W U) : Tests d N M W (numbered E U) := by
  obtain ⟨q₀,h₀,t⟩ := t
  refine ⟨q₀,h₀,fun q hq e => ?_⟩
  obtain ⟨T,n,m,l,p,r,s,t,Q,w,F,g,h⟩ := t q hq e
  exact ⟨T,n,m,l,p,r,s,t,Q,w,_,g,Reads.number E Q w F hq h⟩

omit [Fintype I] in
/-- The physical image identity after choosing the slot numbering. -/
theorem numbered_image {K : Type} [Fintype K] [DecidableEq K] {L : Type} [Fintype L]
    {roots : L → Energy.Lattice} {Z : ℝ} (v : Stencil roots U A R)
    (s : Assignment D γ C Z) (b : 0 < γ) (h : 0 < q) (O : Rotation K)
    (z : Space J q × K → ℝ) :
    z ⬝ᵥ spatial q O (kernel D roots (numbered E U)) *ᵥ z =
      2 * ∑ j : Fin q, ∑ r, ∑ a, D.value (roots r)
        (field U (continuation h O (pull E z)) j.val a) := by
  rw [(numbered_stencil E v).image s b h]
  simp_rw [numbered_field]

end KSVacuum.CircleLog.Probe
