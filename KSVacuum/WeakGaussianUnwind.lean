import KSVacuum.WeakGaussianWindow

/-!
# Pulling the finite chart coefficients back to the infinite time axis
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells


open CircleLog
variable {d n m l q N M T W : ℕ}
  [NeZero N] [NeZero M] [NeZero W] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  {P : Mesh d N M W n m 2} {Q : Mesh d N M T n m l}
  (h : MeshTiling P Q) (hl : l = q*2)

open Uneven.Slab.Elliptic.Exhaustion
variable (hq : 0 < q) (straight : ∀ i, Q.time.axis.t i = i*d)

variable (w : Window d)

def unwound (p : Index) (z : P.Residual × ℤ) : ℝ :=
  if z.2 ∈ times d p then coefficient Q w (linkAt N M T p) (slot h hl hq z) else 0

theorem unwound_active {p : Index} {z : P.Residual × ℤ}
    (a : unwound h hl hq w p z ≠ 0) :
    z.2 ∈ times d p ∧ coefficient Q w (linkAt N M T p) (slot h hl hq z) ≠ 0 := by
  unfold unwound at a
  split at a
  · exact ⟨by assumption,a⟩
  exact (a rfl).elim

include straight in
theorem unwind_sum (u : 8 < q) (p : Index) (f : Q.Residual → ℝ → ℝ)
    (zero : ∀ i, f i 0 = 0) :
    HasSum (fun z => f (slot h hl hq z) (unwound h hl hq w p z))
      (∑ i, f i (coefficient Q w (linkAt N M T p) i)) := by
  have a : ∀ z : P.Residual × ℤ, z ∉ univ ×ˢ times d p →
      f (slot h hl hq z) (unwound h hl hq w p z) = 0 := by
    intro z x
    have e : z.2 ∉ times d p := fun b => x (mem_product.mpr ⟨mem_univ _,b⟩)
    simp [unwound,e,zero]
  suffices g : ∑ z ∈ (univ : Finset P.Residual) ×ˢ times d p,
      f (slot h hl hq z) (unwound h hl hq w p z) =
      ∑ i, f i (coefficient Q w (linkAt N M T p) i) by
    rw [← g]
    exact hasSum_sum_of_ne_finset_zero a
  apply Finset.sum_of_injOn (slot h hl hq) (slot_injective h hl hq u p) (fun _ _ => mem_univ _)
  · intro i _ e
    by_cases b : coefficient Q w (linkAt N M T p) i = 0
    · rw [b,zero]
    obtain ⟨t,j,k⟩ := time_lift hl hq straight p i (coefficient_support Q w _ _ b)
    exfalso
    apply e
    refine ⟨(h.residual i,t),mem_product.mpr ⟨mem_univ _,j⟩,?_⟩
    apply (labels h hl).injective
    rw [slot,Equiv.apply_symm_apply,labels_apply,k]
  · intro z b
    simp [unwound,(mem_product.mp b).2]

end Cells

end KSVacuum.Weak.Gaussian
