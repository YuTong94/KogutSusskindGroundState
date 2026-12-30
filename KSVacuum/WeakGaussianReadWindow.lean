import KSVacuum.WeakGaussianUnwind
import KSVacuum.WeakGaussianField

/-!
# Exact evaluation of the lifted stencil in local coordinates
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

open TreeChart Hessian.Cover
variable (w : Window d)

/-- Only the unique representative close enough to enter this row matters. -/
def closeTime (d : ℕ) (p : Index) (hq : 0 < q) (j : Fin q) :=
  if e : ∃ t ∈ times d p, residue hq t = j then Classical.choose e else (0:ℤ)

omit [NeZero l] [NeZero n] [NeZero m] [NeZero N] [NeZero M] [NeZero W] [NeZero T] in
theorem close_time (u : 8 < q) {p : Index} {t : ℤ} (a : t ∈ times d p) :
    closeTime d p hq (residue hq t) = t := by
  have e : ∃ r ∈ times d p, residue hq r = residue hq t := ⟨t,a,rfl⟩
  rw [closeTime,dite_eq_left e]
  exact residue_window hq u (mem_Icc.mp e.choose_spec.1) (mem_Icc.mp a) e.choose_spec.2

def localInput (y : P.Residual → ℤ → Color) (s : ℤ) (p : Index) (i : Q.Residual) :=
  y (h.residual i) (s + closeTime d p hq (position hl (Q.address i).2.2))

theorem input_slot (u : 8 < q) (y : P.Residual → ℤ → Color) (s : ℤ) (p : Index)
    {z : P.Residual × ℤ} (a : z.2 ∈ times d p) :
    localInput h hl hq y s p (slot h hl hq z) = y z.1 (s+z.2) := by
  obtain ⟨x,v⟩ := Prod.mk.inj (show (h.residual (slot h hl hq z),
      position hl (Q.address (slot h hl hq z)).2.2) = (z.1,residue hq z.2)
    from (labels h hl).apply_symm_apply _)
  rw [localInput,x,v,close_time hq u a]

include straight in
theorem read_window (u : 8 < q) (y : P.Residual → ℤ → Color) (s : ℤ) (a : Fin 3)
    (p : Index) :
    field (unwound h hl hq w) y s a p =
      lifted (Linearized.velocity Q w (localInput h hl hq y s p)) a p := by
  have g := unwind_sum h hl hq straight w u p (fun i x =>
    x * localInput h hl hq y s p i a) (fun _ => zero_mul _)
  rw [field,lifted,channel_sum]
  congr 1
  refine Eq.trans ?_ g.tsum_eq
  apply tsum_congr
  intro z
  by_cases b : unwound h hl hq w p z = 0
  · simp [contribution,b]
  rw [contribution,input_slot h hl hq u y s p (unwound_active h hl hq w b).1]

end Cells

end KSVacuum.Weak.Gaussian
