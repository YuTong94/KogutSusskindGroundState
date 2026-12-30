import KSVacuum.WeakSymbolPeriods

/-!
# Coercivity on the paired-cell coordinates of an actual periodic grid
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

/-- The winding data pattern on an ordinary periodic repeat is precisely
the free variation on the repeated physical mesh. -/
def Reads (Q : Mesh d N M T n m l) (w : Window d) (e : Q.Residual ≃ Space I q)
    (W : ℕ) (h : 0 < q) (U : Index → I × ℤ → ℝ) : Prop :=
  ∀ z : Space I q × Fin 3 → ℝ, ∀ j : Fin q, ∀ a : Fin 3,
    field U (continuation h 1 z) j.val a =
      lifted (Linearized.velocity Q w (fun i b => z (e i,b))) a ∘
        Energy.offset ((j.val:ℤ)*W,0,0)

omit [NeZero W] in
theorem norm_read (Q : Mesh d N M T n m l) (e : Q.Residual ≃ Space I q)
    (z : Space I q × Fin 3 → ℝ) :
    Linearized.euclidean Q (fun i b => z (e i,b)) = z ⬝ᵥ z := by
  rw [Linearized.euclidean,dotProduct,Fintype.sum_prod_type]
  simp only [sq]
  exact e.sum_comp (fun i => ∑ b, z (i,b)*z (i,b))

theorem test_coercive (p : g.Repeats N X) (r : f.Repeats M Y)
    (u : CompleteGrid g f c B β) (hc : 0 < c) (hB : 0 < B)
    (s : Assignment D γ C (8192*B)) (b : 0 < γ)
    (v : Stencil (@root N M W) U A R)
    (Q : Mesh d N M T n m l) (w : Window d) (e : Q.Residual ≃ Space I q)
    (h : 0 < q) (t : T = q*W) (a : Reads Q w e W h U)
    (z : Space I q × Fin 3 → ℝ) :
    2 * Linearized.gapConstant d B * (z ⬝ᵥ z) ≤
      z ⬝ᵥ (spatial q 1 (kernel D (@root N M W) U) *ᵥ z) := by
  subst T
  let : NeZero q := ⟨h.ne'⟩
  have h₀ := leading_gap p r u hc Q w (fun i b => z (e i,b)) s hB
  rw [energy_chunks D p r u hc (l := W) (q := q),norm_read Q e z] at h₀
  rw [v.image s b h,mul_assoc]
  simp_rw [a z]
  exact mul_le_mul_of_nonneg_left h₀ (by norm_num)

end KSVacuum.CircleLog.Probe
