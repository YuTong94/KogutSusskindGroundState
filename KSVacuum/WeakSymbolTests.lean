import KSVacuum.WeakSymbolCoercive

/-!
# Uniform symbol estimates from the realized periodic stencil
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

/-- A periodic realization on every multiple of one clock size.
The reference length is allowed to depend on the lattice. -/
def Tests (d N M W : ℕ) [NeZero N] [NeZero M] (U : Index → I × ℤ → ℝ) : Prop :=
  ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q : ℕ, ∀ h : 0 < q, q₀ ∣ q →
    ∃ (T n m l : ℕ) (_ : NeZero T) (_ : NeZero n) (_ : NeZero m) (_ : NeZero l)
      (Q : Mesh d N M T n m l) (w : Window d) (e : Q.Residual ≃ Space I q),
        T = q * W ∧ Reads Q w e W h U

theorem realized_fiber [DecidableEq I] {a : ℝ} (p : g.Repeats N X) (r : f.Repeats M Y)
    (u : CompleteGrid g f c B β) (hc : 0 < c) (hB : 0 < B)
    (s : Assignment D γ C (8192*B)) (b : 0 < γ)
    (v : Stencil (@root N M W) U A R) (t : Tests d N M W U)
    (ha : 0 < a) (h : a ≤ 2 * Linearized.gapConstant d B) :
    Fiber (Weak.Gaussian.Cells.rate γ) (price γ C A R) a (max a (price γ C A R))
      (complexKernel (kernel D (@root N M W) U)) := by
  obtain ⟨q₀,h₀,t⟩ := t
  apply periodic_fiber (Weak.Gaussian.Cells.rate_pos b) (v.control s b) h₀ (kernel_symmetric s _ _) ha
  intro q hq e z
  obtain ⟨T,n,m,l,_,_,_,_,Q,w,E,f,g⟩ := t q hq e
  exact (mul_le_mul_of_nonneg_right h (show 0 ≤ z ⬝ᵥ z from
    sum_nonneg fun i _ => mul_self_nonneg (z i))).trans
    (test_coercive p r u hc hB s b v Q w E hq f g z)

/-- A single positive lower bound for an entire list of bounded pitches. -/
def floorBound (L : ℕ) (B : ℝ) :=
  (range (L+1)).inf' (nonempty_range_iff.mpr (Nat.succ_ne_zero L))
    (fun d => 2 * Linearized.gapConstant d B)

theorem floorBound_pos (L : ℕ) (b : 0 < B) : 0 < floorBound L B := by
  exact (lt_inf'_iff _).mpr fun d _ =>
    mul_pos (by norm_num) (Linearized.gapConstant_pos d b)

theorem floorBound_le {L : ℕ} (u : d ≤ L) (B : ℝ) :
    floorBound L B ≤ 2 * Linearized.gapConstant d B :=
  inf'_le (fun i => 2 * Linearized.gapConstant i B) (mem_range.mpr (Nat.lt_succ_of_le u))

end KSVacuum.CircleLog.Probe
