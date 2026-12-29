import KSVacuum.MicroLocalSplice

/-!
# Control with approximate agreement on the inner neighborhood
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {f g : Source N M} {a : SpatialSite N M} {D p : ℝ}
variable {n : ℕ}

theorem Tame.nearby (d : Tame r l q a C f) (s : Small r) (u : k < l)
    (b : Box r k x) (c : Box r k y) (p : CloseOn a n D x y) :
    ‖f x-f y‖ ≤ C*q^n + 2*C / margin r k l * D := by
  have h := b.splice_mem c a n
  refine (norm_sub_le_norm_sub_add_norm_sub (f x) (f (splice a n x y)) (f y)).trans ?_
  exact add_le_add ((d.restrict s u.le).osc b h (splice_agree ..))
    ((d.lipschitz s u h c).trans (mul_le_mul_of_nonneg_left p.norm_splice
      (div_nonneg (by linarith [d.nonneg]) (margin_pos s u).le)))

omit [NeZero N] [NeZero M] in
theorem CloseOn.line {v w : Input N M} (d : CloseOn a n D x y) (t : CloseOn a n C v w)
    {z : ℂ} {L : ℝ} (h : ‖z‖ ≤ L) : CloseOn a n (D+L*C) (x+z • v) (y+z • w) := by
  have b {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (j k l m : E)
      (p : ‖j-l‖ ≤ D) (u : ‖k-m‖ ≤ C) :
      ‖(j+z • k) - (l+z • m)‖ ≤ D + L*C := by
    rw [add_sub_add_comm,← smul_sub]
    refine (norm_add_le ..).trans (add_le_add p ?_)
    rw [norm_smul]
    exact mul_le_mul h u (norm_nonneg _) ((norm_nonneg _).trans h)
  exact ⟨add_nonneg d.nonneg (mul_nonneg ((norm_nonneg _).trans h) t.nonneg),
    fun e he => b _ _ _ _ (d.left e he) (t.left e he),
    fun e he => b _ _ _ _ (d.right e he) (t.right e he),
    fun e he => b _ _ _ _ (d.face e he) (t.face e he)⟩

end KSVacuum.Physical.MicroEuler.Locality
