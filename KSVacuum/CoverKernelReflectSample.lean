import KSVacuum.CoverKernelReflectSplit
import KSVacuum.CoverKernelReflectDensity

/-!
# Factorization at the sampled planes through every intervening Haar frame
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {K : Layer N M → Layer N M → ℝ}
  (c : Continuous (uncurry K)) (q : ∀ X Y g, K (twist g X) (twist g Y) = K X Y)

def along (K : Layer N M → Layer N M → ℝ) (x : Sequence N M T) :=
  ∏ t, K (x t).1 (twist (x t).2 (x (t+1)).1)

def halves (K : Layer N M → Layer N M → ℝ) (z : Sequence N M T × Sequence N M T) :=
  ∏ t, K (z.1 t).1 (z.2 t).1 * K (z.2 t).1 (twist (z.1 t).2 (z.1 (t+1)).1)

omit [NeZero N] [NeZero M] in
theorem torus_shots (K : Layer N M → Layer N M → ℝ) (U : Edge N M T → GroupQ) :
    torus K U = along K (shots N M T U) := by
  simp_rw [torus,back_twist]
  rfl

omit [NeZero N] [NeZero M] in
include q in
theorem along_split (x : Sequence N M (T*2)) : along K x = halves K (splitTrace x) := by
  rw [along,interlace_prod,halves]
  refine prod_congr rfl fun t _ => ?_
  change K (x (evenTime t)).1 (twist (x (evenTime t)).2 (x (oddTime t)).1) *
    K (x (oddTime t)).1 (twist (x (oddTime t)).2 (x (oddTime t+1)).1) =
    K (x (evenTime t)).1 (twist (x (evenTime t)).2 (x (oddTime t)).1) *
    K (twist (x (evenTime t)).2 (x (oddTime t)).1)
      (twist ((x (evenTime t)).2*(x (oddTime t)).2) (x (evenTime (t+1))).1)
  rw [odd_next,twist_mul,q]

omit [NeZero N] [NeZero M] in
include c in
theorem halves_continuous :
    Continuous (halves (T := T) K) := by
  unfold halves
  apply continuous_finsetProd
  intro t _
  have b : Continuous (fun z : Sequence N M T × Sequence N M T =>
      ((z.2 t).1,twist (z.1 t).2 (z.1 (t+1)).1)) := by
    unfold twist
    fun_prop
  exact (c.comp (show Continuous (fun z : Sequence N M T × Sequence N M T =>
    ((z.1 t).1,(z.2 t).1)) by fun_prop)).mul (c.comp b)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
