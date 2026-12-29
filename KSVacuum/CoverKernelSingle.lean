import KSVacuum.CoverKernelEnclosure
import KSVacuum.CoverKernelLocalization
import KSVacuum.CoverKernelLattice

/-!
# A full-cover lower bound from the gap on a single sufficiently large torus
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets
open Cube.Matrix
variable {I : Type} {n m l r k : ℕ}
    {A : Lift I → Lift I → ℝ} {d : I → Grid.Sites n m l} {α c C : ℝ}

/-- Sufficient separation for the transfer of half the gap from one finite torus. -/
def Wide (α C c P : ℝ) (r : ℕ) : Prop :=
  0 < r ∧ 2*(2*(r:ℝ)) < P ∧
    exp (-α*(P-2*(2*(r:ℝ))))*C + penalty 64 (2*(r:ℝ)) α * C ≤ c/2

variable [Fintype I] [DecidableEq I]
variable (a : Rows (grid d) α C A) (p : 0 < α) (v : Invariant A) (u : ∀ x y, A x y = A y x)
    (h : Lower ((quotient I).matrix A) c) (s : Wide α C c (shortest n m l) r)
include a p v u h s

theorem single_lower (S : Finset (Lift I)) :
    Lower (restrict A S) (c/2) := by
  obtain ⟨m₀,f,t⟩ := enclosure (fun i : S => point d i)
  have q : (localGrid (grid d) S).Bound α C (restrict A S) := by
    have e : Matrix.transpose (restrict A S) = restrict A S := by
      ext i j
      exact u j i
    exact ⟨a.restrict_rows S,by rw [e]; exact a.restrict_rows S⟩
  have R : 0 < 2*(r:ℝ) := by have := s.1; positivity
  have l := pulled_lower (G:=localGrid (grid d) S) (p:=f) (Grid.torus_doubling (m₀+1) (m₀+1) (m₀+1) r) R
    (by norm_num) t p q (c:=c-exp (-α*((shortest n m l:ℝ)-2*(2*(r:ℝ))))*C) (by
      intro U d₀
      exact Period.small_region a (separated d) v.joint.compatible u (hermitian a v u) h s.2.1
        (f:=fun i : U => ((i:S):Lift I)) (fun _ _ e => Subtype.ext (Subtype.ext e)) d₀)
  intro x
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)) (l x)
  linarith only [s.2.2]

variable [NeZero n] [NeZero m] [NeZero l]

theorem single_coercive (code : I → Fin k) (e : Function.Injective (fun i => (d i,code i)))
    (g : 0 < c) : Coercive (grid d) α (c/2) C (k*8) 3 A := by
  refine ⟨p,half_pos g,by positivity,growth d code e,a,?_,single_lower a p v u h s⟩
  rw [show (fun x y => A y x) = A by funext x y; exact u y x]
  exact a

end Sheets

end KSVacuum.Hessian.Cover
