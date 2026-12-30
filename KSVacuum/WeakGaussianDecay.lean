import KSVacuum.WeakGaussianStencil

/-!
# From the joint localization of cell entries to separated time decay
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

def rate (γ : ℝ) := γ/4
def factor (γ C R : ℝ) := 2*|C| * exp (rate γ*(2*R))
def price (γ C A R : ℝ) := factor γ C R * (A*A*(shell (rate γ)*shell (rate γ)))

theorem rate_pos (p : 0 < γ) : 0 < rate γ := by unfold rate; positivity

theorem response_bound (s : Assignment D γ C W) (v : L) (p q : Index) :
    exp (γ*max (rootDist 0 p) (rootDist 0 q)) * |response D roots (p,q) v| ≤ |C| := by
  have z := s.weight (roots v)
  have e := (z.1.le_tsum (link roots p v,link roots q v)
    (fun _ _ => by unfold weightedEntries; positivity)).trans z.2
  simp only [weightedEntries,root_link] at e
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (exp_pos _).le).trans
    (e.trans (le_abs_self _))

theorem split_decay (p : 0 < γ) {b d m x : ℝ} (t : m ≤ 2*R+b+d)
    (w : exp (γ*max b d)*|x| ≤ |C|) :
    exp (rate γ*m) * |2*x| ≤
      factor γ C R * (exp (-rate γ*b) * exp (-rate γ*d)) := by
  have a : rate γ*m-γ*max b d ≤ rate γ*(2*R)+(-rate γ*b + -rate γ*d) := by
    have e : m-4*max b d ≤ 2*R-b-d := by linarith [le_max_left b d,le_max_right b d]
    unfold rate
    linarith only [mul_le_mul_of_nonneg_left e p.le]
  calc
    _ = 2*(exp (γ*max b d)*|x|)*exp (rate γ*m-γ*max b d) := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),exp_sub]
      have b₀ := (exp_pos (γ*max b d)).ne'
      field_simp
    _ ≤ 2*|C| * exp (rate γ*(2*R)+(-rate γ*b + -rate γ*d)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left w zero_le_two) (exp_le_exp.mpr a)
        (exp_pos _).le (by positivity)
    _ = _ := by rw [factor,Real.exp_add,Real.exp_add,mul_assoc (2*|C|)]

end Cells

end KSVacuum.Weak.Gaussian
