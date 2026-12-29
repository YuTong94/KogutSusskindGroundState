import KSVacuum.RegularUpperHaar
import KSVacuum.RegularUpperInside

/-!
# Product Haar mass of the square-root link ball with the exact link count
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas MeasureTheory.Measure
open scoped ENNReal

variable {b d : ℝ}

def ballPrice (d : ℝ) := |log (ballFactor d)| + 3/2

theorem ballPrice_pos (d : ℝ) : 0 < ballPrice d := by unfold ballPrice; positivity

theorem linkVolume (w : LinkBox d) (z : 0 < b) (x : √b ≤ 3*d) (u : 1 ≤ log (2/b)) :
    exp (-(ballPrice d)*log (2/b)) ≤ probability.real (closedBall (1 : GroupQ) (√b)) := by
  refine le_trans ?_ (haar_chord_ball w (sqrt_pos.mpr z) x)
  have h := ballFactor_pos w
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_mul h.ne'
    (by positivity),log_pow,log_sqrt z.le,ballPrice]
  have t : -log (2/b) ≤ log b := by
    rw [log_div (by norm_num) z.ne']
    linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have a := le_mul_of_one_le_right (abs_nonneg (log (ballFactor d))) u
  push_cast
  linarith only [a,t,neg_le_abs (log (ballFactor d))]

theorem linkBall_volume (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] (r : ℝ) :
    (product probability (Edge N M T)).real (linkBall N M T r) =
      probability.real (closedBall (1 : GroupQ) r) ^ Fintype.card (Edge N M T) := by
  have e : linkBall N M T r =
      Set.univ.pi (fun _ : Edge N M T => closedBall (1 : GroupQ) r) := by
    ext V
    simp [linkBall,mem_closedBall]
  simp only [e,product,Measure.real,Measure.pi_pi,Finset.prod_const,Finset.card_univ,
    ENNReal.toReal_pow]

theorem linkBall_lower (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T]
    (w : LinkBox d) (z : 0 < b) (x : √b ≤ 3*d) (u : 1 ≤ log (2/b)) :
    exp (-(3 * ballPrice d)*Fintype.card (Vert N M T)*log (2/b)) ≤
      (product probability (Edge N M T)).real (linkBall N M T (√b)) := by
  rw [linkBall_volume]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le (linkVolume w z x u) _)
  rw [← exp_natCast_mul,exp_le_exp,show Fintype.card (Edge N M T) =
    Fintype.card (Vert N M T) * 3 by rw [Fintype.card_prod,Fintype.card_fin]]
  push_cast
  exact le_of_eq (by ring)

end KSVacuum.Haar.Forest.Rect.Mesh
