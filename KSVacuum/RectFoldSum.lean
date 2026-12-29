import KSVacuum.RectFoldWindow

/-!
# From local nonlinear plaquette control to a volume-independent square-sum inequality
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Folding

variable {k n m l r t R N M T : ℕ}
variable {x y z : Vert N M T} (i : Fin 3)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)
variable (U : Edge N M T → GroupQ) (j : Fin 3) {a b : ℤ} {δ : ℝ}
variable [NeZero N] [NeZero M] [NeZero T]

def squares (x : Vert N M T) := ∑ i : Fin 3, ∑ j : Fin 3, face U x i j ^ 2

omit [NeZero N] [NeZero M] [NeZero T] in
theorem squares_nonneg (x : Vert N M T) : 0 ≤ squares U x := by
  unfold squares
  positivity

omit [NeZero N] [NeZero M] [NeZero T] in
theorem local_sqrt (x : Vert N M T) (r : ℕ) :
    LocalBound U x r (Real.sqrt (windowSum (squares U) r x)) := by
  intro y a i j
  have q (u : Fin 3) : 0 ≤ ∑ v : Fin 3, face U y u v ^ 2 := by positivity
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (window_member (squares_nonneg U) a)
  refine le_trans ?_ (Finset.single_le_sum (f := fun u => ∑ v, face U y u v ^ 2)
    (fun u _ => q u) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun v => face U y i v ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)

variable [NeZero n] [NeZero m] [NeZero l]

theorem defect_sq (e : Edge N M T) :
    defect P U e ^ 2 ≤ (gaugeCost k)^2 * windowSum (squares U) (radius k) e.1 := by
  have h := local_control P U e (local_sqrt _ _ _) (Real.sqrt_nonneg _)
  have b := pow_le_pow_left₀ (show 0 ≤ defect P U e from dist_nonneg) h 2
  have g : 0 ≤ windowSum (squares U) (radius k) e.1 :=
    (squares_nonneg U e.1).trans (window_member (squares_nonneg U) (.refl _))
  rwa [mul_pow,Real.sq_sqrt g] at b

def energyCost (k : ℕ) := 3 * (gaugeCost k)^2 * (2*(radius k:ℝ)+1)^3

theorem energyCost_pos (k : ℕ) : 0 < energyCost k := by
  have := gaugeCost_pos k
  unfold energyCost
  positivity

theorem defect_sum : ∑ e, defect P U e ^ 2 ≤ energyCost k * ∑ x, squares U x := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun e _ => defect_sq P U e)).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,
    window_total,energyCost]
  push_cast
  ring

end KSVacuum.Haar.Forest.Rect.Folding
