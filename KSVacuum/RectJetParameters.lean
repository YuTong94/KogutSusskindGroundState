import KSVacuum.RectJetBackground

/-!
# All coefficient derivatives of the implicit star system on actual parent families
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Atlas
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {k n m l r N M T : ℕ} {C D K : ℝ}
    {U : E → Edge N M T → GroupQ} (h : ∀ e, AtLink r u (fun t => U t e) D)
    (x : Vert N M T) (i : Fin 3) (a b d : ℤ)
    (P : Mesh k N M T n m l) (v : Vert n m l) (p : Port)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open StarBlock Atlas.ArrayChart
variable {B : E → Edge n m l → GroupQ} (hb : ∀ e, AtLink r u (fun t => B t e) D)
    {y : E → P.Residual → Color} (hy : ∀ e, AtLink r u (fun t => rotate (y t e)) D)
    (s : P.Star) (j : Fin 6) (q : Sample k) (w : Mesh.Window k)

def tailRate (k : ℕ) (D : ℝ) := (5*k+1) * freeRate k D

def parameterRate (k : ℕ) (D : ℝ) := fixedRate k * D + tailRate k D + D

theorem parameter_nonneg (k : ℕ) (b : 0 ≤ D) : 0 ≤ parameterRate k D := by
  have := fixedRate_pos k
  have := freeRate_nonneg k b
  unfold parameterRate tailRate
  positivity

include hb hy

theorem tail_rate :
    AtLink r u (fun t => P.tail s j q (put (P.origin (B t)) (y t))) (tailRate k D) :=
  word_local (background_rate P hb hy) _ _ P s.val (ports j) (shift_support _) (shift_support _)

theorem parameters_rate :
    At r u (fun t => P.parameters s (B t) (y t)) 1 (parameterRate k D) := by
  have v := parameter_nonneg k (hb (0,0)).scale
  refine assemble zero_le_one v fun j => assemble zero_le_one v fun q => ?_
  exact ((pivot_rate P hb (s,ports (StarBlock.input j q))).mul
    (tail_rate P hb hy s j q)).mul (outgoing_local hb s.val (ports j)).inv

end KSVacuum.Haar.Forest.Rect.Jets
