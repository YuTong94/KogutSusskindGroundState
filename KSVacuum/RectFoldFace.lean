import KSVacuum.RectFoldPoint

/-!
# Forward, reversed and collapsed unit plaquettes under a fold
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Folding

variable {k n m l r t R N M T : ℕ}
variable {x y z : Vert N M T} (i : Fin 3)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)
variable (U : Edge N M T → GroupQ) (j : Fin 3) {a b : ℤ} {δ : ℝ}

def face (x : Vert N M T) (i j : Fin 3) :=
  dist (U (x,i) * U (x+step i,j)) (U (x,j) * U (x+step j,i))

def error (x : Vert N M T) (i j : Fin 3) (a b : ℤ) :=
  dist (walk U x i a * walk U (shiftAt x i a) j b)
    (walk U x j b * walk U (shiftAt x j b) i a)

theorem error_flip : error U x i j a b = error U x j i b a := dist_comm ..

theorem error_reverse : error U x i j (-a) b = error U (shiftAt x i (-a)) i j a b := by
  symm
  rw [error,swap_dist,← walk_back,shift_sum,neg_add_cancel,shift_zero,← walk_back,
    shift_swap _ j _ _ i,shift_sum,neg_add_cancel,shift_zero]
  rfl

theorem signed (u : a.natAbs ≤ 1) (q : 0 ≤ δ)
    (h : ∀ y, Near 1 x y → error U y i j 1 b ≤ δ) :
    error U x i j a b ≤ δ := by
  rcases show a = 0 ∨ a = 1 ∨ a = -1 by omega with rfl|rfl|rfl
  · simpa [error] using q
  · exact h _ (.refl x)
  rw [error_reverse]
  rw [shift_neg_one]
  exact h _ (near_sub _)

theorem signed_face (u : a.natAbs ≤ 1) (w : b.natAbs ≤ 1) (q : 0 ≤ δ)
    (h : ∀ y, Near 2 x y → face U y i j ≤ δ) :
    error U x i j a b ≤ δ := by
  apply signed i U j u q
  intro y p
  rw [error_flip]
  apply signed j U i w q
  intro z v
  rw [error_flip]
  simpa only [error,walk_one,shift_one,face] using h z (p.trans v)

end KSVacuum.Haar.Forest.Rect.Folding
