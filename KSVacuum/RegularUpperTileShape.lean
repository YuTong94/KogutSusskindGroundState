import KSVacuum.RegularUpperTileInitial
import KSVacuum.CoverKernelRectWidth

/-!
# All admissible first words and their physical support widths
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

open RunPlan (spacing)

/-- At positive depth the two spatial knot sequences are arbitrary
admissible words, while the first time knots are straight. -/
inductive Shape (m n : ℕ) : ℕ → ∀ {A B C : ℕ}, Program A B C 7 7 7 → Prop
  | zero : Shape m n 0 (Program.identity 7 7 7)
  | next {j A B C : ℕ} (hm : 0 < m) (hn : 0 < n)
      (x : Cuts n A (wide m j)) (y : Cuts n B (wide m j))
      (h : C+1 = (wide m j + 1)*n) :
      Shape m n (j+1) (Program.initial hm hn ⟨x,y,Cuts.straight h⟩)

def FitsAt (w : ℕ) (z d : ℝ) := 8*z ≤ ((w:ℝ)+1)*d ∧ ((w:ℝ)+1)*d ≤ 16*z

variable {z : ℝ} {i j : ℕ}

theorem Cuts.fits (P : Cuts n A (wide m j)) (hm : 0 < m) (hn : 100 ≤ n) (p : 0 < z) :
    FitsAt A (spacing m n z (j+1)) z := by
  have u := (P.size hn).1
  rw [wide_eq hm] at u
  have d : 8*(m:ℝ)^j*n ≤ A+1 := by exact_mod_cast u
  refine ⟨?_,P.width hm hn p⟩
  rw [spacing,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right d p.le

theorem Shape.fits {P : Program A B C 7 7 7} (h : Shape m n i P) (hn : 100 ≤ n) (p : 0 < z) :
    FitsAt A (spacing m n z i) z ∧ FitsAt B (spacing m n z i) z ∧
      FitsAt C (spacing m n z i) z := by
  cases h with
  | zero =>
    have g : FitsAt 7 z z := by unfold FitsAt; norm_num;linarith
    exact ⟨g,g,g⟩
  | next hm _ x y e => exact ⟨x.fits hm hn p,y.fits hm hn p,(Cuts.straight e).fits hm hn p⟩

theorem FitsAt.smaller {x y : ℝ} (p : 0 < z) (q : 0 < x) (h : 65*x ≤ y)
    (a₀ : FitsAt a x z) (b₀ : FitsAt b y z) : a ≤ b := by
  have u : (a:ℝ)+1 ≤ (b:ℝ)+1 := by
    apply le_of_mul_le_mul_right _ p
    linarith only [a₀.2,b₀.1,h,q]
  exact_mod_cast le_of_add_le_add_right u

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
