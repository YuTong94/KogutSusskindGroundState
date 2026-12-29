import KSVacuum.CoverKernelRectBand
import KSVacuum.CoverKernelRectReflected
import KSVacuum.RegularUpperTileUniform

/-!
# Microscopic extent of the tiles and the common spacing gap
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace MicroSlice.Tile.Local

open RunPlan
variable {n m j i A C : ℕ} {a c : ℝ}

theorem Cuts.size {w : ℕ} (P : Cuts n A w) (h : 100 ≤ n) :
    (w+1)*n ≤ A+1 ∧ A+1 ≤ (w+1)*(n+1) := by
  have t := (P.reflectedWord h).distance 0 (w+1)
  have u : (P.reflectedWord h).p 0 = 0 := by
    change P.mirrored 0 = 0
    simpa only [zero_mul,zero_add,P.side_zero] using P.mirrored_closed 0 0 le_rfl (by omega)
  have v : (P.reflectedWord h).p (0+↑(w+1:ℕ)) = (A:ℤ)+1 := by
    change P.mirrored _ = _
    simpa only [zero_mul,zero_add,P.side_end,Nat.cast_add,Nat.cast_one] using
      P.mirrored_closed 0 ((w:ℤ)+1) (by omega) le_rfl
  rw [v,u,sub_zero] at t
  constructor <;> rw [mul_comm]
  · exact_mod_cast t.1
  exact_mod_cast t.2

theorem Cuts.width (P : Cuts n A (wide m j)) (hm : 0 < m) (hn : 100 ≤ n) (p : 0 < a) :
    ((A:ℝ)+1)*a ≤ 16*spacing m n a (j+1) := by
  have t := (P.size hn).2
  rw [wide_eq hm] at t
  have v := t.trans (Nat.mul_le_mul_left _ (show n+1 ≤ 2*n by omega))
  have w : (A:ℝ)+1 ≤ 8*(m:ℝ)^j*(2*n) := by exact_mod_cast v
  rw [spacing]
  exact (mul_le_mul_of_nonneg_right w p.le).trans_eq (by ring)

theorem clock_width (h : C+1 = 8*m^j*n) (p : 0 < a) (q : c ≤ 1) :
    ((C:ℝ)+1)*(c*a) ≤ 16*spacing m n a (j+1) := by
  have e : (C:ℝ)+1 = 8*(m:ℝ)^j*n := by exact_mod_cast h
  rw [e,spacing]
  have f := mul_le_of_le_one_right p.le q
  linarith only [mul_le_mul_of_nonneg_left f (show 0 ≤ 8*(m:ℝ)^j*n by positivity),
    show 0 ≤ 8*(m:ℝ)^j*n*a by positivity]

theorem spacing_positive (hm : 0 < m) (hn : 0 < n) (p : 0 < a) (j : ℕ) :
    0 < spacing m n a j := by
  cases j with
  | zero => exact p
  | succ j => rw [spacing]; positivity

theorem spacing_gap (hm : 100 ≤ m) (hn : m ≤ n) (p : 0 < a) (h : i < j) :
    65*spacing m n a i ≤ spacing m n a j := by
  have q (i : ℕ) : 0 < spacing m n a i := spacing_positive (by omega) (by omega) p _
  have b (i : ℕ) : 65*spacing m n a i ≤ spacing m n a (i+1) := by
    cases i with
    | zero =>
      rw [spacing,spacing,pow_zero,one_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 65 ≤ n by omega)) p.le
    | succ i =>
      have e : (65:ℝ) ≤ m := by exact_mod_cast (show 65 ≤ m by omega)
      refine (mul_le_mul_of_nonneg_right e (q (i+1)).le).trans_eq ?_
      rw [spacing,spacing,pow_succ]
      ring
  have u : Monotone (spacing m n a) := monotone_nat_of_le_succ fun i =>
    (le_mul_of_one_le_left (q i).le (by norm_num : (1:ℝ) ≤ 65)).trans (b i)
  exact (b i).trans (u h)

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
