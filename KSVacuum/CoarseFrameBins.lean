import KSVacuum.RectTreeSupport

/-!
# Finite bins for the three spatial and temporal offsets in an integer box
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

open TreeChart

abbrev Offset := Fin 3 → ℤ
abbrev BoxCode (m : ℕ) := Fin 3 → Fin (2*m+1)

def location (D m : ℕ) (z : ℤ) := ((z : ℝ) + D)*m/D

variable {D m : ℕ} {z w : ℤ} {a b : Offset}

theorem location_range (h : 0 < D) (m : ℕ) (u : z.natAbs ≤ D) :
    0 ≤ location D m z ∧ location D m z ≤ 2*m := by
  have e : |(z:ℝ)| ≤ D := by
    have d : (z.natAbs:ℝ) ≤ D := by exact_mod_cast u
    rwa [Nat.cast_natAbs,Int.cast_abs] at d
  have j := abs_le.mp e
  have t : 0 ≤ (z:ℝ) + D := by linarith
  unfold location
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_right j.2 (Nat.cast_nonneg (α := ℝ) m)]

def boxLabel (h : 0 < D) (m : ℕ) (a : Offset) (u : InBox a D) : BoxCode m :=
  fun i => ⟨⌊location D m (a i)⌋₊,by
    have t := location_range h m (u i)
    exact Nat.lt_succ_of_le (by exact_mod_cast (Nat.floor_le t.1).trans t.2)⟩

theorem same_label (h : 0 < D) (u : InBox a D) (v : InBox b D)
    (g : boxLabel h m a u = boxLabel h m b v) (i : Fin 3) :
    ((a i - b i).natAbs:ℝ)*m ≤ D := by
  have e : ⌊location D m (a i)⌋₊ = ⌊location D m (b i)⌋₊ :=
    congrArg Fin.val (congrFun g i)
  have x := Nat.floor_le (location_range h m (u i)).1
  have y := Nat.floor_le (location_range h m (v i)).1
  have x' := Nat.lt_floor_add_one (location D m (a i))
  have y' := Nat.lt_floor_add_one (location D m (b i))
  rw [e] at x x'
  have t : |location D m (a i) - location D m (b i)| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [x,y'],by linarith only [x',y]⟩
  unfold location at t
  rw [← sub_div,← sub_mul,add_sub_add_right_eq_sub,abs_div,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D),div_le_iff₀ (by positivity),one_mul] at t
  rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
  exact t

end KSVacuum.Haar.Forest.Rect.CoarseFrame
