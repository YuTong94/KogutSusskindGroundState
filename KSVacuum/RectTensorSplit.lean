import KSVacuum.RectTensorList

/-!
# Exact radius truncation and an exponentially small tail at half the rate
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open Energy (Lattice)
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
variable {g f : Uneven.AxisMap k} {c γ J K B δ : ℝ} {D : Responses g f c}
open Finset Real
variable {d L : ℕ} {α C : ℝ}
variable {V W : Edge N M T → GroupQ} (I : Slots d) {F : Coefficient d}
variable (hF : Controlled F α C) (p : 0 < α)
variable (cut : ℕ)

def nearPart (F : Coefficient d) (cut : ℕ) : Coefficient d :=
  fun v I => if reach v I < cut then F v I else 0

def farPart (F : Coefficient d) (cut : ℕ) : Coefficient d :=
  fun v I => if cut ≤ reach v I then F v I else 0

theorem weight_pos : 0 < weight α v I := Real.exp_pos _

include hF

theorem Controlled.near : Controlled (nearPart F cut) α C := by
  intro v
  have a (I : Slots d) : weight α v I * |nearPart F cut v I| ≤ weight α v I * |F v I| := by
    refine mul_le_mul_of_nonneg_left ?_ (weight_pos _ _).le
    unfold nearPart
    split
    · exact le_rfl
    rw [abs_zero]; exact abs_nonneg _
  have b := Summable.of_nonneg_of_le (fun i => mul_nonneg (weight_pos _ _).le (abs_nonneg _))
    a (hF v).1
  exact ⟨b,(b.tsum_le_tsum a (hF v).1).trans (hF v).2⟩

include p in
theorem Controlled.far : Controlled (farPart F cut) (α/2) (Real.exp (-(α/2)*cut) * C) := by
  intro v
  have a (I : Slots d) : weight (α/2) v I * |farPart F cut v I| ≤
      Real.exp (-(α/2)*cut) * (weight α v I * |F v I|) := by
    unfold weight farPart
    split
    next e =>
      rw [← mul_assoc,← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      linarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr e) p.le]
    rw [abs_zero,mul_zero]
    positivity
  have t := (hF v).1.mul_left (Real.exp (-(α/2)*cut))
  have b := Summable.of_nonneg_of_le (fun i => mul_nonneg (weight_pos _ _).le (abs_nonneg _)) a t
  refine ⟨b,(b.tsum_le_tsum a t).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hF v).2 (Real.exp_pos _).le

omit [NeZero N] [NeZero M] [NeZero T] in
include p in
theorem Controlled.split (V : Edge N M T → GroupQ) :
    evaluate F v V = evaluate (nearPart F cut) v V + evaluate (farPart F cut) v V := by
  rw [evaluate,evaluate,evaluate,← ((hF.near cut).absolute v p V).of_norm.tsum_add
    ((hF.far p cut).absolute v (half_pos p) V).of_norm]
  refine tsum_congr fun I => ?_
  rcases lt_or_ge (reach v I) cut with q | q
  · simp [contribution,nearPart,farPart,q,not_le.mpr q]
  simp [contribution,nearPart,farPart,q,not_lt.mpr q]

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
