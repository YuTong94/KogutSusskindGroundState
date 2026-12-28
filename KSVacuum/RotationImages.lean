import KSVacuum.RotationFrames

/-!
# Color matrix of a periodized scalar row on a time circle
-/

noncomputable section
open Finset Matrix
namespace KSVacuum.CircleLog
open Uneven.Slab _root_.Unitary
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {T : ℕ} {α M a b r : ℝ}

variable {O : Rotation J} {U : unitary (Square J)} {θ : J → ℝ} {z : ℤ → ℝ}

def portion (T : ℕ) (O : Rotation J) (z : ℤ → ℝ) (d : ℤ) (i j : J) (m : ℤ) :=
  if (T:ℤ) ∣ d+m then z m * (O^((d+m)/T)).val i j else 0

def colors (T : ℕ) (O : Rotation J) (z : ℤ → ℝ) (d : ℤ) : Matrix J J ℝ :=
  Matrix.of fun i j => ∑' m, portion T O z d i j m

theorem orthogonal (O : Rotation J) (i j : J) : |O.val i j| ≤ 1 := by
  have e := congrArg (fun A : Matrix J J ℝ => A i i) O.property.2
  simp only [Matrix.mul_apply,star_eq_conjTranspose,conjTranspose_apply,star_trivial,
    Matrix.one_apply_eq,← sq] at e
  have a := single_le_sum (f:=fun k => O.val i k ^ 2)
    (fun k _ => sq_nonneg (O.val i k)) (mem_univ j)
  exact le_of_sq_le_sq (by rw [sq_abs,one_pow]; exact a.trans_eq e) zero_le_one

theorem summable_portion (O : Rotation J) (ha : 0 ≤ α)
    (h : Summable (cost α fun j => (z j:ℂ))) (d : ℤ) (i j : J) :
    Summable (fun m => (portion T O z d i j m : ℂ)) := by
  apply h.of_norm_bounded
  intro m
  rw [Complex.norm_real,Real.norm_eq_abs,cost,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp_iff.mpr (by positivity)))
  unfold portion
  split
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (orthogonal _ _ _)
  simp

theorem wrap (ht : 0 < T) (s : ℝ) {n : ℤ} (e : (T:ℤ) ∣ n) :
    character (n/T) s = character n (s/T) := by
  obtain ⟨q,rfl⟩ := e
  rw [Int.mul_ediv_cancel_left _ (by omega : (T:ℤ) ≠ 0)]
  unfold character
  congr 1
  push_cast
  have : (T:ℝ) ≠ 0 := by positivity
  field_simp

def BasisOf (O : Rotation J) (U : unitary (Square J)) (θ : J → ℝ) : Prop :=
  ∀ m : ℤ, cx (O^m).val * U.val = U.val * modes θ m

theorem BasisOf.row (h : BasisOf O U θ) (ht : 0 < T) (d m : ℤ) (i j : J) :
    (∑ l, (portion T O z d i l m:ℂ) * U.val l j) =
      U.val i j * (if (T:ℤ) ∣ d+m then character (d+m) (θ j/T) * (z m:ℂ) else 0) := by
  by_cases q : (T:ℤ) ∣ d+m
  · have e := congrArg (fun A : Square J => A i j) (h ((d+m)/T))
    change (_ * U.val) i j = (U.val * modes θ ((d+m)/T)) i j at e
    rw [modes,Matrix.mul_diagonal,Matrix.mul_apply] at e
    simp only [cx_apply] at e
    simp only [portion,q,↓reduceIte,Complex.ofReal_mul,mul_assoc,← mul_sum,e,wrap ht _ q]
    ring
  simp [q,portion]

end KSVacuum.CircleLog
