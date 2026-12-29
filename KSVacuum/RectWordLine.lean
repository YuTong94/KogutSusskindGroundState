import KSVacuum.RectForestGrid

/-!
# Signed noncommutative transport on finite three-dimensional tori
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {G : Type} [Group G] (U W : Edge N M T → G)
  (x : Vert N M T) (i : Fin 3) (a b d : ℤ)

def shiftAt (x : Vert N M T) (i : Fin 3) (d : ℤ) := x + d • step i

@[simp] theorem shift_zero : shiftAt x i 0 = x := by simp [shiftAt]

@[simp] theorem shift_one : shiftAt x i 1 = x + step i := by simp [shiftAt]

@[simp] theorem shift_neg_one : shiftAt x i (-1) = x - step i := by
  simp [shiftAt,sub_eq_add_neg]

theorem shift_sum : shiftAt (shiftAt x i a) i b = shiftAt x i (a+b) := by
  simp only [shiftAt,add_smul,add_assoc]

theorem shift_swap (j : Fin 3) :
    shiftAt (shiftAt x i a) j b = shiftAt (shiftAt x j b) i a := by
  unfold shiftAt
  rw [add_right_comm]

def segment (U : Edge N M T → G) (x : Vert N M T) (i : Fin 3) : ℕ → G
  | 0 => 1
  | n+1 => U (x,i) * segment U (x+step i) i n

def walk (U : Edge N M T → G) (x : Vert N M T) (i : Fin 3) : ℤ → G
  | .ofNat n => segment U x i n
  | .negSucc n => (segment U (shiftAt x i (.negSucc n)) i (n+1))⁻¹

@[simp] theorem walk_zero : walk U x i 0 = 1 := rfl

theorem walk_nat (n : ℕ) : walk U x i n = segment U x i n := rfl

theorem walk_negative (n : ℕ) :
    walk U x i (-(n:ℤ)) = (segment U (shiftAt x i (-(n:ℤ))) i n)⁻¹ := by
  cases n
  · simp [segment]
  rfl

theorem segment_tail (n : ℕ) :
    segment U x i (n+1) = segment U x i n * U (shiftAt x i n,i) := by
  induction n generalizing x with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment,ih,segment,mul_assoc,← shift_one x i,shift_sum,add_comm (1:ℤ),Nat.cast_succ]

theorem walk_succ : walk U x i (d+1) = walk U x i d * U (shiftAt x i d,i) := by
  cases d with
  | ofNat n => exact segment_tail U x i n
  | negSucc n =>
    change walk U x i (-((n+1:ℕ):ℤ)+1) = walk U x i (-((n+1:ℕ):ℤ)) *
      U (shiftAt x i (-((n+1:ℕ):ℤ)),i)
    rw [show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega,walk_negative,walk_negative,segment,
      mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,← shift_one,shift_sum]
    rw [show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega]

theorem walk_join :
    walk U x i a * walk U (shiftAt x i a) i b = walk U x i (a+b) := by
  induction b using Int.induction_on with
  | zero => simp
  | succ b ih => rw [walk_succ,← mul_assoc,ih,shift_sum,← add_assoc,← walk_succ]
  | pred b ih =>
    apply mul_right_cancel (b := U (shiftAt x i (a + (-↑b - 1)),i))
    rw [mul_assoc,← shift_sum,← walk_succ,sub_add_cancel,ih,shift_sum,← walk_succ,
      add_assoc,sub_add_cancel]

theorem walk_back : walk U (shiftAt x i a) i (-a) = (walk U x i a)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [walk_join,add_neg_cancel,walk_zero])

theorem walk_one : walk U x i 1 = U (x,i) := mul_one _

theorem walk_minus : walk U x i (-1) = (U (x-step i,i))⁻¹ := by
  rw [show (-1:ℤ) = -((1:ℕ):ℤ) by norm_num,walk_negative]
  simp [segment]

end KSVacuum.Haar.Forest.Rect
