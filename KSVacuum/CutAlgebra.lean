import KSVacuum.CutLimit

/-!
# Coefficients of the finite double commutator
-/

noncomputable section
open Filter Topology Real
namespace KSVacuum.Insertion

open Matrix TracePower
open scoped Matrix.Norms.Operator

def sandSum (D : Entries) (v : ℕ → ℝ) (n : ℕ) : Entries := fun i j =>
  ∑ k ∈ Finset.range n, v k * (D i k * D k j)

def square (D : Entries) := sandSum D (fun _ => 1)

def bracket (E : ℕ → ℝ) (B H : Entries) : Entries :=
  fun i j => (E i + E j)/2 * B i j - H i j

def edge (D : Entries) (E : ℕ → ℝ) (n : ℕ) :=
  bracket E (square D n) (sandSum D E n)

variable (D : Entries) (E : ℕ → ℝ) (n : ℕ)

theorem square_cut : compress n (square D n) = compress n D ^ 2 := by
  ext i j
  rw [sq,Matrix.mul_apply]
  simp only [compress,of_apply,square,sandSum,one_mul,← Fin.sum_univ_eq_sum_range]

theorem sandwich :
    compress n D * generator E n * compress n D =
      (-1/2:ℝ) • compress n (sandSum D E n) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [generator,mul_diagonal,compress,of_apply,sandSum,← Fin.sum_univ_eq_sum_range,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem bracket_cut :
    compress n (edge D E n) = doubleCommutator (generator E n) (compress n D) := by
  let A := generator E n
  let B := compress n D
  have c : doubleCommutator A B = (B*A*B - B^2*A) + (B*A*B - A*B^2) := by
    unfold doubleCommutator
    noncomm_ring
  dsimp only [A,B] at c
  rw [c,sandwich,← square_cut]
  ext i j
  simp only [generator,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    mul_diagonal,diagonal_mul,smul_eq_mul,compress,of_apply,edge,bracket]
  ring

def cutoffs (hs : ∀ i j, D i j = D j i) (hn : D 0 0 ≠ 0) : HeatCutoffs where
  size n := n+1
  A n := generator E (n+1)
  D n := compress (n+1) D
  symmetricA _ := isHermitian_diagonal _
  symmetricD _ := by ext i j; exact hs _ _
  nonzero n h := hn (congrFun (congrFun h (0 : Fin (n+1))) 0)

end KSVacuum.Insertion
