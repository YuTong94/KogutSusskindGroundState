import KSVacuum.CoverKernelRows

/-!
# Summing the second kernel index over the lifts of each periodic label
-/

noncomputable section
open Finset Real Matrix
open scoped Classical
namespace KSVacuum.Hessian.Cover

/-- A choice of one lift for each periodic label. -/
structure Period (X I : Type) where
  project : X → I
  lift : I → X
  section_eq : ∀ i, project (lift i) = i

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
namespace Period
variable [DecidableEq I] (q : Period X I)

def row (A : X → X → ℝ) (x : X) (j : I) :=
  ∑' y, if q.project y = j then A x y else 0

def matrix (A : X → X → ℝ) : Mat I := Matrix.of fun i j => q.row A (q.lift i) j

theorem matrix_apply (A : X → X → ℝ) (i j : I) :
    q.matrix A i j = q.row A (q.lift i) j := rfl

/-- Joint periodicity, expressed by simultaneous relabeling within every fiber. -/
def Joint (A : X → X → ℝ) :=
  ∀ x y, q.project x = q.project y → ∃ t : X ≃ X, ∀ z,
    q.project (t z) = q.project z ∧ A y (t z) = A x z

def Compatible (A : X → X → ℝ) :=
  ∀ x j, q.row A x j = q.matrix A (q.project x) j

variable {q}

theorem Joint.compatible (h : q.Joint A) : q.Compatible A := by
  intro x j
  obtain ⟨t,e⟩ := h x (q.lift (q.project x)) (q.section_eq _).symm
  rw [matrix_apply,row,row,← t.tsum_eq (fun z =>
    if q.project z = j then A (q.lift (q.project x)) z else 0)]
  exact tsum_congr fun z => by rw [(e z).1,(e z).2]

variable (q)

theorem masked (a : Rows G α C A) (x : X) (j : I) :
    Summable (fun y => if q.project y = j then A x y else 0) := by
  refine ((a.plain x).dominates ?_).1
  intro y
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

theorem row_product (a : Rows G α C A) (b : Rows G α D B) (x : X) (j : I) :
    q.row (comp A B) x j = ∑' y, A x y * q.row B y j := by
  let f (y z : X) := A x y * (if q.project z = j then B y z else 0)
  have t : Summable (Function.uncurry f) := by
    refine ((a.double b x).dominates ?_).1
    rintro ⟨y,z⟩
    change |f y z| ≤ |A x y| * |B y z|
    unfold f
    split
    · exact (abs_mul ..).le
    rw [mul_zero,abs_zero]
    positivity
  have l (z : X) :
      (if q.project z = j then comp A B x z else 0) = ∑' y, f y z := by
    by_cases e : q.project z = j <;> simp [comp,f,e]
  have r (y : X) : A x y * q.row B y j = ∑' z, f y z := by
    rw [row,← tsum_mul_left]
  rw [row]
  exact (tsum_congr l).trans (t.tsum_comm.trans (tsum_congr r).symm)

variable [Fintype I]

theorem action (a : Rows G α C A) (x : X) (v : I → ℝ) :
    (∑ j, q.row A x j * v j) = ∑' y, A x y * v (q.project y) := by
  simp only [row,← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun j _ => (q.masked a x j).mul_right (v j))]
  refine tsum_congr fun y => ?_
  simp [ite_mul]

theorem read_periodic (a : Rows G α C A) (v : I → ℝ) (i : I) :
    (q.matrix A *ᵥ v) i = ∑' y, A (q.lift i) y * v (q.project y) :=
  q.action a _ _

theorem product (a : Rows G α C A) (b : Rows G α D B) (l : q.Compatible B) :
    q.matrix (comp A B) = q.matrix A * q.matrix B := by
  ext i j
  rw [matrix_apply,q.row_product a b,Matrix.mul_apply]
  exact (tsum_congr (fun y => congrArg (A (q.lift i) y * ·) (l y j))).trans
    (q.action a (q.lift i) (fun k => q.matrix B k j)).symm

variable {q}

theorem Compatible.product (a : Rows G α C A) (b : Rows G α D B)
    (h : q.Compatible A) (l : q.Compatible B) : q.Compatible (comp A B) := by
  intro x j
  rw [q.product a b l,Matrix.mul_apply,q.row_product a b]
  simp only [← h x]
  exact (tsum_congr (fun y => congrArg (A x y * ·) (l y j))).trans
    (q.action a x (fun k => q.matrix B k j)).symm

end Period

end KSVacuum.Hessian.Cover
