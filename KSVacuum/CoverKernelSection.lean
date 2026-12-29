import KSVacuum.CoverKernelLimit
import KSVacuum.HessianSites
import KSVacuum.HessianDifference

/-!
# Finite principal sections and the zero extension of each inverse
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Filter Topology
variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {F : ℕ → X → X → ℝ}
variable {c V a b : ℝ} {k : ℕ} {s : Finset X}

def restrict (A : X → X → ℝ) (s : Finset X) : Mat s :=
  Matrix.of fun i j => A i j

def extend (s : Finset X) (H : Mat s) (x y : X) :=
  if h : x ∈ s then if k : y ∈ s then H ⟨x,h⟩ ⟨y,k⟩ else 0 else 0

def localGrid (G : Grid X) (s : Finset X) := G.pull (fun i : s => (i:X))

theorem extend_at (H : Mat s) (i j : s) : extend s H i j = H i j := by
  simp [extend,i.property,j.property]

theorem extend_outside (H : Mat s) {x y : X} (h : y ∉ s) : extend s H x y = 0 := by
  simp [extend,h]

theorem restrict_identity (s : Finset X) : restrict unit s = 1 := by
  ext i j
  simp [restrict,unit,Matrix.one_apply,eq_comm]

theorem restrict_pencil (A : X → X → ℝ) (s : Finset X) (a b : ℝ) :
    restrict (affine A unit a b) s = pencil (restrict A s) a b := by
  unfold pencil
  rw [← restrict_identity s]
  rfl

theorem support_sum {f : X → ℝ} (v : ∀ x ∉ s, f x = 0) :
    ∑' x, f x = ∑ i : s, f i := by
  rw [tsum_eq_sum v]
  exact (sum_attach s f).symm

theorem extend_rows {H : Mat s} (h : (localGrid G s).Rows α C H)
    (p : 0 ≤ α) (b : 0 ≤ C) : Rows G α C (extend s H) := by
  refine ⟨p,b,fun x => ?_⟩
  have v (y : X) (hy : y ∉ s) : charged G α (extend s H) x y = 0 := by
    simp [charged,extend_outside H hy]
  refine ⟨fun y => mul_nonneg (exp_pos _).le (abs_nonneg _),
    (hasSum_sum_of_ne_finset_zero v).summable,?_⟩
  rw [support_sum v]
  by_cases e : x ∈ s
  · let i : s := ⟨x,e⟩
    change ∑ j : s, charged G α (extend s H) i j ≤ C
    simp only [charged,extend_at]
    exact h i
  simpa [charged,extend,e] using b

theorem Rows.restrict_rows (a : Rows G α C A) (s : Finset X) :
    (localGrid G s).Rows α C (restrict A s) := by
  intro i
  have v := a.total i
  have t := (v.summable.sum_le_tsum s (fun y _ => v.nonneg y)).trans v.bound
  rw [← sum_attach] at t
  exact t

theorem comp_extend (A : X → X → ℝ) (H : Mat s) (i j : s) :
    comp A (extend s H) i j = (restrict A s * H) i j := by
  have e (y : X) (hy : y ∉ s) : A i y * extend s H y j = 0 := by simp [extend,hy]
  rw [comp,support_sum e,Matrix.mul_apply]
  simp only [extend_at]
  rfl

theorem extend_comp (A : X → X → ℝ) (H : Mat s) (i j : s) :
    comp (extend s H) A i j = (H * restrict A s) i j := by
  have e (y : X) (hy : y ∉ s) : extend s H i y * A y j = 0 := by
    rw [extend_outside H hy,zero_mul]
  rw [comp,support_sum e,Matrix.mul_apply]
  simp only [extend_at]
  rfl

end KSVacuum.Hessian.Cover
