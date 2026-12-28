import KSVacuum.TensorRows

/-!
# Rooted Taylor tensors, the radius norm and the diagonal substitution

The root and link types can change at every step, and neither the rows
nor the distances need be translation invariant.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}
open scoped Classical
variable {A B H X Y Z : Type}

structure Level where
  roots : Type
  links : Type
  [finiteRoots : Fintype roots]
  [finiteLinks : Fintype links]
  dist : roots → links → ℕ

attribute [instance] Level.finiteRoots Level.finiteLinks

abbrev Tensor (U : Level) (k : ℕ) := U.roots → Legs U.links k → ℝ

variable {U V W : Level}

def size (α : ℝ) (F : Tensor U k) (x : U.roots) :=
  ∑ u, weight α (U.dist x) u * |F x u|

def Bounded (α : ℝ) (F : Tensor U k) (b : ℝ) : Prop := ∀ x, size α F x ≤ b

theorem Bounded.mono {F : Tensor U k} {b c : ℝ} (h : Bounded α F b) (q : b ≤ c) :
    Bounded α F c := fun x => (h x).trans q

theorem Bounded.add {F G : Tensor U k} {b c : ℝ} (h : Bounded α F b) (l : Bounded α G c) :
    Bounded α (F+G) (b+c) := by
  intro x
  refine le_trans ?_ (add_le_add (h x) (l x))
  rw [size,size,size,← sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [← mul_add,Pi.add_apply,Pi.add_apply]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (weight_pos _ _ _).le

theorem Bounded.sum {I : Type} (s : Finset I) (F : I → Tensor U k) (b : I → ℝ)
    (h : ∀ i ∈ s, Bounded α (F i) (b i)) :
    Bounded α (∑ i ∈ s, F i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => intro x; simp [size]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun w hw => h w (mem_insert_of_mem hw))

structure Transfer (U V : Level) where
  pitch : ℝ
  parent : U.roots → V.roots
  lift : U.roots → U.links → V.links → ℝ

namespace Transfer

variable (T : Transfer U V)

def children (y : V.roots) := univ.filter (fun x => T.parent x = y)

def eval (j : ℕ) (F : Tensor U k) (y : V.roots) (v : Legs V.links k) :=
  (T.pitch / T.pitch^j) * ∑ x ∈ T.children y, ∑ u, F x u * kernel (T.lift x) u v

def diag (j k : ℕ) : Tensor U k →ₗ[ℝ] Tensor V k where
  toFun := T.eval j
  map_add' F G := by
    funext y v
    simp [eval,add_mul,sum_add_distrib,mul_add]
  map_smul' r F := by
    funext y v
    simp only [eval,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,
      ← mul_sum]
    ring

structure Control (C α : ℝ) : Prop where
  large : 2 ≤ T.pitch
  count : ∀ y, ((T.children y).card:ℝ) ≤ C*T.pitch^3
  rows : ∀ x, Rows C α T.pitch (U.dist x) (V.dist (T.parent x)) (T.lift x)

end Transfer

end KSVacuum.Local
