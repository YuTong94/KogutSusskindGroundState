import KSVacuum.TensorDecay

/-!
# Exact composition with varying root and edge sets
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}
open scoped Classical
variable {A B H X Y Z : Type}

variable {U V W : Level}

namespace Transfer

def combine (T : Transfer U V) (S : Transfer V W) : Transfer U W where
  pitch := T.pitch*S.pitch
  parent := S.parent ∘ T.parent
  lift x a c := ∑ b, T.lift x a b * S.lift (T.parent x) b c

variable (T : Transfer U V) (S : Transfer V W)

theorem kernel_combine (x : U.roots) (u : Legs U.links k) (w : Legs W.links k) :
    kernel ((T.combine S).lift x) u w =
      ∑ v : Legs V.links k, kernel (T.lift x) u v * kernel (S.lift (T.parent x)) v w := by
  unfold kernel
  simp only [combine,← prod_mul_distrib]
  exact Fintype.prod_sum (fun i b => T.lift x (u i) b * S.lift (T.parent x) b (w i))

theorem nested (z : W.roots) (f : U.roots → V.roots → ℝ) :
    (∑ y ∈ S.children z, ∑ x ∈ T.children y, f x y) =
      ∑ x ∈ (T.combine S).children z, f x (T.parent x) := by
  have l : ∀ x ∈ (T.combine S).children z, T.parent x ∈ S.children z :=
    fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  rw [← sum_fiberwise_of_maps_to l]
  apply sum_congr rfl
  intro y hy
  have q : ((T.combine S).children z).filter (fun x => T.parent x = y) = T.children y := by
    ext x
    constructor
    · intro a
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2⟩
    intro a
    have b : T.parent x = y := (mem_filter.mp a).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (congrArg S.parent b).trans (mem_filter.mp hy).2⟩,b⟩
  rw [q]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem inner (F : Tensor U k) (w : Legs W.links k) (y : V.roots) :
    (∑ v : Legs V.links k, (∑ x ∈ T.children y, ∑ u, F x u * kernel (T.lift x) u v) *
      kernel (S.lift y) v w) =
    ∑ x ∈ T.children y, ∑ u, F x u * kernel ((T.combine S).lift x) u w := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [kernel_combine,(mem_filter.mp hx).2,mul_sum]
  exact sum_congr rfl fun v _ => mul_assoc _ _ _

theorem composition (j k : ℕ) :
    (S.diag j k).comp (T.diag j k) = (T.combine S).diag j k := by
  apply LinearMap.ext
  intro F
  funext z w
  change S.eval j (T.eval j F) z w = (T.combine S).eval j F z w
  unfold eval
  simp only [mul_assoc,← mul_sum,inner T S F w]
  rw [nested T S z (fun x _ => ∑ u, F x u * kernel ((T.combine S).lift x) u w)]
  simp only [combine,mul_pow]
  ring

end Transfer
end KSVacuum.Local
