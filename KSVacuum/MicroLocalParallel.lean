import KSVacuum.MicroLocalInject
import KSVacuum.MicroLocalIteration
import KSVacuum.MicroLocalAlgebra

/-!
# Localized analytic estimates on a torus and one of its periodic covers
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}
variable {n m l : ℕ} [NeZero n] [NeZero m] {h : ParentTiling n m l N M T}
open Locality Finset
variable {x : Input n m} {a : SpatialSite N M} {j : ℕ} {k z p q C D : ℝ}
  {f g : Source n m} {F G : Source N M}

structure Parallel (h : ParentTiling n m l N M T) (j : ℕ) (r k p : ℝ)
    (a : SpatialSite N M) (C : ℝ) (f : Source n m) (F : Source N M) : Prop where
  base : Tame r k p (downSite h a) C f
  cover : Tame r k p a C F
  change : ∀ ⦃x⦄, Box r k x → ‖f x - F (repeatInput h x)‖ ≤ C*p^j

variable (b : Parallel h j r k p a C f F) (d : Parallel h j r k p a D g G)
include b

theorem Parallel.enlarge (w : C ≤ D) (u : 0 ≤ p) : Parallel h j r k p a D f F :=
  ⟨b.base.enlarge w u,b.cover.enlarge w u,
    fun _ v => (b.change v).trans (mul_le_mul_of_nonneg_right w (pow_nonneg u _))⟩

theorem Parallel.restrict (s : Small r) (w : z ≤ k) : Parallel h j r z p a C f F :=
  ⟨b.base.restrict s w,b.cover.restrict s w,fun _ v => b.change (v.mono s w)⟩

theorem Parallel.half : Parallel h j r k p a C (fun x => f x/2) (fun x => F x/2) := by
  refine ⟨b.base.half,b.cover.half,?_⟩
  intro x u
  rw [← sub_div,norm_div,Complex.norm_ofNat]
  linarith only [b.change u,norm_nonneg (f x-F (repeatInput h x))]

include d

theorem Parallel.add : Parallel h j r k p a (C+D) (fun x => f x+g x) (fun x => F x+G x) := by
  refine ⟨b.base.add d.base,b.cover.add d.cover,?_⟩
  intro x v
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le ..).trans (add_le_add (b.change v) (d.change v))

theorem Parallel.sub : Parallel h j r k p a (C+D) (fun x => f x-g x) (fun x => F x-G x) := by
  refine ⟨b.base.sub d.base,b.cover.sub d.cover,?_⟩
  intro x v
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le ..).trans (add_le_add (b.change v) (d.change v))

theorem Parallel.mul : Parallel h j r k p a (2*C*D) (fun x => f x*g x) (fun x => F x*G x) := by
  refine ⟨b.base.mul d.base,b.cover.mul d.cover,?_⟩
  intro x v
  let y := repeatInput h x
  rw [show f x*g x - F y*G y = (f x-F y)*g x + F y*(g x-G y) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul (b.change v) (d.base.size v) (norm_nonneg _)
    ((norm_nonneg _).trans (b.change v))) (mul_le_mul (b.cover.size (repeat_box h v))
      (d.change v) (norm_nonneg _) b.base.nonneg)).trans_eq (by ring)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
