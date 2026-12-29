import KSVacuum.MicroLocalParallel

/-!
# Finite sums, constant families and vector fields lifted to the larger torus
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

theorem Parallel.sum {J : Type} {S : Finset J}
    {u : J → Source n m} {w : J → Source N M}
    (d : ∀ i ∈ S, Parallel h j r k p a C (u i) (w i)) (t : 0 ≤ C) :
    Parallel h j r k p a (S.card*C) (fun x => ∑ i ∈ S, u i x) (fun x => ∑ i ∈ S, w i x) := by
  refine ⟨Tame.sum (fun i hi => (d i hi).base) t,Tame.sum (fun i hi => (d i hi).cover) t,?_⟩
  intro x v
  rw [← sum_sub_distrib,mul_assoc]
  exact (norm_sum_le ..).trans ((sum_le_card_nsmul _ _ (C*p^j)
    (fun i hi => (d i hi).change v)).trans_eq (nsmul_eq_mul ..))

theorem Parallel.three (u : 0 < p) :
    Parallel h j r k p a 3 (fun _ => 3) (fun _ => 3) := by
  refine ⟨Tame.three u,Tame.three u,?_⟩
  intro x _
  rw [sub_self,norm_zero]
  positivity

omit [NeZero n] [NeZero m] [NeZero N] [NeZero M] in
theorem repeat_line (h : ParentTiling n m l N M T) (x v : Input n m) (u : ℂ) :
    repeatInput h (x+u • v) = repeatInput h x + u • repeatInput h v := rfl

omit [NeZero N] [NeZero M] in
theorem lifted_basis (h : ParentTiling n m l N M T) (s : FitsWindow n m l (4*j))
    {e : SpatialEdge N M} (b : NearSite a j e.1) (x : Input n m) (i : Fin 3) :
    Locality.Agree a j (repeatInput h (basisC (downEdge h e) i x))
      (basisC e i (repeatInput h x)) := by
  refine ⟨fun _ _ => rfl,?_,fun _ _ => rfl⟩
  intro d hd
  by_cases z : d = e
  · subst d
    simp [repeatInput,basisC]
  have v : downEdge h d ≠ downEdge h e := fun g => z (down_injective h s hd b g)
  simp only [repeatInput,basisC,Function.comp_apply,ite_eq_right v,ite_eq_right z]

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
