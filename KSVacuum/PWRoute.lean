import KSVacuum.PWProgram
import KSVacuum.TreeEmbedding

/-!
# A sequence of at most 4N(N²+1) substitutions realizes the residual words
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor
variable {N n m k : ℕ}
open scoped Classical
variable (u : Branch N → GroupQ) (v : Free N → GroupQ)

def traverse (i : Free N) (b : Bool) (l : List (Branch N)) :=
  l.map (fun a => Step.mk a i b)

theorem traverse_same (i : Free N) (b : Bool) (l : List (Branch N)) :
    follow u v (traverse i b l) i = shear b ((l.map u).prod) (v i) := by
  induction l with
  | nil => cases b <;> simp [traverse,follow,shear]
  | cons a l ih =>
    change follow u v (Step.mk a i b :: traverse i b l) i = _
    rw [follow,Step.update]
    simp only [Function.update_self,ih,List.map_cons,List.prod_cons]
    cases b <;> simp [shear,mul_assoc]

theorem traverse_other {i j : Free N} (h : i ≠ j) (b : Bool) (l : List (Branch N)) :
    follow u v (traverse j b l) i = v i := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change follow u v (Step.mk a j b :: traverse j b l) i = _
    rw [follow,Step.update,Function.update_of_ne h]
    exact ih

def visit (hn : 0 < N) (i : Free N) :=
  traverse i true (route hn i.val.1) ++ traverse i false (route hn (target hn i.val))

theorem visit_length (hn : 0 < N) (i : Free N) :
    (visit hn i).length ≤ 4*N := by
  simp only [visit,traverse,List.length_append,List.length_map]
  have := route_length hn i.val.1
  have := route_length hn (target hn i.val)
  omega

theorem visit_same (hn : 0 < N) (i : Free N) :
    follow u v (visit hn i) i =
      Haar.frame hn u i.val.1 * v i * (Haar.frame hn u (target hn i.val))⁻¹ := by
  rw [visit,follow_append,traverse_same,traverse_same,route_frame,route_frame]
  simp [shear,mul_assoc]

theorem visit_other (hn : 0 < N) {i j : Free N} (h : i ≠ j) :
    follow u v (visit hn j) i = v i := by
  rw [visit,follow_append,traverse_other _ _ h,traverse_other _ _ h]

theorem follow_not_mem (hn : 0 < N) {l : List (Free N)} {i : Free N} (h : i ∉ l) :
    follow u v (l.flatMap (visit hn)) i = v i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [List.flatMap_cons,follow_append,visit_other _ _ _ h.1,ih h.2]

theorem follow_mem (hn : 0 < N) {l : List (Free N)} (hl : l.Nodup) {i : Free N} (h : i ∈ l) :
    follow u v (l.flatMap (visit hn)) i =
      Haar.frame hn u i.val.1 * v i * (Haar.frame hn u (target hn i.val))⁻¹ := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    obtain ⟨hj,ht⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons,follow_append]
    by_cases e : i = j
    · subst i
      rw [visit_same,follow_not_mem _ _ _ hj]
    · rw [visit_other _ _ _ e]
      exact ih ht ((List.mem_cons.mp h).resolve_left e)

def plan (hn : 0 < N) := (univ : Finset (Free N)).toList.flatMap (visit hn)

theorem plan_length (hn : 0 < N) : (plan hn).length ≤ 4*N*(N^2+1) := by
  have k (l : List (Free N)) : (l.flatMap (visit hn)).length ≤ 4*N*l.length := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have := visit_length hn j
      omega
  simpa only [plan,length_toList,card_univ,free_count hn] using k univ.toList

theorem plan_eval (hn : 0 < N) (U : Config N) :
    follow (fun a => U a.val) (fun i => U i.val) (plan hn) = Haar.fix hn U := by
  funext i
  exact follow_mem _ _ hn (nodup_toList _) (mem_toList.mpr (mem_univ i))

theorem plan_width (hn : 0 < N) (n : ℕ) :
    width n (plan hn) 0 ≤ padding N n := by
  rw [width_eq,zero_add]
  apply (Nat.mul_le_mul_right _ (plan_length hn)).trans
  rw [padding,← mul_assoc,mul_comm (N^2+1)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

end KSVacuum.Physical.PW
