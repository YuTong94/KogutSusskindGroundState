import KSVacuum.LinkSubstitution

/-!
# Padding the cutoff to undo the tree change of variables
-/

noncomputable section
open Finset
namespace KSVacuum.Physical.Tensor
open Haar Test

variable {N n k : ℕ} (hn : 0 < N)

theorem transport_degree (a : Fin k → Edge N) (j : ℕ) :
    Degree (transport (fun i => project (a i)) j) j := by
  induction j with
  | zero => exact trivial_degree _
  | succ j ih =>
    rw [transport]
    split
    · exact ih.mul (edge_degree _)
    · exact ih.mono (by omega)

theorem transport_eval (a : Fin k → Edge N) (j : ℕ) (U : Config N) :
    transport (fun i => project (a i)) j U = transport (fun i => U (a i)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [transport]
    split
    · rw [mul_apply,ih]; rfl
    · exact ih

theorem frame_degree (v : Sites N) :
    Degree (Haar.frame hn (fun i => project i.val) v) (2*N) := by
  apply ((transport_degree (fun i => (bottom hn i).val) v.1).mul
    (transport_degree (fun i => (vertical v.1 i).val) v.2)).mono
  omega

theorem frame_eval (v : Sites N) (U : Config N) :
    Haar.frame hn (fun i => project i.val) v U = Haar.frame hn (fun i => U i.val) v := by
  unfold Haar.frame
  rw [mul_apply,transport_eval,transport_eval]

def residual (i : Free N) : PathMap N := Haar.fix hn project i

theorem residual_eval (i : Free N) (U : Config N) :
    residual hn i U = Haar.fix hn U i := by
  simp only [residual,Haar.fix,mul_apply,inv_apply,frame_eval]
  rfl

theorem residual_degree (i : Free N) : Degree (residual hn i) (4*N+1) :=
  (((frame_degree hn i.val.1).mul (edge_degree i.val)).mul
    (frame_degree hn (target hn i.val)).inv).mono (by omega)

def undoTree (a : Free N → Idx n) : Functions N :=
  ∏ i, substitute (residual hn i) (phi (a i))

theorem undo_eval (a : Free N → Idx n) (U : Config N) :
    undoTree hn a U = ∏ i, phi (a i) (Haar.fix hn U i) := by
  rw [undoTree,prod_apply]
  refine prod_congr rfl fun i _ => ?_
  exact congrArg (phi (a i)) (residual_eval hn i U)

def padding (N n : ℕ) := (N^2+1)*((4*N+1)*n)

theorem padded (a : Free N → Idx n) :
    undoTree hn a ∈ cut N (padding N n) := by
  have h := cut_product univ _ _ fun i => (residual_degree hn i).substitution (phi_mem (a i))
  simpa only [sum_const,card_univ,free_count hn,smul_eq_mul,padding,undoTree] using h

end KSVacuum.Physical.Tensor
