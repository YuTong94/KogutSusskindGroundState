import KSVacuum.CoverKernelSeriesGap

/-!
# Finite combinations of genuine cover actions and their repeated Hessians
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets
open Coordinates
variable {I : Type} [Fintype I] [DecidableEq I] {n m l k : ℕ}
    {α β C D c : ℝ} {G : Grid (Lift I)} {u : I → ℝ}
    {f g : (I → ℝ) → ℝ}


/-- The repeated function uses a separate scalar array on every copy. -/
abbrev Tower (I : Type) := ∀ r : ℕ, (Copies I (r+1) → ℝ) → ℝ

structure Realized {I : Type} [Fintype I] [DecidableEq I] (G : Grid (Lift I))
    (α C : ℝ) (u : I → ℝ) (f : (I → ℝ) → ℝ) (T : Tower I) : Prop where
  smooth : ContDiffAt ℝ 2 f u
  tiled : ∀ r, ContDiffAt ℝ 2 (T r) (fun i => u i.1)
  witness : ∃ K, Rows G α C K ∧ Invariant K ∧
    (quotient I).matrix K = Coordinates.matrix f u ∧
    ∀ r, (box I (r+1)).matrix K = Coordinates.matrix (T r) (fun i => u i.1)

variable {T S : Tower I}

omit [DecidableEq I] in
theorem linear_matrix (h : ContDiffAt ℝ 2 f u) (e : ContDiffAt ℝ 2 g u) (a b : ℝ) :
    Coordinates.matrix (fun x => a*f x + b*g x) u =
      a • Coordinates.matrix f u + b • Coordinates.matrix g u := by
  ext i j
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,← pair,← pair,← pair]
  change entry (a • f + b • g) u ![j,i] = _
  rw [entry_add _ (show ContDiffAt ℝ 2 (a • f) u from h.const_smul a)
    (show ContDiffAt ℝ 2 (b • g) u from e.const_smul b),entry,entry,
    iteratedFDeriv_const_smul_apply h,iteratedFDeriv_const_smul_apply e]
  rfl

theorem Realized.affine (h : Realized G α C u f T) (q : Realized G α D u g S) (a b : ℝ) :
    Realized G α (|a| * C + |b| * D) u (fun x => a*f x + b*g x)
      (fun r x => a*T r x + b*S r x) := by
  obtain ⟨K,t,i,j,y⟩ := h.witness
  obtain ⟨L,v,m,o,z⟩ := q.witness
  refine ⟨(h.smooth.const_smul a).add (q.smooth.const_smul b),fun r =>
    ((h.tiled r).const_smul a).add ((q.tiled r).const_smul b),Cover.affine K L a b,
    t.affine_rows v a b,?_,?_,?_⟩
  · intro x p l s d
    rw [Cover.affine,Cover.affine,i,m]
  · rw [Period.affine_matrix _ t v,j,o,linear_matrix h.smooth q.smooth]
  intro r
  rw [Period.affine_matrix _ t v,y,z,linear_matrix (h.tiled r) (q.tiled r)]

theorem Realized.add (h : Realized G α C u f T) (q : Realized G α D u g S) :
    Realized G α (C+D) u (fun x => f x + g x) (fun r x => T r x + S r x) := by
  simpa only [abs_one,one_mul] using h.affine q 1 1

theorem Realized.sub (h : Realized G α C u f T) (q : Realized G α D u g S) :
    Realized G α (C+D) u (fun x => f x - g x) (fun r x => T r x - S r x) := by
  simpa only [abs_neg,abs_one,one_mul,neg_one_mul,sub_eq_add_neg] using h.affine q 1 (-1)

theorem Realized.scale (h : Realized G α C u f T) (a : ℝ) :
    Realized G α (|a| * C) u (fun x => a*f x) (fun r x => a*T r x) := by
  simpa only [abs_zero,zero_mul,add_zero] using h.affine h a 0

theorem Realized.lower (h : Realized G α C u f T) (b : 0 ≤ β) (e : β ≤ α) :
    Realized G β C u f T := by
  obtain ⟨K,t,i⟩ := h.witness
  exact ⟨h.smooth,h.tiled,K,t.lower b e,i⟩

end Sheets

end KSVacuum.Hessian.Cover
