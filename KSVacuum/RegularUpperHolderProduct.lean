import KSVacuum.RegularUpperHolderCurve

/-!
# Products of analytic transfer factors
-/

noncomputable section
open Filter Topology Real Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace Schatten
variable {I : Type} [Fintype I] [DecidableEq I]

variable {n : ℕ}

def chain (f : Fin n → Curve I) (u : Fin n → ℂ) :=
  (List.ofFn fun i => (f i).val (u i)).prod

theorem chain_cons (f : Fin (n+1) → Curve I) (u : Fin (n+1) → ℂ) :
    chain f u = (f 0).val (u 0) * chain (fun i => f i.succ) (fun i => u i.succ) := by
  rw [chain,List.ofFn_succ,List.prod_cons]
  rfl

theorem chain_contract (f : Fin n → Curve I) (u : Fin n → ℂ) (h : ∀ i, 0 ≤ (u i).re) :
    ‖chain f u‖ ≤ 1 := by
  induction n with
  | zero => simpa [chain] using (mat_identity (I := I))
  | succ n ih =>
    rw [chain_cons]
    exact mat_mul ((f 0).contract _ (h _)) (ih _ _ (fun i => h i.succ))

theorem chain_entire (f : Fin n → Curve I) (u : ℂ → Fin n → ℂ)
    (h : ∀ i, Differentiable ℂ (fun z => u z i)) :
    Entire (fun z => chain f (u z)) := by
  induction n with
  | zero =>
    simp only [chain,List.ofFn_zero,List.prod_nil]
    exact Entire.const _
  | succ n ih =>
    simp only [chain_cons]
    exact ((f 0).analytic.comp (h _)).mul
      (ih (fun i => f i.succ) (fun z i => u z i.succ) (fun i => h i.succ))

theorem right_boundary (A : Mat I) (g : ‖A‖ ≤ 1) (a : Curve I)
    (f : Fin n → Curve I) (u : Fin n → ℂ) (h : ∀ i, 0 ≤ (u i).re)
    (w : ℂ) (t : w.re = 1) :
    ‖(A * a.val w * chain f u).trace‖ ≤ 1 := by
  rw [Matrix.trace_mul_cycle]
  exact a.boundary w t _ (mat_mul (chain_contract f u h) g)

end Schatten

end KSVacuum.Haar.Forest.Rect.Mesh
