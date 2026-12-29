import KSVacuum.RectFiberLocal

/-!
# Eight parent steps and four steps of residual data determine the inverse at a star
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)
variable {B C : Edge n m l → GroupQ} {y y' : P.Residual → Color} {v : Vert n m l}
  {R W : P.Residual → GroupQ} (L : Patch k) (w : Window k)
open Atlas.ArrayChart

def parameters (B : Edge n m l → GroupQ) (y : P.Residual → Color) :=
  P.coefficients B (P.pivot B) (put (P.origin B) y) s

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem target_local (h : Agree s.val 1 B C) : P.target s j B = P.target s j C := by
  have a := h (outgoing s.val (ports j)) (near_outgoing _)
  simp only [target,outgoingValue,a]

theorem parameters_local (h : Agree s.val 8 B C) (a : P.Same s.val 4 y y') :
    P.parameters s B y = P.parameters s C y' := by
  funext j z
  unfold parameters coefficients
  rw [P.pivot_local s (h.mono (by decide)),P.target_local s j (h.mono (by decide)),
    P.tail_local s j z (P.put_local h a)]

theorem solves_local (h : Agree s.val 8 B C) (a : P.Same s.val 4 y y') :
    P.solves B (P.pivot B) (put (P.origin B) y) L s =
      P.solves C (P.pivot C) (put (P.origin C) y') L s :=
  congrArg L.solve (P.parameters_local s h a)

theorem restored_local (p : Port) (h : Agree s.val 8 B C) (a : P.Same s.val 4 y y') :
    P.restored B (P.pivot B) (put (P.origin B) y) L (s,p) =
      P.restored C (P.pivot C) (put (P.origin C) y') L (s,p) := by
  simp only [restored,perturbed,P.solves_local s L h a,P.pivot_local s (h.mono (by decide))]

theorem factor_local (h : Agree s.val 8 B C) (a : P.Same s.val 4 y y') :
    factorOn L (P.parameters s B y) = factorOn L (P.parameters s C y') :=
  congrArg (factorOn L) (P.parameters_local s h a)

end KSVacuum.Haar.Forest.Rect.Mesh
