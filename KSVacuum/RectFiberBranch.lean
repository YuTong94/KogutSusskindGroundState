import KSVacuum.RectFiberOutput

/-!
# Simultaneous reconstruction of every star on a rectangular torus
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
variable (L : Patch k)

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem target_ext {A B : Edge n m l → GroupQ}
    (h : ∀ s j, P.target s j A = P.target s j B) : A = B := by
  funext e
  obtain ⟨⟨s,p⟩,rfl⟩ := P.stars.surjective e
  have t := h s (ports.symm p)
  rw [target,target,Equiv.apply_symm_apply] at t
  change A (outgoing s.val p) = B (outgoing s.val p)
  unfold outgoingValue at t
  by_cases g : p.2 = true <;> simpa [g] using t

def Nearby := ∀ s, ‖P.coefficients B X R s - 1‖ ≤ L.free

def solves (s : P.Star) := L.solve (P.coefficients B X R s)

def reconstruct := P.assemble X (P.solves B X R L) R H

theorem solved_bound (h : P.Nearby B X R L) :
    ‖P.solves B X R L s‖ < L.radius / 2 := L.bound _ (h _)

theorem solved_good (h : P.Nearby B X R L) :
    Good (P.coefficients B X R s) (P.solves B X R L s) := L.success _ (h _)

theorem block_reconstruct (h : P.Nearby B X R L) : P.block (P.reconstruct B X R H L) = B := by
  apply P.target_ext
  intro s
  exact (P.assemble_iff s B X _ R H (P.solved_good s B X R L h)).mpr (L.right _ (h s))

theorem branch_unique (h : P.Nearby B X R L) (b : ∀ s, ‖Y s‖ ≤ L.radius)
    (e : P.block (P.assemble X Y R H) = B) :
    P.solves B X R L = Y := by
  funext s
  apply L.left _ _ (h s) (b s)
  apply (P.assemble_iff s B X Y R H (L.regular _ _ (h _) (b s))).mp
  rw [e]
  exact fun _ => rfl

theorem recovers (h : P.Nearby B X R L) (b : ∀ s, ‖Y s‖ ≤ L.radius)
    (e : P.block (P.assemble X Y R H) = B) :
    P.reconstruct B X R H L = P.assemble X Y R H := by
  rw [reconstruct,P.branch_unique B X Y R H L h b e]

end KSVacuum.Haar.Forest.Rect.Mesh
