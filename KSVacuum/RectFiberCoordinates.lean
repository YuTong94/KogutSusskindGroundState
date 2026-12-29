import KSVacuum.RectStarPatch

/-!
# Star angles in the actual rectangular Haar coordinates
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)

def target := outgoingValue B s.val (ports j)

def perturbed (a : P.Slot) :=
  rotate (column (ports.symm a.2) (Y a.1)) * X a

def assemble : Edge N M T → GroupQ := P.separate.symm (H,P.perturbed X Y,R)

theorem separate_assemble :
    P.separate (P.assemble X Y R H) = (H,P.perturbed X Y,R) :=
  P.separate.apply_symm_apply _

def tail := P.word (P.background R) (shift z.1) (shift z.2) s.val (ports j)

def coefficients (s : P.Star) : StarBlock.Coeff k := fun j z =>
  reprQ (X (s,ports (input j z)) * P.tail s j z R * (P.target s j B)⁻¹)

theorem assemble_word :
    P.word (P.assemble X Y R H) (shift z.1) (shift z.2) s.val (ports j) =
    rotate (column (input j z) (Y s)) * X (s,ports (input j z)) * P.tail s j z R := by
  rw [P.word_separate _ (shift z.1) (shift z.2) s (ports j) (offset_support z).1 (offset_support z).2,separate_assemble]
  simp only [perturbed,input,chosen,Equiv.apply_symm_apply,tail]

theorem assemble_contribution :
    reprQ (P.word (P.assemble X Y R H) (shift z.1) (shift z.2) s.val (ports j)) *
      reprQ (P.target s j B)⁻¹ = contribution (P.coefficients B X R s) (Y s) j z := by
  rw [assemble_word,contribution,coefficients]
  simp only [map_mul,mul_assoc]
  rw [show ∀ a, reprQ (rotate a) = exp (embed a) from rotate_val]

end KSVacuum.Haar.Forest.Rect.Mesh
