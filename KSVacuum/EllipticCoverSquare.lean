import KSVacuum.EllipticCoverPadding

/-!
# Square tori of common prescribed counts for arbitrary independent first words
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

def width (d : ℕ) := 4*(d+1)
def fineCount (n b d : ℕ) := 4*b*(d+1)*n + 2*b*(d+1)

instance ne_width (d : ℕ) : NeZero (width d) := ⟨by unfold width; positivity⟩

instance ne_fine (n b d : ℕ) [NeZero b] : NeZero (fineCount n b d) :=
  ⟨by have h := NeZero.pos b; apply Nat.ne_of_gt; unfold fineCount; positivity⟩

def stage (s : Pattern n) (b d : ℕ) := pad s (b*(d+1))

def center (s : Pattern n) (j : ℤ) : Pattern n where
  large := s.large
  p i := s.p (j+i) - s.p j
  step i := by rw [sub_sub_sub_cancel_right,← add_assoc]; exact s.step _

theorem centered (s : Pattern n) (j : ℤ) : (center s j).p 0 = 0 := by simp [center]

variable (s : Pattern n) (hb : 0 < b)

include hb in
theorem period (d : ℕ) (i : ℤ) :
    (stage s b d).p (i+b*width d) = (stage s b d).p i + fineCount n b d := by
  have a := pad_period s (mul_pos hb (Nat.succ_pos d)) i
  unfold stage width fineCount
  push_cast at a ⊢
  convert a using 2 <;> ring_nf

variable [NeZero b]

theorem regular (d : ℕ) :
    ((stage s b d).axis hb).Regular (width d) (fineCount n b d) :=
  (stage s b d).regular hb (period s hb d)

theorem mass (d : ℕ) : ColumnMass ((stage s b d).axis hb) (width d) (fineCount n b d) :=
  pattern_mass _ _ (period s hb d)

omit [NeZero b] in
theorem stage_eq (h : -(b:ℤ)*(d+1) ≤ i) (u : i ≤ b*(d+1)) :
    (stage s b d).p i = s.p i := by
  apply pad_agrees
  · push_cast; linarith
  push_cast; exact u

omit [NeZero b] in
include hb in
theorem eventually_eq (i : ℤ) : ∀ᶠ d : ℕ in atTop, (stage s b d).p i = s.p i := by
  filter_upwards [eventually_ge_atTop i.natAbs] with d hd
  have e : d + 1 ≤ b*(d+1) := Nat.le_mul_of_pos_left _ hb
  apply pad_agrees <;> omega

omit [NeZero b] in
theorem eventual_knot (i : ℤ) : ∀ᶠ d : ℕ in atTop,
    ((stage s b d).axis hb).t i = (s.axis hb).t i :=
  eventually_eq s hb (b*i)

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
