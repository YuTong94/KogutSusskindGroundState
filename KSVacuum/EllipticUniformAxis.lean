import KSVacuum.EllipticNestedCells

/-!
# Uniform coarse steps as equal-length words and nesting of unequal first words
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

variable {p b n m N : ℕ} [NeZero m] [NeZero N]
  {q : ℕ} (hp : 100 ≤ p) (hb : 0 < b)

def equalWord (hp : 100 ≤ p) : Pattern p where
  large := hp
  p j := p*j
  step i := Or.inl (by ring)

def uniformAxis (hp : 100 ≤ p) := (equalWord hp).axis (by decide : 0 < 1)

theorem uniform_knot (i : ℤ) : (uniformAxis hp).t i = p*i := by
  simp [uniformAxis,equalWord,Pattern.axis]

def uniformDraw (p : ℕ) : Draw p ≃ Draw (1*p) where
  toFun d := Uneven.join 1 p ((0,0),d)
  invFun x := ((Uneven.join 1 p).symm x).2
  left_inv d := by simp
  right_inv x := by
    obtain ⟨⟨a,d⟩,rfl⟩ := (Uneven.join 1 p).surjective x
    have a₀ : a = (0,0) := Subsingleton.elim _ _
    simp only [a₀,Equiv.symm_apply_apply]

theorem uniform_spot (i : ℤ) (d : Draw p) :
    (uniformAxis hp).pos i (uniformDraw p d) = p*i + shift d := by
  change (equalWord hp).spot 1 i (Uneven.join 1 p ((0,0),d)) = _
  rw [Pattern.spot_join]
  have a : shift ((0,0) : Draw 1) = 0 := by unfold shift; omega
  simp [a,equalWord]

theorem uniform_period (m : ℕ) (i : ℤ) :
    (equalWord hp).p (i+1*m) = (equalWord hp).p i + p*m := by
  simp [equalWord,mul_add]

theorem uniform_regular (m : ℕ) [NeZero m] [NeZero (p*m)] :
    (uniformAxis hp).Regular m (p*m) :=
  (equalWord hp).regular _ (by simpa using uniform_period hp m)

theorem uniform_mass (m : ℕ) [NeZero m] [NeZero (p*m)] :
    ColumnMass (uniformAxis hp) m (p*m) :=
  pattern_mass (equalWord hp) _ (by simpa using uniform_period hp m)

theorem nested_word (s : Pattern n) (hpb : 0 < p*b) :
    Nested (s.axis hpb) (s.axis hb) (uniformAxis hp) := by
  intro j
  rw [uniform_knot]
  change s.p (↑(p*b) * j) = s.p (b*(p*j))
  congr 1
  push_cast
  ring

theorem nested_identity (g : AxisMap q) : Nested g identityAxis g := fun _ => rfl

theorem nested_upper_identity (g : AxisMap q) : Nested g g identityAxis := fun _ => rfl

end KSVacuum.Uneven.Slab.Elliptic
