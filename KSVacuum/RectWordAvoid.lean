import KSVacuum.RectWordLine

/-!
# A walk that avoids the black anchors is independent of every reserved edge
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {G : Type} [Group G] (U W : Edge N M T → G)
  (x : Vert N M T) (i : Fin 3) (a b d : ℤ)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star)

def Mesh.clear (P : Mesh k N M T n m l) (U : Edge N M T → G) (e : Edge N M T) :=
  if P.reserved e then 1 else U e

def Between (d z : ℤ) := min 0 d ≤ z ∧ z ≤ max 0 d

theorem Mesh.segment_clear (r : ℕ)
    (h : ∀ t : ℤ, 0 ≤ t → t ≤ r → ¬P.onBlack (shiftAt x i t)) :
    segment U x i r = segment (P.clear U) x i r := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    have a : ¬P.onBlack x := by simpa using h 0 le_rfl (by omega)
    have b : ¬P.onBlack (x+step i) := by simpa using h 1 (by omega) (by omega)
    have p : P.clear U (x,i) = U (x,i) := ite_eq_right (not_or.mpr ⟨a,b⟩)
    rw [segment,segment,p,ih]
    intro t u l
    rw [← shift_one x i,shift_sum]
    exact h _ (by omega) (by omega)

theorem Mesh.walk_clear (h : ∀ t, Between d t → ¬P.onBlack (shiftAt x i t)) :
    walk U x i d = walk (P.clear U) x i d := by
  rcases le_total 0 d with b|b
  · have e : d = (d.toNat:ℤ) := by omega
    rw [e,walk_nat,walk_nat]
    exact P.segment_clear U x i _ fun t u l => h _ (by unfold Between; omega)
  have e : d = -((-d).toNat:ℤ) := by omega
  rw [e,walk_negative,walk_negative,← e,P.segment_clear U]
  intro t u l
  rw [shift_sum]
  exact h _ (by unfold Between; omega)

def outgoingValue (U : Edge N M T → G) (x : Vert N M T) (a : Port) :=
  let y := U (outgoing x a)
  if a.2 then y⁻¹ else y

def polarity (d : ℤ) : Bool := decide (d < 0)

def direction (d : ℤ) : ℤ := if d < 0 then -1 else 1

theorem walk_first : walk U x i (direction d) = outgoingValue U x (i,polarity d) := by
  by_cases h : d < 0
  · simp [direction,polarity,h,walk_minus,outgoingValue,outgoing]
  simp [direction,polarity,h,walk_one,outgoingValue,outgoing]

theorem walk_split :
    walk U x i d = outgoingValue U x (i,polarity d) *
      walk U (shiftAt x i (direction d)) i (d-direction d) := by
  rw [← walk_first,walk_join,add_sub_cancel]

theorem Mesh.walk_factor (u : P.onBlack x) (hd : d ≠ 0)
    (h : ∀ t, Between d t → t ≠ 0 → ¬P.onBlack (shiftAt x i t)) :
    walk U x i d = outgoingValue U x (i,polarity d) * walk (P.clear U) x i d := by
  have a : P.reserved (outgoing x (i,polarity d)) := by
    cases polarity d
    · exact Or.inl u
    right
    rw [reverse_tip]
    exact u
  have c : outgoingValue (P.clear U) x (i,polarity d) = 1 := by
    simp only [outgoingValue,Mesh.clear,ite_eq_left a,inv_one,ite_self]
  rw [walk_split U,walk_split (P.clear U),c,one_mul]
  apply congrArg
  apply P.walk_clear
  intro t b
  rw [shift_sum]
  unfold Between direction at *
  apply h <;> split_ifs at * <;> omega

end KSVacuum.Haar.Forest.Rect
