import KSVacuum.RectFillReference

/-!
# The straight anchor transport of the reference is the requested parent link
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {U W : Edge N M T → GroupQ} {δ ε : ℝ}
  (x : Vert N M T) (i j : Fin 3) (a b d : ℤ)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)
variable (B : Edge n m l → GroupQ)
namespace Mesh
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

theorem initial_walk (h : r < P.span v i) :
    walk (P.reference B) (P.anchor v) i r = 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have q := P.decode_line i v (show r < _ by omega)
    have e : ¬P.Crosses (shiftAt (P.anchor v) i r) i := by
      rw [Crosses,q.1,q.2]
      exact not_not.mpr h
    rw [Nat.cast_succ,walk_succ,ih (by omega),reference,ite_eq_right e,mul_one]

theorem coarse_reference : P.coarse (P.reference B) (v,i) = B (v,i) := by
  obtain ⟨r,h⟩ := Nat.exists_eq_succ_of_ne_zero (P.span_pos v i).ne'
  have b : r < P.span v i := by omega
  have q := P.decode_line i v b
  have e : P.Crosses (shiftAt (P.anchor v) i r) i := by
    rw [Crosses,q.1,q.2]
    omega
  change walk _ _ _ (P.span v i) = _
  rw [h,Nat.cast_succ,walk_succ,P.initial_walk i v B b,one_mul,reference,ite_eq_left e,q.1]

theorem direct_reference : P.direct v p (P.reference B) = outgoingValue B v p := by
  rcases p with ⟨i,b⟩
  cases b
  · exact P.coarse_reference i v B
  have e := P.reaches (v-step i) i
  rw [sub_add_cancel] at e
  change walk _ (P.anchor v) i (-(P.span (v-step i) i:ℤ)) = (B (v-step i,i))⁻¹
  rw [← e,walk_back]
  exact congrArg Inv.inv (P.coarse_reference i _ B)

theorem reference_word (c : Curvature B δ) (z : Sample k) :
    dist (P.word (P.reference B) (shift z.1) (shift z.2) v p)
      (outgoingValue B v p) ≤ areaBound k δ := by
  rw [← P.direct_reference v p B]
  exact P.word_close v p (P.reference_curvature B c) z

end Mesh

end KSVacuum.Haar.Forest.Rect
