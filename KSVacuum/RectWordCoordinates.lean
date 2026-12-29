import KSVacuum.RectWordGauge

/-!
# Residual coefficients of output words in Haar coordinates
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {G : Type} [Group G] (U W : Edge N M T → G)
  (x : Vert N M T) (i : Fin 3) (a b d : ℤ)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

namespace Mesh

def background (R : P.Residual → G) (e : Edge N M T) : G :=
  if h : P.routing.used e then 1 else
  if q : Chosen P.starLink ⟨e,h⟩ then 1 else R ⟨⟨e,h⟩,q⟩

theorem cleared_fixed : P.clear (P.routing.fixed U) = P.background (P.separate U).2.2 := by
  funext e
  rw [clear,background,separate_eq]
  split
  · next w =>
    rw [dite_eq_right (P.reserved_free e w),dite_eq_left ((P.starLink_iff _).mpr w)]
  next w =>
    split
    · next h =>
      obtain ⟨j,rfl⟩ := h
      exact P.routing.identity U j
    next h =>
      rw [dite_eq_right (mt (P.starLink_iff _).mp w)]

theorem fixed_word (p : Port) : P.word (P.routing.fixed U) a b v p = P.word U a b v p := by
  change P.word (changeFrame U (P.forest.gauge (P.routing.oriented U))) _ _ _ _ = _
  rw [word_gauge,anchor_gauge,anchor_gauge,inv_one,one_mul,mul_one]

theorem word_separate (p : Port) (h : a.natAbs < k) (l : b.natAbs < k) :
    P.word U a b s.val p =
      (P.separate U).2.1 (s,selectedPort p a b) *
        P.word (P.background (P.separate U).2.2) a b s.val p := by
  rw [← P.fixed_word U,P.word_factor _ _ _ _ _ h l,cleared_fixed,separate_eq]
  rfl

end Mesh

end KSVacuum.Haar.Forest.Rect
