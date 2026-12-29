import KSVacuum.RegularUpperChessOrientation

/-!
# Transverse marks remain Cartesian after any single reflection step
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
namespace MicroSlice.Tile

variable {a b c N M T : ℕ}

variable {I J H : Type} {m : ℕ}

variable (r : I → Bool) (s : J → Bool) (u : H → Bool) {f : Tile a b c → ℝ}

def acrossX (f : Tile a b c → ℝ) (j : J) (k : H) :=
  f ∘ orientY (s j) ∘ orientT (u k)

def acrossY (f : Tile a b c → ℝ) (i : I) (k : H) :=
  f ∘ orientX (r i) ∘ orientT (u k)

def acrossT (f : Tile a b c → ℝ) (i : I) (j : J) :=
  f ∘ orientX (r i) ∘ orientY (s j)

theorem acrossX_bounded (h : BoundedMark f) (j : J) (k : H) :
    BoundedMark (acrossX s u f j k) :=
  (h.comp (orientY_measurable (s j))).comp (orientT_measurable (u k))

theorem acrossY_bounded (h : BoundedMark f) (i : I) (k : H) :
    BoundedMark (acrossY r u f i k) :=
  (h.comp (orientX_measurable (r i))).comp (orientT_measurable (u k))

theorem acrossT_bounded (h : BoundedMark f) (i : I) (j : J) :
    BoundedMark (acrossT r s f i j) :=
  (h.comp (orientX_measurable (r i))).comp (orientY_measurable (s j))

variable (f : Tile a b c → ℝ)

theorem orientedX (i : I) (j : J) (k : H) (A : Tile a b c) :
    oriented r s u f i j k A = acrossX s u f j k (orientX (r i) A) := by
  simp only [oriented,acrossX,Function.comp_apply,orientXY,orientXT]

theorem orientedY (i : I) (j : J) (k : H) (A : Tile a b c) :
    oriented r s u f i j k A = acrossY r u f i k (orientY (s j) A) := by
  simp only [oriented,acrossY,Function.comp_apply,orientYT]

theorem repeatX_across :
    repeatX (m := m) (acrossX s u f) = oriented sign s u f := by
  funext i j k A
  rw [orientedX,orientX_sign]
  rfl

theorem repeatY_across :
    repeatY (m := m) (acrossY r u f) = oriented r sign u f := by
  funext i j k A
  rw [orientedY,orientY_sign]
  rfl

theorem repeatT_across :
    repeatT (m := m) (acrossT r s f) = oriented r s sign f := by
  funext i j k
  rw [oriented,orientT_sign]
  rfl

end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
