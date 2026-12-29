import KSVacuum.RegularUpperTileShape
import KSVacuum.CoverKernelRectWord
import KSVacuum.RegularUpperTileHit

/-!
# Cutting one support word from a physical schedule
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {X Y d i j : ℕ} [NeZero X] [NeZero Y] {ζ R β : ℝ}
  {t : GridRun X Y ζ R β d}

/-- Arbitrary spatial knots at the first step are allowed. -/
structure Schedule (t : GridRun X Y ζ R β d) (m n : ℕ) : Prop where
  first : ∀ h : 0 < d, (t.move 0 h).k = n
  clock : ∀ h : 0 < d, ∀ x : ℤ, (t.move 0 h).P.time.axis.t x = x*n
  straight : Straight t m 1 d

theorem Schedule.later (g : Schedule t m n) (h : i ≤ d) : Straight t m 1 i :=
  fun j p q u => g.straight j p q (u.trans_le h)

theorem Knots.sample (Q : Partition k N l) (e : k = n) (o : ℤ) (w : ℕ) :
    ∃ A, ∃ P : Cuts n A w, Knots P Q.axis.t
      (Axis.start (Q.axis.t o) A false) (Axis.start o w false) := by
  subst k
  obtain ⟨A,P,h,_⟩ := Cuts.subword Q o w
  exact ⟨A,P,Knots.direct P o h⟩

def center (x : ZMod N) : ℤ := (x.val:ℤ) - 3

theorem center_eq [NeZero N] (x : ZMod N) : (center x:ZMod N) + ↑(3:ℕ) = x := by
  simp [center]

theorem centered [NeZero N] [NeZero M] [NeZero T] (θ : ℝ) (p : 0 ≤ θ)
    (U : Edge N M T → GroupQ) (v : Vert N M T) (l h : Fin 3)
    (e : θ < angle U v l h) : Hit θ U (center v.1) (center v.2.1) (center v.2.2) := by
  refine hit_of_face (a := 3) (b := 3) (c := 3) (i := l) (j := h)
    p (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  rw [center_eq,center_eq,center_eq]
  exact e

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
