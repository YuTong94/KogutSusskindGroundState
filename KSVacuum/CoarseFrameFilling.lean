import KSVacuum.CoarseFrameGauge
import KSVacuum.CoarseFrameLaw

/-!
# The coarse-band filling comparison for the two physical round-curvature tests
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

open MeasureTheory Bands Bands.Geometry

def constant : ℝ := small_gauge.choose

theorem one_le_constant : 1 ≤ constant := small_gauge.choose_spec.1

variable {κ : Type} [Fintype κ] [Nonempty κ] {N M T D : ℕ}
  [NeZero N] [NeZero M] [NeZero T]
  {p q : κ → Edge N M T} {ε δ t B : ℝ}

theorem coarse_frame (h : 0 < D) (d₁ : 6*D < N) (d₂ : 6*D < M) (d₃ : 6*D < T)
    (size : (D:ℝ)^2*δ ≤ 1) (d : 0 ≤ δ) (u : δ ≤ 2*Real.pi)
    (U : State N M T) (a : (board N M T).regular U (Mesh.chord δ)) :
    (board N M T).inFrame U (constant/D) := by
  have f := ((regular_round d u).mp a).chordal
  obtain ⟨g,b⟩ := small_gauge.choose_spec.2 U h d₁ d₂ d₃ size f
  exact in_frame b

/-- The state variable in this comparison is the original field. The two
restrictions and readouts are those of the descending reference law at its
coarsest level. No choice of gauge, section or completion needs to be measurable. -/
def filling (Y : Stage (State N M T) (κ → GroupQ))
    (l : ∀ U, Y.left U = U ∘ p) (j : ∀ U, Y.right U = U ∘ q)
    (src : Y.source = bandLaw N M T δ) (dst : Y.target = bandLaw N M T t)
    (a : Function.Injective p) (b : Function.Injective q) (sep : Separated D p q)
    (h : 0 < D) (d₁ : 6*D < N) (d₂ : 6*D < M) (d₃ : 6*D < T)
    (size : (D:ℝ)^2*δ ≤ 1) (d : 0 ≤ δ) (w : δ ≤ t) (u : t ≤ 2*Real.pi)
    (k : 0 < ε) (v : ε ≤ 1) (bill : boxLoss ε (Fintype.card (Unused p q)) ≤ B)
    (budget : δ + 72*(constant/D)^2 + 4*ε^2 ≤ t / Real.pi) : Filling Y B := by
  have m := w.trans u
  have g := d.trans w
  refine chord_filling Y (src.trans (bandLaw_eq _ _ _ d m)) (dst.trans (bandLaw_eq _ _ _ g u))
    (sep.tapers h one_le_constant) (coarse_frame h d₁ d₂ d₃ size d m)
    k v bill ?_ (sep.injective a b) l j
  exact le_trans (by linarith only [(Mesh.chord_bounds d m).2,d,budget]) (Mesh.chord_bounds g u).1

end KSVacuum.Haar.Forest.Rect.CoarseFrame
