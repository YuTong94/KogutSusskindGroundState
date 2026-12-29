import KSVacuum.RegularUpperTailException
import KSVacuum.RegularUpperTailRecurrence
import KSVacuum.RegularUpperTailUnion

/-!
# Closing the first failure induction uniformly over the number of levels
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}

variable {δ κ P V₀ : ℝ} {D₀ : ℕ → ℝ}

namespace GridRun
variable (t : GridRun X Y c B β n)
  {ν : Measure (t.level 0).Links} [IsFiniteMeasure ν]
  {D : Set (t.level 0).Links}

variable {J : ℕ → ℕ} {F₀ : ℕ → Set (t.level 0).Links}

variable (s : t.Spacings z) (p : 0 < z 0) (hρ : 0 < ρ)
  (w : t.ShortFailure ν z ρ δ r)
  (m : t.ReflectedFailures ν z ρ r J D₀ F₀)
include s p hρ w m

variable (g : 200 ≤ r) (k : 0 < δ) (vol : (t.level n).sites * z n ^ 3 ≤ V₀)
  (e : TailReady δ V₀ (z n))
include g k vol e

/-- A putative first violation would make each of the two terms at most
one quarter of the positive full-failure probability. -/
theorem uniform_roots (b : i ≤ n) : D₀ i ≤ Scales.tail (δ/2) (z i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_contra! a
    have q : 0 < D₀ i := (exp_pos _).trans a
    have d := pow_pos q (J i)
    have u := t.recurrence s p hρ w m b
    have f := first_quarter (show 0 < J i by have := m.large i b; omega)
      (t.positive s p b) (t.growing s p b le_rfl) k e.1 a.le
    split at u
    · linarith only [f,d,u]
    rename_i late
    have v := t.exception_quarter s p b (lt_of_not_ge late) g k vol e.2
      (m.large i b) a.le (fun j hj => ih j hj (hj.le.trans b))
    linarith only [u,v,f,d]

theorem uniform_faces : t.FaceBound z ρ (δ/2) ν :=
  fun i b f => (m.single i b f).trans (t.uniform_roots s p hρ w m g k vol e b)

theorem uniform_loss (q : z n ≤ 1) :
    ν.real (t.passes z ρ n le_rfl)ᶜ ≤
      faceLossPrice (δ/2/2) * (t.level n).sites * Scales.tail (δ/2/2) (z n) :=
  t.history_loss s p hρ (half_pos k) q (t.uniform_faces s p hρ w m g k vol e)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
