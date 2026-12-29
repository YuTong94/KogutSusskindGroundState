import KSVacuum.EllipticCoverBoundary
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Translations and their adjoints in the absolute and square sum spaces
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

/-- Spatial and time shifts in the integer lattice or any periodic quotient. -/
structure Frame (G : Type) where
  x : G
  y : G
  time : G

abbrev Signal (G : Type) (p : ℝ≥0∞) := lp (fun _ : G => ℂ) p

scoped instance : Fact ((1:ℝ≥0∞) < ∞) := ⟨by norm_num⟩
scoped instance : Fact ((2:ℝ≥0∞) < ∞) := ⟨by norm_num⟩

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  {a c : ℝ} {u v : Signal G p} {e : Frame G}

theorem expo (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] : 0 < p.toReal :=
  ENNReal.toReal_pos_iff.mpr ⟨lt_of_lt_of_le zero_lt_one Fact.out,Fact.out⟩

def translate (z : G) (u : Signal G p) : Signal G p :=
  ⟨fun x => u (x+z), Memℓp.of_summable (expo p)
    ((Equiv.addRight z).summable_iff.mpr (u.memℓp.summable (expo p)))⟩

theorem translate_norm (z : G) (u : Signal G p) : ‖translate z u‖ = ‖u‖ := by
  rw [lp.norm_eq_tsum_rpow (expo p),lp.norm_eq_tsum_rpow (expo p) u]
  exact congrArg (fun r : ℝ => r ^ (1 / p.toReal))
    ((Equiv.addRight z).tsum_eq (fun x => ‖u x‖ ^ p.toReal))

def move (z : G) : Signal G p →L[ℂ] Signal G p :=
  LinearMap.mkContinuous (⟨⟨translate z,fun _ _ => rfl⟩,fun _ _ => rfl⟩ :
    Signal G p →ₗ[ℂ] Signal G p) 1 (by intro v; rw [one_mul]; exact (translate_norm z v).le)

theorem move_at (z : G) (u : Signal G p) (x : G) : move z u x = u (x+z) := rfl

theorem move_norm (z : G) (u : Signal G p) : ‖move z u‖ = ‖u‖ := translate_norm z u

theorem move_left (z : G) (u v : Signal G 2) : ⟪move z u,v⟫_ℂ = ⟪u,move (-z) v⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum,← (Equiv.addRight z).tsum_eq
    (fun i => ⟪u i,move (-z) v i⟫_ℂ)]
  simp [move_at]

theorem move_pair (z : G) (u v : Signal G 2) : ⟪move z u,move z v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [move_left]
  congr 1
  exact lp.ext (funext fun x => by simp [move_at])

theorem move_comm (z w : G) (u : Signal G p) : move z (move w u) = move w (move z u) := by
  apply lp.ext
  funext x
  simp only [move_at,add_right_comm x z w]

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
