import KSVacuum.MicroRing
import KSVacuum.UnpinnedBox

/-!
# The exact two-plane density in either order
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Physical
open Haar Transfer Bands TimeRing

variable {N m n k : ℕ} {x x₀ X δ t A : ℝ} {hm : 1 < m} {w : Costs}

namespace Problem
variable (p : Problem N m) (ht : 0 < t)

def squareWeight (z : Config N × Config N) := p.density ht z.1 z.2 ^ 2

def pairLaw := ((law N).prod (law N)).withDensity
  (fun z => ENNReal.ofReal (p.squareWeight ht z))

theorem square_meas : Measurable (p.squareWeight ht) :=
  (p.density_measurable ht).pow_const _

theorem two_planes (z : Paths (Config N) 2) :
    (p.transition ht).ring z = p.squareWeight ht (z 0,z 1) := by
  rw [Transition.ring,Fin.prod_univ_two,show finRotate 2 (0:Fin 2) = 1 by decide,
    show finRotate 2 (1:Fin 2) = 0 by decide]
  change p.density ht (z 0) (z 1) * p.density ht (z 1) (z 0) = p.density ht (z 0) (z 1) ^ 2
  rw [p.density_symm ht (z 1) (z 0),sq]

theorem square_int : Integrable (p.squareWeight ht) ((law N).prod (law N)) := by
  have h := eval_pair (law N) (show (0 : Fin 2) ≠ 1 by decide)
  apply (h.integrable_comp (p.square_meas ht).aestronglyMeasurable).mp
  simpa only [Function.comp_def, p.two_planes ht] using
    (p.transition ht).ring_integrable (n := 2)

theorem pair_preserving {i j : Fin 2} (h : i ≠ j) :
    MeasurePreserving (fun z => (z i,z j)) (p.pathLaw ht 2) (p.pairLaw ht) := by
  have m := eval_pair (law N) h
  refine ⟨m.measurable,?_⟩
  ext S hS
  rw [Measure.map_apply m.measurable hS,pathLaw,Transition.closed,pairLaw,
    withDensity_apply _ (m.measurable hS),withDensity_apply _ hS, ← m.map_eq,
    setLIntegral_map hS (p.square_meas ht).ennreal_ofReal m.measurable]
  apply lintegral_congr
  intro z
  rw [p.two_planes]
  rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact congrArg (fun v => ENNReal.ofReal (v^2)) (p.density_symm ht (z 0) (z 1))

instance pair_finite : IsFiniteMeasure (p.pairLaw ht) :=
  isFiniteMeasure_withDensity_ofReal (p.square_int ht).hasFiniteIntegral

end Problem
end KSVacuum.Physical
