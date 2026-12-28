import KSVacuum.SelectionRecords
import KSVacuum.ReadoutStates

/-!
# Normalized registers including the replacement branch
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection
open KSVacuum.Measurement.Fourier

set_option maxRecDepth 8000

variable {α β κ ι : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype ι]
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Mixed (α E : Type) [Fintype α] [NormedAddCommGroup E] where
  law : Law α
  state : α → E
  unit : ∀ i, ‖state i‖ = 1

namespace Mixed
variable (w : Mixed α E)

def overlap (v : E) := w.law.mean fun i => weight v (w.state i)
def value (D : Effect E) := w.law.mean fun i => D.value (w.state i)

theorem normalized_weight (v y x : E) : ‖x‖^2 * weight v (Branches.normalized y x) = weight v x := by
  by_cases h : x = 0
  · simp [h,weight]
  rw [← Branches.normalized_mass v x]
  simp only [Branches.normalized,ite_eq_right h]

variable {x y : E}

def replace (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) : Mixed Bool E where
  law :=
    { weight := fun b => if b then ‖x‖^2 else 1-‖x‖^2
      nonneg := by
        rintro (_|_)
        · exact sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hx)
        exact sq_nonneg _
      total := by simp }
  state b := if b then Branches.normalized y x else y
  unit := by
    rintro (_|_)
    · exact hy
    exact Branches.normalized_unit hy x

theorem replace_overlap (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) (v : E) :
    (replace hx hy).overlap v = weight v x + (1-‖x‖^2)*weight v y := by
  simp [overlap,Law.mean,replace,normalized_weight]

theorem replace_lower (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) (v : E) :
    weight v x ≤ (replace hx hy).overlap v := by
  rw [replace_overlap]
  exact le_add_of_nonneg_right (mul_nonneg
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hx)) (sq_nonneg _))

variable (b : OrthonormalBasis ι ℂ E) (r : Readout ι β)

def energy (a : α) : Law ι where
  weight i := weight (b i) (w.state a)
  nonneg _ := sq_nonneg _
  total := by unfold weight; rw [b.sum_sq_norm_inner_right,w.unit,one_pow]

def outcomes (a : α) : Law β where
  weight y := ‖r.branch b (w.state a) y‖^2
  nonneg _ := sq_nonneg _
  total := by rw [Readout.branch_total,w.unit,one_pow]

def measure : Mixed (α × β) E where
  law := attach w.law (w.outcomes b r)
  state z := Branches.normalized (w.state z.1) (r.branch b (w.state z.1) z.2)
  unit z := Branches.normalized_unit (w.unit z.1) _

def experiment := attach (w.measure b r).law ((w.measure b r).energy b)

theorem spectral_weight (a : α) (y : β) (i : ι) :
    (w.experiment b r).weight ((a,y),i) =
      w.law.weight a * ((w.energy b a).weight i * (r.law i).weight y) := by
  change w.law.weight a * ‖r.branch b (w.state a) y‖^2 *
    weight (b i) (Branches.normalized (w.state a) (r.branch b (w.state a) y)) = _
  rw [mul_assoc,normalized_weight,r.branch_weight]
  rfl

end Mixed

end KSVacuum.Measurement.Selection
