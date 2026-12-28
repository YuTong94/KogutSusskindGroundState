import KSVacuum.PWCasimir
import KSVacuum.PWPlaquette

/-!
# A diagonal term per link in the endpoint decomposition
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor Test Quadrature.Hopf Axis
variable {N n : ℕ} {hn : 0 < N}
open Poly

def electricEntry (e : Edge N) (i j : Multi N n) :=
  if i = j then (Test.weight (i e).1.val:ℂ) else 0

theorem join_eq (s : Finset (Edge N)) (i j : Inside s n) (r t : Outside s n) :
    join _ i r = join _ j t ↔ i = j ∧ r = t := by simp [join]

theorem electric_local (e : Edge N) (n : ℕ) :
    Local {e} (electricEntry (n := n) e) := by
  intro i j r t
  have h (u : Outside {e} n) : join _ i u e = i ⟨e,mem_singleton_self e⟩ :=
    join_mem {e} i u ⟨e,mem_singleton_self e⟩
  simp only [electricEntry,join_eq,h,and_true]
  by_cases a : r = t <;> simp [a]

def electricBlock (e : Edge N) (i j : Inside {e} n) :=
  if i = j then (Test.weight (i ⟨e,mem_singleton_self e⟩).1.val:ℂ) else 0

theorem electric_block (e : Edge N) (i j : Inside {e} n) :
    Tensor.block {e} (electricEntry e) i j = electricBlock e i j := by
  have h (u : Outside {e} n) : join _ i u e = i ⟨e,mem_singleton_self e⟩ :=
    join_mem {e} i u ⟨e,mem_singleton_self e⟩
  simp only [Tensor.block,electricEntry,electricBlock,join_eq,h,and_true]

theorem electric_bound (e : Edge N) (i j : Multi N n) :
    ‖electricEntry e i j‖ ≤ Test.weight n := by
  unfold electricEntry
  split
  · rw [Complex.norm_real,Real.norm_of_nonneg (weight_nonneg _)]
    exact weight_mono (Nat.le_of_lt_succ (i e).1.isLt)
  · rw [norm_zero]; exact weight_nonneg _

theorem electric_total (hn : 0 < N) (i j : Multi N n) :
    electric (embed hn .full n (state hn i)) (embed hn .full n (state hn j)) =
    ∑ e, electricEntry e i j := by
  rw [electric_state]
  change (energy j:ℂ) * ⟪state hn i,state hn j⟫_ℂ = _
  by_cases h : i = j
  · subst j
    rw [inner_self_eq_norm_sq_to_K,(Tensor.ortho hn n).1 i]
    simp [electricEntry,energy,profile]
  · rw [(Tensor.ortho hn n).2 h]
    simp [electricEntry,h]

end KSVacuum.Physical.PW
