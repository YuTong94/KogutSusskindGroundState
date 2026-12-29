import KSVacuum.MicroHeatBridge
import KSVacuum.ChainIntegral

/-!
# The positive-time spin kernel as a TimeRing transition
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open TimeRing

def chainDensity (s : ℝ) (p q : GroupQ) {n : ℕ} (z : Paths GroupQ n) : ℝ :=
  (∏ i : Fin n, oneLink s (Fin.cons (α := fun _ => GroupQ) p z i.castSucc) (z i)) *
    oneLink s (Fin.cons (α := fun _ => GroupQ) p z (Fin.last n)) q

variable {s : ℝ} (hs : 0 < s) (u : s ≤ 1)

/-- The same transition kernel as in the ring quadrature, now at an arbitrary
time in the microscopic interval. -/
def heatTransition (hs : 0 < s) (u : s ≤ 1) : Transition probability where
  k := oneLink s
  r := fun _ => √(upperRatio * heatScale s)
  meas := (oneLink_continuous hs).measurable
  nonneg := fun _ => sqrt_nonneg _
  bound := fun p q => ⟨(oneLink_pos hs u p q).le,
    (oneLink_max hs u p q).trans_eq (mul_self_sqrt
      (mul_nonneg upperRatio_pos.le (heatScale_pos hs).le)).symm⟩
  finite := integrable_const _

private theorem continuous_product {K : LinkKernel} (hK : Continuous (Function.uncurry K))
    (p q : GroupQ) (n : ℕ) :
    Continuous (fun z : Paths GroupQ n =>
      (∏ i : Fin n, K (Fin.cons (α := fun _ => GroupQ) p z i.castSucc) (z i)) *
        K (Fin.cons (α := fun _ => GroupQ) p z (Fin.last n)) q) := by
  have a (i : Fin (n+1)) : Continuous
      (fun z : Paths GroupQ n => Fin.cons (α := fun _ => GroupQ) p z i) := by
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact continuous_const
    | succ i => simp only [Fin.cons_succ]; exact continuous_apply i
  have b (i : Fin n) : Continuous (fun z : Paths GroupQ n =>
      K (Fin.cons (α := fun _ => GroupQ) p z i.castSucc) (z i)) :=
    hK.comp ((a i.castSucc).prodMk (continuous_apply i))
  exact (continuous_finsetProd _ fun i _ => b i).mul
    ((continuous_second hK q).comp (a (Fin.last n)))

include hs

theorem density_continuous (p q : GroupQ) (n : ℕ) :
    Continuous (fun z : Paths GroupQ n => chainDensity s p q z) :=
  continuous_product (oneLink_continuous hs) p q n

include u

theorem density_transition (p q : GroupQ) (n : ℕ) :
    (fun z : Paths GroupQ n => chainDensity s p q z) = (heatTransition hs u).chain p q := rfl

theorem density_nonneg (p q : GroupQ) {n : ℕ} (z : Paths GroupQ n) :
    0 ≤ chainDensity s p q z := ((heatTransition hs u).chain_range p q z).1

end KSVacuum.Physical.PW.Micro
