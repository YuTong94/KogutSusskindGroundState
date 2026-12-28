import KSVacuum.PWTime
import KSVacuum.Configurations

/-!
# Uniform two-sided bounds for the time-twenty free heat kernels
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real
variable {n N m : ℕ}
open Filter Topology

def linkSum (n : ℕ) (p q : GroupQ) := ∑ i ∈ range (n+1), heatAtom p q i
def freeLink (p q : GroupQ) := ∑' i, heatAtom p q i

theorem atom_summable (p q : GroupQ) : Summable (heatAtom p q) :=
  Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num))
    (fun i => by rw [Real.norm_eq_abs]; exact heat_atom_bound p q i)

theorem link_limit (p q : GroupQ) :
    Tendsto (fun n => linkSum n p q) atTop (𝓝 (freeLink p q)) :=
  (atom_summable p q).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem link_uniform (n : ℕ) (p q : GroupQ) : |linkSum n p q - 1| ≤ 1/3 := by
  rw [linkSum,sum_range_succ',heat_zero,add_sub_cancel_right]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := range n) (fun i _ => heat_atom_bound p q (i+1))).trans
  simp only [pow_succ,← sum_mul]
  have e := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  apply (mul_le_mul_of_nonneg_right (e.summable.sum_le_tsum (range n)
    (fun i _ => by positivity)) (by norm_num : (0:ℝ) ≤ 1/4)).trans
  rw [e.tsum_eq]
  norm_num

theorem link_bounds (n : ℕ) (p q : GroupQ) : linkSum n p q ∈ Set.Icc (1/2:ℝ) 2 := by
  obtain ⟨a,b⟩ := abs_le.mp (link_uniform n p q)
  exact ⟨by linarith,by linarith⟩

theorem free_bound (p q : GroupQ) : |freeLink p q - 1| ≤ 1/3 :=
  le_of_tendsto ((link_limit p q).sub_const 1).abs
    (Eventually.of_forall fun n => link_uniform n p q)

def partialKernel (n : ℕ) (U V : Config N) := ∏ e, linkSum n (U e) (V e)
def freeKernel (U V : Config N) := ∏ e, freeLink (U e) (V e)

theorem kernel_limit (U V : Config N) :
    Tendsto (fun n => partialKernel n U V) atTop (𝓝 (freeKernel U V)) :=
  tendsto_finsetProd _ (fun e _ => link_limit (U e) (V e))

theorem partial_bounds (n : ℕ) (U V : Config N) :
    partialKernel n U V ∈ Set.Icc ((1/2:ℝ)^(2*N^2)) (2^(2*N^2)) := by
  have k (x : ℝ) : (∏ _ : Edge N, x) = x^(2*N^2) := by
    rw [prod_const,card_univ]
    simp only [Edge,Sites,Fintype.card_prod,Fintype.card_fin,show Fintype.card Axis = 2 by decide]
    ring
  rw [← k,← k]
  exact ⟨Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun e _ => (link_bounds _ _ _).1),
    Finset.prod_le_prod₀ (fun e _ => (by norm_num : (0:ℝ) ≤ 1/2).trans (link_bounds _ _ _).1)
      (fun e _ => (link_bounds _ _ _).2)⟩

theorem free_bounds (U V : Config N) :
    freeKernel U V ∈ Set.Icc ((1/2:ℝ)^(2*N^2)) (2^(2*N^2)) :=
  isClosed_Icc.mem_of_tendsto (kernel_limit U V)
    (Eventually.of_forall fun n => partial_bounds n U V)

end KSVacuum.Physical.PW
