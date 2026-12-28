import KSVacuum.HeatTrace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Fock occupation sums

Take a common occupation cutoff and then remove it. Cofinality in
finite sets proves the product formula for the entire countable sum,
including repeated normal frequencies.
-/

noncomputable section
open Finset Filter Real
open scoped Topology
namespace KSVacuum.Oscillator
variable {ι : Type*} [Fintype ι]

theorem hasSum_pi {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hp : ∀ i k, 0 ≤ f i k) (ha : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun n : ι → ℕ => ∏ i, f i (n i)) (∏ i, a i) := by
  classical
  let box (m : ℕ) := Fintype.piFinset (fun _ : ι => range m)
  have h : Tendsto (fun m => ∑ n ∈ box m, ∏ i, f i (n i)) atTop (𝓝 (∏ i, a i)) := by
    have e := tendsto_finsetProd univ (fun i _ => (ha i).tendsto_sum_nat)
    simp_rw [prod_univ_sum (fun _ : ι => range _) f] at e
    exact e
  have k (n : ι → ℕ) : 0 ≤ ∏ i, f i (n i) := prod_nonneg fun i _ => hp i _
  apply hasSum_of_isLUB_of_nonneg _ k
  constructor
  · rintro _ ⟨s,rfl⟩
    apply le_of_tendsto_of_tendsto tendsto_const_nhds h
    have he : ∀ᶠ m in atTop, s ⊆ box m := by
      change ∀ᶠ m in atTop, ∀ ⦃n⦄, n ∈ s → n ∈ box m
      apply (s.eventually_all).mpr
      intro n _
      simp only [box,Fintype.mem_piFinset,mem_range]
      exact Filter.eventually_all.mpr fun i => eventually_gt_atTop _
    exact he.mono fun _ hs => sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => k n)
  · intro b hb
    exact le_of_tendsto h (Eventually.of_forall fun m => hb (Set.mem_range_self (box m)))

def excitation (w : ι → ℝ) (n : ι → ℕ) : ℝ := ∑ i, (n i:ℝ)*w i

def partition (w : ι → ℝ) (t : ℝ) : ℝ := ∏ i, (1 - exp (-t*w i))⁻¹

variable {w : ι → ℝ} {t : ℝ}

theorem occupation_sum (hw : ∀ i, 0 < w i) (ht : 0 < t) :
    HasSum (fun n : ι → ℕ => exp (-t * excitation w n)) (partition w t) := by
  have he (i : ι) := hasSum_geometric_of_lt_one (exp_pos (-t*w i)).le
    (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) (hw i)))
  have e := hasSum_pi (fun i k => pow_nonneg (exp_pos (-t*w i)).le k) he
  unfold partition
  convert e using 1
  ext n
  rw [excitation,mul_sum,exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [← exp_natCast_mul]
  ring_nf

/-- Injection may omit noninvariant states. It is required on states
with multiplicity, even at degenerate energies. -/
structure Dominated (S : HeatSpectrum) (w : ι → ℝ) where
  index : ℕ → ι → ℕ
  inj : Function.Injective index
  energy : ∀ n, excitation w (index n) ≤ S.level n - S.level 0

theorem Dominated.bound {S : HeatSpectrum} (h : Dominated S w)
    (hw : ∀ i, 0 < w i) (ht : 0 < t) : S.Q t ≤ partition w t := by
  have e := occupation_sum hw ht
  rw [← e.tsum_eq]
  exact (S.summable_shift ht).tsum_le_tsum_of_inj h.index h.inj
    (fun _ _ => (exp_pos _).le) (fun n =>
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left (h.energy n) (by linarith))) e.summable

end KSVacuum.Oscillator
