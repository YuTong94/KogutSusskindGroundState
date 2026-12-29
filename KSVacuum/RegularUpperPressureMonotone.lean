import KSVacuum.RegularUpperPressureSpectrum
import KSVacuum.RegularUpperPressureApprox

/-!
# Monotonicity of the normalized cyclic integral and its split limit
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Matrix
namespace MicroSlice
variable {Ω : Type} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable {M : ℕ} [NeZero M]

variable [CompactSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  {N : ℕ} [NeZero N]

theorem Kernel.root_anti {K : Ω → Ω → ℝ} (h : Kernel K) (d : M ≤ N) :
    cycle μ N (fun _ => K) ^ (1/(N:ℝ)) ≤ cycle μ M (fun _ => K) ^ (1/(M:ℝ)) := by
  refine le_of_tendsto_of_tendsto
    ((power_tendsto μ N h).rpow_const (.inr (by positivity)))
    ((power_tendsto μ M h).rpow_const (.inr (by positivity))) ?_
  exact Eventually.of_forall fun n =>
    trace_root_anti (atom_gram μ (planeApprox Ω n) h) (NeZero.pos M) d

theorem split_power {K : Ω → Ω → ℝ} (h : Kernel K)
    (d : M ≤ N) (r : ℕ) [NeZero r] :
    cycle μ (N*r) (fun _ => K) ^ (1/(N:ℝ)) ≤
      cycle μ (M*r) (fun _ => K) ^ (1/(M:ℝ)) := by
  have w := h.root_anti μ (Nat.mul_le_mul_right r d)
  have p (t : ℕ) [NeZero t] :
      (1/((t*r : ℕ):ℝ)) * r = 1/(t:ℝ) := by
    have hr : (r:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
    have ht : (t:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne t
    push_cast
    field_simp
  have a (k : ℕ) [NeZero k] : 0 ≤ cycle μ k (fun _ => K) :=
    integral_nonneg fun x => prod_nonneg fun i _ => h.nonneg (x i) (x (i+1))
  have f := rpow_le_rpow (rpow_nonneg (a _) _) w (Nat.cast_nonneg r)
  rw [← rpow_mul (a _),← rpow_mul (a _),p,p] at f
  exact f

omit [NeZero M] [NeZero N] in
theorem split_root_limit {x y : ℝ} {f g : ℕ → ℝ}
    (fx : Tendsto f atTop (𝓝 x)) (gy : Tendsto g atTop (𝓝 y))
    (e : ∀ n, g n ^ (1/(N:ℝ)) ≤ f n ^ (1/(M:ℝ))) :
    y ^ (1/(N:ℝ)) ≤ x ^ (1/(M:ℝ)) :=
  le_of_tendsto_of_tendsto (gy.rpow_const (.inr (by positivity)))
    (fx.rpow_const (.inr (by positivity))) (Eventually.of_forall e)

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
