import KSVacuum.SlabRadial

/-!
# Identifying the spatial resolvents with the forward lattice Laplacian
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N m : ℕ} [NeZero N]
variable {a c t : ℝ}

def massiveInv (k N : ℕ) [NeZero N] (a : ℝ) :=
  radial k N (fun p => (a^2 + p^2)⁻¹)

theorem spatial_solves (ha : 0 < a) (k N : ℕ) [NeZero N] :
    Solves (G k 0 N) a (massiveInv k N a) := by
  intro x y
  have hn : (N:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne N)
  apply mul_left_cancel₀ hn
  rw [massive,mul_add, freq_grad_pair, mul_left_comm ((N:ℂ)^2), freq_pair, freq_pair]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : (a:ℂ)^2 + (fineWave k i j:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show 0 < a^2 + (fineWave k i j)^2 by positivity).ne'
  rw [massiveInv,radial_freq]
  push_cast
  field_simp
  ring

def magRoot (k N : ℕ) [NeZero N] (c t : ℝ) :=
  radial k N fun p => √(stiffness c p t)

theorem root_pair (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (x y : Nodes N) :
    (N:ℂ)^2 * ⟪magRoot k N c t x,magRoot k N c t y⟫_ℂ =
      ∑ i, ∑ j, (stiffness c (fineWave k i j) t : ℂ) * (conj (freq N x i j) * freq N y i j) := by
  rw [freq_pair]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [magRoot,radial_freq,radial_freq,map_mul,Complex.conj_ofReal]
  have e : ((√(stiffness c (fineWave k i j) t):ℝ):ℂ)^2 = (stiffness c (fineWave k i j) t:ℂ) := by
    exact_mod_cast sq_sqrt (stiffness_pos hc (fineWave_nonneg _ _ _) ht).le
  linear_combination conj (freq N x i j) * freq N y i j * e

theorem root_bound (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (x : Nodes N) :
    ‖magRoot k N c t x‖ ≤ √c * ‖x‖ := by
  have h := NeZero.pos N
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hc.le]
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^2 by positivity)
  rw [node_norm,node_norm,mul_left_comm ((N:ℝ)^2),← parseval,← parseval]
  change weight (freq N (magRoot k N c t x)) ≤ c * weight (freq N x)
  unfold weight
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [magRoot,radial_freq,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    sq_sqrt (stiffness_pos hc (fineWave_nonneg _ _ _) ht).le]
  exact mul_le_mul_of_nonneg_right (stiffness_bounds hc (fineWave_nonneg _ _ _) ht).2 (sq_nonneg _)

end KSVacuum.Uneven.Slab
