import KSVacuum.SlabPositiveSum

/-!
# Weighted changes of the real stencil maps including the unequal first lengths
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t ε δ : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {ω : ZMod N × ZMod N → ℝ} {σ : ZMod m × ZMod m → ℝ} {β : ℝ}

def Across (g f : AxisMap k) (ω : ZMod N × ZMod N → ℝ) (σ : ZMod m × ZMod m → ℝ)
    (β : ℝ) :=
  ∀ i x, (PlaneGrid N).d x (anchor g f N i) ≤ 4*k → |σ i - ω x| ≤ 4*β

omit [NeZero m] [NeZero N] in
theorem Across.neg (e : Across g f ω σ β) : Across g f (-ω) (-σ) β := by
  intro i x h
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
  exact e i x h

variable (e : Across g f ω σ β) (hp : 0 ≤ β) (hu : 4*β ≤ 1)
include h p' e hp hu

set_option maxHeartbeats 120000 in
theorem averages_change :
    Changes (exponential ω) (exponential σ) (M g f N m) (24*β) := by
  rw [show 24*β = 6*(4*β) by ring]
  apply positive_matrix_change (M_norm h p') (by positivity)
  intro x i
  change ‖(exp (σ i):ℂ) * M g f N m (scaleMap (-ω) x) i - M g f N m x i‖ ≤ _
  rw [M_kernel,M_kernel,M_kernel]
  exact positive_sum_change (kernel2 g f false false i) (kernel2_nonneg g f false false i) x (σ i) ω hu
    (fun z hz => e _ _ (kernel2_support hz))

set_option maxHeartbeats 120000 in
theorem readout_change :
    Changes (exponential (fun i : Fin 3 × ZMod N × ZMod N => ω i.2))
      (exponential (fun i => σ i.2)) (L g f N m) (24*β) := by
  rw [show 24*β = 6*(4*β) by ring]
  apply positive_matrix_change (L_norm h p') (by positivity)
  rintro x ⟨j,i⟩
  change ‖(exp (σ i):ℂ) * L g f N m (scaleMap (fun t => -ω t.2) x) (j,i)
    - L g f N m x (j,i)‖ ≤ _
  rw [L_kernel,L_kernel,L_kernel]
  exact positive_sum_change
    (kernel2 g f (decide (j = 0)) (decide (j = 1)) i)
    (kernel2_nonneg g f (decide (j = 0)) (decide (j = 1)) i) (fun z => x (j,z)) (σ i) ω hu
    (fun z hz => e _ _ (kernel2_support hz))

theorem average_both :
    Both (spatialWeight ω σ).point (spatialWeight ω σ).scalar (M g f N m) (24*β) := by
  refine ⟨averages_change h p' e hp hu,?_⟩
  change Changes (exponential ω).flip (exponential σ).flip _ _
  rw [exponential_flip,exponential_flip]
  exact averages_change h p' e.neg hp hu

set_option maxHeartbeats 110000 in
theorem readout_both :
    Both (spatialWeight ω σ).field (spatialWeight ω σ).link (L g f N m) (24*β) := by
  refine ⟨readout_change h p' e hp hu,?_⟩
  change Changes (exponential (fun i : Fin 3 × ZMod N × ZMod N => ω i.2)).flip
    (exponential (fun i : Fin 3 × ZMod m × ZMod m => σ i.2)).flip (L g f N m) (24*β)
  rw [exponential_flip,exponential_flip]
  simpa only [Pi.neg_def] using readout_change h p' e.neg hp hu

end KSVacuum.Uneven.Slab
