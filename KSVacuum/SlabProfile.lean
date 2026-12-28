import KSVacuum.SlabGradientWeight

/-!
# The exponential profile at the physical output spacing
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

def profile (k : ℕ) (β : ℝ) (z x : ZMod N × ZMod N) :=
  β / k * (PlaneGrid N).d z x

def coarseProfile (g f : AxisMap k) (β : ℝ) (z : ZMod N × ZMod N) (i : ZMod m × ZMod m) :=
  profile k β z (anchor g f N i)

def weights (g f : AxisMap k) (β : ℝ) (z : ZMod N × ZMod N) (m : ℕ) [NeZero m] :=
  spatialWeight (profile k β z) (coarseProfile g f β z (m := m))

omit [NeZero N] in
theorem profile_bound (z x y : ZMod N × ZMod N) (hp : 0 ≤ β) :
    |profile k β z x - profile k β z y| ≤ β / k * (PlaneGrid N).d x y := by
  have a := (PlaneGrid N).tri z x y
  have b := (PlaneGrid N).tri z y x
  rw [(PlaneGrid N).flip y x] at b
  rw [profile,profile,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ β / k)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

omit [NeZero N] in
theorem profile_edge (k : ℕ) (z : ZMod N × ZMod N) (hp : 0 ≤ β) :
    Edge k (profile k β z) β := by
  intro x y h
  apply (profile_bound z x y hp).trans
  exact mul_le_of_le_one_right (by positivity) (by rw [Hessian.Grid.d]; exact_mod_cast h : (PlaneGrid N).d x y ≤ 1)

omit [NeZero m] [NeZero N] in
theorem profile_across (g f : AxisMap k) (z : ZMod N × ZMod N) (hp : 0 ≤ β) :
    Across g f (profile k β z) (coarseProfile g f β z (m := m)) β := by
  have hk : 0 < (k:ℝ) := by have := g.large; positivity
  intro i x e
  rw [abs_sub_comm]
  exact ((profile_bound z x _ hp).trans (mul_le_mul_of_nonneg_left e
    (by positivity : 0 ≤ β / k))).trans_eq (by field_simp)

include h p' in
theorem slow_weights (z : ZMod N × ZMod N) (hp : 0 ≤ β) (hu : 4*β ≤ 1) :
    (weights g f β z m).Slow g f (24*β) :=
  ⟨spatial_aligned .., gradient_both (by have := g.large; omega) (profile_edge k z hp) hp
    (by linarith) _,average_both h p' (profile_across g f z hp) hp hu,
    readout_both h p' (profile_across g f z hp) hp hu⟩

include h p' in
theorem coarse_profile_lower (hp : 0 ≤ β) (i j : ZMod m × ZMod m) :
    β * (PlaneGrid m).d i j ≤ coarseProfile g f β (anchor g f N i) j := by
  have hk : 0 < (k:ℝ) := by have := g.large; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (anchor_separation h p' i j)
    (by positivity : 0 ≤ β/k))
  exact le_of_eq (by field_simp)

end KSVacuum.Uneven.Slab
