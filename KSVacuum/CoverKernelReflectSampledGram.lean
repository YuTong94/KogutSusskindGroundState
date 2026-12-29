import KSVacuum.CoverKernelReflectCovariance
import KSVacuum.MicroHeatLimitBounds

/-!
# Positivity of the continuous sampled magnetic kernel
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

theorem Gram.pointwise {Ω : Type} {K : ℕ → Ω → Ω → ℝ} {F : Ω → Ω → ℝ}
    (h : ∀ n, Gram (K n)) (e : ∀ x y, Tendsto (fun n => K n x y) atTop (𝓝 (F x y))) :
    Gram F := by
  intro I _ x
  let A (n : ℕ) := Matrix.of fun i j => K n (x i) (x j)
  have t : Tendsto A atTop (𝓝 (Matrix.of fun i j => F (x i) (x j))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => e (x i) (x j)
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto t (Eventually.of_forall fun n => h n I x)

theorem Gram.field_square {I : Type} [Fintype I] {K : FieldKernel I}
    (c : Continuous (uncurry K)) (s : ∀ x y, K x y = K y x) : Gram (fieldChain K K) := by
  let w (p) : C(LinkField I,ℝ) := ⟨K p,field_left c p⟩
  let f (p) := ContinuousMap.toLp 2 (lawField I) ℝ (w p)
  have e (p q : LinkField I) : fieldChain K K p q = ⟪f p,f q⟫_ℝ := by
    rw [fieldChain,L2.inner_def]
    apply integral_congr_ae
    have a (x) : ⇑(f x) =ᵐ[lawField I] w x := ContinuousMap.coeFn_toLp _ _
    filter_upwards [a p,a q] with z j k
    rw [j,k,Real.inner_apply]
    simp only [w,ContinuousMap.coe_mk,s z q]
  rw [show fieldChain K K = (fun x y => ⟪f x,f y⟫_ℝ) from funext fun x => funext (e x)]
  exact Gram.pairing f

variable {N M : ℕ} [NeZero N] [NeZero M] {a s : ℝ}
  (ha : 0 < a) (hs : 0 < s) (small : 36*(a*s) ≤ 1)
include ha hs small

theorem sampled_kernel :
    Kernel (kernelLimit a s (@spatialPotential N M _ _)) := by
  refine ⟨fun P Q => (spatial_positive ha hs small P Q).le,spatial_continuous ha hs small,?_⟩
  apply Gram.pointwise (K := fun n => dyadicKernel a spatialPotential n s)
  · intro n
    cases n with
    | zero =>
      rw [dyadic_zero,← physical_bare ha hs (by linarith only [small])]
      exact (bare_kernel _ _).gram
    | succ n =>
      rw [dyadic_succ]
      exact Gram.field_square (dyadic_continuous ha (half_pos hs) spatialPotential_continuous n)
        (dyadic_symm _ _ _ n)
  exact fun P Q => (spatial_limit ha hs small).tendsto_at (P,Q)

theorem sampled_twist (A B : Layer N M) (g : Frames N M) :
    kernelLimit a s spatialPotential (twist g A) (twist g B) =
      kernelLimit a s spatialPotential A B :=
  congrArg (fun f : ℕ → ℝ => limUnder atTop f)
    (funext fun n => dyadic_twist ha hs (by linarith only [small]) n A B g)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
