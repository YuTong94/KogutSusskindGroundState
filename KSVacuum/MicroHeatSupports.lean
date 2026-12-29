import KSVacuum.MicroHeatPartial
import KSVacuum.MicroHeatExpansion

/-!
# One-coordinate lower supports for comparison on a product domain
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf
variable {I A : Type}

/-- The auxiliary test agrees whenever the untouched coordinate lies in its domain.
Clipping the other coordinates is allowed and requires no derivatives there. -/
structure Supports [TopologicalSpace A] (D : Set (LinkField I)) (e : I)
    (F G : A → LinkField I → ℝ) : Prop where
  continuous : ∀ u, Continuous (F u)
  below : ∀ u Y, G u Y ≤ F u Y
  agree : ∀ u X, X ∈ D → ∀ Y, Y e = X e → G u Y = F u Y
  smooth : ∀ u X, LinkSmooth (G u ∘ plug e X)
  lap : Continuous (Function.uncurry (fun u => lapAt e (G u)))

variable [Fintype I] [PseudoMetricSpace A] [CompactSpace A] {D : Set (LinkField I)}
  {e : I} {F G : A → LinkField I → ℝ} (h : Supports D e F G)

def linkRate (e : I) (G : A → LinkField I → ℝ) (u : A) (Y : LinkField I) :=
  lapAt e (G u) Y / 2

include h

omit [Fintype I] [CompactSpace A] in
theorem Supports.rate : Continuous (Function.uncurry (linkRate e G)) := h.lap.div_const 2

omit [Fintype I] [CompactSpace A] in
theorem Supports.plug_lap :
    Continuous (Function.uncurry (fun z : A × LinkField I => lapOne (G z.1 ∘ plug e z.2))) := by
    have m : Continuous (fun x : (A × LinkField I) × GroupQ =>
        (x.1.1,plug e x.1.2 x.2)) :=
      continuous_fst.fst.prodMk
        ((plug_continuous e).comp (continuous_fst.snd.prodMk continuous_snd))
    have k := h.lap.comp m
    change Continuous (fun x : (A × LinkField I) × GroupQ =>
      lapOne (G x.1.1 ∘ plug e x.1.2) x.2)
    simpa only [Function.comp_def,Function.uncurry,lapAt,plug_twice,plug_self] using k

theorem Supports.expand {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u X, X ∈ D → ∀ Y, Y e = X e →
      F u Y + t * (linkRate e G u Y - ε) ≤ heatAverage t (X e) (F u ∘ plug e Y) := by
  let f := fun z : A × LinkField I => G z.1 ∘ plug e z.2
  filter_upwards [heat_expansion (f := f) (fun z => h.smooth z.1 z.2) h.plug_lap hε,
    Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with t ht hz
  intro u X hx Y hy
  have v := (abs_le.mp (ht (u,Y) (Y e))).1
  simp only [f,Function.comp_apply,plug_id,h.agree u X hx Y hy] at v
  rw [← hy]
  refine le_trans (b := heatAverage t (Y e) (G u ∘ plug e Y)) ?_ ?_
  · unfold linkRate lapAt
    linarith only [v]
  have d : Continuous (F u ∘ plug e Y) := (h.continuous u).comp
    ((plug_continuous e).comp (show Continuous (fun q : GroupQ => (Y,q)) from
      continuous_const.prodMk continuous_id))
  have a : Integrable (fun q => oneLink t (Y e) q * (G u ∘ plug e Y) q) probability :=
    int_compact ((oneLink_left hz.1 (Y e)).mul (h.smooth u Y).continuous)
  have b : Integrable (fun q => oneLink t (Y e) q * (F u ∘ plug e Y) q) probability :=
    int_compact ((oneLink_left hz.1 (Y e)).mul d)
  apply integral_mono a b
  exact fun q => mul_le_mul_of_nonneg_left (h.below u _)
    (oneLink_pos hz.1 hz.2.le _ _).le

end KSVacuum.Physical.PW.Micro
