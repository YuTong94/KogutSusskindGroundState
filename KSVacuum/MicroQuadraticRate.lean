import KSVacuum.MicroQuadraticSmooth

/-!
# Differentiation of the time derivative in the Banach space of continuous paths
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p w : ℝ → C(I,E)} {P W : C(I,E)}

theorem eval_variation (d : HasDerivAt p P 0) (t : I) :
    HasDerivAt (fun x => p x t) (P t) 0 :=
  (ContinuousMap.evalCLM ℝ t : C(I,E) →L[ℝ] E).hasFDerivAt.comp_hasDerivAt 0 d

theorem endpoint_variation {u : ℝ → E} {U : E} (d : HasDerivAt p P 0)
    (t : I) (a : HasDerivAt u U 0) (b : ∀ᶠ x in 𝓝 (0:ℝ), p x t = u x) : P t = U :=
  (eval_variation d t).unique (a.congr_of_eventuallyEq b)

variable [CompleteSpace E]

theorem rate_variation (d : HasDerivAt p P 0) (e : HasDerivAt w W 0)
    (v : ∀ᶠ x in 𝓝 (0:ℝ), Rate (p x) (w x)) : Rate P W := by
  have a : HasDerivAt (fun x => position (p x 0) (w x)) (position (P 0) W) 0 :=
    ((constantL ℝ).hasFDerivAt.comp_hasDerivAt 0 (eval_variation d 0)).add
      ((integralL ℝ).hasFDerivAt.comp_hasDerivAt 0 e)
  have m : P = position (P 0) W := d.unique (a.congr_of_eventuallyEq
    (v.mono fun _ k => k.recover))
  exact m.symm ▸ position_rate (P 0) W

variable {f : ℝ → RealPath N M} {F : RealPath N M}

theorem edge_variation (d : HasDerivAt f F 0) (t : I) (e : SpatialEdge N M) :
    HasDerivAt (fun x => f x t e) (F t e) 0 :=
  hasDerivAt_pi.mp (eval_variation d t) e

end KSVacuum.Physical.MicroEuler
