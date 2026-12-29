import KSVacuum.MicroHeatSupports

/-!
# First-order lower estimate after all free links have moved
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

variable {I A : Type} [Fintype I] [PseudoMetricSpace A] [CompactSpace A]
  {D : Set (LinkField I)} {F : A → LinkField I → ℝ} {ε : ℝ}

theorem free_mono_affine {s : Finset I} {t : ℝ} {X : LinkField I} {f g r : LinkField I → ℝ}
    (m : t ∈ Set.Ioo (0:ℝ) 1) (c : Continuous f) (d : Continuous g) (k : Continuous r)
    (b : |freePartial s t X r - r X| ≤ ε/2)
    (a : ∀ Y, f (splice s X Y) + t*(r (splice s X Y) - ε/2) ≤ g (splice s X Y)) :
    freePartial s t X f + t*(r X - ε) ≤ freePartial s t X g := by
  have v : Continuous (fun Z => f Z + t*(r Z - ε/2)) :=
    c.add (continuous_const.mul (k.sub continuous_const))
  refine le_trans ?_ (freePartial_mono m.1 m.2.le v d a)
  rw [freePartial_affine m.1 c k]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by linarith only [(abs_le.mp b).1]) m.1.le)

theorem free_insert_given {e : I} {R : A → LinkField I → ℝ}
    (c : ∀ u, Continuous (F u)) (r : Continuous (Function.uncurry R))
    {s : Finset I} (x : e ∉ s) (hε : 0 < ε)
    (support : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u X, X ∈ D → ∀ Y, Y e = X e →
      F u Y + t*(R u Y - ε/2) ≤ heatAverage t (X e) (F u ∘ plug e Y)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u X, X ∈ D →
      freePartial s t X (F u) + t * (R u X - ε) ≤
        freePartial (insert e s) t X (F u) := by
  filter_upwards [support,freePartial_uniform r s (half_pos hε),
    Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with t a b m
  intro u X hx
  have d : Continuous (R u) :=
    r.comp (show Continuous (fun Y : LinkField I => (u,Y)) from
      continuous_const.prodMk continuous_id)
  rw [freePartial_insert m.1 (c u)]
  refine free_mono_affine m (c u)
    (heatOnLink_continuous m.1 (c u) (X e) e) d (b u X) ?_
  intro Y
  exact a u X hx (splice s X Y) (by simp [splice,x])

theorem Supports.free_insert {e : I} {G : A → LinkField I → ℝ} (h : Supports D e F G)
    {s : Finset I} (x : e ∉ s) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u X, X ∈ D →
      freePartial s t X (F u) + t * (linkRate e G u X - ε) ≤
        freePartial (insert e s) t X (F u) :=
  free_insert_given h.continuous h.rate x hε (h.expand (half_pos hε))

variable {G : I → A → LinkField I → ℝ} (h : ∀ e, Supports D e F (G e))
include h

theorem partial_lower (s : Finset I) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u X, X ∈ D →
      F u X + t * ((∑ e ∈ s, linkRate e (G e) u X) - ε) ≤ freePartial s t X (F u) := by
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro u X _
    rw [freePartial_empty ht,sum_empty]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (le_of_lt ht) (sub_nonpos.mpr hε.le))
  | @insert e s x ih =>
    filter_upwards [ih (half_pos hε),(h e).free_insert x (half_pos hε)] with t b c
    intro u X hx
    rw [sum_insert x]
    linarith only [b u X hx,c u X hx]

theorem free_lower (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u X, X ∈ D →
      F u X + t * ((∑ e, lapAt e (G e u) X)/2 - ε) ≤
        ∫ Y, freeDensity t X Y * F u Y ∂lawField I := by
  filter_upwards [partial_lower h univ hε] with t ht
  intro u X hx
  have d (Y : LinkField I) : splice univ X Y = Y := by funext i; simp [splice]
  simpa only [linkRate,freePartial,d,sum_div] using ht u X hx

end KSVacuum.Physical.PW.Micro
