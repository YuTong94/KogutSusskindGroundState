import KSVacuum.MicroLocalSite
import KSVacuum.MicroQuadraticCost
import KSVacuum.VarianceSymmetryParents

/-!
# Uniform angular derivatives of the transported part of each physical root
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Perturbed.Variance.Roots Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}
open Locality Finset
variable {i : ℕ} {k p C : ℝ}

def sourceCost (r k C : ℝ) (L : ℕ → ℝ) :=
  mixedComp (fun n => higher n (margin r (1/2) k) (2*C)) L

theorem site_cost (h : 1/2 < k) (w : Slab r S c) (d : c ≤ r/2) (e : δ ≤ S)
    (z : Decomposition r k p C i) {x : Vert N M T} {X : Edge N M T → Color}
    {L : ℕ → ℝ} (b : Costed L X (fun Y => pointData (shiftedParent 1 Y) x.2.2 c))
    (v : Curvature (shiftedParent 1 X) δ) :
    Costed (sourceCost r k C L) X (fun Y => rootOrder r c (shiftedParent 1 Y) (i+1) x) := by
  have t := site_tame z (x.1,x.2.1)
  have a := point_box w d e v x.2.2
  have q := costed_complex (x := pointData (shiftedParent 1 X) x.2.2 c)
    (f := siteSource r i (x.1,x.2.1)) (C := 2*C) (margin_pos w.short.toSmall h)
    (fun _ j => t.smooth (a.inside w.short.toSmall h j))
    (fun _ j => t.size (a.inside w.short.toSmall h j))
  have u := b.comp q
  have g := u.post Complex.reCLM (Complex.reCLM.opNorm_le_bound zero_le_one fun y => by
    rw [one_mul,Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _)
  have s := g.smul (-(c^i)) (C := 1) (by
    rw [abs_neg,abs_of_nonneg (pow_nonneg w.time.le i)]
    exact pow_le_one₀ w.time.le (w.small.le.trans w.short.unit))
  refine (s.mono (L := sourceCost r k C L) (fun n => (one_mul _).le)).replace ?_
  exact Eventually.of_forall fun Y => by
    simp only [signed_order,signedValue,Function.comp_apply,Complex.reCLM_apply,smul_eq_mul,neg_mul]

theorem root_radius {X : Edge N M T → Color} (h : ‖X‖ < min 1 (δ/12)) :
    ‖X‖ ≤ 1 ∧ Curvature (shiftedParent 1 X) δ := by
  obtain ⟨u,v⟩ := lt_min_iff.mp h
  refine ⟨u.le,(nearby_curvature (trivial N M T) (show 0 ≤ 3*‖X‖ by positivity)
    (shifted_dist (X := X))).mono ?_⟩
  linarith only [v]

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
