import KSVacuum.MicroLocalAll
import KSVacuum.MicroLocalPoint
import KSVacuum.MicroLocalHigher

/-!
# Sitewise physical observables for the four transported action terms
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

def siteSource (r : ℝ) (i : ℕ) (a : SpatialSite N M) : Source N M :=
  fun x => ∑ t : Axis, edgeCoeff r i (a,t) x

def signedValue (c : ℝ) (i : ℕ) (u : ℂ) := -(c^i * u.re)

omit [NeZero T] in
theorem signed_order (r c : ℝ) (U : Edge N M T → GroupQ) (i : ℕ) (x : Vert N M T) :
    rootOrder r c U (i+1) x =
      signedValue c i (siteSource r i (x.1,x.2.1) (pointData U x.2.2 c)) := by
  rw [rootOrder,signedValue,siteSource,Complex.re_sum,mul_sum]
  rfl

theorem signed_bound (u : Slab r S c) (i : ℕ) (x y : ℂ) :
    |signedValue c i x - signedValue c i y| ≤ ‖x-y‖ := by
  rw [signedValue,signedValue,neg_sub_neg,← mul_sub,abs_mul,abs_sub_comm,
    ← Complex.sub_re,abs_of_nonneg (pow_nonneg u.time.le i)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ u.time.le (u.small.le.trans u.short.unit))).trans (Complex.abs_re_le_norm _)

theorem site_tame (d : Decomposition r k p C i) (a : SpatialSite N M) :
    Tame r k p a (2*C) (siteSource r i a) := by
  have b := Tame.sum (S := univ) (b := fun t : Axis => edgeCoeff r i (a,t))
    (a := a) (fun t _ => d.edge (a,t)) d.pos
  rwa [card_univ,show Fintype.card Axis = 2 by decide,Nat.cast_ofNat] at b

variable {n m l : ℕ} [NeZero n] [NeZero m] {j : ℕ}

omit [NeZero T] in
theorem site_parallel (d : Coherent r k p C i)
    (h : ParentTiling n m l N M T) (fit : FitsWindow n m l (4*j)) (a : SpatialSite N M) :
    Parallel h j r k p a (2*C) (siteSource r i (downSite h a)) (siteSource r i a) := by
  have b := Parallel.sum (S := univ) (u := fun t : Axis => edgeCoeff r i (downSite h a,t))
    (w := fun t : Axis => edgeCoeff r i (a,t)) (a := a)
    (h := h) (j := j) (fun t _ => d.two h fit (a,t)) d.one.pos
  rw [card_univ,show Fintype.card Axis = 2 by decide,Nat.cast_ofNat] at b
  exact b

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
