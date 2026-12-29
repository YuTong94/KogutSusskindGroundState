import KSVacuum.MicroLocalSchwarz

/-!
# Restriction of two complex configurations to a common near field
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {f g : Source N M} {a : SpatialSite N M} {D p : ℝ}
variable {n : ℕ}

def splice (a : SpatialSite N M) (n : ℕ) (x y : Input N M) : Input N M :=
  ((fun e => if NearSite a n e.1 then x.1 e else y.1 e),
    (fun e => if NearSite a n e.1 then x.2.1 e else y.2.1 e),
    fun z => if NearSite a n z then x.2.2 z else y.2.2 z)

omit [NeZero N] [NeZero M] in
theorem splice_agree (x y : Input N M) (a : SpatialSite N M) (n : ℕ) :
    Agree a n x (splice a n x y) := by
  constructor <;> intro e h <;> simp only [splice,ite_eq_left h]

theorem Box.splice_mem (b : Box r k x) (c : Box r k y) (a : SpatialSite N M) (n : ℕ) :
    Box r k (splice a n x y) := by
  constructor
  · apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans b.left)).mpr
    intro e
    by_cases h : NearSite a n e.1
    · simp only [splice,ite_eq_left h]
      exact (norm_le_pi_norm _ e).trans b.left
    simp only [splice,ite_eq_right h]
    exact (norm_le_pi_norm _ e).trans c.left
  · apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans b.gap)).mpr
    intro e
    by_cases h : NearSite a n e.1
    · simp only [splice,Pi.sub_apply,ite_eq_left h]
      exact (norm_le_pi_norm (x.2.1-x.1) e).trans b.gap
    simp only [splice,Pi.sub_apply,ite_eq_right h]
    exact (norm_le_pi_norm (y.2.1-y.1) e).trans c.gap
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans b.face)).mpr
  intro z
  by_cases h : NearSite a n z
  · simp only [splice,ite_eq_left h]
    exact (norm_le_pi_norm _ z).trans b.face
  simp only [splice,ite_eq_right h]
  exact (norm_le_pi_norm _ z).trans c.face

structure CloseOn (a : SpatialSite N M) (n : ℕ) (D : ℝ) (x y : Input N M) : Prop where
  nonneg : 0 ≤ D
  left : ∀ e : SpatialEdge N M, NearSite a n e.1 → ‖x.1 e-y.1 e‖ ≤ D
  right : ∀ e : SpatialEdge N M, NearSite a n e.1 → ‖x.2.1 e-y.2.1 e‖ ≤ D
  face : ∀ z, NearSite a n z → ‖x.2.2 z-y.2.2 z‖ ≤ D

theorem CloseOn.norm_splice (d : CloseOn a n D x y) :
    ‖splice a n x y - y‖ ≤ D := by
  rw [Prod.norm_def,Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg d.nonneg).mpr ?_)
    (max_le ((pi_norm_le_iff_of_nonneg d.nonneg).mpr ?_)
      ((pi_norm_le_iff_of_nonneg d.nonneg).mpr ?_))
  · intro e
    by_cases h : NearSite a n e.1
    · simpa [splice,h] using d.left e h
    simpa [splice,h] using d.nonneg
  · intro e
    by_cases h : NearSite a n e.1
    · simpa [splice,h] using d.right e h
    simpa [splice,h] using d.nonneg
  intro z
  by_cases h : NearSite a n z
  · simpa [splice,h] using d.face z h
  simpa [splice,h] using d.nonneg

end KSVacuum.Physical.MicroEuler.Locality
