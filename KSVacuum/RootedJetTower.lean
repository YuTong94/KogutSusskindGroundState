import KSVacuum.RootedJetComparison
import KSVacuum.RootedJetCopied

/-!
# Lifting operators on nested replicas with a common cover parent map
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T n m l k : ℕ} {β E μ C : ℝ}
  (x v : Energy.Lattice) (i a : Series.Slot)

abbrev repeatAt (m j : ℕ) := m * replicaFactor j
abbrev repeatedSite (n m l j : ℕ) := Vert (repeatAt n j) (repeatAt m j) (repeatAt l j)
abbrev repeatedEdge (n m l j : ℕ) := Edge (repeatAt n j) (repeatAt m j) (repeatAt l j)

theorem nestedTiling (n m l : ℕ) {j r : ℕ} (h : j ≤ r) :
    ParentTiling (repeatAt n j) (repeatAt m j) (repeatAt l j)
      (repeatAt n r) (repeatAt m r) (repeatAt l r) := by
  have a : replicaFactor j ∣ replicaFactor r := mul_dvd_mul (pow_dvd_pow 2 h) (dvd_refl 4)
  exact ⟨Nat.mul_dvd_mul_left _ a,Nat.mul_dvd_mul_left _ a,Nat.mul_dvd_mul_left _ a⟩

structure LiftTower (N M T n m l : ℕ) where
  pitch : ℕ
  parent : Energy.Lattice → Energy.Lattice
  owner : ∀ j, repeatedSite N M T j → repeatedSite n m l j
  lift : ∀ j, (repeatedEdge n m l j → Color) →ₗ[ℝ] (repeatedEdge N M T j → ℍ)
  projects : ∀ j x, owner j (project _ _ _ x) = project _ _ _ (parent x)
  copies : ∀ {j r} (e : j ≤ r),
    CopiesLift (nestedTiling N M T e) (nestedTiling n m l e) (lift j) (lift r)

namespace LiftTower
variable (τ : LiftTower N M T n m l)

def matrix (j : ℕ) (x : Energy.Lattice) := boxMatrix (τ.lift j) j (τ.parent x) x

def limitRow (x : Energy.Lattice) (i a : Series.Slot) :=
  limUnder atTop (fun j => τ.matrix j x i a)

def Bounds (β E : ℝ) := ∀ j, CurlBound τ.pitch β E (τ.owner j) (τ.lift j)

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable {τ : LiftTower N M T n m l}
  (h : τ.Bounds β E) (p : 0 < μ) (q : μ ≤ β/2/2/2)
  (z : rowBase E μ ≤ C)

include h p q

theorem matrix_close {j r : ℕ} (e : j ≤ r) (b : slotDistance (τ.parent x) a ≤ j) :
    |τ.matrix j x i a - τ.matrix r x i a| ≤
      exp (-μ*j) * (exp (μ*slotDistance x i/τ.pitch) *
        (Local.amplitude (rowBase E μ) τ.pitch * (1+(slotDistance x i:ℝ))^2)) :=
  CopiesLift.compare _ _ _ _ _ _ (replica_fits j) e b p.le q
    (τ.projects r x) (h j).skew (h r) (τ.copies e)

theorem converges :
    Tendsto (fun j => τ.matrix j x i a) atTop (𝓝 (τ.limitRow x i a)) := by
  have t : Tendsto (fun j : ℕ => -μ * (j:ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos p)
  have y (b : ℝ) : Tendsto (fun j : ℕ => exp (-μ*j)*b) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using (Real.tendsto_exp_atBot.comp t).mul_const b
  apply stabilize_limit (y (exp (μ*slotDistance x i/τ.pitch) *
    (Local.amplitude (rowBase E μ) τ.pitch * (1+(slotDistance x i:ℝ))^2)))
  filter_upwards [eventually_ge_atTop (slotDistance (τ.parent x) a)] with j b
  exact (eventually_ge_atTop j).mono fun _ e => matrix_close x i a h p q e b

include z in
theorem rows : SlotRows C μ τ.pitch x (τ.parent x) (τ.limitRow x) :=
  SlotRows.limit (fun i a => converges x i a h p q)
    (Eventually.of_forall fun j =>
      (h j).rows p.le q (τ.parent x) x (replica_fits j) (τ.projects j x) z)

end LiftTower

end KSVacuum.Haar.Forest.Rect.Mesh
