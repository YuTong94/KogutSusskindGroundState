import KSVacuum.RegularUpperFaces

/-!
# A single threshold violation in the original microscopic field
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}

variable {δ κ P V₀ : ℝ} {D₀ : ℕ → ℝ}

namespace GridRun
variable (t : GridRun X Y c B β n)
  {ν : Measure (t.level 0).Links} [IsFiniteMeasure ν]
  {D : Set (t.level 0).Links}

def failed (z : ℕ → ℝ) (ρ : ℝ) (i : ℕ) (b : i ≤ n) (f : (t.level i).Face) :=
  {x | threshold ρ (z i) < (t.level i).faceAngle (t.historyField i b x) f}

theorem failed_measurable (b : i ≤ n) (f : (t.level i).Face) :
    MeasurableSet (t.failed z ρ i b f) :=
  t.historyField_measurable b
    (isOpen_lt continuous_const ((t.level i).faceAngle_continuous f)).measurableSet

def FaceBound (z : ℕ → ℝ) (ρ κ : ℝ) (ν : Measure (t.level 0).Links) :=
  ∀ i, ∀ b : i ≤ n, ∀ f, ν.real (t.failed z ρ i b f) ≤ Scales.tail κ (z i)

variable (s : t.Spacings z) (p : 0 < z 0) (hρ : 0 < ρ)
include s p hρ

theorem failed_of_rejected (b : i ≤ n) {x : (t.level 0).Links}
    (f : x ∉ t.passes z ρ i b) :
    ∃ j : Fin (i+1), ∃ a, x ∈ t.failed z ρ j ((Nat.le_of_lt_succ j.isLt).trans b) a := by
  by_contra! e
  refine f fun j hj => ⟨(threshold_pos hρ (t.positive s p (hj.trans b))).le,?_⟩
  intro y a d
  exact le_of_not_gt (e ⟨j,Nat.lt_succ_of_le hj⟩ (y,a,d))

/-- Failure after testing through an earlier scale costs at most a sum of
specified-face failure probabilities, even with an additional arbitrary event. -/
theorem rejected (b : i ≤ n)
    (h : ∀ j, ∀ k : j ≤ i, ∀ a, ν.real (D ∩ t.failed z ρ j (k.trans b) a) ≤ D₀ j) :
    ν.real (D ∩ (t.passes z ρ i b)ᶜ) ≤
      ∑ j ∈ Finset.range (i+1), 9 * (t.level j).sites * D₀ j := by
  let E (j : Fin (i+1)) (a : (t.level j).Face) :=
    D ∩ t.failed z ρ j ((Nat.le_of_lt_succ j.isLt).trans b) a
  have f : D ∩ (t.passes z ρ i b)ᶜ ⊆ ⋃ j, ⋃ a, E j a := by
    rintro x ⟨u,v⟩
    obtain ⟨j,a,w⟩ := t.failed_of_rejected s p hρ b v
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨a,u,w⟩⟩
  refine (measureReal_mono f).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun j => 9 * (t.level j).sites * D₀ j)]
  refine sum_le_sum fun j _ => (measureReal_iUnion_fintype_le _).trans ?_
  refine (sum_le_sum (s := univ) (fun a _ => h j (Nat.le_of_lt_succ j.isLt) a)).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,GridLevel.Face,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,GridLevel.sites]
  ring

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
