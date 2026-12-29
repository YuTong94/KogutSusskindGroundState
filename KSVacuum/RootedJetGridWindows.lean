import KSVacuum.RootedJetGridLeading
import KSVacuum.RootedJetGridBudget

/-!
# A single exponent for a finite set of allowed blocking windows
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}
variable {n i j l : ℕ} (t : GridRun X Y c B β n)
open Finset
open Linearized
variable {W : Finset (Σ k : ℕ, Window k)} {ρ τ H : ℝ}
  {U V : GridLevel X Y c B β} (h : GridMove U V)

def GridMove.windowData : Σ k : ℕ, Window k := ⟨h.k,h.w⟩

def GridRun.Uses (W : Finset (Σ k : ℕ, Window k)) : Prop :=
  ∀ i, ∀ e : i < n, (t.move i e).windowData ∈ W

def standardWindows (m : ℕ) (hm : 0 < m) : Finset (Σ k : ℕ, Window k) :=
  (Icc m (m^2)).attach.image fun r => ⟨r.1,window (hm.trans_le (mem_Icc.mp r.2).1)⟩

theorem mem_standardWindows {m k : ℕ} (hm : 0 < m) (l : m ≤ k) (u : k ≤ m^2) :
    (⟨k,window (hm.trans_le l)⟩ : Σ k : ℕ, Window k) ∈ standardWindows m hm :=
  mem_image.mpr ⟨⟨k,mem_Icc.mpr ⟨l,u⟩⟩,mem_attach ..,rfl⟩

theorem finite_exponent {I : Type} (s : Finset I) (f : I → ℝ) (e : 0 < τ) :
    ∃ α, 0 < α ∧ α ≤ τ ∧ ∀ i ∈ s, 0 < f i → α ≤ f i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨τ,e,le_rfl,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨α,p,q,b⟩ := ih
    by_cases d : 0 < f a
    · refine ⟨min α (f a),lt_min p d,(min_le_left ..).trans q,?_⟩
      intro i hi v
      rcases mem_insert.mp hi with rfl|w
      · exact min_le_right ..
      exact (min_le_left ..).trans (b i w v)
    · refine ⟨α,p,q,?_⟩
      intro i hi v
      rcases mem_insert.mp hi with rfl|w
      · contradiction
      exact b i w v

attribute [local irreducible] flatExponent

/-- Select a rate before the coefficient cap or the number of levels
has been chosen. The input list may have a smaller initial rate. -/
theorem common_exponent (W : Finset (Σ k : ℕ, Window k)) (B : ℝ)
    (e : 0 < τ) (q : 0 < β) :
    ∃ α, 0 < α ∧ α ≤ τ ∧ α ≤ β/2/2/2 ∧
      ∀ {X Y : ℕ} [NeZero X] [NeZero Y] {c : ℝ} {U V : GridLevel X Y c B β}
        (h : GridMove U V), h.windowData ∈ W → h.Slow α := by
  obtain ⟨α,v,d,b⟩ := finite_exponent W
    (fun a => flatExponent a.2 (rateOf β) (matrixPrice B β) B)
    (lt_min e (show 0 < β/2/2/2 by positivity))
  refine ⟨α,v,d.trans (min_le_left ..),d.trans (min_le_right ..),?_⟩
  intro X Y _ _ c U V h r
  exact b h.windowData r h.exponent_pos

end KSVacuum.Haar.Forest.Rect.Mesh
