import KSVacuum.CoverKernelCompactObservePair
import KSVacuum.CoverKernelCompactBandProof

/-!
# The second stopping theorem from finite band comparisons
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open Physical Microscopic Projection FixedStop RunPlan
namespace MicroSlice.Parameters.Cutoffs.Sample

variable {m N J : ℕ} {c x₀ X x ρ : ℝ} {p : Parameters m c}
  {s : p.Cutoffs x₀ X J ρ} (a : s.Sample N x) [NeZero N]
variable {G : Entries} {S : ℝ} (g : a.Starts G S)
  (hN : 2 ≤ N) (hm : 1 < m)
local notation "z₀" => spacing m (firstPitch m N) (x/N)
local notation "ν₀" => fineLaw hN hm a.positive (le_refl 0)
  (Slices.micro_pos (N := N) p.time) 2 a.lift.inside
local notation "e₀" => ends (hm := hm) hN a.positive
  (Slices.micro_pos (N := N) p.time) a.time (a.lift.duration a.positive)
  (a.accept_measurable ρ)
variable {D d : ℝ} (u : 0 ≤ D) (v : 0 < d) (r : ρ ≤ 1)

theorem reading (W : ℕ → ℕ) :
    Nonempty (Reading e₀ (s.costs u v) (a.stages g r W 0 (Nat.zero_le _))) := by
  obtain ⟨o,eo⟩ := a.action g hN hm s.regular le_rfl (le_max_right ..)
  obtain ⟨b,eb⟩ := a.action g hN hm s.tight r (le_max_left ..)
  refine ⟨⟨a.observe W,a.observe_measurable W,a.charge G S,s.pathError,p.tracePrice X s.z,
    le_rfl,le_rfl,a.accept 1,a.accept_measurable 1,a.interval g hN hm,b,o,?_,?_⟩⟩
  · apply Filter.Eventually.of_forall
    intro y
    rw [eb]
    exact a.decode_pair hN hm W y
  apply Filter.Eventually.of_forall
  intro y
  rw [eo]
  have h := a.decode_pair hN hm W y
  exact Prod.ext h.1 h.2

private theorem pair_measurable (κ : Type) [Fintype κ] :
    MeasurableEq ((κ → GroupQ) × (κ → GroupQ)) := by infer_instance

variable (tight : ρ ≤ strict CoarseFrame.constant)
  (frame : 400*s.z ≤ ρ * floorLength x₀ c ^ 2)
include tight frame in
theorem second (h : a.BandProof g r D d) : s.Second a hN hm (s.costs u v) := by
  obtain ⟨W,⟨t⟩⟩ := a.template g r u v tight frame h
  obtain ⟨b⟩ := a.reading g hN hm u v r W
  let : ∀ i : ℕ, Fintype (a.frameRun.BandIndex W i) := fun i => by
    unfold GridRun.BandIndex Band.Index
    infer_instance
  let : ∀ i : ℕ, MeasurableEq
      ((a.frameRun.BandIndex W i → GroupQ) × (a.frameRun.BandIndex W i → GroupQ)) :=
    fun i => pair_measurable _
  exact ⟨a.accept ρ,a.accept_measurable ρ,a.rare hN hm,⟨t.reference b⟩⟩

end MicroSlice.Parameters.Cutoffs.Sample

end KSVacuum.Haar.Forest.Rect.Mesh
