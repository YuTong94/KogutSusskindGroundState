import KSVacuum.WeakTerminalFields
import KSVacuum.ChartDensity
import KSVacuum.RestrictedAction
import KSVacuum.SampledTrace

/-!
# Gauge invariance of the pin and the exact winding cutoff
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

variable {M : ℕ} (r : Plan L M) (δ x α : ℝ)

def rowGauge (g : Vertex L n → GroupQ) (j : Fin n) : Gauge L := fun v => (g (j,v))⁻¹

theorem spatial_act (U : Terminal L n) (g : Vertex L n → GroupQ) (j : Fin n) :
    Terminal.spatial hl (act hl U g) j =
      gauge (Physical.frame hl (rowGauge g j)) (Terminal.spatial hl U j) := by
  unfold Terminal.spatial
  rw [← transform_field]
  congr 1
  funext i
  change (g (j,i.1))⁻¹ * U (j,i.1,some i.2) * g (j,Haar.target hl i) =
    (g (j,i.1))⁻¹ * U (j,i.1,some i.2) * ((g (j,Haar.target hl i))⁻¹)⁻¹
  rw [inv_inv]

theorem tilt_act (U : Terminal L n) (g : Vertex L n → GroupQ) :
    Terminal.tilt hl r δ x α (act hl U g) = Terminal.tilt hl r δ x α U := by
  unfold Terminal.tilt Terminal.cost
  congr 3
  apply Finset.sum_congr rfl
  intro j _
  rw [spatial_act,r.pin_gauge _ (isFrame hl _) (frame_periodic hl _)]

def passes := Weak.cuts r (Terminal.spatial hl (n := n)) x

theorem passes_meas : MeasurableSet (passes hl r x (n := n)) :=
  cuts_measurable _ (Terminal.randomLinks hl) _

theorem passes_act (U : Terminal L n) (g : Vertex L n → GroupQ) :
    act hl U g ∈ passes hl r x ↔ U ∈ passes hl r x := by
  change (∀ j i, ‖r.period Smoothing.profile (Terminal.spatial hl (act hl U g) j) i - 1‖ ≤ x^η)
    ↔ ∀ j i, ‖r.period Smoothing.profile (Terminal.spatial hl U j) i - 1‖ ≤ x^η
  refine forall_congr' fun j => forall_congr' fun i => ?_
  rw [spatial_act,r.period_gauge _ (isFrame hl _) (frame_periodic hl _),
    twist_dist_one (isFrame hl _)]

theorem sampled (Ω : GroupQ) (z : Space hl (Fin n)) :
    Terminal.cost hl r δ x α (edge hl Ω z) = sampledPin r α δ x (Coordinates.spatial hl z) := by
  simp only [Terminal.cost,sampledPin,edge_space]

variable {x} {J : ℝ} (D : RestrictedAction (Bond L n) x J) (b : ℝ)

def Recognized : Prop := ∀ (Ω : GroupQ) (z : Space hl (Fin n)), edge hl Ω z ∈ D.good ↔
  (∀ j v, roundDistance (plaquette (expLinks (Coordinates.spatial hl z j) 1) v) ≤ b^η) ∧
  (∀ j v i, roundDistance (mixedFace (expLinks (Coordinates.spatial hl z j) 1)
    (expLinks (Coordinates.spatial hl z (finRotate n j)) 1)
    (timeExp (temporal hl z j) (twist Ω j)) v i) ≤ b^η)

theorem domain_iff (recog : Recognized hl D b) (Ω : GroupQ) (z : Space hl (Fin n))
    (a : principal hl z) : z ∈ domain hl r (finRotate n) (twist Ω) b x ↔
      edge hl Ω z ∈ D.good ∧ edge hl Ω z ∈ passes hl r x := by
  rw [recog Ω z]
  have e : edge hl Ω z ∈ passes hl r x ↔ ∀ j i, ‖r.period Smoothing.profile
      (expLinks (Coordinates.spatial hl z j) 1) i - 1‖ ≤ x^η := by
    simp only [passes,Weak.cuts,Set.mem_ofPred_eq,edge_space]
  rw [e]
  exact ⟨fun h => ⟨⟨h.2.spatial,h.2.mixed⟩,h.2.winding⟩,
    fun h => ⟨a,h.1.1,h.1.2,h.2⟩⟩

end KSVacuum.Weak.TerminalChart
