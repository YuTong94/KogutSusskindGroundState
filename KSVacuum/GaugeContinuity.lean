import KSVacuum.VertexEnergy
import KSVacuum.GaugeHamiltonian

/-!
# Continuous motion along the gauge group

The polynomial subspaces have continuous representatives. Approximation
by their projections and isometry give continuity for arbitrary L² states.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace KSVacuum.Physical
open Haar

variable {N n : ℕ} (hn : 0 < N)

theorem continuous_transform : Continuous
    (fun p : Gauge N × Config N => transform hn p.1 p.2) := by
  unfold transform reframe
  fun_prop

theorem continuous_pull_wave (f : C(Config N,ℂ)) :
    Continuous (fun g => pull hn g (wave N f)) := by
  let F : C(Gauge N × Config N,ℂ) :=
    f.comp ⟨_,continuous_transform hn⟩
  have e : (fun g => pull hn g (wave N f)) = (wave N) ∘ F.curry := by
    funext g
    apply Lp.ext
    exact ((pull_ae hn g _).trans
      ((transform_preserves hn g).quasiMeasurePreserving.ae_eq_comp (wave_value f))).trans
      (wave_value (F.curry g)).symm
  rw [e]
  exact (wave N).continuous.comp F.curry.continuous

theorem continuous_pull (v : Hilbert N) : Continuous (fun g => pull hn g v) := by
  have h : TendstoUniformly (fun n g => pull hn g (Poly.proj N n v))
      (fun g => pull hn g v) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (Poly.converges v) ε hε] with k hk g
    rw [(pull hn g).isometry.dist_eq,dist_comm]
    exact hk
  apply h.continuous
  apply Eventually.frequently
  apply Eventually.of_forall
  intro k
  obtain ⟨f,_,e⟩ := Poly.proj_member k v
  change wave N f = Poly.proj N k v at e
  rw [← e]
  exact continuous_pull_wave hn f

end KSVacuum.Physical
