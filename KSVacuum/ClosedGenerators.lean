import KSVacuum.ConcreteCutoff
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Closedness of the strong infinitesimal generators

The group law transports a derivative at zero to every time.
Convergence of the derivatives at zero then gives uniform convergence
on the whole time line by isometry.
-/

noncomputable section
open Filter Topology
namespace KSVacuum.Physical
open Haar

variable {N : ℕ} {hn : 0 < N} {i : Generator N} {v w : Hilbert N}

theorem orbit_derivative (h : HasDerivAt (orbit hn i v) w 0) (t : ℝ) :
    HasDerivAt (orbit hn i v) (orbit hn i w t) t := by
  let L := (flow hn i t).toContinuousLinearMap.restrictScalars ℝ
  have p : HasDerivAt (L ∘ orbit hn i v) (orbit hn i w t) 0 :=
    L.hasFDerivAt.comp_hasDerivAt _ h
  have r : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id' t).sub_const t
  have q := p.scomp_of_eq t r (sub_self t).symm
  have e : L ∘ orbit hn i v ∘ (fun s : ℝ => s-t) = orbit hn i v := by
    funext s
    change flow hn i t (orbit hn i v (s-t)) = _
    rw [← orbit_add_time,add_sub_cancel]
  rw [one_smul,Function.comp_assoc,e] at q
  exact q

theorem uniform_orbits {u : ℕ → Hilbert N} (h : Tendsto u atTop (𝓝 v)) (hn : 0 < N)
    (i : Generator N) :
    TendstoUniformly (fun n => orbit hn i (u n)) (orbit hn i v) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n h' t
  rw [orbit,orbit,(flow hn i t).isometry.dist_eq,dist_comm]
  exact h'

theorem generator_closed {u z : ℕ → Hilbert N} (hu : Tendsto u atTop (𝓝 v))
    (hz : Tendsto z atTop (𝓝 w)) (hd : ∀ n, HasDerivAt (orbit hn i (u n)) (z n) 0) :
    HasDerivAt (orbit hn i v) w 0 := by
  simpa only [orbit_zero] using hasDerivAt_of_tendstoUniformly (uniform_orbits hz hn i)
    (f := fun n => orbit hn i (u n)) (Eventually.of_forall fun n => orbit_derivative (hd n))
    ((uniform_orbits hu hn i).tendsto_at) 0

end KSVacuum.Physical
