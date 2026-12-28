import KSVacuum.FineGrid

/-!
# The exact microscopic events used by the insertion refinement
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Quaternion
namespace KSVacuum.Physical
open Haar Weak Oscillator TimeRing
set_option maxHeartbeats 160000

variable {N L M m n k : ℕ} {x c α δ t : ℝ} {hm : 1 < m} {q : Threshold}
  {p : Constants m q c} {g : Split m hm N x}

namespace Microscopic

variable (d : Size N) (g : Split m hm N x) (hx : 0 < x)
  (hδ : 0 < c*g.b/x) (hn : 2 ≤ n)
local notation "R₀" => Sigma.snd (Plan.manuscript m hm N)
local notation "H₀" => Problem.bare (unitBox d hm hx)


local notation "a₀" => Plan.nominal R₀ (x/N)

def passes (n : ℕ) : Set (SampleSpace g n) :=
  {z | ∀ j, ∀ k ∈ (R₀).inputs, g.L < k →
    Curvature ((R₀).atSize (field d.pos (z.1 j)) k) ((a₀ k)^η)}

theorem plane_random (j : Fin n) :
    RandomLinks (fun z : SampleSpace g n => field d.pos (z.1 j)) :=
  fun v i => (random d.pos v i).comp ((measurable_pi_apply j).comp measurable_fst)

theorem passes_measurable : MeasurableSet (passes d g n) := by
  unfold passes
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      ((plane_random d g j).exact_at R₀ k).test _

theorem passes_tested {z : SampleSpace g n} (h : z ∈ passes d g n) (j : Fin n) :
    Tested R₀ g.L x (field d.pos (z.1 j)) := by
  intro k hk hl v
  have u := g.grid.spacing k hk
  exact (h j k hk hl v).trans (Real.rpow_le_rpow u.1.le u.2 (by unfold η; norm_num))

def Tail (p : Constants m q c) (j : Fin n) :=
  ∀ k ∈ (R₀).inputs, g.L ≤ k → ∀ v : Sites k,
    (measure d g hx hδ n).real (Weak.test R₀ a₀
      (fun z : SampleSpace g n => field d.pos (z.1 j)) k v) ≤
    (measure d g hx hδ n).real Set.univ * Scales.tail p.a (a₀ k)

include hn in
theorem slice_of_tail (ht : 0 < t) (e : t = n*(c*g.b/x)) (j : Fin n)
    (a : Tail d g hx hδ p j) : SliceTails d p g hx ht := by
  dsimp only [SliceTails]
  intro k hk hl v
  have y := a k hk hl v
  rw [mass d g hx hδ hn,← e] at y
  have u := one_plane d g hx hδ hn ht e j
  change ((H₀).sliceLaw ht).real _ ≤ _
  rw [← u.map_eq,Measure.real,Measure.map_apply u.measurable
    ((random d.pos).site_test R₀ a₀ k v)]
  exact y

end Microscopic
end KSVacuum.Physical
