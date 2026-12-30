import KSVacuum.CoverKernelLayerAmplitude
import KSVacuum.WeakMicroAction
import KSVacuum.WeakGaussianInitial

/-!
# The starting integral and its scalar on the selected microscopic response grid
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical Quaternion
namespace KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun

open Physical Mesh RunPlan TreeChart
open Uneven.Slab.Elliptic Uneven.Slab

open Weak.Gaussian
variable {N l l₀ k m n j : ℕ} {hm : 1 < m} {x c ρ α B δ D : ℝ}
  {g : Weak.Split m hm N x} (a : ScheduledRun g l n j) [NeZero N]
  (v : Mesh.MicroSlice.Parameters m c)

def fineAction (σ : ℝ) (Ω : GroupQ) : Weak.Coordinates.Space (NeZero.pos N) (Fin (l*(n*m^j))) → ℝ :=
  let p : 0 < n*m^j := Nat.mul_pos a.plan.n_pos (pow_pos a.plan.m_pos j)
  let : NeZero (l*(n*m^j)) := ⟨(Nat.mul_pos a.plan.l_pos p).ne'⟩
  let U := a.plan.microscopic v.time le_rfl v.rate v.small
  insertPin (NeZero.pos N) (Plan.manuscript m hm N).2 p σ (c*g.b/x) x
    (Twisted.F (NeZero.pos N) U.D (x/N) Ω)

def logInitial (N l₀ m n j : ℕ) [NeZero N] (hm : 1 < m) (x c : ℝ) :=
  microLog (NeZero.pos N) (Plan.manuscript m hm N).2 x (c/N) (c*(x/N)) l₀ (n*m^j)

include a in
omit [NeZero N] in
theorem clock_step (c : ℝ) (hx : 0 < x) : c*g.b/x = (n*m^j:ℕ)*(c/N) := by
  rw [← a.last_spacing,spacing,Nat.cast_mul,Nat.cast_pow]
  field_simp

theorem initial_amplitude (hx : 0 < x) (q : MicroEuler.Short ρ) (d : c < ρ)
    (σ : ℝ) (e : l = k*l₀) (Ω : GroupQ) :
    Weak.amplitude (NeZero.pos N) hm l (c*g.b/x) σ Ω =
      exp (k * logInitial N l₀ m n j hm x c) * mass (a.fineAction v σ Ω) := by
  have p := Nat.mul_pos a.plan.n_pos (pow_pos a.plan.m_pos j)
  let : NeZero (l*(n*m^j)) := ⟨(Nat.mul_pos a.plan.l_pos p).ne'⟩
  have h := Weak.Gaussian.Micro.microscopic_action (n := l*(n*m^j)) (NeZero.pos N)
    (Plan.manuscript m hm N).2 Ω v.time le_rfl v.rate v.small q d
      (a.plan.microscopic v.time le_rfl v.rate v.small).D hx
  have t : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  exact h.initial hx (div_pos v.time t) (mul_pos v.time (div_pos hx t))
    a.plan.l_pos p (a.clock_step c hx) σ e

end KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun
