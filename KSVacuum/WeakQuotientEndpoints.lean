import KSVacuum.CoverKernelLayerMass
import KSVacuum.CoverKernelLayerInitial
import KSVacuum.CoverKernelLayerPin

/-!
# The endpoint masses of the scheduled pinned Gaussian reductions
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun

open Physical Mesh RunPlan TreeChart
open Weak Weak.Gaussian Hodge
variable {N l m n j : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
  (a : ScheduledRun g l n j) [NeZero N] (v : Mesh.MicroSlice.Parameters m c)

theorem amount_zero (σ : ℝ) (Ω : GroupQ) :
    (a.plan.sheet v.time le_rfl v.rate v.small 0).amount g.pos a.plan.l_pos
      g.coarse l 1 g.b σ (c*g.b/x) x Ω = Weak.Gaussian.mass (a.free v σ Ω) := by
  let : NeZero g.L := ⟨g.pos.ne'⟩
  let : NeZero l := ⟨a.plan.l_pos.ne'⟩
  unfold Sheet.amount
  apply congrArg Weak.Gaussian.mass
  funext y
  exact congrArg (fun u => Twisted.F g.pos (a.matrix v) g.b Ω y + u)
    (planePin_one g.pos g.coarse σ (c*g.b/x) x y)

omit [NeZero N] in
theorem observed_firstSuffix (hn : 0 < N) (p : 0 < n*m^j)
    (σ δ : ℝ) (y : Coordinates.Space hn (Fin (l*(n*m^j)))) :
    linearPin a.firstSuffix σ δ x (observed hn (n := l) p y) =
      linearPin (Plan.manuscript m hm N).2 σ δ x (observed hn (n := l) p y) := by
  unfold linearPin
  apply congrArg (fun u : ℝ => σ * δ / (2*x) * u)
  exact sum_congr rfl fun i _ => by
    have h : Angular (observed hn p y i) := Coordinates.spatial_angular _ _ _
    rw [pinMass,pinMass,a.firstSuffix_B h]

theorem amount_initial (σ : ℝ) (Ω : GroupQ) :
    (a.plan.sheet v.time le_rfl v.rate v.small (j+1)).amount (NeZero.pos N)
      (Nat.mul_pos a.plan.l_pos (Nat.mul_pos a.plan.n_pos (pow_pos a.plan.m_pos j)))
      a.firstSuffix l (n*m^j) (x/N) σ (c*g.b/x) x Ω = Weak.Gaussian.mass (a.fineAction v σ Ω) := by
  let p := Nat.mul_pos a.plan.n_pos (pow_pos a.plan.m_pos j)
  let : NeZero (l*(n*m^j)) := ⟨(Nat.mul_pos a.plan.l_pos p).ne'⟩
  rw [RunPlan.sheet,Nat.sub_self]
  unfold Sheet.amount
  apply congrArg Weak.Gaussian.mass
  funext y
  let U := a.plan.microscopic v.time le_rfl v.rate v.small
  exact congrArg (fun u => Twisted.F (NeZero.pos N) U.D (x/N) Ω y + u)
    ((planePin_observed (NeZero.pos N) a.firstSuffix p σ (c*g.b/x) x y).trans
      (a.observed_firstSuffix (NeZero.pos N) p σ (c*g.b/x) y))

end KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun
