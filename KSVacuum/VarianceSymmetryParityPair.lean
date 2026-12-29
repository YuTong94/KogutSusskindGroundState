import KSVacuum.VarianceSymmetryTime

/-!
# The cover rows repeat after two time layers
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k n m l N M T : ℕ} (P : Mesh k N M T n m l)

variable (s : ∀ τ, P.time.axis.t τ = τ*k) (o : Linearized.Ordinary P.time)
include s o in
theorem paired_axis : P.time.axis.Repeats 2 (2*k) := by
  constructor
  · intro τ
    rw [s,s,Nat.cast_mul]
    ring
  intro τ a
  rw [o,o,s,s,Nat.cast_mul]
  ring

def pairedTime (a : P.time.axis.Repeats 2 (2*k)) : Mesh k N M (2*k) n m 2 :=
  ⟨P.east,P.north,⟨P.time.axis,a,P.time.short,dvd_refl _,P.time.large⟩⟩

theorem paired_tiling (a : P.time.axis.Repeats 2 (2*k)) : MeshTiling (P.pairedTime a) P := by
  obtain ⟨u,hu⟩ := P.time.even
  have e := (repeat_period a u).knot 0
  rw [← hu,P.time.periodic.knot] at e
  have b : T = 2*k*u := by exact_mod_cast add_left_cancel e
  exact ⟨⟨dvd_refl _,dvd_refl _,P.time.even⟩,⟨dvd_refl _,dvd_refl _,⟨u,b⟩⟩,rfl,rfl,rfl⟩

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c B β γ α J A : ℝ}
    {D : Responses g f c} {G : Entries} (w : Window k)
variable (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
    (grid : CompleteGrid g f c B β) (hc : 0 < c) (g₀ : RepeatingClassical N M 1 G)
variable (s₀ : Series.Admissible G α A) (p : 0 < α) (lγ : 0 < γ)
    (cells : Assignment D γ J (8192*B))
variable (t : ClassicalSymmetry G) (bB : 0 < B) (g₁ : RepeatingLower N M 1 G)
attribute [local irreducible] totalCost supplementCost forceLimit tolerance
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
include q₁ q₂ grid hc g₀ s₀ p lγ cells t bB g₁

include s o in
theorem cover_paired (size : FitsWindow n m l (depthAt w α A γ J B)) :
    RepeatingOutputs n m 2 (P.coverEntries w α A γ J B D G) := by
  let : NeZero k := ⟨by have := P.time.large; omega⟩
  let u : ParentTiling N M 1 N M (2*k) := ⟨dvd_refl _,dvd_refl _,one_dvd _⟩
  exact (P.paired_tiling (P.paired_axis s o)).deck_limit w q₁ q₂ grid hc (g₀.tiled u)
    s₀ p lγ cells t bB (g₁.tiled u) size

end KSVacuum.Haar.Forest.Rect.Mesh
