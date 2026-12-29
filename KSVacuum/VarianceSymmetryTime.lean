import KSVacuum.VarianceSymmetryConsistency

/-!
# Exact independence of the cover coefficients and normalized scalar from the time period
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k n m l N M T l' T' : ℕ} (P : Mesh k N M T n m l) (Q : Mesh k N M T' n m l')

def timeRepeat (P : Mesh k N M T n m l) (u : ℕ) : Mesh k N M (T*u) n m (l*u) :=
  ⟨P.east,P.north,copiedAxis P.time u⟩

theorem time_tiling (u : ℕ) : MeshTiling P (P.timeRepeat u) :=
  ⟨⟨dvd_refl _,dvd_refl _,dvd_mul_right ..⟩,⟨dvd_refl _,dvd_refl _,dvd_mul_right ..⟩,rfl,rfl,rfl⟩

/-- Two periods of the same infinite time axis have a common direct repetition. -/
theorem time_bridge (e : P.east.axis = Q.east.axis) (f : P.north.axis = Q.north.axis)
    (g : P.time.axis = Q.time.axis) : MeshTiling Q (P.timeRepeat l') := by
  have a := (repeat_period P.time.periodic l').knot 0
  have b := (repeat_period Q.time.periodic l).knot 0
  rw [g,mul_comm l l',b] at a
  have u : T'*l = T*l' := by exact_mod_cast add_left_cancel a
  exact ⟨⟨dvd_refl _,dvd_refl _,dvd_mul_left ..⟩,
    ⟨dvd_refl _,dvd_refl _,u ▸ dvd_mul_right T' l⟩,e,f,g⟩

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
  [NeZero l'] [NeZero T']
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c B β γ α J A z : ℝ}
    {D : Responses g f c} {G : Entries} (w : Window k)
variable (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
    (grid : CompleteGrid g f c B β) (hc : 0 < c) (g₀ : RepeatingClassical N M T G)
variable (s₀ : Series.Admissible G α A) (p : 0 < α) (lγ : 0 < γ)
    (cells : Assignment D γ J (8192*B))
variable (t : ClassicalSymmetry G) (bB : 0 < B) (g₁ : RepeatingLower N M T G) (s₁ : LowerSymmetry G)
    (size : FitsWindow n m l (depthAt w α A γ J B))
    (g₀' : RepeatingClassical N M T' G) (g₁' : RepeatingLower N M T' G)
    (size' : FitsWindow n m l' (depthAt w α A γ J B))
attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
include q₁ q₂ grid hc g₀ s₀ p lγ cells t bB g₁ s₁ size g₀' g₁' size'

theorem time_consistency (hz : 0 < z) (uz : z ≤ 1)
    (a : P.east.axis = Q.east.axis) (b : P.north.axis = Q.north.axis)
    (e : P.time.axis = Q.time.axis) :
    P.coverEntries w α A γ J B D G = Q.coverEntries w α A γ J B D G ∧
    (l':ℝ) * P.coverScalar w α A γ J B D G z = (l:ℝ) * Q.coverScalar w α A γ J B D G z := by
  let u := P.time_tiling l'
  let v := P.time_bridge Q a b e
  have x := u.cover_consistency w q₁ q₂ grid hc g₀ s₀ p lγ cells t bB g₁ s₁ size hz uz
  have y := v.cover_consistency w q₁ q₂ grid hc g₀' s₀ p lγ cells t bB g₁' s₁ size' hz uz
  have c₁ : u.degree = (l' : ℝ) := by
    apply mul_right_cancel₀ (show (l:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne l))
    rw [← u.degree_time,Nat.cast_mul,mul_comm]
  have c₂ : v.degree = (l : ℝ) := by
    apply mul_right_cancel₀ (show (l':ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne l'))
    rw [← v.degree_time,Nat.cast_mul]
  exact ⟨x.1.trans y.1.symm,by rw [← c₁,← c₂,← x.2,← y.2]⟩

end KSVacuum.Haar.Forest.Rect.Mesh
