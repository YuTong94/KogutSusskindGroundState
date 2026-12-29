import KSVacuum.VarianceSymmetryParityPrediction

/-!
# Time-period independence of the averaged physical tensors and their scalar per layer
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k n m l N M T l' T' : ℕ} (P : Mesh k N M T n m l) (Q : Mesh k N M T' n m l')

open Linearized Uneven

theorem axis_ext {k : ℕ} {f g : AxisMap k} (x : f.t = g.t) (y : f.pos = g.pos) : f = g := by
  cases f
  cases g
  cases x
  cases y
  rfl

theorem time_axis_unique (s : ∀ τ, P.time.axis.t τ = τ*k) (o : Ordinary P.time)
    (s' : ∀ τ, Q.time.axis.t τ = τ*k) (o' : Ordinary Q.time) :
    P.time.axis = Q.time.axis := by
  apply axis_ext
  · funext τ
    rw [s,s']
  funext τ a
  rw [o,o',s,s']

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
  [NeZero l'] [NeZero T']
variable {d X Y : ℕ} {g f : AxisMap d} {c B β γ α J A z : ℝ}
    {D : Responses g f c} {G : Entries} (w : Window k)

def layerScalar (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (G : Entries) (z : ℝ) :=
  P.coverScalar w α A γ J B D G z / l

theorem coverScalar_linear (D : Responses g f c) (G : Entries) (z : ℝ) :
    P.coverScalar w α A γ J B D G z = l * P.layerScalar w α A γ J B D G z := by
  rw [layerScalar,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne l))]

theorem parityEntries_omitted (D : Responses g f c) (G : Entries) {j r : ℕ}
    (b : ¬(Local.Listed j r ∧ (j,r) ≠ (0,2))) :
    P.parityEntries w α A γ J B D G j r = 0 := by
  funext v q
  simp only [parityEntries,parityMean,parityEntry,slideEntry,coverEntries,limitEntries,ite_eq_right b,
    add_zero,zero_div,Pi.zero_apply]

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit

theorem parity_time (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
    (grid : CompleteGrid g f c B β) (hc : 0 < c)
    (g₀ : RepeatingClassical N M 1 G) (g₁ : RepeatingLower N M 1 G)
    (s₀ : Series.Admissible G α A) (p : 0 < α) (lγ : 0 < γ)
    (cells : Assignment D γ J (8192*B)) (t : ClassicalSymmetry G) (bB : 0 < B)
    (s₁ : LowerSymmetry G)
    (size : FitsWindow n m l (depthAt w α A γ J B))
    (size' : FitsWindow n m l' (depthAt w α A γ J B))
    (hz : 0 < z) (uz : z ≤ 1)
    (a : P.east.axis = Q.east.axis) (b : P.north.axis = Q.north.axis)
    (s : ∀ τ, P.time.axis.t τ = τ*k) (o : Ordinary P.time)
    (s' : ∀ τ, Q.time.axis.t τ = τ*k) (o' : Ordinary Q.time) :
    P.parityEntries w α A γ J B D G = Q.parityEntries w α A γ J B D G ∧
    P.layerScalar w α A γ J B D G z = Q.layerScalar w α A γ J B D G z ∧
    Q.coverScalar w α A γ J B D G z = l' * P.layerScalar w α A γ J B D G z := by
  let u := layerTiling N M T
  let v := layerTiling N M T'
  obtain ⟨x,y⟩ := P.time_consistency Q w q₁ q₂ grid hc (g₀.tiled u) s₀ p lγ cells t bB
    (g₁.tiled u) s₁ size (g₀.tiled v) (g₁.tiled v) size' hz uz a b (P.time_axis_unique Q s o s' o')
  have h : P.layerScalar w α A γ J B D G z = Q.layerScalar w α A γ J B D G z := by
    rw [layerScalar,layerScalar,div_eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne l))
      (Nat.cast_ne_zero.mpr (NeZero.ne l')),mul_comm _ (l':ℝ),mul_comm _ (l:ℝ)]
    exact y
  exact ⟨congrArg parityMean x,h,by rw [h]; exact Q.coverScalar_linear w D G z⟩

end KSVacuum.Haar.Forest.Rect.Mesh
