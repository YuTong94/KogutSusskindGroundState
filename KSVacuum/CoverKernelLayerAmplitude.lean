import KSVacuum.CoverKernelLayerStack
import KSVacuum.CoverKernelThermalAxes
import KSVacuum.WeakMaxwellLower
import KSVacuum.WeakGaussianStack

/-!
# The three Gaussian amplitude identities in unit quaternion coordinates
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical Quaternion
namespace KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun

open Physical Mesh RunPlan TreeChart
open Uneven.Slab.Elliptic Uneven.Slab

variable {N l m n j : ℕ} {hm : 1 < m} {x c σ α B δ D : ℝ} {g : Weak.Split m hm N x}
  (a : ScheduledRun g l n j) [NeZero N] (v : Mesh.MicroSlice.Parameters m c)

/-- The terminal action with the twist on the lifted fields and the
insertion on the observed tree sections. -/
def free (σ : ℝ) (Ω : GroupQ) : Weak.Coordinates.Space g.pos (Fin l) → ℝ :=
  let : NeZero g.L := ⟨g.pos.ne'⟩
  let : NeZero l := ⟨a.plan.l_pos.ne'⟩
  Weak.freeAction g.pos g.coarse σ (c*g.b/x) x (Twisted.F g.pos (a.matrix v) g.b Ω)

/-- Only the real Gaussian action occurs in this assertion. The same
list of cover Hessians and the same scalar are used for all closures. -/
def amplitudeLaw (p : ℕ → CircleLog.Layer α B δ D) (r : ℝ) (k : ℕ) (σ : ℝ) : Prop :=
  ∀ Ω : GroupQ, ∃ O : ℕ → CircleLog.Rotation (Fin 3),
    Weak.amplitude (NeZero.pos N) hm l (c*g.b/x) σ Ω =
      exp (k*r) * CircleLog.stack (range (j+1)) p k O * Weak.Gaussian.mass (a.free v σ Ω)

/-- The normalized integral follows by successively eliminating the free
coordinates. Only one-step identities on Lebesgue sections are needed. -/
theorem amplitude_of_steps {p : ℕ → CircleLog.Layer α B δ D} {r : ℝ} {k : ℕ}
    {X : ℕ → Type} [∀ i, MeasureSpace (X i)] [∀ i, SFinite (volume : Measure (X i))]
    (Q : GroupQ → ∀ i, X i → ℝ)
    (initial : ∀ Ω, Weak.amplitude (NeZero.pos N) hm l (c*g.b/x) σ Ω =
      exp (k*r) * Weak.Gaussian.mass (Q Ω (j+1)))
    (final : ∀ Ω, Weak.Gaussian.mass (Q Ω 0) = Weak.Gaussian.mass (a.free v σ Ω))
    (step : ∀ Ω, ∃ O : ℕ → CircleLog.Rotation (Fin 3), ∀ i < j+1,
      Nonempty (Weak.Gaussian.Reduction (p i) k (O i) (Q Ω (i+1)) (Q Ω i))) :
    a.amplitudeLaw v p r k σ := by
  intro Ω
  obtain ⟨O,h⟩ := step Ω
  refine ⟨O,?_⟩
  rw [initial,Weak.Gaussian.descend p O (Q Ω) h,final,mul_assoc]

variable {a v}

structure GaussianPair (a : ScheduledRun g l n j) (e : ScheduledRun g (2*l) n j)
    (v : Mesh.MicroSlice.Parameters m c) (hx : 0 < x) (α B δ D : ℝ) where
  blocks : a.plan.Blocks α B δ D
  micro : ℝ
  first : a.amplitudeLaw v (blocks.layers (div_pos hx (Nat.cast_pos.mpr (NeZero.pos N)))) micro 1 1
  second : e.amplitudeLaw v (blocks.layers (div_pos hx (Nat.cast_pos.mpr (NeZero.pos N)))) micro 2 1
  half : e.amplitudeLaw v (blocks.layers (div_pos hx (Nat.cast_pos.mpr (NeZero.pos N)))) micro 2 (1/2)

end KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun
