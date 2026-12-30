import KSVacuum.WeakMaxwellMatrixIso

/-!
# Transport of the vertex gauge action and the electric flows on the two L² spaces
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox.Fundamental

open UniformGap.MatrixModel Haar
open scoped ComplexConjugate InnerProductSpace
variable {N m : ℕ}

theorem transport_preserves {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y) (h : MeasurePreserving e μ ν)
    {A : X → X} {B : Y → Y} (a : MeasurePreserving A μ μ)
    (t : ∀ x, e (A x) = B (e x)) : MeasurePreserving B ν ν := by
  have eq : B = e ∘ A ∘ e.symm := by
    funext y
    simp only [Function.comp_apply,t,e.apply_symm_apply]
  rw [eq]
  exact h.comp (a.comp (h.symm e))

variable [NeZero N]

theorem action_preserves (g : Sites N → SU) :
    MeasurePreserving (action g) (matrixLaw N) (matrixLaw N) := by
  obtain ⟨f,rfl⟩ := (gauges N).surjective g
  exact transport_preserves (configurations N) (configurations_law N)
    (transform_preserves (NeZero.pos N) f) (action_eq f)

def rotate (i : Generator N) (t : ℝ) (V : ConfigSU N) (e : Haar.Edge N) : SU :=
  representation (rotation (NeZero.pos N) i t e) * V e

theorem rotate_eq (i : Generator N) (t : ℝ) (U : Config N) :
    toSU (shift (NeZero.pos N) i t U) = rotate i t (toSU U) :=
  funext fun e => map_mul representation (rotation (NeZero.pos N) i t e) (U e)

theorem rotate_preserves (i : Generator N) (t : ℝ) :
    MeasurePreserving (rotate i t) (matrixLaw N) (matrixLaw N) :=
  transport_preserves (configurations N) (configurations_law N)
    (shift_preserves (NeZero.pos N) i t) (rotate_eq i t)

def pullGauge (g : Sites N → SU) : MatrixHilbert N →ₗᵢ[ℂ] MatrixHilbert N :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (action_preserves g)

def matrixFlow (i : Generator N) (t : ℝ) : MatrixHilbert N →ₗᵢ[ℂ] MatrixHilbert N :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (rotate_preserves i t)

theorem coordinates_pull (g : Gauge N) (v : Hilbert N) :
    coordinates N (pull (NeZero.pos N) g v) = pullGauge (gauges N g) (coordinates N v) :=
  pullback_commutes (configurations N) (configurations_law N)
    (transform_preserves (NeZero.pos N) g) (action_preserves _) (action_eq g) v

theorem coordinates_flow (i : Generator N) (t : ℝ) (v : Hilbert N) :
    coordinates N (flow (NeZero.pos N) i t v) = matrixFlow i t (coordinates N v) :=
  pullback_commutes (configurations N) (configurations_law N)
    (shift_preserves (NeZero.pos N) i t) (rotate_preserves i t) (rotate_eq i t) v

def matrixOrbit (i : Generator N) (v : MatrixHilbert N) (t : ℝ) :=
  matrixFlow i t v

theorem orbit_eq (i : Generator N) (v : Hilbert N) :
    matrixOrbit i (coordinates N v) = (coordinates N) ∘ orbit (NeZero.pos N) i v :=
  funext fun t => (coordinates_flow i t v).symm

end KSVacuum.Physical.FixedBox.Fundamental
