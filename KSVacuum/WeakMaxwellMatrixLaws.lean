import KSVacuum.WeakMaxwellMatrixBlocks

/-!
# The gauge action and product law of the spatial SU(2) matrices
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox.Fundamental

open UniformGap.MatrixModel Haar
open scoped ComplexConjugate

variable {N m : ℕ}

abbrev matrixLaw (N : ℕ) := Haar.product (probability.map representation) (Haar.Edge N)

def configurations (N : ℕ) : Config N ≃ᵐ ConfigSU N where
  toFun := toSU
  invFun V e := representation.symm (V e)
  left_inv U := funext fun e => representation.symm_apply_apply (U e)
  right_inv V := funext fun e => representation.apply_symm_apply (V e)
  measurable_toFun := (product_law N).measurable
  measurable_invFun := Measurable.of_eval fun e =>
    topology.2.measurable.comp (measurable_pi_apply e)

theorem configurations_law (N : ℕ) :
    MeasurePreserving (configurations N) (law N) (matrixLaw N) :=
  product_law N

def gauges (N : ℕ) : Gauge N ≃ (Sites N → SU) :=
  Equiv.arrowCongr (Equiv.refl _) representation.toEquiv

variable [NeZero N] (hm : 1 < m)

def action (g : Sites N → SU) (V : ConfigSU N) (e : Haar.Edge N) :=
  g e.1 * V e * (g (Haar.target (NeZero.pos N) e))⁻¹

theorem action_eq (g : Gauge N) (U : Config N) :
    toSU (transform (NeZero.pos N) g U) = action (gauges N g) (toSU U) :=
  funext (gauge_action g U)

theorem pin_invariant (g : Sites N → SU) (V : ConfigSU N) :
    pinMatrix hm (action g V) = pinMatrix hm V := by
  obtain ⟨h,rfl⟩ := (gauges N).surjective g
  obtain ⟨U,rfl⟩ := (configurations N).surjective V
  change pinMatrix hm (action (gauges N h) (toSU U)) = pinMatrix hm (toSU U)
  rw [← action_eq,pin_toSU,pin_toSU,pin_transform]

def face (V : ConfigSU N) (p : Sites N) : Mat :=
  let A := lifted V
  let v := liftSite p
  (A v .x * A (move v .x 1) .y) * star (A v .y * A (move v .y 1) .x)

def magneticSum (V : ConfigSU N) :=
  ∑ p, (2 - (face V p).trace.re)

theorem magnetic_toSU (U : Config N) :
    magneticSum (toSU U) = UniformGap.plaquettes N U :=
  (plaquettes_eq U).symm

end KSVacuum.Physical.FixedBox.Fundamental
