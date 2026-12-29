import KSVacuum.Hamiltonian

/-!
# Unpinned Kogut–Susskind form in the units of UniformGap
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical InnerProductSpace Quaternion
namespace KSVacuum.Physical.UniformGap

variable {m N : ℕ} [NeZero N] {x : ℝ}

/-- The physical form domain lies in the gauge-invariant subspace of
the complex space of square-integrable functions for product Haar law. -/
abbrev Domain (N : ℕ) [NeZero N] := States (NeZero.pos N) .physical

/-- One term per plaquette with the fundamental trace normalized by tr(1) = 2. -/
def plaquettes (N : ℕ) [NeZero N] (U : Config N) :=
  ∑ v : Sites N, (2 - fundTrace (plaquette (field (NeZero.pos N) U) (liftSite v)))

/-- The form of equation (1), with spacing a = x/N. -/
def quadratic (N : ℕ) [NeZero N] (x : ℝ) (v : Domain N) :=
  casimir v / 2 + 2 / (x / (N:ℝ))^2 * expectation (plaquettes N) v.val

def E₀ (N : ℕ) [NeZero N] (x : ℝ) := Variational.first (quadratic N x)
def E₁ (N : ℕ) [NeZero N] (x : ℝ) := Variational.second (quadratic N x)

theorem gauge_fixed (v : Domain N) (g : Gauge N) :
    pull (NeZero.pos N) g v.val = v.val := fixed v g

theorem magnetic_part (v : Hilbert N) :
    expectation (mag (NeZero.pos N)) v = 2*(N:ℝ)^2 * expectation (plaquettes N) v := by
  rw [expectation,expectation,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  rw [mag,mul_assoc]
  rfl

/-- At zero pin strength the auxiliary blocking parameter drops out.
The earlier Hamiltonian was expressed in units of the inverse side length. -/
theorem quadratic_eq (hm : 1 < m) (hx : 0 < x) (v : Domain N) :
    quadratic N x v = form (NeZero.pos N) hm .physical x 0 v / x := by
  rw [quadratic,form,zero_mul,add_zero,magnetic_part]
  have n : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  field_simp

end KSVacuum.Physical.UniformGap
