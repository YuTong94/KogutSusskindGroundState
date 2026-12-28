import KSVacuum.GaugeLift

/-!
# Differentiating the lifted gauge coefficients

Only the first axis acts on the gauge coordinates. Its derivatives
are the lifts of the vertex generators. The ordinary electric
Poincaré inequality can therefore be used on each coefficient.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace KSVacuum.Physical
open Haar Axis

variable {N : ℕ} (hn : 0 < N) (e : Hilbert N)

theorem coeff_orbit (i : Vertex N) (v : Hilbert N) (t : ℝ) :
    orbit hn (x,i) (coeffWave hn e v) t =
      coeffWave hn e (pull hn (turnAt hn i t) v) := by
  apply Lp.ext
  refine (orbit_value hn (x,i) t (gaugeCoeff hn e v)).trans ?_
  refine EventuallyEq.trans ?_ (wave_value (gaugeCoeff hn e (pull hn (turnAt hn i t) v))).symm
  apply Eventually.of_forall
  intro U
  change ⟪e,pull hn (turnAt hn i t * readGauge U) v⟫_ℂ = ⟪e,pull hn (readGauge U) (pull hn (turnAt hn i t) v)⟫_ℂ
  rw [pull_mul]

theorem coeff_stationary (i : Vertex N) (v : Hilbert N) :
    orbit hn (y,i) (coeffWave hn e v) = fun _ => coeffWave hn e v := by
  apply orbit_stationary
  intro t U
  have k : readGauge (shift hn (y,i) t U) = readGauge U := by
    funext s
    change rotation hn (y,i) t (s,x) * U (s,x) = U (s,x)
    rw [inactive hn _ _ (by simp [edgeOf]),one_mul]
  change ⟪e,pull hn (readGauge _) v⟫_ℂ = ⟪e,pull hn (readGauge U) v⟫_ℂ
  rw [k]

theorem coeff_hasDeriv (i : Vertex N) (v : States hn .full) :
    HasDerivAt (orbit hn (x,i) (coeffWave hn e v.val)) (coeffWave hn e (vertexD hn i v)) 0 := by
  have k : orbit hn (x,i) (coeffWave hn e v.val) = (coeffWave hn e).restrictScalars ℝ ∘
      (fun t => pull hn (turnAt hn i t) v.val) := funext (coeff_orbit hn e i v.val)
  rw [k]
  exact ((coeffWave hn e).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _
    (vertex_derivative hn i v)

def coeffState (v : States hn .full) : States hn .full :=
  ⟨coeffWave hn e v.val,by
    rintro ⟨a,i⟩
    cases a with
    | x => exact (coeff_hasDeriv hn e i v).differentiableAt
    | y =>
      rw [coeff_stationary]
      exact differentiableAt_const _⟩

theorem coeff_energy (v : States hn .full) :
    casimir (coeffState hn e v) = ∑ i, ‖coeffWave hn e (vertexD hn i v)‖^2 := by
  rw [casimir,← axis_sum]
  have k (i : Vertex N) : partialD hn .full (y,i) (coeffState hn e v) = 0 := by
    change deriv (orbit hn (y,i) (coeffWave hn e v.val)) 0 = 0
    rw [coeff_stationary,deriv_const']
  have l (i : Vertex N) : partialD hn .full (x,i) (coeffState hn e v) =
      coeffWave hn e (vertexD hn i v) := (coeff_hasDeriv hn e i v).deriv
  simp [k,l]

theorem coeff_floor (v : States hn .full) (h : v.val ∈ (invariant hn)ᗮ) :
    3/4 * ‖coeffWave hn e v.val‖^2 ≤ ∑ i, ‖coeffWave hn e (vertexD hn i v)‖^2 := by
  have k := Poly.poincare (coeffState hn e v) (coeff_zero hn e h)
  rw [coeff_energy] at k
  exact k

end KSVacuum.Physical
