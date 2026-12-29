import KSVacuum.MicroEulerSmall
import KSVacuum.MicroEulerPolynomial

/-!
# Analytic Dirichlet branch for independent complex face weights
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]

abbrev Input (N M : ℕ) := Field N M × Field N M × Weight N M

def iteration (a : Input N M) := update a.1 a.2.1 (force a.2.2)

def admissibleSet (N M : ℕ) [NeZero N] [NeZero M] (r : ℝ) : Set (Input N M) :=
  {a | ‖a.1‖ < outer-1 ∧ ‖a.2.1-a.1‖ < r/4 ∧ ‖a.2.2‖ < r^2}

def motion (r : ℝ) (a : Input N M) := speed a.1 a.2.1 (force a.2.2) r

def orbit (r : ℝ) (a : Input N M) := arc a.1 a.2.1 (force a.2.2) r

variable {r : ℝ} {a : Input N M}

theorem admissibleSet_open : IsOpen (admissibleSet N M r) := by
  have h : IsOpen {x : Input N M | ‖x.1‖ < outer-1} :=
    isOpen_lt (by fun_prop) continuous_const
  have b : IsOpen {x : Input N M | ‖x.2.1-x.1‖ < r/4} :=
    isOpen_lt (by fun_prop) continuous_const
  have v : IsOpen {x : Input N M | ‖x.2.2‖ < r^2} :=
    isOpen_lt (by fun_prop) continuous_const
  exact h.inter (b.inter v)

theorem iteration_smooth :
    ContDiff ℂ ω (Function.uncurry (@iteration N M _ _)) := by
  unfold Function.uncurry iteration
  exact update_smooth (n := ω) (N := N) (M := M) (P := Input N M × Path N M) (A := fun x : Input N M × Path N M => x.1.1)
    (B := fun x => x.1.2.1) (ν := fun x => x.1.2.2) (v := Prod.snd)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

variable (s : Small r) (h : a ∈ admissibleSet N M r)
include s h

theorem iteration_inside : Inside (iteration a) r :=
  inside_force s h.2.2.le h.1.le h.2.1.le

theorem motion_bound : ‖motion r a‖ < r := selected_norm (iteration_inside s h)

theorem orbit_solves : Solves a.1 a.2.1 (force a.2.2) (orbit r a) (motion r a) :=
  selected_solves (iteration_inside s h)

theorem motion_smooth : ContDiffAt ℂ ω (motion r) a := by
  have w : ∀ᶠ x in 𝓝 a, Inside (iteration x) r :=
    (admissibleSet_open.eventually_mem h).mono fun _ g => iteration_inside s g
  exact branch_smooth (by simp) w iteration_smooth.contDiffAt

theorem orbit_smooth : ContDiffAt ℂ ω (orbit r) a :=
  ((constantL ℂ (E := Field N M)).contDiff.contDiffAt.comp a contDiffAt_fst).add
    ((integralL ℂ (E := Field N M)).contDiff.contDiffAt.comp a (motion_smooth s h))

theorem analytic_solution : AnalyticAt ℂ (fun x => (orbit r x,motion r x)) a :=
  ((orbit_smooth s h).prodMk (motion_smooth s h)).analyticAt

end KSVacuum.Physical.MicroEuler
