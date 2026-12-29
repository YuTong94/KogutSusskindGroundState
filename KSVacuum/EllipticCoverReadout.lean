import KSVacuum.EllipticCoverWindows
import KSVacuum.EllipticCascadeAxis

/-!
# The real and complex readouts on the spatial cover and their finite restrictions
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

abbrev PlaneR := ℤ → ℤ → ℝ
abbrev PlaneC := ℤ → ℤ → ℂ

def readR (g f : AxisMap k) (e a : Bool) (U : PlaneR) (i j : ℤ) :=
  g.sample e (fun z => f.sample a (U z) j) i

def readC (g f : AxisMap k) (e a : Bool) (U : PlaneC) (i j : ℤ) : ℂ :=
  ⟨readR g f e a (fun z w => (U z w).re) i j,readR g f e a (fun z w => (U z w).im) i j⟩

def spatial (g f : AxisMap k) (i : Fin 3) (U : PlaneC) (x y : ℤ) :=
  (k:ℂ) * readC g f (decide (i = 0)) (decide (i = 1)) U x y

variable {g f : AxisMap k} [NeZero m]
  (h : g.Repeats m N) (u : f.Repeats m N)

include h u in
theorem periodic_real (e a : Bool) (U : Plane N) (i j : ℤ) :
    Uneven.average g f e a N m U i j = readR g f e a (fun z w : ℤ => U z w) i j := by
  change cycle (g.read e N m (fun z => cycle (f.read a N m (U z)) j)) i = _
  simp_rw [Cascade.cover u]
  rw [Cascade.cover h]
  rfl

include h u in
theorem periodic_complex (e a : Bool) (U : CPlane N) (i j : ℤ) :
    complexify (Uneven.average g f e a N m) U i j = readC g f e a (fun z w : ℤ => U z w) i j := by
  apply Complex.ext
  · exact periodic_real h u e a (realPart U) i j
  exact periodic_real h u e a (Uneven.imaginary U) i j

include h u in
theorem periodic_spatial (i : Fin 3) (U : Fields N) (x y : ℤ) :
    Slab.L g f N m U (i,x,y) = spatial g f i (fun z w : ℤ => U (i,z,w)) x y := by
  change field m (Slab.L g f N m U) i x y = _
  rw [L_apply]
  exact congrArg ((k:ℂ) * ·) (periodic_complex h u (decide (i = 0)) (decide (i = 1))
    (field N U i) x y)

variable (s r : Pattern n) (hb : 0 < b) {σ : ℕ → ℕ} (uσ : Tendsto σ atTop atTop)
include uσ

theorem plane_limit (e a : Bool) (i j : ℤ) {F : ℕ → PlaneR} {U : PlaneR}
    (w : ∀ z v, Tendsto (fun d => F d z v) atTop (𝓝 (U z v))) :
    Tendsto (fun d => readR ((stage s b (σ d)).axis hb) ((stage r b (σ d)).axis hb) e a (F d) i j)
      atTop (𝓝 (readR (s.axis hb) (r.axis hb) e a U i j)) :=
  stage_limit s hb uσ e i (fun x => stage_limit r hb uσ a j (w x))

theorem complex_limit (e a : Bool) (i j : ℤ) {F : ℕ → PlaneC} {U : PlaneC}
    (w : ∀ z v, Tendsto (fun d => F d z v) atTop (𝓝 (U z v))) :
    Tendsto (fun d => readC ((stage s b (σ d)).axis hb) ((stage r b (σ d)).axis hb) e a (F d) i j)
      atTop (𝓝 (readC (s.axis hb) (r.axis hb) e a U i j)) :=
  by
    have h : Continuous (fun z : ℝ × ℝ => Complex.mk z.1 z.2) := by
      have eq : (fun z : ℝ × ℝ => Complex.mk z.1 z.2) =
          (fun z => (z.1:ℂ) + z.2 * Complex.I) := by
        funext z
        exact (Complex.re_add_im ⟨z.1,z.2⟩).symm
      rw [eq]
      fun_prop
    have a₀ := plane_limit s r hb uσ e a i j (fun z v => (w z v).re)
    have a₁ := plane_limit s r hb uσ e a i j (fun z v => (w z v).im)
    exact (h.tendsto _).comp (a₀.prodMk_nhds a₁)

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
