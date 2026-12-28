import KSVacuum.NeumannGrid

/-!
# The multiplicative regular-cube bound of Lemma 4 at fixed temperature
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Hessian
variable {B : Box I} {P : Potential I} {m : I → ℝ} {G : Hessian.Grid I}
  {α c M r V a : ℝ} {k : ℕ}
open Cube ProbabilityTheory Scales
open scoped ProbabilityTheory

/-- Both numerical conditions are independent of dimension. -/
structure Small (α c M V : ℝ) (k : ℕ) (a r : ℝ) : Prop where
  window : r * price V (4 * decay α c M) k ≤ c/2 * (width a r/4)^2
  loss : 2 * tail (c*a^2/8) r ≤ 1/2

namespace Regular
variable (h : Regular B P G α c M)
    (hm : m ∈ B.carrier) (hz : ∀ i, P.A i m = 0)
    (growth : G.Growth V k) (hv : 0 ≤ V)
    (ha : 0 < a) (hr : 0 < r) (small : Small α c M V k a r)
include h hm hz growth hv ha hr small

theorem conditional_tilts (j : ℕ) (hj : j < Fintype.card I) :
    ∃ z : ℝ, TiltBound (fun x => probe j x - z)
      ((B.law (r⁻¹ • P.U))[|event m (width a r) j]) (r/c) ∧
      |z - probe j m| ≤ width a r / 4 := by
  have hu : 0 < width a r := mul_pos ha (rpow_pos_of_pos hr _)
  let D := Box.truncate hm hu (previous I j)
  let i := (order I).symm ⟨j,hj⟩
  have he := h.truncated hm hu (previous I j)
  rw [event_law _ hm hu hj.le]
  simp only [probe_eq hj]
  exact ⟨D.avg (r⁻¹ • P.U) (coord i), tilt_bound hr (h _ hm).gap he.lower i,
    he.mean_window hr (center_mem ..) hz growth hv hu small.window i⟩

/-- Supplies the conditional estimates required by the pin-matching argument. -/
def certificate {A : Set (I → ℝ)} {L : ℝ} (good : window m (width a r) Set.univ ⊆ A)
    (cost : 4 * (Fintype.card I : ℝ) * tail (c*a^2/8) r ≤ L) :
    Bands.Window (B.law (r⁻¹ • P.U)) A L where
  n := Fintype.card I
  r := r
  c := c
  a := a
  pr := hr
  pc := (h _ hm).gap
  pa := ha
  small := small.loss
  X := probe
  m n := probe n m
  meas _ hj := probe_measurable hj
  tilt j hj _ := h.conditional_tilts hm hz growth hv ha hr small j hj
  good := by change event m (width a r) _ ⊆ A; rwa [all_eq]
  cost := cost

theorem cube :
    exp (-4 * (Fintype.card I : ℝ) * tail (c*a^2/8) r) ≤
      (B.law (r⁻¹ • P.U)).real (window m (width a r) Set.univ) := by
  rw [← all_eq]
  exact cube_mass (X := probe) (m := fun n => probe n m) ha hr (h _ hm).gap
    (Fintype.card I) small.loss (fun _ hj => probe_measurable hj)
    (fun j hj _ => h.conditional_tilts hm hz growth hv ha hr small j hj)

end Regular

end KSVacuum.Neumann
