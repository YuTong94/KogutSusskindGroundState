import KSVacuum.NeumannBoundary

/-!
# Concentration near a reference point with small residual force
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Hessian
variable {B : Box I} {P Q : Potential I} {G : Hessian.Grid I} {α c M C D r V : ℝ} {k : ℕ}
variable {m : I → ℝ} {a d : ℝ}

def shift (α c M C V : ℝ) (k : ℕ) := 2/c * C * budget V (decay α c M) k
def loss (c a r : ℝ) (n : ℕ) := 4 * (n : ℝ) * Scales.tail (c*a^2/8) r

/-- The conditional center is obtained by minimization, then proved
interior by the displacement bound before asserting stationarity. -/
theorem Regular.interior (h : Regular B P G α c M) (growth : G.Growth V k)
    (hv : 0 ≤ V) (hC : 0 ≤ C) (hm : m ∈ B.carrier) (f : ∀ j, |P.A j m| ≤ C)
    (margin : ∀ j, B.lo j + shift α c M C V k < m j ∧ m j + shift α c M C V k < B.hi j) :
    ∃ x ∈ B.carrier, IsMinOn P.U B.carrier x ∧ (∀ j, P.A j x = 0) ∧
      ∀ j, |x j - m j| ≤ shift α c M C V k := by
  obtain ⟨x,hx,e⟩ := B.min_exists P.U
  have z := h.displacement growth hv hC hm hx e f
  exact ⟨x,hx,e,stationary hx e (in_margin z margin),z⟩

theorem Regular.near_cube (h : Regular B P G α c M) (growth : G.Growth V k)
    (hv : 0 ≤ V) (hC : 0 ≤ C) (hm : m ∈ B.carrier) (f : ∀ j, |P.A j m| ≤ C)
    (margin : ∀ j, B.lo j + shift α c M C V k < m j ∧ m j + shift α c M C V k < B.hi j)
    (ha : 0 < a) (hr : 0 < r) (small : Small α c M V k a r)
    {E : Set (I → ℝ)} (hit : window m (shift α c M C V k + Cube.width a r) Set.univ ⊆ E) :
    Bands.discount (loss c a r (Fintype.card I)) ≤ (B.law (r⁻¹ • P.U)) E := by
  obtain ⟨x,hx,_,hz,t⟩ := h.interior growth hv hC hm f margin
  apply (h.certificate hx hz growth hv ha hr small _ (le_refl _)).regular
  intro z hz'
  apply hit
  intro j _
  rw [add_comm]
  exact (abs_sub_le _ (x j) _).trans (add_le_add (hz' j trivial) (t j))

theorem Regular.near_force (h : Regular B P G α c M) (hm : m ∈ B.carrier)
    (hz : ∀ j, P.A j m = 0) {x : I → ℝ} (hx : x ∈ B.carrier)
    (hd : 0 ≤ d) (a : ∀ j, |x j - m j| ≤ d) (i : I) :
    |P.A i x| ≤ d*M := by
  have e : Outside G 0 i m x := fun j z => False.elim ((G.nonneg i j).not_gt z)
  simpa [hz,Hessian.Grid.zero] using h.gradient_remote hm hx e hd a i

end KSVacuum.Neumann
