import KSVacuum.NeumannPinRange

/-!
# Acceptance of a regular target after pinning two bands
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Hessian
variable {B : Box I} {P Q : Potential I} {G : Hessian.Grid I} {α c M C D r V : ℝ} {k : ℕ}
variable (p : I → Prop) [DecidablePred p]
variable (q : Free p → Prop) [DecidablePred q]
variable {m : I → ℝ} {d a : ℝ} {x : Pins p → ℝ} {y : Pins q → ℝ}

theorem Regular.two_force (h : Regular B P G α c M) (hm : m ∈ B.carrier)
    (hz : ∀ j, P.A j m = 0) (hd : 0 ≤ d) (hx : x ∈ (B.part p).carrier)
    (hy : y ∈ ((B.rest p).part q).carrier) (a : ∀ i, |x i - project p m i| ≤ d)
    (b : ∀ i, |y i - left p q m i| ≤ d) (i : Free q) :
    |((P.pinned p x).pinned q y).A i (remaining q (remaining p m))| ≤ d*M :=
  h.near_force hm hz (join_mem p x _ hx
    (join_mem q y _ hy (remaining_mem q (remaining_mem p hm)))) hd
    (assemble_close p q a b (fun _ => by simpa using hd)) i.val.val

/-- The event E is a target test on the full field. It suffices to check that
the reconstructed field passes it throughout the enlarged coordinate window. -/
theorem Regular.two_accept (h : Regular B P G α c M) (growth : G.Growth V k) (hv : 0 ≤ V)
    (hm : m ∈ B.carrier) (hz : ∀ j, P.A j m = 0)
    (hd : 0 ≤ d) (hx : x ∈ (B.part p).carrier) (hy : y ∈ ((B.rest p).part q).carrier)
    (u : ∀ i, |x i - project p m i| ≤ d) (v : ∀ i, |y i - left p q m i| ≤ d)
    (margin : ∀ j, B.lo j + shift α c M (d*M) V k < m j ∧
      m j + shift α c M (d*M) V k < B.hi j)
    (ha : 0 < a) (hr : 0 < r) (small : Small α c M V k a r)
    {E : Set (I → ℝ)} (hit : window m (max d (shift α c M (d*M) V k +
      Cube.width a r)) Set.univ ⊆ E) :
    Bands.discount (loss c a r (Fintype.card (Free q))) ≤
      ((B.rest p).given q (r⁻¹ • (P.pinned p x).U) y) ((assemble p q x y) ⁻¹' E) := by
  rw [Box.given_eq]
  apply ((h.pinned p hx).pinned q hy).near_cube
    (growth_subgrid _ (growth_subgrid _ growth)) hv (mul_nonneg hd (h _ hm).size)
    (remaining_mem q (remaining_mem p hm)) (h.two_force p q hm hz hd hx hy u v)
    (fun j => margin j.val.val) ha hr small
  intro z f
  apply hit
  intro i _
  exact assemble_close p q (fun j => (u j).trans (le_max_left ..))
    (fun j => (v j).trans (le_max_left ..)) (fun j => (f j trivial).trans (le_max_right ..)) i

end KSVacuum.Neumann
