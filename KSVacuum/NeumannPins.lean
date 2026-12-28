import KSVacuum.NeumannExterior
import KSVacuum.NeumannPinned

/-!
# Lemma 5 with arbitrary differing exterior pin values and a common target marginal
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Hessian
variable {B : Box I} {P Q : Potential I} {G : Hessian.Grid I} {α c M C D r V : ℝ} {k : ℕ}
variable (p : I → Prop) [DecidablePred p] {x y : Pins p → ℝ} {R : ℝ}

omit [DecidableEq I] [Fintype I] in
theorem outside_join (i : Free p)
    (ext : ∀ j : Pins p, G.d i.val j.val < D → x j = y j) (u : Free p → ℝ) :
    Outside G D i.val (join p x u) (join p y u) := by
  intro j h
  by_cases e : p j
  · simp only [join,e,↓reduceDIte]
    exact ext ⟨j,e⟩ h
  · simp [join,e]

omit [DecidableEq I] [Fintype I] in
theorem range_bound {u v : I → ℝ} (hu : u ∈ B.carrier) (hv : v ∈ B.carrier)
    (w : ∀ i, B.hi i - B.lo i ≤ R) (i : I) : |v i - u i| ≤ R :=
  abs_sub_le_iff.mpr ⟨by linarith [hv.2 i,hu.1 i,w i], by linarith [hu.2 i,hv.1 i,w i]⟩

theorem Agreement.pinned (l : Regular B Q G α c M) (i : Free p)
    (a : Agreement B P Q G α C D i.val)
    (hx : x ∈ (B.part p).carrier) (hy : y ∈ (B.part p).carrier)
    (ext : ∀ j : Pins p, G.d i.val j.val < D → x j = y j)
    (hr : 0 ≤ R) (w : ∀ j, B.hi j - B.lo j ≤ R) :
    Agreement (B.rest p) (P.pinned p x) (Q.pinned p y) (freeGrid p G) α (C + R*M) D i := by
  intro z hz j
  have u := join_mem p x z hx hz
  have v := join_mem p y z hy hz
  have e := l.gradient_remote u v (outside_join p i ext z) hr (range_bound u v w)
  have k := (a _ u).add e j.val
  simp only [Pi.add_apply, show ∀ a b c : ℝ, a - b + (c-a) = c-b from fun _ _ _ => by ring] at k
  exact k

/-- The value of the common small-temperature cutoff from Lemma 4 plays
no part in this ratio estimate. It applies to every positive temperature. -/
theorem lemma_five (q : Free p → Prop) [DecidablePred q]
    (h : Regular B P G α c M) (l : Regular B Q G α c M)
    (growth : G.Growth V k) (hv : 0 ≤ V) (hr : 0 < r) (hC : 0 ≤ C)
    (hx : x ∈ (B.part p).carrier) (hy : y ∈ (B.part p).carrier)
    (a : ∀ i : Pins q, Agreement B P Q G α C D i.val.val)
    (ext : ∀ (i : Pins q) (j : Pins p), G.d i.val.val j.val < D → x j = y j)
    (hR : 0 ≤ R) (w : ∀ j, B.hi j - B.lo j ≤ R)
    {z : Pins q → ℝ} (hz : z ∈ ((B.rest p).part q).carrier) :
    |log ((B.rest p).marginalDensity q (r⁻¹ • (Q.pinned p y).U) z /
      (B.rest p).marginalDensity q (r⁻¹ • (P.pinned p x).U) z)| ≤
      (R * sensitivity α c M (C + R*M) V k) * Fintype.card (Pins q) * r⁻¹ *
        exp (-(decay α c M/2) * D) :=
  lemma_five_marginal q (h.pinned p hx) (l.pinned p hy) (growth_subgrid _ growth)
    hv hr (add_nonneg hC (mul_nonneg hR (h _ B.nonempty).size))
    (fun i => Agreement.pinned p l i.val (a i) hx hy (ext i) hR w)
    (fun i => w i.val.val) hz

end KSVacuum.Neumann
