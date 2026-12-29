import KSVacuum.MicroLocalRows
import KSVacuum.MicroLocalZero

/-!
# Closing the induction for all finite orders with constants independent of volume
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {f g : Source N M} {a : SpatialSite N M} {D p : ℝ}
variable {j : ℕ}

def UniformRows (r k p : ℝ) (j : ℕ) :=
  ∃ C, ∀ i ≤ j, Decomposition r k p C i

theorem add_row (b : UniformRows r k p j) (v : Level p)
    (d : ∃ D, Decomposition r k p D (j+1)) : UniformRows r k p (j+1) := by
  obtain ⟨A,h⟩ := b
  obtain ⟨B,w⟩ := d
  refine ⟨max A B,?_⟩
  intro i hi
  rcases eq_or_lt_of_le hi with e|e
  · subst i
    exact w.grow v (le_max_right ..)
  exact (h i (Nat.le_of_lt_succ e)).grow v (le_max_left ..)

theorem uniform_rows (j : ℕ) (h : Level k) (v : Level p) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), UniformRows r k p j := by
  induction j generalizing k p with
  | zero =>
    filter_upwards [zero_decomposition h v] with r b
    obtain ⟨A,t⟩ := b
    exact ⟨A,fun i hi => (Nat.eq_zero_of_le_zero hi).symm ▸ t⟩
  | succ j ih =>
    obtain ⟨l,hl,kl⟩ := h.larger
    obtain ⟨m,hm,lm⟩ := hl.larger
    obtain ⟨z,hz,mz⟩ := hm.larger
    obtain ⟨u,hu,zu⟩ := hz.larger
    obtain ⟨w,hw,uw⟩ := hu.larger
    filter_upwards [ih h v,ih hw v.faster_level.faster_level,
      room_later h v kl lm mz] with r gj t b
    obtain ⟨A,d⟩ := t
    have a {N M : ℕ} [NeZero N] [NeZero M] (e : SpatialEdge N M) :=
      tame_row b.small hz hu zu uw v.faster_level d e
    apply add_row gj v
    refine ⟨chargeNext r m z p (chargeRow r z u (chargeSum r u w (faster p) A) j) j,
      (tame_next b (a (N := 1) (M := 1) (0,.x)) j).nonneg,?_,?_⟩
    · intro N M _ _ e
      rw [edgeCoeff]
      exact tame_next b (a e) j
    intro N M _ _ x hx
    simp only [coeff_succ,← edgeRow_sum,edgeCoeff]
    exact nextCoeff_sum (fun e => b.source (a e) hx) j

end KSVacuum.Physical.MicroEuler.Locality
