import KSVacuum.MicroHeatPotential

/-!
# The two incident spatial plaquettes and single-link oscillation
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

def crossAxis (i : Axis) : Axis :=
  match i with
  | .x => .y
  | .y => .x

variable {N M : ℕ} {P Q : SpatialEdge N M → GroupQ} {o : SpatialSite N M} {i : Axis}

theorem spatialSquare_local
    (e : ∀ j, j ≠ (o,i) → P j = Q j) (x : SpatialSite N M)
    (h : x ≠ o) (u : x ≠ o - spatialStep (crossAxis i)) :
    spatialSquare (reprQ ∘ P) x = spatialSquare (reprQ ∘ Q) x := by
  have a : x + spatialStep (crossAxis i) ≠ o := fun k => u (eq_sub_iff_add_eq.mpr k)
  have b : (x + spatialStep .x,Axis.y) ≠ (o,i) := by
    cases i
    · simp
    exact fun k => a (congrArg Prod.fst k)
  have c : (x + spatialStep .y,Axis.x) ≠ (o,i) := by
    cases i
    · exact fun k => a (congrArg Prod.fst k)
    simp
  unfold spatialSquare
  simp only [Function.comp_apply]
  rw [e (x,.x) (by simp [h]),e (x,.y) (by simp [h]),e _ b,e _ c]

theorem spatialSquare_loss (e : ∀ j, j ≠ (o,i) → P j = Q j) (x : SpatialSite N M) :
    |spatialSquare (reprQ ∘ P) x - spatialSquare (reprQ ∘ Q) x| ≤
      (if x = o then 4 else 0) + (if x = o - spatialStep (crossAxis i) then 4 else 0) := by
  have a := spatialSquare_range P x
  have b := spatialSquare_range Q x
  have g : |spatialSquare (reprQ ∘ P) x - spatialSquare (reprQ ∘ Q) x| ≤ 4 :=
    abs_le.mpr ⟨by linarith only [a.1,b.2],by linarith only [a.2,b.1]⟩
  split
  · split <;> linarith only [g]
  rename_i h
  split
  · linarith only [g]
  rename_i u
  rw [spatialSquare_local e x h u,sub_self,abs_zero,add_zero]

variable [NeZero N] [NeZero M]

theorem spatialPotential_oscillation (j : SpatialEdge N M)
    (e : ∀ l, l ≠ j → P l = Q l) : |spatialPotential P - spatialPotential Q| ≤ 16 := by
  rcases j with ⟨o,i⟩
  rw [spatialPotential,spatialPotential,ambientPotential,ambientPotential,
    ← mul_sub,abs_mul,abs_of_pos zero_lt_two,← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun x _ => spatialSquare_loss e x)) zero_le_two).trans_eq
  rw [sum_add_distrib]
  norm_num [Finset.sum_ite_eq']

end KSVacuum.Physical.PW.Micro
