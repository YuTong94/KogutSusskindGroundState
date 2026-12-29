import KSVacuum.RectFillMetric

/-!
# The microscopic spatial plaquette potential on a rectangular torus
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

abbrev SpatialSite (N M : ℕ) := ZMod N × ZMod M

abbrev SpatialEdge (N M : ℕ) := SpatialSite N M × Axis

variable {N M : ℕ}

def spatialStep (i : Axis) : SpatialSite N M :=
  match i with
  | .x => (1,0)
  | .y => (0,1)

def spatialSquare (U : SpatialEdge N M → ℍ) (x : SpatialSite N M) :=
  ‖U (x,.x) * U (x + spatialStep .x,.y) - U (x,.y) * U (x + spatialStep .y,.x)‖^2

variable [NeZero N] [NeZero M]

def ambientPotential (U : SpatialEdge N M → ℍ) : ℝ := 2 * ∑ x, spatialSquare U x

def spatialPotential (U : SpatialEdge N M → GroupQ) : ℝ :=
  ambientPotential (reprQ ∘ U)

omit [NeZero N] [NeZero M] in
theorem spatialSquare_range (U : SpatialEdge N M → GroupQ) (x : SpatialSite N M) :
    spatialSquare (reprQ ∘ U) x ∈ Set.Icc (0:ℝ) 4 := by
  unfold spatialSquare
  refine ⟨sq_nonneg _,?_⟩
  simp only [Function.comp_apply,← map_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans_eq
    (by rw [repr_unit,repr_unit]; norm_num)

theorem spatialPotential_range (U : SpatialEdge N M → GroupQ) :
    0 ≤ spatialPotential U ∧ spatialPotential U ≤ 8 * (N:ℝ) * M := by
  have h := spatialSquare_range U
  refine ⟨mul_nonneg zero_le_two (sum_nonneg fun i _ => (h i).1),?_⟩
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ => (h i).2))
    zero_le_two).trans_eq
  simp only [sum_const,card_univ,nsmul_eq_mul,SpatialSite,Fintype.card_prod,ZMod.card,
    Nat.cast_mul]
  ring

@[fun_prop] theorem ambientPotential_continuous :
    Continuous (@ambientPotential N M _ _) := by
  unfold ambientPotential spatialSquare
  fun_prop

@[fun_prop] theorem spatialPotential_continuous :
    Continuous (@spatialPotential N M _ _) := by
  have c : Continuous (fun U : SpatialEdge N M → GroupQ => reprQ ∘ U) :=
    continuous_pi fun i => (show Continuous reprQ from continuous_subtypeVal).comp
      (continuous_apply i)
  exact ambientPotential_continuous.comp c

end KSVacuum.Physical.PW.Micro
