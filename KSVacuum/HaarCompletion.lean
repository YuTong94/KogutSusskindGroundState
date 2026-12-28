import KSVacuum.ProductFilling
import KSVacuum.ActionMass

/-!
# A uniform lower bound for completions of two coarse bands

Only the existence of one center with a linkwise margin is needed.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

open scoped Potential
variable {U B : Type} [MeasurableSpace U] [MeasurableSpace B]
    {Y : Stage U B} {τ σ σ' : Measure U} {l : ℝ}

open Haar
variable {ι : Type} [Fintype ι] {r : ℝ}

def patch (u : ι → GroupQ) (r : ℝ) :=
  {v : ι → GroupQ | ∀ i, ‖reprQ (v i) - reprQ (u i)‖ < r}

theorem completion_mass (u : ι → GroupQ) (hr : 0 < r) (hu : r ≤ 1)
    (hd : Haar.boxLoss r (Fintype.card ι) ≤ D) {A : Set (ι → GroupQ)}
    (h : patch u (r^2) ⊆ A) (m : MeasurableSet A) :
    discount D ≤ product probability ι A := by
  have b := reframe_preserves probability u 1
  have k : box ι r ⊆ reframe u 1 ⁻¹' A := by
    intro x e
    apply h
    intro i
    have a : ‖reprQ (x i) - 1‖ < r^2 := e i (mem_univ _)
    simp only [reframe,Pi.one_apply,inv_one,mul_one,map_mul]
    rw [show reprQ (u i) * reprQ (x i) - reprQ (u i) =
        reprQ (u i) * (reprQ (x i) - 1) by rw [mul_sub,mul_one],
      norm_mul,repr_unit,one_mul]
    exact a
  rw [← b.measure_preimage m.nullMeasurableSet]
  exact le_trans ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
    (cap_product hr hu hd)) (measure_mono k)

structure Filling (Y : Stage U B) (D : ℝ) where
  ι : Type
  [finite : Fintype ι]
  m : Measure B
  [prob : IsProbabilityMeasure m]
  r : ℝ
  pos : 0 < r
  small : r ≤ 1
  cost : Haar.boxLoss r (Fintype.card ι) ≤ D
  A : Set ((B × B) × (ι → GroupQ))
  H : Set ((B × B) × (ι → GroupQ))
  ordinary : MeasurableSet A
  strict : MeasurableSet H
  src : MeasurePreserving Prod.fst (((m.prod m).prod (product probability ι)).restrict H)
    (Y.source.map Y.band)
  dst : MeasurePreserving Prod.fst (((m.prod m).prod (product probability ι)).restrict A)
    (Y.target.map Y.band)
  centers : ∀ i j, (∃ y z, ((i,y),z) ∈ H) → (∃ x z, ((x,j),z) ∈ H) →
    ∃ u, patch u (r^2) ⊆ (fun z => ((i,j),z)) ⁻¹' A

theorem Filling.dominates (f : Filling Y D) : Y.Dominates (discount D) := by
  let := f.finite
  let := f.prob
  apply base_domination f.m _ f.ordinary f.strict f.src f.dst
  intro i j a b
  obtain ⟨u,e⟩ := f.centers i j a b
  exact completion_mass u f.pos f.small f.cost e
    ((show Measurable (fun z : f.ι → GroupQ => ((i,j),z)) from
      measurable_const.prodMk measurable_id) f.ordinary)

end KSVacuum.Bands
