import KSVacuum.EllipticCoverSquare

/-!
# Eventual equality of the knots, draws, half-open cells and entire local stencils
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

variable (s : Pattern n) (hb : 0 < b)

theorem eventual_draw (i : ℤ) (a : Draw (b*n)) :
    ∀ᶠ d : ℕ in atTop, ((stage s b d).axis hb).pos i a = (s.axis hb).pos i a := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (Uneven.join b n).surjective a
  filter_upwards [eventually_eq s hb (b*i + shift x)] with d e
  simp only [Pattern.axis,Pattern.spot_join,e]

theorem eventual_pos (i : ℤ) : ∀ᶠ d : ℕ in atTop,
    ((stage s b d).axis hb).pos i = (s.axis hb).pos i := by
  filter_upwards [eventually_all.mpr (eventual_draw s hb i)] with d e
  exact funext e

theorem eventual_cell (z : ℤ) : ∀ᶠ d : ℕ in atTop,
    ((stage s b d).axis hb).cell z = (s.axis hb).cell z := by
  let i := (s.axis hb).cell z
  filter_upwards [eventual_knot s hb i,eventual_knot s hb (i+1)] with d a e
  exact AxisMap.cell_eq _ (a.trans_le ((s.axis hb).cell_spec z).1)
    (((s.axis hb).cell_spec z).2.trans_eq e.symm)

theorem eventual_sample (e : Bool) (i : ℤ) : ∀ᶠ d : ℕ in atTop,
    ∀ U : ℤ → ℝ, ((stage s b d).axis hb).sample e U i = (s.axis hb).sample e U i := by
  filter_upwards [eventual_pos s hb i,eventual_pos s hb (i+1)] with d a b U
  cases e <;> simp only [AxisMap.sample,Bool.false_eq_true,↓reduceIte,AxisMap.M,AxisMap.L,a,b]

theorem eventual_window (S : Finset ℤ) : ∀ᶠ d : ℕ in atTop, ∀ i ∈ S,
    ((stage s b d).axis hb).t i = (s.axis hb).t i ∧
    ((stage s b d).axis hb).cell i = (s.axis hb).cell i ∧
    ∀ e U, ((stage s b d).axis hb).sample e U i = (s.axis hb).sample e U i := by
  apply (eventually_all_finite S.finite_toSet).mpr
  intro i _
  exact (eventual_knot s hb i).and ((eventual_cell s hb i).and
    (eventually_all.mpr fun e => eventual_sample s hb e i))

theorem sample_limit {ι : Type} {l : Filter ι} (g : AxisMap k) (e : Bool) (i : ℤ)
    {F : ι → ℤ → ℝ} {U : ℤ → ℝ} (h : ∀ z, Tendsto (fun d => F d z) l (𝓝 (U z))) :
    Tendsto (fun d => g.sample e (F d) i) l (𝓝 (g.sample e U i)) := by
  cases e
  · simp only [AxisMap.sample,Bool.false_eq_true,↓reduceIte,AxisMap.M,avg,smul_eq_mul]
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun x _ => h _)
  simp only [AxisMap.sample,↓reduceIte,AxisMap.L,avg,smul_eq_mul,segment]
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun x _ => tendsto_const_nhds.mul
    (tendsto_finsetSum _ fun j _ => h _))

theorem stage_limit {σ : ℕ → ℕ} (u : Tendsto σ atTop atTop) (e : Bool) (i : ℤ) {F : ℕ → ℤ → ℝ} {U : ℤ → ℝ}
    (h : ∀ z, Tendsto (fun d => F d z) atTop (𝓝 (U z))) :
    Tendsto (fun d => ((stage s b (σ d)).axis hb).sample e (F d) i) atTop
      (𝓝 ((s.axis hb).sample e U i)) :=
  (sample_limit (s.axis hb) e i h).congr' ((u.eventually (eventual_sample s hb e i)).mono
    fun d a => (a (F d)).symm)

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
