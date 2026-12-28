import KSVacuum.SlabPoint
import KSVacuum.ConstrainedMinimum

/-!
# The minimum energy form is minus the coarse multiplier
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t ε δ : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}

/-- Polarization of the constrained minimum at a fixed time frequency. -/
def minimumPair (h : g.Regular m N) (p' : f.Regular m N) (a : Parameters D c t B)
    (b b' : Fields m) :=
  ⟪A k D c t N (minimizer h p' a b'), A k D c t N (minimizer h p' a b)⟫_ℂ

theorem stationary_pair (b : Fields m) (v : Fields N) :
    ⟪A k D c t N v, A k D c t N (minimizer h p' a b)⟫_ℂ =
      -⟪L g f N m v,(solve h p' a (0,b,0)).2.1⟫_ℂ := by
  let s := solve h p' a (0,b,0)
  have r : saddle g f D c t N m (s.1,s.2.1,s.2.2) = (0,b,0) := solve_eq h p' a _
  have q := row_pair (g := g) (f := f) (D := D) (c := c) (t := t) s.1 v s.2.1 s.2.2
  rw [(equations r).1,no_penalty h p' r,inner_zero_right,inner_zero_right,add_zero] at q
  exact eq_neg_of_add_eq_zero_left q.symm

theorem minimum_multiplier (b b' : Fields m) :
    minimumPair h p' a b b' = -⟪b',(solve h p' a (0,b,0)).2.1⟫_ℂ := by
  rw [minimumPair,stationary_pair,feasible]

theorem pulse_inner (i : Link m) (v : Fields m) : ⟪pulse i,v⟫_ℂ = v i := by
  rw [pulse,EuclideanSpace.inner_single_left,map_one,one_mul]

def effectiveEntry (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (i j : Link m) (σ : ℝ) (d : Fin T) :=
  coefficient σ d fun τ => minimumPair h p' (parameters hc e τ) (pulse i) (pulse j)

variable (hc : 0 < c) (e : scale c ≤ B)

theorem entry_formula (i j : Link m) (σ : ℝ) (d : Fin T) :
    effectiveEntry h p' hc e i j σ d = -(columnResponse h p' hc e i σ d).2.1 j := by
  let P : System N m →ₗ[ℂ] ℂ := -((innerₛₗ ℂ (pulse j)).comp
    ((fst ℂ (Fields m) (Nodes m)).comp (snd ℂ (Fields N) (Fields m × Nodes m))))
  have v (x : System N m) : P x = -x.2.1 j := by
    change -⟪pulse j,x.2.1⟫_ℂ = _
    rw [pulse_inner]
  rw [← v,columnResponse,coefficient,map_smul,map_sum,effectiveEntry,coefficient]
  simp_rw [map_smul]
  simp only [solution,minimum_multiplier,pulse_inner,v,impulse]

theorem entry_decay (i j : Link m) (σ : ℝ) (d : Fin T) :
    ‖effectiveEntry h p' hc e i j σ d‖ ≤
      jointBound B * exp (-(jointExponent B * travel i j.2 d)) := by
  rw [entry_formula,norm_neg]
  exact link_bound h p' hc e i j σ d

end KSVacuum.Uneven.Slab
