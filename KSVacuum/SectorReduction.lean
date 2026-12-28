import KSVacuum.GaugeHamiltonian

/-!
# Reduction of the unrestricted gap to a gauge-orbit estimate

The two sectors have the same bottom energy. At the second full
eigenvalue either the physical gap is already a lower bound or an
explicit nonzero gauge difference realizes the Rayleigh quotient.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical

variable {N m : ℕ} {hn : 0 < N} {j : Sector} {hm : 1 < m} {x u : ℝ}

theorem subtraction (hm : 1 < m) (x u : ℝ) (v w : States hn j) :
    form hn hm j x u (v-w) = form hn hm j x u v + form hn hm j x u w -
      2*(pair hm x u v w).re := by
  have k : v-w = v + (-1:ℂ) • w := by rw [sub_eq_add_neg]; congr 1; exact (neg_one_smul ℂ w).symm
  have e := pair_diag hm x u (v-w)
  rw [k,pair_add,pair_sum,pair_sum,pair_scale,pair_smul,pair_smul,pair_scale,
    pair_diag,pair_diag,← pair_flip hm x u v w] at e
  have l := congrArg Complex.re e
  simp at l
  rw [k]
  linarith

theorem difference_rayleigh (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x) (hu : 0 ≤ u)
    (g : Gauge N) :
    let p := fullProblem hN hm hx hu
    let v := p.vector 1
    let w := gaugeAct p.pos g v
    p.Q (w-v) = p.level 1 * ‖w-v‖^2 := by
  let p := fullProblem hN hm hx hu
  let v := p.vector 1
  let w := gaugeAct p.pos g v
  change form p.pos hm .full x u (w-v) = p.level 1 * ‖w-v‖^2
  have e : form p.pos hm .full x u w = p.level 1 := gauge_form _ _ _ _ _ v
  have l : pair hm x u w v = (p.level 1:ℂ) * ⟪w,v⟫_ℂ := p.eigen 1 w
  have k : ‖w‖ = 1 := ((gaugeAct p.pos g).norm_map v).trans (p.unit 1)
  rw [subtraction,e,l,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    norm_sub_sq (𝕜 := ℂ),k,show ‖v‖ = 1 from p.unit 1]
  change p.level 1 + p.level 1 - _ = p.level 1 * (1 ^ 2 - 2 * (⟪w,v⟫_ℂ).re + 1 ^ 2)
  ring

abbrev physicalProblem (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x) (hu : 0 ≤ u) : Problem N m :=
  ⟨hN,hm,.physical,x,u,hx,hu⟩

theorem same_bottom (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x) (hu : 0 ≤ u) :
    (physicalProblem hN hm hx hu).level 0 = (fullProblem hN hm hx hu).level 0 := by
  let p := fullProblem hN hm hx hu
  let q := physicalProblem hN hm hx hu
  let z : States p.pos .physical :=
    ⟨(p.vector 0).val,(p.vector 0).property,ground_fixed hN hx hu p.ground_mem⟩
  refine le_antisymm ?_ ?_
  · have e : q.level 0 * ‖p.vector 0‖^2 ≤ p.level 0 :=
      q.lower (n := 0) (w := z) (by intro i hi; omega)
    rwa [p.unit,one_pow,mul_one] at e
  · have e : p.level 0 * ‖q.vector 0‖^2 ≤ q.level 0 :=
      p.lower (n := 0) (w := forget p.pos (q.vector 0)) (by intro i hi; omega)
    rwa [q.unit,one_pow,mul_one] at e

theorem invariant_second (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x) (hu : 0 ≤ u)
    (h : ((fullProblem hN hm hx hu).vector 1).val ∈ invariant (fullProblem hN hm hx hu).pos) :
    (physicalProblem hN hm hx hu).level 1 ≤ (fullProblem hN hm hx hu).level 1 := by
  let p := fullProblem hN hm hx hu
  let q := physicalProblem hN hm hx hu
  let z : States p.pos .physical := ⟨(p.vector 1).val,(p.vector 1).property,h⟩
  have e : forget p.pos (q.vector 0) ∈ p.bottom := by
    apply p.bottom_iff.mpr
    rw [(forget p.pos).norm_map,q.unit,one_pow,mul_one]
    exact same_bottom hN hm hx hu
  obtain ⟨c,hc⟩ := p.collinear e
  have ho : ⟪q.vector 0,z⟫_ℂ = 0 := by
    change ⟪forget p.pos (q.vector 0),p.vector 1⟫_ℂ = 0
    rw [hc,inner_smul_left (𝕜 := ℂ) (p.vector 0),p.perp (by decide : 0 < 1),mul_zero]
  have l : q.level 1 * ‖p.vector 1‖^2 ≤ p.level 1 := q.diagonal.discrete.higher (v := z) ho
  rwa [p.unit,one_pow,mul_one] at l

end KSVacuum.Physical
