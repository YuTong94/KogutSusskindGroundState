import KSVacuum.ConfigurationSymmetry
import KSVacuum.GroundGap

/-!
# Gauge invariance of the full Hamiltonian and of its ground state

Gauge transformations preserve the mean. Since this functional is
injective on the full ground space, the ground vector is fixed without
any phase ambiguity.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace KSVacuum.Physical
open Haar

variable {N m : ℕ} (hn : 0 < N) (hm : 1 < m)

theorem pull_ae (g : Gauge N) (v : Hilbert N) :
    ⇑(pull hn g v) =ᵐ[law N] v ∘ transform hn g :=
  Lp.coeFn_compMeasurePreserving _ (transform_preserves hn g)

theorem transform_mul (g h : Gauge N) (U : Config N) :
    transform hn (g*h) U = transform hn g (transform hn h U) := by
  funext e
  change (g e.1*h e.1)*U e*((g (target hn e)*h (target hn e))⁻¹) =
    g e.1*(h e.1*U e*(h (target hn e))⁻¹)*(g (target hn e))⁻¹
  rw [mul_inv_rev]
  simp only [mul_assoc]

theorem pull_mul (g h : Gauge N) (v : Hilbert N) :
    pull hn (g*h) v = pull hn h (pull hn g v) := by
  apply Lp.ext
  refine (pull_ae hn (g*h) v).trans (EventuallyEq.trans ?_
    ((pull_ae hn h _).trans
      ((transform_preserves hn h).quasiMeasurePreserving.ae_eq_comp (pull_ae hn g v))).symm)
  exact Eventually.of_forall fun U => by simp [Function.comp_def,transform_mul]

theorem pull_one (v : Hilbert N) : pull hn 1 v = v := by
  apply Lp.ext
  apply (pull_ae hn 1 v).trans
  exact Eventually.of_forall fun U => by
    rw [Function.comp_apply,show transform hn (1 : Gauge N) U = U by
      funext e; change 1 * U e * 1⁻¹ = U e; simp]

theorem pull_multiplier (g : Gauge N) (x u : ℝ) (v : Hilbert N) :
    pull hn g (multiplier hn hm x u v) = multiplier hn hm x u (pull hn g v) := by
  apply Lp.ext
  apply (pull_ae hn g _).trans
  apply ((transform_preserves hn g).quasiMeasurePreserving.ae_eq_comp
    (multiplier_ae hn hm x u v)).trans
  filter_upwards [pull_ae hn g v,multiplier_ae hn hm x u (pull hn g v)] with U e k
  rw [Function.comp_apply,mag_transform,pin_transform,k,e,Function.comp_apply]

theorem gauge_form (g : Gauge N) (x u : ℝ) (v : States hn .full) :
    form hn hm .full x u (gaugeAct hn g v) = form hn hm .full x u v := by
  rw [form_eq,gauge_electric,gauge_value,← pull_multiplier,(pull hn g).inner_map_map,← form_eq]

theorem gauge_mean (g : Gauge N) (v : States hn .full) :
    mean hn .full (gaugeAct hn g v) = mean hn .full v := by
  have a : pull hn g (one N) = one N := fixed (constant hn) g
  change ⟪one N,pull hn g v.val⟫_ℂ = ⟪one N,v.val⟫_ℂ
  exact (show _ = ⟪pull hn g (one N),pull hn g v.val⟫_ℂ by rw [a]).trans
    ((pull hn g).inner_map_map _ _)

variable {hn hm} {x u : ℝ}

abbrev fullProblem (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x) (hu : 0 ≤ u) : Problem N m :=
  ⟨hN,hm,.full,x,u,hx,hu⟩

theorem ground_fixed (hN : 2 ≤ N) (hx : 0 < x) (hu : 0 ≤ u) {v : States hn .full}
    (hv : v ∈ (fullProblem hN hm hx hu).bottom) : v.val ∈ invariant hn := by
  let p := fullProblem hN hm hx hu
  intro g
  have k : gaugeAct hn g v ∈ p.bottom := by
    apply p.bottom_iff.mpr
    change form hn hm .full x u (gaugeAct hn g v) = p.level 0 * ‖gaugeAct hn g v‖^2
    rw [gauge_form,LinearIsometry.norm_map]
    exact p.bottom_iff.mp hv
  have e : gaugeAct hn g v - v = 0 :=
    p.mean_zero (p.bottom.sub_mem k hv) (by
      change mean hn .full (gaugeAct hn g v - v) = 0
      rw [map_sub,gauge_mean,sub_self])
  exact congrArg Subtype.val (sub_eq_zero.mp e)

end KSVacuum.Physical
