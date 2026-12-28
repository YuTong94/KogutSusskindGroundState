import KSVacuum.ClosedEnergy

/-!
# Lipschitz contractions act on the electric form domain

A difference quotient estimate passes first to each polynomial band
and then to the whole form. This includes the absolute value at zero.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace KSVacuum.Physical
open Haar Poly

variable {N : ℕ} {hn : 0 < N} {j : Sector} {w : Hilbert N}

def Dominated (w : Hilbert N) (v : States hn j) : Prop :=
  ∀ i t, ‖orbit hn i w t - w‖ ≤ ‖orbit hn i v.val t - v.val‖

theorem Dominated.test {v : States hn j} (h : Dominated w v) (i : Generator N) (n : ℕ) :
    ‖projectedD hn i n w‖ ≤ ‖partialD hn j i v‖ := by
  have e : HasDerivAt (orbit hn i v.val) (partialD hn j i v) 0 := (smooth v i).hasDerivAt
  apply le_of_tendsto_of_tendsto (deriv_projected hn i n w).tendsto_slope_zero.norm
    e.tendsto_slope_zero.norm
  apply Eventually.of_forall
  intro t
  simp only [orbit_zero,zero_add,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have eq : orbit hn i (proj N n w) t = proj N n (orbit hn i w t) :=
    (flow_projection hn n i t w).symm
  rw [eq,← map_sub]
  exact ((space N n).norm_starProjection_apply_le _).trans (h i t)

theorem Dominated.domain {v : States hn j} (h : Dominated w v) (a : w ∈ allowed hn j) :
    w ∈ Physical.domain hn j := by
  apply domain_iff.mpr
  refine ⟨probe_domain (r := casimir v) ?_,a⟩
  intro n
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h.test i n) _

theorem Dominated.energy {v u : States hn j} (h : Dominated u.val v) :
    casimir u ≤ casimir v := by
  apply le_of_tendsto (probe_limit u)
  exact Eventually.of_forall fun n =>
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h.test i n) _

structure Contraction where
  f : ℂ → ℂ
  zero : f 0 = 0
  lip : LipschitzWith 1 f

namespace Contraction
variable (c : Contraction)

def apply (v : Hilbert N) : Hilbert N := c.lip.compLp c.zero v

theorem value (v : Hilbert N) : ⇑(c.apply v) =ᵐ[law N] c.f ∘ v :=
  c.lip.coeFn_compLp c.zero v

theorem commute {T : Config N → Config N} (h : MeasurePreserving T (law N) (law N))
    (v : Hilbert N) :
    Lp.compMeasurePreservingₗᵢ ℂ T h (c.apply v) = c.apply (Lp.compMeasurePreservingₗᵢ ℂ T h v) := by
  apply Lp.ext
  apply ((Lp.coeFn_compMeasurePreserving _ h).trans
    (h.quasiMeasurePreserving.ae_eq_comp (c.value v))).trans
  exact ((c.value _).trans ((Lp.coeFn_compMeasurePreserving v h).fun_comp c.f)).symm

theorem allowed_map (v : States hn j) : c.apply v.val ∈ allowed hn j := by
  cases j with
  | full => exact Submodule.mem_top
  | physical =>
    intro g
    exact (c.commute (transform_preserves hn g) v.val).trans (congrArg c.apply (fixed v g))

theorem dominates (v : States hn j) : Dominated (c.apply v.val) v := by
  intro i t
  have k : orbit hn i (c.apply v.val) t = c.apply (orbit hn i v.val t) :=
    c.commute (shift_preserves hn i t) _
  rw [k]
  simpa only [apply,NNReal.coe_one,one_mul] using c.lip.norm_compLp_sub_le c.zero
    (orbit hn i v.val t) v.val

def act (v : States hn j) : States hn j :=
  ⟨c.apply v.val,(c.dominates v).domain (c.allowed_map v)⟩

theorem act_value (v : States hn j) :
    ∀ᵐ U ∂law N, (c.act v).val U = c.f (v.val U) := c.value v.val

theorem bound (v : States hn j) : casimir (c.act v) ≤ casimir v :=
  Dominated.energy (u := c.act v) (c.dominates v)

end Contraction
end KSVacuum.Physical
