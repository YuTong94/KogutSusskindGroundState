import KSVacuum.ProjectedDerivatives

/-!
# Lower semicontinuity in the ambient Haar space

Boundedness of the finite derivative tests forces strong differentiability
along each group. Consequently all energy sublevels, including the
domain condition, are closed in the L² norm.
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector} {v : Hilbert N} {r x u : ℝ}

theorem derivative_cauchy (h : ∀ n, probe hn n v ≤ r) (i : Generator N) :
    CauchySeq (fun n => projectedD hn i n v) := by
  let d := fun n => ‖projectedD hn i n v‖^2
  have a : Monotone d := by
    intro m n hm
    exact sub_nonneg.mp ((sq_nonneg _).trans_eq (derivative_diff hn i hm v))
  have b : BddAbove (Set.range d) := by
    refine ⟨r,Set.forall_mem_range.mpr fun n => ?_⟩
    exact (single_le_sum (f := fun i => ‖projectedD hn i n v‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans (h n)
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨k,hk⟩ := Metric.cauchySeq_iff'.mp (tendsto_atTop_ciSup a b).cauchySeq
    (ε^2) (by positivity)
  refine ⟨k,fun n hkn => ?_⟩
  have u := hk n hkn
  rw [Real.dist_eq,abs_lt] at u
  rw [dist_eq_norm]
  have e : ‖projectedD hn i n v - projectedD hn i k v‖^2 < ε^2 :=
    (derivative_diff hn i hkn v).trans_lt u.2
  nlinarith

theorem probe_domain (h : ∀ n, probe hn n v ≤ r) : v ∈ sobolev hn := by
  intro i
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (derivative_cauchy h i)
  exact (generator_closed (converges v) hz (fun n => deriv_projected hn i n v)).differentiableAt

def allowed (hn : 0 < N) : Sector → Submodule ℂ (Hilbert N)
  | .full => ⊤
  | .physical => invariant hn

theorem allowed_closed (hn : 0 < N) (j : Sector) :
    IsClosed (allowed hn j : Set (Hilbert N)) := by
  cases j
  · exact isClosed_univ
  · exact invariant_closed hn

theorem domain_iff : v ∈ domain hn j ↔ v ∈ sobolev hn ∧ v ∈ allowed hn j := by
  cases j <;> simp [domain,allowed]

def sublevel (hn : 0 < N) (hm : 1 < m) (j : Sector) (x u r : ℝ) : Set (Hilbert N) :=
  {v | ∃ w : States hn j, w.val = v ∧ form hn hm j x u w ≤ r}

def test (hn : 0 < N) (hm : 1 < m) (x u : ℝ) (n : ℕ) (v : Hilbert N) :=
  x/2 * probe hn n v + (⟪v,multiplier hn hm x u v⟫_ℂ).re

theorem test_continuous (hn : 0 < N) (hm : 1 < m) (x u : ℝ) (n : ℕ) :
    Continuous (test hn hm x u n) :=
  (continuous_const.mul (probe_continuous hn n)).add
    (Complex.continuous_re.comp (continuous_id.inner (multiplier hn hm x u).continuous))

theorem test_limit (hm : 1 < m) (x u : ℝ) (v : States hn j) :
    Tendsto (fun n => test hn hm x u n v.val) atTop (𝓝 (form hn hm j x u v)) := by
  rw [form_eq]
  exact ((probe_limit v).const_mul (x/2)).add_const _

theorem sublevel_iff (hx : 0 < x) : v ∈ sublevel hn hm j x u r ↔
    v ∈ allowed hn j ∧ ∀ n, test hn hm x u n v ≤ r := by
  constructor
  · rintro ⟨w,rfl,hw⟩
    rw [form_eq] at hw
    exact ⟨(domain_iff.mp w.property).2,fun n =>
      le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (probe_le n w)
        (half_pos hx).le) _) hw⟩
  · rintro ⟨hv,h⟩
    have b : ∀ n, probe hn n v ≤ (r - (⟪v,multiplier hn hm x u v⟫_ℂ).re)/(x/2) := by
      intro n
      rw [le_div_iff₀ (half_pos hx),mul_comm,le_sub_iff_add_le]
      exact h n
    let w : States hn j := ⟨v,domain_iff.mpr ⟨probe_domain b,hv⟩⟩
    exact ⟨w,rfl,le_of_tendsto (test_limit hm x u w) (Eventually.of_forall h)⟩

theorem sublevel_closed (hn : 0 < N) (hm : 1 < m) (j : Sector) (hx : 0 < x) (u r : ℝ) :
    IsClosed (sublevel hn hm j x u r) := by
  have e : sublevel hn hm j x u r = (allowed hn j : Set (Hilbert N)) ∩
      ⋂ n, {v | test hn hm x u n v ≤ r} := by
    ext v
    simp only [sublevel_iff hx,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,
      SetLike.mem_coe]
  rw [e]
  exact (allowed_closed hn j).inter (isClosed_iInter fun n =>
    isClosed_le (test_continuous hn hm x u n) continuous_const)

end KSVacuum.Physical.Poly
