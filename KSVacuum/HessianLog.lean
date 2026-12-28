import KSVacuum.SpectralAverage

/-!
# A weighted bound for the actual matrix logarithm

The substitution t = 1/(1+v) compactifies the subtracted resolvent.
-/

noncomputable section
open Finset Real intervalIntegral
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]
open _root_.Unitary
variable {s : H.IsHermitian} {f g : ℝ → ℝ}

theorem segment : Path id (fun t => 1-t) := by
  refine ⟨continuous_id,by fun_prop,fun t ht => ⟨ht.1,sub_nonneg.mpr ht.2,?_⟩⟩
  simp

theorem log_integral (ha : 0 < a) :
    (a-1) * average id (fun t => 1-t) a = log a := by
  let F (t : ℝ) := t*a + (1-t)
  have e (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => log (F s)) ((a-1)*(F t)⁻¹) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have p : 0 < F t := (margin_pos ha).trans_le
      (denominator ha ht.1 (sub_nonneg.mpr ht.2) (by linarith))
    have d : HasDerivAt F (a-1) t := by
      have q := (((hasDerivAt_id' t).mul_const a).add
        ((hasDerivAt_id' t).const_sub 1))
      rw [one_mul,← sub_eq_add_neg] at q
      exact q
    rw [← div_eq_mul_inv]
    exact d.log p.ne'
  have h : ContinuousOn (fun t => (F t)⁻¹) (Set.uIcc 0 1) := segment.continuous ha
  have q := integral_eq_sub_of_hasDerivAt e (continuousOn_const.mul h).intervalIntegrable
  simpa [F,integral_const_mul,average] using q

theorem log_product (p : H.PosDef) :
    cfc log H = (H-1) * p.isHermitian.cfc (average id (fun t => 1-t)) := by
  rw [p.isHermitian.cfc_eq]
  conv_rhs => lhs; rw [← id_eval p.isHermitian,← one_eval p.isHermitian,sub_eval]
  rw [mul_eval]
  exact agree _ (fun i => (log_integral (p.eigenvalues_pos i)).symm)

theorem log_trace (p : H.PosDef) : (cfc log H).trace = log H.det := by
  rw [p.isHermitian.cfc_eq,diagonal_eval,conjStarAlgAut_apply,trace_mul_cycle,coe_star_mul_self,
    one_mul,trace_diagonal,p.isHermitian.det_eq_prod_eigenvalues]
  change _ = log (∏ i, p.isHermitian.eigenvalues i)
  rw [log_prod fun i _ => (p.eigenvalues_pos i).ne']

def bill (V α c M : ℝ) (k : ℕ) := 2/margin c * price V (decay α c M) k

omit [DecidableEq I] in
theorem Localized.bill_nonneg (h : Localized G α c M H) (hv : 0 ≤ V) (k : ℕ) :
    0 ≤ bill V α c M k :=
  mul_nonneg (div_nonneg (by norm_num) (margin_pos h.gap).le) (price_nonneg hv h.range.1 k)

theorem Localized.log_bound (h : Localized G α c M H) (s : H.IsHermitian)
    (v : G.Growth V k) (hv : 0 ≤ V) :
    G.Bound (decay α c M/2) ((M+1) * bill V α c M k) (cfc log H) := by
  have p := posdef h.positive h.gap s
  rw [log_product p]
  have l := h.localize.lower (η:=decay α c M/2) (by linarith [h.range.2,h.exponent])
  exact (l.sub (G.identity _)).mul (segment.bound p h v hv) (half_pos h.range.1).le
    (add_nonneg h.size zero_le_one) (h.bill_nonneg hv k)

end KSVacuum.Hessian
