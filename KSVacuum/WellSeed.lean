import KSVacuum.ScheduledWell

/-!
# Approximating the uncut vacuum by the transferred oscillator state

The single-well estimates compare with every choice of normalized
ground vector. The only data used are the two coordinate transfers
and spectral representations in LocalData.
-/

noncomputable section
namespace KSVacuum.Physical.LocalData
open Ramp Poly
attribute [local instance] Physical.complete LocalData.groupF LocalData.innerF LocalData.group LocalData.innerE
set_option maxRecDepth 7000

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {A B : HeatSpectrum}
  {x C δ : ℝ} (e : LocalData hn hm x C A)

def rawSeed : States hn .physical := e.reverse.transfer e.oscillator.discrete.ground
def seed : States hn .full := forget hn (unitVector e.rawSeed)
def projected (n : ℕ) := projection (embed hn .full n) e.seed

theorem unit_energy {v : States hn .physical} (d : Diagonal hn hm .physical x 1 A) :
    form hn hm .physical x 1 (unitVector v) = form hn hm .physical x 1 v / ‖v‖^2 := by
  rw [div_eq_mul_inv]
  apply (d.energy _).unique
  apply ((d.energy v).mul_right _).congr_fun
  intro k
  rw [unitVector,inner_smul_right,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_norm,mul_pow,inv_pow]
  ring

theorem align (hgap : 0 < A.gap) (d : Diagonal hn hm .physical x 1 B) :
    PhaseClose (e.physical.v 0).val (d.v 0).val 0 := by
  have he : A.level 0 = B.level 0 :=
    (Variational.spectrum e.physical).1.symm.trans (Variational.spectrum d).1
  obtain ⟨z,hz,h⟩ := e.physical.discrete.simple (sub_pos.mp hgap)
    (w := d.v 0) (d.orth.norm_eq_one _) (d.discrete.ground_energy.trans he.symm)
  refine ⟨z,hz,?_⟩
  have r : z • (e.physical.v 0).val = (d.v 0).val := congrArg Subtype.val h
  rw [r,sub_self,norm_zero]

theorem seed_bound (hm' : 36 ≤ m) (hx : 0 < x) (hC : 30000 ≤ C)
    (hf : Well.Fits C m N (Well.radius x)) (hδ : 0 ≤ δ)
    (ht : 40/7 * Well.tolerance C m N (Well.radius x) ≤ δ^2)
    (d : Diagonal hn hm .physical x 1 B) :
    ‖e.seed‖ = 1 ∧ x/2*casimir e.seed ≤ Well.height m N ∧
      PhaseClose e.seed.val (d.v 0).val δ := by
  have hs := Well.radius_pos hx
  have w := Well.window hn hs hC hf
  obtain ⟨h₀,h₁,z,hz,k⟩ := e.evidence.initialization hm' hs hC hf
  have hne : e.rawSeed ≠ 0 := h₀
  have ha := w.accuracy
  rw [Well.tolerance_eq] at ha
  have hc := Well.ceiling e.modes
  refine ⟨(forget hn).norm_map _ |>.trans (unitVector_unit hne),?_,?_⟩
  · apply le_trans (b := form hn hm .full x 1 e.seed)
    · have hpu := (pin_energy hn hm e.seed.val).1
      have hma := (magnetic_energy hn e.seed.val).1
      unfold form
      exact le_add_of_nonneg_right (by positivity)
    rw [seed,forget_form,unit_energy e.physical,div_le_iff₀ (by positivity)]
    apply le_trans h₁
    exact mul_le_mul_of_nonneg_right (show e.R.level 0 + Well.tolerance C m N (Well.radius x)
      ≤ Well.height m N by linarith) (sq_nonneg _)
  have r : PhaseClose (e.physical.v 0).val e.seed.val δ :=
    ⟨z,hz,le_of_sq_le_sq (k.trans ht) hδ⟩
  have hg : 0 < A.gap :=
    (by norm_num : (0:ℝ) < 7/10).trans_le (e.evidence.gap hm' hs hC hf).2
  exact (r.symm.trans (e.align hg d)).mono (add_zero _).le

end KSVacuum.Physical.LocalData
