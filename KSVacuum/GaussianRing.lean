import KSVacuum.ColourTwist

/-!
# A uniform estimate on the sampled colour-invariant Gaussian ring

The common mesh at the two time lengths is crucial. The comparison
uses its exact discrete ground exponent, so this term cancels.
-/

noncomputable section
open Real Finset
namespace KSVacuum.Oscillator.Mesh
open Hodge LinearMap
open scoped InnerProductSpace

variable {N M m : ℕ} (hn : 0 < N) (r : Plan N M)
  {δ α x y : ℝ}

open Haar MeasureTheory
variable {t : ℝ} {n : ℕ}

def sampled (δ α : ℝ) (n : ℕ) := ∫ g, Mehler.ring (rate hn r δ α) δ
  (Colour.seam hn r g δ α) n ∂probability

theorem seam_measurable (g : GroupQ) (δ α : ℝ) :
    Measurable (Colour.seam hn r g δ α) :=
  ((Colour.continuous_seam hn r δ α).comp (continuous_const.prodMk continuous_id')).measurable

theorem return_measurable (δ α t : ℝ) : Measurable fun g =>
    Mehler.twisted (rate hn r δ α) δ t (Colour.seam hn r g δ α) := by
  have h := (Colour.continuous_seam hn r δ α).measurable
  have k := Mehler.measurable measurable_snd h (rate hn r δ α) δ t
  exact (k.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem integrated (hd : 0 < δ) (ha : 0 ≤ α) (hn' : 0 < n)
    (hw : ∀ i, 0 < rate hn r δ α i) :
    sampled hn r δ α n = ∫ g, Mehler.twisted (rate hn r δ α) δ (n*δ)
      (Colour.seam hn r g δ α) ∂probability := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g =>
    Mehler.integrate hw hd (Colour.preserves hn r g hd ha) (seam_measurable hn r g δ α) hn'

theorem partition_pos {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ht : 0 < t) : 0 < partition w t :=
  prod_pos fun i _ => inv_pos.mpr (denom_pos ht (hw i))

theorem sampled_bounds (hd : 0 < δ) (ha : 0 ≤ α) (hn' : 0 < n)
    (hw : ∀ i, 0 < rate hn r δ α i) :
    exp (-(n*δ)*energy hn r δ α) / partition (rate hn r δ α) (n*δ) ≤ sampled hn r δ α n ∧
    sampled hn r δ α n ≤ exp (-(n*δ)*energy hn r δ α)*partition (rate hn r δ α) (n*δ) := by
  rw [integrated hn r hd ha hn' hw]
  let f (g : GroupQ) := Mehler.twisted (rate hn r δ α) δ (n*δ) (Colour.seam hn r g δ α)
  have ht : 0 < (n:ℝ)*δ := by positivity
  have e := partition_pos hw ht
  have a (g : GroupQ) := Mehler.returns hw hd ht
    (Colour.preserves hn r g hd ha) (seam_measurable hn r g δ α)
  have u : Integrable f probability := by
    apply (integrable_const (exp (-(n*δ)*energy hn r δ α) *
      partition (rate hn r δ α) (n*δ))).mono' (return_measurable hn r δ α _).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun g => ?_
    rw [norm_of_nonneg ((div_pos (exp_pos _) e).le.trans (a g).1)]
    exact (a g).2
  constructor
  · simpa only [energy,f,integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_const _) u (fun g => (a g).1)
  · simpa only [energy,f,integral_const,probReal_univ,one_smul] using
      integral_mono u (integrable_const _) (fun g => (a g).2)

theorem estimate (hm : 1 < m) (hd : 0 < δ) (hf : Fine m δ)
    (ha : 1/2 ≤ α) (hu : α ≤ 1) (hn' : 0 < n) (q : Threshold) (ht : q.T ≤ n*δ) :
    let p := (Plan.manuscript m hm N).2
    0 < sampled hn p δ α n ∧
      |log (sampled hn p δ α n) + n*δ*energy hn p δ α| ≤ log (11/10) := by
  intro p
  have hw (i : Index N) : 0 < rate hn p δ α i :=
    lt_of_lt_of_le (by norm_num) (floor hn hm hd hf ha hu i)
  obtain ⟨a,b⟩ := sampled_bounds hn p hd (by linarith : 0 ≤ α) hn' hw
  have k := (partition_le hn hm hd hf ha hu (q.pos.trans ht)).trans (q.estimate _ ht)
  have h := partition_pos hw (show 0 < (n:ℝ)*δ by positivity)
  have hp := (div_pos (exp_pos _) h).trans_le a
  refine ⟨hp,abs_le.mpr ⟨?_,?_⟩⟩
  · have u := log_le_log (div_pos (exp_pos _) (by norm_num : (0:ℝ)<11/10))
      ((div_le_div_of_nonneg_left (exp_pos _).le h k).trans a)
    rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at u
    linarith only [u]
  · have u := log_le_log hp (b.trans (mul_le_mul_of_nonneg_left k (exp_pos _).le))
    rw [log_mul (exp_pos _).ne' (by norm_num),log_exp] at u
    linarith only [u]

end KSVacuum.Oscillator.Mesh
