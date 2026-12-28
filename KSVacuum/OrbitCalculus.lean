import KSVacuum.HalfSpin

/-!
# Translation generators and integration by parts on the form domain

The derivative is taken in the Hilbert norm. Skew symmetry follows
by differentiating a scalar product preserved by the group action.
-/

noncomputable section
open MeasureTheory Filter
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical
open Haar

variable {N : ℕ} (hn : 0 < N) (i : Generator N)

@[simp] theorem shift_zero (U : Config N) : shift hn i 0 U = U := by
  funext e
  apply Subtype.ext
  change reprQ ((rotation hn i 0 e) * U e) = reprQ (U e)
  rw [map_mul]
  change expLinks _ 0 _ _ * _ = _
  simp [expLinks]

theorem shift_add (s t : ℝ) (U : Config N) : shift hn i (s+t) U =
    shift hn i s (shift hn i t U) := by
  have e : rotation hn i (s+t) = rotation hn i s * rotation hn i t := by
    funext e
    apply Subtype.ext
    change reprQ (rotation hn i (s+t) e) = reprQ (rotation hn i s e * rotation hn i t e)
    rw [map_mul]
    let a : ℍ := (1/2:ℝ) • angularField hn (Pi.single i 1) (liftSite e.1) e.2
    change NormedSpace.exp ((s+t) • a) = NormedSpace.exp (s • a) * NormedSpace.exp (t • a)
    rw [add_smul]
    let := NormedAlgebra.restrictScalars ℚ ℝ ℍ
    exact NormedSpace.exp_add_of_commute (((Commute.refl a).smul_left s).smul_right t)
  rw [shift,e,mul_assoc]
  rfl

theorem orbit_ae (v : Hilbert N) (t : ℝ) :
    ⇑(orbit hn i v t) =ᵐ[law N] v ∘ shift hn i t :=
  Lp.coeFn_compMeasurePreserving _ (shift_preserves hn i t)

@[simp] theorem orbit_zero (v : Hilbert N) : orbit hn i v 0 = v := by
  apply Lp.ext
  simpa only [Function.comp_def,shift_zero] using orbit_ae hn i v 0

theorem orbit_add_time (v : Hilbert N) (t s : ℝ) :
    orbit hn i v (t+s) = flow hn i t (orbit hn i v s) := by
  apply Lp.ext
  apply (orbit_ae hn i v (t+s)).trans
  refine EventuallyEq.trans ?_ ((orbit_ae hn i (orbit hn i v s) t).trans
    ((shift_preserves hn i t).quasiMeasurePreserving.ae_eq_comp (orbit_ae hn i v s))).symm
  exact Eventually.of_forall fun U => by simp [Function.comp_def,add_comm t s,shift_add]

theorem skew_derivative {v w a b : Hilbert N}
    (hv : HasDerivAt (orbit hn i v) a 0) (hw : HasDerivAt (orbit hn i w) b 0) :
    ⟪a,w⟫_ℂ = -⟪v,b⟫_ℂ := by
  have e := HasDerivAt.inner ℂ hv hw
  have eq : (fun t => ⟪orbit hn i v t,orbit hn i w t⟫_ℂ) = fun _ => ⟪v,w⟫_ℂ :=
    funext fun t => (flow hn i t).inner_map_map _ _
  rw [eq,orbit_zero,orbit_zero] at e
  exact eq_neg_of_add_eq_zero_right (e.unique (hasDerivAt_const _ _))

abbrev Functions (N : ℕ) := C(Config N,ℂ)

def translate (f : Functions N) (t : ℝ) : Functions N :=
  ⟨f ∘ shift hn i t,f.continuous.comp (continuous_const.mul continuous_id)⟩

theorem translate_zero (f : Functions N) : translate hn i f 0 = f := by
  ext1 U
  change f (shift hn i 0 U) = _
  rw [shift_zero]

theorem wave_translate (f : Functions N) :
    wave N ∘ translate hn i f = orbit hn i (wave N f) := by
  funext t
  exact Lp.ext ((wave_value _).trans (orbit_value hn i t f).symm)

theorem wave_derivative {f g : Functions N} (h : HasDerivAt (translate hn i f) g 0) :
    HasDerivAt (orbit hn i (wave N f)) (wave N g) 0 := by
  rw [← wave_translate]
  exact ((wave N).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ h

end KSVacuum.Physical
