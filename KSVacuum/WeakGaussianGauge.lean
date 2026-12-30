import KSVacuum.WeakGaussianCoordinates

/-!
# No zero mode remains on the based temporal section
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator Haar Coordinates
open scoped Quaternion
variable {N M n k K m : ℕ} (hn : 0 < N) (r : Plan N M)
  {σ δ α x : ℝ} (Ω : GroupQ)

open Linear

def basedField : Gauge hn →ₗ[ℝ] Frame where
  toFun := based hn
  map_add' v w := by
    funext i
    rw [Pi.add_apply]
    unfold based
    split
    · exact (add_zero _).symm
    · ext <;> simp [vertex]
  map_smul' a v := by
    funext i
    rw [RingHom.id_apply,Pi.smul_apply]
    unfold based
    split
    · exact (smul_zero _).symm
    · ext <;> simp [vertex]

theorem based_lift (v : Gauge hn) (i : Coordinates.Time hn) :
    based hn v (liftSite i.val) = vertex hn v i := by
  rw [based,index_lift,dite_eq_right i.property]

theorem based_injective : Function.Injective (based hn) := by
  intro u v h
  funext ⟨i,a⟩
  have e := congrFun h (liftSite i.val)
  rw [based_lift,based_lift] at e
  have p := congrArg (fun q => Initialization.part q a) e
  fin_cases a <;> exact p

/-- Spatial differences of a based time variable, in the finite Hilbert
space used in the spatial Hodge decomposition. -/
def differences : Gauge hn →ₗ[ℝ] LinkSpace N where
  toFun v := sampleSpace N (gradient (basedField hn v))
  map_add' v w := by
    rw [map_add]
    ext1 p
    simp only [sampleSpace,PiLp.add_apply,Linear.gradient,Pi.add_apply,WithLp.ofLp_toLp]
    abel
  map_smul' a v := by
    rw [map_smul,RingHom.id_apply]
    ext1 p
    simp only [sampleSpace,PiLp.smul_apply,Linear.gradient,Pi.smul_apply,WithLp.ofLp_toLp,smul_sub]

theorem differences_injective : Function.Injective (differences hn) := by
  intro u v h
  have a := congrArg (cover hn) h
  change cover hn (sampleSpace N (gradient (based hn u))) =
    cover hn (sampleSpace N (gradient (based hn v))) at a
  rw [cover_sample hn (periodic_gradient (based_periodic hn u)),
    cover_sample hn (periodic_gradient (based_periodic hn v))] at a
  apply based_injective hn
  funext i
  have e := congrArg (fun g => primitive hn g i) a
  rw [primitive_gradient hn (based_periodic hn u),primitive_gradient hn (based_periodic hn v),
    based_zero,based_zero,sub_zero,sub_zero] at e
  exact e

end KSVacuum.Weak.Gaussian
