import KSVacuum.WeakGaussianGauge
import KSVacuum.WeakGaussianInverse

/-!
# Recovering a periodic based field from its independent angular components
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

def record (f : Frame) : Gauge hn :=
  fun i => Initialization.part (f (liftSite i.1.val)) i.2

theorem record_recover {f : Frame} (p : Periodic N f) (h : f 0 = 0)
    (s : ∀ i, (f i).re = 0) (v : Site) : based hn (record hn f) v = f v := by
  have e : f (liftSite (index hn v)) = f v := p.restrict hn v
  rw [based]
  split
  · rename_i a
    rw [a] at e
    exact (show f 0 = 0 from h).symm.trans e
  · rw [← e]
    exact Quaternion.ext _ _ (s _).symm rfl rfl rfl

theorem primitive_origin (A : Links) : primitive hn A 0 = 0 := by
  change Linear.connector A 0 0 = 0
  simp [Linear.connector,Linear.line,Linear.segment]

theorem primitive_angular {A : Links} (ha : Angular A) (v : Site) :
    (primitive hn A v).re = 0 := by
  have a (w : Site) (i : Axis) (q : ℕ) : (Linear.segment A w i q).re = 0 := by
    induction q with
    | zero => rfl
    | succ q ih => rw [Linear.segment,Quaternion.re_add,ih,ha,zero_add]
  have b (w : Site) (i : Axis) (q : ℤ) : (Linear.line A w i q).re = 0 := by
    unfold Linear.line
    split
    · exact a _ _ _
    · rw [Quaternion.re_neg,a,neg_zero]
  rw [primitive,Linear.connector,Quaternion.re_add,b,b,zero_add]

def primitiveAt (v : Site) : Links →ₗ[ℝ] ℍ where
  toFun A := primitive hn A v
  map_add' A B := by
    simp only [primitive,Linear.connector,line_add]
    abel
  map_smul' a A := by simp only [primitive,Linear.connector,line_smul,smul_add,RingHom.id_apply]

theorem continuous_primitive (x : ℝ) (v : Site) :
    Continuous (fun y => primitive hn (Y hn r x y) v) := by
  let f := (primitiveAt hn v).comp
    ((Oscillator.field hn).comp (√x • expansion hn r))
  exact f.continuous_of_finiteDimensional

end KSVacuum.Weak.Gaussian
