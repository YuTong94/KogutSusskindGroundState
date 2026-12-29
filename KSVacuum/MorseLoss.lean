import KSVacuum.MorseFourth

/-!
# Exponential cost of the actual restriction for nested original domains
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

open Cube.Matrix Matrix Perturbed Perturbed.Radial
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {α c M a b L V B R : ℝ} {k : ℕ}
  {G : Grid (I × Fin 3)} {Q : Space I → Mat (I × Fin 3)}
  {f E A W : Space I → ℝ}

namespace Coordinates
open Perturbed.Variance
variable {U : Fields (I × Fin 3)} {z D C : ℝ}
variable {S : Set (Space I)}
namespace Well
variable (t : Well G α c M V R L k f)
  (hr : 0 < R) (hc : R ≤ cubeSize V α c M L k)
  (hf : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ f z)
  (ha : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ A z)
variable (d : ∀ j, ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ (U j) x)
  (q : GradientPrice (inputs V α c M R k f U) B)
  (m : Price (inputs V α c M R k f U) D)
  (hb : 0 < b) (hz : 0 < z) (hu : z ≤ 1)
  (j : 4*(4*B)*z ≤ width (innerWidth V α c M b k) z)
  (r : loss z (width (innerWidth V α c M b k) z) ≤ 1/2)
include t hr hc hf d hb
include q hz hu j r

theorem physical_expansion
    (a : MeasurableSet S)
    (u : S ⊆ closedBall (point R f) (sampleRadius V α c M R L k))
    (l : closedBall (point R f) (width b z) ⊆ S) :
    let Z := ∫ x in S, exp (-f x/z - cubic z U x)
    let N := Fintype.card (I × Fin 3)
    let Y := cubic z (inputs V α c M R k f U)
    let T := f (point R f)/z - log ((√(2*π*z))^N) + ∫ t in (0:ℝ)..1, Perturbed.average z Y t
    0 < Z ∧ 0 ≤ -log Z - T ∧
      -log Z - T ≤ 4*N*Scales.tail ((innerWidth V α c M b k)^2/4) z := by
  have d₀ (x : Space I) : dist (point R f+x) (point R f) = dist x 0 := by simp
  let T := (fun x => point R f+x) ⁻¹' S
  have meas : MeasurableSet T := a.preimage (measurable_const.add measurable_id)
  have out : T ⊆ closedBall 0 (sampleRadius V α c M R L k) := by
    intro x hx
    rw [mem_closedBall,← d₀]
    exact mem_closedBall.mp (u (show point R f+x ∈ S from hx))
  have inn : closedBall 0 (width b z) ⊆ T := by
    intro x hx
    apply l
    rwa [mem_closedBall,d₀,← mem_closedBall]
  have e := t.cubic_expansion hr hc hf d q hb hz hu j r meas out inn
  simp only [expansion,shifted,add_zero] at e
  rw [translated a _ (point R f)]
  exact e

theorem comparison {T : Set (Space I)}
    (a : MeasurableSet S) (w : MeasurableSet T)
    (u : T ⊆ closedBall (point R f) (sampleRadius V α c M R L k))
    (l : closedBall (point R f) (width b z) ⊆ S) (s : S ⊆ T) :
    let Z := fun A => ∫ x in A, exp (-f x/z - cubic z U x)
    0 ≤ -log (Z S) + log (Z T) ∧
      -log (Z S) + log (Z T) ≤ 4*Fintype.card (I × Fin 3)*
        Scales.tail ((innerWidth V α c M b k)^2/4) z := by
  obtain ⟨p,_,e⟩ := t.physical_expansion hr hc hf d q hb hz hu j r a (s.trans u) l
  obtain ⟨o,h,_⟩ := t.physical_expansion hr hc hf d q hb hz hu j r w u (l.trans s)
  have y : IntegrableOn (fun x => exp (-f x/z - cubic z U x)) T := by
    by_contra a
    exact o.ne' (integral_undef a)
  have m := log_le_log p (setIntegral_mono_set y (Eventually.of_forall fun _ =>
    (exp_pos _).le) (Eventually.of_forall fun _ hx => s hx))
  dsimp only
  constructor <;> linarith

end Well
end Coordinates

end KSVacuum.Hessian
