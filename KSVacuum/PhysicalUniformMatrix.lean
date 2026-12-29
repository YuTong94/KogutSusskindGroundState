import KSVacuum.PWEntries
import KSVacuum.PhysicalUniformGap
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Unit quaternions and the fundamental matrix representation of SU(2)

The model uses the unit quaternions with Haar probability. The matrix
representation below is a topological group isomorphism. It carries this
probability to Haar probability and agrees with the trace used
in the plaquette energy.
-/

noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate Quaternion
namespace KSVacuum.Physical.UniformGap.MatrixModel

open Haar PW

abbrev SU := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)

def mat (q : GroupQ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![A q, B q; -conj (B q), conj (A q)]

theorem mat_mul (p q : GroupQ) : mat (p*q) = mat p * mat q := by
  unfold mat
  rw [A_mul,B_mul,Matrix.mul_fin_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem member (q : GroupQ) : mat q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hd : (mat q).det = 1 := by
    rw [mat,Matrix.det_fin_two_of,mul_neg,sub_neg_eq_add]
    exact PW.unitarity q
  have hs : star (mat q) = Matrix.adjugate (mat q) := by
    unfold mat
    rw [Matrix.star_eq_conjTranspose,Matrix.adjugate_fin_two_of]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff]
  refine ⟨?_,hd⟩
  rw [hs,Matrix.mul_adjugate,hd,one_smul]

theorem injective : Function.Injective mat := by
  intro p q h
  have a : A p = A q := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have b : B p = B q := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  exact Subtype.ext (Quaternion.ext _ _ (congrArg Complex.re a) (congrArg Complex.im a)
    (congrArg Complex.re b) (congrArg Complex.im b))

/-- The adjugate equals the conjugate transpose. Thus the first row
recovers all four real coordinates and determines the second row. -/
theorem onto (U : SU) : ∃ q : GroupQ, mat q = U.val := by
  have h : star U.val * U.val = 1 := U.property.1.1
  have d : U.val.det = 1 := U.property.2
  have e : adjugate U.val = star U.val := by
    calc
      _ = (star U.val * U.val) * adjugate U.val := by rw [h,one_mul]
      _ = _ := by rw [mul_assoc,mul_adjugate,d,one_smul,mul_one]
  rw [adjugate_fin_two] at e
  have a : U.val 1 1 = conj (U.val 0 0) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) e
  have b : -U.val 1 0 = conj (U.val 0 1) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) e
  have c : U.val 1 0 = -conj (U.val 0 1) := neg_eq_iff_eq_neg.mp b
  rw [det_fin_two,a,c,mul_neg,sub_neg_eq_add] at d
  have s := congrArg Complex.re d
  simp only [Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.one_re] at s
  let q : ℍ := ⟨(U.val 0 0).re,(U.val 0 0).im,(U.val 0 1).re,(U.val 0 1).im⟩
  have hq : ‖q‖ = 1 := by
    have k : ‖q‖^2 = 1 := by
      rw [Quadrature.Hopf.norm_components]
      dsimp only [q]
      linarith only [s]
    nlinarith only [k,norm_nonneg q]
  refine ⟨Haar.unit q hq,?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact c.symm
  · exact a.symm

def representation : GroupQ ≃* SU where
  toEquiv := Equiv.ofBijective (fun q => (⟨mat q,member q⟩ : SU))
    ⟨fun _ _ h => injective (congrArg Subtype.val h),fun U => by
      obtain ⟨q,h⟩ := onto U
      exact ⟨q,Subtype.ext h⟩⟩
  map_mul' p q := Subtype.ext (mat_mul p q)

theorem topology : Continuous representation ∧ Continuous representation.symm := by
  have hm : Continuous mat := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j
    · exact continuous_A
    · exact continuous_B
    · exact (Complex.continuous_conj.comp continuous_B).neg
    · exact Complex.continuous_conj.comp continuous_A
  have he : Continuous representation := hm.subtype_mk member
  exact ⟨he,Continuous.continuous_symm_of_equiv_compact_to_t2 (f := representation.toEquiv) he⟩

theorem haar_probability : IsProbabilityMeasure (probability.map representation) ∧
    Measure.IsHaarMeasure (probability.map representation) := by
  let : Measure.IsHaarMeasure probability := by unfold probability; infer_instance
  exact ⟨inferInstance,Measure.isHaarMeasure_map_of_isFiniteMeasure probability
    representation.toMonoidHom topology.1 representation.surjective⟩

theorem trace_eq (q : GroupQ) : (mat q).trace = (fundTrace (reprQ q) : ℂ) := by
  rw [mat,Matrix.trace_fin_two_of,fundTrace]
  apply Complex.ext <;> simp [A,Quadrature.Hopf.a,two_mul]

/-- The order of the four factors is that of the spatial plaquette. -/
theorem plaquette_trace (a b c d : GroupQ) :
    (mat a * mat b * star (mat c * mat d)).trace =
      (fundTrace ((reprQ a * reprQ b) * star (reprQ c * reprQ d)) : ℂ) := by
  have h : star (mat (c*d)) = mat (c*d)⁻¹ := by
    change ((representation (c*d))⁻¹).val = (representation (c*d)⁻¹).val
    rw [map_inv]
  have h' : reprQ (c*d)⁻¹ = star (reprQ (c*d)) := rfl
  rw [← mat_mul,← mat_mul,h,← mat_mul,trace_eq,map_mul,h',map_mul,map_mul]

variable {N : ℕ} [NeZero N]

theorem product_law (N : ℕ) :
    MeasurePreserving (fun U : Config N => fun e => representation (U e))
      (law N) (Haar.product (probability.map representation) (Edge N)) :=
  measurePreserving_pi (fun _ => probability) (fun _ => probability.map representation)
    (f := fun _ => representation) (fun _ => ⟨topology.1.measurable,rfl⟩)

theorem gauge_action (g : Gauge N) (U : Config N) (e : Edge N) :
    representation (transform (NeZero.pos N) g U e) =
      representation (g e.1) * representation (U e) *
        (representation (g (target (NeZero.pos N) e)))⁻¹ := by
  rw [transform,reframe,map_mul,map_mul,map_inv]

def loopMatrix (U : Config N) (p : Sites N) : Matrix (Fin 2) (Fin 2) ℂ :=
  let M := fun v i => mat (U (lattice (NeZero.pos N) v,i))
  let v := liftSite p
  (M v .x * M (move v .x 1) .y) * star (M v .y * M (move v .y 1) .x)

theorem loop_trace (U : Config N) (p : Sites N) :
    (loopMatrix U p).trace = (fundTrace (plaquette (field (NeZero.pos N) U) (liftSite p)) : ℂ) := by
  unfold loopMatrix
  dsimp only
  rw [plaquette_trace]
  rfl

theorem plaquettes_eq (U : Config N) :
    plaquettes N U = ∑ p : Sites N, (2 - (loopMatrix U p).trace.re) := by
  unfold plaquettes
  simp_rw [loop_trace,Complex.ofReal_re]

/-- Equation (1) with the fundamental matrix trace on every square. -/
def matrixForm (N : ℕ) [NeZero N] (x : ℝ) (v : Domain N) :=
  casimir v / 2 + 2 / (x / (N : ℝ))^2 * ∫ U : Config N,
    (∑ p : Sites N, (2 - (loopMatrix U p).trace.re)) * ‖v.val U‖^2 ∂law N

theorem matrix_quadratic (N : ℕ) [NeZero N] (x : ℝ) : quadratic N x = matrixForm N x := by
  funext v
  unfold quadratic expectation matrixForm
  simp_rw [plaquettes_eq]

/-- The uniform bound with the matrix trace, in unit quaternion coordinates. -/
theorem matrix_gap {x₀ X : ℝ} (h₀ : 0 < x₀) (hX : x₀ ≤ X) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      ∀ x ∈ Set.Icc x₀ X, γ ≤ Variational.gap (matrixForm N x) := by
  obtain ⟨γ,hγ,b⟩ := theorem_one h₀ hX
  refine ⟨γ,hγ,?_⟩
  intro N _ f e x hx
  rw [← matrix_quadratic]
  exact b N f e x hx

end KSVacuum.Physical.UniformGap.MatrixModel
