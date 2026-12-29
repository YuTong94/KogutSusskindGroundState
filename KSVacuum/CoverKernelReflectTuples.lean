import KSVacuum.CoverKernelReflectLayout

/-!
# Reindexing independent rectangular arrays on nonuniform strips
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {I : Type} (W : I → ℕ) {Ω : Type} [MeasurableSpace Ω]

abbrev Tuples (W : I → ℕ) (Ω : Type) := ∀ i, Fin (W i) → Ω

def tupleFrame (W : I → ℕ) (Ω : Type) [MeasurableSpace Ω] :
    Tuples W Ω ≃ᵐ ((Σ i, Fin (W i)) → Ω) where
  toFun x p := x p.1 p.2
  invFun y i j := y ⟨i,j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  measurable_invFun := measurable_pi_iff.mpr fun i =>
    measurable_pi_iff.mpr fun j => measurable_pi_apply (⟨i,j⟩ : Σ i, Fin (W i))

variable [Fintype I] (μ : Measure Ω) [IsProbabilityMeasure μ]

abbrev tupleLaw (W : I → ℕ) (μ : Measure Ω) :=
  Measure.pi fun i => Measure.pi fun _ : Fin (W i) => μ

theorem tuple_law : MeasurePreserving (tupleFrame W Ω) (tupleLaw W μ)
    (Measure.pi fun _ : (Σ i, Fin (W i)) => μ) := by
  refine ⟨(tupleFrame W Ω).measurable,(Measure.pi_eq (fun s _ => ?_)).symm⟩
  have e : (tupleFrame W Ω) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi (fun j => s ⟨i,j⟩)) := by
    ext f
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left]
    exact ⟨fun h i j => h ⟨i,j⟩,fun h p => h p.1 p.2⟩
  rw [MeasurableEquiv.map_apply,e,tupleLaw,Measure.pi_pi,Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun _ _ => Measure.pi_pi ..

theorem collect_tuples {J : Type} [Fintype J] (e : (Σ i, Fin (W i)) ≃ J) :
    MeasurePreserving (fun x : J → Ω => fun i j => x (e ⟨i,j⟩))
      (Measure.pi fun _ => μ) (tupleLaw W μ) :=
  ((tuple_law W μ).symm (tupleFrame W Ω)).comp
    ((measurePreserving_piCongrLeft (fun _ => μ) e).symm
      (MeasurableEquiv.piCongrLeft (fun _ => Ω) e))

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
