import KSVacuum.CoverKernelReflectTuples

/-!
# Nonuniform cuts of the periodic normal coordinate
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

structure Cut (T J : ℕ) (W : ZMod J → ℕ) where
  point : ZMod J → ZMod T
  advance : ∀ i, point (i+1) = point i + ↑(W i + 1)
  cover : Function.Bijective (fun p : Σ i, Fin (W i+1) => point p.1 + ↑p.2.val)

namespace Cut

variable {T J : ℕ} {W : ZMod J → ℕ} (D : Cut T J W)

def order : (Σ i, Fin (W i + 1)) ≃ ZMod T := Equiv.ofBijective _ D.cover

def addBase (W : ZMod J → ℕ) : ZMod J ⊕ (Σ i, Fin (W i)) ≃ (Σ i, Fin (W i+1)) where
  toFun
    | .inl i => ⟨i,0⟩
    | .inr ⟨i,j⟩ => ⟨i,j.succ⟩
  invFun p := Fin.cases (.inl p.1) (fun j => .inr ⟨p.1,j⟩) p.2
  left_inv := by
    rintro (i|⟨i,j⟩)
    · rfl
    rfl
  right_inv := by
    rintro ⟨i,j⟩
    cases j using Fin.cases <;> rfl

def boundaries : ZMod J ⊕ (Σ i, Fin (W i)) ≃ ZMod T := (addBase W).trans D.order

variable [NeZero J] [NeZero T] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem frame_law : MeasurePreserving
    (fun x : ZMod T → Ω => fun i (j : Fin (W i+1)) => x (D.point i + ↑j.val))
    (periodicLaw μ T) (tupleLaw (fun i => W i+1) μ) :=
  collect_tuples _ μ D.order

theorem state_law : MeasurePreserving
    (fun x : ZMod T → Ω => (fun i => x (D.point i),
      fun i (j : Fin (W i)) => x (D.point i + ↑j.succ.val)))
    (periodicLaw μ T) ((periodicLaw μ J).prod (tupleLaw W μ)) := by
  have a := (measurePreserving_piCongrLeft (fun _ => μ) D.boundaries).symm
    (MeasurableEquiv.piCongrLeft (fun _ => Ω) _)
  have b := measurePreserving_sumPiEquivProdPi
    (X := fun _ : ZMod J ⊕ (Σ i, Fin (W i)) => Ω) (fun _ => μ)
  have c := ((MeasurePreserving.id (periodicLaw μ J)).prod
    ((tuple_law W μ).symm (tupleFrame W Ω))).comp (b.comp a)
  have s : (fun x : ZMod T → Ω => fun i => x (D.point i)) =
      fun x i => x (D.point i + ↑(0 : ℕ)) := by simp
  simp_rw [show ∀ x : ZMod T → Ω, (fun i => x (D.point i)) =
    (fun i => x (D.point i + ↑(0 : ℕ))) from fun x => congrFun s x]
  exact c

end Cut

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
