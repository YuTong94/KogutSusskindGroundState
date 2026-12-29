import KSVacuum.CoverKernelReflectFrame
import KSVacuum.CoverKernelFineTranspose

/-!
# Splitting a torus into all tangential slices and independent normal links
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

def sliceEdge (N M T : ℕ) :
    ((ZMod T × SpatialEdge N M) ⊕ (ZMod T × SpatialSite N M)) ≃ Edge N M T where
  toFun
    | .inl (t,e) => horizontal t e
    | .inr (t,x) => (point x t,2)
  invFun e :=
    let x : SpatialSite N M := (e.1.1,e.1.2.1)
    match directions e.2 with
    | some i => .inl (e.1.2.2,x,i)
    | none => .inr (e.1.2.2,x)
  left_inv := by
    rintro (⟨t,x,i⟩|⟨t,x⟩)
    · cases i <;> rfl
    rfl
  right_inv := by
    rintro ⟨v,i⟩
    fin_cases i <;> rfl

def layers (N M T : ℕ) : (Edge N M T → GroupQ) ≃ᵐ
    ((ZMod T → Layer N M) × (ZMod T → Frames N M)) :=
  (MeasurableEquiv.piCongrLeft (fun _ => GroupQ) (sliceEdge N M T)).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => GroupQ)).trans
      ((MeasurableEquiv.curry (ZMod T) (SpatialEdge N M) GroupQ).prodCongr
        (MeasurableEquiv.curry (ZMod T) (SpatialSite N M) GroupQ)))

variable {N M T : ℕ}

theorem layers_apply (U : Edge N M T → GroupQ) :
    layers N M T U = (plane U,normal U) := rfl

theorem layers_plane (A : ZMod T → Layer N M) (g : ZMod T → Frames N M) :
    plane ((layers N M T).symm (A,g)) = A :=
  congrArg Prod.fst ((layers N M T).apply_symm_apply (A,g))

theorem layers_normal (A : ZMod T → Layer N M) (g : ZMod T → Frames N M) :
    normal ((layers N M T).symm (A,g)) = g :=
  congrArg Prod.snd ((layers N M T).apply_symm_apply (A,g))

variable [NeZero N] [NeZero M] [NeZero T]

abbrev periodicLaw {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (T : ℕ) [NeZero T] :=
  Measure.pi fun _ : ZMod T => μ

theorem layers_law :
    MeasurePreserving (layers N M T) (product probability (Edge N M T))
      ((periodicLaw (planeLaw N M) T).prod (periodicLaw (normalLaw N M) T)) := by
  let I := ZMod T × SpatialEdge N M
  let J := ZMod T × SpatialSite N M
  have a := (measurePreserving_piCongrLeft (fun _ => probability) (sliceEdge N M T)).symm
    (MeasurableEquiv.piCongrLeft (fun _ => GroupQ) _)
  have b := (measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : I ⊕ J => GroupQ) (fun _ => probability)).symm
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => GroupQ)).symm
  have d := (Slices.curry_law (ZMod T) (SpatialEdge N M) probability).prod
    (Slices.curry_law (ZMod T) (SpatialSite N M) probability)
  exact d.comp (b.comp a)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
