import KSVacuum.ForestFactor

/-!
# Splitting selected oriented coordinates of a product Haar field
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest

variable {I E G : Type} (b : I → E) (h : Function.Injective b) (o : I → Bool) [Group G]

def Chosen (e : E) := e ∈ Set.range b

abbrev Others := {e : E // ¬Chosen b e}

def signed (u : Bool) : Equiv.Perm G := if u then Equiv.refl _ else Equiv.inv _

theorem signed_at (u : Bool) (x : G) : signed u x = if u then x else x⁻¹ := by
  cases u <;> rfl

def selected : (E → G) ≃ (I → G) × (Others b → G) :=
  let e : I ≃ {s : E // Chosen b s} := Equiv.ofInjective b h
  let t := ((Equiv.piCongrLeft (fun _ => G) e).symm).trans
    (Equiv.piCongrRight (fun i => signed (o i)))
  (Equiv.piEquivPiSubtypeProd (Chosen b) (fun _ => G)).trans (t.prodCongr (Equiv.refl _))

theorem selected_eq (U : E → G) :
    selected b h o U = (fun i => if o i then U (b i) else (U (b i))⁻¹,fun i => U i.val) := by
  refine Prod.ext ?_ rfl
  funext i
  exact signed_at (o i) _

variable [Fintype I] [Fintype E] [MeasurableSpace G] [MeasurableInv G]
  (ν : Measure G) [IsProbabilityMeasure ν] [IsInvInvariant ν]

omit [IsProbabilityMeasure ν] in
theorem flip_law (u : Bool) : MeasurePreserving (signed u) ν ν := by
  cases u
  · exact measurePreserving_inv ν
  exact MeasurePreserving.id _

theorem selected_law :
    MeasurePreserving (selected b h o) (product ν E)
      ((product ν I).prod (product ν (Others b))) := by
  let e : I ≃ {s : E // Chosen b s} := Equiv.ofInjective _ h
  have a := measurePreserving_piEquivPiSubtypeProd (fun _ : E => ν) (Chosen b)
  have c := (measurePreserving_piCongrLeft (fun _ => ν) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ => G) e)
  have f (i : I) := flip_law ν (o i)
  have w : MeasurePreserving (fun U : E → G =>
      (fun i => signed (o i) (U (b i)), fun i : Others b => U i.val)) (product ν E)
      ((product ν I).prod (product ν (Others b))) :=
    (((measurePreserving_pi _ _ f).comp c).prod (MeasurePreserving.id _)).comp a
  exact w

end KSVacuum.Haar.Forest
