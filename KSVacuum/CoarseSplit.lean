import KSVacuum.LayerTaper

/-!
# A Haar spacetime grid split into two congruent bands and all unused edges
-/

noncomputable section
open MeasureTheory Set
open scoped Quaternion
namespace KSVacuum.Bands.Geometry
open Haar

variable {κ ι V : Type} {r s t d e D : ℝ}

abbrev Slots (κ ι : Type) := (κ ⊕ κ) ⊕ ι
abbrev Chart (κ ι : Type) := ((κ → GroupQ) × (κ → GroupQ)) × (ι → GroupQ)

def aSlot (i : κ) : Slots κ ι := .inl (.inl i)
def bSlot (i : κ) : Slots κ ι := .inl (.inr i)
def rest (i : ι) : Slots κ ι := .inr i

def combine (p : (κ → GroupQ) × (ι → GroupQ)) (i : κ ⊕ ι) : GroupQ :=
  Sum.elim p.1 p.2 i

def assemble (z : Chart κ ι) := combine (combine z.1,z.2)

theorem combine_law (κ ι : Type) [Fintype κ] [Fintype ι] : MeasurePreserving combine
    ((product probability κ).prod (product probability ι)) (product probability (κ ⊕ ι)) :=
  measurePreserving_sumPiEquivProdPi_symm (X := fun _ : κ ⊕ ι => GroupQ) (fun _ => probability)

def chartLaw (κ ι : Type) [Fintype κ] [Fintype ι] :=
  ((product probability κ).prod (product probability κ)).prod (product probability ι)

theorem assemble_law (κ ι : Type) [Fintype κ] [Fintype ι] :
    MeasurePreserving assemble (chartLaw κ ι) (product probability (Slots κ ι)) :=
  (combine_law (κ ⊕ κ) ι).comp ((combine_law κ κ).prod (MeasurePreserving.id _))

theorem assembly {U W P : Slots κ ι → GroupQ}
    (a : EqOn P U (range aSlot)) (b : EqOn P W (range bSlot)) :
    assemble ((U ∘ aSlot,W ∘ bSlot),P ∘ rest) = P := by
  funext i
  rcases i with (j|j)|j
  · exact (a (mem_range_self j)).symm
  · exact (b (mem_range_self j)).symm
  · rfl

theorem patch_assembly {x y : κ → GroupQ} {u v : ι → GroupQ} (hr : 0 < r)
    (h : v ∈ patch u r) :
    assemble ((x,y),v) ∈ patch (assemble ((x,y),u)) r := by
  intro i
  rcases i with j|j
  · change ‖reprQ (combine (x,y) j) - reprQ (combine (x,y) j)‖ < r
    rwa [sub_self,norm_zero]
  exact h j

end KSVacuum.Bands.Geometry
