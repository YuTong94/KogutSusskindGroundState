import KSVacuum.BandSeparation

/-!
# Pasting two fields and undoing the two gauges on their own bands

No consistency of the two frames is needed away from the bands.
-/

noncomputable section
open Set NormedSpace
open scoped Quaternion
namespace KSVacuum.Bands.Geometry
open Haar

variable {r s t d e : ℝ}

variable {ι V : Type} {U W : ι → GroupQ} {b : ι → ℝ}

variable {A B : Set ι}

namespace Grid
variable {G : Grid V ι}

def inFrame (G : Grid V ι) (U : ι → GroupQ) (r : ℝ) :=
  ∃ g : V → GroupQ, small (G.act g U) r

namespace Separated
variable (v : G.Separated A B r)

include v in
theorem paste (a : G.regular U d) (h : G.inFrame U r) (b : G.regular W d)
    (k : G.inFrame W r) :
    ∃ P, EqOn P U A ∧ EqOn P W B ∧ G.regular P (d+72*r^2) := by
  classical
  obtain ⟨g,hg⟩ := h
  obtain ⟨j,hj⟩ := k
  let m := (G.vertices A).piecewise g j
  have l : EqOn m g (G.vertices A) := fun _ e => by simp [m,e]
  have z : EqOn m j (G.vertices B) :=
    fun _ e => by simp [m,disjoint_right.mp v.disjoint e]
  let P := v.join (G.act g U) (G.act j W)
  refine ⟨G.act m⁻¹ P,?_,?_,G.gauge m⁻¹ (v.regular (G.gauge g a) hg (G.gauge j b) hj)⟩
  · intro i hi
    exact G.restore (l (Or.inl (mem_image_of_mem _ hi))) (l (Or.inr (mem_image_of_mem _ hi)))
      (v.agrees_left _ _ hi)
  intro i hi
  exact G.restore (z (Or.inl (mem_image_of_mem _ hi))) (z (Or.inr (mem_image_of_mem _ hi)))
    (v.agrees_right _ _ hi)

include v in
theorem completion (a : G.regular U d) (h : G.inFrame U r) (b : G.regular W d)
    (k : G.inFrame W r) (budget : d + 72*r^2 + 4*e ≤ t) :
    ∃ P, EqOn P U A ∧ EqOn P W B ∧ patch P e ⊆ {R | G.regular R t} := by
  obtain ⟨P,y,z,hP⟩ := v.paste a h b k
  exact ⟨P,y,z,fun R hR f hf =>
    (G.margin hP (W := R) (fun i => (hR i).le) f hf).trans budget⟩

end Separated
end Grid
end KSVacuum.Bands.Geometry
