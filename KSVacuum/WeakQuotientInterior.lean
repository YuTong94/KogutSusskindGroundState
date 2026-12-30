import KSVacuum.WeakQuotientRoots

/-!
# Bijection from the lost parameters onto the oriented forest coordinates
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Physical.PW.Micro KSVacuum.QuotientVolume.Interval
open Fin.CommRing
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
    {P : Rect.Mesh d N N (S*d) M M S}

namespace Aligned
variable (h : Aligned P)

def node (z : h.anchors.Lost S d) : P.Internal × Fin 3 :=
  let w := coordinate N S d (z.1,z.2.val)
  (⟨w.1,mt (h.coordinate_root z.1 z.2.val).mp z.2.property⟩,w.2)

theorem node_injective : Function.Injective h.node := by
  rintro ⟨j,x⟩ ⟨k,y⟩ e
  have u := congrArg (fun p : P.Internal × Fin 3 => (p.1.val,p.2)) e
  have z : (j,x.val) = (k,y.val) := (coordinate N S d).injective u
  have t := congrArg Prod.fst z
  have r := congrArg Prod.snd z
  exact Prod.ext t (Subtype.ext r)

theorem node_surjective : Function.Surjective h.node := by
  rintro ⟨x,c⟩
  obtain ⟨⟨j,v⟩,e⟩ := (coordinate N S d).surjective (x.val,c)
  have q : ¬kept (NeZero.pos N) h.anchors.sites v := by
    rw [← h.coordinate_root j,e]
    exact x.property
  refine ⟨(j,⟨v,q⟩),Prod.ext (Subtype.ext ?_) ?_⟩
  · exact congrArg Prod.fst e
  have t := congrArg Prod.snd e
  exact t

def nodes : h.anchors.Lost S d ≃ P.Internal × Fin 3 :=
  Equiv.ofBijective _ ⟨h.node_injective,h.node_surjective⟩

theorem nodes_apply (z : h.anchors.Lost S d) :
    ((h.nodes z).1.val,(h.nodes z).2) = coordinate N S d (z.1,z.2.val) := rfl

end Aligned

end KSVacuum.QuotientVolume.Torus
