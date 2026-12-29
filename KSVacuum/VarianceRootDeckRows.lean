import KSVacuum.VarianceRootDeckTransport
import KSVacuum.EllipticCoverEnergyFlowCovariant

/-!
# Transporting individual tensor entries and the quadratic datum along period translations
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {N M T N' M' T' k d : ℕ}
  {φ : Vert N' M' T' → Vert N M T}
  {U : Edge N M T → GroupQ} {x : Vert N' M' T'} {i : Fin 3}
variable {n m l X Y : ℕ} {u v : Energy.Lattice}
  {g f : Uneven.AxisMap k} {c B β : ℝ}
  {D : Responses g f c} {G : Entries} {F : Coefficient d}
  (q₁ : g.Repeats n X) (q₂ : f.Repeats m Y) (grid : CompleteGrid g f c B β) (hc : 0 < c)

def offsetSlots (w : Energy.Lattice) (d : ℕ) : Slots d ≃ Slots d :=
  Equiv.piCongrRight fun _ => (indexShift w).prodCongr (Equiv.refl _)

theorem offsetSlots_apply (w : Energy.Lattice) (I : Slots d) (j : Fin d) :
    offsetSlots w d I j = (Energy.offset w (I j).1,(I j).2) := rfl

def RepeatingEntry (n m l : ℕ) (F : Coefficient d) : Prop :=
  ∀ v s I, F (v + Energy.stride l n m s) (offsetSlots (Energy.stride l n m s) d I) = F v I

def RepeatingClassical (n m l : ℕ) (G : Entries) : Prop :=
  ∀ d ∈ Icc 3 10, RepeatingEntry n m l (G 0 d)

theorem extract_stride (h : project n m l v = project n m l u) :
    ∃ s, v + Energy.stride l n m s = u := by
  apply (Energy.translate_iff l n m v u).mp
  exact congrArg (fun x : Vert n m l => (x.2.2,x.1,x.2.1)) h.symm

theorem offset_displacement (v w : Energy.Lattice) (e : Index) :
    displace (v+w) (Energy.Flow.origin (Energy.offset w e)) =
      displace v (Energy.Flow.origin e) := by
  simp [displace,Energy.offset,Energy.Flow.origin]

namespace MovesEdges
variable (h : MovesEdges φ) (U)
  (r : project n m l v = project n m l u)
  (e : φ (project N' M' T' v) = project N M T u)
include h

theorem monomial_transport (w : Energy.Lattice)
    (e : φ (project N' M' T' v) = project N M T (v+w)) (I : Slots d) :
    monomial v (U ∘ mapLinks φ) I = monomial (v+w) U (offsetSlots w d I) := by
  unfold monomial
  refine prod_congr rfl fun j _ => ?_
  simp only [Series.component,offsetSlots_apply,h.angle,e,offset_displacement]
  rfl

include r e

theorem tensor (hf : RepeatingEntry n m l F) :
    evaluate F v (U ∘ mapLinks φ) = evaluate F u U := by
  obtain ⟨s,rfl⟩ := extract_stride r
  unfold evaluate
  conv_rhs => rw [← (offsetSlots (Energy.stride l n m s) d).tsum_eq
    (contribution F (v + Energy.stride l n m s) U)]
  apply tsum_congr
  intro I
  exact congrArg₂ (· * ·) (hf v s I).symm
    (h.monomial_transport U (Energy.stride l n m s) e I)

include q₁ q₂ grid hc in
theorem quadratic (a : Fin 3) :
    D.value v (datum v (U ∘ mapLinks φ) a) = D.value u (datum u U a) := by
  obtain ⟨s,rfl⟩ := extract_stride r
  rw [D.shift_value q₁ q₂ l s grid hc]
  apply congrArg (D.value v)
  funext i
  rw [Function.comp_apply,datum,datum,h.angle,e,offset_displacement]
  rfl

end MovesEdges

end KSVacuum.Haar.Forest.Rect.Mesh
