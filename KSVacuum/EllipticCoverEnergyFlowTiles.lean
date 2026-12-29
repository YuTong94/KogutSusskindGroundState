import KSVacuum.EllipticCoverEnergyFlowProjected

/-!
# Half-open cells of the infinite cover and their local norm bound
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

open PeriodicGrid Fin.CommRing
variable {r : ℕ} {g f g' f' : AxisMap k} {j : Index}
  {B c α R t : ℝ} {a : Fin 3} {x y τ u v : ℤ}
  {X Y : VectorField Energy.Lattice 2}
open PeriodicGrid.Forms
variable {S : Finset Point} {v : Energy.Lattice} {U : Coeff}

def corner (g f : AxisMap k) (v : Energy.Lattice) : Energy.Lattice :=
  (v.1,g.t v.2.1,f.t v.2.2)

def offsets (g f : AxisMap k) (v : Energy.Lattice) : Finset Point :=
  Ico 0 (g.t (v.2.1+1)-g.t v.2.1) ×ˢ Ico 0 (f.t (v.2.2+1)-f.t v.2.2)

theorem offsets_small (g f : AxisMap k) (v : Energy.Lattice) : Small k (offsets g f v) := by
  intro z h
  simp only [offsets,mem_product,mem_Ico] at h
  have a := (g.span v.2.1).2
  have b := (f.span v.2.2).2
  unfold radius
  exact_mod_cast (show max z.1.natAbs z.2.natAbs ≤ k*4 by omega)

theorem corner_distance (g f : AxisMap k) (v : Energy.Lattice) (j : Index) :
    rootDist v j ≤ distance k (corner g f v - shiftByRoot g f j) := by
  have a := gap_nat g v.2.1 j.2.2.1
  have b := gap_nat f v.2.2 j.2.2.2
  have q : 0 < (k:ℝ) := by exact_mod_cast g.large
  simp only [rootDist,distance,corner,shiftByRoot,Prod.fst_sub,Prod.snd_sub]
  apply add_le_add_left
  rw [le_div_iff₀ q,mul_comm]
  unfold radius
  exact_mod_cast (show k * max (v.2.1-j.2.2.1).natAbs (v.2.2-j.2.2.2).natAbs ≤
      max (g.t v.2.1-g.t j.2.2.1).natAbs (f.t v.2.2-f.t j.2.2.2).natAbs by
    rw [mul_max_of_nonneg _ _ (Nat.zero_le k)]
    exact max_le_max a b)

theorem Pulse.patch (z : CompleteGrid g f c B α) (hc : 0 < c) (e : scale c ≤ B) (w : Rate B α)
    (h : Pulse g f c j X) (v : Energy.Lattice) (s : Small k S) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (a : Fin 3) :
    ∑ i ∈ S, ‖inside axes k c t X a (atOffset v i)‖^2 ≤
      (sitePrice B α * exp (-(α/2/2) * distance k (v - shiftByRoot g f j)))^2 := by
  rcases j with ⟨τ,i,x,y⟩
  obtain ⟨g',f',p,q,m,⟨D⟩⟩ := z x y i
  let l := shiftByRoot g f (τ,i,x,y)
  have u := patch_cost D.control hc e w g.large s ht (v-l) a
  refine le_trans (le_of_eq (sum_congr rfl ?_)) u
  intro b _
  rw [← embed_inside k hc,← h.fields p q m hc D,reposition,move_at]
  have r : atOffset (v-l) b + (τ,g.t x,f.t y) = atOffset v b := by
    simp [atOffset,l,shiftByRoot,add_assoc]
  rw [r]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
