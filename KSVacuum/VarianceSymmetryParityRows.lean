import KSVacuum.VarianceRootDeckTensors

/-!
# The arithmetic mean of the two time translates has period one
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d n m l : ℕ} {F : Coefficient d} {G : Entries} {α C : ℝ}

def reverseLayer : Energy.Lattice := (-1,0,0)

def slideEntry (u : Energy.Lattice) (F : Coefficient d) : Coefficient d :=
  fun v I => F (v+u) (offsetSlots u d I)

def parityEntry (F : Coefficient d) : Coefficient d :=
  fun v I => (F v I + slideEntry reverseLayer F v I)/2

def parityMean (G : Entries) : Entries := fun j d => parityEntry (G j d)

theorem offsetSlots_add (u v : Energy.Lattice) (I : Slots d) :
    offsetSlots (u+v) d I = offsetSlots v d (offsetSlots u d I) := by
  funext i
  simp only [offsetSlots_apply,Energy.offset,Prod.fst_add,Prod.snd_add,add_assoc]

theorem slideEntry_add (u v : Energy.Lattice) (F : Coefficient d) :
    slideEntry (u+v) F = slideEntry u (slideEntry v F) := by
  funext x I
  simp only [slideEntry,offsetSlots_add,add_assoc]

theorem RepeatingEntry.slide (a : RepeatingEntry n m l F) (s : Energy.Lattice) :
    slideEntry (Energy.stride l n m s) F = F := by
  funext x I
  exact a x s I

theorem RepeatingEntry.parity (a : RepeatingEntry n m 2 F) :
    RepeatingEntry n m 1 (parityEntry F) := by
  intro x s I
  let u := Energy.stride 1 n m s
  change (slideEntry u F x I + slideEntry u (slideEntry reverseLayer F) x I)/2 = _
  unfold parityEntry
  rw [← slideEntry_add]
  let t : Energy.Lattice := (s.1 / 2,s.2)
  by_cases b : s.1 % 2 = 0
  · have h : u = Energy.stride 2 n m t := by
      refine Prod.ext ?_ rfl
      change s.1*(1:ℕ) = s.1/2*(2:ℕ)
      norm_num
      omega
    rw [h,add_comm _ reverseLayer,slideEntry_add,a.slide]
  have h : u = reverseLayer + Energy.stride 2 n m (t.1+1,t.2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change s.1*(1:ℕ) = -1 + (s.1/2+1)*(2:ℕ)
      norm_num
      omega
    · exact (zero_add _).symm
    exact (zero_add _).symm
  have r : u + reverseLayer = Energy.stride 2 n m t := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change s.1*(1:ℕ) + -1 = s.1/2*(2:ℕ)
      norm_num
      omega
    · exact add_zero _
    exact add_zero _
  rw [r,h,slideEntry_add,a.slide,a.slide,add_comm]

theorem RepeatingOutputs.parity (a : RepeatingOutputs n m 2 G) :
    RepeatingOutputs n m 1 (parityMean G) :=
  fun j hj d => (a j hj d).parity

end KSVacuum.Haar.Forest.Rect.Mesh
