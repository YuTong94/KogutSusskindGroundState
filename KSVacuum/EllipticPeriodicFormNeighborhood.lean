import KSVacuum.EllipticPeriodicFormSection

/-!
# Readout neighborhoods and uniform size of a rectangular stencil
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

open Hessian

def neighbors (x : Plane m l) := univ.filter fun y => (grid m l).d x y ≤ 7

def part (g f : AxisMap k) (N M : ℕ) [NeZero N] [NeZero M] (W : Finset (Plane m l)) :=
  univ.filter fun u : Plane N M => inCell g f m l u ∈ W

def zone (g f : AxisMap k) (N M L : ℕ) [NeZero N] [NeZero M] (W : Finset (Plane m l)) :=
  (part g f N M W).image (pick g f m l L)

def windowSites (g f : AxisMap k) (N M : ℕ) [NeZero N] [NeZero M] (j : Plane m l) :=
  univ.filter (fun u : Plane N M => (grid N M).d u (anchorAt g f N M j) ≤ 4*k)

omit [NeZero m] [NeZero l] in
theorem window_size (g f : AxisMap k) (j : Plane m l) :
    ((windowSites g f N M j).card:ℝ) ≤ (16*k:ℝ)^2 := by
  have v : (grid N M).Volume 4 2 := by
    convert (Grid.cycle_volume N).box (Grid.cycle_volume M) (by norm_num) using 1
    norm_num
  have b : windowSites g f N M j ⊆
      (grid N M).ball (((4*k:ℕ):ℝ)+1) (anchorAt g f N M j) := by
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have a := (mem_filter.mp hu).2
    push_cast
    exact a.trans_lt (lt_add_one _)
  apply (Nat.cast_le.mpr (card_le_card b)).trans
  apply (v _ _).trans
  have e : 1 ≤ (k:ℝ) := by exact_mod_cast g.large
  push_cast
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + 4*(k:ℝ) ≤ 8*k by linarith) 2) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

theorem sites_subset (w : g.Regular m N) (p : f.Regular l M) {x j : Plane m l}
    (b : (grid m l).d j x ≤ 1) :
    windowSites g f N M j ⊆ part g f N M (neighbors x) := by
  intro v hv
  have a := (mem_filter.mp hv).2
  rw [Grid.flip] at a b
  let y := inCell g f m l v
  have r : 0 < (k:ℝ) := by exact_mod_cast g.large
  have e : (grid m l).d j y ≤ 6 := by
    apply le_of_mul_le_mul_left _ r
    apply (anchor_spacing w p j y).trans
    refine ((grid N M).tri _ v _).trans ?_
    have q := inCell_dist w.toRepeats p.toRepeats v
    change (grid N M).d v (anchorAt g f N M y) ≤ _ at q
    linarith
  exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,
    ((grid m l).tri x j y).trans (by linarith)⟩⟩

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
