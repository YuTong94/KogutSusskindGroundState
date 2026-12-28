import KSVacuum.GaugeFilling

/-!
# Explicit linear tapers over a prescribed number of layers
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

structure Layers (G : Grid V ι) (A : Set ι) where
  height : ι → ℝ
  nonnegative : ∀ i, 0 ≤ height i
  band : ∀ i ∈ A, height i = 0
  localHeight : ∀ f ∈ G.faces, ∀ i ∈ f.edges, ∀ j ∈ f.edges, |height i - height j| ≤ 1

namespace Layers
variable (p : G.Layers A) (q : G.Layers B)

def ramp (h : 0 ≤ r) : G.Taper A r where
  scale i := max 0 (1-r*p.height i)
  range i := ⟨le_max_left _ _,max_le zero_le_one
    (sub_le_self _ (mul_nonneg h (p.nonnegative _)))⟩
  fixed i e := by simp [p.band i e]
  gentle f hf i hi j hj := by
    have a := abs_le.mp (p.localHeight f hf i hi j hj)
    have z := mul_le_mul_of_nonneg_left a.1 h
    have k := mul_le_mul_of_nonneg_left a.2 h
    simp only [max_def]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

theorem zero (h : 0 ≤ r) {i : ι} (a : 1 ≤ r*p.height i) : (p.ramp h).scale i = 0 :=
  max_eq_left (by linarith)

def separate (h : 0 ≤ r) (away : Disjoint (G.vertices A) (G.vertices B))
    (gap : ∀ i, 2+r ≤ r*(p.height i + q.height i)) : G.Separated A B r where
  left := p.ramp h
  right := q.ramp h
  disjoint := away
  first i hi := q.zero h (by have k := gap i; rw [p.band i hi,zero_add] at k; linarith)
  second i hi := p.zero h (by have k := gap i; rw [q.band i hi,add_zero] at k; linarith)
  remote f hf := by
    by_cases e : ∀ i ∈ f.edges, 1 ≤ r*p.height i
    · exact Or.inl fun i hi => p.zero h (e i hi)
    push Not at e
    obtain ⟨i,hi,a⟩ := e
    refine Or.inr fun j hj => q.zero h ?_
    have b := (abs_le.mp (q.localHeight f hf i hi j hj)).2
    linarith [gap i,mul_le_mul_of_nonneg_left b h]

end Layers
end Grid
end KSVacuum.Bands.Geometry
