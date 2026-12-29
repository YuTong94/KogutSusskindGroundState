import KSVacuum.RectGaugeTensor

/-!
# Isotropy of the assigned two-tensor follows from its diagonal colour sum
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Finset TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d N M T k : ℕ} {α J γ K C c : ℝ}
  {g f : Uneven.AxisMap k} {D : Responses g f c} {A : Coefficient d} {G : Entries}
  (b : Controlled A α C) (p : 0 < α) (v : Energy.Lattice) (h : GroupQ)
  (U : Edge N M T → GroupQ) (H : Vert N M T → GroupQ)

theorem colour_pair (D : Responses g f c) (e : Fin 2 → Index) (X : Fin 2 → Color) :
    colourSum (tensor D) v e X = TreeChart.Series.pair D v (e 0,e 1) * ∑ i, X 0 i * X 1 i := by
  rw [colourSum,mul_sum]
  symm
  let z := fun i : Fin 3 => fun _ : Fin 2 => i
  refine Fintype.sum_of_injective z (fun _ _ h => congrFun h 0) _ _ ?_ ?_
  · intro a ha
    have q : merge 2 (e,a) ∉ Set.range encode := by
      rintro ⟨b,t⟩
      apply ha
      refine ⟨b.1,?_⟩
      funext i
      have u := congrArg Prod.snd (congrFun t i)
      fin_cases i <;> exact u
    rw [unencoded v D q,zero_mul]
  intro i
  have t : merge 2 (e,z i) = encode (i,e 0,e 1) := by
    funext j
    fin_cases j <;> rfl
  rw [t,encoded,Fin.prod_univ_two]

theorem tensor_isotropic (D : Responses g f c) : Isotropic (tensor D) := by
  intro v e X h
  rw [colour_pair,colour_pair,turn_dot]

variable [NeZero N] [NeZero M] [NeZero T]

theorem quadratic_frame (t : Assignment D γ J K) (l : 0 < γ) :
    classicalPart D (changeFrame U H) = classicalPart D U := by
  rw [← tensor_term t l,← tensor_term t l]
  exact term_frame (tensor_bound t l) l U H (tensor_isotropic D)

theorem higher_frame (a : Series.Admissible G α C) (p : 0 < α) (s : ClassicalSymmetry G) :
    higher G (changeFrame U H) = higher G U := by
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨x,y⟩ := mem_Icc.mp hd
  exact term_frame (a 0 d (by unfold Local.Listed; omega) (by simp; omega)) p U H (s d hd)

theorem classical_frame (a : Series.Admissible G α C) (p : 0 < α) (s : ClassicalSymmetry G)
    (t : Assignment D γ J K) (l : 0 < γ) (σ : ℝ) :
    classicalEnergy D G σ (changeFrame U H) = classicalEnergy D G σ U := by
  rw [classicalEnergy,quadratic_frame U H t l,higher_frame U H a p s]
  rfl

end KSVacuum.Haar.Forest.Rect.Mesh
