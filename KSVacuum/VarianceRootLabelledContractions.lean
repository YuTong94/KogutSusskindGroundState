import KSVacuum.VarianceRootLabelledMorse
import KSVacuum.VarianceRootLabelledGradient

/-!
# Free-slot traces and ordered pair contractions retaining strict exponent margins
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A] [Fintype J]
  {G : Hessian.Grid I} {c : A → I} {ρ : J → I} {i j : I} {M : Set I}
  {α β B C D V L : ℝ} {s n r d : ℕ} {T Y : (A → ℝ) → (J → ℝ) → ℝ}
  (p : 0 < β) (l : β < α)

include p l in
theorem Labelled.spend {f : (A → ℝ) → ℝ} {x : A → ℝ}
    (h : Labelled G c α n B x i M f) (m : j ∈ M) :
    Labelled G c β n (B * attenuate G (α-β) i j) x i M f := by
  have e := (h.shared p l m).normalize (one_le_exp_iff.mpr (mul_nonneg p.le (G.nonneg ..)))
  apply e.enlarge
  rw [mul_assoc,attenuate,attenuate,← exp_add]
  exact le_of_eq (by ring_nf)

theorem Labelled.free (h : Labelled G (Sum.elim ρ c) α (n+1) B 0 i M (mix T)) (u : J) :
    Labelled G (Sum.elim ρ c) α n B 0 i (insert (ρ u) M) (mix (fun y => grad u (T y))) :=
  (h.derivative (Sum.inl u)).congr (free_slice_germ h.smooth u).symm

variable [Fintype I] (a : Packed G ρ V D s)
include p l a

theorem Labelled.trace_free (h : Labelled G (Sum.elim ρ c) α (n+2) B 0 i M (mix T)) :
    Labelled G (Sum.elim ρ c) β n (B * packedShellPrice V D (α-β) s) 0 i M
      (mix (fun y => lap (T y))) := by
  apply a.fold (F := fun u => mix (fun y => grad u (grad u (T y))))
    (sub_pos.mpr l) h.price
  intro u
  have d := ((h.free u).free u).spend p l (Set.mem_insert ..)
  exact d.forget ((Set.subset_insert ..).trans (Set.subset_insert ..))

theorem Labelled.join_free (h : Labelled G (Sum.elim ρ c) α (n+1) B 0 i M (mix T))
    (v : 0 ≤ C)
    (z : ∀ u, Labelled G (Sum.elim ρ c) α n C 0 (ρ u) ∅ (mix (fun y => grad u (Y y)))) :
    Labelled G (Sum.elim ρ c) β n (linkPrice V D (α-β) B C s n) 0 i M
      (mix (fun y => join (T y) (Y y))) := by
  have t := a.attach p l h.price v (fun u => h.free u) z
  rw [Set.union_empty] at t
  exact t

end KSVacuum.Perturbed.Variance.Roots
