import KSVacuum.VarianceRootMarked

/-!
# One decay bound for any spatial leg or retained label of a mixed jet
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A]
  {G : Hessian.Grid I} {c : A → I} {i j k : I} {M N T : Set I} {x : A → ℝ}
  {α β γ B C D V L : ℝ} {s n r : ℕ} {f g : (A → ℝ) → ℝ}

/-- The root, the variables, and the indices over which we later contract
may have different types. The decay applies to any one chosen label,
including labels already retained by previous derivatives. -/
structure Labelled (G : Hessian.Grid I) (c : A → I) (α : ℝ) (n : ℕ)
    (B : ℝ) (x : A → ℝ) (i : I) (M : Set I) (f : (A → ℝ) → ℝ) : Prop where
  test : Test x n (fun a => attenuate G α i (c a)) B f
  mark : ∀ j ∈ M, ∀ r ≤ n, ∀ u : Fin r → A, |entry f x u| ≤ B * attenuate G α i j

namespace Labelled

variable (h : Labelled G c α n B x i M f)
include h

theorem smooth : ContDiffAt ℝ ∞ f x := h.test.smooth

theorem price : 0 ≤ B := h.test.pos

theorem value : |f x| ≤ B := h.test.value

theorem leg (e : r ≤ n) (u : Fin r → A) (a : Fin r) :
    |entry f x u| ≤ B * attenuate G α i (c (u a)) := h.test.leg _ e u a

theorem pin (e : j ∈ M) : Test x n (fun _ => 1) (B * attenuate G α i j) f :=
  ⟨h.smooth,mul_nonneg h.price (exp_pos _).le,h.mark _ e,fun r t u _ => by
    rw [mul_one]
    exact h.mark j e r t u⟩

theorem congr (e : g =ᶠ[𝓝 x] f) : Labelled G c α n B x i M g :=
  ⟨h.test.congr e,fun _ l => ((h.pin l).congr e).bound⟩

theorem weaken (p : β ≤ α) (q : r ≤ n) (y : B ≤ C) (t : N ⊆ M) :
    Labelled G c β r C x i N f := by
  have u (j : I) : B * attenuate G α i j ≤ C * attenuate G β i j :=
    mul_le_mul y (attenuate_mono G p _ _) (exp_pos _).le (h.price.trans y)
  exact ⟨⟨h.smooth,h.price.trans y,fun _ e w => (h.test.bound _ (e.trans q) w).trans y,
      fun _ e w a => (h.leg (e.trans q) w a).trans (u _)⟩,
    fun j hj _ e w => (h.mark _ (t hj) _ (e.trans q) w).trans (u _)⟩

theorem forget (t : N ⊆ M) : Labelled G c α n B x i N f :=
  h.weaken le_rfl le_rfl le_rfl t

theorem shrink (q : r ≤ n) : Labelled G c α r B x i M f :=
  h.weaken le_rfl q le_rfl Set.Subset.rfl

theorem reduce (p : β ≤ α) : Labelled G c β n B x i M f :=
  h.weaken p le_rfl le_rfl Set.Subset.rfl

theorem enlarge (y : B ≤ C) : Labelled G c α n C x i M f :=
  h.weaken le_rfl le_rfl y Set.Subset.rfl

omit h

theorem derivative (a : A) (h : Labelled G c α (n+1) B x i M f) :
    Labelled G c α n B x i (insert (c a) M) (grad a f) := by
  refine ⟨h.test.derivative a,?_⟩
  rintro _ (rfl|h₀)
  · exact (h.test.charged a).bound
  exact ((h.pin h₀).derivative a).bound

theorem initial (y : ContDiffAt ℝ ∞ f x) (v : |f x| ≤ B)
    (w : ∀ j ∈ M, |f x| ≤ B * attenuate G α i j) : Labelled G c α 0 B x i M f := by
  refine ⟨⟨y,(abs_nonneg _).trans v,?_,?_⟩,?_⟩
  · intro r e u
    have a := Nat.eq_zero_of_le_zero e
    subst r
    rwa [at_empty]
  · intro r e u a
    have := a.isLt
    omega
  intro j hj r e u
  have a := Nat.eq_zero_of_le_zero e
  subst r
  rw [at_empty]
  exact w j hj

theorem assemble (z : Labelled G c α 0 B x i M f)
    (g : ∀ a, Labelled G c α n B x i (insert (c a) M) (grad a f)) :
    Labelled G c α (n+1) B x i M f := by
  refine ⟨⟨z.smooth,z.price,?_,?_⟩,?_⟩
  · rintro (_|r) e u
    · rw [at_empty]; exact z.value
    rw [at_last z.smooth]
    exact (g _).test.bound r (by omega) _
  · rintro (_|r) e u a
    · exact Fin.elim0 a
    rw [at_last z.smooth]
    refine Fin.lastCases ?_ (fun j => ?_) a
    · exact (g _).mark _ (Set.mem_insert ..) r (by omega) _
    exact (g _).leg (by omega) (Fin.init u) j
  rintro j hj (_|r) e u
  · exact z.mark j hj 0 le_rfl u
  rw [at_last z.smooth]
  exact (g _).mark j (Set.mem_insert_of_mem _ hj) r (by omega) _

end Labelled

end KSVacuum.Perturbed.Variance.Roots
