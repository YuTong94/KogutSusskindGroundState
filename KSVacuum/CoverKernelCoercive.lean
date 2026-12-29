import KSVacuum.CoverKernelExistence

/-!
# Resolvents on the full cover from positivity on finitely supported data
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {c V a b : ℝ} {k : ℕ}

/-- Uniform hypotheses before any trace is closed. The lower estimate is tested on
finitely supported vectors. Both absolute bounds are taken before periodization. -/
structure Coercive (G : Grid X) (α c C V : ℝ) (k : ℕ) (A : X → X → ℝ) : Prop where
  rate : 0 < α
  gap : 0 < c
  volume : 0 ≤ V
  growth : ∀ s, (localGrid G s).Growth V k
  row : Rows G α C A
  column : Rows G α C (fun x y => A y x)
  lower : ∀ s, Cube.Matrix.Lower (restrict A s) c

namespace Coercive
variable (h : Coercive G α c C V k A)
include h

theorem finite (s : Finset X) : Localized (localGrid G s) α c C (restrict A s) :=
  ⟨h.rate,h.gap,h.row.pos,⟨h.row.restrict_rows s,h.column.restrict_rows s⟩,h.lower s⟩

theorem exponent : 0 < decay α c C / 2 ∧ decay α c C / 2 ≤ α := by
  have v := decay_range h.rate h.gap h.row.pos
  exact ⟨half_pos v.1,by linarith [v.2,h.rate]⟩

theorem reduced : Rows G (decay α c C / 2) C A :=
  h.row.lower h.exponent.1.le h.exponent.2

theorem transposed (a b : ℝ) :
    Rows G (decay α c C / 2) (|a| * C + |b| * 1) (fun x y => affine A unit a b y x) := by
  have v := (h.column.lower h.exponent.1.le h.exponent.2).affine_rows
    (Rows.unit_rows G h.exponent.1.le) a b
  have e : (fun x y => affine A unit a b y x) = affine (fun x y => A y x) unit a b := by
    ext x y
    simp [affine,unit,eq_comm]
  rw [e]
  exact v

variable [Countable X]

theorem solve (u : 0 ≤ a) (v : 0 ≤ b) (t : 1 ≤ a+b) :
    ∃ B, Rows G (decay α c C/2) (bill V α c C k) B ∧
      comp (affine A unit a b) B = unit ∧ comp B (affine A unit a b) = unit := by
  have i := (h.finite ∅).bill_nonneg h.volume k
  refine inverse_exists (h.reduced.affine_rows (Rows.unit_rows G h.exponent.1.le) a b)
    (h.transposed a b) ?_ i ?_
  · intro s
    rw [restrict_pencil]
    exact Hessian.unit (pencil_lower (h.lower s) u b)
      ((margin_pos h.gap).trans_le (denominator h.gap u v t))
  intro s
  rw [restrict_pencil]
  exact ((h.finite s).pencil_bound (h.growth s) h.volume u v t).1

variable {f g : ℝ → ℝ}

/-- The inverse family is chosen on the cover, before any periodic quotient. -/
theorem path (r : Path f g) :
    ∃ K, Uniform G (decay α c C/2) (bill V α c C k) K ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (q : Period X I), q.Compatible A →
        Resolves q G (decay α c C/2) (bill V α c C k) A f g K := by
  have e (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ∃ B, Rows G (decay α c C/2) (bill V α c C k) B ∧
        comp (affine A unit (f t) (g t)) B = unit ∧ comp B (affine A unit (f t) (g t)) = unit := by
    obtain ⟨u,v,w⟩ := r.positive t ht
    exact h.solve u v w
  choose! K b y z using e
  refine ⟨K,⟨b,fun i j => (continuous_pencil h.reduced b r z y i j).intervalIntegrable⟩,?_⟩
  intro I _ _ q j
  exact Resolves.of_inverse h.reduced j b r z y

end Coercive

end KSVacuum.Hessian.Cover
