import KSVacuum.CoverKernelSpanSnoc
import KSVacuum.CoverKernelSpanRow
import KSVacuum.RootedJetCurl

/-!
# The sharp weighted curl estimate at the total product pitch
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized.Span

open scoped Quaternion
open Atlas TreeChart Multiplicative Mesh
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy Exhaustion.Energy.Flow

variable {k n m l N M T : ℕ}
  [NeZero n] [NeZero m] [NeZero l] [NeZero k]
  {X Y L o d r p s : ℕ} [NeZero X] [NeZero Y] [NeZero L] [NeZero o]
  {u v : AxisMap r} {u' v' : AxisMap s} {c B β : ℝ}
variable {parent : PeriodicGrid.Family u' v' n m X Y c B β}
  {room : Context X Y L c B β}
  {C : Vert N M T → Vert n m l}
  {F : (Edge n m l → Color) → Edge N M T → ℍ}

/-- The physical curl estimate for arbitrary finite chains of compatible lifts. -/
theorem Chain.control (w : Chain room o d parent p C F)
    (x : Vert N M T) (i j : Fin 3) (δ : ℝ) (R : Edge n m l → Color)
    (pδ : 0 ≤ δ) (g : Growing (C x) β δ R) :
    ‖curl x i j (F R)‖ ≤ curlRate p (cost29 B β) * δ := by
  let W := curlRate p (cost29 B β) * δ
  have y (a : Fin 3) : |colour (curl x 0 1 (F R)) a| ≤ W ∧
      ∀ i, i ≠ 2 → |colour (curl x 2 i (F R)) a| ≤ W := by
    obtain ⟨J,z,f⟩ := w.signals R x a
    simpa only [Complex.norm_real,Real.norm_eq_abs] using f.bound δ pδ g
  have z : ∀ e, (F R e).re = 0 := w.skew R
  have mag : ‖curl x 0 1 (F R)‖ ≤ W :=
    from_colour _ (by simp [curl,z]) (fun a => (y a).1)
  have elec (i : Fin 3) (hi : i ≠ 2) : ‖curl x 2 i (F R)‖ ≤ W :=
    from_colour _ (by simp [curl,z]) (fun a => (y a).2 i hi)
  have u : 0 ≤ W := (norm_nonneg _).trans mag
  have rev (i j : Fin 3) : ‖curl x i j (F R)‖ = ‖curl x j i (F R)‖ := norm_sub_rev ..
  fin_cases i <;> fin_cases j
  · simpa [curl] using u
  · exact mag
  · rw [rev]; exact elec 0 (by decide)
  · rw [rev]; exact mag
  · simpa [curl] using u
  · rw [rev]; exact elec 1 (by decide)
  · exact elec 0 (by decide)
  · exact elec 1 (by decide)
  · simpa [curl] using u

theorem Chain.bound (w : Chain room o d parent p C F) :
    CurlBound p β (cost29 B β) C F :=
  ⟨w.large,cost29_nonneg room.rate,w.compress,w.skew,w.control⟩

end KSVacuum.Haar.Forest.Rect.Linearized.Span
