import KSVacuum.RectBlockBound
import KSVacuum.RectMarginInterior

/-!
# Derivation of the linear estimate for the nonlinear fiber margin
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh Finset
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy
variable {k n m l N M T : ℕ}
  (g : Partition k N n) (f : Partition k M m)
  (x y τ : ℤ) (a : Fin 3) (U : Exhaustion.PlaneR)
  (P : Mesh k N M T n m l) (A : Edge N M T → ℍ)
  (i : Fin 3) (v : Vert N M T) (e : Edge n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero k]
  (Q : Mesh k N M (l*k) n m l) (Z : Edge N M (l*k) → ℍ)
  (h : Ordinary Q.east) (d : Ordinary Q.north) (s : ∀ τ, Q.time.axis.t τ = τ*k)
open PeriodicGrid
variable (b : Plane n m) (t : Fin l) (δ β : ℝ) (R : Edge n m l → Color)
  (aβ : 0 < β) (pδ : 0 ≤ δ)
  (m₀ : Mild (b.1,b.2,ZMod.finEquiv l t) δ R)
open Exhaustion.Energy.Flow
variable {X Y L o r p : ℕ} [NeZero X] [NeZero Y] [NeZero L] [NeZero o]
  {u v₀ : AxisMap r} {u' v' : AxisMap p} {c B : ℝ}
  (D : Responses u v₀ c) (grid₀ : CompleteGrid u v₀ c B β)
  (child : PeriodicGrid.Family u v₀ N M X Y c B β)
  (parent : PeriodicGrid.Family u' v' n m X Y c B β)
  (east : Cascade u' u Q.east.axis) (north : Cascade v' v₀ Q.north.axis)
  (hX : X ∣ L) (hY : Y ∣ L)
  (a₀ : Tiling u N L o) (a₁ : Tiling v₀ M L o)
  (hc : 0 < c) (sf : scale c ≤ B) (r₀ : Rate B β)
  (w : Vert N M (l*k))
  (m₁ : Mild (Q.parentCell w) δ R) (q₀ : LeastLift Q D R Z)


def ratePrice (B β : ℝ) := growthPrice β * cost29 B β

include r₀ in
theorem ratePrice_nonneg : 0 ≤ ratePrice B β :=
  mul_nonneg (growthPrice_pos β r₀.pos).le (cost29_nonneg r₀)

include r₀ in
theorem price_ready : ∀ᶠ k : ℕ in atTop, RatioOK k (ratePrice B β) :=
  ratio_ready (ratePrice_nonneg β r₀)

theorem from_colour {W : ℝ} (q : ℍ) (r : q.re = 0)
    (b : ∀ a, |colour q a| ≤ W) : ‖q‖ ≤ W := by
  have h : 0 ≤ W := (abs_nonneg _).trans (b 0)
  have u : ∑ a, (colour q a)^2 ≤ ∑ _ : Fin 3, W^2 :=
    sum_le_sum fun a _ => sq_le_sq.mpr (by rw [abs_of_nonneg h]; exact b a)
  rw [colour_sq q r,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  norm_num at u
  nlinarith [norm_nonneg q,sq_nonneg W]

omit [NeZero N] [NeZero M] [NeZero k] [NeZero l] in
theorem curl_reverse (i j : Fin 3) : ‖curl w i j Z‖ = ‖curl w j i Z‖ := norm_sub_rev ..

include h d s grid₀ child parent east north hX hY a₀ a₁ hc sf r₀ in
theorem linear_estimate : Q.LinearEstimate D (ratePrice B β) := by
  intro w i j δ R Z pδ m₁ z rr least
  have y (a : Fin 3) := physical_control a Q Z h d s δ β R pδ D grid₀ child parent east north
    hX hY a₀ a₁ hc sf r₀ w m₁ ⟨z,rr,least⟩
  let W := growthPrice β * δ * (cost29 B β * ((k:ℝ)⁻¹)^2 * loss (k:ℝ)⁻¹)
  have g : ‖curl w 0 1 Z‖ ≤ W :=
    from_colour _ (by simp [curl,z]) (fun a => (y a).1)
  have f (i : Fin 3) (hi : i ≠ 2) : ‖curl w 2 i Z‖ ≤ W :=
    from_colour _ (by simp [curl,z]) (fun a => (y a).2 i hi)
  have u : 0 ≤ W := (norm_nonneg _).trans g
  have pr : curlRate k (ratePrice B β) * δ = W := by
    simp only [W,curlRate,ratePrice,Elliptic.loss,inv_inv,inv_pow,div_eq_mul_inv]
    ring
  rw [pr]
  fin_cases i <;> fin_cases j
  · simpa [curl] using u
  · exact g
  · rw [curl_reverse]; exact f 0 (by decide)
  · rw [curl_reverse]; exact g
  · simpa [curl] using u
  · rw [curl_reverse]; exact f 1 (by decide)
  · exact f 0 (by decide)
  · exact f 1 (by decide)
  · simpa [curl] using u

end KSVacuum.Haar.Forest.Rect.Linearized
