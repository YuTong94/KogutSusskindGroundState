import KSVacuum.RectFiberGoodChildren

/-!
# Testing the pushforward against arbitrary finite nonnegative parent observables
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)
variable (L : Patch k)
open Atlas.ArrayChart
variable {δ d ε : ℝ} {y : P.Residual → Color}
open scoped ENNReal
open Set
variable (w : Window k) {φ : (Edge N M T → GroupQ) → ℝ≥0∞}
variable {U : Edge N M T → GroupQ}
variable {ψ : (Edge n m l → GroupQ) → ℝ≥0∞}

def mass (φ : (Edge N M T → GroupQ) → ℝ≥0∞) (B : Edge n m l → GroupQ) :=
  ∫⁻ y in coords w.free P.Residual,
    ENNReal.ofReal (P.jacobi w.star P.pivot P.origin (B,y)) * φ (P.fields w B y) ∂volume

def restrictedMass (φ : (Edge N M T → GroupQ) → ℝ≥0∞) (δ : ℝ) (B : Edge n m l → GroupQ) :=
  ∫⁻ y in P.good w B δ,
    ENNReal.ofReal (P.jacobi w.star P.pivot P.origin (B,y)) * φ (P.fields w B y) ∂volume

theorem inner_test (v : Invariant φ) (p : ψ B ≠ ⊤) (b : Curvature B w.parent) :
    (∫⁻ y in coords w.free P.Residual,
      ENNReal.ofReal (P.jacobi w.star P.pivot P.origin (B,y)) *
        (ψ (P.block (P.fiber H w.star P.pivot P.origin (B,y))) *
        φ (P.fiber H w.star P.pivot P.origin (B,y))) ∂volume) = ψ B * P.mass w φ B := by
  rw [mass,← lintegral_const_mul' (ψ B) _ p]
  apply setLIntegral_congr_fun (coords_open _ _).measurableSet
  intro y hy
  dsimp only
  rw [P.fiber_block H w.star P.pivot P.origin (P.domain_fits w)
    (z := (B,y)) ⟨b,hy⟩,P.from_fields,v _ _,mul_left_comm]

theorem pushforward (v : Invariant φ) (f : Measurable φ) (a : Measurable ψ)
    (p : ∀ B, ψ B ≠ ⊤) :
    (∫⁻ U in P.sheet w, ψ (P.block U) * φ U ∂product probability (Edge N M T)) =
      ∫⁻ B in regular n m l w.parent, ψ B * P.mass w φ B ∂product probability (Edge n m l) := by
  have u : Measurable (fun U => ψ (P.block U) * φ U) :=
    (a.comp P.block_measurable).mul f
  rw [P.sheet_integral w u]
  have const (x : ℝ≥0∞) : (∫⁻ _, x ∂product probability P.Internal) = x := by simp
  refine Eq.trans ?_ (const _)
  apply lintegral_congr
  intro H
  apply setLIntegral_congr_fun (regular_closed _).measurableSet
  intro B h
  exact P.inner_test B H w v (p B) h

end KSVacuum.Haar.Forest.Rect.Mesh
