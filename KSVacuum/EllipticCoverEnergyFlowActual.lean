import KSVacuum.EllipticCoverEnergyFlowPairing

/-!
# Physical cell values of every full-path minimum for finite coarse data
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

open PeriodicGrid Fin.CommRing
variable {r : ℕ} {g f g' f' : AxisMap k} {j : Index}
  {B c α R t : ℝ} {a : Fin 3} {x y τ u v : ℤ}
  {X Y : VectorField Energy.Lattice 2}
open PeriodicGrid.Forms
variable {S : Finset Point} {v : Energy.Lattice} {U : Coeff}
variable (z : CompleteGrid g f c B α) (hc : 0 < c) (e : scale c ≤ B) (w : Rate B α)
    (D : Responses g f c) (v : Energy.Lattice)
variable (J : Finset Index) (F : Coeff)
variable (A : Path k c X)

def Path.Solves (g f : AxisMap k) (F : Coeff) {X : Fields₂} (A : Path k c X) :=
  coarse g f X = F ∧
    ∀ Y, coarse g f Y = F → ∀ D : Path k c Y, A.value ≤ D.value

include hc in
theorem Path.solves_iff :
    A.Solves g f F ↔ Achieves g f c F X ∧ A.value = Energy.action axes k c X := by
  constructor
  · rintro ⟨h,l⟩
    have b (Y) (u : coarse g f Y = F) : A.value ≤ Energy.action axes k c Y := by
      rw [← optimal_value k Y hc]
      exact l Y u _
    exact ⟨⟨h,fun Y u => (A.lower hc).trans (b Y u)⟩,(b _ h).antisymm (A.lower hc)⟩
  rintro ⟨⟨h,l⟩,p⟩
  exact ⟨h,fun Y u W => p.le.trans ((l Y u).trans (W.lower hc))⟩

include z hc in
theorem Responses.solves : (optimal k (D.lift J F) hc).Solves g f (trunc J F) :=
  ((optimal k (D.lift J F) hc).solves_iff hc _).mpr
    ⟨D.achieves z hc J F,optimal_value _ _ hc⟩

def localPower {E : Type} [NormedAddCommGroup E] (c : ℝ) (U : Fin 3 → E) :=
  c⁻¹ * (‖U 0‖^2 + ‖U 1‖^2) + c * ‖U 2‖^2

theorem density_self {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : Fin 3 → E) :
    density c U U = (localPower c U : ℂ) := by
  simp only [density,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,localPower,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow]

def Path.localField (g f : AxisMap k) (v : Energy.Lattice) (t : ℝ) (i : Fin 3) :=
  restrictCell g f v (strength k (A.field t) (A.rate t) i)

def Path.part (g f : AxisMap k) (v : Energy.Lattice) :=
  (∫ t in (0:ℝ)..1, localPower c (A.localField g f v t))/2

include hc z in
theorem Responses.actual (h : A.Solves g f (trunc J F)) :
    contract J J (D.matrix v) F F = (A.part g f v : ℂ) := by
  obtain ⟨p,b⟩ := (A.solves_iff hc _).mp h
  rw [D.contract_eq z hc v J J F F p p,Path.part,Complex.ofReal_div,Complex.ofReal_ofNat,
    integralPair,one_div,inv_mul_eq_div,← intervalIntegral.integral_ofReal]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [A.error_ae hc b] with t ht a
  have r : A.localField g f v t = samples g f v c t X := by
    funext i
    rw [Path.localField,ht (Set.uIoc_subset_uIcc a),samples]
  rw [r,density_self]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
