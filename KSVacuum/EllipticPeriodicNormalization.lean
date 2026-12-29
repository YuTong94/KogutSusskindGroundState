import KSVacuum.EllipticPeriodicSlices
import KSVacuum.EllipticAssignment

/-!
# The action of a square history equals half of its boundary work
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
variable {X Y : VectorField (Rect T N N) 2}

theorem clock_bijective (T : ℕ) [NeZero T] : Function.Bijective (@clock T) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,by rw [Fintype.card_fin,ZMod.card]⟩
  intro t
  exact ⟨-(t.valMinAbs:Fin T),(clock_int _).trans (ZMod.coe_valMinAbs _)⟩

theorem fields_work (X Y : VectorField (Rect T N N) 2) :
    (∑ d, ⟪fields X d,fields Y d⟫_ℂ) = Energy.work X Y := by
  simp only [Energy.work,PiLp.inner_apply,lp.inner_eq_tsum,tsum_fintype,
    Fintype.sum_prod_type,fields]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.ofBijective clock (clock_bijective T))
    (fun d => ∑ x, ∑ y, ⟪X i (d,x,y),Y i (d,x,y)⟫_ℂ)

theorem history_action (X : VectorField (Rect T N N) 2) (k : ℕ) (hc : 0 < c) :
    Elliptic.energy k c (history k c X) = rectAction k c X := by
  have b := (stationary X k hc).polarization hc (history k c X)
  rw [ring_self] at b
  change _ = (1/2:ℂ) * ∑ d, ⟪fields X d,fields (operator (rectFrame T N N) k c X) d⟫_ℂ at b
  rw [fields_work,mul_comm,← div_eq_mul_one_div] at b
  simpa only [rectAction,Energy.action,Complex.ofReal_re,Complex.div_ofNat_re] using congrArg Complex.re b

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
