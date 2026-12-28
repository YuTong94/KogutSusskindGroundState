import KSVacuum.EllipticLiftedMinimum

/-!
# Evaluation of the assigned matrices on arbitrary cyclic fields
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)
variable [NeZero T]
variable {S W : Fin T → Slice N} (Y : Fin T → Fields m)

theorem matrix_source (x : Site m) (s t : Source T m) :
    cellLinear k c (cellSites g f N x) 0 (sourceColumn h p' hc e s) (sourceColumn h p' hc e t) =
      assigned h p' hc e T x s t := by
  rw [assigned_at]
  change cellPair k c (cellSites g f N x) _ _ _ _ = _
  simp only [sourceColumn,zero_add,zero_sub,neg_add_eq_sub]

def coefficients (Y : Fin T → Fields m) (s : Source T m) := Y s.1 s.2

theorem assigned_action (x : Site m) (s : Source T m) :
    (assigned h p' hc e T x).mulVec (coefficients Y) s =
    cellLinear k c (cellSites g f N x) 0 (sourceColumn h p' hc e s) (lifted h p' hc e Y) := by
  rw [Matrix.mulVec,dotProduct,lifted,map_sum]
  simp only [map_smul,matrix_source,coefficients,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def evaluateForm {I : Type} [Fintype I] (A : Matrix I I ℂ) (u v : I → ℂ) :=
  ∑ s, conj (u s) * A.mulVec v s

theorem assigned_form (X : Fin T → Fields m) (x : Site m) :
    evaluateForm (assigned h p' hc e T x) (coefficients X) (coefficients Y) =
    cellLinear k c (cellSites g f N x) 0 (lifted h p' hc e X) (lifted h p' hc e Y) := by
  have a : lifted h p' hc e X =
      ∑ s : Source T m, X s.1 s.2 • sourceColumn h p' hc e s := rfl
  rw [← cellLinear_conj,a,map_sum,map_sum]
  simp only [evaluateForm,map_smul,smul_eq_mul,map_mul,cellLinear_conj,assigned_action,coefficients]

theorem assigned_energy (x : Site m) :
    evaluateForm (assigned h p' hc e T x) (coefficients Y) (coefficients Y) =
      (cellEnergy k c (cellSites g f N x) (lifted h p' hc e Y 0)
        (lifted h p' hc e Y (0-1)):ℂ) := by
  rw [assigned_form]
  exact cellPair_self ..

def shifted (Y : Fin T → Fields m) (s : Fin T) := fun t => Y (t+s)

theorem lifted_shift (s d : Fin T) :
    lifted h p' hc e (shifted Y s) d = lifted h p' hc e Y (d-s) := by
  simp only [lifted,Finset.sum_apply,Pi.smul_apply,sourceColumn,Fintype.sum_prod_type,shifted]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight s)]
  simp only [Equiv.coe_addRight,show ∀ t : Fin T, d-s+(t+s) = d+t by intro; abel]

def assignedValue (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (Y : Fin T → Fields m) (x : Site m) (t : Fin T) :=
  (evaluateForm (assigned h p' hc e T x)
    (coefficients (shifted Y t)) (coefficients (shifted Y t))).re

theorem assigned_value (x : Site m) (d : Fin T) :
    assignedValue h p' hc e Y x (-d) =
      cellEnergy k c (cellSites g f N x) (lifted h p' hc e Y d)
        (lifted h p' hc e Y (d-1)) := by
  simp only [assignedValue,assigned_energy,Complex.ofReal_re,lifted_shift,sub_neg_eq_add,
    zero_add,zero_sub,neg_add_eq_sub]

end KSVacuum.Uneven.Slab.Elliptic
