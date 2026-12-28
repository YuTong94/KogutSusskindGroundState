import KSVacuum.PWShear

/-!
# Exact entries for multiplication on the control of a two-link substitution
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor
variable {N n m k : ℕ}

def controlTable (b : Bool) (j : Idx n) (t : At j.1.val) (p : Data (controlLabel b j t)) :=
  let q := base (controlLabel b j t) p
  if b then q else q.bar

theorem control_size (b : Bool) (j : Idx n) (t : At j.1.val) (p : Data (controlLabel b j t)) :
    (controlTable b j t p).Small (42*n) := by
  have h := base_small (controlLabel b j t) p
  unfold controlTable
  dsimp only
  split
  · exact h.mono (by omega)
  · exact h.bar.mono (by omega)

def controlScale (b : Bool) (j : Idx n) (t : At j.1.val) :=
  (Real.sqrt ((j.1.val:ℝ)+1):ℂ)⁻¹ * prefactor (controlLabel b j t)

theorem control_value (b : Bool) (j : Idx n) (t : At j.1.val) (u : GroupQ) :
    control b j t u = controlScale b j t * Terms.denotation (controlTable b j t) u := by
  unfold control controlScale
  rw [smul_apply,smul_eq_mul,mul_assoc]
  congr 1
  cases b
  · change conj (phi (controlLabel false j t) u) =
      _ * Terms.denotation (Terms.starTable (base (controlLabel false j t))) u
    rw [Terms.star_eval,phi_base,map_mul,Complex.conj_ofReal]
  · exact phi_base _ _

def controlEntry (b : Bool) (a : Idx m) (j : Idx n) (t : At j.1.val) (u : Idx (m+n)) :=
  controlScale b j t * evaluateEntry (42*n) u a (controlTable b j t)

theorem control_entry (b : Bool) (a : Idx m) (j : Idx n) (t : At j.1.val) (u : Idx (m+n)) :
    controlEntry b a j t u = bracket (phi u) (phi a * control b j t) := by
  rw [controlEntry,entry_eq _ _ (control_size b j t),← integral_const_mul,bracket]
  apply integral_congr_ae
  filter_upwards with q
  rw [Pi.mul_apply,control_value]
  ring

theorem control_expand (b : Bool) (a : Idx m) (j : Idx n) (t : At j.1.val) (q : GroupQ) :
    (∑ u : Idx (m+n), controlEntry b a j t u * phi u q) = phi a q * control b j t q := by
  simp_rw [control_entry]
  exact (expand_bracket (polys_mul (phi_mem a) (control_mem b j t)) q).symm

theorem control_count (b : Bool) (j : Idx n) (t : At j.1.val) (u : Idx (m+n)) (a : Idx m) :
    Fintype.card (Data u × Data (controlLabel b j t) × Data a) ≤
      (m+n+1)^5 * ((n+1)^5 * (m+1)^5) :=
  (table_size u a).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (base_size _)))

end KSVacuum.Physical.PW
