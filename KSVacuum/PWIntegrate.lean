import KSVacuum.PWAccumulator
import KSVacuum.PWGuard
import KSVacuum.LinkBasis

/-!
# One-link compressed multiplication using only integer arithmetic and radicals
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Quadrature.Hopf Tensor
variable {m n k : ℕ} {ι : Type} [Fintype ι]

abbrev Data (i : Idx n) := Slots i.2.1

def base (i : Idx n) := raw i.2.1 i.2.2
def prefactor (i : Idx n) := normalize i.2.1 i.2.2

theorem base_small (i : Idx n) (p : Data i) : (base i p).Small (14*n) :=
  (raw_small i.2.1 i.2.2 p).mono (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.1.isLt))

theorem base_size (i : Idx n) : Fintype.card (Data i) ≤ (n+1)^5 :=
  (raw_size i.2.1).trans (Nat.pow_le_pow_left i.1.isLt _)

theorem phi_base (i : Idx n) (q : GroupQ) :
    phi i q = (prefactor i:ℂ)*Terms.denotation (base i) q :=
  psi_expansion _ _ _

def tableFor (i : Idx m) (j : Idx n) (F : ι → Term) :=
  Terms.product (Terms.starTable (base i)) (Terms.product F (base j))

theorem table_value (i : Idx m) (j : Idx n) (F : ι → Term) (q : GroupQ) :
    conj (phi i q) * (Terms.denotation F q * phi j q) =
    ((prefactor i:ℂ)*prefactor j) * Terms.denotation (tableFor i j F) q := by
  rw [phi_base,phi_base,map_mul,Complex.conj_ofReal,tableFor,Terms.product_eval,
    Terms.product_eval,Terms.star_eval]
  ring

def cost (m n k : ℕ) := 42*m+(k+14*n)

omit [Fintype ι] in
theorem table_small (i : Idx m) (j : Idx n) {F : ι → Term} (h : ∀ p, (F p).Small k)
    (p : Data i × ι × Data j) : (tableFor i j F p).Small (cost m n k) := by
  rw [cost,show 42*m = 3*(14*m) by ring]
  exact (base_small i p.1).bar.times ((h p.2.1).times (base_small j p.2.2))

theorem table_size (i : Idx m) (j : Idx n) :
    Fintype.card (Data i × ι × Data j) ≤ (m+1)^5 * (Fintype.card ι * (n+1)^5) := by
  rw [Fintype.card_prod,Fintype.card_prod ι (Data j)]
  exact Nat.mul_le_mul (base_size i) (Nat.mul_le_mul_left _ (base_size j))

def entryDigits (k : ℕ) (i : Idx m) (j : Idx n) (F : ι → Term) :=
  Terms.digits (cost m n k) (tableFor i j F)

def evaluateEntry (k : ℕ) (i : Idx m) (j : Idx n) (F : ι → Term) :=
  ((prefactor i:ℂ)*prefactor j) * (embedZ (entryDigits k i j F) / (factors 4 (cost m n k):ℂ))

theorem entry_eq (i : Idx m) (j : Idx n) {F : ι → Term} (h : ∀ p, (F p).Small k) :
    evaluateEntry k i j F =
    ∫ q, conj (phi i q) * (Terms.denotation F q * phi j q) ∂probability := by
  rw [evaluateEntry,entryDigits,Terms.digits_eq (table_small i j h),← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => (table_value i j F q).symm)

end KSVacuum.Physical.PW
