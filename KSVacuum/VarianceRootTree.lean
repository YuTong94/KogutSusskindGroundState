import KSVacuum.VarianceRootPolynomial

/-!
# Ordered contractions, input orders and derivative slots in each monomial
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

variable {I : Type} [Fintype I] {x : I → ℝ} {f g : (I → ℝ) → ℝ}
  {p : (I → ℝ) → I → ℝ} {i : I} {U A : Fields I} {r s n : ℕ}
variable {a b : ℕ}

/-- The indices are the variance degree followed by the initial coupling degree.
A join is ordered. Its first child inherits the distinguished root. -/
inductive Term : ℕ → ℕ → Type
  | vertex (r : ℕ) : Term 0 r
  | close {s r : ℕ} : Term s r → Term (s+1) r
  | attach {s r b a : ℕ} : Term s r → Term b a → Term (s+b+1) (r+a)

namespace Term

def evaluate (U : Fields I) : {s r : ℕ} → Term s r → Fields I → (I → ℝ) → ℝ
  | _, _, .vertex r, A => A r
  | _, _, .close t, A => lap (evaluate U t A)
  | _, _, .attach t u, A => join (evaluate U t A) (evaluate U u U)

theorem regular (t : Term s r) (h : Data p U) (v : Data p A) :
    Regular p (t.evaluate U A) := by
  induction t generalizing A with
  | vertex r => exact v r
  | close t ih => exact (ih v).laplacian
  | attach t u ih jh => exact (ih v).pair (jh h)

def orders : {s r : ℕ} → Term s r → List ℕ
  | _, _, .vertex r => [r+1]
  | _, _, .close t => orders t
  | _, _, .attach t u => orders t ++ orders u

def laps : {s r : ℕ} → Term s r → ℕ
  | _, _, .vertex _ => 0
  | _, _, .close t => laps t + 1
  | _, _, .attach t u => laps t + laps u

def joins : {s r : ℕ} → Term s r → ℕ
  | _, _, .vertex _ => 0
  | _, _, .close t => joins t
  | _, _, .attach t u => joins t + joins u + 1

def slots : {s r : ℕ} → Term s r → ℕ
  | _, _, .vertex _ => 0
  | _, _, .close t => slots t + 2
  | _, _, .attach t u => slots t + slots u + 2

theorem counts (t : Term s r) :
    t.orders.length = t.joins + 1 ∧ t.orders.sum = r + t.orders.length ∧
      s = t.joins + t.laps ∧ t.slots = 2*s := by
  induction t with
  | vertex r => simp [orders,joins,laps,slots]
  | close t ih =>
    simp only [orders,joins,laps,slots]
    omega
  | attach t u ih jh =>
    simp only [orders,joins,laps,slots,List.length_append,List.sum_append]
    omega

theorem order (t : Term s r) :
    r+s+1 = t.orders.sum + t.laps ∧ t.slots = 2 * (t.orders.length - 1 + t.laps) := by
  have := t.counts
  omega

theorem vertex_order (t : Term s r) {a : ℕ} (e : a ∈ t.orders) : 1 ≤ a ∧ a ≤ r+1 := by
  induction t with
  | vertex r => simp only [orders,List.mem_singleton] at e; omega
  | close t ih => exact ih e
  | attach t u ih jh =>
    rw [orders,List.mem_append] at e
    rcases e with h | h
    · have := ih h
      omega
    have := jh h
    omega

theorem derivative_budget (t : Term s r) {j k : ℕ} (e : j ∈ t.orders)
    (hk : k + 2*(r+s+1) ≤ 10) :
    t.slots ≤ 2*(r+s+1-j) ∧ k + t.slots ≤ 10-2*j ∧ k + t.slots + 2 ≤ 10 := by
  have := t.vertex_order e
  have := t.counts
  omega

theorem same_order (t : Term s r) (e : r+s+1 ∈ t.orders) :
    s = 0 ∧ t.orders.length = 1 ∧ t.slots = 0 ∧ t.laps = 0 ∧ t.joins = 0 := by
  have := t.vertex_order e
  have := t.counts
  omega

end Term

end KSVacuum.Perturbed.Variance.Roots
