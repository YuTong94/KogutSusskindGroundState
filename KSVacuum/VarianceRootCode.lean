import KSVacuum.VarianceRootTree

/-!
# Finite linear combinations of ordered monomials with their variance and coupling degrees
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

variable {I : Type} [Fintype I] {x : I → ℝ} {f g : (I → ℝ) → ℝ}
  {p : (I → ℝ) → I → ℝ} {i : I} {U A : Fields I} {r s n : ℕ}
variable {a b : ℕ}

/-- This list of terms and weights is independent of the field and the volume. -/
structure Code (s r : ℕ) where
  indices : Type
  [finite : Fintype indices]
  weight : indices → ℝ
  term : indices → Term s r

attribute [instance] Code.finite

namespace Code

def value (c : Code s r) (U A : Fields I) (x : I → ℝ) :=
  ∑ i, c.weight i * (c.term i).evaluate U A x

def vertex (r : ℕ) : Code 0 r where
  indices := Unit
  weight _ := 1
  term _ := .vertex r

def scale (c : Code s r) (d : ℝ) : Code s r where
  indices := c.indices
  weight i := d * c.weight i
  term := c.term

def add (c e : Code s r) : Code s r where
  indices := c.indices ⊕ e.indices
  weight := Sum.elim c.weight e.weight
  term := Sum.elim c.term e.term

def combine {n : ℕ} (v : Fin n → Code s r) : Code s r where
  indices := Σ i, (v i).indices
  weight i := (v i.1).weight i.2
  term i := (v i.1).term i.2

def close (c : Code s r) : Code (s+1) r where
  indices := c.indices
  weight := c.weight
  term i := .close (c.term i)

def attach (c : Code s r) (e : Code b a) : Code (s+b+1) (r+a) where
  indices := c.indices × e.indices
  weight i := c.weight i.1 * e.weight i.2
  term i := .attach (c.term i.1) (e.term i.2)

def relabel (c : Code s r) (hs : s = b) (hr : r = a) : Code b a :=
  hs ▸ hr ▸ c

theorem vertex_value (r : ℕ) (U A : Fields I) :
    (vertex r).value U A = A r := by
  funext x
  change (∑ _i : Unit, 1 * A r x) = _
  simp

theorem scale_value (c : Code s r) (d : ℝ) (U A : Fields I) (x : I → ℝ) :
    (c.scale d).value U A x = d*c.value U A x := by
  change (∑ i : c.indices, d*c.weight i * (c.term i).evaluate U A x) = _
  simp only [value,mul_sum,mul_assoc]

theorem add_value (c e : Code s r) (U A : Fields I) (x : I → ℝ) :
    (c.add e).value U A x = c.value U A x + e.value U A x := by
  change (∑ i : c.indices ⊕ e.indices, Sum.elim c.weight e.weight i *
    (Sum.elim c.term e.term i).evaluate U A x) = _
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,value]

theorem combine_value (v : Fin n → Code s r) (U A : Fields I) (x : I → ℝ) :
    (combine v).value U A x = ∑ i, (v i).value U A x := by
  change (∑ i : Σ j, (v j).indices, (v i.1).weight i.2 *
    ((v i.1).term i.2).evaluate U A x) = _
  simp only [Fintype.sum_sigma,value]

theorem relabel_value (c : Code s r) (hs : s = b) (hr : r = a) (U A : Fields I) :
    (c.relabel hs hr).value U A = c.value U A := by
  subst b a
  rfl

variable (h : Data p U) (q : Data p A)
include h q

theorem regular (c : Code s r) : Regular p (c.value U A) :=
  Regular.sum (A := fun i x => c.weight i * (c.term i).evaluate U A x)
    fun i _ => ((c.term i).regular h q).scale _

theorem close_value (c : Code s r) :
    c.close.value U A = lap (c.value U A) := by
  have d := lap_sum (T := univ)
    (F := fun i x => c.weight i * (c.term i).evaluate U A x)
    (fun i _ => ((c.term i).regular h q).scale _)
  funext x
  change (∑ i : c.indices, c.weight i * lap ((c.term i).evaluate U A) x) =
    lap (fun y => ∑ i, c.weight i * (c.term i).evaluate U A y) x
  rw [d]
  apply sum_congr rfl
  intro i _
  rw [lap_scale ((c.term i).regular h q)]

theorem attach_value (c : Code s r) (e : Code b a) :
    (c.attach e).value U A = join (c.value U A) (e.value U U) := by
  have d := join_sum_left (T := univ)
    (F := fun i x => c.weight i * (c.term i).evaluate U A x)
    (fun i _ => ((c.term i).regular h q).scale _) (e.value U U)
  funext x
  change (∑ i : c.indices × e.indices, c.weight i.1 * e.weight i.2 *
    join ((c.term i.1).evaluate U A) ((e.term i.2).evaluate U U) x) =
    join (fun y => ∑ i, c.weight i * (c.term i).evaluate U A y) (e.value U U) x
  rw [d,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  unfold value
  rw [join_sum_right _ (F := fun j y => e.weight j * (e.term j).evaluate U U y)
    (fun j _ => ((e.term j).regular h h).scale _)]
  apply sum_congr rfl
  intro j _
  rw [join_scale ((c.term i).regular h q) ((e.term j).regular h h)]

end Code

end KSVacuum.Perturbed.Variance.Roots
