import KSVacuum.RectInfluenceDiameter

/-!
# Both weighted absolute sums under a common background-independent majorant
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Hessian Hessian.Coordinates Finset Real
variable {k n m l r N M T S : ℕ}
  {v : Vert n m l} {V : Edge n m l → GroupQ}
  {X : Edge n m l → Color}
  [NeZero n] [NeZero m] [NeZero l]
  {R α C : ℝ} {K : ℕ → ℝ} {F : (Edge n m l → Color) → ℝ}
variable {β D : ℝ} {P : Mesh k N M T n m l}
variable [NeZero N] [NeZero M] [NeZero T]

structure MarkedResponse (P : Mesh k N M T n m l) (r : ℕ) (β D : ℝ)
    (F : (Edge n m l → Color) → P.Scalar → ℝ) : Prop where
  rate : 0 < β
  bound : ∀ i (j : Fin r → Label n m l),
    |linkEntry (fun x => F x i) j| ≤ majorant (P.location i) D β j
  output : ∀ i, ∑ j : Fin r → Label n m l,
      exp (β*widthWithOutput (P.location i) j) * majorant (P.location i) D β j ≤
        D * reachPrice β r
  input : ∀ (a : Fin r) (b : Label n m l), ∑ i, ∑ j ∈ pins a b,
      exp (β*widthWithOutput (P.location i) j) * majorant (P.location i) D β j ≤
        D * reachPrice β r * price (multiplicity k*8) (2*β) 3

theorem mark_response {U : (Edge n m l → Color) → P.Scalar → ℝ}
    (p : 0 < β) (d : 0 ≤ D) (hr : 0 < r)
    (u : ∀ i (j : Fin r → Label n m l),
      |linkEntry (fun x => U x i) j| ≤ majorant (P.location i) D β j) :
    P.MarkedResponse r β D U := by
  refine ⟨p,u,fun i => ?_,fun a b => ?_⟩
  · exact (sum_le_sum (fun j _ => width_observed _ j p d)).trans (output_sum _ p d hr)
  · exact (sum_le_sum (fun i _ => sum_le_sum (fun j _ => width_observed (P.location i) j p d))).trans
      (P.input_sum p d a b)

theorem influence_marked {U : (Edge n m l → Color) → P.Scalar → ℝ}
    (u : ∀ i, Influence (P.location i) R α C K (fun x => U x i)) (hr : 0 < r) :
    P.MarkedResponse r (influenceExponent α r) (componentPrice C R α K r) U := by
  obtain ⟨i,_⟩ := P.location_surjective 0
  have p := (u i).rate
  exact mark_response (by unfold influenceExponent; positivity) ((u i).price_nonneg r) hr
    (fun i j => (u i).dominates hr j)

end KSVacuum.Haar.Forest.Rect.Mesh
