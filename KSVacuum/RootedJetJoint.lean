import KSVacuum.RootedJetSeries
import KSVacuum.RootedJetStationary
import KSVacuum.RectHomotopyControl
import KSVacuum.VarianceRootRows

/-!
# Finite-order dependence of the classical energy in joint coordinates
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (a : P.Slot) (e : P.Residual) (j : Fin 6)
  (w : Window k) (y : P.Residual → Color)
open TreeChart TreeChart.Series Hessian.Coordinates Metric
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J K σ A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (a₀ : Assignment D γ J K) (lγ : 0 < γ) (t : ClassicalSymmetry G) (b : Curvature V w.parent)
  (u : P.Scalar → ℝ)
variable (hσ : |σ| ≤ 1) {L R ε : ℝ}
  (T₀ : P.Scalar → Vert n m l → GroupQ) (e₀ : 0 ≤ ε)
variable {B β z E : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ) (i : P.Scalar)
variable (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
open Real
open Jets
variable {ε C C₀ D₀ : ℝ}

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
variable (Z : Edge n m l → Color) (h : ℝ)
variable {X₀ : Edge n m l → Color}
  (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
  (hs : σ ∈ Set.Ioo (0:ℝ) 1)
open Perturbed.Variance.Roots
variable {τ H₀ : ℝ} {F : Coefficient r} (hF : Controlled F τ H₀) (hp : 0 < τ)
variable {G' : Entries} {s' : ℝ} {o j₀ : ℕ}
  (s₁ : Series.Admissible G' α A) (t₁ : ClassicalSymmetry G') (hs' : |s'| ≤ 1)

def Earlier (j r : ℕ) (G G' : Entries) : Prop :=
  ∀ a b, Local.Listed a b → (a,b) ≠ (0,2) → Local.rank a b < Local.rank j r → G a b = G' a b

theorem Earlier.rows (h : Earlier (o+1) r G G') : RowsThrough o G G' := by
  intro a ha b hb e
  exact h a b hb e (by have := hb.orders; unfold Local.rank; omega)

theorem Earlier.degree (h : Earlier j₀ r G G') {i : ℕ} (u : Local.Listed j₀ i)
    (v : (j₀,i) ≠ (0,2)) (e : i < r) : G j₀ i = G' j₀ i :=
  h _ _ u v (by unfold Local.rank; omega)

def jointLinks (w : Window k) (z : P.Joint) :=
  P.fields w (shiftedParent 1 z.1) (P.bundle z.2)

theorem jointLinks_one : P.jointLinks w 0 = 1 := by
  simp only [jointLinks,Prod.fst_zero,Prod.snd_zero,shifted_zero,map_zero,P.fields_one w]

theorem jointLinks_family (e : Edge N M T) : FamilyAt 0 (fun z => P.jointLinks w z e) := by
  apply P.fields_family (B := fun z : P.Joint => shiftedParent 1 z.1)
    (y := fun z => P.bundle z.2) (P.parent_chart 1 0 (X₀ := 0)) (P.free_chart 0) w _ e
  simpa only [shifted_zero,map_zero] using P.trivial_mem w

include hF hp in
theorem jointRoot_flat : FlatJet (0 : P.Joint) r (P.jointRoot w F 1 x) :=
  flat_family (root x) hF hp (P.jointLinks_one w) (P.jointLinks_family w)

def identityEnergy (w : Window k) (D : Responses g f c) (G : Entries) (s : ℝ)
    (X : Edge n m l → Color) :=
  P.classical w D G s (shiftedParent 1 X)

include cells lγ in
theorem identityEnergy_sum (G : Entries) (σ : ℝ) (z : P.Joint) :
    Function.uncurry (P.identityEnergy w D G σ) z =
      (∑ x, P.jointRoot w (tensor D) 1 x z) +
      ∑ i ∈ Icc 3 10, ∑ x, σ * P.jointRoot w (G 0 i) 1 x z := by
  simp only [Function.uncurry,identityEnergy,classical,Function.comp_apply,fiberEnergy,
    classicalEnergy,← tensor_term cells lγ,higher,Series.term,mul_sum,jointRoot,rootAction]

include s₀ p s₁ cells lγ in
theorem energy_match (o : ℕ) (e : ∀ i ∈ Icc 3 10, i ≤ o → σ = s' ∧ G 0 i = G' 0 i) :
    MatchJet (0 : P.Joint) o (Function.uncurry (P.identityEnergy w D G σ))
      (Function.uncurry (P.identityEnergy w D G' s')) := by
  have a := fun Z t => funext (P.identityEnergy_sum w lγ cells Z t)
  rw [a G σ,a G' s']
  refine (MatchJet.sum (S := univ) (F := fun x => P.jointRoot w (tensor D) 1 x)
    (G := fun x => P.jointRoot w (tensor D) 1 x) (fun x _ => MatchJet.same
      (P.jointRoot_flat x w (tensor_bound cells lγ) lγ).smooth o)).add ?_
  apply MatchJet.sum (S := Icc 3 10)
    (F := fun i z => ∑ x, σ * P.jointRoot w (G 0 i) 1 x z)
    (G := fun i z => ∑ x, s' * P.jointRoot w (G' 0 i) 1 x z)
  intro i hi
  apply MatchJet.sum (S := univ)
    (F := fun x z => σ * P.jointRoot w (G 0 i) 1 x z)
    (G := fun x z => s' * P.jointRoot w (G' 0 i) 1 x z)
  intro x _
  have y := mem_Icc.mp hi
  have l := (P.jointRoot_flat x w (s₀ 0 i (by unfold Local.Listed; omega) (by simp; omega)) p).scalar σ
  have h := (P.jointRoot_flat x w (s₁ 0 i (by unfold Local.Listed; omega) (by simp; omega)) p).scalar s'
  by_cases d : i ≤ o
  · rw [← (e i hi d).1,← (e i hi d).2]
    exact MatchJet.same l.smooth o
  exact (l.match_zero (by omega : o < i)).trans (h.match_zero (by omega)).symm

end KSVacuum.Haar.Forest.Rect.Mesh
