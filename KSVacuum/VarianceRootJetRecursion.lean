import KSVacuum.VarianceRootJetOps

/-!
# Exact mixed jet order required by every output of the rooted variance recursion
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian.Coordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I] {x : I → ℝ} {z : E} {n r s : ℕ}
  {f g u v : E × (I → ℝ) → ℝ}
  {U V A B : E → Fields I}

def joint (U : E → Fields I) (i : ℕ) (p : E × (I → ℝ)) := U p.1 i p.2

def node (U A : E → Fields I) (s r : ℕ) (p : E × (I → ℝ)) := portion (U p.1) (A p.1) s r p.2

def pairNode (U A : E → Fields I) (s r b i : ℕ) :=
  freeJoin (node U A (min b s) i) (node U U (s-b) (r-i))

def sumNode (U A : E → Fields I) (s r b : ℕ) (p : E × (I → ℝ)) :=
  ∑ i ∈ range (r+1), pairNode U A s r b i p

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem node_zero (U A : E → Fields I) (r : ℕ) : node U A 0 r = joint A r := by
  funext p
  rw [node,seed]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem node_step (U A : E → Fields I) (s r : ℕ) :
    node U A (s+1) r = fun p =>
      (freeLap (node U A s r) p - ∑ b ∈ range (s+1), sumNode U A s r b p) / (2*((s:ℝ)+1)) := by
  funext p
  unfold node
  rw [portion]
  simp only [sumNode,pairNode,freeJoin,freeLap,node,all_roots]

def JointJets (z : E) (x : I → ℝ) (n r : ℕ) (U V : E → Fields I) :=
  ∀ i ≤ r, MatchJet (z,x) n (joint U i) (joint V i)

theorem JointJets.lower (a : JointJets z x n r U V) {k j : ℕ}
    (e : k ≤ n) (hj : j ≤ r) : JointJets z x k j U V :=
  fun i hi => (a i (hi.trans hj)).shrink e

theorem node_jet (s : ℕ) :
    ∀ (r k : ℕ) {A B : E → Fields I}, JointJets z x (k+2*s) r U V →
      JointJets z x (k+2*s) r A B → MatchJet (z,x) k (node U A s r) (node V B s r) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro r k A B a b
    cases s with
    | zero =>
      rw [node_zero,node_zero]
      exact b r le_rfl
    | succ s =>
      rw [node_step,node_step]
      have lap := (ih s (by omega) r (k+2) (a.lower (by omega) le_rfl)
        (b.lower (by omega) le_rfl)).free_lap
      have terms (d : ℕ) : MatchJet (z,x) k (sumNode U A s r d) (sumNode V B s r d) := by
        apply MatchJet.sum (S := range (r+1)) (F := pairNode U A s r d) (G := pairNode V B s r d)
        intro i hi
        rw [mem_range] at hi
        have l := ih (min d s) (by omega) i (k+1) (a.lower (by omega) (by omega))
          (b.lower (by omega) (by omega))
        have t := ih (s-d) (by omega) (r-i) (k+1) (a.lower (by omega) (by omega))
          (a.lower (by omega) (by omega))
        exact l.free_join t
      have total := MatchJet.sum (S := range (s+1)) (F := sumNode U A s r)
        (G := sumNode V B s r) (fun d _ => terms d)
      exact (lap.sub total).div_const _

def Prescribed (z : E) (x : I → ℝ) (k n : ℕ) (U V : E → Fields I) :=
  ∀ i ≤ n, MatchJet (z,x) (k + 2*(n-i)) (joint U i) (joint V i)

variable {k : ℕ}

theorem Prescribed.node (a : Prescribed z x k n U V) (hs : s ≤ n) :
    JointJets z x (k+2*s) (n-s) U V :=
  fun i hi => (a i (by omega)).shrink (by omega)

theorem part_jet (a : Prescribed z x k n U V) (b : Prescribed z x k n A B) :
    MatchJet (z,x) k (fun y => part (U y.1) (A y.1) n y.2)
      (fun y => part (V y.1) (B y.1) n y.2) := by
  apply MatchJet.sum (S := range (n+1)) (F := fun s => node U A s (n-s))
    (G := fun s => node V B s (n-s))
  intro s hs
  rw [mem_range] at hs
  exact node_jet s _ _ (a.node (by omega)) (b.node (by omega))

theorem parent_jet (a : Prescribed z x k n U V) (b : Prescribed z x k n A B) :
    iteratedFDeriv ℝ k (fun y => part (U y) (A y) n x) z =
      iteratedFDeriv ℝ k (fun y => part (V y) (B y) n x) z :=
  (part_jet a b).fix_free.eq k le_rfl

end KSVacuum.Perturbed.Variance.Roots
