import KSVacuum.RootedJetStep
import KSVacuum.RootedJetLimit
import KSVacuum.VarianceRootDeckRows

/-!
# Lifting children independently of the chosen fundamental domain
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
open Linearized
variable {q : ℕ}
variable (a : Earlier j₀ r G G')
open MinimumPath
attribute [local irreducible] graphPrice pathPrice jointPrice higherPrice childPrice parentPrice
open Uneven.Slab.Elliptic.Exhaustion hiding origin
variable (L₀ : ℕ)
variable (pA : 0 ≤ A) (b₁ : Series.Slot) (Z₁ : Fin r → Edge n m l → Color)
variable (v₀ x₀ : Energy.Lattice)

/-- The same finite-volume linear map read at the actual cover centre. -/
def coverBoxRow (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (L : ℕ) (v x : Energy.Lattice) (i q : Series.Slot) :=
  (TreeChart.reading x (P.linearLift w α A γ J B D 0 0 (boxDirection n m l L v q)) i.2 i.1).re

theorem box_translate
    (Z : Edge N M T → ℍ) (i : Series.Slot) (s : Energy.Lattice)
    (e : x₀ + Energy.stride T N M s = root (project N M T x₀)) :
    (TreeChart.reading (root (project N M T x₀)) Z i.2
      (Energy.offset (Energy.stride T N M s) i.1)).re =
    (TreeChart.reading x₀ Z i.2 i.1).re := by
  simp only [TreeChart.reading,root_projects]
  rw [← e,offset_displacement]
  rfl

theorem shift_action (U V : Series.Slot → Series.Slot → ℝ)
    (b : RepeatingEntry N M T F) (q : Slots r)
    (a : ∀ s, x₀ + Energy.stride T N M s = root (project N M T x₀) →
      ∀ i j : Series.Slot, U (Energy.offset (Energy.stride T N M s) i.1,i.2) j = V i j) :
    slotAction U (F (root (project N M T x₀))) q = slotAction V (F x₀) q := by
  obtain ⟨s,e⟩ := extract_stride (root_projects (project N M T x₀)).symm
  unfold slotAction
  rw [← (offsetSlots (Energy.stride T N M s) r).tsum_eq
    (fun I => F (root (project N M T x₀)) I * Local.kernel U I q)]
  apply tsum_congr
  intro I
  have z := b x₀ s I
  rw [e] at z
  exact congrArg₂ (· * ·) z (prod_congr rfl fun i _ => a s e (I i) (q i))

theorem box_reindex (α A γ J B : ℝ) (D : Responses g f c)
    (b : RepeatingEntry N M T F) (q : Slots r) :
    slotAction (P.boxRow w α A γ J B D L₀ v₀ (project N M T x₀))
      (F (root (project N M T x₀))) q =
    slotAction (P.coverBoxRow w α A γ J B D L₀ v₀ x₀) (F x₀) q := by
  apply shift_action x₀ _ _ b q
  intro s e i j
  exact box_translate x₀ (P.linearLift w α A γ J B D 0 0 (boxDirection n m l L₀ v₀ j)) i s e

include p lγ cells bB size q₁ q₂ grid hc pA

theorem direction_lift (q : Series.Slot) :
    ‖P.linearLift w α A γ J B D 0 0 (boxDirection n m l L₀ v₀ q)‖ ≤
      |stationaryRate w α A γ J B 1| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro e
  have d := (P.stationary_fields 1 w (absent_admissible α pA) p lγ absent_symmetric
    (σ := 0) (by norm_num) q₁ q₂ grid hc cells bB (trivial n m l) size
    (half_pos (curvatureLimit_pos bB w α A γ J)).le (X₀ := 0)
    (by rw [norm_zero]; exact (chartRadius_pos bB w α A γ J).le) e 1).bound 1 le_rfl
  rw [norm_iteratedFDeriv_one,one_mul,pow_one] at d
  refine ((fderiv ℝ (P.liftLink w α A γ J B D 0 0 1 e) 0).le_opNorm _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _)
    ((insert_bound _ _).trans (axis_norm _))).trans (d.trans (le_abs_self _))

theorem coverBoxRow_growth :
    QuadraticGrowth (14 * |stationaryRate w α A γ J B 1|) x₀
      (P.coverBoxRow w α A γ J B D L₀ v₀ x₀) := by
  intro i q
  refine (tree_reading x₀ _ i (in_radius x₀ i.1)).trans ?_
  have d := P.direction_lift w p lγ q₁ q₂ grid hc cells bB size L₀ pA v₀ q
  apply mul_le_mul (mul_le_mul_of_nonneg_left d (by norm_num)) _ (by positivity) (by positivity)
  exact le_self_pow₀ (by simp) (by decide : (2:ℕ) ≠ 0)

end KSVacuum.Haar.Forest.Rect.Mesh
