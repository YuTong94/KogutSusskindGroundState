import KSVacuum.MicroLocalRanges
import KSVacuum.RegularUpperCompactHistory
import KSVacuum.CircleEndpoints

/-!
# Uniformly small cutoff lengths for compact families of physical tori
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice.Parameters

open Physical Uneven.Slab Uneven.Slab.Elliptic FixedStop Real
variable {m N J : ℕ} {c x₀ X x y z ρ ε C : ℝ} (p : Parameters m c)

theorem positive (p : Parameters m c) : 0 < m := by have := p.large; omega

def lossRate (J : ℕ) (ρ : ℝ) :=
  manyRate (standardWindows m p.positive) J ρ c (scale c) / 2 / 2

def loss (X : ℝ) (J : ℕ) (ρ : ℝ) :=
  faceLossPrice (p.lossRate J ρ) * ceilLength X c ^ 3

theorem loss_pos (h : 0 < ρ) : 0 < p.loss X J ρ :=
  mul_pos (faceLossPrice_pos (half_pos (half_pos
    (manyRate_pos _ _ h p.time p.rate.positive)))) (pow_pos (ceil_pos X p.time) 3)

structure Usable (x₀ X : ℝ) (J : ℕ) (ρ y : ℝ) : Prop where
  zone : Zone x₀ c y
  gap : 200 ≤ J
  positive : 0 < ρ
  ready : RectPlan.Ready m J p.positive (scale c) p.β p.τ p.P p.α p.A ρ c p.H p.L y
    (floorLength x₀ c) (ceilLength X c)
  half : p.loss X J ρ * y ≤ 1/2

theorem eventual_loss (h : 0 < ρ) (u : 0 < ε) :
    Weak.small (fun y => p.loss X J ρ * y ≤ ε) := by
  have v := p.loss_pos (X := X) (J := J) h
  refine ⟨min (1/2) (ε/p.loss X J ρ),by positivity,
    (min_le_left _ _).trans_lt (by norm_num),?_⟩
  intro y _ e
  exact (le_div_iff₀' v).mp (e.trans (min_le_right _ _))

theorem usable (h : 0 < x₀) (g : 200 ≤ J) (v : 0 < ρ) :
    Weak.small (p.Usable x₀ X J ρ) := by
  have a := (p.plans J g ρ v _ _ (floor_pos h p.time) (ceil_pos X p.time).le).1
  have b := p.eventual_loss (X := X) (J := J) v (show (0:ℝ) < 1/2 by norm_num)
  apply ((zones h p.time).and (a.and b)).mono
  exact fun _ _ _ z => ⟨z.1,g,v,z.2.1,z.2.2⟩

/-- This also pays the retention loss after interpolation to the pinned operator. -/
def required (E : ℝ) (x₀ : ℝ) :=
  exp (-(64/x₀^2)) * (1/(1000000 * Transfer.traceCap E (log 2) (128/x₀^2)))

theorem required_pos (E x₀ : ℝ) : 0 < required E x₀ := by
  unfold required Transfer.traceCap
  positivity

theorem required_eq (w : Bands.Costs) (h : w.B = log 2) :
    required w.E x₀ = Microscopic.tolerance w x₀ := by
  unfold required Microscopic.tolerance boxCap
  rw [h]

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice.Parameters
