import KSVacuum.CoverKernelRectBudget

/-!
# Short failure for a rectangular torus formed by the two reflected words
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

variable {X Y q r l m n j i : ℕ}

namespace RectPlan
open RunPlan MicroSlice Physical.PW.Micro

variable (a : RectPlan X Y q r l m n j)
variable [NeZero X] [NeZero Y] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {τ D α A ρ H L b y z : ℝ} {R : ℕ} {G : Entries}
  {W : Finset (Σ k : ℕ, Window k)}

variable (d : Budget (standardWindows m a.m_pos) R B β τ D α A ρ c H L b y)
  (p : 0 < α) (u : 0 < z) (v : spacing m n z (j+1) ≤ b)
  (x₀ : 2*y ≤ X*z) (y₀ : 2*y ≤ Y*z) (t₀ : y ≤ ((l*n*m^j:ℕ):ℝ)*z)
  (inv : ((a.run hc sf r₀ small).level 0).Invariant G) (adm : Series.Admissible G τ D)
include d p u v x₀ y₀ t₀ inv adm

theorem withMoments :
    (a.run hc sf r₀ small).WithMoments G α A ρ (spacing m n z) := by
  have w := d.runs (a.run hc sf r₀ small) (a.uses hc sf r₀ small) _
    (a.spacings hc sf r₀ small z) u v (a.physical_length hc sf r₀ small u x₀ y₀ t₀)
    G inv adm
  exact w.withMoments p (Nat.succ_pos _) u d.moments v

theorem short {κ : (SpatialEdge X Y → GroupQ) → (SpatialEdge X Y → GroupQ) → ℝ}
    {F : ℝ} (heat : MicroSlice.Controlled z c κ) (m₀ : Measurable (Function.uncurry κ))
    (e : 0 ≤ H) (h : ((a.run hc sf r₀ small).level 0).InitialEstimate ρ z G F H
      (MicroSlice.density κ))
    (offset : let U := (a.run hc sf r₀ small).level 0
              baseScalar z c * U.sites - F ≤ L * U.sites * log (2/z))
    (hρ : 0 < ρ) :
    (a.run hc sf r₀ small).ShortFailure
      (((a.run hc sf r₀ small).level 0).law (MicroSlice.density κ)) (spacing m n z) ρ
        (manyRate (standardWindows m a.m_pos) R ρ c B) R := by
  have w := a.withMoments hc sf r₀ small d p u v x₀ y₀ t₀ inv adm
  exact w.short heat m₀ e h offset (a.uses hc sf r₀ small) hρ r₀.positive
    fun _ e₀ f => d.many _ e₀ (f.trans v)

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
