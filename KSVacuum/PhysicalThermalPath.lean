import KSVacuum.PhysicalPathIntervals
import KSVacuum.CoverKernelThermalComplete

/-!
# Both path infima from fixed-closure comparisons on the constructed histories
-/

noncomputable section
open Filter
namespace KSVacuum.Physical

open Haar.Forest.Rect.Slices Haar.Forest.Rect.Mesh.MicroSlice

variable {m : ℕ} {hm : 1 < m} {c J : ℝ} {θ : Oscillator.Threshold}

/-- The terminal estimates are required on paired histories of the
physical run. All three comparisons use the same Gaussian conversion. -/
def ThermalFibers (hm : 1 < m) (v : Parameters m c) (p : Weak.Constants m θ c)
    (J : ℝ) : Prop :=
  ∃ a B b D A : ℝ, 0 ≤ A ∧ Weak.small fun x =>
    ∀ (hx : 0 < x) {N : ℕ} [NeZero N] (d : Size N), (m:ℝ)^2*Weak.R x^2 ≤ N →
      ∀ {g : Weak.Split m hm N x} {hδ : 0 < c*g.b/x}
        (w : ThermalPair v d p g hx hδ J), Nonempty (w.Fibers a B b D A)

theorem thermal_path {v : Parameters m c} {p : Weak.Constants m θ c}
    (s : ThermalInput hm v p J) (f : ThermalFibers hm v p J) (X : ℝ) (hX : 0 < X) :
    ∃ γ, PathBound hm X γ ∧ γ ≤ sInf (pinned hm X) ∧ γ ≤ sInf (unpinning hm X) := by
  obtain ⟨a,B,b,D,A,h,t⟩ := f
  exact path_of_weak v (s.complete h t) hX

/-- Select a common blocking ratio, time scale and the two physical
histories before choosing the final coupling. The unpinning conclusion
does not depend on the remaining fixed-closure comparisons. -/
theorem dyadic_thermal (θ : Oscillator.Threshold) (d : ℕ) (Z : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop, 36 ≤ 2^j ∧ ∀ hm : 1 < 2^j,
      ∃ (v : Parameters (2^j) c) (p : Weak.Constants (2^j) θ c) (J : ℝ),
        d ≤ p.chart.k ∧ Z ≤ p.chart.C ∧ ThermalInput hm v p J ∧
        ∀ X : ℝ, 0 < X → 0 < sInf (unpinning hm X) ∧
          (ThermalFibers hm v p J → 0 < sInf (pinned hm X)) := by
  obtain ⟨c,h⟩ := physical_parameters.exists
  obtain ⟨k,q⟩ := eventually_atTop.mp h
  refine ⟨c,(q k le_rfl).some.time,?_⟩
  filter_upwards [eventually_ge_atTop k] with j u
  obtain ⟨v⟩ := q _ (u.trans (Nat.lt_two_pow_self (n := j)).le)
  refine ⟨(show 36 ≤ 100 by decide).trans v.large,fun hm => ?_⟩
  obtain ⟨p,J,b,l,s⟩ := thermal_parameters hm v θ d Z
  refine ⟨v,p,J,b,l,s,fun X hx => ⟨interval_unpinning (v.compact hm hx X).some hx,?_⟩⟩
  intro f
  obtain ⟨γ,w,r,_⟩ := thermal_path s f X hx
  exact w.positive.trans_le r

end KSVacuum.Physical
