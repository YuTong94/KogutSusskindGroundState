import KSVacuum.WeakMaxwellPath
import KSVacuum.ChartDensity

/-!
# Principal chart bounds for all letters, including the reversed edges
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow

variable (A : Index → ℍ) (u v : Energy.Lattice) (e : Index) (i : Fin 3)

variable {P : ℍ → Prop} (h : ∀ i, P (A i)) (s : ∀ q, P q → P (-q))

include s in
private theorem reverse_all {p : List ℍ} (r : ∀ a ∈ p, P a) :
    ∀ a ∈ reverseAngles p, P a := by
  intro a ha
  rw [reverseAngles,List.mem_reverse] at ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact s b (r b hb)

include h in
theorem ray_all (d : ℕ) : ∀ a ∈ ray A u i d, P a := by
  induction d generalizing u with
  | zero => simp [ray]
  | succ d ih =>
    intro a ha
    rw [ray,List.mem_cons] at ha
    rcases ha with rfl|ha
    · exact h _
    exact ih _ _ ha

include h s

theorem signedRay_all (d : ℤ) : ∀ a ∈ signedRay A u i d, P a := by
  cases d
  · exact ray_all A u i h _
  exact reverse_all s (ray_all A _ i h _)

theorem branch_all : ∀ a ∈ branch A v u, P a := by
  intro a ha
  simp only [branch,List.mem_append] at ha
  rcases ha with (ha|ha)|ha <;> exact signedRay_all A _ _ h s _ a ha

theorem route_all : ∀ a ∈ route A v e, P a := by
  intro a ha
  simp only [route,List.mem_append,List.mem_singleton] at ha
  rcases ha with (ha|rfl)|ha
  · exact branch_all A _ _ h s _ ha
  · exact h _
  exact reverse_all s (branch_all A _ _ h s) a ha

omit h s

variable {L n : ℕ} [NeZero n] (hl : 0 < L) (Ω : GroupQ) (z : Coordinates.Space hl (Fin n))

theorem route_skew : skew (route (letter hl Ω z) v e) :=
  route_all _ v e (P := fun q => q.re = 0) (letter_skew hl Ω z) (fun _ b => by simp [b])

theorem route_bound {d : ℝ} (b : ∀ i, ‖letter hl Ω z i‖ ≤ d) :
    ∀ q ∈ route (letter hl Ω z) v e, ‖q‖ ≤ d :=
  route_all _ v e (P := fun q => ‖q‖ ≤ d) b (fun _ w => (norm_neg _).trans_le w)

open Weak.TerminalChart

theorem domain_bound {M : ℕ} {r : Plan L M} {b x : ℝ}
    (hr : r.Large) (p : 0 < b) (u : b ≤ x)
    (t : z ∈ domain hl r (finRotate n) (TerminalChart.twist Ω) b x) (j : Index) :
    ‖letter hl Ω z j‖ ≤ 4*Real.pi*(L:ℝ)^4*x^Weak.η := by
  rcases j with ⟨t₀,i,v⟩
  rw [letter,LinearIsometry.norm_map]
  fin_cases i
  · exact t.2.space_bound hr t.1 p u _ _ _
  · exact t.2.space_bound hr t.1 p u _ _ _
  have h := t.2.time_bound (twist_unit Ω) t.1 p u (layer n t₀) (Coordinates.index hl v)
  rw [Coordinates.temporal,Coordinates.index_lift] at h
  have l : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have hx : 0 < x := p.trans_le u
  refine h.trans ?_
  gcongr
  · norm_num
  · exact le_self_pow₀ l (by decide)

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
