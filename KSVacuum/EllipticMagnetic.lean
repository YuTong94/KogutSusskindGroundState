import KSVacuum.EllipticSlices

/-!
# The magnetic square estimate from the unprojected shared-plane identity
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}
variable {A D : Nodes N →ₗ[ℂ] Nodes N} {C L : ℝ}
variable {s : ℕ → ℝ} {t : ℝ}
variable {y : Site N} {u' : Nodes N} {F : ℝ → ℝ}
variable {P Q U V : Slice N} {i : Fin 3}

theorem Boundary.green_curl (g : Boundary Q k α H y) (hk : 0 < k) (r : Rate B α)
    (hc : 0 < c) (l : scale c ≤ B) :
    Squares (traceGreen k N c (magneticCurl k N Q.force)) k α (2*greenCost B*H) y := by
  rw [traceGreen,magneticCurl,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    map_sub,commute,commute,two_mul,add_mul]
  exact ((g.force 1).green g.nonneg r hk hc l 0).sub
    ((g.force 0).green g.nonneg r hk hc l 1)

theorem Boundary.reflected_curl (g : Boundary Q k α H y) (hk : 0 < k) (q : k ≤ N)
    (r : Rate B α) (hc : 0 < c) (l : scale c ≤ B) :
    Fine (radial k N (fun p => reflect (c*p)) (magneticCurl k N Q.field)) k α
      (2*traceCost B*H) y := by
  have a := smooth_reflect hk q r hc l
  have p := (traceCost_pos r.positive).le
  rw [magneticCurl,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,map_sub,
    commute,commute,two_mul,add_mul]
  exact ((a.diff 0).fine p (g.size 1)).sub ((a.diff 1).fine p (g.size 0))

def sharedCost (B : ℝ) := 2*greenCost B + 8*exp 1*traceCost B
def magneticCost (B : ℝ) := 2*productCost B*sharedCost B

theorem sharedCost_pos (p : 0 < B) : 0 < sharedCost B := by
  have := greenCost_pos p
  have := traceCost_pos p
  unfold sharedCost
  positivity

theorem magneticCost_pos (p : 0 < B) : 0 < magneticCost B :=
  mul_pos (mul_pos (by norm_num) (productCost_pos _)) (sharedCost_pos p)

theorem shared_magnetic (hk : 0 < k) (q : k ≤ N) (r : Rate B α) (hc : 0 < c)
    (l : scale c ≤ B) (j : Boundary P k α H y) (g : Boundary Q k α H y)
    (u : Boundary U k α H y) :
    Squares (magneticTrace k c P Q U) k α (sharedCost B*H) y := by
  have e := ((j.reflected_curl hk q r hc l).add (u.reflected_curl hk q r hc l)).scaled
    (by norm_num : (0:ℝ) ≤ 1/2)
  have := g.nonneg
  have := traceCost_pos r.positive
  refine ((g.green_curl hk r hc l).add (e.squares (by positivity) r hk)).mono ?_
  exact le_of_eq (by unfold sharedCost; ring)

theorem magnetic_bound (hk : 0 < k) (q : k ≤ N) (r : Rate B α) (hc : 0 < c)
    (l : scale c ≤ B) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (j : Boundary P k α H y) (g : Boundary Q k α H y)
    (u : Boundary U k α H y) (b : Boundary V k α H y)
    (x : magneticCurl k N Q.field = magneticTrace k c P Q U)
    (x' : magneticCurl k N U.field = magneticTrace k c Q U V) :
    Squares (magnetic k c t Q U) k α (magneticCost B*H) y := by
  rw [magnetic,x,x',magneticCost,mul_assoc (2*productCost B)]
  exact join_squares hk r hc l ht (mul_nonneg (sharedCost_pos r.positive).le g.nonneg)
    (shared_magnetic hk q r hc l j g u) (shared_magnetic hk q r hc l g u b)

end KSVacuum.Uneven.Slab.Elliptic
