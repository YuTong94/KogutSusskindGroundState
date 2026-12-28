import KSVacuum.EllipticMagnetic

/-!
# The one-sided electric traces and a pointwise bound throughout the slab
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

theorem damp_velocity (hk : 0 < k) (q : k ≤ N) (r : Rate B α) (hc : 0 < c)
    (l : scale c ≤ B) (g : Boundary Q k α H y) (u : Boundary U k α H y) (i : Fin 3) :
    Fine (radial k N (fun p => damp (c*p)) (velocity k i Q U)) k α (3*traceCost B*H) y := by
  have a := smooth_damp hk q r hc l
  have p := (traceCost_pos r.positive).le
  rw [velocity,map_sub,map_sub,commute]
  exact (((a.value.fine p (u.size i)).sub (a.value.fine p (g.size i))).sub
    ((a.diff i).fine p (g.size 2))).mono (by linarith)

theorem Boundary.longitudinal (g : Boundary Q k α H y) (p : 0 ≤ α)
    (h : DiffRows k N i α C F) :
    Fine (Elliptic.longitudinal k F i Q) k α (C*H) y := by
  unfold DiffRows at h
  have a := h.fine p (g.force 2) g.nonneg
  rw [LinearMap.comp_apply] at a
  exact a

def centerCost (B : ℝ) := 3*traceCost B + B*derivativeBound B
def endpointCost (B : ℝ) := centerCost B + B/2
def electricCost (B : ℝ) := 2*productCost B*endpointCost B + 2*B*derivativeBound B

theorem centerCost_pos (p : 0 < B) : 0 < centerCost B :=
  add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (traceCost_pos p))
    (mul_nonneg p.le (derivativeBound_nonneg p))

theorem endpointCost_pos (p : 0 < B) : 0 < endpointCost B :=
  add_pos (centerCost_pos p) (by positivity)

theorem electricCost_pos (p : 0 < B) : 0 < electricCost B :=
  add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) (productCost_pos _))
    (endpointCost_pos p)) (mul_nonneg (by positivity) (derivativeBound_nonneg p))

theorem center_bound (hk : 0 < k) (q : k ≤ N) (r : Rate B α) (hc : 0 < c)
    (l : scale c ≤ B) (j : Boundary P k α H y) (g : Boundary Q k α H y)
    (u : Boundary U k α H y) (i : Fin 3) :
    Fine (center k c i P Q U) k α (centerCost B*H) y := by
  have a := ((damp_velocity hk q r hc l g u i).add (damp_velocity hk q r hc l j g i)).scaled
    (by norm_num : (0:ℝ) ≤ 1/2)
  have b := slopeDamp_rows (N := N) r hk hc l i
  have d := ((g.longitudinal r.pos.le b).add (j.longitudinal r.pos.le b)).scaled
    (by positivity : 0 ≤ c/2)
  refine (a.sub d).mono ?_
  unfold centerCost
  have h := mul_le_mul_of_nonneg_right ((scale_c hc).trans l)
    (mul_nonneg (derivativeBound_nonneg r.positive) g.nonneg)
  linarith

theorem endpoint_bound (hk : 0 < k) (q : k ≤ N) (r : Rate B α) (hc : 0 < c)
    (l : scale c ≤ B) (j : Boundary P k α H y) (g : Boundary Q k α H y)
    (u : Boundary U k α H y) (i : Fin 3) :
    Fine (outgoing k c i P Q U) k α (endpointCost B*H) y ∧
    Fine (incoming k c i P Q U) k α (endpointCost B*H) y := by
  have a := center_bound hk q r hc l j g u i
  have b := (g.force i).scaled (by positivity : 0 ≤ c/2)
  have d : centerCost B*H + c/2*H ≤ endpointCost B*H := by
    rw [endpointCost,add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ((scale_c hc).trans l) (by norm_num)) g.nonneg)
  exact ⟨(a.sub b).mono d,(a.add b).mono d⟩

theorem electric_bound (hk : 0 < k) (q : k ≤ N) (r : Rate B α) (hc : 0 < c)
    (l : scale c ≤ B) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (j : Boundary P k α H y) (g : Boundary Q k α H y)
    (u : Boundary U k α H y) (b : Boundary V k α H y) (i : Fin 3) :
    Fine (electric k c t i P Q U V) k α (electricCost B*H) y := by
  have a := join_fine hk r hc l ht (mul_nonneg (endpointCost_pos r.positive).le g.nonneg)
    (endpoint_bound hk q r hc l j g u i).1 (endpoint_bound hk q r hc l g u b i).2
  have d := ((g.longitudinal r.pos.le (slopeBridge_rows r hk hc l (reverse_time ht) i)).add
    (g.longitudinal r.pos.le (slopeBridge_rows r hk hc l ht i))).scaled hc.le
  refine (a.sub d).mono ?_
  unfold electricCost
  have h := mul_le_mul_of_nonneg_right ((scale_c hc).trans l)
    (mul_nonneg (derivativeBound_nonneg r.positive) g.nonneg)
  linarith

end KSVacuum.Uneven.Slab.Elliptic
