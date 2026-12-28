import KSVacuum.EllipticPhysical

/-!
# Unprojected slab formulas in physical Euclidean coordinates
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

/-- One boundary value and the physical force. All entries include the fine spacing. -/
structure Slice (N : ℕ) where
  field : Fields N
  force : Fields N

structure Boundary (P : Slice N) (k : ℕ) (α H : ℝ) (y : Site N) : Prop where
  size : ∀ a, ‖scaleMap (profile k α y) (component a N P.field)‖ ≤ H
  force : ∀ a, Fine (component a N P.force) k α H y

variable {P Q U V : Slice N} {i : Fin 3}

theorem Boundary.mono (g : Boundary P k α H y) (l : H ≤ C) :
    Boundary P k α C y := ⟨fun a => (g.size a).trans l,fun a => (g.force a).mono l⟩

theorem Boundary.nonneg (g : Boundary P k α H y) : 0 ≤ H :=
  (norm_nonneg _).trans (g.size 0)

theorem commute (k : ℕ) (F : ℝ → ℝ) (i : Fin 3) (v : Nodes N) :
    radial k N F (difference k i N v) = difference k i N (radial k N F v) := by
  apply (freq N).injective
  funext a b
  rw [radial_freq,diff_freq,diff_freq,radial_freq,mul_assoc]

def joinTrace (k : ℕ) (c t : ℝ) (v w : Nodes N) :=
  radial k N (fun p => bridge (1-t) (c*p)) v + radial k N (fun p => bridge t (c*p)) w

/-- Right side of the jump equation after solving for the shared magnetic trace. -/
def magneticTrace (k : ℕ) (c : ℝ) (P Q U : Slice N) :=
  traceGreen k N c (magneticCurl k N Q.force) +
    ((1/2:ℝ):ℂ) • (radial k N (fun p => reflect (c*p)) (magneticCurl k N P.field) +
      radial k N (fun p => reflect (c*p)) (magneticCurl k N U.field))

def magnetic (k : ℕ) (c t : ℝ) (Q U : Slice N) :=
  joinTrace k c t (magneticCurl k N Q.field) (magneticCurl k N U.field)

/-- Integral of the electric field over one unit time interval. -/
def velocity (k : ℕ) (i : Fin 3) (Q U : Slice N) :=
  component i N U.field - component i N Q.field - difference k i N (component 2 N Q.field)

def longitudinal (k : ℕ) (F : ℝ → ℝ) (i : Fin 3) (Q : Slice N) :=
  difference k i N (radial k N F (component 2 N Q.force))

def center (k : ℕ) (c : ℝ) (i : Fin 3) (P Q U : Slice N) :=
  ((1/2:ℝ):ℂ) • (radial k N (fun p => damp (c*p)) (velocity k i Q U) +
    radial k N (fun p => damp (c*p)) (velocity k i P Q)) -
  ((c/2:ℝ):ℂ) • (longitudinal k (slopeDamp c) i Q + longitudinal k (slopeDamp c) i P)

def outgoing (k : ℕ) (c : ℝ) (i : Fin 3) (P Q U : Slice N) :=
  center k c i P Q U - ((c/2:ℝ):ℂ) • component i N Q.force

def incoming (k : ℕ) (c : ℝ) (i : Fin 3) (P Q U : Slice N) :=
  center k c i P Q U + ((c/2:ℝ):ℂ) • component i N Q.force

def electric (k : ℕ) (c t : ℝ) (i : Fin 3) (P Q U V : Slice N) :=
  joinTrace k c t (outgoing k c i P Q U) (incoming k c i Q U V) -
  (c:ℂ) • (longitudinal k (slopeBridge c (1-t)) i Q + longitudinal k (slopeBridge c t) i Q)

theorem reverse_time (h : t ∈ Set.Icc (0:ℝ) 1) : 1-t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

theorem join_fine (hk : 0 < k) (r : Rate B α) (hc : 0 < c) (l : scale c ≤ B)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (p : 0 ≤ H) (g : Fine v k α H y) (j : Fine u' k α H y) :
    Fine (joinTrace k c t v u') k α (2*productCost B*H) y := by
  have b := (scale_c hc).trans l
  rw [two_mul,add_mul]
  exact ((bridge_rows hk r hc b (reverse_time ht)).fine r.pos.le g p).add
    ((bridge_rows hk r hc b ht).fine r.pos.le j p)

theorem join_squares (hk : 0 < k) (r : Rate B α) (hc : 0 < c) (l : scale c ≤ B)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (p : 0 ≤ H) (g : Squares v k α H y) (j : Squares u' k α H y) :
    Squares (joinTrace k c t v u') k α (2*productCost B*H) y := by
  have b := (scale_c hc).trans l
  rw [two_mul,add_mul]
  exact ((bridge_rows hk r hc b (reverse_time ht)).squares r.pos.le g p).add
    ((bridge_rows hk r hc b ht).squares r.pos.le j p)

end KSVacuum.Uneven.Slab.Elliptic
