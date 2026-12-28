import KSVacuum.EllipticRoute

/-!
# Outgoing connector averages and scaled sampling at the actual anchors
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)
variable [NeZero T]
variable {S W : Fin T → Slice N} (Y : Fin T → Fields m)
variable {v w : Nodes N}

omit [NeZero N] [NeZero m] in
theorem nodal_one (g : AxisMap k) (N : ℕ) (j : ZMod m) :
    g.read false N m (fun _ => 1) j = 1 := by
  have hk := g.large
  let : NeZero k := ⟨by omega⟩
  exact avg_const (ι := Draw k) (1:ℝ)

omit [NeZero m] in
theorem nodal_row (g f : AxisMap k) (N : ℕ) [NeZero N] (j : Site m) :
    ∑ x : Site N, kernel2 g f false false j x = (k:ℝ) := by
  have a := average_kernel g f false false j (fun _ _ => (1:ℝ) : Plane N)
  simp only [mul_one] at a
  rw [← a]
  change (k:ℝ) * g.read false N m (fun _ => f.read false N m (fun _ => 1) j.2) j.1 = _
  rw [nodal_one,nodal_one,mul_one]

def anchorValues (g f : AxisMap k) (m : ℕ) (v : Nodes N) : Nodes m :=
  WithLp.toLp 2 fun j => (k:ℂ)*v (anchor g f N j)

def extendValues (g f : AxisMap k) (N : ℕ) (u : Nodes m) : Nodes N :=
  WithLp.toLp 2 fun x => (k:ℂ)⁻¹ * u (cellRoot g f m x)

include h p' in
theorem anchor_onto (u : Nodes m) :
    anchorValues g f m (extendValues g f N u) = u := by
  ext j
  change (k:ℂ) * ((k:ℂ)⁻¹ * u (cellRoot g f m (anchor g f N j))) = u j
  rw [anchor_cell h.toRepeats p'.toRepeats,mul_inv_cancel_left₀ (k_ne g)]

abbrev Routes (g f : AxisMap k) (m N : ℕ) :=
  ∀ (j : Site m) (x : Site N), Route k (anchor g f N j) x

theorem routes_exist (g f : AxisMap k) (m N : ℕ) [NeZero N] : Nonempty (Routes g f m N) :=
  ⟨fun _ _ => (Route.connected (by have := g.large; omega) _ _).some⟩

variable (P : Routes g f m N)

def connector (P : Routes g f m N) : Fields N →ₗ[ℂ] Nodes m where
  toFun X := WithLp.toLp 2 fun j =>
    ∑ x, (kernel2 g f false false j x:ℂ) * (P j x).integral X
  map_add' X Y := by
    ext j
    simp only [map_add,mul_add,sum_add_distrib,PiLp.add_apply]
  map_smul' a X := by
    ext j
    simp only [map_smul,smul_eq_mul,PiLp.smul_apply,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

omit [NeZero m] in
theorem connector_exact (v w : Nodes N) :
    connector P (gradientPair k v w) = M g f N m v - anchorValues g f m v := by
  ext j
  change ∑ x, (kernel2 g f false false j x:ℂ) * (P j x).integral (gradientPair k v w) =
    M g f N m v j - (k:ℂ) * v (anchor g f N j)
  simp only [Route.exact_integral,mul_sub,sum_sub_distrib,← sum_mul,M_kernel,
    ← Complex.ofReal_sum,nodal_row,Complex.ofReal_natCast]

end KSVacuum.Uneven.Slab.Elliptic
