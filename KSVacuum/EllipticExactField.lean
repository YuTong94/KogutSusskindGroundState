import KSVacuum.EllipticAssignedTrace

/-!
# Exact one-forms and a zero-energy lift through unequal spatial stencils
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

/-- Space gradients at the left endpoint and the forward time difference. -/
def gradientPair (k : ℕ) (v w : Nodes N) := G k 0 N w + G k (-1) N (v-w)

omit [NeZero N] in
theorem gradient_phases (k : ℕ) (v : Nodes N) (D : ℂ) {a : Fin 3} (p : a ≠ 2) :
    component a N (G k D N v) = component a N (G k 0 N v) := by
  apply (node N).injective
  change field N (G k D N v) a = field N (G k 0 N v) a
  rw [G_apply,G_apply]
  rcases show a = 0 ∨ a = 1 by omega with rfl|rfl <;> rfl

omit [NeZero N] in
theorem spatial_gradient (k : ℕ) (v w : Nodes N) {a : Fin 3} (p : a ≠ 2) :
    component a N (gradientPair k v w) = difference k a N v := by
  rw [gradientPair,map_add,gradient_phases k (v-w) (-1) p]
  change difference k a N w + difference k a N (v-w) = _
  rw [← map_add,add_sub_cancel]

omit [NeZero N] in
theorem time_gradient (k : ℕ) (v w : Nodes N) :
    component 2 N (gradientPair k v w) = w - v := by
  apply (node N).injective
  change field N (G k 0 N w + G k (-1) N (v-w)) 2 = _
  rw [map_add,G_apply,G_apply]
  simp [gradient]

theorem gradient_curl (k : ℕ) (v w : Nodes N) :
    magneticCurl k N (gradientPair k v w) = 0 := by
  rw [magneticCurl,LinearMap.sub_apply,comp_apply,comp_apply,
    spatial_gradient k v w (by decide : (1:Fin 3) ≠ 2),
    spatial_gradient k v w (by decide : (0:Fin 3) ≠ 2)]
  exact curl_gradient k v

include h p' in
theorem gradient_read (v w : Nodes N) :
    L g f N m (gradientPair k v w) = gradientPair 1 (M g f N m v) (M g f N m w) := by
  rw [gradientPair,map_add,LG h p',LG h p',map_sub,gradientPair]

def exactField (k : ℕ) (u : Fin T → Nodes N) (t : Fin T) :=
  gradientPair k (u t) (u (t+1))

def exactSlices (k : ℕ) (u : Fin T → Nodes N) (d : Fin T) : Slice N :=
  ⟨exactField k u (-d),0⟩

include h p' in
theorem exact_reads (u : Fin T → Nodes m) :
    reads g f m (exactSlices k (fun t => R₀ g f m N (u t))) = exactField 1 u := by
  funext t
  simp only [reads,exactSlices,exactField,neg_neg,gradient_read h p',MR h p']

theorem exact_magnetic (k : ℕ) (c t : ℝ) (u : Fin T → Nodes N) (d : Fin T) :
    magnetic k c t (exactSlices k u d) (exactSlices k u (d-1)) = 0 := by
  simp only [magnetic,joinTrace,exactSlices,exactField,gradient_curl,map_zero,add_zero]

theorem exact_velocity (k : ℕ) (c t : ℝ) (u : Fin T → Nodes N) (d : Fin T)
    {a : Fin 3} (p : a ≠ 2) :
    slabVelocity k c t a (exactSlices k u d) (exactSlices k u (d-1)) = 0 := by
  simp only [slabVelocity,velocity,exactSlices,exactField,gradient_curl,map_zero,
    add_zero,spatial_gradient _ _ _ p,time_gradient,show -(d-1) = -d+1 by abel,map_sub,sub_self]

theorem exact_energy (k : ℕ) (c : ℝ) (u : Fin T → Nodes N) :
    energy k c (exactSlices k u) = 0 := by
  have z : cut (univ : Finset (Site N)) 0 = 0 := cut_univ _
  simp only [energy,cellEnergy,cellPower,exact_velocity k c _ u _ (by decide : (0:Fin 3) ≠ 2),
    exact_velocity k c _ u _ (by decide : (1:Fin 3) ≠ 2),exact_magnetic,z,
    norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,mul_zero,
    intervalIntegral.integral_zero,sum_const_zero]

end KSVacuum.Uneven.Slab.Elliptic
