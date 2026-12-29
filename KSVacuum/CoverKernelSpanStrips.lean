import KSVacuum.CoverKernelSpanOwner

/-!
# Uniform coordinate intervals for the fibres of the composite owner
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized.Span

open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion
variable {k n m l N M T : ℕ} (P : Mesh k N M T n m l)
  {d r p : ℕ} {g f : AxisMap r} {u v : AxisMap d}
  {φ : Energy.Lattice → Energy.Lattice}

/-- A lower knot in the indicated top cell lies in at most three times
the nominal pitch consecutive lower sites. -/
def strip (u : AxisMap d) (g : AxisMap r) (p : ℕ) (z : ℤ) : Finset ℤ :=
  Ico (u.cell (g.t z)) (u.cell (g.t z) + ((3*p:ℕ):ℤ))

theorem strip_card (u : AxisMap d) (g : AxisMap r) (p : ℕ) (z : ℤ) :
    (strip u g p z).card = 3*p := by
  rw [strip,Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast]

theorem strip_mem (e : r = d*p) (hp : 0 < p) {x z : ℤ}
    (h : g.cell (u.t x) = z) : x ∈ strip u g p z := by
  have q := g.cell_spec (u.t x)
  rw [h] at q
  let y := u.cell (g.t z)
  have a : u.t y ≤ g.t z ∧ g.t z < u.t (y+1) := u.cell_spec _
  refine mem_Ico.mpr ⟨u.increasing.le_iff_le.mp (a.1.trans q.1),?_⟩
  change x < y + ((3*p:ℕ):ℤ)
  by_contra! bad
  have idx : y+1+((2*p:ℕ):ℤ) ≤ x := by omega
  have gap := knot_gap u (y+1) (2*p)
  have eq : (d:ℤ) * ((2*p:ℕ):ℤ) = 2 * (r:ℤ) := by rw [e]; push_cast; ring
  rw [eq] at gap
  linarith only [q.2,a.2,u.increasing.monotone idx,gap,(g.span z).2]

def timeStrip (p : ℕ) (z : ℤ) : Finset ℤ := Ico (z*p) ((z+1)*p)

theorem timeStrip_card (p : ℕ) (z : ℤ) : (timeStrip p z).card = p := by
  rw [timeStrip,Int.card_Ico,add_mul,one_mul,add_sub_cancel_left,Int.toNat_natCast]

/-- The bound counts any finite subset of one cover fibre. In particular it
does not pay a separate rounding factor at each intermediate mesh. -/
theorem Tracks.card (q : Tracks g f p φ) (z : Energy.Lattice) (s : Finset Energy.Lattice)
    (hs : ∀ x ∈ s, φ x = z) : (s.card:ℝ) ≤ 9 * (p:ℝ)^3 := by
  obtain ⟨d₀,g₀,f₀,e,h⟩ := q.direct
  have sub : s ⊆ timeStrip p z.1 ×ˢ
      (strip g₀ g p z.2.1 ×ˢ strip f₀ f p z.2.2) := by
    intro x hx
    rw [← hs x hx]
    exact mem_product.mpr ⟨mem_Ico.mpr (q.time x),mem_product.mpr
      ⟨strip_mem e q.pos (h x).1.symm,strip_mem e q.pos (h x).2.symm⟩⟩
  have c := card_le_card sub
  rw [card_product,card_product,timeStrip_card,strip_card,strip_card] at c
  have v : (s.card:ℝ) ≤ (p:ℝ) * (3*p * (3*p)) := by exact_mod_cast c
  exact v.trans_eq (by ring)

end KSVacuum.Haar.Forest.Rect.Linearized.Span
