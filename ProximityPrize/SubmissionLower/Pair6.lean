import ProximityPrize.SubmissionLower.Arc034
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async true
set_option autoImplicit false
section
/-! Start with a factor above the uniform price. Prefer an index at least five so all higher-index exceptions cost at most the uniform price in the remaining case. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests





/-- The second factor is only charged on sites not covered by the first. -/
theorem disjoint_charge (hr : Seed f y R) (g : Concrete k f y)
    (h : Rich f y R H n) (hw : W.Checked) (hd : Reserve f y R H W)
    (hG : Excess f y R H G W)
    (hb₁ : H.totalDegree=2) (hu₁ : index H=6)
    (hb₂ : G.totalDegree=10) (hu₂ : index G=5) (hn : n=74500000000000000) :
    (sites f y H G).card ≤ 90600000000000000 := by
  have ho : Ahead H.totalDegree (index H) n 2 := by
    rw [hb₁,hu₁,hn];decide +kernel
  have prior := h.prior g.toSetup ho.sound
  have hx := (degree_factor hr.ne hG.joint).trans hr.degree
  have ht := (index_factor hr.ne hG.joint).trans hr.order
  rw [totalDegree_mul_of_isDomain h.prime.ne_zero hG.prime.ne_zero] at hx
  rw [index_mul h.prime.ne_zero hG.prime.ne_zero] at ht
  have hb := hd.prior.degree
  have hu := hd.prior.index
  rw [base_degree] at hb
  rw [base_index] at hu
  have hz := fun z h₀ => (site_mem.mp (show z ∈ sites f y H G from h₀)).1.2
  obtain ⟨full,acc,_⟩ := hw.focus g hG.incidence hd.prior hz hG.positive
    (by omega) (by omega) (hG.toAtom.box hr) (by decide) hG.large.le
  have paid : Plain G.totalDegree (index G) H.totalDegree (index H) 2 90600000000000000 := by
    rw [hb₂,hu₂,hb₁,hu₁]
    let w : Window := ⟨10,10,360,360,2167416702,1,1⟩
    have hwnd : windowI w 5 2 6 2 90600000000000000 (116980^2) := by decide +kernel
    exact hwnd.sound (by decide) le_rfl le_rfl
  exact (full.plain g.toSetup prior hz acc (by decide) paid).le

theorem Seed.retry_sites {V : Trial} (hr : Seed f y R) (g : Setup f y)
    (hG : Excess f y R H G W) (h : Rich f y R H n)
    (hl : (hits f y H).card ≤ i) (hh : (sites f y H G).card ≤ j)
    (he : i+j+198+V.price (85-index H-index G) < target) :
    ∃ Q,Excess f y R (H*G) Q V := by
  apply hr.retry g hG.joint
  rw [index_mul h.prime.ne_zero hG.prime.ne_zero,←Nat.sub_sub]
  have hu : (hits f y (H*G)).card ≤ (hits f y H).card + (sites f y H G).card := by
    refine le_trans (card_le_card ?_) (card_union_le (hits f y H) (sites f y H G))
    rw [hits,locus_mul]
    intro z hz
    by_cases ha : z ∈ hits f y H
    · exact mem_union_left _ ha
    have hg := (mem_union.mp hz).resolve_left ha
    obtain ⟨hp,hq⟩ := mem_filter.mp hg
    exact mem_union_right _ (site_mem.mpr ⟨⟨hp,fun he => ha (mem_filter.mpr ⟨hp,he⟩)⟩,hq⟩)
  omega
end Aster71.Raw
end
end
