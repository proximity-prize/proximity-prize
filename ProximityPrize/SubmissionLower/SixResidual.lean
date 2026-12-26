import ProximityPrize.SubmissionLower.SixSlit
import ProximityPrize.SubmissionLower.PayBlock08
import ProximityPrize.SubmissionLower.Arc037
set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false
section
/-! Keep the index of the quotient. A large ordinary degree in one factor
leaves at most three units of index for each residual unit of degree. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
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
theorem Seed.residual (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hl : 209 + W.price (index R-index D) < (rest f y D).card) :
    ∃ H, Excess f y R D H W := by
  obtain ⟨F,rfl⟩ := hd
  have hn := h.ne
  have ht := right_ne_zero_of_mul hn
  have hx : locus y (rest f y D) F = rest f y D := by
    refine filter_true_of_mem fun z hz => ?_
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    have he := h.vanishes z hz
    rw [map_mul,map_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hd
  have hb := (degree_factor hn (dvd_mul_left F D)).trans h.degree
  rw [index_mul (left_ne_zero_of_mul hn) ht] at hl
  have hu := W.price_mono (show index F ≤ index D + index F-index D by omega)
  by_contra! hh
  have ht' : ∀ H,Atom F H → (locus y (rest f y D) H).card ≤ W.price (index H) := by
    intro H hH
    apply le_of_not_gt
    intro he
    exact hh H ⟨⟨hH.prime,hH.divides.trans (dvd_mul_left ..),hH.positive⟩,
      mul_dvd_mul_left _ hH.divides,he⟩
  have hm := spread (T:=rest f y D) W ht (g.jets.values.mono (filter_subset _ _)) ht'
  rw [hx] at hm
  exact hl.not_ge (hm.trans (Nat.add_le_add hb hu))


theorem Seed.again (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hl : (hits f y D).card + 209 + W.price (index R-index D) < target) :
    ∃ H, Excess f y R D H W := by
  apply h.residual g hd
  have he := sum_rest f y D
  rw [← h.count] at he
  unfold target at hl
  omega

theorem Seed.residual_bound (hr : Seed f y R) (joint : D*H ∣ R) :
    index R + 3*(D.totalDegree+H.totalDegree) ≤ 3*209 + index D + index H := by
  obtain ⟨F,rfl⟩ := joint
  have h₁ := left_ne_zero_of_mul hr.ne
  have h₂ := right_ne_zero_of_mul hr.ne
  have h₃ := left_ne_zero_of_mul h₁
  have h₄ := right_ne_zero_of_mul h₁
  have hb := hr.degree
  rw [totalDegree_mul_of_isDomain h₁ h₂,totalDegree_mul_of_isDomain h₃ h₄] at hb
  rw [index_mul h₁ h₂,index_mul h₃ h₄]
  have := index_le_degree F
  omega

theorem Excess.trim (h : Excess f y R D H leanSix)
    (g : Concrete k f y) (hr : Seed f y R) (hd : Reserve f y R D leanSix)
    (hb : D.totalDegree = 16) (hi : index D = 6)
    (ht : 84 ≤ index R) : H.totalDegree ≤ pay23.limit (index H) := by
  have hw := PassleanSix.valid
  have hu := h.toAtom.bound hr
  by_cases hh : 12 ≤ index H ∧ index H ≤ 34
  · have he := hr.residual_bound h.joint
    have hl : H.totalDegree ≤ 180 := by omega
    have h₁ := (degree_factor hr.ne h.joint).trans hr.degree
    have h₂ := (index_factor hr.ne h.joint).trans hr.order
    have hn := ne_zero_of_dvd_ne_zero hr.ne hd.divides
    rw [totalDegree_mul_of_isDomain hn h.prime.ne_zero] at h₁
    rw [index_mul hn h.prime.ne_zero] at h₂
    have h₃ : H.totalDegree+leanSix.r ≤ 209 := by change H.totalDegree+16 ≤ 209; omega
    have h₄ : index H+leanSix.t ≤ 90 := by change index H+6 ≤ 90; omega
    obtain ⟨hf,ha,_⟩ := hw.focus g h.incidence hd.prior
      (fun _ hx => (site_mem.mp hx).1.2) h.positive h₃ h₄
      (h.toAtom.box hr) (by decide) h.large.le
    exact False.elim (h.large.le.not_gt (hf.afford g hd.prior
      (fun _ hx => (site_mem.mp hx).1.2) ha (h.toAtom.box hr) (by decide)
      (hw.positive h.positive) (LeanSix.slit hh.1 hh.2 h.incidence.index_le hl)))
  have hlim : check (fun i => decide ((12 ≤ i ∧ i ≤ 34) ∨ leanSix.limit i ≤ pay23.limit i)) 91 = true :=
    by decide +kernel
  exact (h.focus g hr hw hd).2.trans
    ((of_decide_eq_true (checked hlim (show index H < 91 by omega))).resolve_left hh)

end Aster71.Raw
end
end
