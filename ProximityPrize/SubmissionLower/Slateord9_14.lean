-- TrimFocus
import ProximityPrize.SubmissionLower.Arc033
import ProximityPrize.SubmissionLower.Slateord9_4
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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
variable {A U : ℕ}
theorem Seed.search_cap (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hu₀ : index R ≤ U+index D)
    (hl : 256 + W.price U < (rest f y D).card) :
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
  have hi := hu₀
  rw [index_mul (left_ne_zero_of_mul hn) ht] at hi
  have hu := W.price_mono (show index F ≤ U by omega)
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

theorem Seed.retry_cap (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hu : index R ≤ U+index D)
    (hl : (hits f y D).card + 256 + W.price U < target) :
    ∃ H, Excess f y R D H W := by
  apply h.search_cap g hd hu
  have he := sum_rest f y D
  rw [← h.count] at he
  unfold target at hl
  omega

theorem Excess.focus_trim (h : Excess f y R D H W) (g : Concrete k f y) (hr : Seed f y R) (hw : Trimmed W A U)
    (hA : R.totalDegree ≤ limitA W A+D.totalDegree)
    (hU : index R ≤ limitU W U+index D)
    (hd : Reserve f y R D W) :
    Rich f y R H (W.price (index H)) ∧ H.totalDegree ≤ W.limit (index H) := by
  have hx := (degree_factor hr.ne h.joint).trans hr.degree
  have ht := (index_factor hr.ne h.joint).trans hr.order
  have hn := ne_zero_of_dvd_ne_zero hr.ne hd.divides
  rw [totalDegree_mul_of_isDomain hn h.prime.ne_zero] at hx
  rw [index_mul hn h.prime.ne_zero] at ht
  have hb := hd.prior.degree
  have hu := hd.prior.index
  rw [base_degree] at hb
  rw [base_index] at hu
  have h₁ := (degree_factor hr.ne h.joint).trans hA
  have h₂ := (index_factor hr.ne h.joint).trans hU
  rw [totalDegree_mul_of_isDomain hn h.prime.ne_zero] at h₁
  rw [index_mul hn h.prime.ne_zero] at h₂
  obtain ⟨hf,ha,_⟩ := hw.globalCheck.focus g h.incidence hd.prior
    (fun _ hx => (site_mem.mp hx).1.2) h.positive (by change H.totalDegree+W.r≤256;omega) (by change index H+W.t≤111;omega)
    (h.toAtom.box hr) (by decide) h.large.le (by omega)
  have hl : H.totalDegree ≤ W.limit (index H) := by
    by_contra! hl
    have hp : 0<W.price (index H) := hw.globalCheck.positive h.positive
    exact h.large.not_ge (hf.afford g hd.prior
      (fun _ hx => (site_mem.mp hx).1.2) ha (h.toAtom.box hr) (by decide) hp
      (hw.charge _ _ hf.low h.incidence.index_le (by omega) (by omega) hl)).le
  have he := sites_subset f y D H
  exact ⟨⟨h.toAtom,⟨⟨h.typeCap,filter_subset _ _,hf.nonempty.mono he,
    fun _ hz => (mem_filter.mp hz).2⟩,hf.active,hf.small⟩,
    h.large.trans_le (card_le_card he)⟩,hl⟩

theorem Excess.return_to {k' : K →+* k} (h : Excess f (Contact.fieldJet E k' f) S D H W)
    (hr : Seed f (Contact.fieldJet E k' f) R) (hd : D ∣ R)
    (g : Setup f (Contact.fieldJet E k' f))
    (h' : Rich f (Contact.fieldJet E k' f) S H n)
    (hb : Below H.totalDegree (index H) (256+H.totalDegree) (111+index H) n)
    [CharP k 2130706433] : Excess f (Contact.fieldJet E k' f) R D H W := by
  have ha := Contact.return_factor hr g h' hb
  refine ⟨⟨h.prime,ha,h.positive⟩,?_,h.large⟩
  have hn : ¬ H ∣ D := by
    intro hh
    obtain ⟨x,hx⟩ := h.incidence.nonempty
    have ht := site_mem.mp hx
    apply ht.1.2
    obtain ⟨T,rfl⟩ := hh
    rw [map_mul,map_mul,ht.2,zero_mul]
  obtain ⟨F,rfl⟩ := hd
  exact mul_dvd_mul_left D ((h.prime.dvd_or_dvd ha).resolve_left hn)

end Aster71.Raw
end
