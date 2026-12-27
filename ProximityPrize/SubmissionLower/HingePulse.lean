-- PrimeFactor
import ProximityPrize.SubmissionLower.HingeShift
import ProximityPrize.SubmissionLower.BevelExact
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E


open Tests Contact
namespace Full
variable (h : Full f y H b u T)
include h

theorem price_plain (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Setup f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (h₀ : 0 < n)
    (he : Licensed 144500 63000 b u 0 0 0 n (117300^2) freshSum) : T.card < n := by
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets.sub (hS.trans h.inside) (le_refl (3 : Coord))
  exact hb.scene g.rates (by decide) hj ho hw (by positivity)
    (hb.ordinary g.rates (by decide) hj)

theorem price_start (klein : Supply f.labels y 253 110 253 (compactRow k f.labels y 253) compactSum) (mini : Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) tinySum) (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (he : firstFee b u n) (hu : 3≤u) (hnn : n=price7110 u) :
    T.card < n := by
  rcases he with he|⟨hs₀,hsmall,he⟩
  · exact h.price_plain new g.toSetup hp hd ha h₀ he
  have hx := mini.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  rcases he with he | ⟨_,he⟩
  case inr =>
    unfold price7110 at hnn
    omega
  refine Licensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (peak_pos b u) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  have modes : ∃ F, F ∉ Ideal.span {H} ∧ F.totalDegree ≤ 7652 ∧ WeightCap Fin.val 3284 F ∧
      (decide (90 ≤ u ∧ 201 ≤ b) = true → 175 ≤ vRate u ∧ 400 ≤ sRate b u ∧
        F.totalDegree ≤ 253 ∧ WeightCap Fin.val 110 F) ∧
      ShortEq k F ∧ ∀ x ∈ S,eval (y x) F = 0 := by
    by_cases hot : 90 ≤ u ∧ 201 ≤ b
    · obtain ⟨G,hG,hdeg,hfw,hsf,hv⟩ := klein.compactAux
        (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
        h.toTypeCap h.derivative (h.coprime hd) (by decide) (hsmall hot)
      exact ⟨G,hG,hdeg.trans (by decide),hfw.mono (by decide),
        fun _ => ⟨by unfold vRate;omega,by unfold sRate;omega,hdeg,hfw⟩,
        hsf,fun x hm => hv _ (h.inside (hS hm))⟩
    obtain ⟨G,hG,hdeg,hfw,hsf,hv⟩ := hx.subset (hS.trans h.inside)
    exact ⟨G,hG,hdeg.trans (by decide),hfw,by simp [hot],hsf,hv⟩
  obtain ⟨F,hF,hdeg,hfw,hcut,hsf,hv⟩ := modes
  refine hb.scene g.rates (by decide) hj ho hw (peak_pos b u).le ?_
  unfold peakFee
  split
  · rename_i hu
    obtain ⟨κ₀,hι⟩ := g.properties.inclusion
    have hn' := g.properties.length
    have hx' := g.rates.bounds.2.2.1
    have hs' := hb.small
    exact hj.wide_reduced hb.speed hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
      (hb.speed.vertical.trans hb.room.flat.le)
      (by unfold sRate vRate;omega) (by unfold vRate;omega) (by unfold sRate vRate;omega)
      hb.law hb.deg hb.indexSpeed (by unfold sRate vRate;omega) hb.active hb.small hu.2 hb.prime hR hm
      ⟨F,hF,hdeg,hfw,hcut,hsf,hv⟩
  exact hb.solid g.rates g.properties hj hR hm ⟨F,hF,hdeg.trans (by decide),hsf,hv⟩

end Full
end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


structure Launch (ρ : K →+* k) (fam : Family) (F : Form k) (E : Type) [Field E]
    [Algebra (Polynomial k) E] : Prop where
  ne : F ≠ 0
  low : F.totalDegree ≤ 229
  thin : Raw.index F ≤ 98
  head : altitude 132050 F < 170*178363
  vanishes : ∀ z ∈ fam.labels,eval (fieldJet E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) F) = 0

theorem launch (ρ : K →+* k) (fam : Family) (fit : Fits fam 132050) :
    ∃ F : Form k,Launch ρ fam F E := by
  obtain ⟨F,hF,hn⟩ := JointSeed.Entry.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hp,ha⟩ := mem_vault.mp hF
  obtain ⟨hb,hh⟩ := (physical_iff (by decide)).mp hp
  obtain ⟨hd,hi⟩ := full_box.mp (box_mono le_rfl le_rfl (by decide : 27 ≤ 98) hb)
  refine ⟨F,⟨hn,hd,hi,hh,fun z hz => ?_⟩⟩
  rw [←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46313) hz (fit z hz) (by decide)
    (by rw [mul_zero,add_zero];exact hh) ha

theorem Launch.higher (h : Launch ρ fam F E) : altitude 132050 F < 170*178363 := by
  suffices altitude 132050 F ≤ 170*178363-1 by omega
  apply altitude_iff.mpr
  intro i hi
  have he := ceiling 132050 F i hi
  have hh := h.head
  omega

def Edge (b u : ℕ) :=
  3≤u ∧ u≤13 ∧ u≤3*b ∧ broad.limit u < b ∧ b < bottom7110 u

theorem low_window {u : ℕ} (h : 3≤u) (hi : u≤64) :
    229 ≤ top7110 u ∧ (u≤13 ∨ bottom7110 u ≤ (u+2)/3) := by
  have hc : check (fun i => decide (229 ≤ top7110 (i+3) ∧
      (i+3≤13 ∨ bottom7110 (i+3) ≤ (i+3+2)/3))) 62 = true := by decide +kernel
  obtain ⟨i,rfl⟩ : ∃ i, u = i+3 := ⟨u-3,by omega⟩
  exact of_decide_eq_true (checked hc (show i < 62 by omega))

def Outside (ρ : K →+* k) (fam : Family) (E : Type) [Field E]
    [Algebra (Polynomial k) E] : Prop :=
  ∃ F H, Launch ρ fam F E ∧ Atom F H ∧
    65 ≤ Raw.index H ∧ Raw.index H ≤ 98 ∧ H.totalDegree ≤ 229 ∧
    broad.limit (Raw.index H) < H.totalDegree ∧
    (H.totalDegree < bottom7110 (Raw.index H) ∨ top7110 (Raw.index H) < H.totalDegree) ∧
    primary.price (Raw.index H) < (hits fam (fieldJet E ρ fam) H).card

theorem Launch.first (outside : ¬ Outside ρ fam E) (h : Launch ρ fam F E) (hc : fam.labels.card = 250590000000000000)
    (fit : Fits fam 132050) (g : Concrete k fam jets) :
    ∃ H, Atom F H ∧ ((Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H)) ∨
      Edge H.totalDegree (Raw.index H)) ∧
      primary.price (Raw.index H) < (hits fam jets H).card := by
  by_contra! no
  let W : Trial := ⟨2557,0,0,0,[]⟩
  have cap (H) (hH : Atom F H) : (locus jets fam.labels H).card ≤ W.price (Raw.index H) := by
    by_contra! hn
    have hl : primary.price (Raw.index H) < (hits fam jets H).card := by
      have hle : primary.price (Raw.index H) ≤ W.price (Raw.index H) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      exact hle.trans_lt hn
    have hg : Excess fam jets F 1 H focusOnly := by
      refine ⟨hH,by simpa using hH.divides,?_⟩
      rw [sites_one]
      exact hl
    have hd := Reserve.one (W:=focusOnly) fam jets F rfl rfl
    have hq := fun x hx => (site_mem.mp (show x ∈ sites fam jets 1 H from hx)).1.2
    have hx := (degree_factor h.ne hH.divides).trans h.low
    have hi := (index_factor h.ne hH.divides).trans h.thin
    have hu : PolyBox k (170*178363) (toE H) :=
      polyBox_map (altitude_iff.mp ((altitude_factors _ h.ne hH.divides).trans h.head.le))
    obtain ⟨hf,ha,_⟩ := PassfocusOnly.valid.focus g hg.incidence hd.prior hq hg.positive
      (by change H.totalDegree+0≤229;omega) (by change Raw.index H+0≤98;omega)
      hu (by decide) hg.large.le
    have low := hf.low
    have he : broad.limit (Raw.index H) < H.totalDegree := by
      by_contra! hh
      have small : Raw.index H ≤ 12 := by
        by_contra! hbig
        have hu : broad.limit (Raw.index H) = 0 := by
          unfold broad Trial.limit
          rw [List.getElem?_eq_none (by simp;omega)]
          rfl
        exact hH.degree_pos.not_ge (hh.trans hu.le)
      exact (no H hH (Or.inl ⟨small,hh⟩)).not_gt hl
    have clear : bottom7110 (Raw.index H) ≤ H.totalDegree ∧ H.totalDegree ≤ top7110 (Raw.index H) := by
      by_contra! hbad
      by_cases hover : 65 ≤ Raw.index H
      · exact outside ⟨F,H,h,hH,hover,hi,hx,he,by omega,hl⟩
      have hw := low_window low (by omega)
      have hd := index_le_degree H
      exact (no H hH (Or.inr ⟨low,by omega,hd,he,by omega⟩)).not_gt hl
    have Hstart := screenScan.sound screened low low hi clear.1 clear.2
    have hp : 0<price7110 (Raw.index H) := by unfold price7110;positivity
    have hh := hf.price_start (compact_supply ρ fam (fun {_} hz => fit _ hz)) (tiny_supply ρ fam (fun {_} hz => fit _ hz)) (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
      g hd.prior hq ha hu (by decide) hp Hstart low rfl
    rw [sites_one] at hh
    exact hn.not_ge hh.le
  have ht := spread W h.ne g.jets.values cap
  have he : locus jets fam.labels F = fam.labels := filter_true_of_mem h.vanishes
  rw [he,hc] at ht
  change 250590000000000000 ≤ F.totalDegree+2557*Raw.index F*1000000000000 at ht
  have := h.low
  have := h.thin
  omega

end Aster71.Contact
end
