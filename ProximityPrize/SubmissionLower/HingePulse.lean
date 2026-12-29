import ProximityPrize.SubmissionLower.FourthPrice
-- PrimeFactor
import ProximityPrize.SubmissionLower.HingeShift
import ProximityPrize.SubmissionLower.JointTable
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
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
    (he : Licensed 144500 63000 b u 0 0 0 n (117540^2) freshSum) : T.card < n := by
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets.sub (hS.trans h.inside) (le_refl (3 : Coord))
  exact hb.scene g.rates (by decide) hj ho hw (by positivity)
    (hb.ordinary g.rates (by decide) hj)

theorem price_start (mini : Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) tinySum) (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (he : firstFee b u n) (hu : 3≤u) :
    T.card < n := by
  rcases he with he|⟨hs₀,he⟩
  · exact h.price_plain new g.toSetup hp hd ha h₀ he
  have hx := mini.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (peak_pos b u) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨F,hF,hdeg,hfw,hsf,hv⟩ := hx.subset (hS.trans h.inside)
  refine hb.scene g.rates (by decide) hj ho hw (peak_pos b u).le ?_
  unfold peakFee
  split
  · rename_i hu
    obtain ⟨κ₀,hι⟩ := g.properties.inclusion
    have hn' := g.properties.length
    have hx' := g.rates.bounds.2.2.1
    obtain ⟨hcap,hu⟩ := hu
    exact hj.wide_reduced hb.speed hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
      (hb.speed.vertical.trans hb.room.flat.le)
      (by unfold sRate vRate;omega) (by unfold vRate;omega) (by unfold sRate vRate;omega)
      hb.law hb.deg hb.indexSpeed (by unfold sRate vRate;omega) hb.active hcap hu.2 hb.prime hR hm
      ⟨F,hF,hdeg.trans (by decide),hfw,by simp,hsf,hv⟩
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
  low : F.totalDegree ≤ 256
  thin : Raw.index F ≤ 111
  head : altitude 132078 F < 190*178324
  vanishes : ∀ z ∈ fam.labels,eval (fieldJet E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) F) = 0

theorem launch (ρ : K →+* k) (fam : Family) (fit : Fits fam 132078) :
    ∃ F : Form k,Launch ρ fam F E := by
  obtain ⟨F,hF,hn⟩ := JointSeed.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hp,ha⟩ := mem_vault.mp hF
  obtain ⟨hb,hh⟩ := (physical_iff (by decide)).mp hp
  obtain ⟨hd,hi⟩ := full_box.mp (box_mono le_rfl le_rfl (by decide : 30 ≤ 111) hb)
  refine ⟨F,⟨hn,hd,hi,hh,fun z hz => ?_⟩⟩
  rw [←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46246) hz (fit z hz) (by decide)
    (by rw [mul_zero,add_zero];exact hh) ha

theorem Launch.higher (h : Launch ρ fam F E) : altitude 132078 F < 190*178324 := by
  suffices altitude 132078 F ≤ 190*178324-1 by omega
  apply altitude_iff.mpr
  intro i hi
  have he := ceiling 132078 F i hi
  have hh := h.head
  omega

def Edge (b u : ℕ) :=
  3≤u ∧ u≤16 ∧ u≤3*b ∧ broad.limit u < b ∧ b < bottom7110 u

theorem low_window {u : ℕ} (h : 3≤u) (hi : u≤111) :
    u≤16 ∨ bottom7110 u ≤ (u+2)/3 := by
  by_cases he : u ≤ 16
  · exact Or.inl he
  right
  unfold bottom7110
  rw [List.getElem?_eq_none (by simp;omega)]
  exact le_rfl

end Aster71.Contact
end
set_option linter.all false
set_option maxRecDepth 24000
set_option maxHeartbeats 45000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def startFocus : Trial := ⟨1958,0,0,0,List.replicate 109 256⟩
namespace PassstartFocus
theorem projection_ok : checkProjection startFocus = true := by decide +kernel
def home : List (List Window) := List.replicate 109 []
def far : List (List Window) := [
  [⟨1,128,0,0,0,0,0⟩],
  [⟨2,128,0,0,0,0,0⟩],
  [⟨2,128,0,0,0,0,0⟩],
  [⟨2,128,0,0,0,0,0⟩],
  [⟨3,128,0,0,0,0,0⟩],
  [⟨3,128,0,0,0,0,0⟩],
  [⟨3,128,0,0,0,0,0⟩],
  [⟨4,128,0,0,0,0,0⟩],
  [⟨4,128,0,0,0,0,0⟩],
  [⟨4,128,0,0,0,0,0⟩],
  [⟨5,128,0,0,0,0,0⟩],
  [⟨5,128,0,0,0,0,0⟩],
  [⟨5,128,0,0,0,0,0⟩],
  [⟨6,128,0,0,0,0,0⟩],
  [⟨6,128,0,0,0,0,0⟩],
  [⟨6,128,0,0,0,0,0⟩],
  [⟨7,128,0,0,0,0,0⟩],
  [⟨7,128,0,0,0,0,0⟩],
  [⟨7,128,0,0,0,0,0⟩],
  [⟨8,128,0,0,0,0,0⟩],
  [⟨8,128,0,0,0,0,0⟩],
  [⟨8,128,0,0,0,0,0⟩],
  [⟨9,128,0,0,0,0,0⟩],
  [⟨9,128,0,0,0,0,0⟩],
  [⟨9,128,0,0,0,0,0⟩],
  [⟨10,128,0,0,0,0,0⟩],
  [⟨10,128,0,0,0,0,0⟩],
  [⟨10,128,0,0,0,0,0⟩],
  [⟨11,128,0,0,0,0,0⟩],
  [⟨11,128,0,0,0,0,0⟩],
  [⟨11,124,0,0,0,0,0⟩,⟨125,128,4960,5080,32464769468,1,1⟩],
  [⟨12,118,0,0,0,0,0⟩,⟨119,128,4720,5080,33825894515,1,1⟩],
  [⟨12,112,0,0,0,0,0⟩,⟨113,128,4480,5080,35214255129,1,1⟩],
  [⟨12,107,0,0,0,0,0⟩,⟨108,128,4280,5080,36630032368,1,1⟩],
  [⟨13,103,0,0,0,0,0⟩,⟨104,128,4120,5080,38073383643,1,1⟩],
  [⟨13,98,0,0,0,0,0⟩,⟨99,128,3920,5080,39544443973,1,1⟩],
  [⟨13,94,0,0,0,0,0⟩,⟨95,128,3760,5080,41043327182,1,1⟩],
  [⟨14,91,0,0,0,0,0⟩,⟨92,128,3640,5080,42570127039,1,1⟩],
  [⟨14,88,0,0,0,0,0⟩,⟨89,128,3520,5080,44200864165,1,1⟩],
  [⟨14,85,0,0,0,0,0⟩,⟨86,128,3400,5080,47188570428,1,1⟩],
  [⟨15,82,0,0,0,0,0⟩,⟨83,128,3280,5080,50362940146,1,1⟩],
  [⟨15,80,0,0,0,0,0⟩,⟨81,128,3200,5080,53402071623,1,1⟩],
  [⟨15,77,0,0,0,0,0⟩,⟨78,128,3080,5080,56960130736,1,1⟩],
  [⟨16,75,0,0,0,0,0⟩,⟨76,128,3000,5080,60344943996,1,1⟩],
  [⟨16,72,0,0,0,0,0⟩,⟨73,128,2937,5080,63717623953,1,1⟩],
  [⟨16,67,0,0,0,0,0⟩,⟨68,128,3003,5080,65782574850,1,1⟩],
  [⟨17,62,0,0,0,0,0⟩,⟨63,128,3069,5080,67880560317,1,1⟩],
  [⟨17,57,0,0,0,0,0⟩,⟨58,128,3135,5080,70011514358,1,1⟩],
  [⟨17,55,3201,3201,46052996434,1,1⟩,⟨56,128,3201,5080,72175358040,1,1⟩],
  [⟨18,58,3267,3267,48288219626,1,1⟩,⟨59,128,3267,5080,74372000140,1,1⟩],
  [⟨18,55,3333,3333,49456881225,1,1⟩,⟨56,128,3333,5080,76601337764,1,1⟩],
  [⟨18,52,3399,3399,50623577540,1,1⟩,⟨53,128,3399,5080,78863256916,1,1⟩],
  [⟨19,53,3465,3465,52617312475,1,1⟩,⟨54,128,3465,5080,81157633031,1,1⟩]]
theorem coverage : scans startFocus home far = true := by decide +kernel
theorem valid : startFocus.Checked := by
  have h := coverage
  let W := startFocus
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PassstartFocus


end Aster71.Tests
end
