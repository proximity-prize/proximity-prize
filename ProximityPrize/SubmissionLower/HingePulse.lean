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
    (he : Licensed 144500 63000 b u 0 0 0 n (117532^2) freshSum) : T.card < n := by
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
  low : F.totalDegree ≤ 251
  thin : Raw.index F ≤ 109
  head : altitude 132078 F < 186*178324
  vanishes : ∀ z ∈ fam.labels,eval (fieldJet E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) F) = 0

theorem launch (ρ : K →+* k) (fam : Family) (fit : Fits fam 132078) :
    ∃ F : Form k,Launch ρ fam F E := by
  obtain ⟨F,hF,hn⟩ := JointSeed.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hp,ha⟩ := mem_vault.mp hF
  obtain ⟨hb,hh⟩ := (physical_iff (by decide)).mp hp
  obtain ⟨hd,hi⟩ := full_box.mp (box_mono le_rfl le_rfl (by decide : 30 ≤ 109) hb)
  refine ⟨F,⟨hn,hd,hi,hh,fun z hz => ?_⟩⟩
  rw [←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46246) hz (fit z hz) (by decide)
    (by rw [mul_zero,add_zero];exact hh) ha

theorem Launch.higher (h : Launch ρ fam F E) : altitude 132078 F < 186*178324 := by
  suffices altitude 132078 F ≤ 186*178324-1 by omega
  apply altitude_iff.mpr
  intro i hi
  have he := ceiling 132078 F i hi
  have hh := h.head
  omega

def Edge (b u : ℕ) :=
  3≤u ∧ u≤15 ∧ u≤3*b ∧ broad.limit u < b ∧ b < bottom7110 u

theorem low_window {u : ℕ} (h : 3≤u) (hi : u≤109) :
    (if u ≤ 41 then 251 else if u ≤ 64 then 197 else 0) ≤ top7110 u ∧ (u≤15 ∨ bottom7110 u ≤ (u+2)/3) := by
  have hc : check (fun i => decide ((if i+3 ≤ 41 then 251 else if i+3 ≤ 64 then 197 else 0) ≤ top7110 (i+3) ∧
      (i+3≤15 ∨ bottom7110 (i+3) ≤ (i+3+2)/3))) 107 = true := by decide +kernel
  obtain ⟨i,rfl⟩ : ∃ i, u = i+3 := ⟨u-3,by omega⟩
  exact of_decide_eq_true (checked hc (show i < 107 by omega))

end Aster71.Contact
end
