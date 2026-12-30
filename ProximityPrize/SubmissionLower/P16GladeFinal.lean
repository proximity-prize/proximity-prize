import ProximityPrize.SubmissionLower.P16Grove6x2r2p2q6m0
import ProximityPrize.SubmissionLower.P16Grove6x5r2p3q6m0
import ProximityPrize.SubmissionLower.P16Grove6x8r2p2q6m4
import ProximityPrize.SubmissionLower.P16Grove6x10r1p3q6m4
import ProximityPrize.SubmissionLower.P16Birch6x11r1p2q5m4
import ProximityPrize.SubmissionLower.P16CliffBank6x12a0
import ProximityPrize.SubmissionLower.P16Grove6x13r1p2q5m4
import ProximityPrize.SubmissionLower.P16CliffBank6x14a0
import ProximityPrize.SubmissionLower.P16Grove6x15r2p3q6m7
import ProximityPrize.SubmissionLower.P16CliffBank6x16a1
import ProximityPrize.SubmissionLower.P16CliffBank6x17a2
import ProximityPrize.SubmissionLower.P16Grove7x10r1p1q3m3
import ProximityPrize.SubmissionLower.P16Grove7x11r1p3q6m3
import ProximityPrize.SubmissionLower.P16Aspen7x12r2p3q6m0
import ProximityPrize.SubmissionLower.P16Grove7x13r1p3q6m3
import ProximityPrize.SubmissionLower.P16CliffBank7x14a0
import ProximityPrize.SubmissionLower.P16Birch7x15r1p3q7m4
import ProximityPrize.SubmissionLower.P16Grove7x16r2p3q7m1
import ProximityPrize.SubmissionLower.P16Grove7x17r2p3q6m1
import ProximityPrize.SubmissionLower.P16GladePattern
import ProximityPrize.SubmissionLower.P16GradeBase

set_option linter.all false
set_option Elab.async false

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Spire.Third.Cliff

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}




variable {T : Pay}
local notation "alt" => altitude (131071+D.natDegree) H
local notation "sz" => H.totalDegree
local notation "wt" => Raw.index H
local notation "bw" => Banner.width (toE H)
local notation "tp" => Bevel.topPair H

open Spire Spire.Third
theorem readySpecial (sp : Special b u) : Ready b u := by
  rcases sp with ⟨rfl,hl,hr⟩|⟨rfl,hl,hr⟩
  · interval_cases b
    · exact ready6x2
    · exact ready6x3
    · exact ready6x4
    · exact ready6x5
    · exact ready6x6
    · exact ready6x7
    · exact ready6x8
    · exact ready6x9
    · exact ready6x10
    · exact ready6x11
    · exact ready6x12
    · exact ready6x13
    · exact ready6x14
    · exact ready6x15
    · exact ready6x16
    · exact ready6x17
  · interval_cases b
    · exact ready7x10
    · exact ready7x11
    · exact ready7x12
    · exact ready7x13
    · exact ready7x14
    · exact ready7x15
    · exact ready7x16
    · exact ready7x17

theorem closeSpecial (τ : Trace ρ fam D S)
    (src : Source ρ fam R E) (fit : Contact.Fits fam 132102)
    (hh : PrimeCase fam jets R H) (sp : Special sz wt) : False := by
  have g : Inlet ρ fam R E := ⟨src.seed,fit,src.table⟩
  have bounds : 2≤sz ∧ sz≤17 ∧ 6≤wt ∧ wt≤7 := by unfold Special at sp;omega
  obtain ⟨K,hvale,hglade⟩ := readySpecial sp
  have ht := τ.belowVale g hh (by omega) hvale
  have hd := altitude_degree (131071+D.natDegree) hh.prime.ne_zero
  have ha : 131071*sz ≤ alt := (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd
  obtain ⟨l,h,m,v,hs,hv,hp,hm,hfast,hwt⟩ := choose_pattern g hh sp
  obtain ⟨T,a,w,z₀,p,d,e,c,i,j,credit,fee,walk,hi,hj⟩ := hglade _ _ _ _ _ _ hp alt ha ht
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  have pay := τ.receive hh hμ bounds.1 bounds.2.1 bounds.2.2 hs hv credit
  obtain ⟨hl,hr⟩ := ends hh
  rcases show endWeight H=1 ∨ endWeight H=2 by omega with hw|hw
  · have hsize : 3≤sz := by
      obtain ⟨v',h₀,_,h₁⟩ := origin hh.prime.ne_zero
      exact (three_size h₀ (by omega)).1.trans h₁
    have hx : sz≤20 ∧ 6≤wt ∧ wt≤7 ∧ 90000000000≤Timber.fuel sz wt :=
      ⟨by omega,by omega,by omega,glade_fuel sp hsize⟩
    rw [Fee, hw,if_pos rfl] at fee
    rw [hw] at walk
    exact τ.birch g hh hμ hw hx hm pay fee walk hi hj
  rw [Fee,hw,if_neg (by decide : ¬(2:ℕ)=1)] at fee
  rw [hw] at walk
  exact τ.aspen g hh hμ hw bounds.2.2 bounds.2.1 (τ.extra src fit hh)
    (hfast hw) (hwt hw) pay fee walk hi hj

theorem noInner : ¬ PineFinal16.Inner := by
  rintro ⟨fam,D,S,R,H,τ,src,fit,hh,hu,hb⟩
  let k := AlgebraicClosure K
  let ρ := algebraMap K k
  let E := FractionRing (Polynomial k)
  let _ : CharP k 2130706433 := charP_of_injective_ringHom ρ.injective 2130706433
  let _ : CharP E 2130706433 :=
    charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial k) E)
    (IsFractionRing.injective ..)
  exact closeSpecial τ src fit hh (Contact.onlySpecial τ src fit hh hu hb)

end Pine71.Swell
end
end

namespace ProximityPrize.Benchmark
theorem lower7116 : GoalPacket7101.ExcludeAt 264940000000000000 1 1030 :=
  PineFinal16.low Pine71.Swell.noInner
end ProximityPrize.Benchmark
