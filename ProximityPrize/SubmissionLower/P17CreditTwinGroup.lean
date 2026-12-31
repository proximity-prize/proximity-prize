import ProximityPrize.SubmissionLower.P17SpectrumTapGroup
import ProximityPrize.SubmissionLower.P16SpectrumShelf9
import ProximityPrize.SubmissionLower.P17CreditClearGroup
import ProximityPrize.SubmissionLower.P16CreditRetry
import ProximityPrize.SubmissionLower.P17CreditWidthGroup

section PartP16CreditTwin
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Spectrum
open Finset JointSeed Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.PinePivot16
open scoped Classical
set_option maxHeartbeats 9600000

theorem ready3_9_63500_172_72 : TwinPlan 3 9 63500000000000000 172 72 :=
  plan (by decide) (by decide) (join (z:=1050135) (zone stock172_72_21_32_216_41_ok (xs:=[⟨723277,10296,4284,7922,67,139,3,2175840059872,1555⟩,⟨886706,10296,4284,7979,66,141,3,2177744761223,1555⟩,⟨1050135,10296,4284,8040,66,143,3,2156501557246,1555⟩]) (by decide +kernel)) (fastZone stock172_72_21_32_216_41_ok (xs:=[⟨1159088,10244,4313,7901,47,140,2,1000000,3889812011490,508362663903915934800⟩,⟨1268040,10244,4313,7930,47,141,2,1000000,3871138161119,513962868828809732286⟩,⟨1376993,10244,4313,7950,46,142,2,1000000,3889369715088,521575791427422146864⟩,⟨1485945,10244,4313,7968,45,144,2,1000000,3868864134473,531162112340683484556⟩,⟨1594898,10244,4313,7996,45,145,2,1000000,3850616657902,536787948080807101860⟩,⟨1703850,10244,4313,8023,45,146,2,1000000,3831609596201,542294524788787287113⟩,⟨1812803,10244,4313,8039,44,148,2,1000000,3813886746888,552019985949755003312⟩,⟨1921755,10244,4313,8055,43,149,2,1000000,3833205017923,559793139052208593973⟩,⟨2139660,10244,4313,7863,24,150,2,1000000,4399977566237,599342286635467708013⟩]) (by decide +kernel)))

end Pine71.Contact.Spectrum
end
end PartP16CreditTwin

section PartP16CreditOpening
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Credits
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Layers Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] {b u i j m n a w q r t z l v : ℕ}
  {F G D : MvPolynomial Coord E} {f : Family} {y : K → Coord → E}
open Raw Tests Contact Biv Banner Koala73.PinePivot16
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)}
local notation "ix" => Raw.index

variable {ρ : K →+* k} [CharP k 2130706433]
local notation "jets" => fieldJet E ρ f

variable {p A U : ℕ} {W : Trial}
variable {d : Polynomial k} {S : Axis k}

def Eligible (b u p : ℕ) (W : Trial) :=
  2≤b ∧ 5≤u ∧ W.r≤b+3 ∧ W.t≤u+9 ∧
  Below b u (295+b) (128+u) p ∧ Ahead b u p W.z ∧
  Ahead 3 9 73578000000000000 W.z ∧
  46000000000000000+166000000000000000+295+W.price 67<target

def Defends (b u p : ℕ) :=
  Port.Band b u p 3 9 73578000000000000 ∨
    ∃ W, Clear W 170 67 ∧ Eligible b u p W

theorem clear0 : Clear retry0 170 67 :=
  ⟨retry0Pass,by decide,by decide,by decide +kernel⟩
theorem clear1 : Clear retry1 170 67 :=
  ⟨retry1Pass,by decide,by decide,by decide +kernel⟩
theorem clear2 : Clear retry2 170 67 :=
  ⟨retry2Pass,by decide,by decide,by decide +kernel⟩
theorem clear3 : Clear retry3 170 67 :=
  ⟨retry3Pass,by decide,by decide,by decide +kernel⟩
theorem clear4 : Clear retry4 170 67 :=
  ⟨retry4Pass,by decide,by decide,by decide +kernel⟩
theorem defend (src : Source ρ f R E)
    (τ : Swell.Trace ρ f d S) (nc : ∀ (G : Form k), Rich f jets R G 166000000000000000 →
      G.totalDegree=3 → ix G=9 → False)
    (h : Rich f jets R H p) (h₁ : (hits f jets H).card ≤ 46000000000000000)
    (hd : Defends H.totalDegree (ix H) p) : Nine f jets R H := by
  intro Q q hc hb hu
  obtain ⟨g⟩ := src.table
  rcases hd with hbar|⟨W,hw,hb₀,hu₀,hw₁,hw₂,hb₁,ha,ha',ht⟩
  · rw [←hb,←hu] at hbar
    exact hbar.false_of τ h.full q.full hc g h.large q.large
  have cap : (hits f jets Q).card ≤ 166000000000000000 := by
    by_contra! hbig
    exact nc Q ⟨q.toAtom,q.full,hbig⟩ hb hu
  have q₀ : Rich f jets R Q 63500000000000000 :=
    ⟨q.toAtom,q.full,lt_trans (by decide) q.large⟩
  obtain ⟨F,hF,hA,hU⟩ := Spectrum.ready3_9_63500_172_72.realize hb hu src q₀ src.fits
  refine remove g h q hF hc hb₁ (by omega) (by omega) ?_ ?_ ha ?_ ?_ hw
  · rw [hb];assumption
  · rw [hu];assumption
  · rw [hb,hu];assumption
  omega

structure Opening (b u p n : ℕ) : Prop where
  afford : Affordable b u p n
  low : rankCost b u n ≤ 1715
  brings : TwinPlan b u p 244 102
  defends : Defends b u p

theorem Opening.exclude (src : Source ρ f R E)
    (τ : Swell.Trace ρ f d S) (nc : ∀ (G : Form k), Rich f jets R G 166000000000000000 →
      G.totalDegree=3 → ix G=9 → False)
    (rel : Released f jets R) (rank : Ranked f jets R H)
    (h : Rich f jets R H p) (hn : (hits f jets H).card ≤ n)
    (ho : Opening H.totalDegree (ix H) p n) : False := by
  obtain ⟨g⟩ := src.table
  have hh := defend src τ nc h (hn.trans ho.afford.2.2.1) ho.defends
  obtain ⟨F,hF,hA,hU⟩ := ho.brings.seed src h src.fits
  have hr : Rich f jets (H*F) H p :=
    ⟨⟨h.prime,dvd_mul_right ..,h.positive⟩,h.full,h.large⟩
  have ok := small_of g src.seed rank ((rankCost_mono hn).trans ho.low) rel hh (H*F)
  have he := right_ne_zero_of_mul hF.ne
  refine stop g hF ok hr hn ?_ ?_ ho.afford
  · rw [totalDegree_mul_of_isDomain h.prime.ne_zero he];omega
  rw [index_mul h.prime.ne_zero he];omega

end Pine71.Credits
end
end PartP16CreditOpening
