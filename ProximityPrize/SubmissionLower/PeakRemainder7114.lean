import ProximityPrize.SubmissionLower.PeakLow7114
import ProximityPrize.SubmissionLower.PeakExtended7114
import ProximityPrize.SubmissionLower.PeakVariableHalt7114
import ProximityPrize.SubmissionLower.PeakVariableSeven18
import ProximityPrize.SubmissionLower.PeakLimited6x13
import ProximityPrize.SubmissionLower.QuickOrdinary
import ProximityPrize.SubmissionLower.RowNodes
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK


open Aster71.Swell Aster71.Bevel

/-- Heights up to this bound are excluded by a separate interpolation
calculation for the given total degree and index. -/
def cutoff (_b _u : ℕ) : ℕ := 620

def Pending (b u h : ℕ) : Prop :=
  620 < h ∧ cutoff b u < h ∧
    ((u = 5 ∧ b = 15) ∨ (u = 6 ∧ 2 ≤ b ∧ b ≤ 17) ∨ (u = 7 ∧ 9 ≤ b ∧ b ≤ 17))

def Discharged (b u h : ℕ) : Prop :=
  AtHeight b u h ∨ ∃ U, 0 < U ∧ U ≤ 1007 ∧ h ≤ U ∧ LocalAt U b u h

theorem isolate {b u h : ℕ} (hm : h ≤ 1007) (hc : Outstanding b u) :
    Discharged b u h ∨ Pending b u h := by
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩
  · by_cases hh : h ≤ 620
    · exact Or.inl (.inl (short_5_15.apply (by decide) hh))
    · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
  · interval_cases b
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_6_2.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_6_3.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_6_4.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_6_5.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_6_6.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_6_7.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_6_8.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_6_9.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_6_10.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_6_11.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_6_12.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_6_13.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_6_14.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_6_15.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_6_16.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_6_17.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
  · interval_cases b
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_7_9.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_7_10.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_7_11.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_7_12.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_7_13.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_7_14.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_7_15.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inr ⟨620,by decide,by decide,hh,short_7_16.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 620
      · exact Or.inl (.inl (short_7_17.apply (by decide) hh))
      · exact Or.inr ⟨by omega, by change 620 < h; omega, by decide +kernel⟩
    · exact Or.inl (.inl (fun L g hd hL hg => plan_flex_7_18 h L g hm hd hL hg))

def Remaining : Prop :=
  ∀ {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK} {R H : Form baseK},
    Swell.Trace embedK f D S → Inlet embedK f R extK → PrimeCase f (sitesK f) R H →
      Pending H.totalDegree (Raw.index H) D.natDegree → False

theorem pending_of_trace {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK}
    {R H : Form baseK} (τ : Swell.Trace embedK f D S) (g : Inlet embedK f R extK)
    (hh : PrimeCase f (sitesK f) R H) :
    Pending H.totalDegree (Raw.index H) D.natDegree := by
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  have hu := (Swell.bounds hh.band).2.2.2.1
  rcases ordinary_split hh.band with hp | hp
  · exact (τ.haltAtHeight g hh hu (fun L g hd hL hg => hp _ L g τ.short hd hL hg)).elim
  rcases isolate τ.short hp with hr | hr
  · rcases hr with hr | ⟨U,hU,hlim,ht,hp⟩
    · exact (τ.haltAtHeight g hh hu hr).elim
    let _ : NeZero U := ⟨hU.ne'⟩
    exact (τ.haltLocal hlim ht g hh hu hp).elim
  exact hr

theorem finish (close : Remaining) : PrimeExclusion := by
  intro f D S R H τ g hh
  exact close τ g hh (pending_of_trace τ g hh)

theorem short_closed : PrimeBelow 620 := by
  intro f D S R H hd τ g hh
  exact (pending_of_trace τ g hh).1.not_ge hd

end Peak7114Low
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
/- Finish the short-height certificates before opening the two region
branches, limiting the number of simultaneous interpolation checks. -/
noncomputable section
namespace Aster71.Swell
open Finset Banner Bevel
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z Q : ℕ} {xs : List Node}

/-- The sample bound needs the actual width of the selected form only. -/
structure RegionCard (b u Q a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q,start u≤q → q≤Q → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),increment a w b u q t*r t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (r t)

theorem regionCard (h : pageMix b u a w l e i x xs=true)
    (hQ : Q ≤ u) (hs : ∀ q,start u≤q → q≤Q → rowSeries (count a w b u q) w u q 0 i x xs ≤ c) :
    RegionCard b u Q a w l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,fun q hq hk => ⟨bdr u q i x xs,?_,fun t ht => bdr_mix ha.positive (hk.trans hQ) ht hc⟩⟩
  have hp : 0<q := by unfold start at hq;split at hq <;> omega
  have hv := hs q hq hk
  rw [rowSeries_eq _ hp (Nat.zero_le _),←range_eq_Ico] at hv
  rw [total_eq ha.large ha.residual,total,Contact.loop_eq]
  exact hv

theorem plainRegion (hp : pageMix b u a w l e i x xs=true) (hb : b ≤ a) (hu : u ≤ w)
    (hs : 2 ≤ start u) (hd : u ≤ 3*b)
    (hQ : Q ≤ u) (hc : ∀ q, start u ≤ q → q ≤ Q → quickCheck a w b u q i x c xs=true) :
    RegionCard b u Q a w l e c := by
  have hp' := hp
  simp only [pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
  obtain ⟨⟨_,_,_,_,_,ha,ht⟩,_⟩ := hp'
  refine regionCard hp hQ ?_
  intro q hq hk
  refine quickBound ha ht hb hu (by omega) (hk.trans hQ) ?_ (hc q hq hk)
  rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
  · exact ⟨0,q/3,by omega⟩
  · exact ⟨2,q/3-1,by omega⟩
  exact ⟨1,q/3,by omega⟩

/-- Cover the half-open altitude interval from i through j - 1, for widths at most Q. -/
def RegionPlan (b u Q i j : ℕ) :=
  ∃ a w l d c, RegionCard b u Q a w l d c ∧
    Bevel.Coverage b u a w w w u u l d c i j 0 u

end Aster71.Swell
end
noncomputable section
namespace Aster71.Swell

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

theorem Trace.haltRegion {Q : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : RegionPlan H.totalDegree (Raw.index H) Q i j)
    (hw : Banner.width (toE H) ≤ Q)
    (hi : i ≤ altitude (131071+D.natDegree) H)
    (hj : altitude (131071+D.natDegree) H < j) : False := by
  let d := 131071+D.natDegree
  have ⟨hlo,hhi⟩ := slope_range H
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ :=
    hfund D.natDegree (altitude d H) (topSlope H-H.totalDegree) τ.short
      (altitude_degree d hh.prime.ne_zero) hi hj (Nat.zero_le _) (by omega)
  rw [Nat.add_sub_of_le hlo] at hS hS'
  obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh hu) hw
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := g.table
  exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)

end Aster71.Swell
end
end
section
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_regionupper5_15 : List Node := unpackNodes 51 0 8 18 64 1 9160887 0x2c87cccaf92732b3a5cc44650cd96f866a73df320e80992098802844acc9dca7307c9b007b376665b37cc58b5d98e987338f3ab322cd7cc8708b320ac6cc33068cd2ca966798533176f59916f1001beb1cc6a7ef3052a700507ce657e8dcc36ab1988d2b33541fb313884cc1d8a0cc7230331b8b8cc6a24331983ccc61f33317734cc59a133155a8cc512e33133a4cc489d3311128cc3ff1330ee48cc372c330cb04cc2e50330a770cc19f63300000cc00003300000cc00003300000cc00003300000ccc6e633316ecccc2a232 (unpackNodes 50 37776 10 20 40 9690 13356675 0x21cd9e3386bb28ca19e1a328631b8ca179ae32859718ca150923284e828ca1220232842168ca0ecf632833e98ca0b04232823a38ca06a6232810dd8ca027da337fb0b8c9fbb3e327e1928c9f4cda327c39e8c9eca96327a0278c9e2fda32775de8c9d76ae327431a8c9c979a32705bd8c9b8916326bb1a8c8c1b2901261e133400000001c61326c94420cd1248319c23ff034 ([]))
private theorem card_regionupper5_15 : RegionCard 15 5 5 153000 73448 1192527 2398 6509124139470682078697 := by
  have hp : pageMix 15 5 153000 73448 1192527 2398 0 9160395 ns_regionupper5_15=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper5_15_5_0 : Coverage 15 5 153000 73448 73448 73448 5 5 1192527 2398 6509124139470682078697 2104000 3018852 0 5 :=
  agree (xs:=[⟨149208,2993,2142282,17258943741027544723,0⟩,⟨149833,2993,2179470,17437001681584766813,0⟩,⟨151275,3022,2243221,17750647803193583975,0⟩,⟨152356,3022,2306971,18063121787917838187,0⟩,⟨152931,2908,2434472,18672169422206999822,0⟩,⟨155874,2943,2583223,19420194259297699036,0⟩,⟨155800,2846,2668224,19816409881705049533,0⟩,⟨157157,2846,2753224,20238644989859980611,0⟩,⟨158339,2754,2923225,21057263999469104409,0⟩,⟨158423,2673,3018851,21509993979754726149,0⟩]) (by decide +kernel)
private theorem cvregionupper5_15_5_10 : Coverage 15 5 153000 73448 73448 73448 5 5 1192527 2398 6509124139470682078697 3018852 3566481 0 5 :=
  agree (xs:=[⟨159857,2673,3114476,21984243522874417749,0⟩,⟨161296,2597,3305727,22911668804273659861,0⟩,⟨160486,2413,3501442,23825720805328350848,0⟩,⟨161610,2425,3566480,24148043005812160266,0⟩]) (by decide +kernel)
theorem region_upper_5_15 : RegionPlan 15 5 5 2104000 3566481 :=
  ⟨_,_,_,_,_,card_regionupper5_15,(cvregionupper5_15_5_0.join cvregionupper5_15_5_10)⟩
private def ns_regionupper6_2 : List Node := unpackNodes 1 0 9 19 64 1 8786155 0x71800df649f8de21df8587aac9844cb2edb52ff8ae569932bd9c65d811bf8d63fdf82a9e664a9aa193d2281f87d0012e53430cacd597f8caa31f8c7b01f8c47abf84da12c973bb72fbd2a3f8945af9324a6a64b477bf8af831f82277e6487f6d94a42f1f85f7432e3e49ac996b93f88f173f837390ca35946c9342acc932b60c93135ac92fa9ac92e120c92c6ecc92abf8c92904ec9273e4c9256c8c9238f2c921a6ac91fb38c91dd9cca1baacc91998ec9177d8c915596c9132d2c910f90c90a562c900000c900000c900000c900000c900000c93173cc9309d0c8 (unpackNodes 100 92832 11 21 41 18692 20739484 0x89c2945989a2f45889c2445989a28c5889c1d45989a2245889c1545989a19c5889c0cc5989a1045889c0245988d4dc588727c45986e4845886dc0c59869274588682d459863174588618d45985bd94588599a4598531bc5884ff34598486f45884232c5883d1e4598336bc5882c82c59820b4458817494598088f4587fba0c5939c029fa2e21f996000000002279c1312d95119516b3c8cb0b4ec8662d15d195 ([]))
private theorem card_regionupper6_2 : RegionCard 2 6 6 153000 60624 496520 2014 5221165525519618767471 := by
  have hp : pageMix 2 6 153000 60624 496520 2014 0 8785663 ns_regionupper6_2=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_2_6_0 : Coverage 2 6 153000 60624 60624 60624 6 6 496520 2014 5221165525519618767471 1391000 1426593 0 6 :=
  agree (xs:=[⟨128801,2014,1399243,10283846685859990561,0⟩,⟨128956,2014,1412918,10312759906481379378,0⟩,⟨129110,2014,1426592,10341522840260359240,0⟩]) (by decide +kernel)
theorem region_upper_6_2 : RegionPlan 2 6 6 1391000 1426593 :=
  ⟨_,_,_,_,_,card_regionupper6_2,cvregionupper6_2_6_0⟩
private def ns_regionupper6_3 : List Node := unpackNodes 1 0 10 19 64 1 7419052 0x79efb84fcbb7c26c10e0d3916269ff867d84efe1ab50603046aee54109f676684cbc1d0d378bcda9e9bb109c5a4e4f974399abcbd3a13e34cd09003680038548c27bd5861357efa69c1e814ff621042754d35a82a85635687a784f3224c26505d8699f6e4d4e110384dc60b27c94fd4d4b52cf09d6c7484d0ca29a8837a8d44041e6a1f5b2350f4671a8764b0d339ae66a1bee5350d7e19a868028d431f706a17d0b34cb6ae9a856cf8d42910c6a1353635090a99a842ea4d31eff26a0e27535066391a82d7e0d413e246a0873334c38211a816150d40804c6a0056335000001a866398d2 (unpackNodes 105 100221 11 21 42 19155 20641017 0x90db9c9590bc149490bc0c9490bbec9490bbdc9490bbc49490bbac9490bb94948ffee4948f3474948f208c948f0b24948ef3f4948edaf4948ebfd4948ea254948e8244948e5f44948e38f4948e0eec948de0ac948dadac948d752c948d3674948cf074948ca224948c4a1c948be6bc948b75f4948af554948a61dc9489b7a4943e84a21631f591ac00000000257439423185e1ab1898e8d50c83d06d312821ab30d699aa ([]))
private theorem card_regionupper6_3 : RegionCard 3 6 6 153000 63851 729035 2280 6040917266241389349554 := by
  have hp : pageMix 3 6 153000 63851 729035 2280 0 7418560 ns_regionupper6_3=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_3_6_0 : Coverage 3 6 153000 63851 63851 63851 6 6 729035 2280 6040917266241389349554 1570000 1604917 0 6 :=
  agree (xs:=[⟨133199,2280,1574418,11965059575743459873,0⟩,⟨133346,2280,1585889,11996237239102109980,0⟩,⟨133589,2280,1604916,12047852448026846593,0⟩]) (by decide +kernel)
theorem region_upper_6_3 : RegionPlan 3 6 6 1570000 1604917 :=
  ⟨_,_,_,_,_,card_regionupper6_3,cvregionupper6_3_6_0⟩
private def ns_regionupper6_4 : List Node := unpackNodes 109 0 9 19 64 1 6284835 0xffe1bb4ffb3fb5ff005b5659ae6d982bedafd6b7b5c9b994732cca01fb16db4fa7cdb531dea00c774148f7983b493e4eda62c0a6ef51a1b5f2f35b4f1819b5ef67db55ef286d8daf6daea743b5b921d472e64401e3d09b4e085fb52c56200affd348d72d7b47ef32db533846dcc035b5c4a27b44cd346e4b1fe6d49b466d488906e469f66d44f5a6d433526d41a8c6e3f69e6d3d5fa6d3b3ac6d393c86e369c86d342486d318fe6d2f13e6e2c0ce6d292206d264606e22f506d1fb886d1c6306d191146e156fa6d11da06d0e3386d05b086e000006d000006d34a7e6c (unpackNodes 109 105770 11 21 40 20735 21786828 0x941d8cb1941d84b193fe04b0941d64b1941d54b193fdccb0941d34b1941d1cb193fd8cb0941cf4b1941cd4b193fd44b0941c9cb193fd04b0941c5cb1941c34b193fc8cb0941bdcb1927bacb1921b7cb09219bcb191f574b191ae3cb091a084b1914f9cb0913694b190f784b1909164b0905f14b190024cb18f790cb08f1c24b140e4d22233d499b50000000026ce6148337a71b419a928da0ce4f86e ([]))
private theorem card_regionupper6_4 : RegionCard 4 6 6 153000 65482 516137 1801 6596626227777315615435 := by
  have hp : pageMix 4 6 153000 65482 516137 1801 0 6284343 ns_regionupper6_4=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_4_6_0 : Coverage 4 6 153000 65482 65482 65482 6 6 516137 1801 6596626227777315615435 1650000 1696613 0 6 :=
  agree (xs:=[⟨139577,2842,1653983,12869126257941365661,0⟩,⟨139641,2842,1657966,12883501021592858853,0⟩,⟨139721,2843,1662374,12899455978395355748,0⟩,⟨139791,2843,1666781,12915317043663996179,0⟩,⟨139883,2845,1671334,12931840964532252998,0⟩,⟨139956,2845,1675887,12948331608742780101,0⟩,⟨140055,2847,1680924,12966512806309409072,0⟩,⟨140136,2847,1685961,12984803254653556141,0⟩,⟨140240,2849,1691287,13004155607975059586,0⟩,⟨140325,2849,1696612,13023373875844295351,0⟩]) (by decide +kernel)
private theorem cvregionupper6_4_6_10 : Coverage 4 6 153000 65482 65482 65482 6 6 516137 1801 6596626227777315615435 1696613 1783241 0 6 :=
  agree (xs:=[⟨140432,2851,1702033,13043424899058197270,0⟩,⟨140518,2851,1707453,13062907718477210971,0⟩,⟨140623,2853,1712789,13082517531354174408,0⟩,⟨140709,2853,1718124,13102034354918815423,0⟩,⟨140818,2855,1723729,13122564430180876548,0⟩,⟨140908,2855,1729333,13143044349606450096,0⟩,⟨141016,2857,1734818,13163342144859104058,0⟩,⟨141104,2857,1740303,13183419551470883180,0⟩,⟨130654,1801,1753752,13208680409253693610,0⟩,⟨130952,1801,1783240,13277215784769376706,0⟩]) (by decide +kernel)
theorem region_upper_6_4 : RegionPlan 4 6 6 1650000 1783241 :=
  ⟨_,_,_,_,_,card_regionupper6_4,(cvregionupper6_4_6_0.join cvregionupper6_4_6_10)⟩
private def ns_regionupper6_5 : List Node := unpackNodes 1 0 10 19 64 1 9443542 0x781a287bbb6443cbd394d78ec76a375e9b87aeb67b605e9446de85370f732ef878b6490d76d5b9b2e1f610f4309051165a51b3b99561ed97930e803300035ac9c3da67c21e530086bbe3d051b2d8143d3df99b027e9636e101b87af2b643c490486a92582d9d83f6879996fa8886678d9a201d0f4cc21874ed211b273134d8380546c1b3a7360d3609b0665e0d831b2a6c97da7360b7979b058154d82a22a6c1417336099679b2483ecd8220746c0ff1f36076d69b036f9cd8195686c8b75936052589b02471cd80b2a66c0000036000001b200000d8000006c00000360d45b1b068690d7 (unpackNodes 108 100260 11 21 42 19547 21794650 0x940804ac93e854ab93e804ab93e7b4ab93e76cab93e70cab940624ac93e644ab93e5d4ab93e564ab93e4e4ab93e454ab940334ac93e31cab93e264ab93e19cab93e0ccab93dfe4ab90c8dcac8fba9cab8f7314ab8f2454ab8ecd4cab8e6cd4ab8e017cab8da7dcac8d034cab8c6c34ab8bc164ab8aff74ab8a2214ab894164ac3e16ca20316dd1b30000000024f6794730f589b3184460d90c31d06e306c99b3300491b2 ([]))
private theorem card_regionupper6_5 : RegionCard 5 6 6 153000 65158 1047912 1811 7162771949734267720461 := by
  have hp : pageMix 5 6 153000 65158 1047912 1811 0 9443050 ns_regionupper6_5=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_5_6_0 : Coverage 5 6 153000 65158 65158 65158 6 6 1047912 1811 7162771949734267720461 1750000 1821151 0 6 :=
  agree (xs:=[⟨139996,2723,1755780,13108408849681547445,0⟩,⟨140103,2725,1761410,13128263746241766761,0⟩,⟨140189,2725,1767040,13147903018680972884,0⟩,⟨140314,2727,1773883,13171898143146633150,0⟩,⟨140418,2727,1780725,13195686009004996553,0⟩,⟨140568,2730,1788500,13223149825862150938,0⟩,⟨140687,2730,1796275,13250411561760731308,0⟩,⟨140837,2733,1804028,13277926396814676353,0⟩,⟨140956,2733,1811781,13305235690700236010,0⟩,⟨141131,2736,1821150,13338543599391966492,0⟩]) (by decide +kernel)
private theorem cvregionupper6_5_6_10 : Coverage 5 6 153000 65158 65158 65158 6 6 1047912 1811 7162771949734267720461 1821151 1931250 0 6 :=
  agree (xs:=[⟨141275,2736,1830518,13371675207563726601,0⟩,⟨141475,2740,1840765,13408488561997938770,0⟩,⟨141632,2740,1851011,13444671220896423900,0⟩,⟨141824,2743,1861386,13482048674259346378,0⟩,⟨141983,2743,1871760,13518930037699997159,0⟩,⟨142200,2747,1883000,13559709162717663156,0⟩,⟨142373,2747,1894239,13599961725446245960,0⟩,⟨142579,2751,1904776,13638249062449087466,0⟩,⟨142741,2751,1915312,13676023434824297629,0⟩,⟨132580,1813,1931249,13712943543062346537,0⟩]) (by decide +kernel)
private theorem cvregionupper6_5_6_20 : Coverage 5 6 153000 65158 65158 65158 6 6 1047912 1811 7162771949734267720461 1931250 1961565 0 6 :=
  agree (xs:=[⟨132866,1811,1961564,13785491669144641477,0⟩]) (by decide +kernel)
theorem region_upper_6_5 : RegionPlan 5 6 6 1750000 1961565 :=
  ⟨_,_,_,_,_,card_regionupper6_5,(cvregionupper6_5_6_0.join (cvregionupper6_5_6_10.join cvregionupper6_5_6_20))⟩
private def ns_regionupper6_6 : List Node := unpackNodes 1 0 10 19 64 1 8865402 0x7a80589187431b724a0949f2b5312e05086d8c22d0dddf08625edb9312977181b2f393b71d2806248b1e8a4ae22436f939444bc389a2400688006f9b18976fe0c4aad3c8da81cd6a56a43f8969a62b6c529646dcb96712e33848949c1a8db33821b7ba8ed12b62f15211d671b95869a25a3ad5121f8e836cf6799b678244db3a77e6d9c67b36cdc629b66aa68db337f26d98ce236cbea99b65b534db2b68e6d0018c000a5f09b64e9f4db24eb26d1167836c81e41b63c2c4db1ba6c6d8c95d36c5a961b6282a8db0d38a6d8000036c00001b600000db000006d8000036cd7961b6696c8d9 (unpackNodes 1 921 11 21 43 19794 21780921 0xa220f527a220c527a2208527a200cd26a2200527a21fb527a1fff526a21f1527a21ebd27a1fee526a21df527a21d7d27a21d0527a1fd0526a21bed27a21b4527a1fb2526a219d527a218fd27a09b65269e39dd279df48d279da7dd279d344d269cf425279c8a55279bf54d269b8dd5279af65d279a2c2d269985252798a29d274be322933f02d2250c7d006d3234e1b73e96fa252548e14818f5c8dc3e1bd2253dbaca2400000000 ([]))
private theorem card_regionupper6_6 : RegionCard 6 6 6 153000 65985 952101 1748 7608843401195429426516 := by
  have hp : pageMix 6 6 153000 65985 952101 1748 0 8864910 ns_regionupper6_6=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_6_6_0 : Coverage 6 6 153000 65985 65985 65985 6 6 952101 1748 7608843401195429426516 1770000 1838916 0 6 :=
  agree (xs:=[⟨140559,2748,1775949,13518188885908366192,0⟩,⟨140631,2748,1780597,13535077618278241630,0⟩,⟨140744,2750,1786574,13556905657394578574,0⟩,⟨140836,2750,1792551,13578545470997021157,0⟩,⟨140969,2753,1799192,13602723154632471622,0⟩,⟨141072,2753,1805833,13626950921914240490,0⟩,⟨141214,2755,1813665,13655671730642178934,0⟩,⟨141335,2755,1821497,13684279695047885659,0⟩,⟨141501,2758,1830206,13716258100961233249,0⟩,⟨141636,2758,1838915,13748271323269912314,0⟩]) (by decide +kernel)
private theorem cvregionupper6_6_6_10 : Coverage 6 6 153000 65985 65985 65985 6 6 952101 1748 7608843401195429426516 1838916 1939607 0 6 :=
  agree (xs:=[⟨141824,2762,1848325,13783105589532393454,0⟩,⟨141970,2762,1857734,13817659325942832797,0⟩,⟨142156,2765,1867658,13854592554266930142,0⟩,⟨142310,2765,1877582,13891276350847243732,0⟩,⟨142512,2769,1887833,13929559927687979370,0⟩,⟨142671,2769,1898084,13967464547980862511,0⟩,⟨142877,2773,1908480,14006838870904985308,0⟩,⟨143038,2773,1918875,14045274697563535652,0⟩,⟨141936,2659,1929241,14081953741122602785,0⟩,⟨142091,2659,1939606,14119397731333129283,0⟩]) (by decide +kernel)
private theorem cvregionupper6_6_6_20 : Coverage 6 6 153000 65985 65985 65985 6 6 952101 1748 7608843401195429426516 1939607 2105934 0 6 :=
  agree (xs:=[⟨142322,2663,1952132,14164627035441658188,0⟩,⟨142509,2663,1964657,14209916202207692480,0⟩,⟨142771,2668,1978356,14260118655261838893,0⟩,⟨142976,2668,1992055,14309907754448448052,0⟩,⟨143287,2674,2008238,14369504945505452990,0⟩,⟨143530,2674,2024420,14428727637596867013,0⟩,⟨143844,2680,2040675,14489245804316420728,0⟩,⟨144088,2680,2056929,14548945811934622029,0⟩,⟨144629,2686,2088084,14665342187255327385,0⟩,⟨133608,1751,2105933,14714842806240610349,0⟩]) (by decide +kernel)
private theorem cvregionupper6_6_6_30 : Coverage 6 6 153000 65985 65985 65985 6 6 952101 1748 7608843401195429426516 2105934 2139889 0 6 :=
  agree (xs:=[⟨133905,1748,2139888,14797824722654110766,0⟩]) (by decide +kernel)
theorem region_upper_6_6 : RegionPlan 6 6 6 1770000 2139889 :=
  ⟨_,_,_,_,_,card_regionupper6_6,((cvregionupper6_6_6_0.join cvregionupper6_6_6_10).join (cvregionupper6_6_6_20.join cvregionupper6_6_6_30))⟩
private def ns_regionupper6_7 : List Node := unpackNodes 1 0 10 19 64 1 7345901 0x7f87a8a3f89d450c9af4db98552a67dd4a89f22c4372648f06ef9b99147c2f38a0c4ee0db8b519baf54731448fd052986231bbe325a28ef0331380372003b463451d42ae275cef26e455ac52f91dac51682a9b92cd8a376e7f28a36266c505508c6da92c0dd671858a1e20da949f06cddc11cb145c83889d201a9ba8c7dcdc44b9e6e2191937105e79b87f7b0dc3deda6e1e26f374e8399b870010dc35dd26e19d20370c5541b85de04dc2c7526e1509e3749cee1b849018dc21b166e0f6763706f659b831a5cdc15d386e894993703d829b818458dc07ce06e0000037000001b86a920db (unpackNodes 110 105494 11 21 42 19904 21321428 0x963c7cc1963c64c1963c4cc1963c34c1963c14c1963c04c1963bdcc1963bc4c1963b9cc1963b7cc1963b4cc1963b2cc1963af4c1963ac4c1963a8cc19545a4c19422b4c194018cc193dd4cc193b57cc19389b4c1935964c19323d4c192e854c192a5fcc1925bacc1920814c191a9a4c1913e6cc190c40cc190379cc18f9554c141247a2a33f2e1bb0000000026ec694d33a4b1bb19a948dd0cef6070334ae1bb32fb59ba ([]))
private theorem card_regionupper6_7 : RegionCard 7 6 6 153000 66349 913390 1974 7797796169014780248309 := by
  have hp : pageMix 7 6 153000 66349 913390 1974 0 7345409 ns_regionupper6_7=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_7_6_0 : Coverage 7 6 153000 66349 66349 66349 6 6 913390 1974 7797796169014780248309 1810000 1876902 0 6 :=
  agree (xs:=[⟨141284,2761,1814230,13811558200482501360,0⟩,⟨141350,2761,1818461,13827421171738134261,0⟩,⟨141474,2764,1824438,13849723737354545140,0⟩,⟨141567,2764,1830415,13871928469588965523,0⟩,⟨141701,2766,1837720,13899168204975052893,0⟩,⟨141814,2766,1845025,13926254374876489961,0⟩,⟨141970,2769,1852994,13956351068979661220,0⟩,⟨142094,2769,1860963,13986088411583103369,0⟩,⟨142250,2772,1868932,14016274073255568673,0⟩,⟨142374,2772,1876901,14046036816948754225,0⟩]) (by decide +kernel)
private theorem cvregionupper6_7_6_10 : Coverage 7 6 153000 66349 66349 66349 6 6 913390 1974 7797796169014780248309 1876902 1967217 0 6 :=
  agree (xs:=[⟨142530,2775,1884870,14076307325814159720,0⟩,⟨142654,2775,1892839,14106124570307660522,0⟩,⟨142800,2777,1900808,14136450334423989048,0⟩,⟨142924,2777,1908777,14166495372127052937,0⟩,⟨143082,2780,1916746,14197185059788174599,0⟩,⟨143206,2780,1924715,14227257445955796015,0⟩,⟨142084,2666,1934012,14259513444969980191,0⟩,⟨142223,2666,1943309,14293513423084197297,0⟩,⟨142447,2670,1955263,14337592994443111662,0⟩,⟨142626,2670,1967216,14381484381381187725,0⟩]) (by decide +kernel)
private theorem cvregionupper6_7_6_20 : Coverage 7 6 153000 66349 66349 66349 6 6 913390 1974 7797796169014780248309 1967217 2121359 0 6 :=
  agree (xs:=[⟨142882,2675,1980498,14430837399697458777,0⟩,⟨143081,2675,1993779,14479769077271435525,0⟩,⟨143367,2680,2008993,14536655832566279723,0⟩,⟨143596,2680,2024207,14593161541304642581,0⟩,⟨143908,2686,2040293,14653921642347949035,0⟩,⟨144150,2686,2056378,14713820094237136483,0⟩,⟨144468,2692,2072751,14776289997725938925,0⟩,⟨144716,2692,2089124,14837907395720619127,0⟩,⟨143691,2587,2105241,14897086510055586914,0⟩,⟨143925,2587,2121358,14956109091703469863,0⟩]) (by decide +kernel)
private theorem cvregionupper6_7_6_30 : Coverage 7 6 153000 66349 66349 66349 6 6 913390 1974 7797796169014780248309 2121359 2318213 0 6 :=
  agree (xs:=[⟨144277,2592,2141364,15029893867527981472,0⟩,⟨144568,2592,2161370,15103571655696283785,0⟩,⟨144977,2599,2183444,15186028668113908943,0⟩,⟨145298,2599,2205518,15267774094623041981,0⟩,⟨146018,2607,2247827,15426924111095992407,0⟩,⟨146768,2615,2291899,15594523627663719079,0⟩,⟨138651,1974,2318212,15650720897016121153,0⟩]) (by decide +kernel)
theorem region_upper_6_7 : RegionPlan 7 6 6 1810000 2318213 :=
  ⟨_,_,_,_,_,card_regionupper6_7,((cvregionupper6_7_6_0.join cvregionupper6_7_6_10).join (cvregionupper6_7_6_20.join cvregionupper6_7_6_30))⟩
private def ns_regionupper6_8 : List Node := unpackNodes 1 0 10 19 64 1 8283512 0x7ecdd8b7f3dec5cc92e8de97320a7fd0838b71b8fb7a647dc70f733916fb0388b8c2980dd865e9bef25b9174820653980121bfdb2222deb14d168035a003a16845bcb88e2e5ac1a6f43a7153b7b5245d5ea0dbe2b7fe37eaff68b745e245c51ee46ea2b4edf6301b8b9ce0929c96f8cdeb7eff1757b6c8b50fb99be843f0de40d926f9f774378f6109be76f8cde39ec46f9be35378d74a9bc680f0df31b386f17e0037cb5359bc56624df28a0c6f1318f3788f689be42400de1ea266f8de8037864bd1be2c900de137326f0852637c369a9bc157f4df07b906f016d537c00001bc6b680dd (unpackNodes 111 105246 11 21 42 20109 21847259 0x97fa34ce97fa04ce97da54cd97f99cce97f954ce97d9a4cd97f8d4ce97d914cd97f83cce97f7e4ce97d80ccd97f724ce97f6b4ce97d6c4cd97f5bcce97d5b4cd97f494ce97f3e4ce97d3b4cd97f254ce97f174ce97d0fccd969d3cce93b43ccd93808cce932454ce929e54cd9247fcce91a544cd912cb4ce907fd4ce8f9ac4cd412a5a3033f579c00000000026ee6151337881bf19ab30e00cdd2871330b79bf32cf09bf ([]))
private theorem card_regionupper6_8 : RegionCard 8 6 6 153000 67031 934830 1600 8456082969280185845431 := by
  have hp : pageMix 8 6 153000 67031 934830 1600 0 8283020 ns_regionupper6_8=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_8_6_0 : Coverage 8 6 153000 67031 67031 67031 6 6 934830 1600 8456082969280185845431 1890000 1960752 0 6 :=
  agree (xs:=[⟨142882,2791,1896334,14417168679009039555,0⟩,⟨142976,2791,1902311,14440470309177528579,0⟩,⟨143091,2793,1908288,14463668541351644092,0⟩,⟨143185,2793,1914265,14487031669877984116,0⟩,⟨142109,2687,1920242,14509463976185733704,0⟩,⟨142199,2687,1926219,14531911260698838286,0⟩,⟨142242,2680,1934188,14561864235059834941,0⟩,⟨142361,2680,1942157,14591593807776208003,0⟩,⟨142535,2683,1951454,14626853313603402106,0⟩,⟨142675,2683,1960751,14661898846286027291,0⟩]) (by decide +kernel)
private theorem cvregionupper6_8_6_10 : Coverage 8 6 153000 67031 67031 67031 6 6 934830 1600 8456082969280185845431 1960752 2104193 0 6 :=
  agree (xs:=[⟨142900,2687,1972705,14707260884392743168,0⟩,⟨143080,2687,1984658,14752464396190836884,0⟩,⟨143338,2692,1997940,14803444862213205554,0⟩,⟨143538,2692,2011221,14853777307101102829,0⟩,⟨143817,2697,2025831,14910235444593882985,0⟩,⟨144038,2697,2040440,14966100514153653239,0⟩,⟨144350,2703,2056378,15028230580057151902,0⟩,⟨144592,2703,2072316,15089564056925311324,0⟩,⟨144893,2708,2088254,15151947592363175297,0⟩,⟨145135,2708,2104192,15213707438255264566,0⟩]) (by decide +kernel)
private theorem cvregionupper6_8_6_20 : Coverage 8 6 153000 67031 67031 67031 6 6 934830 1600 8456082969280185845431 2104193 2407004 0 6 :=
  agree (xs:=[⟨144116,2601,2122786,15281998077912522954,0⟩,⟨144387,2601,2141380,15351965155055025610,0⟩,⟨144796,2609,2162631,15432938851231045882,0⟩,⟨145107,2609,2183881,15513567218494749946,0⟩,⟨145853,2617,2227868,15682632368604925177,0⟩,⟨146636,2625,2274069,15862283187108123349,0⟩,⟨145666,2524,2298417,15953352670831097158,0⟩,⟨146010,2524,2322764,16044894420752851985,0⟩,⟨146916,2534,2377111,16252205731776113487,0⟩,⟨147492,2545,2407003,16368241491794054194,0⟩]) (by decide +kernel)
private theorem cvregionupper6_8_6_30 : Coverage 8 6 153000 67031 67031 67031 6 6 934830 1600 8456082969280185845431 2407004 2496537 0 6 :=
  agree (xs:=[⟨147919,2545,2436894,16483187087118150108,0⟩,⟨148345,2545,2466715,16599556409208604704,0⟩,⟨148770,2545,2496536,16715961834102484537,0⟩]) (by decide +kernel)
theorem region_upper_6_8 : RegionPlan 8 6 6 1890000 2496537 :=
  ⟨_,_,_,_,_,card_regionupper6_8,((cvregionupper6_8_6_0.join cvregionupper6_8_6_10).join (cvregionupper6_8_6_20.join cvregionupper6_8_6_30))⟩
private def ns_regionupper6_9 : List Node := unpackNodes 113 871 9 20 64 1 8852591 0x403a9f1e007f790fe989c732cad39a5ef5391f7d138ec8a0f5618e5200be318f1deee4b903093e00620c3ab3cdcaf21214e9c85fade72775b3e43ae66f1dd222390e56e9c72d6ee39a1c02b91bc0578eaeb3156157fb00b5422f1da06ef9028b480150805aab10b0720e4315c84a594725ac2de42b30871c85108e640b2c721fb0b398f5c61c877760e43a356731c0e2390d9ca1cc687a8e43236272182a4398b7d31c857da8e62972472138d2390936e1cc44738e41fd7a730e8f839069fb9c82fd80e615170720933e3983e121c8195f4e409dd2730376d39010269cc00000e43636671 (unpackNodes 113 106518 11 21 40 21603 23452623 0x9ac6ace49aa70ce39ac65ce49aa6b4e39ac5fce49aa654e39aa61ce39ac554e49aa5a4e39ac4d4e49aa514e39ac434e49aa46ce39aa40ce399a30ce497e04ce397d4ece49787dce3975564e3973cd4e496e134e396bccce49653e4e396201ce495a5bce3953f34e394ea6ce4944a2ce393d544e4930fb4e3926df4e491738ce341dc2a393496b9c8000000002745a156342d59c819f390e40ce1b072 ([]))
private theorem card_regionupper6_9 : RegionCard 9 6 6 153000 68221 935531 2093 9278670916220413470490 := by
  have hp : pageMix 9 6 153000 68221 935531 2093 0 8852099 ns_regionupper6_9=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_9_6_0 : Coverage 9 6 153000 68221 68221 68221 6 6 935531 2093 9278670916220413470490 1950000 2062372 0 6 :=
  agree (xs:=[⟨142922,2710,1957044,15184904578143828721,0⟩,⟨143029,2710,1964088,15212679717866018635,0⟩,⟨143215,2714,1973385,15249560507786904521,0⟩,⟨143357,2714,1982682,15286485855875899899,0⟩,⟨143585,2718,1994636,15334390195782205999,0⟩,⟨143767,2718,2006589,15381837427343827891,0⟩,⟨144028,2723,2019871,15435617518785650849,0⟩,⟨144230,2723,2033152,15488431550364117039,0⟩,⟨144512,2728,2047762,15547874086585885153,0⟩,⟨144736,2728,2062371,15606643053498765620,0⟩]) (by decide +kernel)
private theorem cvregionupper6_9_6_10 : Coverage 9 6 153000 68221 68221 68221 6 6 935531 2093 9278670916220413470490 2062372 2269564 0 6 :=
  agree (xs:=[⟨145051,2734,2078309,15672046235798537489,0⟩,⟨145296,2734,2094247,15736528512053946131,0⟩,⟨144197,2623,2110185,15798680634664403961,0⟩,⟨144432,2623,2126123,15861485276214326895,0⟩,⟨144843,2631,2147374,15945833049256541414,0⟩,⟨145157,2631,2168624,16030097769260703309,0⟩,⟨145623,2640,2192531,16126394007441191954,0⟩,⟨145977,2640,2216437,16221847295543078746,0⟩,⟨146486,2649,2243000,16330251763490105179,0⟩,⟨146880,2649,2269563,16437246094123157524,0⟩]) (by decide +kernel)
private theorem cvregionupper6_9_6_20 : Coverage 9 6 153000 68221 68221 68221 6 6 935531 2093 9278670916220413470490 2269564 2674861 0 6 :=
  agree (xs:=[⟨145974,2550,2296126,16542110813568372108,0⟩,⟨146354,2550,2322689,16646965703604387148,0⟩,⟨146931,2559,2354565,16774247163826965728,0⟩,⟨147389,2559,2386440,16901396074685625059,0⟩,⟨148463,2571,2449565,17157330497180344785,0⟩,⟨147651,2478,2484791,17296367211145798298,0⟩,⟨148140,2478,2520017,17435546538511525406,0⟩,⟨148869,2491,2558766,17591732908539621907,0⟩,⟨149411,2491,2597514,17747033139112963473,0⟩,⟨150720,2506,2674860,18063443924755531777,0⟩]) (by decide +kernel)
theorem region_upper_6_9 : RegionPlan 9 6 6 1950000 2674861 :=
  ⟨_,_,_,_,_,card_regionupper6_9,(cvregionupper6_9_6_0.join (cvregionupper6_9_6_10.join cvregionupper6_9_6_20))⟩
private def ns_regionupper6_10 : List Node := unpackNodes 1 407 10 19 64 1 8949767 0x32e0138e66a1ab1fb7fe3bca0bee4993621cbec10c79f274e3c30c42386329672fd30547723355566116a72f83248f3b501c76006d800eaae51e7381a8ed6d899c91082557dfe751e57ba3720afb20e7ada1a3cd13531d946ed1c68aecb958ad623c72c66ab25b4c396da8b4795b9de3b432f872a0ab1390fee69c87c1c4e43c532721d23e38c0037000715b8e436c2c721a63c390caf01c861aace52e3e27180000000b0d19c853cece4278aa72128f33908a8c9c840328e41d816720d6e339061129ca2ad54e412a2e7207e8d39033de1c8142d0e4072f0720221739001599c86dd4ce3 (unpackNodes 1 925 11 21 44 20047 22046602 0xa8e4d55ea8e4ad5ea8e47d5ea8e44d5ea8c4a55da8e3e55ea8e3a55ea8e3655ea8c3ad5da8e2dd5ea8e2855ea8e22d5ea8c25d5da8e16d5ea8e0f55ea822155ea5c9fd5da5ba1d5ea586e55ea54ebd5ea4f24d5da4ccfd5ea481b55ea42e1d5ea3b2955da3690d5ea2f4455ea2708d5ea1db5d5ea113955da06f655e9f8fc55e4f699aaf41e9923c0cffd871349939ca417ed23c26eff1551a3708e640e7c23b40a45a3b000000004078b23c ([]))
private theorem card_regionupper6_10 : RegionCard 10 6 6 153000 68738 853740 2042 9823905963301523414965 := by
  have hp : pageMix 10 6 153000 68738 853740 2042 0 8949275 ns_regionupper6_10=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_10_6_0 : Coverage 10 6 153000 68738 68738 68738 6 6 853740 2042 9823905963301523414965 1990000 2094775 0 6 :=
  agree (xs:=[⟨143715,2726,1997229,15586053506851412779,0⟩,⟨143826,2726,2004459,15615474530827694468,0⟩,⟨144003,2729,2013756,15653678688735312422,0⟩,⟨144145,2729,2023053,15691434054234293162,0⟩,⟨144354,2733,2033679,15735264529482695065,0⟩,⟨144517,2733,2044304,15778657525190939160,0⟩,⟨144748,2737,2056258,15828503928660865437,0⟩,⟨144931,2737,2068211,15877418808052731322,0⟩,⟨145195,2742,2081493,15933216863969306288,0⟩,⟨145399,2742,2094774,15987835455231008330,0⟩]) (by decide +kernel)
private theorem cvregionupper6_10_6_10 : Coverage 10 6 153000 68738 68738 68738 6 6 853740 2042 9823905963301523414965 2094775 2426811 0 6 :=
  agree (xs:=[⟨144282,2631,2109384,16046152351003325873,0⟩,⟨144497,2631,2123993,16104559749359556010,0⟩,⟨144845,2637,2142587,16179670754963488690,0⟩,⟨145120,2637,2161181,16254692124432921903,0⟩,⟨145850,2645,2203682,16428090790824849773,0⟩,⟨146676,2654,2251495,16625433380284291663,0⟩,⟨147188,2663,2278058,16736903237628983705,0⟩,⟨147585,2663,2304621,16846927761405595090,0⟩,⟨147093,2562,2363059,17077839395743951348,0⟩,⟨148176,2574,2426810,17340080064303409297,0⟩]) (by decide +kernel)
private theorem cvregionupper6_10_6_20 : Coverage 10 6 153000 68738 68738 68738 6 6 853740 2042 9823905963301523414965 2426811 2853185 0 6 :=
  agree (xs:=[⟨149239,2584,2490561,17606181396344825782,0⟩,⟨148955,2491,2564937,17901647281270162370,0⟩,⟨150330,2507,2646051,18237705758987515952,0⟩,⟨149631,2420,2691397,18418061853651247699,0⟩,⟨150247,2420,2736742,18602083557851307348,0⟩,⟨151692,2436,2824193,18964073586645450391,0⟩,⟨145680,2042,2853184,19053391710730361184,0⟩]) (by decide +kernel)
theorem region_upper_6_10 : RegionPlan 10 6 6 1990000 2853185 :=
  ⟨_,_,_,_,_,card_regionupper6_10,(cvregionupper6_10_6_0.join (cvregionupper6_10_6_10.join cvregionupper6_10_6_20))⟩
private def ns_regionupper6_11 : List Node := unpackNodes 1 0 10 19 64 1 10465814 0x7e4828ffec1dc7ec7914e595996acfb9818fb134939861cd072f3adf1ff8bd58fcbe118e37f2d5cdec22b1f462f656175a21cdcd8fe3fe32431f00323003800cc7fb79fa3e56c9272c0a155674e23c7f4adc9cb2932a39e4a588ff0c9e47c4c9607296e52e65b2a28fda6b92b08a670e6a6ce91fcee688f8f3269cc75f10e539600729bfc4398d8239ca68984e532ba67318560394bb2b9ca59bb0e52b12c73146e83949b311ca49afce62286e72902a839478e59cc37a10e519814728b94a394537a1cc24bc4e50b2aa728000039800001ca00000e5000007300000394e0a91ca6e8b8e4 (unpackNodes 115 106021 11 21 41 21304 23825602 0x9ce9fcf39ce9b4f39ce964f39ce90cf39ce8acf39ce854f39ce7e4f39ce77cf39ce6fcf39ce674f39ce5ecf39ce554f39cc53cf29ce3f4f39ce334f3992504f398e554f398a6b4f398624cf398176cf397c524f3976a8cf3970684f39697acf395fe44f2959304f394f90cf3944be4f393885cf392aa7cf391ada4f3908bdcf341534240340871cd0000000026d5195a337fb1cd198410e60cbf407432c7f1cc ([]))
private theorem card_regionupper6_11 : RegionCard 11 6 6 153000 69096 1053204 2107 10561879540888315232549 := by
  have hp : pageMix 11 6 153000 69096 1053204 2107 0 10465322 ns_regionupper6_11=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_11_6_0 : Coverage 11 6 153000 69096 69096 69096 6 6 1053204 2107 10561879540888315232549 2050000 2158694 0 6 :=
  agree (xs:=[⟨144807,2740,2057861,16007854952706097124,0⟩,⟨144928,2740,2065722,16040670966542678196,0⟩,⟨145107,2743,2075019,16080039043468334488,0⟩,⟨145250,2743,2084316,16118941034784535849,0⟩,⟨145429,2746,2093613,16158333653074417330,0⟩,⟨145572,2746,2102910,16197377439587788470,0⟩,⟨144410,2635,2114864,16244079058518986962,0⟩,⟨144587,2635,2126817,16292765781868639240,0⟩,⟨144896,2641,2142755,16358055437424194327,0⟩,⟨145132,2641,2158693,16423181884144846690,0⟩]) (by decide +kernel)
private theorem cvregionupper6_11_6_10 : Coverage 11 6 153000 69096 69096 69096 6 6 1053204 2107 10561879540888315232549 2158694 2498699 0 6 :=
  agree (xs:=[⟨145535,2648,2179944,16511390440127198155,0⟩,⟨145850,2648,2201194,16598717511676556386,0⟩,⟨146307,2656,2225101,16698985786662824106,0⟩,⟨146664,2656,2249007,16798614506954987011,0⟩,⟨147190,2666,2275570,16911810503540560643,0⟩,⟨147587,2666,2302133,17023064374856868885,0⟩,⟨147097,2565,2360571,17257312517813277683,0⟩,⟨148167,2576,2424322,17522883802730638622,0⟩,⟨148901,2590,2461510,17681570208713199508,0⟩,⟨149442,2590,2498698,17837869415768986529,0⟩]) (by decide +kernel)
private theorem cvregionupper6_11_6_20 : Coverage 11 6 153000 69096 69096 69096 6 6 1053204 2107 10561879540888315232549 2498699 3031509 0 6 :=
  agree (xs:=[⟨148724,2498,2541199,18005163781823500797,0⟩,⟨149319,2498,2583699,18180449203988403809,0⟩,⟨150739,2513,2668700,18539193320696747449,0⟩,⟨150096,2428,2716513,18730010554443257171,0⟩,⟨151574,2437,2814455,19137916578530314736,0⟩,⟨152406,2446,2864583,19351022103897054858,0⟩,⟨152469,2365,2969017,19774634724597660095,0⟩,⟨153437,2373,3031508,20039206677436430191,0⟩]) (by decide +kernel)
theorem region_upper_6_11 : RegionPlan 11 6 6 2050000 3031509 :=
  ⟨_,_,_,_,_,card_regionupper6_11,(cvregionupper6_11_6_0.join (cvregionupper6_11_6_10.join cvregionupper6_11_6_20))⟩
private def ns_regionupper6_12 : List Node := unpackNodes 1 845 10 20 64 1 9082371 0x20b0da4482253910cea58e74d9cc572030de4466758740662d0747f26b911f8fae4418b571c991631d17c31a911270595b314803a5e70da44782c990c000000076de6911d4da6442e2ee39d14d2d5d7166991163d5dcf160b21d1b32ea446a23191052bc873527dd7458fe06443a1ca56c9859ce85c7aa91160a0a4421ebd3a083f34e7204f83a07d4c4e71e9463a076280e71cb923a06e828e71abd13a066588e7189fb3a05da98e71660e3a054768e713ebd39c4b198e8116f939c40e10e80ed5d39c36378e80c21539c2b288e80955639c1fc34e80676039c14188e80387d39c083c8e8001bc39c6ed58e6 (unpackNodes 115 108357 11 21 42 20923 22907492 0x9e3b95009e3b5d009e3b1d009e3ad5009e3a95009e3a4d009e39fd009e399d009e3945009e38e5009e3875009e37fd009e1804ff9e36f5009e365d009e35b5009e34fd009e343d009e335d009e3265009e27e5009a15ad0099c9450099747d0098f78cff98ac85009836050097b0650097190500966cbd0095a78d0094c4ad0043740a4735d599d3000000002849915f354bd9d21a81e8e90d54107634d029d2348ba1d2 ([]))
private theorem card_regionupper6_12 : RegionCard 12 6 6 153000 69746 824846 1766 10970743336927055971744 := by
  have hp : pageMix 12 6 153000 69746 824846 1766 0 9081879 ns_regionupper6_12=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_12_6_0 : Coverage 12 6 153000 69746 69746 69746 6 6 824846 1766 10970743336927055971744 2120000 2308428 0 6 :=
  agree (xs:=[⟨144838,2648,2133112,16640520744227564086,0⟩,⟨144996,2648,2143737,16684961290473498349,0⟩,⟨145295,2653,2159675,16752284035598891830,0⟩,⟨145532,2653,2175613,16819256088704604213,0⟩,⟨145897,2660,2194207,16898606318174351562,0⟩,⟨146174,2660,2212801,16977081058989093674,0⟩,⟨146633,2668,2236708,17080160393866023562,0⟩,⟨146991,2668,2260614,17182168946598293419,0⟩,⟨147453,2676,2284521,17286561954500179946,0⟩,⟨147812,2676,2308427,17389498476544817256,0⟩]) (by decide +kernel)
private theorem cvregionupper6_12_6_10 : Coverage 12 6 153000 69746 69746 69746 6 6 824846 1766 10970743336927055971744 2308428 2807809 0 6 :=
  agree (xs:=[⟨146952,2576,2340303,17517251015623654401,0⟩,⟨147413,2576,2372178,17651523011780391111,0⟩,⟨148129,2589,2409366,17811400456297878711,0⟩,⟨148669,2589,2446554,17969946264199622126,0⟩,⟨148425,2497,2520930,18281698385816449502,0⟩,⟨149809,2510,2605931,18643401594968155046,0⟩,⟨150755,2528,2653744,18853351446516897646,0⟩,⟨151433,2528,2701557,19059457505102269900,0⟩,⟨150850,2443,2754683,19273457166819344358,0⟩,⟨151579,2443,2807808,19499982328035725842,0⟩]) (by decide +kernel)
private theorem cvregionupper6_12_6_20 : Coverage 12 6 153000 69746 69746 69746 6 6 824846 1766 10970743336927055971744 2807809 3209833 0 6 :=
  agree (xs:=[⟨151706,2363,2914059,19945771377746406703,0⟩,⟨153522,2383,3025042,20423812372041410889,0⟩,⟨153088,2310,3088625,20686976487625781743,0⟩,⟨154659,2310,3209832,21206043552621985790,0⟩]) (by decide +kernel)
theorem region_upper_6_12 : RegionPlan 12 6 6 2120000 3209833 :=
  ⟨_,_,_,_,_,card_regionupper6_12,(cvregionupper6_12_6_0.join (cvregionupper6_12_6_10.join cvregionupper6_12_6_20))⟩
private def ns_regionupper6_13 : List Node := unpackNodes 1 0 10 20 64 1 9494039 0xd0164e94eb3a58a06f7e4b67569758673687580410931fd2ca4c192a21d1945add77d1fc93128cad5f31b2f3b1ea3f24c78e6c92c00d140077843931d652e4b2e78e3a915a2d6171cc193164b4dd51655b1d9b400e4c6a3e093053024745275075d8f8064c39f5f57c99000ec5c2fa9315e81e4b21d713ac84258eb2011e3a87d634eb1e5423a875a94ea001f800071decea1b9bb3ac69efcea198dd3ac61820ea174783a80063000162593a8544dceb13cbf3a84aa0ceb116703ac40388ea0ed193ac35ba8ea0c2313ac2adf0ea06fa63ac00000ea000003ac00000ea000003ac00000ea1ce2c3ac71110e9 (unpackNodes 1 920 11 21 44 20610 22783759 0xadae0585ad8e4d84adad7d85ad8dbd84ad8d6584adac8d85ad8cad84adabc585ad8be584ad8b6584adaa6585ad8a6584ad89cd84ada8a585ad887d84ada73585ad86e584ad860584ada47585ad83e584ad82ad84aa5a0d85a8c6b584a88a4585a8066584a7953d84a7347585a686fd84a602f585a52c8584a459c584a384ed85514d72c2437d6a4c0d4a707435de51d74309e24c27e6a15f1ac6c8ec4285f24c42202a4b0000000041ee924c ([]))
private theorem card_regionupper6_13 : RegionCard 13 6 6 153000 70669 809460 1776 11847287671038561538488 := by
  have hp : pageMix 13 6 153000 70669 809460 1776 0 9493547 ns_regionupper6_13=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_13_6_0 : Coverage 13 6 153000 70669 70669 70669 6 6 809460 1776 11847287671038561538488 2160000 2386325 0 6 :=
  agree (xs:=[⟨145560,2667,2165852,17245021420248748471,0⟩,⟨145841,2672,2180462,17309205102225643171,0⟩,⟨146060,2672,2195071,17372913357805212156,0⟩,⟨146414,2678,2213665,17455102878081390509,0⟩,⟨146694,2678,2232259,17536913575554764408,0⟩,⟨147103,2685,2253510,17632015310755546719,0⟩,⟨147423,2685,2274760,17726039870845189582,0⟩,⟨146415,2581,2298667,17828378345365278754,0⟩,⟨146761,2581,2322573,17931568159664058112,0⟩,⟨147835,2592,2386324,18210595700175689183,0⟩]) (by decide +kernel)
private theorem cvregionupper6_13_6_10 : Coverage 13 6 153000 70669 70669 70669 6 6 809460 1776 11847287671038561538488 2386325 3388157 0 6 :=
  agree (xs:=[⟨149099,2605,2460700,18541091422587001519,0⟩,⟨148390,2512,2503201,18723265440785373334,0⟩,⟨148989,2512,2545701,18908056083544799033,0⟩,⟨150593,2529,2641327,19332298948458035561,0⟩,⟨150768,2444,2747578,19792447567446852350,0⟩,⟨152713,2465,2864454,20314909924087539114,0⟩,⟨153164,2388,2991955,20866823668056259365,0⟩,⟨153558,2314,3119456,21421421221100098694,0⟩,⟨155748,2338,3253901,22025723747755655957,0⟩,⟨156180,2269,3388156,22606604600684187192,0⟩]) (by decide +kernel)
theorem region_upper_6_13 : RegionPlan 13 6 6 2160000 3388157 :=
  ⟨_,_,_,_,_,card_regionupper6_13,(cvregionupper6_13_6_0.join cvregionupper6_13_6_10)⟩
private def ns_regionupper6_14 : List Node := unpackNodes 1 0 10 19 64 1 10786227 0x7fdd9923f88f490c981ce897ae8affd16f91f1c51ba66321474f6881247a20e920c2408e9827bdd3ef289244711a57978a69d3d26ae48e5791238031f00388f2c91bbdbe4757c0274c126057b55a9c914e435d3294123a6575c92313ef4904d47c7497e56e9dbc4f921aa15abc8adcce9a7bd1244f4cd91cf3a69d276acce939b70749c0613a4d9541d269240e932c2e749873e3a4bc029d25a1b0e92b0ec74948223a49bba1d2499ace922a1a74903593a478ab1d237c14e9198d4748b98a3a453351d224c38e90b37e74800003a400001d200000e90000074800003a4e4729d26ff3ce7 (unpackNodes 117 107607 11 21 42 21057 23743403 0x9f6a8d079f6a25079f69bd079f694d079f4965069f6855079f67c5079f673d079f6695079f466d069f6535079f645d079f638d079f6295079f4225069f607d079f5f3d079f5ded079f2d6d079a44a5069a0d5d0799aeed0799468d0798d2f5079834550697c345079722c507966e5d0795a2b507949e4d0693b4bd0792874d074233524934b379d400000000274bf15f342571d419e368ea0cd14075338419d4330f19d3 ([]))
private theorem card_regionupper6_14 : RegionCard 14 6 6 153000 70190 861398 1911 12200135226507349771017 := by
  have hp : pageMix 14 6 153000 70190 861398 1911 0 10785736 ns_regionupper6_14=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_14_6_0 : Coverage 14 6 153000 70190 70190 70190 6 6 861398 1911 12200135226507349771017 2230000 2503382 0 6 :=
  agree (xs:=[⟨146768,2665,2248376,17364778184322741890,0⟩,⟨147071,2670,2264314,17435224391570512440,0⟩,⟨147310,2670,2280252,17504669608040341215,0⟩,⟨146271,2567,2301503,17592913908417273265,0⟩,⟨146577,2567,2322753,17683147617596989081,0⟩,⟨147184,2578,2354629,17820304606577579763,0⟩,⟨147645,2578,2386504,17957058788158238146,0⟩,⟨148350,2590,2423692,18120515682737410795,0⟩,⟨148890,2590,2460880,18282046450932097845,0⟩,⟨148206,2499,2503381,18461149730217467969,0⟩]) (by decide +kernel)
private theorem cvregionupper6_14_6_10 : Coverage 14 6 153000 70190 70190 70190 6 6 861398 1911 12200135226507349771017 2503382 3544213 0 6 :=
  agree (xs:=[⟨148802,2499,2545881,18642822428266863363,0⟩,⟨150384,2515,2641507,19059647243662494171,0⟩,⟨149857,2432,2694633,19284232236600705666,0⟩,⟨150582,2432,2747758,19512081455776927422,0⟩,⟨152503,2452,2864634,20025374421162940218,0⟩,⟨152944,2375,2992135,20567543772883597318,0⟩,⟨153365,2303,3119636,21112986692169289493,0⟩,⟨155418,2325,3247137,21675155289976704583,0⟩,⟨155952,2258,3386937,22271156314120743028,0⟩,⟨156715,2197,3544212,22945191096467206421,0⟩]) (by decide +kernel)
private theorem cvregionupper6_14_6_20 : Coverage 14 6 153000 70190 70190 70190 6 6 861398 1911 12200135226507349771017 3544213 3566481 0 6 :=
  agree (xs:=[⟨151194,1911,3566480,23016224762313205197,0⟩]) (by decide +kernel)
theorem region_upper_6_14 : RegionPlan 14 6 6 2230000 3566481 :=
  ⟨_,_,_,_,_,card_regionupper6_14,(cvregionupper6_14_6_0.join (cvregionupper6_14_6_10.join cvregionupper6_14_6_20))⟩
private def ns_regionupper6_15 : List Node := unpackNodes 1 0 10 20 64 1 10081931 0xd1fb8ed4f9b85a60d1e657682bd77868e2478816f495e019a257195601d997c81e07e11b95d2c11d6731f193c1ed4aa577991295800ce8007813695dd8eae572e8b23b916ae9687202e95d65f09df164d11e1b3d76576a12895c52af076523d07818dc865739b6159897c68f05b82c95d5bf2257219363c0827a8ef1fc6e3bc7ba04ef1e01f3bc73d88ee001e8000707f8ef1b23b3bc68808ef191513bc600a4ef16d0f3b8005f80015c7b3bc527e0ef137053bc48e90ef10fdb3bc3eeb0ef0e71d3bc348ccef0bcf13bc29d8cef0686d3bc00000ef000003bc00000ef000003bc00000ef1d5873bc736d4ee (unpackNodes 1 914 11 21 44 21004 23388554 0xb0ffe5a0b0e0259fb0ff55a0b0df8d9fb0df3d9fb0fe5da0b0de859fb0de259fb0fd2da0b0dd3d9fb0dcbd9fb0fbada0b0dba59fb0fa75a0b0da459fb0d98d9fb0f82da0b0d7c59fad291d9facae6da0ac45b59fabf4259fabb87da0ab35e59faac69d9faa688da0a9bed59fa93fd5a0a8701d9fa7a63d9fa6dd45a0a5b6a59f527a72d0447cba580d54587536b1a9e143e1aa57287159661b0e78f043524a5742e66a560000000042ae0257 ([]))
private theorem card_regionupper6_15 : RegionCard 15 6 6 153000 72018 584382 2004 13429672845698242841051 := by
  have hp : pageMix 15 6 153000 72018 584382 2004 0 10081439 ns_regionupper6_15=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_15_6_0 : Coverage 15 6 153000 72018 72018 72018 6 6 584382 2004 13429672845698242841051 2300000 2828508 0 6 :=
  agree (xs:=[⟨146719,2594,2307876,18597637685457150174,0⟩,⟨147121,2601,2329127,18694485407368231018,0⟩,⟨147431,2601,2350377,18791343611367370730,0⟩,⟨148046,2612,2382253,18939001594857246017,0⟩,⟨148514,2612,2414128,19086085034581702619,0⟩,⟨149774,2624,2488504,19435070853167695025,0⟩,⟨149839,2533,2584130,19866689257598912590,0⟩,⟨150971,2553,2642568,20143424539162802681,0⟩,⟨151808,2553,2701006,20416983904571638632,0⟩,⟨152312,2471,2828507,20995338273009570667,0⟩]) (by decide +kernel)
private theorem cvregionupper6_15_6_10 : Coverage 15 6 153000 72018 72018 72018 6 6 584382 2004 13429672845698242841051 2828508 3744805 0 6 :=
  agree (xs:=[⟨152118,2397,2902883,21332634740102705660,0⟩,⟨153119,2397,2977258,21675794454000369237,0⟩,⟨153855,2326,3126009,22356885325985085289,0⟩,⟨155531,2357,3211010,22763224524833750147,0⟩,⟨156655,2357,3296010,23163370527033053713,0⟩,⟨157642,2293,3466011,23942294439931133272,0⟩,⟨158665,2234,3640388,24742653833840228238,0⟩,⟨158485,2164,3744804,25208714236775614942,0⟩]) (by decide +kernel)
theorem region_upper_6_15 : RegionPlan 15 6 6 2300000 3744805 :=
  ⟨_,_,_,_,_,card_regionupper6_15,(cvregionupper6_15_6_0.join cvregionupper6_15_6_10)⟩
private def ns_regionupper6_16 : List Node := unpackNodes 1 0 10 20 64 1 10779457 0xcef70ed4e37f5a2035aa556680d778664f4777f083959f79ba5618deb1d98f401df7b5d8959243b56530e203c1e197e567687895400c980074e98959cb022552d4683b90e1d9676e79d95959689dd1596f1e1a4bbe56662e49584fad4764efe377d7d6de56372ad594914dcf0574ca9594a7d2551fcdd3bc7bf7cef1e07e3b8752f8ef1c4b03b86d8d8ee001ce00069d18ee199ab3bc62100ee179b63bc59e80ee156c23b800598001456f3b84d43cef121bd3b8441f0ef0fda33bc3a610ee0d70a3bc309e8ee0af433bc26958ee05d033bc00000ee000003bc00000ee000003bc00000ee1d4d03bc72dcced (unpackNodes 1 902 11 21 44 20960 23653237 0xb09f0d9db07f2d9cb09e459db07e559cb07de59cb09cd59db07cd59cb09bbd9db07ba59cb07af59cb099b59db079759cb0789d9cb097259db076ad9cb095059db0745d9cb0730d9cb091059db06fed9cabcaed9cab04559daa7fbd9caa2ccd9da9909d9ca9042d9ca884d59da7b5d59ca70bad9da60b059ca508759ca3fd259d51735ace4390ba560d4db87635e2f9df4304aa5627de19651abd50f04265625641f142550000000041af7256 ([]))
private theorem card_regionupper6_16 : RegionCard 16 6 6 153000 71869 657027 1886 13886429544322085379715 := by
  have hp : pageMix 16 6 153000 71869 657027 1886 0 10778966 ns_regionupper6_16=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_16_6_0 : Coverage 16 6 153000 71869 71869 71869 6 6 657027 1886 13886429544322085379715 2340000 2905006 0 6 :=
  agree (xs:=[⟨147549,2596,2363125,18773117229494201105,0⟩,⟨148150,2606,2395001,18920491566966593019,0⟩,⟨148616,2606,2426876,19066820298352310733,0⟩,⟨149421,2619,2469377,19267361324514105030,0⟩,⟨150046,2619,2511877,19465467125029640155,0⟩,⟨149642,2533,2570315,19722963935418292155,0⟩,⟨150472,2533,2628753,19991679031902702255,0⟩,⟨150134,2452,2692504,20280495924662987625,0⟩,⟨152227,2464,2830630,20916844352121022273,0⟩,⟨153454,2476,2905005,21268728710072490196,0⟩]) (by decide +kernel)
private theorem cvregionupper6_16_6_10 : Coverage 16 6 153000 71869 71869 71869 6 6 657027 1886 13886429544322085379715 2905006 3923129 0 6 :=
  agree (xs:=[⟨154251,2403,3053756,21943305953468031110,0⟩,⟨155332,2337,3223757,22719069673487190424,0⟩,⟨156326,2273,3393758,23494611687643846097,0⟩,⟨157624,2217,3585009,24370719647442270790,0⟩,⟨158855,2164,3775325,25242702501349335503,0⟩,⟨159336,2105,3923128,25913455793567401831,0⟩]) (by decide +kernel)
theorem region_upper_6_16 : RegionPlan 16 6 6 2340000 3923129 :=
  ⟨_,_,_,_,_,card_regionupper6_16,(cvregionupper6_16_6_0.join cvregionupper6_16_6_10)⟩
private def ns_regionupper6_17 : List Node := unpackNodes 1 0 10 20 64 1 9897017 0x218186578554995cd39f4ee4fadf5a20f21a576896d7786950c7881fc095e03e6a57197401d999b7de07eb2b95d2ccc966323653c1f00e2577a49c95800cfc0078d4b95ddc136572f1023bd17e656772ded95d68ca9df164c71ddb793a576b0a495c542ac7752de177d91e5e573a7fe59c98d60ef5c95395d6047a5721df53bc843a4ef203683bc7d5d0ef1e7073bc76088ef1c8c33bc6e3a4ef1a8933bc65f08ef186773bc5d2bcef1626f3bc53ee4ef13c8c3bc4a3b8ef114e13bc401acef0eb8f3bc3594cef0c0bd3bc2ab4cef06c613bc00000ef000003bc00000ef000003bc00000ef1d5b03bc73708ee (unpackNodes 119 111330 11 21 42 21601 23856770 0xa385152aa3655d29a3650d29a364bd29a3646d29a3640d29a363ad29a3633d29a362cd29a3625529a381452aa3614529a3609d29a35ffd29a35f4529a35e7529a35d9529a35ca529a35b9d29a35a6d299faa752a9ea59d299e4e75299dedc5299d821d299d09d5299c82f5299beaf5299b3f05299a7b752999b9a52a989b052945156a59372e89e200000000293f096a369709e11b1470f00da8407a360bb9e135a1f1e0 ([]))
private theorem card_regionupper6_17 : RegionCard 17 6 6 153000 72005 681254 1879 14180408511480572506674 := by
  have hp : pageMix 17 6 153000 72005 681254 1879 0 9896526 ns_regionupper6_17=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_17_6_0 : Coverage 17 6 153000 72005 72005 72005 6 6 681254 1879 14180408511480572506674 2390000 3362695 0 6 :=
  agree (xs:=[⟨148599,2607,2424781,19139494533408838472,0⟩,⟨149108,2607,2459563,19301029020183939228,0⟩,⟨148532,2518,2507376,19516673484135141156,0⟩,⟨149207,2518,2555189,19735015281698157374,0⟩,⟨151299,2537,2682690,20331341232120308072,0⟩,⟨152189,2461,2831441,21010582257764367692,0⟩,⟨152200,2391,2916442,21397508990744572594,0⟩,⟨153340,2391,3001442,21790555685577994239,0⟩,⟨154429,2325,3171443,22570525331931645192,0⟩,⟨155776,2265,3362694,23450058818568319225,0⟩]) (by decide +kernel)
private theorem cvregionupper6_17_6_10 : Coverage 17 6 153000 72005 72005 72005 6 6 681254 1879 14180408511480572506674 3362695 4101453 0 6 :=
  agree (xs:=[⟨157075,2209,3553945,24329899892114848550,0⟩,⟨158661,2160,3766446,25311258940484202685,0⟩,⟨160117,2112,3975968,26278776407869605167,0⟩,⟨160208,2052,4101452,26846268273929555752,0⟩]) (by decide +kernel)
theorem region_upper_6_17 : RegionPlan 17 6 6 2390000 4101453 :=
  ⟨_,_,_,_,_,card_regionupper6_17,(cvregionupper6_17_6_0.join cvregionupper6_17_6_10)⟩
private def ns_regionupper7_9 : List Node := unpackNodes 1 0 10 19 64 1 11712464 0x311cc39e50112bde868e46c1a2ce89866a1d7bebb48dda592462e78e395e01174f9e57c8d125115c5b50274f08f291b748548a00c1000d99d3236ab54919502e9d0fa6455ecbfdf234f78b7409f1a8eb820f646bae5523123501ce3f7cba55a56a46640a0ae20bd73a6753bc8d290764639008749b9b83a0d68c1d068098e83292c749839e39c00d20005dd78e82d2567415c1e3a4a5e41d04f2b0e825a867411ec33a486c31d03f51ce81d98c740dc043a065829d0003540017374740a84b3a04b549d021588e90a9a874000003a000001d000000e90000074000003a0e3021d06fd3ce7 (unpackNodes 1 881 11 21 44 20408 23601000 0xabf10577abd11576abeff577abcff576abeec577abcea576abed6577abcd2d76abebcd77abcb7576abe9f577abc97576abe7c577abc71d76abe53577abc44d76abe21d77aafa4576a6660d77a5ec8d76a5a6e577a51aad76a4bf8d77a41b3576a3a43d77a2e06576a2449d77a156dd76a089c5779f632d769e52ad779cdd95764dfb22bc40a1da470c9af8723380e1d33fe4824625eea15b198228ea3f2e72463eaee245000000003e5fb246 ([]))
private theorem card_regionupper7_9 : RegionCard 9 7 7 153000 59979 951963 1979 8623409833274156537450 := by
  have hp : pageMix 9 7 153000 59979 951963 1979 0 11711973 ns_regionupper7_9=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_9_7_0 : Coverage 9 7 153000 59979 59979 59979 7 7 951963 1979 8623409833274156537450 1930000 2032779 0 7 :=
  agree (xs:=[⟨137317,2238,1933165,12609839170217643817,0⟩,⟨137456,2240,1942462,12636069172408179109,0⟩,⟨137573,2240,1951759,12662324884610992607,0⟩,⟨137729,2242,1962385,12692427068144131091,0⟩,⟨137862,2242,1973010,12722337856289364085,0⟩,⟨138036,2244,1984964,12756562104790765140,0⟩,⟨138186,2244,1996917,12790378300685477237,0⟩,⟨138360,2246,2008871,12824688129465184064,0⟩,⟨138510,2246,2020824,12858588621982678992,0⟩,⟨138684,2248,2032778,12892983710459498029,0⟩]) (by decide +kernel)
private theorem cvregionupper7_9_7_10 : Coverage 9 7 153000 59979 59979 59979 7 7 951963 1979 8623409833274156537450 2032779 2150986 0 7 :=
  agree (xs:=[⟨138835,2248,2044731,12927194883698983801,0⟩,⟨139009,2250,2056685,12961675187275950052,0⟩,⟨139160,2250,2068638,12995985334753512389,0⟩,⟨139335,2252,2080592,13030763580251304814,0⟩,⟨139486,2252,2092545,13065200674416650604,0⟩,⟨138812,2185,2103171,13095047690998983749,0⟩,⟨138942,2185,2113796,13124926127848275494,0⟩,⟨139077,2184,2125750,13158749529223036383,0⟩,⟨139223,2184,2137703,13192382459805268401,0⟩,⟨139411,2186,2150985,13230208906922052722,0⟩]) (by decide +kernel)
private theorem cvregionupper7_9_7_20 : Coverage 9 7 153000 59979 59979 59979 7 7 951963 1979 8623409833274156537450 2150986 2291769 0 7 :=
  agree (xs:=[⟨139574,2186,2164266,13267871424575991721,0⟩,⟨139790,2189,2178876,13309481795860342694,0⟩,⟨139970,2189,2193485,13351169209725412364,0⟩,⟨140174,2191,2208095,13392915956535315134,0⟩,⟨140354,2191,2222704,13434863088101658436,0⟩,⟨140572,2194,2237314,13477052339246992395,0⟩,⟨140752,2194,2251923,13519067316022714212,0⟩,⟨140941,2196,2265205,13557459188345170973,0⟩,⟨141105,2196,2278486,13595972832593808000,0⟩,⟨140390,2129,2291768,13632730937567217742,0⟩]) (by decide +kernel)
private theorem cvregionupper7_9_7_30 : Coverage 9 7 153000 59979 59979 59979 7 7 951963 1979 8623409833274156537450 2291769 2444507 0 7 :=
  agree (xs:=[⟨140548,2129,2305049,13670005744438417811,0⟩,⟨140763,2132,2319659,13711580763381469537,0⟩,⟨140937,2132,2334268,13752738846185827889,0⟩,⟨141168,2135,2350206,13798218535487940617,0⟩,⟨141359,2135,2366144,13843527654355709083,0⟩,⟨141591,2138,2382082,13889378186002567865,0⟩,⟨141782,2138,2398020,13934819660507640075,0⟩,⟨142015,2141,2413958,13981041959538583128,0⟩,⟨142206,2141,2429896,14026615323019287617,0⟩,⟨142410,2143,2444506,14069145465252605661,0⟩]) (by decide +kernel)
private theorem cvregionupper7_9_7_40 : Coverage 9 7 153000 59979 59979 59979 7 7 951963 1979 8623409833274156537450 2444507 2601268 0 7 :=
  agree (xs:=[⟨142585,2143,2459115,14111205982949690483,0⟩,⟨141842,2078,2473725,14151540078433362046,0⟩,⟨142012,2078,2488334,14192658792557955122,0⟩,⟨142241,2081,2504272,14237932075499451364,0⟩,⟨142427,2081,2520210,14283082355248075850,0⟩,⟨142653,2084,2535826,14327711537587863569,0⟩,⟨142836,2084,2551441,14372284030309230233,0⟩,⟨143073,2087,2567951,14419684482011481113,0⟩,⟨143266,2087,2584461,14466894176485647346,0⟩,⟨143522,2091,2601267,14515575744597652691,0⟩]) (by decide +kernel)
private theorem cvregionupper7_9_7_50 : Coverage 9 7 153000 59979 59979 59979 7 7 951963 1979 8623409833274156537450 2601268 2783883 0 7 :=
  agree (xs:=[⟨143719,2091,2618072,14563746507596857151,0⟩,⟨143922,2093,2632777,14606593603788194021,0⟩,⟨144094,2093,2647481,14648998114862812485,0⟩,⟨143341,2031,2663564,14692818394640038458,0⟩,⟨143524,2031,2679647,14738182683833085630,0⟩,⟨143942,2034,2712216,14830830081061976225,0⟩,⟨144190,2037,2729857,14881355137524089622,0⟩,⟨144391,2037,2747498,14931566358858360169,0⟩,⟨144662,2041,2765690,14984120440577456542,0⟩,⟨144871,2041,2783882,15036407695610262673,0⟩]) (by decide +kernel)
private theorem cvregionupper7_9_7_60 : Coverage 9 7 153000 59979 59979 59979 7 7 951963 1979 8623409833274156537450 2783883 2853185 0 7 :=
  agree (xs:=[⟨145117,2044,2801248,15086679997558929690,0⟩,⟨145317,2044,2818613,15137000393818066763,0⟩,⟨144464,1979,2835899,15184360349018943697,0⟩,⟨144656,1979,2853184,15233050514330038289,0⟩]) (by decide +kernel)
theorem region_upper_7_9 : RegionPlan 9 7 7 1930000 2853185 :=
  ⟨_,_,_,_,_,card_regionupper7_9,((cvregionupper7_9_7_0.join (cvregionupper7_9_7_10.join cvregionupper7_9_7_20)).join ((cvregionupper7_9_7_30.join cvregionupper7_9_7_40).join (cvregionupper7_9_7_50.join cvregionupper7_9_7_60)))⟩
private def ns_regionupper7_10 : List Node := unpackNodes 1 0 10 20 64 1 10444323 0x2096be513391c3ad37e796580acf945980c9d919ba21ddfaec6517da49944634a47563a5576deccae51492f158cc28e0ed7854e945da0fe500032c001d3d2e51730b3944b5528ec43a1d591bac865156c0476855e4476698749459a5aa511401b1d53d801db5fe2c944dea6963246a33b55fbca51536f194480550ed1f4683b47943cec1d9663b472560ec1bcbc3b46b6f8ed19c9f3b063a40ed17cbc3b05b6d4ed15b323b0005b800149c93b04e54ced125da3b0451f0ed101783b43b498ec0da7f3b4316ccec0b2473b4276d4ed05f513b000000ed000003b000000ed000003b400000ec1d0ee3b471df0eb (unpackNodes 1 907 11 21 43 21384 23887122 0xaf260591af25ad91af254d91af057590af247d91af240591af238591af038d90af227591af21cd91af01b590af207591af1fad91af1ed591aefe6d90af1ce591af1bcd91aefb1d90af194591af17c591aa75bd91a9b79590a9750591a9095591a8735d90a80c0591a7763591a6cda591a5f15d90a536f591a4402591a324fd91510ce2c8435b62520d20707435c0b9dc42b86a5127b1b1621aa0a8ee4220025141af825000000000 ([]))
private theorem card_regionupper7_10 : RegionCard 10 7 7 153000 61103 921777 1871 9122650452630481953062 := by
  have hp : pageMix 10 7 153000 61103 921777 1871 0 10443832 ns_regionupper7_10=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_10_7_0 : Coverage 10 7 153000 61103 61103 61103 7 7 921777 1871 9122650452630481953062 1950000 2090421 0 7 :=
  agree (xs:=[⟨138079,2271,1964247,13175921745800537674,0⟩,⟨138231,2271,1976200,13211376233450226042,0⟩,⟨138434,2274,1989482,13251082645844006102,0⟩,⟨138604,2274,2002763,13290845306857984362,0⟩,⟨138813,2276,2017373,13334649074408548332,0⟩,⟨139000,2276,2031982,13378553364960705364,0⟩,⟨139222,2279,2046592,13422930138639403032,0⟩,⟨139408,2279,2061201,13466702051699031064,0⟩,⟨139619,2281,2075811,13511248219350671454,0⟩,⟨139806,2281,2090420,13555529116187023955,0⟩]) (by decide +kernel)
private theorem cvregionupper7_10_7_10 : Coverage 10 7 153000 61103 61103 61103 7 7 921777 1871 9122650452630481953062 2090421 2252455 0 7 :=
  agree (xs:=[⟨140000,2283,2103702,13596051287356120602,0⟩,⟨140170,2283,2116983,13636547169543645420,0⟩,⟨139490,2212,2131593,13677617935157098003,0⟩,⟨139671,2212,2146202,13720899366388941280,0⟩,⟨139906,2215,2162140,13768557785483915823,0⟩,⟨140104,2215,2178078,13816068899830193714,0⟩,⟨140386,2219,2196672,13872278652429935301,0⟩,⟨140617,2219,2215266,13927886825009416384,0⟩,⟨140887,2222,2233860,13984320735868857465,0⟩,⟨141119,2222,2252454,14040452022023575250,0⟩]) (by decide +kernel)
private theorem cvregionupper7_10_7_20 : Coverage 10 7 153000 61103 61103 61103 7 7 921777 1871 9122650452630481953062 2252455 2464959 0 7 :=
  agree (xs:=[⟨141356,2225,2268392,14089021366388275421,0⟩,⟨141555,2225,2284330,14137363537729196770,0⟩,⟨140846,2156,2300268,14183361236255871302,0⟩,⟨141039,2156,2316206,14230652294828659551,0⟩,⟨141317,2160,2334800,14286119303733484796,0⟩,⟨141542,2160,2353394,14341436947463091458,0⟩,⟨142034,2163,2390582,14453181675804529376,0⟩,⟨142541,2167,2427770,14565663422019587599,0⟩,⟨142809,2170,2446364,14622430352715451118,0⟩,⟨143035,2170,2464958,14678781194604579833,0⟩]) (by decide +kernel)
private theorem cvregionupper7_10_7_30 : Coverage 10 7 153000 61103 61103 61103 7 7 921777 1871 9122650452630481953062 2464959 2696058 0 7 :=
  agree (xs:=[⟨142544,2104,2502146,14787519191106907550,0⟩,⟨142853,2108,2523397,14851193564145035919,0⟩,⟨143104,2108,2544647,14914604126023138050,0⟩,⟨143429,2113,2565898,14978928546014783486,0⟩,⟨143681,2113,2587148,15042720218164600034,0⟩,⟨143992,2117,2608399,15107390197036790023,0⟩,⟨144245,2117,2629649,15171727103354750978,0⟩,⟨143529,2053,2650900,15234375751152933050,0⟩,⟨143773,2053,2672150,15297169736875348205,0⟩,⟨144126,2058,2696057,15368772530802337694,0⟩]) (by decide +kernel)
private theorem cvregionupper7_10_7_40 : Coverage 10 7 153000 61103 61103 61103 7 7 921777 1871 9122650452630481953062 2696058 2959062 0 7 :=
  agree (xs:=[⟨144402,2058,2719963,15440069285650655383,0⟩,⟨144761,2063,2744316,15513509042347578974,0⟩,⟨145043,2063,2768669,15586673454785808892,0⟩,⟨145384,2068,2791272,15655695920533395330,0⟩,⟨145646,2068,2813874,15723871319365566202,0⟩,⟨144936,2007,2837696,15793843189866199736,0⟩,⟨145204,2007,2861518,15864471552616082301,0⟩,⟨145826,2012,2909375,16007706794119039573,0⟩,⟨146190,2017,2934218,16082970737429641952,0⟩,⟨146471,2017,2959061,16157581262925227010,0⟩]) (by decide +kernel)
private theorem cvregionupper7_10_7_50 : Coverage 10 7 153000 61103 61103 61103 7 7 921777 1871 9122650452630481953062 2959062 3031509 0 7 :=
  agree (xs:=[⟨146839,2022,2984023,16234195754178379086,0⟩,⟨144770,1871,3031508,16367638018878294919,0⟩]) (by decide +kernel)
theorem region_upper_7_10 : RegionPlan 10 7 7 1950000 3031509 :=
  ⟨_,_,_,_,_,card_regionupper7_10,((cvregionupper7_10_7_0.join (cvregionupper7_10_7_10.join cvregionupper7_10_7_20)).join (cvregionupper7_10_7_30.join (cvregionupper7_10_7_40.join cvregionupper7_10_7_50)))⟩
private def ns_regionupper7_11 : List Node := unpackNodes 1 0 10 20 64 1 11769974 0xd0e0cf34e76c5be05d5e62669f879c67d887b7f35c989f8a866318c9a1e18f4bde97b5ce98d242356d30c2c3d5dfa2e627616b98800c4400741e3989c8b36632cb433c90bec56f6d5ea98d551f9e71561e1ed9e43e626491398c4df14784d7ed7a575be26335fc35b48d388f45520698d416fa621ed923d0781ccf41d1193cc714c8f41b53c3cc69b34f3001b300066654f4188b93cc5eaecf41694a3cc569e0f4148783cc0054000137863cc49df4f4114b93cc40fb4f40f1a83d0378f4f30cc5f3d02e258f30a6153d024a48f4059373cc00000f4000003cc00000f4000003d000000f31dd933d0751dcf2 (unpackNodes 1 890 11 21 44 21404 24503781 0xb448b5bbb4480dbbb44755bbb4468dbbb42645bab444ddbbb443edbbb442edbbb441cdbbb42135bab43f5dbbb43e05bbb43c85bbb41b75bab43925bbb4373dbbb4351dbbb432cdbbb410cdbab42d75bbb42a4dbbb426ddbbb4038dbab41e9dbbb0b05dbbaba3edbbaaef25bbaa067dbaa93f35bba83bcdbba71485bba5a60dba526242de4444e2630d602078367c09ea4389ea622840996d1af2d0f542d66a624273aa6200000000420a1262 ([]))
private theorem card_regionupper7_11 : RegionCard 11 7 7 153000 62905 925562 1665 10417050094786367887373 := by
  have hp : pageMix 11 7 153000 62905 925562 1665 0 11769483 ns_regionupper7_11=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_11_7_0 : Coverage 11 7 153000 62905 62905 62905 7 7 925562 1665 10417050094786367887373 1990000 2130544 0 7 :=
  agree (xs:=[⟨139135,2320,2003041,14086105066514924726,0⟩,⟨139343,2323,2016323,14129479402099135924,0⟩,⟨139516,2323,2029604,14172420121153589026,0⟩,⟨139730,2325,2044214,14220149017243537706,0⟩,⟨139921,2325,2058823,14267803953787269729,0⟩,⟨140147,2328,2073433,14315833928489121850,0⟩,⟨140338,2328,2088042,14363602836982015003,0⟩,⟨140535,2330,2101324,14407314559071736628,0⟩,⟨140709,2330,2114605,14451112899562811861,0⟩,⟨140013,2256,2130543,14499639675923756789,0⟩]) (by decide +kernel)
private theorem cvregionupper7_11_7_10 : Coverage 11 7 153000 62905 62905 62905 7 7 925562 1665 10417050094786367887373 2130544 2329767 0 7 :=
  agree (xs:=[⟨140215,2256,2146481,14550775356675210463,0⟩,⟨140500,2260,2165075,14610877429762806527,0⟩,⟨140736,2260,2183669,14670839612083498111,0⟩,⟨141056,2264,2204920,14740088912641663775,0⟩,⟨141326,2264,2226170,14808977214919055315,0⟩,⟨141647,2268,2247421,14878780571713391059,0⟩,⟨141917,2268,2268671,14948009653920575603,0⟩,⟨141251,2199,2287265,15007795338631786445,0⟩,⟨141480,2199,2305859,15067169886991744298,0⟩,⟨141802,2201,2329766,15144072622584923255,0⟩]) (by decide +kernel)
private theorem cvregionupper7_11_7_20 : Coverage 11 7 153000 62905 62905 62905 7 7 925562 1665 10417050094786367887373 2329767 2643208 0 7 :=
  agree (xs:=[⟨142097,2201,2353672,15220890621259147150,0⟩,⟨142460,2206,2377579,15298666583813724497,0⟩,⟨142756,2206,2401485,15376106233812411277,0⟩,⟨143154,2211,2428048,15463411375322883192,0⟩,⟨143484,2211,2454611,15550341543279015565,0⟩,⟨143105,2143,2502424,15702772676132044895,0⟩,⟨143831,2149,2555550,15874330362330408572,0⟩,⟨144272,2155,2584769,15970079045783106437,0⟩,⟨144625,2155,2613988,16065036832774906658,0⟩,⟨145039,2159,2643207,16161510094137970119,0⟩]) (by decide +kernel)
private theorem cvregionupper7_11_7_30 : Coverage 11 7 153000 62905 62905 62905 7 7 925562 1665 10417050094786367887373 2643208 3023741 0 7 :=
  agree (xs:=[⟨145392,2159,2672426,16257604489065595550,0⟩,⟨144822,2097,2704302,16356033458391438965,0⟩,⟨145197,2097,2736177,16458830417297692288,0⟩,⟨145682,2104,2768053,16563273978154434673,0⟩,⟨146059,2104,2799928,16667180284253813474,0⟩,⟨145482,2045,2831804,16769537726659794355,0⟩,⟨145848,2045,2863679,16871874218553544459,0⟩,⟨146646,2049,2927430,17077875950702246255,0⟩,⟨147459,2055,2989245,17280309293532564683,0⟩,⟨146858,1997,3023740,17390358211278843724,0⟩]) (by decide +kernel)
private theorem cvregionupper7_11_7_40 : Coverage 11 7 153000 62905 62905 62905 7 7 925562 1665 10417050094786367887373 3023741 3209833 0 7 :=
  agree (xs:=[⟨147244,1997,3058235,17500973535623195232,0⟩,⟨148113,2004,3124638,17716694793353740654,0⟩,⟨149020,2011,3194004,17944627733395404337,0⟩,⟨142879,1665,3209832,17970100528290022676,0⟩]) (by decide +kernel)
theorem region_upper_7_11 : RegionPlan 11 7 7 1990000 3209833 :=
  ⟨_,_,_,_,_,card_regionupper7_11,((cvregionupper7_11_7_0.join cvregionupper7_11_7_10).join (cvregionupper7_11_7_20.join (cvregionupper7_11_7_30.join cvregionupper7_11_7_40)))⟩
private def ns_regionupper7_12 : List Node := unpackNodes 1 0 10 20 64 1 12313171 0x210a8e678303f998d0858f54e18d5c603c9266665647ac66afc7b7e929999f5d4e6718aea1e58ca05ec7a5159992273d70304363d9dbaae667504a99800c140072f7d999c3c46672c4413d1086ed716bf9b99d5052dea14f101ed98c366762ca99984d6507a4c1ca7b16e35666350385c08a934f6532e69993a2ae661e2ad3d874eb0f51c6503d46e280f51aa993d4670f4f518f223d85f9d8f516f1b3d457db8f514f6f3d44fc7cf512fb43d84761cf510c533d43eb60f50e91a3d435c64f50c59f3d82c948f509fa53d42331cf5059743d400000f5000003d800000f5000003d400000f51df0f3d47603cf4 (unpackNodes 122 110572 11 21 42 22157 25426273 0xa81efd4ca7fed54ba7fe0d4ba7fd454ba7fc5d4ba7fb754ba7fa7d4ba818d54ca7f8454ba7f6fd4ba7f5ad4ba7f4354ba7f2ad4ba7f0ed4ba80e854ca7ed0d4ba7eacd4ba7e8654ba7e5ad4ba7e2ad4ba7df654ba7fb2d4ca7362d4b9fefe54b9f53cd4b9ea5dd4b9de3754b9d09354b9c30ad4c9afcf54b99c0ad4b9857854b44e2926936d7a9ee0000000028ea1173362e91ee1ac350f60d73387d356f31ee34cec9ec ([]))
private theorem card_regionupper7_12 : RegionCard 12 7 7 153000 63306 925158 1781 10974726185160692256308 := by
  have hp : pageMix 12 7 153000 63306 925158 1781 0 12312680 ns_regionupper7_12=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_12_7_0 : Coverage 12 7 153000 63306 63306 63306 7 7 925158 1781 10974726185160692256308 2120000 2292116 0 7 :=
  agree (xs:=[⟨140080,2262,2130081,14686166928110606507,0⟩,⟨140319,2265,2146019,14738240768939058791,0⟩,⟨140522,2265,2161957,14790422187057578475,0⟩,⟨140808,2269,2180551,14851664290905042893,0⟩,⟨141045,2269,2199145,14912787674232383195,0⟩,⟨141320,2272,2217739,14974545363190547447,0⟩,⟨141557,2272,2236333,15036053290027596499,0⟩,⟨141845,2276,2254927,15098156926670271212,0⟩,⟨142083,2276,2273521,15160092300673678060,0⟩,⟨141375,2204,2292115,15219923071634761594,0⟩]) (by decide +kernel)
private theorem cvregionupper7_12_7_10 : Coverage 12 7 153000 63306 63306 63306 7 7 925158 1781 10974726185160692256308 2292116 2547120 0 7 :=
  agree (xs:=[⟨141605,2204,2310709,15280387839421538849,0⟩,⟨141968,2209,2334616,15358891746150663154,0⟩,⟨142264,2209,2358522,15437049911514498590,0⟩,⟨142661,2214,2385085,15524927825230699256,0⟩,⟨142991,2214,2411648,15612605125417998459,0⟩,⟨143405,2220,2438211,15701891877233318885,0⟩,⟨143736,2220,2464774,15790177730724570482,0⟩,⟨143099,2152,2491337,15875103178667139461,0⟩,⟨143419,2152,2517900,15961590862725823821,0⟩,⟨143859,2158,2547119,16058051990699296437,0⟩]) (by decide +kernel)
private theorem cvregionupper7_12_7_20 : Coverage 12 7 153000 63306 63306 63306 7 7 925158 1781 10974726185160692256308 2547120 2958844 0 7 :=
  agree (xs:=[⟨144213,2158,2576338,16154224441090354429,0⟩,⟨144656,2164,2605557,16252011922288047488,0⟩,⟨145011,2164,2634776,16349023950552745779,0⟩,⟨144377,2099,2663995,16443219430718033347,0⟩,⟨144721,2099,2693214,16538479423364125431,0⟩,⟨145582,2106,2756965,16748656223910037722,0⟩,⟨146432,2112,2820716,16961304043802146738,0⟩,⟨146168,2050,2884467,17167796463054041801,0⟩,⟨146729,2058,2921655,17291032989277371804,0⟩,⟨147158,2058,2958843,17413667924548981578,0⟩]) (by decide +kernel)
private theorem cvregionupper7_12_7_30 : Coverage 12 7 153000 63306 63306 63306 7 7 925158 1781 10974726185160692256308 2958844 3388157 0 7 :=
  agree (xs:=[⟨147981,2063,3022594,17627293826280182643,0⟩,⟨147418,2006,3059782,17745266960253361736,0⟩,⟨147836,2006,3096970,17867152187166649475,0⟩,⟨148801,2014,3169814,18109749957369322323,0⟩,⟨148616,1958,3244934,18354233134732385660,0⟩,⟨149208,1966,3285269,18487854814905031108,0⟩,⟨149653,1966,3325603,18621118306408813467,0⟩,⟨150459,1972,3388156,18830972640342307389,0⟩]) (by decide +kernel)
theorem region_upper_7_12 : RegionPlan 12 7 7 2120000 3388157 :=
  ⟨_,_,_,_,_,card_regionupper7_12,((cvregionupper7_12_7_0.join cvregionupper7_12_7_10).join (cvregionupper7_12_7_20.join cvregionupper7_12_7_30))⟩
private def ns_regionupper7_13 : List Node := unpackNodes 125 0 9 20 64 1 12669069 0x434677d21692fe908ed9f334c8f3ea76dc3ea094ffe6cf2997719c5a00400abfd1fa15be6325880064172bbbdbf9fcd25a95f4612f67d78312fa3b0637cdd0887e8e35d5f32cdf33ea1460be9b31f3e8a9a2d7614f3300336fc7d18da67e626fe2004c855bbae1887d0d4e25f24572a7d53af1fa276c97cc78cdcfa3ac067d1c87a3e8dd4e1f46b1a8fa338847c18f163e8bff39f45c194fa2c1227d1506c3e89f5d1f04bd28fa23c7e7d10cec3e87da91f43a5d8fa1ad0e7c0c5153e859429f427f00fa119947d05b603e800001f000000fa000007d000003e800001f479a7cfa3bb607b (unpackNodes 124 112083 11 21 40 23734 26990259 0xaaa13560aa80ed5faa80055faa7f0d5faa7e0d5faa7cfd5faa7bcd5faa7a855faa79355faa77c55faa762d5faa747d5faa729d5faa70a55faa6e755faa6c155faa88ed60aa669d5faa636d5faa5ffd5faa5c1d5faa57cd5faa53055faa4da55fa4aa1d5fa0c7dd5f9ffdcd5f9f1b155f9e1bc55f9cfaf55f9bb2cd5f9a3c455f45b7ba723779b1f5000000002976297936ae81f41b3948fb0d82d07e ([]))
private theorem card_regionupper7_13 : RegionCard 13 7 7 153000 64246 922174 1721 11820475032160890848332 := by
  have hp : pageMix 13 7 153000 64246 922174 1721 0 12668578 ns_regionupper7_13=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_13_7_0 : Coverage 13 7 153000 64246 64246 64246 7 7 922174 1721 11820475032160890848332 2160000 2359005 0 7 :=
  agree (xs:=[⟨141004,2287,2178376,15294846026460750364,0⟩,⟨141293,2291,2196970,15358786202811508048,0⟩,⟨141532,2291,2215564,15422407925202358884,0⟩,⟨141822,2295,2234158,15486930570958731438,0⟩,⟨142062,2295,2252752,15551056854618824718,0⟩,⟨142340,2298,2271346,15615843425073561027,0⟩,⟨142580,2298,2289940,15680361755789480028,0⟩,⟨141902,2226,2311191,15750242963600852503,0⟩,⟨142167,2226,2332441,15822169250358083739,0⟩,⟨142566,2231,2359004,15913038101886101287,0⟩]) (by decide +kernel)
private theorem cvregionupper7_13_7_10 : Coverage 13 7 153000 64246 64246 64246 7 7 922174 1721 11820475032160890848332 2359005 2725573 0 7 :=
  agree (xs:=[⟨142899,2231,2385567,16003885510224296966,0⟩,⟨143347,2237,2414786,16105076491749302713,0⟩,⟨143714,2237,2444005,16205802001652502751,0⟩,⟨144090,2240,2470568,16298439473180670769,0⟩,⟨144423,2240,2497131,16391032936074796338,0⟩,⟨143885,2175,2529007,16494748810297126426,0⟩,⟨144274,2175,2560882,16603515667900648985,0⟩,⟨145142,2181,2624633,16823818811533038918,0⟩,⟨144955,2118,2688384,17039806870514637203,0⟩,⟨145491,2124,2725572,17167449274464381043,0⟩]) (by decide +kernel)
private theorem cvregionupper7_13_7_20 : Coverage 13 7 153000 64246 64246 64246 7 7 922174 1721 11820475032160890848332 2725573 3340156 0 7 :=
  agree (xs:=[⟨145934,2124,2762760,17294638675317929599,0⟩,⟨146949,2132,2837136,17552824603907732072,0⟩,⟨146810,2070,2911512,17802711262578379457,0⟩,⟨147455,2079,2954013,17950166591733125476,0⟩,⟨147951,2079,2996513,18096686268642103736,0⟩,⟨147426,2020,3039014,18239693291352629660,0⟩,⟨147907,2020,3081514,18384066315061405342,0⟩,⟨149051,2030,3166515,18677795132196748708,0⟩,⟨148965,1973,3251516,18965848777435622222,0⟩,⟨150136,1983,3340155,19271470236813666199,0⟩]) (by decide +kernel)
private theorem cvregionupper7_13_7_30 : Coverage 13 7 153000 64246 64246 64246 7 7 922174 1721 11820475032160890848332 3340156 3566481 0 7 :=
  agree (xs:=[⟨150126,1930,3432181,19584061746661666992,0⟩,⟨150870,1940,3482618,19758585754345913227,0⟩,⟨147344,1721,3566480,20029932689435287476,0⟩]) (by decide +kernel)
theorem region_upper_7_13 : RegionPlan 13 7 7 2160000 3566481 :=
  ⟨_,_,_,_,_,card_regionupper7_13,((cvregionupper7_13_7_0.join cvregionupper7_13_7_10).join (cvregionupper7_13_7_20.join cvregionupper7_13_7_30))⟩
private def ns_regionupper7_14 : List Node := unpackNodes 1 0 10 20 64 1 13866420 0xcf12cfa4dcfb5ea0097674658a77d8660047e7da3e9d5f092e751871d1f188645f878a3c9d11e831792f5f33edd42527572c089d000b900070ad99d5b85b2742b6433ed012397968e6a9d546849f6144c51f98afa2755f3099d04a8f07d491057dd5f45675329645e0845acfc4f4509d529e92741c7813ec6ea2cfb1ad4c3ec67f18fb191f73ec6097cfa001830005d610fb166e23ec55fe4fb147883e84e5bcfb129c23ec4674cfb109a93ec3e510fb0e8a63ec35f48fb0c6093e800308000b5933ec28e48fa092b33ec203f8fb062433ec00000fb000003ec00000fb000003ec00000fb1e9a23ec7843cf9 (unpackNodes 1 860 11 21 44 22042 26104039 0xb9aad5e7b9a9cde7b9894de6b9a7a5e7b986ede6b9a51de7b98445e6b9a235e7b98125e6b99ed5e7b97d8de6b99aede7b998bde7b976e5e6b993bde7b9716de6b98dbde7b96ae5e6b98685e7b962ede6b97db5e7b925ede6b07985e7afb175e6af1285e7ae409de7ad391de6ac506de7ab0cdde6a9dd9de7a848b5e6a6b90de7529bd2f3446f22750d73387c3680c9f843a8da75283ed9781ae2d0fc42ae6a74423492740000000041cd5a75 ([]))
private theorem card_regionupper7_14 : RegionCard 14 7 7 153000 64781 988884 1896 12640523435277869313276 := by
  have hp : pageMix 14 7 153000 64781 988884 1896 0 13865929 ns_regionupper7_14=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_14_7_0 : Coverage 14 7 153000 64781 64781 64781 7 7 988884 1896 12640523435277869313276 2280000 2536507 0 7 :=
  agree (xs:=[⟨141778,2233,2294033,15961047662687789699,0⟩,⟨141954,2233,2308066,16009554673547369631,0⟩,⟨142320,2238,2331973,16092671937204027804,0⟩,⟨142621,2238,2355879,16175989745438568145,0⟩,⟨143069,2244,2385098,16278680997219825459,0⟩,⟨143437,2244,2414317,16381116005161185671,0⟩,⟨143875,2249,2443536,16485245936090696704,0⟩,⟨144244,2249,2472755,16588751286656125557,0⟩,⟨143673,2181,2504631,16696608909395837395,0⟩,⟨144063,2181,2536506,16807341538025037822,0⟩]) (by decide +kernel)
private theorem cvregionupper7_14_7_10 : Coverage 14 7 153000 64781 64781 64781 7 7 988884 1896 12640523435277869313276 2536507 3062451 0 7 :=
  agree (xs:=[⟨144635,2189,2573694,16938372946119709392,0⟩,⟨145092,2189,2610882,17069001868393932666,0⟩,⟨145670,2197,2648070,17202665081907509032,0⟩,⟨146128,2197,2685258,17334485688204176701,0⟩,⟨146022,2132,2759634,17587984546694008106,0⟩,⟨146674,2141,2802135,17739568705964498903,0⟩,⟨147184,2141,2844635,17889726981511413414,0⟩,⟨147187,2080,2929636,18182002185159158325,0⟩,⟨148333,2089,3014637,18483259292987969372,0⟩,⟨147882,2031,3062450,18646479295742648665,0⟩]) (by decide +kernel)
private theorem cvregionupper7_14_7_20 : Coverage 14 7 153000 64781 64781 64781 7 7 988884 1896 12640523435277869313276 3062451 3711037 0 7 :=
  agree (xs:=[⟨148427,2031,3110263,18813354350807258312,0⟩,⟨149170,2042,3158076,18984220616161936936,0⟩,⟨149718,2042,3205889,19153238776997858880,0⟩,⟨149762,1986,3301515,19482599136360177183,0⟩,⟨151020,1996,3397141,19822665122996259406,0⟩,⟨150595,1944,3450267,20002891814089778183,0⟩,⟨151175,1944,3503392,20189211017554544338,0⟩,⟨150781,1896,3556247,20373550111576988171,0⟩,⟨151343,1896,3609101,20557257171861167551,0⟩,⟨152596,1904,3711036,20916469968073574448,0⟩]) (by decide +kernel)
private theorem cvregionupper7_14_7_30 : Coverage 14 7 153000 64781 64781 64781 7 7 988884 1896 12640523435277869313276 3711037 3744805 0 7 :=
  agree (xs:=[⟨152787,1896,3744804,21036174650612445639,0⟩]) (by decide +kernel)
theorem region_upper_7_14 : RegionPlan 14 7 7 2280000 3744805 :=
  ⟨_,_,_,_,_,card_regionupper7_14,((cvregionupper7_14_7_0.join cvregionupper7_14_7_10).join (cvregionupper7_14_7_20.join cvregionupper7_14_7_30))⟩
private def ns_regionupper7_15 : List Node := unpackNodes 1 0 10 20 64 1 13630717 0x21611e79847599e4d15c8fb4efda5f607b0e7866f037e4679e47f7f77d9e5f7fd27918a8c1f18f0d9fc7a8b29e122d457b303933f5dbf7a7974ba99e000bb40072adc9e5c06d6782c19a3f1067357c6af349e54cf69f914beb1fd9338a79613eb9e04bb887d4ad1d7ed675fe7933bba5e887c14fe513939e5317fe781d4163f471488fc1b9753f46a808fc19da13f4636ccfc1809f3f45c0e0fc162733f454664fc143263f44c784fc122c43f444470fc1015e3f43bd70fc0df053f4332d8fc0bbd13f42a508fc097db3f421464fc05eec3f400000fc000003f400000fc000003f400000fc1edb43f4793e8fb (unpackNodes 125 111623 11 21 42 22817 26648887 0xad624d75ad41ed74ad40f574ad3fed74ad3ed574ad5d1d75ad3c5d74ad3b0574ad399574ad37f574ad364d74ad53dd75ad326d74ad303d74ad2ddd74ad2b4d74ad47e575ad255574ad21e574ad1e1574ad19e574aa9d3574a4864575a3c3d574a30d7d74a242ad74a1604574a07fd5759f4545749e0335749c9615749af655744626ea7d37b351fd0000000029b5598036f221fd1b2b98fe0dbcb88235fd09fc358609fc ([]))
private theorem card_regionupper7_15 : RegionCard 15 7 7 153000 65194 947067 1921 13140398305612066519065 := by
  have hp : pageMix 15 7 153000 65194 947067 1921 0 13630227 ns_regionupper7_15=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_15_7_0 : Coverage 15 7 153000 65194 65194 65194 7 7 947067 1921 13140398305612066519065 2320000 2612193 0 7 :=
  agree (xs:=[⟨142483,2244,2338594,16328294037593725340,0⟩,⟨142717,2244,2357189,16394081536550297630,0⟩,⟨143167,2250,2386408,16498680553189904468,0⟩,⟨143536,2250,2415627,16602917194857652228,0⟩,⟨143989,2256,2444846,16709005680531485493,0⟩,⟨144358,2256,2474065,16813833150784936665,0⟩,⟨143788,2188,2505941,16923487286617535788,0⟩,⟨144179,2188,2537816,17036063147142231500,0⟩,⟨144739,2195,2575004,17169520651141680206,0⟩,⟨145197,2195,2612192,17302345142496812148,0⟩]) (by decide +kernel)
private theorem cvregionupper7_15_7_10 : Coverage 15 7 153000 65194 65194 65194 7 7 947067 1921 13140398305612066519065 2612193 3154074 0 7 :=
  agree (xs:=[⟨145776,2203,2649380,17438147841351516105,0⟩,⟨146235,2203,2686568,17572145844034292858,0⟩,⟨145764,2139,2729069,17716619748585718039,0⟩,⟨146274,2139,2771569,17867855324876583286,0⟩,⟨147441,2148,2856570,18175670306316789233,0⟩,⟨147024,2088,2904383,18339981970874086983,0⟩,⟨148230,2093,3000009,18682721233874243613,0⟩,⟨148878,2098,3047822,18856700883736308478,0⟩,⟨148497,2041,3100948,19039151046247515040,0⟩,⟨149105,2041,3154073,19228582919084833146,0⟩]) (by decide +kernel)
private theorem cvregionupper7_15_7_20 : Coverage 15 7 153000 65194 65194 65194 7 7 947067 1921 13140398305612066519065 3154074 3923129 0 7 :=
  agree (xs:=[⟨148728,1987,3207199,19416532381802029364,0⟩,⟨149320,1987,3260324,19604266368330075104,0⟩,⟨150715,1998,3366575,19986063889889891788,0⟩,⟨150860,1945,3472826,20360018779368391612,0⟩,⟨151759,1958,3531264,20572853051072826696,0⟩,⟨152401,1958,3589702,20783366932747125455,0⟩,⟨152882,1921,3704392,21189957252132570953,0⟩,⟨154062,1921,3813870,21585652615247637758,0⟩,⟨154651,1921,3868499,21786232473685437119,0⟩,⟨155240,1921,3923128,21987533556465145177,0⟩]) (by decide +kernel)
theorem region_upper_7_15 : RegionPlan 15 7 7 2320000 3923129 :=
  ⟨_,_,_,_,_,card_regionupper7_15,(cvregionupper7_15_7_0.join (cvregionupper7_15_7_10.join cvregionupper7_15_7_20))⟩
private def ns_regionupper7_16 : List Node := unpackNodes 1 0 10 20 64 1 13847435 0x21fa668486d70a10d67a9015048460e11e4284690af80c688008081c60a1201ea685194541fd95a4e047cf84a11287018231069405e4ab684770e5a1000bb40074c92a11c968e842d0504050ae0d826d19ca1553f0e0314eeb2019abee846338da104da10804c3fb8116e2328434e70608898f90152c4ea1137d3e841de2140873b81011c1324046ccd1011a4e940465941011876c4045e0ed01168c0404563e90114a2a4084e22101127ef40445c4d01105f74043d275010e308404344ed010bf3a4042b4150109b3440822019010606d40400001010000040400001010000040400001011f5724047ba3900 (unpackNodes 128 114355 11 21 42 23229 27114850 0xb05be58db05add8db03a558cb058a58db037ed8cb0560d8db054a58db033a58cb051758db0303d8cb04dbd8db04bb58db029fd8cb046fd8db024dd8cb041658db03e3d8db01b458cb036dd8db0132d8cb02de58db0289d8db003558cab874d8da5e59d8ca5358d8da44fb58da330fd8ca22cc58da0c8fd8c9f733d8d9dcced8d472cb28638b60a06000000002a45598537d62a051bb811030dbd688237149a0636650204 ([]))
private theorem card_regionupper7_16 : RegionCard 16 7 7 153000 66369 836970 1841 14243353036280206384883 := by
  have hp : pageMix 16 7 153000 66369 836970 1841 0 13846945 ns_regionupper7_16=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_16_7_0 : Coverage 16 7 153000 66369 66369 66369 7 7 836970 1841 14243353036280206384883 2380000 2754287 0 7 :=
  agree (xs:=[⟨143829,2275,2411626,17211649275902840189,0⟩,⟨144202,2275,2440845,17321264502769217911,0⟩,⟨144660,2281,2470064,17433072184263468433,0⟩,⟨145034,2281,2499283,17543613816939698452,0⟩,⟨144510,2212,2536471,17675620655617811729,0⟩,⟨144971,2212,2573659,17813886777633874185,0⟩,⟨145633,2221,2616160,17975061281317811316,0⟩,⟨146163,2221,2658660,18135283422931218228,0⟩,⟨145770,2157,2706473,18308754036224824129,0⟩,⟨146349,2157,2754286,18486687203823967691,0⟩]) (by decide +kernel)
private theorem cvregionupper7_16_7_10 : Coverage 16 7 153000 66369 66369 66369 7 7 836970 1841 14243353036280206384883 2754287 3572419 0 7 :=
  agree (xs:=[⟨147168,2168,2807412,18688531590518295828,0⟩,⟨147814,2168,2860537,18889112826313945138,0⟩,⟨148092,2108,2966788,19279202109722053362,0⟩,⟨149541,2119,3073039,19684132119118476805,0⟩,⟨149914,2063,3189915,20113080373221207912,0⟩,⟨149671,2010,3253666,20347105058464547669,0⟩,⟨150390,2010,3317416,20584875201102229110,0⟩,⟨151320,2021,3381167,20828081673503366691,0⟩,⟨152043,2021,3444917,21070453747511293814,0⟩,⟨152494,1972,3572418,21539707947764971509,0⟩]) (by decide +kernel)
private theorem cvregionupper7_16_7_20 : Coverage 16 7 153000 66369 66369 66369 7 7 836970 1841 14243353036280206384883 3572419 4101453 0 7 :=
  agree (xs:=[⟨152875,1923,3699919,22010414342157648074,0⟩,⟨153230,1876,3827420,22483300096104866663,0⟩,⟨155011,1891,3964551,23004143289457077340,0⟩,⟨155416,1846,4101452,23509221248099416235,0⟩]) (by decide +kernel)
theorem region_upper_7_16 : RegionPlan 16 7 7 2380000 4101453 :=
  ⟨_,_,_,_,_,card_regionupper7_16,(cvregionupper7_16_7_0.join (cvregionupper7_16_7_10.join cvregionupper7_16_7_20))⟩
private def ns_regionupper7_17 : List Node := unpackNodes 1 0 10 20 64 1 14744282 0xd2a69014f397616097ee866760f8146731c817faf9a1df86068718b5d1fd8dfa2067a954a1d21ea183302a440dd98ee86742e2a1800b600071fcea1dbd22a862bcd040903c998469d9ea1d48f7e04148382098d32a865fedfa1c4aa00804983e819602768632c7a60c84975034f6b8a1d2a26e861c8df40c6e7c5021ac8840867b6502190e4408604d901001770005d0c90216574408559d902147374084dee902127ff4084602502107db4083ddd1020e7b640c357ed020c443404002ec000b3d3408289fd02091034081fd91020685540800001020000040800001020000040800001021f6bd4087c07901 (unpackNodes 1 852 11 21 44 22669 27101960 0xbee63e12bec53611bee2f612bec1ae11bedf2e12bebdae11bedae612beb91611bed5ee12beb3be11bed02e12bead7e11bec97612bea63611bec17e12be9d8611beb80612be932611beac9612be869611be9ea612be771e11be8d6e12be63e611be77ce12be4b7e11be179612b03fd611af1d5e12ad98be11ac1e0e12aa335e115466e30945dcaa870dc6e080379382064507328728f7c9821b65410344175a8743798a860000000042ee5286 ([]))
private theorem card_regionupper7_17 : RegionCard 17 7 7 153000 66622 831650 1645 15004477869569989889448 := by
  have hp : pageMix 17 7 153000 66622 831650 1645 0 14743792 ns_regionupper7_17=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_17_7_0 : Coverage 17 7 153000 66622 66622 66622 7 7 831650 1645 15004477869569989889448 2480000 3022195 0 7 :=
  agree (xs:=[⟨144311,2210,2522814,17766005665771354906,0⟩,⟨144955,2218,2565315,17926723665024170218,0⟩,⟨145484,2218,2607815,18087217589351741668,0⟩,⟨146134,2226,2650316,18251110947185187834,0⟩,⟨146665,2226,2692816,18413773610223562696,0⟩,⟨146357,2164,2745942,18606451721770653674,0⟩,⟨147002,2164,2799067,18807215755489669443,0⟩,⟨146671,2104,2852193,19005631725139626230,0⟩,⟨147298,2104,2905318,19204359708182424270,0⟩,⟨148885,2116,3022194,19649769345993962710,0⟩]) (by decide +kernel)
private theorem cvregionupper7_17_7_10 : Coverage 17 7 153000 66622 66622 66622 7 7 831650 1645 15004477869569989889448 3022195 3957202 0 7 :=
  agree (xs:=[⟨148657,2060,3085945,19884817614661064951,0⟩,⟨149394,2060,3149695,20125356512837722005,0⟩,⟨149290,2014,3213446,20365087878800379003,0⟩,⟨150010,2014,3277196,20604655960212289443,0⟩,⟨151587,2021,3404697,21090929155778322602,0⟩,⟨151988,1969,3532198,21565453275502782319,0⟩,⟨152378,1920,3659699,22042365497239864955,0⟩,⟨153519,1936,3734075,22330070787119859838,0⟩,⟨154327,1936,3808450,22614886057436910121,0⟩,⟨154932,1891,3957201,23170441424304052377,0⟩]) (by decide +kernel)
private theorem cvregionupper7_17_7_20 : Coverage 17 7 153000 66622 66622 66622 7 7 831650 1645 15004477869569989889448 3957202 4279777 0 7 :=
  agree (xs:=[⟨155408,1847,4098433,23697910229674200111,0⟩,⟨156064,1806,4257318,24293484885581256902,0⟩,⟨152385,1645,4279776,24363488146920489506,0⟩]) (by decide +kernel)
theorem region_upper_7_17 : RegionPlan 17 7 7 2480000 4279777 :=
  ⟨_,_,_,_,_,card_regionupper7_17,(cvregionupper7_17_7_0.join (cvregionupper7_17_7_10.join cvregionupper7_17_7_20))⟩
end Aster71.Bevel
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK


open Aster71.Swell Aster71.Bevel

def altStart (b _u : ℕ) : ℕ := 131071*b

def altEnd (b u : ℕ) : ℕ :=
  if u = 5 ∧ b = 15 then 2104000 else
  if u = 6 ∧ b = 2 then 1391000 else
  if u = 6 ∧ b = 3 then 1570000 else
  if u = 6 ∧ b = 4 then 1650000 else
  if u = 6 ∧ b = 5 then 1750000 else
  if u = 6 ∧ b = 6 then 1770000 else
  if u = 6 ∧ b = 7 then 1810000 else
  if u = 6 ∧ b = 8 then 1890000 else
  if u = 6 ∧ b = 9 then 1950000 else
  if u = 6 ∧ b = 10 then 1990000 else
  if u = 6 ∧ b = 11 then 2050000 else
  if u = 6 ∧ b = 12 then 2120000 else
  if u = 6 ∧ b = 13 then 2160000 else
  if u = 6 ∧ b = 14 then 2230000 else
  if u = 6 ∧ b = 15 then 2300000 else
  if u = 6 ∧ b = 16 then 2340000 else
  if u = 6 ∧ b = 17 then 2390000 else
  if u = 7 ∧ b = 9 then 1930000 else
  if u = 7 ∧ b = 10 then 1950000 else
  if u = 7 ∧ b = 11 then 1990000 else
  if u = 7 ∧ b = 12 then 2120000 else
  if u = 7 ∧ b = 13 then 2160000 else
  if u = 7 ∧ b = 14 then 2280000 else
  if u = 7 ∧ b = 15 then 2320000 else
  if u = 7 ∧ b = 16 then 2380000 else
  if u = 7 ∧ b = 17 then 2480000 else
  (b+u)*178324+1

def widthFloor (_b _u : ℕ) : ℕ := 2

theorem regions {b u h : ℕ} (hp : Pending b u h) :
    RegionPlan b u u (altEnd b u) ((b+u)*178324+1) ∧
    (altStart b u = 131071*b ∨ RegionPlan b u u (131071*b) (altStart b u)) ∧
    (widthFloor b u < start u ∨ RegionPlan b u (widthFloor b u) (131071*b) (altEnd b u)) := by
  rcases hp.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩
  · exact ⟨region_upper_5_15, .inl rfl, .inl (by decide +kernel)⟩
  · interval_cases b
    · exact ⟨region_upper_6_2, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_6_3, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_6_4, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_6_5, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_6_6, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_6_7, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_6_8, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_6_9, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_6_10, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_6_11, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_6_12, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_6_13, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_6_14, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_6_15, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_6_16, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_6_17, .inl rfl, .inl (by decide +kernel)⟩
  · interval_cases b
    · exact ⟨region_upper_7_9, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_7_10, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_7_11, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_7_12, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_7_13, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_7_14, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_7_15, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_7_16, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_7_17, .inl rfl, .inl (by decide +kernel)⟩

def measuredWidth (H : Form baseK) : ℕ :=
  Banner.width (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H)

/-- An unresolved prime must lie in a specific half-open altitude interval
and exceed the certified width threshold for its total degree and index. -/
def Inside (H : Form baseK) (h : ℕ) : Prop :=
  Pending H.totalDegree (Raw.index H) h ∧
  altStart H.totalDegree (Raw.index H) ≤ altitude (131071+h) H ∧
  altitude (131071+h) H < altEnd H.totalDegree (Raw.index H) ∧
  widthFloor H.totalDegree (Raw.index H) < measuredWidth H

def Interior : Prop :=
  ∀ {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK} {R H : Form baseK},
    Swell.Trace embedK f D S → Inlet embedK f R extK → PrimeCase f (sitesK f) R H →
      Inside H D.natDegree → False

theorem inside_of_trace {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK}
    {R H : Form baseK} (τ : Swell.Trace embedK f D S) (g : Inlet embedK f R extK)
    (hh : PrimeCase f (sitesK f) R H) : Inside H D.natDegree := by
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  have hu := (Swell.bounds hh.band).2.2.2.1
  have hp := pending_of_trace τ g hh
  obtain ⟨upper,lower,width⟩ := regions hp
  let d := 131071+D.natDegree
  have hd : d ≤ 132078 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hm := altitude_degree d hh.prime.ne_zero
  have hlo : 131071*H.totalDegree ≤ altitude d H :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm
  have htop : altitude d H < (H.totalDegree+Raw.index H)*178324+1 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g (Nat.le_of_succ_le he) hd τ.fits).le
  have hq : measuredWidth H ≤ Raw.index H :=
    (Banner.width_bound _).trans hh.full.index.le
  have hx : altitude d H < altEnd H.totalDegree (Raw.index H) := by
    by_contra! his
    exact τ.haltRegion g hh hu upper hq his htop
  refine ⟨hp,?_,hx,?_⟩
  · rcases lower with eq | plan
    · rw [eq]
      exact hlo
    by_contra! hy
    exact τ.haltRegion g hh hu plan hq hlo hy
  · rcases width with hs | plan
    · exact hs.trans_le (full_width hh hu)
    by_contra! hw
    exact τ.haltRegion g hh hu plan hw hlo hx

theorem remaining_of_interior (done : Interior) : Remaining := by
  intro f D S R H τ g hh _
  exact done τ g hh (inside_of_trace τ g hh)

end Peak7114Low
end
end
