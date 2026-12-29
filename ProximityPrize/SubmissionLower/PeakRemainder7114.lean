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
def cutoff (b u : ℕ) : ℕ :=
  if u = 5 ∧ b = 15 then 960 else
  if u = 6 ∧ b = 2 then 810 else
  if u = 6 ∧ b = 3 then 830 else
  if u = 6 ∧ b = 4 then 780 else
  if u = 6 ∧ b = 5 then 765 else
  if u = 6 ∧ b = 6 then 745 else
  if u = 6 ∧ b = 7 then 730 else
  if u = 6 ∧ b = 8 then 705 else
  if u = 6 ∧ b = 9 then 705 else
  if u = 6 ∧ b = 10 then 700 else
  if u = 6 ∧ b = 11 then 715 else
  if u = 6 ∧ b = 12 then 715 else
  if u = 6 ∧ b = 13 then 735 else
  if u = 6 ∧ b = 14 then 740 else
  if u = 6 ∧ b = 15 then 770 else
  if u = 6 ∧ b = 16 then 805 else
  if u = 6 ∧ b = 17 then 900 else
  if u = 7 ∧ b = 9 then 965 else
  if u = 7 ∧ b = 10 then 945 else
  if u = 7 ∧ b = 11 then 915 else
  if u = 7 ∧ b = 12 then 910 else
  if u = 7 ∧ b = 13 then 885 else
  if u = 7 ∧ b = 14 then 890 else
  if u = 7 ∧ b = 15 then 915 else
  if u = 7 ∧ b = 16 then 905 else
  if u = 7 ∧ b = 17 then 940 else
  0

def Pending (b u h : ℕ) : Prop :=
  700 < h ∧ cutoff b u < h ∧
    ((u = 5 ∧ b = 15) ∨ (u = 6 ∧ 2 ≤ b ∧ b ≤ 17) ∨ (u = 7 ∧ 9 ≤ b ∧ b ≤ 17))

def Discharged (b u h : ℕ) : Prop :=
  AtHeight b u h ∨ ∃ U, 0 < U ∧ U ≤ 1007 ∧ h ≤ U ∧ LocalAt U b u h

theorem isolate {b u h : ℕ} (hm : h ≤ 1007) (hc : Outstanding b u) :
    Discharged b u h ∨ Pending b u h := by
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩
  · by_cases hh : h ≤ 960
    · exact Or.inl (.inl (short_5_15.apply (by decide) hh))
    · exact Or.inr ⟨by omega, by change 960 < h; omega, by decide +kernel⟩
  · interval_cases b
    · by_cases hh : h ≤ 810
      · exact Or.inl (.inr ⟨810,by decide,by decide,hh,short_6_2.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 810 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 830
      · exact Or.inl (.inr ⟨830,by decide,by decide,hh,short_6_3.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 830 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 780
      · exact Or.inl (.inr ⟨780,by decide,by decide,hh,short_6_4.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 780 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 765
      · exact Or.inl (.inr ⟨765,by decide,by decide,hh,short_6_5.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 765 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 745
      · exact Or.inl (.inr ⟨745,by decide,by decide,hh,short_6_6.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 745 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 730
      · exact Or.inl (.inr ⟨730,by decide,by decide,hh,short_6_7.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 730 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 705
      · exact Or.inl (.inr ⟨705,by decide,by decide,hh,short_6_8.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 705 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 705
      · exact Or.inl (.inr ⟨705,by decide,by decide,hh,short_6_9.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 705 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 700
      · exact Or.inl (.inr ⟨700,by decide,by decide,hh,short_6_10.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 700 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 715
      · exact Or.inl (.inr ⟨715,by decide,by decide,hh,short_6_11.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 715 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 715
      · exact Or.inl (.inr ⟨715,by decide,by decide,hh,short_6_12.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 715 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 735
      · exact Or.inl (.inr ⟨735,by decide,by decide,hh,short_6_13.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 735 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 740
      · exact Or.inl (.inr ⟨740,by decide,by decide,hh,short_6_14.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 740 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 770
      · exact Or.inl (.inr ⟨770,by decide,by decide,hh,short_6_15.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 770 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 805
      · exact Or.inl (.inr ⟨805,by decide,by decide,hh,short_6_16.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 805 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 900
      · exact Or.inl (.inr ⟨900,by decide,by decide,hh,short_6_17.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 900 < h; omega, by decide +kernel⟩
  · interval_cases b
    · by_cases hh : h ≤ 965
      · exact Or.inl (.inr ⟨965,by decide,by decide,hh,short_7_9.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 965 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 945
      · exact Or.inl (.inr ⟨945,by decide,by decide,hh,short_7_10.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 945 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 915
      · exact Or.inl (.inr ⟨915,by decide,by decide,hh,short_7_11.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 915 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 910
      · exact Or.inl (.inr ⟨910,by decide,by decide,hh,short_7_12.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 910 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 885
      · exact Or.inl (.inr ⟨885,by decide,by decide,hh,short_7_13.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 885 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 890
      · exact Or.inl (.inr ⟨890,by decide,by decide,hh,short_7_14.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 890 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 915
      · exact Or.inl (.inr ⟨915,by decide,by decide,hh,short_7_15.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 915 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 905
      · exact Or.inl (.inr ⟨905,by decide,by decide,hh,short_7_16.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 905 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 940
      · exact Or.inl (.inl (short_7_17.apply (by decide) hh))
      · exact Or.inr ⟨by omega, by change 940 < h; omega, by decide +kernel⟩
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
  · exact (τ.haltB g hh hu hp).elim
  rcases isolate τ.short hp with hr | hr
  · rcases hr with hr | ⟨U,hU,hlim,ht,hp⟩
    · exact (τ.haltAtHeight g hh hu hr).elim
    let _ : NeZero U := ⟨hU.ne'⟩
    exact (τ.haltLocal hlim ht g hh hu hp).elim
  exact hr

theorem finish (close : Remaining) : PrimeExclusion := by
  intro f D S R H τ g hh
  exact close τ g hh (pending_of_trace τ g hh)

theorem short_closed : PrimeBelow 700 := by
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
private def ns_regionupper5_15 : List Node := unpackNodes 101 285 1 16 26 1 9158161 0xc1bd5cb8ac45d5152a0314bd2a3c350cd27db33a7a9b0a4c6a25a7128c3922447f26369116c2891cc36ba1241049180007ded3830c (unpackNodes 50 21164 10 20 78 2652 9594125 0x22d166338aca58ca2a1ea328a40f8ca27d823289a658ca2546e3288f788ca225de328830f8ca1f0da32874e38ca1b42e32864a08ca16e5632851db8ca12bda3383c0c8ca0bf4632822968ca050ee32804a58c9fcebe327e1328c9f340a327b6ee8c9e7af2327842e8c9d9bf232746d58c9c8d86326fc378c8d1f39012a2de334103a4002070b26ca481ccd1657719c343ac3427fb13349d7accd26bba33498458cd0bef30d0511786724a683346efb09a02fbc0048c6f4cd2249a3340a7d80119a49268822a8cd1103d19c25b9c341ea5d33476928cd1c9953346e0e4cd0797a0d03683c6719386334491849a0091d0045b088cd1576d33400000010ef5d2684afeccd0881019c0ea28340fdea334397c0cd023850d007e343401b8a0d005e0034 ([]))
private theorem card_regionupper5_15 : RegionCard 15 5 5 153000 73448 1192527 2398 6508084679365556861929 := by
  have hp : pageMix 15 5 153000 73448 1192527 2398 0 9157669 ns_regionupper5_15=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper5_15_0 : Coverage 15 5 153000 73448 73448 73448 5 5 1192527 2398 6508084679365556861929 2044000 3305728 0 5 :=
  agree (xs:=[⟨149329,3117,2062593,16872364919226828937,0⟩,⟨150181,3126,2105094,17082274097687266701,0⟩,⟨149824,2993,2179470,17434431820535649625,0⟩,⟨152348,3022,2306971,18060769943902333850,0⟩,⟨152923,2908,2434472,18669762617625088072,0⟩,⟨155865,2943,2583223,19417428287822506142,0⟩,⟨157149,2846,2753224,20236108570874622924,0⟩,⟨158330,2754,2923225,21054322561425162248,0⟩,⟨159849,2673,3114476,21981545894612501726,0⟩,⟨161287,2597,3305727,22908540894697672434,0⟩]) (by decide +kernel)
private theorem cvregionupper5_15_10 : Coverage 15 5 153000 73448 73448 73448 5 5 1192527 2398 6508084679365556861929 3305728 3566681 0 5 :=
  agree (xs:=[⟨160477,2413,3501442,23822500629404369487,0⟩,⟨161603,2425,3566680,24145483848200381171,0⟩]) (by decide +kernel)
theorem region_upper_5_15 : RegionPlan 15 5 5 2044000 3566681 :=
  ⟨_,_,_,_,_,card_regionupper5_15,(cvregionupper5_15_0.join cvregionupper5_15_10)⟩
private def ns_regionupper6_2 : List Node := unpackNodes 201 1945 2 17 26 1 8787164 0x5d6adb47735bd469cb8d02159928b23c3629b2c16557afdae72f9ab6eb149d5a272a32d52396a00ad372a25c4a494288dee1129e212a740000e8878 (unpackNodes 1 909 11 21 79 5253 10264101 0x94fb34bc94db8cbb94fad4bc94db2cbb94fa6cbc94dab4bb94f9f4bc94da34bb94f964bc94d99cbb94f8bcbc94082cbb926034bc921cf4bb921474bc91cae4bb91bb3cbc9169d4bb915134bc90f5f4bb90d1fcbc906a14bb903784bc8fbf44bb8f5b74bb8f0a24bc8e6efcbb8e005cbc8d4374bb8cacb4bc8bc104bb8af21cbc44f87a5d395a51f90b3888632db2299438cd61f821ec312e168740c9384e21f83807d1f80000000037bc61f8376bb1f8160220c920f6892e36b7f9f82b78f1930ad9f06535e799f8357321f80a8b18642a4dc193346d21f81f23592e14b428ca333971f8328bd9f831cf11f83101b1f8134ba8c91cd2192f2f2d81f824f9d993090d20642d00e1f82bc3b1f80881686421e0c19428eea9f817c0312e0f75b8c9259129f823a8a9f80db190ca0d4868c90cee00c90c90d0c9 ([]))
private theorem card_regionupper6_2 : RegionCard 2 6 6 153000 60624 496520 2014 5220784267768009762055 := by
  have hp : pageMix 2 6 153000 60624 496520 2014 0 8786671 ns_regionupper6_2=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_2_0 : Coverage 2 6 153000 60624 60624 60624 6 6 496520 2014 5220784267768009762055 1387000 1426673 0 6 :=
  agree (xs:=[⟨128691,2014,1390099,10263349894238290486,0⟩,⟨128794,2014,1399243,10282541793197635659,0⟩,⟨129104,2014,1426672,10340401531395160759,0⟩]) (by decide +kernel)
theorem region_upper_6_2 : RegionPlan 2 6 6 1387000 1426673 :=
  ⟨_,_,_,_,_,card_regionupper6_2,cvregionupper6_2_0⟩
private def ns_regionlower6_2 : List Node := unpackNodes 1 337 8 17 32 1 8558987 0x5728ec6a5bf6348d7b19f46d8cc926c000c801292cb18f0b58c4af6c60e4562fca8b276e3580000001c57562d620b164a558af0eac55de562a176b149e458a17a6c4f107646997b12da0589331ac47c61622f81b1105e588479ec4060d639d86b0 (unpackNodes 1 786 11 21 76 5343 10114165 0x834b642c834b342c834afc2c834acc2c832b1c2b834a542c8233cc2c811cd42c8101fc2c80c65c2b80c6542c80a50c2c8081342c803bb42b8030942c80031c2c7fd1ac2c7f9be42c7f42a42b7f20e42c7eda542c7e8cac2c7e18c42b7dd8342c7d6ed42c7cf9642c7c76042c7bc4d42b7b3c3c2c7a7fcc2c79a9542c78975c2b3c11ca1731bde9bd0999c85627b73965312e59bc1d3e390913b4b0b330ac09bc304881bb00034000303371bd2fc5c9bc12d9a0b01c7c010b2f1061bc253ed162096f185a2e3f69bc2dcb49bc08ec1857246399652cc761bc1a75d10911a7f0b22bb2a9bd2ad7b9bb000000002a3981bc2973e1bc1033a0b01869090c27b601bc1ef6416207ac885925c161bd248571bc070058571c2ea164220301bd138f59090cd3d8b21eeb89bc1d3cc9bc ([]))
private theorem card_regionlower6_2 : RegionCard 2 6 6 153000 53439 496520 2014 3756697438132779955299 := by
  have hp : pageMix 2 6 153000 53439 496520 2014 0 8558494 ns_regionlower6_2=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionlower6_2_0 : Coverage 2 6 153000 53439 53439 53439 6 6 496520 2014 3756697438132779955299 262142 461530 0 6 :=
  agree (xs:=[⟨120027,3021,399849,5983097611415830209,0⟩,⟨120687,3000,442254,6070660829050899328,0⟩,⟨120910,3000,455505,6098637466762692708,0⟩,⟨120987,3000,460023,6108313289042019128,0⟩,⟨121009,3000,461340,6111079291323604697,0⟩,⟨121012,3000,461529,6111456524459387212,0⟩]) (by decide +kernel)
theorem region_lower_6_2 : RegionPlan 2 6 6 262142 461530 :=
  ⟨_,_,_,_,_,card_regionlower6_2,cvregionlower6_2_0⟩
private def ns_regionupper6_3 : List Node := unpackNodes 211 0 2 17 26 1 7514233 0x76489e6b4dbedcb5f7368006c7d7d7d026daa956cd6a43f5352ea429742e857bf94e26f998d72d7d24f86c872e4e07f161462011c27c380c2b00000 (unpackNodes 1 872 11 21 80 5533 9273270 0x9cfc4cfd9cdcbcfc9cdcacfc9cdc9cfc9cdc84fc9cdc6cfc9cdc54fc9cdc34fc9c1c34fc9b5504fc9b4124fc9b2bacfc9b148cfc9afb7cfc9ae05cfc9ac2dcfc9aa2ccfc9a7fc4fc9a5974fc9a2f6cfc9a012cfc99ce24fc9995acfc9956dcfc9910ecfc98c28cfc986a84fc98071cfc97964cfc9715acfc968224fc95d7ecfc4aa5127e3e160a140c2098683194c1aa3da6521324b9713d18a468d53d488a133cf70a12000228003cdc62133c9ffa13180660d3243d313f3c1862132fc631a80beab86a3b7972133b1fa2130ba680692efc11a93a532a1322b6f93e172830d5395eca1338b78a12000000003838da13378f5a1315e070d320d8813f360542132a7eb9a80a85f86a34216a133306721309f0506927bfd1a9306c2a131c45113e128420d42d2f42132b47a21310aea8d41053c0d40ff4f0d40f9200d4 ([]))
private theorem card_regionupper6_3 : RegionCard 3 6 6 153000 63851 729035 2280 6041059567677131759737 := by
  have hp : pageMix 3 6 153000 63851 729035 2280 0 7419412 ns_regionupper6_3=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_3_0 : Coverage 3 6 153000 63851 63851 63851 6 6 729035 2280 6041059567677131759737 1482000 1499407 0 6 :=
  agree (xs:=[⟨137221,2885,1483440,11665081211881216595,0⟩,⟨137244,2885,1484865,11669903114089560923,0⟩,⟨137268,2885,1486390,11674935606829140809,0⟩,⟨137303,2886,1488012,11680432429225511995,0⟩,⟨137329,2886,1489612,11685842641406614844,0⟩,⟨137358,2886,1491416,11691927370968516371,0⟩,⟨137396,2887,1493191,11698077624951895408,0⟩,⟨137428,2887,1495157,11704730862037435679,0⟩,⟨137462,2887,1497303,11711869924818530773,0⟩,⟨137505,2888,1499406,11719059331094830637,0⟩]) (by decide +kernel)
private theorem cvregionupper6_3_10 : Coverage 3 6 153000 63851 63851 63851 6 6 729035 2280 6041059567677131759737 1499407 1523849 0 6 :=
  agree (xs:=[⟨137542,2888,1501674,11726784171073559882,0⟩,⟨137578,2888,1503894,11734349526359914160,0⟩,⟨137625,2889,1506264,11742345259203839503,0⟩,⟨137662,2889,1508578,11750117595477969377,0⟩,⟨137711,2890,1511026,11758574076377423224,0⟩,⟨137753,2890,1513596,11767368026400555919,0⟩,⟨137793,2890,1516096,11775786911919684929,0⟩,⟨137841,2891,1518527,11783997873898673426,0⟩,⟨137885,2891,1521230,11793264541695168700,0⟩,⟨137936,2892,1523848,11802112980081885937,0⟩]) (by decide +kernel)
private theorem cvregionupper6_3_20 : Coverage 3 6 153000 63851 63851 63851 6 6 729035 2280 6041059567677131759737 1523849 1549181 0 6 :=
  agree (xs:=[⟨137977,2892,1526385,11810753549079971033,0⟩,⟨138031,2893,1529149,11820248423570256559,0⟩,⟨138074,2893,1531816,11829308515732410283,0⟩,⟨138125,2894,1534389,11838193367363107238,0⟩,⟨138165,2894,1536871,11846609842125157493,0⟩,⟨138217,2895,1539533,11855732269076540667,0⟩,⟨138259,2895,1542091,11864555804068185581,0⟩,⟨138299,2895,1544549,11873005063827069001,0⟩,⟨138346,2896,1546911,11881034289002575436,0⟩,⟨138383,2896,1549180,11888854490491869343,0⟩]) (by decide +kernel)
private theorem cvregionupper6_3_30 : Coverage 3 6 153000 63851 63851 63851 6 6 729035 2280 6041059567677131759737 1549181 1605007 0 6 :=
  agree (xs:=[⟨138427,2897,1551361,11896281273736959534,0⟩,⟨138465,2897,1553666,11904290103435194171,0⟩,⟨138501,2897,1555872,11911905392170248317,0⟩,⟨138544,2898,1557983,11919099551628112466,0⟩,⟨138279,2865,1560003,11925872247585366626,0⟩,⟨133061,2280,1564222,11935822670301379717,0⟩,⟨133191,2280,1574418,11963363837631626807,0⟩,⟨133485,2280,1597359,12025750324940123459,0⟩,⟨133583,2280,1605006,12046576851964741249,0⟩]) (by decide +kernel)
theorem region_upper_6_3 : RegionPlan 3 6 6 1482000 1605007 :=
  ⟨_,_,_,_,_,card_regionupper6_3,((cvregionupper6_3_0.join cvregionupper6_3_10).join (cvregionupper6_3_20.join cvregionupper6_3_30))⟩
end Aster71.Bevel
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_regionlower6_3 : List Node := unpackNodes 181 0 2 17 24 1 7258026 0x15bbd69e5ad08dd9b4152700631aac29117da82ed3c9b862b30855dddaab015358b2223d3b7ea652c4a6509050e174121c0a400f280000 (unpackNodes 1 515 11 21 82 4372 8416211 0x8669244585ae9c44851374448525444584f7cc4484e8944484d8544484e6044584b4444484a03c4484a9c44584738444845a8444843f744484411c458402544483dfbc4483d8cc458390ac4483636c448331b4448319844582be2444827ad444822fe44481fa7c45817df4448113f44480b9fc45801324447f76e4447ec30c443f1c2a22346f01c70a64f05a29d0616c33fbd1c61f13c11014c5d0b63399d9c63363b1c6000cc800332969c6330779c71441b0b51e55b910327b49c72810996b09efe85a31d7f1c7316041c609c7805a2740d96c3090e9c61ce5a9101340d8b62fb639c72f0fc1c62e9159c72dd029c6121758b51b0b01112c5011c622d2396b08a9585b2a8039c6298bf9c7081b305a2022996b271ef9c716bbb9100ed738b5242d21c7226731c60d4900b60ce728b50c9558b50c4088b50be8a8b50b8db8b500000000 ([]))
private theorem card_regionlower6_3 : RegionCard 3 6 6 153000 54664 729035 2280 3979562880072121327138 := by
  have hp : pageMix 3 6 153000 54664 729035 2280 0 7166443 ns_regionlower6_3=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionlower6_3_0 : Coverage 3 6 153000 54664 54664 54664 6 6 729035 2280 3979562880072121327138 393213 434406 0 6 :=
  agree (xs:=[⟨121278,3070,434405,6357144043008460407,0⟩]) (by decide +kernel)
theorem region_lower_6_3 : RegionPlan 3 6 6 393213 434406 :=
  ⟨_,_,_,_,_,card_regionlower6_3,cvregionlower6_3_0⟩
private def ns_regionupper6_4 : List Node := unpackNodes 217 0 2 18 26 1 6365392 0x89e8d86681834ee7ed197abc9767357276a6d36968469631d95e25a581795241d4c8a245e853f6f538c45322162addd23b311c661151160d7490434d00000 (unpackNodes 109 90798 11 21 78 5674 8481892 0x95f16cb195f164b195d1dcb095f144b195f13cb195d1acb095f10cb195f0fcb195d174b095f0ccb195f0bcb195d11cb095f084b195d0e4b095f034b195f014b195d074b095efb4b1944c7cb193ef3cb093ed84b193c92cb19381fcb093743cb1932354b0930a4cb192cb34b1926514b09232b4b191d5f4b1914cacb090efb4b142b88a2235a859b501d3d80028a22148354e31b41b7cf0da0eb8c86e352759b534e2d9b434d759b534aa69b50e51386d1af568da344531b52758c947019da80133b011b4338979b50162300026c7594832d051b419e3a0da0d9aa06e3230c1b531a709b4314a99b530c421b50ca7086d185628da2f8731b52332a947008388012dde31b42d0b89b50000000020e969482ab551b414a700db09b8606d27eab9b5261281b4081f106e07b2406d0757606d070c886e ([]))
private theorem card_regionupper6_4 : RegionCard 4 6 6 153000 65482 516137 1801 6596664677280571559465 := by
  have hp : pageMix 4 6 153000 65482 516137 1801 0 6285064 ns_regionupper6_4=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_4_0 : Coverage 4 6 153000 65482 65482 65482 6 6 516137 1801 6596664677280571559465 1597000 1628881 0 6 :=
  agree (xs:=[⟨138583,2831,1598455,12668821700213469970,0⟩,⟨138612,2831,1600261,12675298819359338846,0⟩,⟨138655,2832,1602407,12682877251295267317,0⟩,⟨138694,2832,1604881,12691581672238920448,0⟩,⟨138748,2833,1607670,12701628429596401302,0⟩,⟨138802,2833,1611101,12713697129896914651,0⟩,⟨138871,2834,1614801,12727095513234505062,0⟩,⟨138943,2835,1618751,12741178824681546520,0⟩,⟨139014,2835,1623252,12757125403029754795,0⟩,⟨139113,2836,1628880,12777278018339591379,0⟩]) (by decide +kernel)
private theorem cvregionupper6_4_10 : Coverage 4 6 153000 65482 65482 65482 6 6 516137 1801 6596664677280571559465 1628881 1718125 0 6 :=
  agree (xs:=[⟨139228,2838,1634913,12798922913967464268,0⟩,⟨139348,2839,1641871,12823800605416853844,0⟩,⟨139481,2840,1649607,12851667079695416659,0⟩,⟨139633,2842,1657966,12881703804182729870,0⟩,⟨139783,2843,1666781,12913496600661779379,0⟩,⟨139948,2845,1675887,12946509176032816171,0⟩,⟨140128,2847,1685961,12982978633427109971,0⟩,⟨140318,2849,1696612,13021775310698206246,0⟩,⟨140511,2851,1707453,13061307097577707539,0⟩,⟨140701,2853,1718124,13100202767013080519,0⟩]) (by decide +kernel)
private theorem cvregionupper6_4_20 : Coverage 4 6 153000 65482 65482 65482 6 6 516137 1801 6596664677280571559465 1718125 1783341 0 6 :=
  agree (xs:=[⟨140900,2855,1729333,13141210349072419678,0⟩,⟨141096,2857,1740303,13181583188052688506,0⟩,⟨130783,1801,1767201,13238330255612991679,0⟩,⟨130946,1801,1783340,13275834420950649971,0⟩]) (by decide +kernel)
theorem region_upper_6_4 : RegionPlan 4 6 6 1597000 1783341 :=
  ⟨_,_,_,_,_,card_regionupper6_4,(cvregionupper6_4_0.join (cvregionupper6_4_10.join cvregionupper6_4_20))⟩
private def ns_regionupper6_5 : List Node := unpackNodes 216 2084 2 17 26 1 9444625 0x64529c2b3d757a6ce06d60a1a47433947655474633d84072f6f45cb04b4ef561454af305390ea267d3b3ca631e49fdf0ef2513fa2140440000f050c (unpackNodes 1 815 11 21 80 5646 11031279 0xa02bb517a00bf516a00bad16a00b6516a00b0d16a00ab516a029cd17a009ed16a0098516a0090d16a0088516a007fd16a026dd17a006c516a0060d16a0054d16a0047516a00385169ce5a5179bddfd169b967d169b47bd169af0a5169a902d169a24cd1699cb251799269516988f751697e4951697229d1696453516956475174a3a228b3d913a1e0c23986b3119e1b23d18ea1e2467e144185558d93c8ff21e3c27e21d0002e8003bf34a1e3b9c6a1e178d90d7239829463adafa1e2e9cb1b00bb8f86d39faf21e397d921e0b4b086b2d9199b238638a1e216ac144164098d93718b21e36444a1d000000003592921e34b5721e14a670d71f04a94632bdf21e27a531b009e0c06d3066b21e2f11321e0906f86a247bf9b32c057a1e197d094410b330d92866321e2646d21d0eb848d90e4898d80de790d80d8370d8 ([]))
private theorem card_regionupper6_5 : RegionCard 5 6 6 153000 65158 1047912 1811 7162309744535215048698 := by
  have hp : pageMix 5 6 153000 65158 1047912 1811 0 9444133 ns_regionupper6_5=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_5_0 : Coverage 5 6 153000 65158 65158 65158 6 6 1047912 1811 7162309744535215048698 1624000 1654978 0 6 :=
  agree (xs:=[⟨138920,2821,1625648,12642978707921697716,0⟩,⟨138961,2822,1627617,12650012345922264671,0⟩,⟨138997,2822,1629900,12658029955253057370,0⟩,⟨139047,2823,1632492,12667123337522006569,0⟩,⟨139093,2823,1635385,12677361052758237889,0⟩,⟨139153,2824,1638572,12688693145393104211,0⟩,⟨139208,2824,1642043,12700980605892509588,0⟩,⟨139277,2825,1645789,12714286364785998978,0⟩,⟨139355,2826,1650108,12729653091528737503,0⟩,⟨139432,2826,1654977,12746925310980548220,0⟩]) (by decide +kernel)
private theorem cvregionupper6_5_10 : Coverage 5 6 153000 65158 65158 65158 6 6 1047912 1811 7162309744535215048698 1654978 1724079 0 6 :=
  agree (xs:=[⟨139527,2827,1660369,12766090432049872150,0⟩,⟨139630,2828,1666254,12787073779856202596,0⟩,⟨139740,2829,1672601,12809653338311339546,0⟩,⟨139867,2831,1679376,12833868827023491078,0⟩,⟨139991,2832,1686543,12859615824883634042,0⟩,⟨140120,2833,1694066,12886553773594399151,0⟩,⟨140246,2834,1701383,12912836175756610505,0⟩,⟨140379,2836,1708501,12938461177134420319,0⟩,⟨140515,2837,1716413,12967060098959992467,0⟩,⟨140647,2838,1724078,12994777091454874288,0⟩]) (by decide +kernel)
private theorem cvregionupper6_5_20 : Coverage 5 6 153000 65158 65158 65158 6 6 1047912 1811 7162309744535215048698 1724079 1851012 0 6 :=
  agree (xs:=[⟨140785,2840,1731503,13021609583245730417,0⟩,⟨140909,2841,1738696,13047555096494665979,0⟩,⟨139827,2721,1746536,13074434314962755560,0⟩,⟨139989,2723,1755780,13106811886893114674,0⟩,⟨140181,2725,1767040,13146075582039462137,0⟩,⟨140411,2727,1780725,13194081588663335429,0⟩,⟨140680,2730,1796275,13248807273343230128,0⟩,⟨140948,2733,1811781,13303399031483459591,0⟩,⟨141267,2736,1830518,13369815855092633003,0⟩,⟨141624,2740,1851011,13442826537455808095,0⟩]) (by decide +kernel)
private theorem cvregionupper6_5_30 : Coverage 5 6 153000 65158 65158 65158 6 6 1047912 1811 7162309744535215048698 1851012 1961675 0 6 :=
  agree (xs:=[⟨141975,2743,1871760,13517058862886746549,0⟩,⟨142365,2747,1894239,13598085883867755090,0⟩,⟨142734,2751,1915312,13674378271519098773,0⟩,⟨132757,1815,1947185,13749433515088560319,0⟩,⟨132860,1811,1961674,13784076895223258281,0⟩]) (by decide +kernel)
theorem region_upper_6_5 : RegionPlan 5 6 6 1624000 1961675 :=
  ⟨_,_,_,_,_,card_regionupper6_5,((cvregionupper6_5_0.join cvregionupper6_5_10).join (cvregionupper6_5_20.join cvregionupper6_5_30))⟩
private def ns_regionupper6_6 : List Node := unpackNodes 1 396 8 17 32 1 8866419 0x7dd4b6fd6bbb7defbdbe914edf13976f6e5fb7a905dbcd31ede2d336ef77db76bb9dbacd8ed0000002949bb738e9db92e26d453976e0469b6ef1edb6dd26db1f2f6d6737b69f19db4525ed9d4e76cbfdbb64a6bdb1a5fed87bcb6c1217b7aba5d9 (unpackNodes 1 837 11 21 75 7147 11407116 0xa2239d27a2235d27a2232527a2037526a2229d27a2225d27a2029526a221b527a2215d27a2018526a2208d27a2202527a21f9d27a1ffa526a21e8d27a21de527a1fdc526a21c7527a21ba527a097cd269e3c45279df6e5279daa3d279d36a5269cf67d279c8ca5279bf795269b9015279af895279a2e5d2699874d2798a4b5274be572933f053a250c7f906d323751b73e995225254b614818f848dc3e1e22253dbd22240002a0003d90c2253d25aa241859e8db2479b9493c92c225300dd1b60c08986e3bc67a253b53ba250b9e886c2f1eb9b83a356a2422ad394916f6c0db391e9a2538568a240000000037b2d22536e35225158d28da2058d94a35073a25298b79b60a38886d32caca2531814a2509a7586d265589b72e88ca251afcf14811bbf8dc2af24a25 ([]))
private theorem card_regionupper6_6 : RegionCard 6 6 6 153000 65985 952101 1748 7608291111695238462331 := by
  have hp : pageMix 6 6 153000 65985 952101 1748 0 8865927 ns_regionupper6_6=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_6_0 : Coverage 6 6 153000 65985 65985 65985 6 6 952101 1748 7608291111695238462331 1717000 1735270 0 6 :=
  agree (xs:=[⟨140780,2860,1718826,13308083097910640610,0⟩,⟨140810,2860,1720653,13315071323281001930,0⟩,⟨140849,2861,1722480,13321828130915622522,0⟩,⟨140878,2861,1724307,13328586435067450854,0⟩,⟨140907,2861,1726134,13335346234967120677,0⟩,⟨140947,2862,1727961,13342340704598557988,0⟩,⟨140976,2862,1729788,13349103545192871642,0⟩,⟨141005,2862,1731615,13355867879194986337,0⟩,⟨141045,2863,1733442,13362867036811904838,0⟩,⟨141074,2863,1735269,13369634406739610174,0⟩]) (by decide +kernel)
private theorem cvregionupper6_6_10 : Coverage 6 6 153000 65985 65985 65985 6 6 952101 1748 7608291111695238462331 1735270 1780598 0 6 :=
  agree (xs:=[⟨141101,2863,1736930,13375936401873904280,0⟩,⟨140118,2762,1738757,13382239688870340314,0⟩,⟨139944,2741,1741082,13390646080012485794,0⟩,⟨139995,2742,1743739,13400222819490404878,0⟩,⟨140051,2742,1747392,13413308047731386880,0⟩,⟨140122,2743,1751377,13427567905252337890,0⟩,⟨140214,2744,1756690,13446747241157604714,0⟩,⟨140327,2745,1763331,13470855147354491632,0⟩,⟨140470,2747,1771300,13499668646836332090,0⟩,⟨140623,2748,1780597,13533200644191230592,0⟩]) (by decide +kernel)
private theorem cvregionupper6_6_20 : Coverage 6 6 153000 65985 65985 65985 6 6 952101 1748 7608291111695238462331 1780598 1964658 0 6 :=
  agree (xs:=[⟨140828,2750,1792551,13576643586927071124,0⟩,⟨141064,2753,1805833,13625068492938786294,0⟩,⟨141327,2755,1821497,13682371459838668908,0⟩,⟨141628,2758,1838915,13746359279625209869,0⟩,⟨141962,2762,1857734,13815752467130235290,0⟩,⟨142302,2765,1877582,13889355892748440685,0⟩,⟨142663,2769,1898084,13965539661394251598,0⟩,⟨143030,2773,1918875,14043345327312023165,0⟩,⟨142083,2659,1939606,14117464126652202810,0⟩,⟨142502,2663,1964657,14208219810082862013,0⟩]) (by decide +kernel)
private theorem cvregionupper6_6_30 : Coverage 6 6 153000 65985 65985 65985 6 6 952101 1748 7608291111695238462331 1964658 2140009 0 6 :=
  agree (xs:=[⟨142968,2668,1992055,14307963431282088127,0⟩,⟨143522,2674,2024420,14426764424728949912,0⟩,⟨144081,2680,2056929,14547211394598761066,0⟩,⟨144621,2686,2088084,14663353613221528091,0⟩,⟨133739,1748,2123781,14756435076150011076,0⟩,⟨133899,1748,2140008,14796327906982878956,0⟩]) (by decide +kernel)
theorem region_upper_6_6 : RegionPlan 6 6 6 1717000 2140009 :=
  ⟨_,_,_,_,_,card_regionupper6_6,((cvregionupper6_6_0.join cvregionupper6_6_10).join (cvregionupper6_6_20.join cvregionupper6_6_30))⟩
end Aster71.Bevel
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_regionupper6_7 : List Node := unpackNodes 220 0 2 17 26 1 7440088 0x7f789f7b1be265ba0d2effe9d76fb9d167153edddddb1d0b5095a73a8c8ff986c22f66e5bd8ab1a45574bc94944f6029844d236ca2c64411c080000 (unpackNodes 1 882 11 21 80 5749 9344865 0xa3019d2ea301852ea3016d2ea301552ea301352ea301252ea300fd2ea300e52ea300bd2ea3009d2ea3006d2ea3004d2ea300152ea2ffe52ea2ffad2ea206fd2ea0e7ad2ea0c68d2ea0a24d2ea07a752ea04eb52ea01e552e9fe8c52e9fad452e9f6ae52e9f20952e9eccf52e9e6e7d2e9e03452e9d88e52e9cfc5d2e9c5a1d2e4de96a9740b7d2280cc5106d33b169ba40699a28266e514a19b468dd400fca283fc04227000200003fa80a283f6e0228191a40db25f9914c3ece8227321079b90c76386e3e528a283dfbc2280c33386d314e61ba3d35da282462c14a184678dd3c48c2283ba4d227000000003b2a32283a695a27172008dc2291894b39019a282ce951b90b1a806e37236a28360a42280a85686d2a2ef1ba336ff2281e04e14a13c500dd302ae2282e25722711e5c8dd1173e0dc111298dc10ace8dc ([]))
private theorem card_regionupper6_7 : RegionCard 7 6 6 153000 66349 913390 1974 7797927056171986894777 := by
  have hp : pageMix 7 6 153000 66349 913390 1974 0 7346252 ns_regionupper6_7=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_7_0 : Coverage 7 6 153000 66349 66349 66349 6 6 913390 1974 7797927056171986894777 1765000 1830416 0 6 :=
  agree (xs:=[⟨140469,2753,1767324,13636826057037010523,0⟩,⟨140515,2753,1770313,13647733075111112145,0⟩,⟨140582,2754,1773966,13661253609295302319,0⟩,⟨140664,2755,1778615,13678340580952831930,0⟩,⟨140756,2756,1783928,13697812153524080766,0⟩,⟨140869,2757,1790569,13722287541710244998,0⟩,⟨141003,2758,1798538,13751778412202167252,0⟩,⟨141167,2760,1807835,13786060565144905858,0⟩,⟨141342,2761,1818461,13825491051720336143,0⟩,⟨141559,2764,1830415,13870017778631770598,0⟩]) (by decide +kernel)
private theorem cvregionupper6_7_10 : Coverage 7 6 153000 66349 66349 66349 6 6 913390 1974 7797927056171986894777 1830416 2024208 0 6 :=
  agree (xs:=[⟨141807,2766,1845025,13924560288087171182,0⟩,⟨142086,2769,1860963,13984148733164625843,0⟩,⟨142366,2772,1876901,14044115822616365544,0⟩,⟨142646,2775,1892839,14104200063459372591,0⟩,⟨142916,2777,1908777,14164545011923957305,0⟩,⟨143198,2780,1924715,14225303532695054531,0⟩,⟨142215,2666,1943309,14291555661143962505,0⟩,⟨142618,2670,1967216,14379521550712432601,0⟩,⟨143073,2675,1993779,14477800639392329201,0⟩,⟨143588,2680,2024207,14591166747901902841,0⟩]) (by decide +kernel)
private theorem cvregionupper6_7_20 : Coverage 7 6 153000 66349 66349 66349 6 6 913390 1974 7797927056171986894777 2024208 2318343 0 6 :=
  agree (xs:=[⟨144142,2686,2056378,14711833496420040405,0⟩,⟨144708,2692,2089124,14835894481074572960,0⟩,⟨143990,2593,2121358,14954342083560228757,0⟩,⟨144560,2592,2161370,15101544213075883336,0⟩,⟨145290,2599,2205518,15265711529676436299,0⟩,⟨146010,2607,2247827,15424853038955761333,0⟩,⟨146760,2615,2291899,15592443758649319001,0⟩,⟨138645,1974,2318342,15649158800901797869,0⟩]) (by decide +kernel)
theorem region_upper_6_7 : RegionPlan 7 6 6 1765000 2318343 :=
  ⟨_,_,_,_,_,card_regionupper6_7,(cvregionupper6_7_0.join (cvregionupper6_7_10.join cvregionupper6_7_20))⟩
private def ns_regionupper6_8 : List Node := unpackNodes 222 0 2 17 26 1 8389745 0x76f65e7acdbe2a75d18e80cac6c9b7df6ad4c4d6602a27eb318863d91423e57a86cde79592e92c8ed4dca285218da64957ea1ee2a25f38069280000 (unpackNodes 1 858 11 21 80 5809 10137705 0xa4b85d3ca4b8253ca498753ba4b7b53ca4b77d3ca497c53ba4b6f53ca497353ba4b6553ca4b6053ca496353ba4b53d3ca4b4d53ca494e53ba4b3dd3ca493d53ba4b2b53ca4b2053ca491d53ba4b07d3ca4af953ca48f153ba3556d3ca072253ba03e653c9fe2353c9f5c253b9f05c53c9e63153b9dea753c9d3d853c9c586d3b4de83a9e40b3622e0cbe186e33ac51bf4036622d2669314e199b30df3fc95a2d3f8ce22d000258003f4bd22d3f22ca2e190ae8de25b1814f3e68fa2d319de1bd0c74d8703db1ba2d3d66922e0c0ea06e30b0b1be3c7baa2e23f5214e17e620df3b49022d3aa9ea2d0000000039fb322d3955c22e169568de21b8614e3799c22e2bb8c9be0ac5086f3564422d3442aa2e0a22d06e2891e1be3165522e1cc5514e12c400de2de0622e2bbfca2d10e078df106cc0de101b28df0fa080de ([]))
private theorem card_regionupper6_8 : RegionCard 8 6 6 153000 67031 934830 1600 8456284621916563331450 := by
  have hp : pageMix 8 6 153000 67031 934830 1600 0 8283970 ns_regionupper6_8=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_8_0 : Coverage 8 6 153000 67031 67031 67031 6 6 934830 1600 8456284621916563331450 1810000 1869106 0 6 :=
  agree (xs:=[⟨141408,2776,1812656,14093263458861627193,0⟩,⟨141455,2776,1815645,14104793229596923341,0⟩,⟨141522,2777,1819298,14118588785625475525,0⟩,⟨141605,2778,1823947,14136377239757431172,0⟩,⟨141698,2779,1829260,14156614500791543063,0⟩,⟨141802,2780,1835237,14179549250545709650,0⟩,⟨141926,2781,1842542,14207406294395877609,0⟩,⟨142061,2782,1850511,14238056074076076981,0⟩,⟨142228,2784,1859808,14273933225921605832,0⟩,⟨142394,2786,1869105,14309658162955829048,0⟩]) (by decide +kernel)
private theorem cvregionupper6_8_10 : Coverage 8 6 153000 67031 67031 67031 6 6 934830 1600 8456284621916563331450 1869106 2040441 0 6 :=
  agree (xs:=[⟨142571,2787,1879731,14350768365763359719,0⟩,⟨142759,2789,1890357,14391986200364588243,0⟩,⟨142968,2791,1902311,14438479826702027224,0⟩,⟨143177,2793,1914265,14485038412700175029,0⟩,⟨142191,2687,1926219,14529915340557828749,0⟩,⟨142354,2680,1942157,14589844287892324559,0⟩,⟨142667,2683,1960751,14659895277007221454,0⟩,⟨143072,2687,1984658,14750431176127421372,0⟩,⟨143530,2692,2011221,14851762619849008298,0⟩,⟨144030,2697,2040440,14964054910793858919,0⟩]) (by decide +kernel)
private theorem cvregionupper6_8_20 : Coverage 8 6 153000 67031 67031 67031 6 6 934830 1600 8456284621916563331450 2040441 2496677 0 6 :=
  agree (xs:=[⟨144584,2703,2072316,15087511412329675092,0⟩,⟨145127,2708,2104192,15211647798830356106,0⟩,⟨144379,2601,2141380,15349897826117788374,0⟩,⟨145099,2609,2183881,15511491036136339126,0⟩,⟨145845,2617,2227868,15680547079173948207,0⟩,⟨146628,2625,2274069,15860161586149997560,0⟩,⟨146002,2524,2322764,16042763202462450636,0⟩,⟨146908,2534,2377111,16250035225782227971,0⟩,⟨147911,2545,2436894,16481004736520748982,0⟩,⟨148878,2553,2496676,16714864823209139455,0⟩]) (by decide +kernel)
theorem region_upper_6_8 : RegionPlan 8 6 6 1810000 2496677 :=
  ⟨_,_,_,_,_,card_regionupper6_8,(cvregionupper6_8_0.join (cvregionupper6_8_10.join cvregionupper6_8_20))⟩
private def ns_regionupper6_9 : List Node := unpackNodes 226 0 2 17 26 1 8966129 0x75422e21fbb6f1b4a8ee543dc300573046c59353bc19e1832a3ba2a5ac0876762c2d758585832b0694b5047f874d1c09493a1d68a23b38020480000 (unpackNodes 113 84230 11 21 78 5912 10667915 0x9d7f2ce49d5f8ce39d7edce49d5f34e39d7e7ce49d5ed4e39d5e9ce39d7ddce49d5e1ce39d7d54e49d5d94e39d7cbce49d5ce4e39d5c8ce39c565ce49a98ace39a8d3ce49a402ce39a0dace399f524e499997ce3997514e4990c24e398d854e4985df4e397f764e397a294e4970254e3968d5ce495c7c4e3952604e4942b8ce344945a39374f01c802b8780029fde95636e599c81cabe0e40f9a1872366d19c8360d59c735e2a1c83578d9c70f3850731bc228e434ccc9c727faf15602458801340431c733af39c801f7e00026d8d15632af41c819fc90e40dbe5072318021c830b8f1c73016c1c82f2e21c70c8a38731792d0e42d5319c7217f41560092c0012b1489c729e031c8000000011e12a15526dd49c81258c0e4086908722333a1c82102b9c70674c87305ff687205ab1073052f1872 ([]))
private theorem card_regionupper6_9 : RegionCard 9 6 6 153000 68221 935531 2093 9278925307998019184029 := by
  have hp : pageMix 9 6 153000 68221 935531 2093 0 8853114 ns_regionupper6_9=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_9_0 : Coverage 9 6 153000 68221 68221 68221 6 6 935531 2093 9278925307998019184029 1900000 1949479 0 6 :=
  agree (xs:=[⟨143290,2820,1902656,14967155926502284571,0⟩,⟨143348,2821,1905645,14979274279198740779,0⟩,⟨143395,2821,1908634,14991396934901641293,0⟩,⟨143454,2822,1911623,15003781957785337021,0⟩,⟨143506,2822,1914944,15017204123652333193,0⟩,⟨142390,2716,1918265,15030115009322844143,0⟩,⟨142318,2703,1922914,15048456810144730149,0⟩,⟨142429,2704,1929555,15074306921635612899,0⟩,⟨142561,2705,1937524,15105628005926998786,0⟩,⟨142776,2708,1949478,15152750951673739261,0⟩]) (by decide +kernel)
private theorem cvregionupper6_9_10 : Coverage 9 6 153000 68221 68221 68221 6 6 935531 2093 9278925307998019184029 1949479 2269564 0 6 :=
  agree (xs:=[⟨143021,2710,1964088,15210596878456783121,0⟩,⟨143349,2714,1982682,15284404527590784399,0⟩,⟨143759,2718,2006589,15379750508282386271,0⟩,⟨144223,2723,2033152,15486600068426754571,0⟩,⟨144728,2728,2062371,15604526354156575321,0⟩,⟨145288,2734,2094247,15734421199095660443,0⟩,⟨144424,2623,2126123,15859345536006088226,0⟩,⟨145149,2631,2168624,16027948616061826756,0⟩,⟨145969,2640,2216437,16219687611119883445,0⟩,⟨146872,2649,2269563,16435047080340807590,0⟩]) (by decide +kernel)
private theorem cvregionupper6_9_20 : Coverage 9 6 153000 68221 68221 68221 6 6 935531 2093 9278925307998019184029 2269564 2675011 0 6 :=
  agree (xs:=[⟨146319,2548,2322689,16644479248536261040,0⟩,⟨147381,2559,2386440,16899142832468578412,0⟩,⟨148455,2571,2449565,17155064083476182242,0⟩,⟨148103,2476,2520017,17432990550667546203,0⟩,⟨149402,2491,2597514,17744422774327257221,0⟩,⟨150714,2506,2675010,18061686947413009303,0⟩]) (by decide +kernel)
theorem region_upper_6_9 : RegionPlan 9 6 6 1900000 2675011 :=
  ⟨_,_,_,_,_,card_regionupper6_9,(cvregionupper6_9_0.join (cvregionupper6_9_10.join cvregionupper6_9_20))⟩
private def ns_regionupper6_10 : List Node := unpackNodes 1 0 8 17 27 1 9064543 0x40a01c6fae4dbd1f269f2b932edbc98838e5b9bff18065c02c661c950cae49ef1f24aa0b922d51c9025ae476ce72361cf91876dcaace7e44b55722007f90d2a1c85247e41d86f208eb39001d7c80000e3 (unpackNodes 1 845 11 21 81 5727 10649442 0xa8e7555ea8e72d5ea8e6fd5ea8e6d55ea8c71d5da8e6655ea8e6255ea8e5ed5ea8c62d5da8e5555ea8e5055ea8e4b55ea8c4d55da8e3ed5ea8e37d5ea81f255ea5cc555da5bc6d5ea589355ea551055ea4f4955da4cf3d5ea483f55ea4305d5ea3b4c55da36b455ea2f6655ea272ad5ea1dd7d5ea115a55da0716d5e9f91c55e4f6bcaaf41ebda3c0d024871349b81ca4181123c26f249551a3970e640e9fa3b40a68a3b00028800407ae23c402cd23c196238e3265c31583f61f23b327501c90c8d48723eb2fa3c3e40823c0c2348703186a9cb3d22223b2458b9561837c8e53c0af23c3b41ea3b000000003a9d523c39b2923b16cab8e42202315737eb8a3c2bcee9c80aed487335a5da3c343eea3b0a29887128a089ca314c523c1ca3715612cc60e52d9a323c2b65423b10bde0e5104780e40fe068e40f7588e40f06c0e4 ([]))
private theorem card_regionupper6_10 : RegionCard 10 6 6 153000 68738 853740 2042 9824169293346297891538 := by
  have hp : pageMix 10 6 153000 68738 853740 2042 0 8950302 ns_regionupper6_10=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_10_0 : Coverage 10 6 153000 68738 68738 68738 6 6 853740 2042 9824169293346297891538 1951000 2094775 0 6 :=
  agree (xs:=[⟨142955,2717,1954652,15411359691106574159,0⟩,⟨143048,2718,1959965,15432983922179099231,0⟩,⟨143170,2719,1967270,15462292889396797845,0⟩,⟨143335,2721,1976567,15500051467632961557,0⟩,⟨143540,2723,1988521,15548451419080116097,0⟩,⟨143818,2726,2004459,15613353280586360613,0⟩,⟨144137,2729,2023053,15689283260194119082,0⟩,⟨144509,2733,2044304,15776526589185214097,0⟩,⟨144923,2737,2068211,15875257056630189322,0⟩,⟨145391,2742,2094774,15985685698768047404,0⟩]) (by decide +kernel)
private theorem cvregionupper6_10_10 : Coverage 10 6 153000 68738 68738 68738 6 6 853740 2042 9824169293346297891538 2094775 2646052 0 6 :=
  agree (xs:=[⟨144489,2631,2123993,16102384833018241642,0⟩,⟨145112,2637,2161181,16252481226948952242,0⟩,⟨145842,2645,2203682,16425897534131381385,0⟩,⟨146667,2654,2251495,16622953655949672762,0⟩,⟨147577,2663,2304621,16844683977078368351,0⟩,⟨147085,2562,2363059,17075583225260440533,0⟩,⟨148168,2574,2426810,17337810123983968480,0⟩,⟨149230,2584,2490561,17603578778774163169,0⟩,⟨148946,2491,2564937,17898992094133209496,0⟩,⟨150321,2507,2646051,18235067920184021662,0⟩]) (by decide +kernel)
private theorem cvregionupper6_10_20 : Coverage 10 6 153000 68738 68738 68738 6 6 853740 2042 9824169293346297891538 2646052 2853345 0 6 :=
  agree (xs:=[⟨150239,2420,2736742,18599689372589978135,0⟩,⟨151684,2436,2824193,18961628616367574409,0⟩,⟨145673,2042,2853344,19051248780035301454,0⟩]) (by decide +kernel)
theorem region_upper_6_10 : RegionPlan 10 6 6 1951000 2853345 :=
  ⟨_,_,_,_,_,card_regionupper6_10,(cvregionupper6_10_0.join (cvregionupper6_10_10.join cvregionupper6_10_20))⟩
end Aster71.Bevel
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_regionupper6_11 : List Node := unpackNodes 229 1851 2 17 26 1 10466894 0x66c75c747d7e1d6de26d7ea5a8a9d3fa565e40c7df6867aafb675d51335d0d62652b20953f6b22ec93c1d264fe8a14c8f2a9145d4144640000fcdcc (unpackNodes 1 803 11 21 79 5987 12089542 0xa9c20d65a9c1c565a9c17565a9c11d65a9c0bd65a9c06565a9bff565a9bf8d65a9bf0d65a9be8d65a9bdfd65a9bd6565a99d4564a9bc0565a9ba6565a5f6a565a5bd3565a57e8d65a53a2565a4ef3565a49ced65a4425d65a3de4565a36f6565a2d5fd64a26abd65a1d0b565a1238565a05fed659f8215659e8525659d634d654e2b02b240e0423f0cd8007233ace9cc4057723f265bf158199738e63f9faa3e3f665a3f3f0a9a3f3ea8623f18d8f0e5254d01593db2923e311b21cc0c2078723cd1f23f3c451a3f0bc7e8712fcc39cd3aef123e22fe51581740d0e639985a3f38af6a3e0000000037e7223f36da3a3e1598f8e52037315934c8823f2941f1cb0a3378733238f23f30b01a3e09798872259fa1cc2d7b423f1a520958113378e62999d23f2759723e0f1900e60ea4c0e50e3ea0e50de4c0e6 ([]))
private theorem card_regionupper6_11 : RegionCard 11 6 6 153000 69096 1053204 2107 10561395495280341193565 := by
  have hp : pageMix 11 6 153000 69096 1053204 2107 0 10466403 ns_regionupper6_11=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_11_0 : Coverage 11 6 153000 69096 69096 69096 6 6 1053204 2107 10561395495280341193565 1994000 2126818 0 6 :=
  agree (xs:=[⟨143763,2729,1998648,15759438531350473994,0⟩,⟨143866,2730,2004625,15784121235452045493,0⟩,⟨143999,2731,2012594,15816915902212090675,0⟩,⟨144185,2733,2023220,15860963046791314362,0⟩,⟨144392,2735,2035174,15910773663103519283,0⟩,⟨144640,2737,2049784,15971844043103078535,0⟩,⟨144920,2740,2065722,16038483991104780665,0⟩,⟨145242,2743,2084316,16116749398223871732,0⟩,⟨145564,2746,2102910,16195181158180003153,0⟩,⟨144579,2635,2126817,16290563887017972255,0⟩]) (by decide +kernel)
private theorem cvregionupper6_11_10 : Coverage 11 6 153000 69096 69096 69096 6 6 1053204 2107 10561395495280341193565 2126818 2764327 0 6 :=
  agree (xs:=[⟨145124,2641,2158693,16420972377044846063,0⟩,⟨145842,2648,2201194,16596472730450436682,0⟩,⟨146655,2656,2249007,16796074306917106980,0⟩,⟨147579,2666,2302133,17020793866150187833,0⟩,⟨147089,2565,2360571,17255029143784042283,0⟩,⟨148159,2576,2424322,17520556798630618491,0⟩,⟨149433,2590,2498698,17835232873226616019,0⟩,⟨149311,2498,2583699,18178088027979354024,0⟩,⟨150731,2513,2668700,18536782645876006451,0⟩,⟨150739,2428,2764326,18924900375109509686,0⟩]) (by decide +kernel)
private theorem cvregionupper6_11_20 : Coverage 11 6 153000 69096 69096 69096 6 6 1053204 2107 10561395495280341193565 2764327 3031679 0 6 :=
  agree (xs:=[⟨152398,2446,2864583,19348538996236478569,0⟩,⟨152461,2365,2969017,19772096718456715081,0⟩,⟨153430,2373,3031678,20036975628556187153,0⟩]) (by decide +kernel)
theorem region_upper_6_11 : RegionPlan 11 6 6 1994000 3031679 :=
  ⟨_,_,_,_,_,card_regionupper6_11,(cvregionupper6_11_0.join (cvregionupper6_11_10.join cvregionupper6_11_20))⟩
private def ns_regionupper6_12 : List Node := unpackNodes 231 0 2 17 26 1 9198522 0x76f99e76cdbd4f75e31672a1c6a0d79ec6d2ab55485a10232fada3480c1b3278532dc2698abcabfb24c4fa82578d55494eba1de3a243f801b080000 (unpackNodes 1 845 11 21 80 6044 10932405 0xab5b5572ab5b1572ab5add72ab5a9d72ab5a5572ab5a0d72ab59b572ab596572ab590572ab589d72ab583572ab57bd72ab37cd71ab56b572ab561572ab557d72ab54bd72ab53fd72ab531d72ab522572ab413d72a7353d72a6e8d572a6940d72a6171d71a5cc0d72a5558572a4cfdd72a4387d72a38c2d72a2c6fd72a1e40d72509392b942f532450d1fb072356931d1426b6a4427a1915b1a73b8e841efb24441ab32440002800041617a4441125a4419d498e726ce395c40617a44333a91d00cc590743f9312443f1f0a440c5ab072322c21d13e18824424e0795b18a3e0e93ce15a443c15ea43000000003b6ed2443a9ae244171748e7229a195d38b2da442c7a59cf0b05787436655a4435110a440a577073293e81d131fb82441d0df95b130b08e82e3cc2442c13824410f5a8e8107e30e7102780e80fa950e7 ([]))
private theorem card_regionupper6_12 : RegionCard 12 6 6 153000 69746 824846 1766 10970964317931123095207 := by
  have hp : pageMix 12 6 153000 69746 824846 1766 0 9082610 ns_regionupper6_12=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_12_0 : Coverage 12 6 153000 69746 69746 69746 6 6 824846 1766 10970964317931123095207 2076000 2260615 0 6 :=
  agree (xs:=[⟨145304,2753,2080648,16417988054335638447,0⟩,⟨145398,2754,2085961,16440908418551817930,0⟩,⟨145502,2755,2091938,16466640875574477011,0⟩,⟨145617,2756,2098579,16495471256496153806,0⟩,⟨144383,2642,2107876,16533012252177488650,0⟩,⟨144624,2644,2122486,16593886494117561199,0⟩,⟨144988,2648,2143737,16682709878157011555,0⟩,⟨145524,2653,2175613,16816969776056471534,0⟩,⟨146166,2660,2212801,16974812408733053430,0⟩,⟨146983,2668,2260614,17179861611620549260,0⟩]) (by decide +kernel)
private theorem cvregionupper6_12_10 : Coverage 12 6 153000 69746 69746 69746 6 6 824846 1766 10970964317931123095207 2260615 3152209 0 6 :=
  agree (xs:=[⟨147804,2676,2308427,17387179360220064585,0⟩,⟨147404,2576,2372178,17648897530895032035,0⟩,⟨148661,2589,2446554,17967565761327471614,0⟩,⟨148416,2497,2520930,18279001615787363859,0⟩,⟨149800,2510,2605931,18640648028729777562,0⟩,⟨151393,2526,2701557,19056371726879975102,0⟩,⟨151570,2443,2807808,19497142783865872333,0⟩,⟨151698,2363,2914059,19943226258110376429,0⟩,⟨153514,2383,3025042,20421209467254951960,0⟩,⟨153904,2310,3152208,20954260799860203105,0⟩]) (by decide +kernel)
private theorem cvregionupper6_12_20 : Coverage 12 6 153000 69746 69746 69746 6 6 824846 1766 10970964317931123095207 3152209 3210013 0 6 :=
  agree (xs:=[⟨144753,1768,3210012,21155908613972692490,0⟩]) (by decide +kernel)
theorem region_upper_6_12 : RegionPlan 12 6 6 2076000 3210013 :=
  ⟨_,_,_,_,_,card_regionupper6_12,(cvregionupper6_12_0.join (cvregionupper6_12_10.join cvregionupper6_12_20))⟩
private def ns_regionupper6_13 : List Node := unpackNodes 1 396 8 17 27 1 9494802 0xda01c5e8eadc13f5e98b3ab2e97d78474eab973750000002c18fd54fa4eb9d96f54a3cbae29bfd6ff51ea75c475b556ba98143d6a9ebea4a2e759f4fba8cdebd64f93ea1c59f5884c3a813bfd7c9cfe9 (unpackNodes 1 837 11 21 81 5888 11197711 0xadb0a585ad90e584adb01585ad905584ad8ffd84adaf1d85ad8f4d84adae5d85ad8e7584ad8e0584adacfd85ad8cfd84ad8c6584adab3d85ad8b1584ada9cd85ad897d84ad889d84ada70d85ad867d84ad854d84aa558585a8c91d84a88ca585a808c584a7978d84a736cd85a6894d84a6054585a52ecd84a45bfd84a3871d85514fd2c2437fd24c0d4d007435e0c9d7430c424c27e9195f1ac948ec42885a4c4222824b0002980041f0f24c419cba4c19e890e9273f816240c48a4b3390e9d60ccc987540060a4c3f8b224c0c7ad8743270e9d73e756a4c24fef95f18bf30ec3d2d5a4c3c58da4b000000003ba78a4c3aafca4b172218ea2299e96138cb724c2c7c11d50b1090763665724c35045a4c0a460874291fe9d731d55a4c1ce0795f1305a0ec2dfd124c2bb5824b10d120eb106a50eb0fee90ea0f9200eb0f0fb0ea ([]))
private theorem card_regionupper6_13 : RegionCard 13 6 6 153000 70669 809460 1776 11846569184678145695691 := by
  have hp : pageMix 13 6 153000 70669 809460 1776 0 9494310 ns_regionupper6_13=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_13_0 : Coverage 13 6 153000 70669 70669 70669 6 6 809460 1776 11846569184678145695691 2128000 2545702 0 6 :=
  agree (xs:=[⟨145021,2661,2135304,17109789299693326352,0⟩,⟨145236,2664,2147258,17161540062174238771,0⟩,⟨145552,2667,2165852,17242700036005240676,0⟩,⟨146052,2672,2195071,17370584271250483141,0⟩,⟨146686,2678,2232259,17534547680270189764,0⟩,⟨147415,2685,2274760,17723662937499863858,0⟩,⟨146753,2581,2322573,17929179371623635308,0⟩,⟨147827,2592,2386324,18208161327781944672,0⟩,⟨149091,2605,2460700,18538638788054385400,0⟩,⟨148981,2512,2545701,18905552641050113011,0⟩]) (by decide +kernel)
private theorem cvregionupper6_13_10 : Coverage 13 6 153000 70669 70669 70669 6 6 809460 1776 11846569184678145695691 2545702 3388347 0 6 :=
  agree (xs:=[⟨150584,2529,2641327,19329456199602243243,0⟩,⟨150760,2444,2747578,19789886470778808895,0⟩,⟨152705,2465,2864454,20312299562906021581,0⟩,⟨153156,2388,2991955,20864187335887579368,0⟩,⟨153550,2314,3119456,21418723125744771034,0⟩,⟨155739,2338,3253901,22022615308679541857,0⟩,⟨156173,2269,3388346,22604130168994429883,0⟩]) (by decide +kernel)
theorem region_upper_6_13 : RegionPlan 13 6 6 2128000 3388347 :=
  ⟨_,_,_,_,_,card_regionupper6_13,(cvregionupper6_13_0.join cvregionupper6_13_10)⟩
private def ns_regionupper6_14 : List Node := unpackNodes 232 1759 2 18 26 1 10786724 0x676b663cd66016e5c48a5862a5464e505024c24a47e26438aa3f1e23a9d236092316222caaa27e26230b61e26e19362143ae0f35e0a29a051720000280d10 (unpackNodes 1 798 11 21 80 6083 12416387 0xac744d7bac73f57bac73857bac73157bac532d7aac721d7bac71957bac70fd7bac705d7bac503d7aac6ef57bac6e2d7bac6d557bac6c5d7bac4bed7aac6a457bac690d7bac67b57bac2ec57ba74e457aa7170d7ba6b88d7ba6502d7ba5dc957ba53dfd7aa4ccd57ba42c5d7ba377f57ba2ac457ba1a7d57aa0be3d7b9f90d57b4f3cf2bd41bd1a480d09c0743455a1d3412f124826ed215e19daf8e9408dba484018ba47000320003fd5aa483f6fe248191738e825d2915f3e725a4731ac01d30c4b30743d88e2483cf74a480c0b1074303659d33bb0fa48236fb95e177160e93a3432483945124700000000387602483762424715d6f8e92079e95e3541624829af39d30a37487432a1aa483125b248098ff87425e021d32dc93a481a88395e114280e929d60a48278d22470f2158e90ebc88e90e54b8e90de9f0e9 ([]))
private theorem card_regionupper6_14 : RegionCard 14 6 6 153000 70190 861398 1911 12199535529221781715506 := by
  have hp : pageMix 14 6 153000 70190 861398 1911 0 10786233 ns_regionupper6_14=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_14_0 : Coverage 14 6 153000 70190 70190 70190 6 6 861398 1911 12199535529221781715506 2174000 2641508 0 6 :=
  agree (xs:=[⟨145649,2654,2183296,17080066055410225139,0⟩,⟨145904,2657,2197906,17142991537874072514,0⟩,⟨146259,2660,2219157,17234990886754644513,0⟩,⟨146760,2665,2248376,17362461182883106424,0⟩,⟨147301,2670,2280252,17502025316168805271,0⟩,⟨146569,2567,2322753,17680764192492098168,0⟩,⟨147637,2578,2386504,17954681700031526583,0⟩,⟨148882,2590,2460880,18279623016160423421,0⟩,⟨148793,2499,2545881,18640073481621898057,0⟩,⟨150375,2515,2641507,19056838874808688380,0⟩]) (by decide +kernel)
private theorem cvregionupper6_14_10 : Coverage 14 6 153000 70190 70190 70190 6 6 861398 1911 12199535529221781715506 2641508 3566681 0 6 :=
  agree (xs:=[⟨150573,2432,2747758,19509246404573915360,0⟩,⟨152494,2452,2864634,20022510009259198573,0⟩,⟨152936,2375,2992135,20564904034750907387,0⟩,⟨153356,2303,3119636,21109988312898010373,0⟩,⟨155410,2325,3247137,21672427988040790151,0⟩,⟨155943,2258,3386937,22268059320937503447,0⟩,⟨156707,2197,3544212,22942371774956000522,0⟩,⟨151188,1911,3566680,23014077587051084028,0⟩]) (by decide +kernel)
theorem region_upper_6_14 : RegionPlan 14 6 6 2174000 3566681 :=
  ⟨_,_,_,_,_,card_regionupper6_14,(cvregionupper6_14_0.join cvregionupper6_14_10)⟩
end Aster71.Bevel
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_regionupper6_15 : List Node := unpackNodes 1 381 8 17 27 1 10079772 0xd601c095efd869f7e8263bf1fcfdf7ebfefb5d2f70000002b623df488cef9acc77c88e3be1cdbdefa3def72d777b4307bd7703dea5efef480b779e7efbcc74dde4d1fef1b387787e7fbc116ddfe634ee (unpackNodes 1 826 11 21 81 6000 11758783 0xb102a5a0b0e2e59fb10215a0b0e2559fb0e1fd9fb10125a0b0e1459fb0e0e59fb0ffeda0b0e0059fb0df859fb0fe6da0b0de659fb0fd35a0b0dd159fb0dc4d9fb0faeda0b0da8d9fad24dd9facb1a5a0ac48ed9fabf76d9fabbbc5a0ab393d9faaca059faa6bfda0a9c2459fa94365a0a873b59fa7a9f59fa6e10da0a5ba7d9f527dcad0448002580d57307536b4d9e143e50257287469661b1178f04355a25742e9d2560002c00042b16a57427282581a25f0ed27b46169418aba5733fcb9de0d02a078409eaa57401a4a570c91607632dff1e03eeffa572569016718df58f03d9092573cafda56000000003bf102573b04c257172c38ee22bcc96838e8ea572ca559df0b0cf8783662825734f0ea570a3c58762905e9e031a0ca571cc2296612dfa8f02da92a572b661a5710b088f0103628ef0fca48ef0f5ad8ef0ee7d8ef ([]))
private theorem card_regionupper6_15 : RegionCard 15 6 6 153000 72018 584382 2004 13428387054705671089062 := by
  have hp : pageMix 15 6 153000 72018 584382 2004 0 10079281 ns_regionupper6_15=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_15_0 : Coverage 15 6 153000 72018 72018 72018 6 6 584382 2004 13428387054705671089062 2276000 3126010 0 6 :=
  agree (xs:=[⟨146362,2591,2286625,18498843847926345342,0⟩,⟨146711,2594,2307876,18595149405770587502,0⟩,⟨147423,2601,2350377,18788814113513941931,0⟩,⟨148505,2612,2414128,19083220107087752975,0⟩,⟨149766,2624,2488504,19432504296657579154,0⟩,⟨149831,2533,2584130,19864098506081016831,0⟩,⟨151800,2553,2701006,20414331468285040244,0⟩,⟨152303,2471,2828507,20992281570526869487,0⟩,⟨153110,2397,2977258,21672699710333803224,0⟩,⟨153847,2326,3126009,22354025826945450510,0⟩]) (by decide +kernel)
private theorem cvregionupper6_15_10 : Coverage 15 6 153000 72018 72018 72018 6 6 584382 2004 13428387054705671089062 3126010 3745015 0 6 :=
  agree (xs:=[⟨156571,2353,3296010,23159027174762319802,0⟩,⟨157633,2293,3466011,23938953052258969009,0⟩,⟨158656,2234,3640388,24739246725189115065,0⟩,⟨158479,2164,3745014,25206382335525627070,0⟩]) (by decide +kernel)
theorem region_upper_6_15 : RegionPlan 15 6 6 2276000 3745015 :=
  ⟨_,_,_,_,_,card_regionupper6_15,(cvregionupper6_15_0.join cvregionupper6_15_10)⟩
private def ns_regionupper6_16 : List Node := unpackNodes 1 358 8 18 32 1 10777148 0x1ee8def77cb7b9d36def70d7bb9b4e4ee001a001a5f4ee66167bd86edee5e18bbd664dee555b7b80000005106fb933b9ef4819fb90f25ef3f12fbce82cee356c7bcc11fee2b7a3bc98f9ee2146bbc6fe5ee16dd7bc4615ee0c4b7bc1bbfee019f3be082eed (unpackNodes 1 806 11 21 76 7186 12978519 0xb0a20d9db082359cb0a13d9db0815d9cb080e59cb09fdd9db07fdd9cb09ebd9db07ea59cb07dfd9cb09cbd9db07c759cb07ba59cb09a259db079b59cb0980d9db077659cb0760d9cb0940d9db072fd9cabc5459cab07ed9daa83559caa307d9da994559ca907f59ca888a59da7b9bd9ca70f9d9da60f1d9ca50c959ca401659d517702ce439452560d50d87635e679df4308425627e179651ac098f04269125641f4f2550003080041b32a56414e725619c600ed270341684052fa553327f1de0cb0e0773f6bd2563edb32560c56607631cf99df3d969a56246ee165185838f03c1aea563b2bc255000000003a5cca5639485255168a98ee21ab5167372512562b1501dd0ab29878347fc25632ff725609dcc876276729df2f9622561b7d3165121128f02b8eca5629381255 ([]))
private theorem card_regionupper6_16 : RegionCard 16 6 6 153000 71869 657027 1886 13885157869431748625959 := by
  have hp : pageMix 16 6 153000 71869 657027 1886 0 10776657 ns_regionupper6_16=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_16_0 : Coverage 16 6 153000 71869 71869 71869 6 6 657027 1886 13885157869431748625959 2310000 3393759 0 6 :=
  agree (xs:=[⟨146920,2590,2325937,18601382057696979363,0⟩,⟨147541,2596,2363125,18770618617210456480,0⟩,⟨148608,2606,2426876,19064303870139248158,0⟩,⟨150037,2619,2511877,19462578725752709163,0⟩,⟨150464,2533,2628753,19989081443319498767,0⟩,⟨151002,2452,2756254,20568215605663478525,0⟩,⟨153446,2476,2905005,21265999427491312480,0⟩,⟨154242,2403,3053756,21940197374063809828,0⟩,⟨155323,2337,3223757,22715879817656226963,0⟩,⟨156317,2273,3393758,23491295080872281284,0⟩]) (by decide +kernel)
private theorem cvregionupper6_16_10 : Coverage 16 6 153000 71869 71869 71869 6 6 657027 1886 13885157869431748625959 3393759 3923349 0 6 :=
  agree (xs:=[⟨157615,2217,3585009,24367313857788587353,0⟩,⟨158846,2164,3775325,25239257749706461106,0⟩,⟨159330,2105,3923348,25911072633699016519,0⟩]) (by decide +kernel)
theorem region_upper_6_16 : RegionPlan 16 6 6 2310000 3923349 :=
  ⟨_,_,_,_,_,card_regionupper6_16,(cvregionupper6_16_0.join cvregionupper6_16_10)⟩
private def ns_regionupper6_17 : List Node := unpackNodes 239 2776 1 17 26 1 9894898 0x39abddefff5c4dcee7f19fdbdd8ed3d5abd4e89e598e2e3c4d850cdeb437062d97115af85400d44e74e6a52e4c48b571748c2eab00007a7b0 (unpackNodes 1 831 11 21 80 6240 11723701 0xb1022da0b0e2759fb0e22d9fb0e1d59fb0e1859fb0e1259fb0e0c59fb0e05d9fb0dfed9fb0df6d9fb0fe65a0b0de559fb0ddc59fb0dd159fb0dc5d9fb0db8d9fb0dabd9fb0d9bd9fb0d8b59fb0d7959fad204da0ac23359fabcc159fab6b6d9faaffd59faa87959faa00bd9fa968d59fa8bcf59fa7f9759fa737bda0a6192d9f52931acf44ac22580d7d307636bc89e04414ba572891d9661b2590f043896a57431faa560002b80042e9b257429102571a5a30ee27bd716841cafa57343209de0d10507840e4da574063b2570ca03076331db9e03f40525725802966190198f03de8ca573d0bfa56000000003c5182573b699a57176e90ef22e399673956b2572d0069df0b0c887736d9e257356c9a570a6ba877295641df322452571d26e967130168ef2e3242572bf09a5710d658ef106df8ef1001f0ef0f9250ef ([]))
private theorem card_regionupper6_17 : RegionCard 17 6 6 153000 72005 681254 1879 14179090835871261291751 := by
  have hp : pageMix 17 6 153000 72005 681254 1879 0 9894407 ns_regionupper6_17=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper6_17_0 : Coverage 17 6 153000 72005 72005 72005 6 6 681254 1879 14179090835871261291751 2348000 3766447 0 6 :=
  agree (xs:=[⟨147862,2596,2385187,18951925617458953772,0⟩,⟨149099,2607,2459563,19298139643866958489,0⟩,⟨149199,2518,2555189,19732421146580114743,0⟩,⟨151291,2537,2682690,20328683343769324512,0⟩,⟨152181,2461,2831441,21007886761850472332,0⟩,⟨153331,2391,3001442,21787441298446339434,0⟩,⟨154420,2325,3171443,22567328543666101579,0⟩,⟨155767,2265,3362694,23446729973478497472,0⟩,⟨157067,2209,3553945,24326860792966200593,0⟩,⟨158652,2160,3766446,25307794400046327014,0⟩]) (by decide +kernel)
private theorem cvregionupper6_17_10 : Coverage 17 6 153000 72005 72005 72005 6 6 681254 1879 14179090835871261291751 3766447 4101683 0 6 :=
  agree (xs:=[⟨160108,2112,3975968,26275206108618596208,0⟩,⟨160202,2052,4101682,26843813172824617708,0⟩]) (by decide +kernel)
theorem region_upper_6_17 : RegionPlan 17 6 6 2348000 4101683 :=
  ⟨_,_,_,_,_,card_regionupper6_17,(cvregionupper6_17_0.join cvregionupper6_17_10)⟩
private def ns_regionwidth6_17 : List Node := unpackNodes 231 2524 2 17 26 1 9769594 0x6e02dd59259bd1b14a8def82b598d5894691254da4291713115f9fc453a5f96b4bcc240959aca62ca41ba46d7d4b0ab109be1617216488000173afc (unpackNodes 1 826 11 21 80 6049 11516535 0xab99cd74ab7a1573ab79cd73ab797d73ab792573ab78cd73ab786d73ab780573ab970d74ab771d73ab769573ab760d73ab756d73ab74cd73ab740d73ab734d73ab91e574ab718573ab707573a7fbed73a704b573a6b5ad73a65e4573a5fd6573a5918573a5374d74a491dd73a3f9b573a34d9573a289fd73a1aa8573a0a9dd734ff8daba425502450cffc872350059d241db02452736695b1a2aa8e8414ffa4540e672440002c0004094224440583245197ca0e72662b15d3f76ea44327739d00c93c0743eade2453e2d6a450c246072314929d13d0c1a452429115b1825d0e93b9d1a443adcb244000000003a2432453925da44167de8e721ad395d37334a452b3f79d00aaea87434a96244335a224509f9b87327bdb1d1300e0a441bf4795c123e70e82c49ca452a059244102228e80fbca8e80f4318e70ee7f0e8 ([]))
private theorem card_regionwidth6_17 : RegionCard 17 6 3 153000 69806 681254 1879 8968024080360217023671 := by
  have hp : pageMix 17 6 153000 69806 681254 1879 0 9769103 ns_regionwidth6_17=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionwidth6_17_0 : Coverage 17 6 153000 69806 69806 69806 6 6 681254 1879 8968024080360217023671 2228207 2348000 0 6 :=
  agree (xs:=[⟨148100,2654,2347999,17609932711741956276,0⟩]) (by decide +kernel)
theorem region_width_6_17 : RegionPlan 17 6 3 2228207 2348000 :=
  ⟨_,_,_,_,_,card_regionwidth6_17,cvregionwidth6_17_0⟩
end Aster71.Bevel
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_regionupper7_9 : List Node := unpackNodes 1 213 8 18 32 1 11713805 0x1b8dae86b0e3a19f47e864ee3a582bfe70033c01767fe85a137a15b40e952bafa13bcee84b19ba11de6e9432a7a0fc6ce83afa7a0db29e8328aba00000002e37fa0a771e82573fa08489e91c7cfa05fd5e81364fa03b6ee90a2bba01626e800e47a23652e7 (unpackNodes 1 771 11 21 76 6997 13676026 0xabf47577abd48576abf36577abd36576abf23577abd21576abf0d577abd09d76abef3d77abcee576abed6577abcce576abeb3577abca8d76abe8a577abc7b576abe59577aaf43576a6693577a5ef9d76a5a9fd77a51db576a4c29577a41e3d76a3a73577a2e35576a2478577a159b576a08c95779f65f5769e5565779ce035764dfe2abc40a4ea470c9e6072338401d33fe78a4625f1d95b198568ea3f317a463eb1e245000370003e62aa463df0aa46187620e724e8a95e3cf48246305029d10c1b20753bd30a463b3282460b8600722ee7f9d339ccca462231a95c16bba8e9382eda46372f924500000000364e82463541d24614ea90e81f33f15e32e6aa4627a3a1d009d9687530290a462ea06a460902407323df01d22b31f24618e9e15c104650e9273ad24625080246 ([]))
private theorem card_regionupper7_9 : RegionCard 9 7 7 153000 59979 951963 1979 8623110192119072443851 := by
  have hp : pageMix 9 7 153000 59979 951963 1979 0 11713315 ns_regionupper7_9=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_9_0 : Coverage 9 7 153000 59979 59979 59979 7 7 951963 1979 8623110192119072443851 1633000 1719994 0 7 :=
  agree (xs:=[⟨134844,2366,1640304,11771682373628484342,0⟩,⟨134949,2366,1648273,11794213385898727013,0⟩,⟨135082,2367,1657570,11820748921348266634,0⟩,⟨135215,2368,1666867,11847359523625787554,0⟩,⟨135339,2368,1676164,11874094878953722508,0⟩,⟨135472,2369,1685461,11900708485085234774,0⟩,⟨135605,2370,1694758,11927367193068609076,0⟩,⟨135729,2370,1704055,11954239883968858053,0⟩,⟨135845,2371,1712024,11977248771544254704,0⟩,⟨135961,2372,1719993,12000290447543842467,0⟩]) (by decide +kernel)
private theorem cvregionupper7_9_10 : Coverage 9 7 153000 59979 59979 59979 7 7 951963 1979 8623110192119072443851 1719994 1810976 0 7 :=
  agree (xs:=[⟨136049,2372,1726634,12019415112740268853,0⟩,⟨136139,2373,1732611,12036833286367398236,0⟩,⟨136209,2373,1737924,12052067294583676128,0⟩,⟨135517,2297,1743237,12066883772258662092,0⟩,⟨135603,2297,1749878,12085640722627929219,0⟩,⟨135715,2298,1757847,12107892868519342304,0⟩,⟨135863,2299,1768473,12138038131308457301,0⟩,⟨136027,2300,1780427,12171721247915960972,0⟩,⟨136226,2301,1795037,12213121145419669591,0⟩,⟨136442,2302,1810975,12258378697122457305,0⟩]) (by decide +kernel)
private theorem cvregionupper7_9_20 : Coverage 9 7 153000 59979 59979 59979 7 7 951963 1979 8623110192119072443851 1810976 1996918 0 7 :=
  agree (xs:=[⟨136703,2304,1829569,12311304254350755936,0⟩,⟨136954,2305,1848163,12364495978372359592,0⟩,⟨137216,2307,1866757,12417829844146356382,0⟩,⟨137468,2308,1885351,12471496022138077665,0⟩,⟨137696,2310,1901289,12517455580707713741,0⟩,⟨137913,2311,1917227,12563495334508052620,0⟩,⟨137309,2238,1933165,12608046605766689848,0⟩,⟨137565,2240,1951759,12660528804096607940,0⟩,⟨137855,2242,1973010,12720762779357548152,0⟩,⟨138178,2244,1996917,12788573711586091524,0⟩]) (by decide +kernel)
private theorem cvregionupper7_9_30 : Coverage 9 7 153000 59979 59979 59979 7 7 951963 1979 8623110192119072443851 1996918 2251924 0 7 :=
  agree (xs:=[⟨138503,2246,2020824,12857005669657985339,0⟩,⟨138827,2248,2044731,12925381313168299592,0⟩,⟨139152,2250,2068638,12994154131256971789,0⟩,⟨139478,2252,2092545,13063364962410208940,0⟩,⟨138995,2190,2113796,13123316489450306226,0⟩,⟨139216,2184,2137703,13190769022011472645,0⟩,⟨139566,2186,2164266,13266008384460316330,0⟩,⟨139962,2189,2193485,13349315174752055420,0⟩,⟨140346,2191,2222704,13432989388422347789,0⟩,⟨140744,2194,2251923,13517188303906990013,0⟩]) (by decide +kernel)
private theorem cvregionupper7_9_40 : Coverage 9 7 153000 59979 59979 59979 7 7 951963 1979 8623110192119072443851 2251924 2551442 0 7 :=
  agree (xs:=[⟨141097,2196,2278486,13594089005251934237,0⟩,⟨140541,2129,2305049,13668353362208759488,0⟩,⟨140930,2132,2334268,13751081997604983241,0⟩,⟨141351,2135,2366144,13841628565874702116,0⟩,⟨141774,2138,2398020,13932915036337868884,0⟩,⟨142198,2141,2429896,14024705182876626210,0⟩,⟨142577,2143,2459115,14109275077750237913,0⟩,⟨142005,2078,2488334,14190956679800795708,0⟩,⟨142419,2081,2520210,14281124596322089729,0⟩,⟨142828,2084,2551441,14370320958521197438,0⟩]) (by decide +kernel)
private theorem cvregionupper7_9_50 : Coverage 9 7 153000 59979 59979 59979 7 7 951963 1979 8623110192119072443851 2551442 2853345 0 7 :=
  agree (xs:=[⟨143258,2087,2584461,14464925520102340505,0⟩,⟨143711,2091,2618072,14561788344234632609,0⟩,⟨144086,2093,2647481,14647018856086948588,0⟩,⟨143516,2031,2679647,14736198303374488153,0⟩,⟨143934,2034,2712216,14828840429576065254,0⟩,⟨144383,2037,2747498,14929553207737449403,0⟩,⟨144863,2041,2783882,15034388609421679555,0⟩,⟨145308,2044,2818613,15134722590678341223,0⟩,⟨144650,1979,2853344,15231527969056474062,0⟩]) (by decide +kernel)
theorem region_upper_7_9 : RegionPlan 9 7 7 1633000 2853345 :=
  ⟨_,_,_,_,_,card_regionupper7_9,((cvregionupper7_9_0.join (cvregionupper7_9_10.join cvregionupper7_9_20)).join (cvregionupper7_9_30.join (cvregionupper7_9_40.join cvregionupper7_9_50)))⟩
private def ns_regionwidth7_9 : List Node := unpackNodes 1 310 8 18 32 1 11543934 0x19fc5dc650cf718859dc5f0eb716e30db58cd7715644dc5242f713a28db4b77f711fdddc441936c000000407cb6cf469dc395bb70d63adc31b3f70b663db29dcb709775dc21d33707679db19a6f705607dc1156370345adb08f1f7012dbdc00793722ddfda (unpackNodes 1 758 11 21 74 7174 13620575 0xa2bcad2ca2bc252ca2bb9d2ca29b8d2ba2ba6d2ca2b9b52ca2b9052ca298cd2ba2b7652ca2b6852ca296152ba2b47d2ca2b35d2ca2b21d2ca2914d2ba2ad852c9db4552c9d480d2b9d11952c9cb4bd2c9c4edd2c9bc0cd2b9b638d2c9adb0d2c9a25dd2b999b3d2c98df052c980c0d2c97017d2b9612852c94e20d2c9386f52c4917f2953c9dda270bf8286d303fb1b93bfc5a2723c4b94a17c790dc3b45fa273ae1e2273a774a273a05922716f048db2284414b390a82272d2a39b80b3df86e37eb8227374c92270ade206d2bac69b935eb72271fee694a152130dc34549227335a6a2600000000327ea2273178c227135bf0db1ceb694b2f2ffa2724c4f9b8090d506e2c8b72272b12ca27083f786c212721ba27cc822716e589490efea8dd240b3227 ([]))
private theorem card_regionwidth7_9 : RegionCard 9 7 5 153000 56774 951963 1979 6697937807206934639108 := by
  have hp : pageMix 9 7 153000 56774 951963 1979 0 11543443 ns_regionwidth7_9=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionwidth7_9_0 : Coverage 9 7 153000 56774 56774 56774 7 7 951963 1979 6697937807206934639108 1179639 1514536 0 7 :=
  agree (xs:=[⟨130704,2406,1305577,9763188475944786018,0⟩,⟨131345,2391,1361853,9900872594850745655,0⟩,⟨131637,2392,1383036,9953743490912642211,0⟩,⟨131187,2320,1392800,9977246314645531005,0⟩,⟨131391,2321,1407813,10013862403626770297,0⟩,⟨131651,2322,1427165,10061040524466445661,0⟩,⟨131952,2323,1449678,10116057349622771490,0⟩,⟨132268,2325,1472594,10172502926623728635,0⟩,⟨132571,2326,1495151,10228183682932656737,0⟩,⟨132833,2327,1514535,10276252002028637040,0⟩]) (by decide +kernel)
private theorem cvregionwidth7_9_10 : Coverage 9 7 153000 56774 56774 56774 7 7 951963 1979 6697937807206934639108 1514536 1601108 0 7 :=
  agree (xs:=[⟨133059,2328,1531194,10317595360180480447,0⟩,⟨133204,2328,1542329,10345267566579330710,0⟩,⟨133334,2329,1551537,10368387998206456000,0⟩,⟨133417,2329,1557901,10384262421910910083,0⟩,⟨133470,2329,1562008,10394405463731301423,0⟩,⟨132911,2260,1566999,10406277198316470917,0⟩,⟨132990,2260,1573186,10421413906601512105,0⟩,⟨133084,2260,1580663,10439439001633420783,0⟩,⟨133218,2261,1590476,10463432643005522598,0⟩,⟨133362,2262,1601107,10489376646583406628,0⟩]) (by decide +kernel)
private theorem cvregionwidth7_9_20 : Coverage 9 7 153000 56774 56774 56774 7 7 951963 1979 6697937807206934639108 1601108 1633000 0 7 :=
  agree (xs:=[⟨133514,2262,1613066,10518647280012522054,0⟩,⟨133697,2263,1626770,10552162155053719238,0⟩,⟨133786,2264,1632999,10567593658594330070,0⟩]) (by decide +kernel)
theorem region_width_7_9 : RegionPlan 9 7 5 1179639 1633000 :=
  ⟨_,_,_,_,_,card_regionwidth7_9,(cvregionwidth7_9_0.join (cvregionwidth7_9_10.join cvregionwidth7_9_20))⟩
private def ns_regionupper7_10 : List Node := unpackNodes 1 365 8 17 32 1 10445519 0x7ff77b7e5e1dbe398ecebf776f1f83b3768bdbac47edcd947663467b6f68dd96c3eedacdef6000000290a7d937deed9232f644c1fb60009daebb2ec6c85f6b1103b161abda9c44ed4375f61ca03b4b9d5d847f5ed1935f6872bfb00e3fdbf7cceb (unpackNodes 1 812 11 21 75 7722 13010719 0xaf28fd91af28a591af284d91af086590af277591af26fd91af268591af067d90af256d91af24cd91af04a590af236d91af22a591af21cd91af016590af1fdd91af1ec591aefe1590af1c3d91af1abd91aa708591a9ba3d90a977a591a90bf591a875f590a80e9591a778bd91a6d02591a5f3d590a5396591a4427d91a3275591510f7ac8435e12520d23587435c371dc42bb0a5127b479621aa380ee42229a5141b222500002f000417452514113b25119af60eb26e35165403ca25132e7d1d90cc398773f43ba513eb872510c4fc87531b8e1db3d7f7251247dd163183828ed3c1082513b27fa50000000003a605a51396b92511690a8ec21b72164373ef2512b4631da0aa2f87634a98a5133312a5109e750752795f9db2fd732511bbaf163121b60ed2bdd5a51 ([]))
private theorem card_regionupper7_10 : RegionCard 10 7 7 153000 61103 921777 1871 9122139879586476855623 := by
  have hp : pageMix 10 7 153000 61103 921777 1871 0 10445028 ns_regionupper7_10=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_10_0 : Coverage 10 7 153000 61103 61103 61103 7 7 921777 1871 9122139879586476855623 1771000 1917762 0 7 :=
  agree (xs:=[⟨136316,2331,1778304,12617004220508796815,0⟩,⟨136448,2332,1787601,12644686737830355614,0⟩,⟨136615,2333,1799555,12680354336977562680,0⟩,⟨136816,2334,1814165,12723811852524858352,0⟩,⟨137036,2335,1830103,12771686621032428706,0⟩,⟨137301,2337,1848697,12827626193850130459,0⟩,⟨137555,2338,1867291,12883536425357622502,0⟩,⟨137821,2340,1885885,12939881265897430122,0⟩,⟨138041,2341,1901823,12988212462569523962,0⟩,⟨138261,2342,1917761,13036643101578849264,0⟩]) (by decide +kernel)
private theorem cvregionupper7_10_10 : Coverage 10 7 153000 61103 61103 61103 7 7 921777 1871 9122139879586476855623 1917762 2178079 0 7 :=
  agree (xs:=[⟨137637,2267,1933699,13083300935798365142,0⟩,⟨137896,2269,1952293,13138417194623744952,0⟩,⟨138223,2271,1976200,13209509083949425834,0⟩,⟨138596,2274,2002763,13288972863141821114,0⟩,⟨138992,2276,2031982,13376661389218365833,0⟩,⟨139401,2279,2061201,13465053514020582614,0⟩,⟨139798,2281,2090420,13553625506943409098,0⟩,⟨140162,2283,2116983,13634638292057944633,0⟩,⟨139663,2212,2146202,13718985042209122971,0⟩,⟨140096,2215,2178078,13814133402330761792,0⟩]) (by decide +kernel)
private theorem cvregionupper7_10_20 : Coverage 10 7 153000 61103 61103 61103 7 7 921777 1871 9122139879586476855623 2178079 2544648 0 7 :=
  agree (xs:=[⟨140609,2219,2215266,13925959301234122611,0⟩,⟨141111,2222,2252454,14038502249357451388,0⟩,⟨141547,2225,2284330,14135407684533566598,0⟩,⟨141031,2156,2316206,14228690636874021699,0⟩,⟨141535,2160,2353394,14339714512492847902,0⟩,⟨142026,2163,2390582,14451189927924128505,0⟩,⟨142533,2167,2427770,14563664815802886388,0⟩,⟨143027,2170,2464958,14676775760414867436,0⟩,⟨142536,2104,2502146,14785492663675961382,0⟩,⟨143096,2108,2544647,14912567037286340354,0⟩]) (by decide +kernel)
private theorem cvregionupper7_10_30 : Coverage 10 7 153000 61103 61103 61103 7 7 921777 1871 9122139879586476855623 2544648 3008986 0 7 :=
  agree (xs:=[⟨143673,2113,2587148,15040693288171916091,0⟩,⟨144237,2117,2629649,15169674921710536826,0⟩,⟨143765,2053,2672150,15295091596646434604,0⟩,⟨144394,2058,2719963,15437982908630088288,0⟩,⟨145035,2063,2768669,15584578740160418681,0⟩,⟨145638,2068,2813874,15721783671767512178,0⟩,⟨145196,2007,2861518,15862361354431692326,0⟩,⟨145818,2012,2909375,16005588774787203318,0⟩,⟨146463,2017,2959061,16155455178923760909,0⟩,⟨147114,2022,3008985,16307541870617366254,0⟩]) (by decide +kernel)
private theorem cvregionupper7_10_40 : Coverage 10 7 153000 61103 61103 61103 7 7 921777 1871 9122139879586476855623 3008986 3031679 0 7 :=
  agree (xs:=[⟨144764,1871,3031678,16366019915191435891,0⟩]) (by decide +kernel)
theorem region_upper_7_10 : RegionPlan 10 7 7 1771000 3031679 :=
  ⟨_,_,_,_,_,card_regionupper7_10,((cvregionupper7_10_0.join cvregionupper7_10_10).join (cvregionupper7_10_20.join (cvregionupper7_10_30.join cvregionupper7_10_40)))⟩
private def ns_regionwidth7_10 : List Node := unpackNodes 220 1666 2 17 26 1 10235892 0x61e76bc1536bd3ab79ad3a869f053300ca3dd6c407e7f3f2eeeb9bba932e2d5d714a83c52ddb20fed390bc5ef0499150e50d1339c1323400017a288 (unpackNodes 110 74974 11 21 78 5759 11775304 0x9a4e74c49a2e9cc39a2e44c39a2dd4c39a4ce4c49a2cfcc39a2c74c39a2bf4c39a4ad4c49a2ac4c39a2a1cc39a2964c39a480cc49a27c4c39a26d4c39a25ccc39a442cc49975f4c395b1a4c395676cc3953454c494bc0cc39458f4c393eb24c3937114c39306f4c4925064c391a50cc390e39cc39025a4c48f0e14c38defccc341fa422b352c89bc033178002892c14e34a589bc1bbeb0de0f75b870340c31bc339ba1bb335d69bc32fcb1bc0eba206f1ab3f0df3225c1bc25d3794c02b3e0023112f1bb30a3b1bc025bc001248be94d2f6dc1bc186f00de0d2a08702e0411bc2d1fc9bb2c5cc9bc2b6df1bc0b8bb86f15b820df295171bc1e5a214d009ee00126be31bb256c49bc000000011abe114d223c61bc0fff48de0749f8701e7e11bc1c5319bb0544707004e490700472686f041cf070 ([]))
private theorem card_regionwidth7_10 : RegionCard 10 7 4 153000 56968 921777 1871 6034075832182703554851 := by
  have hp : pageMix 10 7 153000 56968 921777 1871 0 10235401 ns_regionwidth7_10=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionwidth7_10_0 : Coverage 10 7 153000 56968 56968 56968 7 7 921777 1871 6034075832182703554851 1310710 1771000 0 7 :=
  agree (xs:=[⟨132593,2368,1469530,10234984201573454640,0⟩,⟨133291,2334,1544898,10419920215180682262,0⟩,⟨133772,2336,1580226,10509166391169561759,0⟩,⟨133606,2268,1615996,10595498230208259980,0⟩,⟨134118,2270,1654747,10691538431228473641,0⟩,⟨134600,2272,1691075,10782207410123477275,0⟩,⟨135002,2274,1721046,10857463657009927272,0⟩,⟨135291,2275,1742901,10912592280260639898,0⟩,⟨134858,2208,1762218,10959530449348655371,0⟩,⟨134977,2209,1770999,10981151443066164078,0⟩]) (by decide +kernel)
theorem region_width_7_10 : RegionPlan 10 7 4 1310710 1771000 :=
  ⟨_,_,_,_,_,card_regionwidth7_10,cvregionwidth7_10_0⟩
end Aster71.Bevel
end
end
section
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_regionupper7_11 : List Node := unpackNodes 1 336 8 18 32 1 11771186 0x1df1af473effcdc3d8f46cf8fcda573f30019001983cf461d83cd7962f459fcbcd591ff451c87cc0000004d8bbcd2626f444d8bcd0296f43c14bd0dce7f332c27d0b742f329303d0913df41f43bcc69b9f41557fcc4198f40b53fd018e0f30125bd2383ff2 (unpackNodes 1 785 11 21 76 7338 13900180 0xb44c05bbb44b4dbbb44a9dbbb449d5bbb42995bab44825bbb44735bbb4462dbbb4451dbbb42475bab442adbbb44145bbb43fcdbbb41ebdbab43c6dbbb43a85bbb43865bbb43615bbb4141dbab430b5bbb42d9dbbb42a1dbbb406d5bab421e5bbb0a81dbbaba6c5bbaaf1f5bbaa0945baa941f5bba83e7dbba71725bba5a8a5ba526522de4447da630d635878367f11ea438cda622843a96d1af5f0f542d952624276926200034800420cf26241b79a631a0368f32722996f40a1ba623336d9e70ce2707b3f81da623efc02630c4c307831d081e93d956263246b896d1848a0f53bdb42623af232620000000039f5f26238fd3a63164148f22164996f369612632a8ad9e70a98487b33af3262322f526309a5807826a641e92e9e72631ae5196d118e40f42a76e2632814a262 ([]))
private theorem card_regionupper7_11 : RegionCard 11 7 7 153000 62905 925562 1665 10416602557486279264507 := by
  have hp : pageMix 11 7 153000 62905 925562 1665 0 11770696 ns_regionupper7_11=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_11_0 : Coverage 11 7 153000 62905 62905 62905 7 7 925562 1665 10416602557486279264507 1928000 2146482 0 7 :=
  agree (xs:=[⟨138180,2314,1935304,13866742969871234719,0⟩,⟨138329,2315,1945930,13900687031935579133,0⟩,⟨138530,2316,1960540,13947486457942908560,0⟩,⟨138794,2318,1979134,14007202733473776047,0⟩,⟨139128,2320,2003041,14084371408565131466,0⟩,⟨139508,2323,2029604,14170433063361132681,0⟩,⟨139913,2325,2058823,14265795642104158853,0⟩,⟨140330,2328,2088042,14361588234813652763,0⟩,⟨140701,2330,2114605,14449092590788753689,0⟩,⟨140207,2256,2146481,14548748594822787595,0⟩]) (by decide +kernel)
private theorem cvregionupper7_11_10 : Coverage 11 7 153000 62905 62905 62905 7 7 925562 1665 10416602557486279264507 2146482 2613989 0 7 :=
  agree (xs:=[⟨140728,2260,2183669,14668805141103467215,0⟩,⟨141318,2264,2226170,14806933962022131187,0⟩,⟨141910,2268,2268671,14946199653954479888,0⟩,⟨141472,2199,2305859,15065093883073149045,0⟩,⟨142089,2201,2353672,15218805121566101635,0⟩,⟨142748,2206,2401485,15374000774278971221,0⟩,⟨143476,2211,2454611,15548217981042172577,0⟩,⟨143097,2143,2502424,15700640011173903353,0⟩,⟨143823,2149,2555550,15872187588312708264,0⟩,⟨144617,2155,2613988,16062863461283631841,0⟩]) (by decide +kernel)
private theorem cvregionupper7_11_20 : Coverage 11 7 153000 62905 62905 62905 7 7 925562 1665 10416602557486279264507 2613989 3210013 0 7 :=
  agree (xs:=[⟨145384,2159,2672426,16255420039808309815,0⟩,⟨145189,2097,2736177,16456634585128083489,0⟩,⟨146051,2104,2799928,16664958333436619380,0⟩,⟨145807,2043,2863679,16869354671334413389,0⟩,⟨146638,2049,2927430,17075625201563212927,0⟩,⟨147451,2055,2989245,17278025541816207754,0⟩,⟨147236,1997,3058235,17498678153506834685,0⟩,⟨148105,2004,3124638,17714388269536283857,0⟩,⟨149012,2011,3194004,17942286112492130005,0⟩,⟨142873,1665,3210012,17968343333231800401,0⟩]) (by decide +kernel)
theorem region_upper_7_11 : RegionPlan 11 7 7 1928000 3210013 :=
  ⟨_,_,_,_,_,card_regionupper7_11,(cvregionupper7_11_0.join (cvregionupper7_11_10.join cvregionupper7_11_20))⟩
private def ns_regionwidth7_11 : List Node := unpackNodes 225 1027 2 18 26 1 11493463 0x5c84d5990655bc5529a64ea914b5a6474d543d2a3fabd3c07637c9133fca2faa12bb82275492340a1ecfd1a9ce1623511d5e0d57508f3e04755000028a0fc (unpackNodes 113 72171 11 21 78 5889 12953180 0x9e4eacdf9e2e8cde9e2ddcde9e2d0cde9e2c44de9e2b64de9e2a74de9e2974de9e285cde9e2734de9e25ecde9e2494de9e2314de9e217cde9e1fbcde9e1dccde9e1bbcde9e1964de9e16e4de9e140cde9e10f4de9e0d7cde9a4cdcde968fbcde95fc6cde957604df94a0c4de93d304de92eb44de91e524de90bb5cde8f6774de42af223635ebb9c603a81000290b01543530c1c51c45b8e30fe0a072347d39c5341ab9c533b1a1c5335c91c60f0b68711aeea8e3324941c5261a815402d63800314719c6308f11c50290e000248599542f3001c51876e8e30d3f08722d99c9c52cb759c52bdaf9c62abc11c50b7788711559d0e3286f29c51dae315400bda00125c211c5244391c50000000019d8615420ff59c60f4dc8e206f340721d1269c51af0d9c504e5b8720476e0710423a87203b0e871 ([]))
private theorem card_regionwidth7_11 : RegionCard 11 7 4 153000 58245 925562 1665 6736812882673904186010 := by
  have hp : pageMix 11 7 153000 58245 925562 1665 0 11492973 ns_regionwidth7_11=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionwidth7_11_0 : Coverage 11 7 153000 58245 58245 58245 7 7 925562 1665 6736812882673904186010 1441781 1859750 0 7 :=
  agree (xs:=[⟨133924,2368,1569733,10939145738997383956,0⟩,⟨133739,2306,1598952,11014329495492028298,0⟩,⟨134300,2309,1640083,11122419158959873454,0⟩,⟨134902,2311,1685070,11241300060994252122,0⟩,⟨135365,2313,1719232,11332322684268344003,0⟩,⟨135723,2315,1745328,11402017231554685861,0⟩,⟨135318,2246,1768162,11460948480817211873,0⟩,⟨135684,2248,1795634,11532695666576939296,0⟩,⟨136123,2250,1828726,11619876913652902542,0⟩,⟨136536,2252,1859749,11701942819490742218,0⟩]) (by decide +kernel)
private theorem cvregionwidth7_11_10 : Coverage 11 7 153000 58245 58245 58245 7 7 925562 1665 6736812882673904186010 1859750 1928000 0 7 :=
  agree (xs:=[⟨136935,2254,1889608,11781368428193981178,0⟩,⟨137249,2255,1913602,11845411912305344448,0⟩,⟨137442,2256,1927999,11883961602359737477,0⟩]) (by decide +kernel)
theorem region_width_7_11 : RegionPlan 11 7 4 1441781 1928000 :=
  ⟨_,_,_,_,_,card_regionwidth7_11,(cvregionwidth7_11_0.join cvregionwidth7_11_10)⟩
private def ns_regionupper7_12 : List Node := unpackNodes 245 1220 2 18 26 1 12314157 0x65dcd6295a5e6ad5a94556a9152a914e9594abaa462f541e293d83d39145349453035e2b62926b79220011d3d11870913ade0eb8909d4d04ec90000193c7c (unpackNodes 1 773 11 21 80 6400 13918426 0xb58635c5b5660dc4b56545c4b5647dc4b5639dc4b562adc4b561adc4b58015c5b55f75c4b55e3dc4b55ce5c4b55b6dc4b559e5c4b55825c4b575bdc5b55445c4b5520dc4b54f95c4b54ce5c4b549edc4b5469dc4b56265c5b491a5c4ad56cdc4acbaadc4ac0cb5c4ab4a45c4aa7005c4a9976dc5a863adc4a72765c4a5be25c452497ae2443ea2670d672079365111ec43958267282a596f1ada58f642d61a674235b2650003600041fca26741697a6619f860f526f4117140609a663312a1eb0cbdc07b3f30ba663ea20a670c3f1079317b89ec3d10126624360970180958f63b5cba663a69b2660000000039634266385fda671609a8f420f5597135e4226729f1c1ea0a60407b32ffaa67314c82660994607a25f5a9ec2dadea661a694170113a00f6297e7266272c9a660efd00f60e8500f50e1a20f50dac98f5 ([]))
private theorem card_regionupper7_12 : RegionCard 12 7 7 153000 63306 925158 1781 10974291086526332619380 := by
  have hp : pageMix 12 7 153000 63306 925158 1781 0 12313667 ns_regionupper7_12=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_12_0 : Coverage 12 7 153000 63306 63306 63306 7 7 925158 1781 10974291086526332619380 1980000 2161958 0 7 :=
  agree (xs:=[⟨139028,2327,1989296,14220187427526716749,0⟩,⟨139196,2328,2001250,14259561506644670303,0⟩,⟨139398,2329,2015860,14307624082944741286,0⟩,⟨139630,2331,2031798,14360340587708244136,0⟩,⟨139896,2333,2050392,14421833466364975458,0⟩,⟨140151,2334,2068986,14483576936749202445,0⟩,⟨140419,2336,2087580,14545770963650008753,0⟩,⟨140687,2338,2106174,14608090760401424382,0⟩,⟨140072,2262,2130081,14684116529568106544,0⟩,⟨140514,2265,2161957,14788348573692714511,0⟩]) (by decide +kernel)
private theorem cvregionupper7_12_10 : Coverage 12 7 153000 63306 63306 63306 7 7 925158 1781 10974291086526332619380 2161958 2634777 0 7 :=
  agree (xs:=[⟨141037,2269,2199145,14910722527862929848,0⟩,⟨141549,2272,2236333,15033963824657991159,0⟩,⟨142075,2276,2273521,15157994935309065520,0⟩,⟨141598,2204,2310709,15278545992378166127,0⟩,⟨142256,2209,2358522,15434935160447241826,0⟩,⟨142984,2214,2411648,15610729507603383829,0⟩,⟨143728,2220,2464774,15788041319182621442,0⟩,⟨143411,2152,2517900,15959426140282536134,0⟩,⟨144205,2158,2576338,16152048272226561832,0⟩,⟨145003,2164,2634776,16346816889283430819,0⟩]) (by decide +kernel)
private theorem cvregionupper7_12_20 : Coverage 12 7 153000 63306 63306 63306 7 7 925158 1781 10974291086526332619380 2634777 3325604 0 7 :=
  agree (xs:=[⟨144713,2099,2693214,16536261393547925731,0⟩,⟨145574,2106,2756965,16746426216990104938,0⟩,⟨146424,2112,2820716,16959041191586944195,0⟩,⟨146160,2050,2884467,17165500037515335043,0⟩,⟨147150,2058,2958843,17411358017448059048,0⟩,⟨147972,2063,3022594,17624682260758846629,0⟩,⟨147828,2006,3096970,17864794674511987608,0⟩,⟨148792,2014,3169814,18107083512917303908,0⟩,⟨148607,1958,3244934,18351552630153597449,0⟩,⟨149645,1966,3325603,18618697513656670339,0⟩]) (by decide +kernel)
private theorem cvregionupper7_12_30 : Coverage 12 7 153000 63306 63306 63306 7 7 925158 1781 10974291086526332619380 3325604 3388347 0 7 :=
  agree (xs:=[⟨150452,1972,3388346,18828845347116934228,0⟩]) (by decide +kernel)
theorem region_upper_7_12 : RegionPlan 12 7 7 1980000 3388347 :=
  ⟨_,_,_,_,_,card_regionupper7_12,((cvregionupper7_12_0.join cvregionupper7_12_10).join (cvregionupper7_12_20.join cvregionupper7_12_30))⟩
private def ns_regionwidth7_12 : List Node := unpackNodes 228 812 2 18 26 1 12039953 0x5bb96585c254eca511214ddd64a39e4685a4277d3ef0a3b0ce371aa3319e2ed8d2af5a26cf2229da1e4191a21e15d4a118020d18908caa0466e0000290e64 (unpackNodes 115 71970 11 21 78 5973 13482457 0xa0aa14f0a0a964f0a0892cefa0a7d4f0a0a6f4f0a08694efa0a514f0a0a3fcf0a0836cefa0a19cf0a0a04cf0a07f6cefa09d4cf0a07c24efa099c4f0a097bcf0a07614efa09314f0a0906cf0a06dfcef9ffa74f0998244f098e34cef9872c4f097b6dcef9724acf096600cf095665cef948bc4f093738cf09218ccef90cb2cf0435ae23e366d31cc03d1b8002964815835c459cc1c7748e5100bf0733505b1cc3481c1cb342da9cc339be1cb0f4708731b0d40e532b099cc2649595802f308003184a9cc30c4f1cb02a9e80024b9a9592f54b1cb187760e50d47e0732dc4f9cc2cc099cb2bda49cc2ab1f1cb0b86a873155328e62850b9cb1d87815800acf00025a531cc240861cb0000000019ad995920a011cb0f3470e606d0d8731cb831cb1a91c9cb04bf4073045f007303fc687303979073 ([]))
private theorem card_regionwidth7_12 : RegionCard 12 7 3 153000 59085 925158 1781 6267850345274842261715 := by
  have hp : pageMix 12 7 153000 59085 925158 1781 0 12039463 ns_regionwidth7_12=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionwidth7_12_0 : Coverage 12 7 153000 59085 59085 59085 7 7 925158 1781 6267850345274842261715 1572852 1980000 0 7 :=
  agree (xs:=[⟨136400,2342,1776186,11812398569956463749,0⟩,⟨136690,2275,1852616,12017873003564489949,0⟩,⟨137547,2279,1916308,12194211281842962812,0⟩,⟨137402,2212,1964076,12323449117321164300,0⟩,⟨137611,2213,1979999,12366865066421452839,0⟩]) (by decide +kernel)
theorem region_width_7_12 : RegionPlan 12 7 3 1572852 1980000 :=
  ⟨_,_,_,_,_,card_regionwidth7_12,cvregionwidth7_12_0⟩
end Aster71.Bevel
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_regionupper7_13 : List Node := unpackNodes 248 1126 2 18 26 1 12670083 0x65f5562aaa5edea5afe257092530064e9354ab7e4674e422023dba23942e34875302ae2b86a26d5e221861d5021866513a860ec6209dde04f0a00002982d8 (unpackNodes 124 79853 11 21 78 6495 14280062 0xae906560ae701d5fae6f355fae6e455fae6d3d5fae6c255fae6afd5fae69bd5fae68655fae66ed5fae65655fae63ad5fae61d55fae5fcd5fae5dad5fae5b455fae781560ae55cd5fae52a55fae4f2d5fae4b4d5fae47055fae42355fae3ccd5fa88c3d5fa4b6ad5fa3ec8d5fa309dd5fa20a755fa0e99d5f9fa1755f9e2ad55f49a6a2723b6891f503ef28002d6519793a9d69f41f2848fb1171e07e39d7c1f43986b1f53912a1f5387b99f410a4e87e1dae20fb376a31f42a0aa97803235001364ae9f53582d9f402d6a801284bd17833ffb9f41af578fb0e8c407e3258a1f5314651f4305119f52f1761f40caff07e178658fb2ca3e1f520a8d97700ba100129afc1f527f4c1f4000000011c82c978245881f510dc80fa079d007e201781f51dac91f4055a107e04f0787e0484307e0415407e ([]))
private theorem card_regionupper7_13 : RegionCard 13 7 7 153000 64246 922174 1721 11820042925835221079775 := by
  have hp : pageMix 13 7 153000 64246 922174 1721 0 12669593 ns_regionupper7_13=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_13_0 : Coverage 13 7 153000 64246 64246 64246 7 7 922174 1721 11820042925835221079775 2104000 2444006 0 7 :=
  agree (xs:=[⟨140089,2281,2113296,15071841070959791284,0⟩,⟨140300,2283,2127906,15121158523637832567,0⟩,⟨140597,2285,2149157,15193294146202958104,0⟩,⟨140996,2287,2178376,15292706354899581015,0⟩,⟨141524,2291,2215564,15420264868113567657,0⟩,⟨142054,2295,2252752,15548917307039884058,0⟩,⟨142572,2298,2289940,15678197189555660709,0⟩,⟨142159,2226,2332441,15819995683007451612,0⟩,⟨142891,2231,2385567,16001687401308876756,0⟩,⟨143706,2237,2444005,16203586073527359091,0⟩]) (by decide +kernel)
private theorem cvregionupper7_13_10 : Coverage 13 7 153000 64246 64246 64246 7 7 922174 1721 11820042925835221079775 2444006 3166516 0 7 :=
  agree (xs:=[⟨144415,2240,2497131,16388805693358333586,0⟩,⟨144266,2175,2560882,16601275621814376861,0⟩,⟨145134,2181,2624633,16821545645179280269,0⟩,⟨144947,2118,2688384,17037521076165999496,0⟩,⟨145926,2124,2762760,17292338231786708712,0⟩,⟨146941,2132,2837136,17550509594224875761,0⟩,⟨146802,2070,2911512,17800360787016619907,0⟩,⟨147943,2079,2996513,18094296755942627815,0⟩,⟨147899,2020,3081514,18381654431756994114,0⟩,⟨149043,2030,3166515,18675374935750807263,0⟩]) (by decide +kernel)
private theorem cvregionupper7_13_20 : Coverage 13 7 153000 64246 64246 64246 7 7 922174 1721 11820042925835221079775 3166516 3566681 0 7 :=
  agree (xs:=[⟨148956,1973,3251516,18963081925794037949,0⟩,⟨150128,1983,3340155,19268995488884268309,0⟩,⟨150117,1930,3432181,19581231344826204761,0⟩,⟨151410,1940,3533055,19929374997535294429,0⟩,⟨147338,1721,3566680,20028009448133848684,0⟩]) (by decide +kernel)
theorem region_upper_7_13 : RegionPlan 13 7 7 2104000 3566681 :=
  ⟨_,_,_,_,_,card_regionupper7_13,(cvregionupper7_13_0.join (cvregionupper7_13_10.join cvregionupper7_13_20))⟩
private def ns_regionwidth7_13 : List Node := unpackNodes 232 743 2 18 26 1 12375786 0x5bee158ed2551615191d4dfc14a561469f54320e3efe53b1953725d332492f1652b29626d0d229fd1e6511a21115d55119420d24d08c6d0464d000019505c (unpackNodes 1 753 11 21 79 6062 13824775 0xabedad77abcd6576abcc8576abcb9576abca9d76abc97d76abc85d76abc71d76abe54577abc45576abc2cd76abc12576abbf4d76abbd5576abbb2d76abb8d576abd5ad77abb36d76abb04576abacd576aba90576aba4c576a76ab576a3475576a2a34d76a20a6d77a120ed76a03c9d769f3bbd769e199d769cd085769b5995764d11eabb3fd4da460c96907332d231d23f26824625b2a15d18fd08e83e61ca463df5f2463d830a463d089a46183248e8243c215d3bfa6a462f8191d10bcc40743ac5e2463a1b3a460b6778732de559d238a062462178e15c163dc0e936ec924635e2c2450000000034f61a4633de7a46144388e71e56f95e316f3246268689d1097640742e9fda462d100a4608b25073229991d229984a4617f4195c0fa1b0e925a13a462363da450d87f0e90d17e0e80cb4a0e80c4f20e8 ([]))
private theorem card_regionwidth7_13 : RegionCard 13 7 3 153000 59963 922174 1721 6701275266334966142589 := by
  have hp : pageMix 13 7 153000 59963 922174 1721 0 12375295 ns_regionwidth7_13=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionwidth7_13_0 : Coverage 13 7 153000 59963 59963 59963 7 7 922174 1721 6701275266334966142589 1703923 2104000 0 7 :=
  agree (xs:=[⟨137490,2334,1865764,12416382070664959137,0⟩,⟨138442,2306,1962547,12691104157168473877,0⟩,⟨138709,2241,2042113,12913338331662395899,0⟩,⟨139536,2245,2103999,13092002818899106782,0⟩]) (by decide +kernel)
theorem region_width_7_13 : RegionPlan 13 7 3 1703923 2104000 :=
  ⟨_,_,_,_,_,card_regionwidth7_13,cvregionwidth7_13_0⟩
private def ns_regionupper7_14 : List Node := unpackNodes 1 194 8 18 32 1 13867053 0x1b9c4fb6b21fed9f00fb644c7ed8199fa003040174bffb59873ed5734fb51b0be938abfb4a3f3ed190efb42393ecf87ffb39f87ecd70efb31517e80000002d33feca2cefa247bfec803bfb1b993ec5c6dfb1296fec3831fb097d7ec13a8fb00547ee9e9cf9 (unpackNodes 1 740 11 21 76 7557 15833545 0xb9ae95e7b9ad8de7b98d15e6b9ab5de7b98ab5e6b9a8dde7b98805e6b9a5f5e7b984e5e6b9a29de7b9814de6b99eb5e7b99c7de7b97aa5e6b9977de7b97535e6b9917de7b96ea5e6b98a4de7b966ade6b9817de7b91b7de6b07d15e7afb4f5e6af160de7ae4415e7ad3c9de6ac53dde7ab104de6a9e105e7a84c15e6a6bc6de7529f52f34472ba750d76e87c368469f843ac6a75284279781ae680fc42b1f27442381a740003c00041d0ea7541466a7519cb20fa26d0997a3ffb8a7432ade9f60ca8d07e3eba92753dfafa750c21c07c30f531f83c3a7a7423b91179179858fb3a6d32753948d27400000000383f627536f3ea74159ad8fb200d2179345bda7528b931f60a0ef87e3147ca752f80d274093aa87d2470c9f72bd12a751933d178107418fc278b0a752525b274 ([]))
private theorem card_regionupper7_14 : RegionCard 14 7 7 153000 64781 988884 1896 12640155256995930946642 := by
  have hp : pageMix 14 7 153000 64781 988884 1896 0 13866563 ns_regionupper7_14=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_14_0 : Coverage 14 7 153000 64781 64781 64781 7 7 988884 1896 12640155256995930946642 2154000 2536507 0 7 :=
  agree (xs:=[⟨140978,2297,2167281,15514712485432609333,0⟩,⟨141230,2298,2185875,15579562346286934744,0⟩,⟨141610,2301,2212438,15672582282251062524,0⟩,⟨142060,2304,2244314,15784965586811506464,0⟩,⟨142511,2307,2276190,15898036498232579908,0⟩,⟨141946,2233,2308066,16007348317413860129,0⟩,⟨142613,2238,2355879,16173772728794169545,0⟩,⟨143429,2244,2414317,16378885994856666669,0⟩,⟨144236,2249,2472755,16586489954687959206,0⟩,⟨144055,2181,2536506,16805066782688824389,0⟩]) (by decide +kernel)
private theorem cvregionupper7_14_10 : Coverage 14 7 153000 64781 64781 64781 7 7 988884 1896 12640155256995930946642 2536507 3397142 0 7 :=
  agree (xs:=[⟨145084,2189,2610882,17066711285140453287,0⟩,⟨146089,2195,2685258,17331852229984683850,0⟩,⟨146014,2132,2759634,17585643381866121450,0⟩,⟨147176,2141,2844635,17887346897550766287,0⟩,⟨147179,2080,2929636,18179605724899243158,0⟩,⟨148325,2089,3014637,18480823103880011752,0⟩,⟨148419,2031,3110263,18810900423019723012,0⟩,⟨149709,2042,3205889,19150458066084033135,0⟩,⟨149753,1986,3301515,19479771649747170186,0⟩,⟨151012,1996,3397141,19820108690868842454,0⟩]) (by decide +kernel)
private theorem cvregionupper7_14_20 : Coverage 14 7 153000 64781 64781 64781 7 7 988884 1896 12640155256995930946642 3397142 3745015 0 7 :=
  agree (xs:=[⟨151166,1944,3503392,20186314852217864890,0⟩,⟨151335,1896,3609101,20554637826252369790,0⟩,⟨152588,1904,3711036,20913805276517909004,0⟩,⟨152781,1896,3745014,21034171984777743930,0⟩]) (by decide +kernel)
theorem region_upper_7_14 : RegionPlan 14 7 7 2154000 3745015 :=
  ⟨_,_,_,_,_,card_regionupper7_14,(cvregionupper7_14_0.join (cvregionupper7_14_10.join cvregionupper7_14_20))⟩
private def ns_regionwidth7_14 : List Node := unpackNodes 237 280 2 18 26 1 13604854 0x58725557ba521464e4b14b1ca473e143eb6403c23c40938baa34e5230d152d1c62925e24ffd212121cf2918fb214dbe10a650c9060861e042d900002a46d8 (unpackNodes 1 728 11 21 80 6204 15005764 0xafd9c597afd8cd97afd7bd97afd69d97afd56597afd42597afd2bd97afd14597afcfad97afcdf597afcc1597afca1597afc7ed97afc58597afc2f597afc01d97afbd0d97afb99d97afb5e597afb1c597aa7c4597a728fd97a68ddd97a5e28597a524cd97a4520597a3670d97a2604597a1394d979fecf5979e74fd979cc9fd974dc2d2cc40583a540c9a6875334751de3f77e25325c851641948b0ef3eb5b2543e0752520003e0003dbc1a543d334254181618ec245ae9663c06d2542f61d1db0bcfb0773ab1ba5439f5ca540b4b30752db2d9dd38573a54213b6964162020ef366662533561b253000000003460b254331fe2531404d8ed1ddac166308c025325d101dc094c48772dae2a542bfbb2530881f07621bb19dd287c1a54173f01640f2118ee247472542233d2530d0518ee0ca400ee0c33d0ed0bdc28ee ([]))
private theorem card_regionwidth7_14 : RegionCard 14 7 3 153000 61371 988884 1896 7528345440807214707053 := by
  have hp : pageMix 14 7 153000 61371 988884 1896 0 13604364 ns_regionwidth7_14=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionwidth7_14_0 : Coverage 14 7 153000 61371 61371 61371 7 7 988884 1896 7528345440807214707053 1834994 2154000 0 7 :=
  agree (xs:=[⟨139505,2333,2020601,13471131339139996972,0⟩,⟨140313,2283,2128986,13795596099285651899,0⟩,⟨139770,2213,2153999,13867478048693658470,0⟩]) (by decide +kernel)
theorem region_width_7_14 : RegionPlan 14 7 3 1834994 2154000 :=
  ⟨_,_,_,_,_,card_regionwidth7_14,cvregionwidth7_14_0⟩
end Aster71.Bevel
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_regionupper7_15 : List Node := unpackNodes 252 717 2 18 26 1 13627784 0x62be95f7965b5fd57ee253b79501aa4bc9548022439793fa823b2753711a327d52e442299fd25462209551c1ea1765512d5a0e17d0973204b5900002a4324 (unpackNodes 1 748 11 21 80 6591 15186894 0xbaeb2df1bacacdf0bac9d5f0bac8cdf0bac7b5f0bae5fdf1bac545f0bac3e5f0bac26df0bac0ddf0babf2df0badcbdf1babb55f0bab925f0bab6c5f0bab42df0bad0cdf1baae3df0baaacdf0baa705f0baa2cdf0b8175df0b2100df1b14da5f0b0975df0afcca5f0aeea4df0ae09fdf1accf7df0ab8d8df0aa208df0a880edf053b0b2f9453cfa790d89007c373ee1fc447bd27928b5017a1b45e8fe4386d278430fd2780003b00042abda7942247a791a1498fb2768197d40dfda783361a1f90cdca87f3fa5b2793ee982790c3d407c31cb61fc3d2f82782443f97b1805c8fd3b68fa793a4762780000000039410a7937f7d27815f610fc20b8017c3563ea792988c1f90a48507f325162793089b2780960087d2552e9fb2cd6627919c7797a10e180fe2886f279261a52780e8a00fd0e1258fc0db4f0fd0d3958fc ([]))
private theorem card_regionupper7_15 : RegionCard 15 7 7 153000 65194 947067 1921 13139218735703506650864 := by
  have hp : pageMix 15 7 153000 65194 947067 1921 0 13627294 ns_regionupper7_15=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_15_0 : Coverage 15 7 153000 65194 65194 65194 7 7 947067 1921 13139218735703506650864 2235000 2686569 0 7 :=
  agree (xs:=[⟨142235,2311,2250937,16015868693817846283,0⟩,⟨142502,2313,2269531,16082914103530323574,0⟩,⟨142722,2314,2285469,16140607005285318755,0⟩,⟨142121,2240,2314688,16241455543570545423,0⟩,⟨142709,2244,2357189,16391815235890339658,0⟩,⟨143528,2250,2415627,16600637571061062346,0⟩,⟨144350,2256,2474065,16811540228481190749,0⟩,⟨144171,2188,2537816,17033756383158281576,0⟩,⟨145189,2195,2612192,17300002129995313801,0⟩,⟨146227,2203,2686568,17569806403234745534,0⟩]) (by decide +kernel)
private theorem cvregionupper7_15_10 : Coverage 15 7 153000 65194 65194 65194 7 7 947067 1921 13139218735703506650864 2686569 3704393 0 7 :=
  agree (xs:=[⟨146266,2139,2771569,17865478627145575597,0⟩,⟨147433,2148,2856570,18173254259258171145,0⟩,⟨147576,2088,2952196,18507665646357413691,0⟩,⟨148870,2098,3047822,18854223600576600481,0⟩,⟨149097,2041,3154073,19226072813619658465,0⟩,⟨149312,1987,3260324,19601724583703079558,0⟩,⟨150707,1998,3366575,19983499499407991718,0⟩,⟨150852,1945,3472826,20357412604781600771,0⟩,⟨152392,1958,3589702,20780380904224094798,0⟩,⟨152874,1921,3704392,21187283746574526719,0⟩]) (by decide +kernel)
private theorem cvregionupper7_15_20 : Coverage 15 7 153000 65194 65194 65194 7 7 947067 1921 13139218735703506650864 3704393 3923349 0 7 :=
  agree (xs:=[⟨154054,1921,3813870,21582960958858050124,0⟩,⟨155234,1921,3923348,21985479642529210833,0⟩]) (by decide +kernel)
theorem region_upper_7_15 : RegionPlan 15 7 7 2235000 3923349 :=
  ⟨_,_,_,_,_,card_regionupper7_15,(cvregionupper7_15_0.join (cvregionupper7_15_10.join cvregionupper7_15_20))⟩
private def ns_regionwidth7_15 : List Node := unpackNodes 1 192 8 18 32 1 13397540 0x1a606f16655bc58c62f15fca7c5702df0003040163edf1557b7c547a9f14df8bc12a75f146dd7c50c3cf13f31fc4ed1cf1374efc4cd27f12f093c00000002b1c7c49b39f022c8fc47a3cf11a4cbc4580df111b33c43576f109037c41296f100453c687cfef (unpackNodes 1 738 11 21 75 7257 15276654 0xb250f5abb2500dabb22fadaab24e15abb22d8daab24bd5abb22b1daab2493dabb22855aab2463dabb2251daab242b5abb2214daab23e9dabb21ccdaab239adabb21775aab233cdabb210f5aab22ca5abac888daaa9f6fdaba9437daaa8bc1daba7e74daaa7395daba65625aba53abdaaa43a45aba2db5daaa18b3dab9fd015aa4f3cfad541a3da5c0d035078342c49e340e3da5c2698a16919cb48f23ff0925b3f957a5c3f179a5c3e91a25c18b778f02534616b3d50da5b30a979e30c0830783c1b6a5c3b624a5c0b9dc0772ee791e439b0625b2236d96a169898f137f4025c36d9325b0000000035d9fa5c3499d25b14ad58f11eaca16a321aea5c26f5f9e2099f98792f249a5c2d6e725b08d2c07822d871e329e4825c181661690fba20f225ca6a5c237dba5b ([]))
private theorem card_regionwidth7_15 : RegionCard 15 7 4 153000 62208 947067 1921 9090653157776743298729 := by
  have hp : pageMix 15 7 153000 62208 947067 1921 0 13397050 ns_regionwidth7_15=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionwidth7_15_0 : Coverage 15 7 153000 62208 62208 62208 7 7 947067 1921 9090653157776743298729 1966065 2235000 0 7 :=
  agree (xs:=[⟨140274,2302,2108084,14111594047210667792,0⟩,⟨140248,2234,2171542,14307983423057632854,0⟩,⟨141107,2239,2234999,14508036634883697693,0⟩]) (by decide +kernel)
theorem region_width_7_15 : RegionPlan 15 7 4 1966065 2235000 :=
  ⟨_,_,_,_,_,card_regionwidth7_15,cvregionwidth7_15_0⟩
private def ns_regionupper7_16 : List Node := unpackNodes 257 746 2 18 26 1 13844455 0x64ded612595d591597a55588951d4e4d6bd49455450e540c713c705380b1339792f16d2a89926152214951c9c517e6d1329d0e665099d904d0500001a6c5c (unpackNodes 1 749 11 21 80 6710 15434250 0xbe3a1e0cbe39160cbe188e0bbe36de0cbe16260bbe344e0cbe32d60cbe11e60bbe2fae0cbe0e760bbe2c060cbe29e60cbe083e0bbe253e0cbe031e0bbe1fae0cbe1c760cbdf98e0bbe151e0cbdf1760bbe0c260cbe06ee0cbde19e0bb955960cb3c4e60bb314de0cb22f1e0cb1107e0bb00c5e0caea8ae0bad53160cabace60c550bd305469512850dde587f38243a0445b53a842996d1821b9bf90144f3b285444432830003a80043de6a8443552a841ab85901280d618342263a84346f02030cf8d88040ccca8440272a850c8b787f329e3a043e66128424f77182186c71013c7f72843b713a84000000003a4eba8439174284166bc1012145a98236771a852a681a030a604080334232843186c284099d10802609da042daec2841a5d2982111b4101294cd28426e4ca840eda51020e6049010df2d1010d82e101 ([]))
private theorem card_regionupper7_16 : RegionCard 16 7 7 153000 66369 836970 1841 14242079660261381622388 := by
  have hp : pageMix 16 7 153000 66369 836970 1841 0 13843965 ns_regionupper7_16=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_16_0 : Coverage 16 7 153000 66369 66369 66369 7 7 836970 1841 14242079660261381622388 2316000 3073040 0 7 :=
  agree (xs:=[⟨142772,2265,2339906,16940913777316368253,0⟩,⟨143367,2269,2382407,17099353334098507018,0⟩,⟨144194,2275,2440845,17318893568096728936,0⟩,⟨145026,2281,2499283,17541228779544829951,0⟩,⟨144963,2212,2573659,17811464164461481297,0⟩,⟨146155,2221,2658660,18132841174314314980,0⟩,⟨146341,2157,2754286,18484201443958933002,0⟩,⟨147806,2168,2860537,18886603584220581461,0⟩,⟨148084,2108,2966788,19276646530198809990,0⟩,⟨149533,2119,3073039,19681554077322211289,0⟩]) (by decide +kernel)
private theorem cvregionupper7_16_10 : Coverage 16 7 153000 66369 66369 66369 7 7 836970 1841 14242079660261381622388 3073040 4101683 0 7 :=
  agree (xs:=[⟨149906,2063,3189915,20110458452186385542,0⟩,⟨150382,2010,3317416,20582223523993139941,0⟩,⟨152074,2023,3444917,21068088078443146679,0⟩,⟨152486,1972,3572418,21536952472762378918,0⟩,⟨152867,1923,3699919,22007636387886031435,0⟩,⟨153221,1876,3827420,22480116320807670584,0⟩,⟨155002,1891,3964551,23000897773657006989,0⟩,⟨155410,1846,4101682,23507016517632815320,0⟩]) (by decide +kernel)
theorem region_upper_7_16 : RegionPlan 16 7 7 2316000 4101683 :=
  ⟨_,_,_,_,_,card_regionupper7_16,(cvregionupper7_16_0.join cvregionupper7_16_10)⟩
private def ns_regionwidth7_16 : List Node := unpackNodes 1 194 8 18 32 1 13644596 0x1b33af7698cfdd98e6f763393e17be6f600304016f49f758393dd5390f850cffdd3411f749293dd160ff841403dcf4dff739217dcd3f8f730cdbdc0000002c8d3dca118f723f4bdc7ee0f81b317dc5b18f71253fdc37a0f8095afdc1369f700573de93a8f6 (unpackNodes 1 741 11 21 76 7447 15584532 0xb6fa05d1b6d98dd0b6f7f5d1b6d755d0b6f58dd1b6d4cdd0b6f2ddd1b6d1ddd0b6efb5d1b6ce85d0b6ec0dd1b6ca8dd0b6e7cdd1b6c5edd0b6e2bdd1b6c06dd0b6dcb5d1b6b9cdd0b6d56dd1b6b1cdd0b6cc95d1b6a7edd0b1903dd1ad2cf5d0ac912dd1aba565d0aadcbdd1a9bdddd0a8b97dd1a755fdd0a600add1a43f55d0518de2e9437db26c0d40887a35c749f1429f0a6b27a1d9721a9718f941c3c26b414bd26b0003b80040e6aa6c4043e26b196478f62651a9753f186a6b31ff31ef0c76f87c3ddcca6c3d070a6b0bf1587a304e21f13b665a6b232d01731753d0f839a0626c3868da6a00000000377b426c3634626b1546c0f71fa6797433a64a6c281b69ee09e8387c309e2a6c2edd5a6b0916f07b23f791f02b3b3a6c18d32972103580f827050a6c24a7d26b ([]))
private theorem card_regionwidth7_16 : RegionCard 16 7 4 153000 63836 836970 1841 9999417287407450087595 := by
  have hp : pageMix 16 7 153000 63836 836970 1841 0 13644106 ns_regionwidth7_16=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionwidth7_16_0 : Coverage 16 7 153000 63836 63836 63836 7 7 836970 1841 9999417287407450087595 2097136 2316000 0 7 :=
  agree (xs:=[⟨141643,2276,2239967,15308139137254897027,0⟩,⟨142694,2282,2315999,15568554778120841223,0⟩]) (by decide +kernel)
theorem region_width_7_16 : RegionPlan 16 7 4 2097136 2316000 :=
  ⟨_,_,_,_,_,card_regionwidth7_16,cvregionwidth7_16_0⟩
end Aster71.Bevel
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_regionupper7_17 : List Node := unpackNodes 1 186 9 18 32 1 14741105 0xdca6c09abe28133c6702640fe04c04840400bd002e719025933604aae7409468f8126e210249d5a048bafc090730811ed930239c26066aa7408c3968080000002cc960450e7c089053810fd65021b3ca042d8a408491c8106e1f02093c2040961c08008a81591d901 (unpackNodes 1 728 11 21 76 7772 16709774 0xbeea2612bec91e11bee6de12bec59e11bee32612bec19611beded612bebd0611bed9de12beb7ae11bed42612beb17611becd6612beaa2e11bec57612bea17e11bebbfe12be972611beb09612be8a9611bea2a612be7b2611be917e12be67e611be7bde12be4f9611be058e12b0452611af22ce12ad9e4e11ac23be12aa393611546bc30945e17a870dcae88037982206450c028728fc49821b698903441c4287437e72860003e00042f34a864279b2871a3e81012786b185411a5286339aba050ccfb8813fc25a873ef6a2870c44687f31a9a2063d354a872427698317fef9033b1c9a863a01e2860000000038e95287378f2a8615d071022063798434d7e2872909a2040a2b5082319162862fe1fa87093d988024aca2062beffa86194e2183107ce10327a0c287252fd286 ([]))
private theorem card_regionupper7_17 : RegionCard 17 7 7 153000 66622 831650 1645 15003171158065590407649 := by
  have hp : pageMix 17 7 153000 66622 831650 1645 0 14740615 ns_regionupper7_17=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionupper7_17_0 : Coverage 17 7 153000 66622 66622 66622 7 7 831650 1645 15003171158065590407649 2390000 3277197 0 7 :=
  agree (xs:=[⟨143951,2275,2421875,17385094700325284426,0⟩,⟨144550,2279,2464376,17547479799506923023,0⟩,⟨144303,2210,2522814,17763594047648730898,0⟩,⟨145476,2218,2607815,18084776811599530158,0⟩,⟨146656,2226,2692816,18410992363295607549,0⟩,⟨146994,2164,2799067,18804719683780190298,0⟩,⟨147505,2117,2905318,19204042033121769622,0⟩,⟨148876,2116,3022194,19646869022307708349,0⟩,⟨149386,2060,3149695,20122714125438239089,0⟩,⟨149927,2010,3277196,20600987231737169346,0⟩]) (by decide +kernel)
private theorem cvregionupper7_17_10 : Coverage 17 7 153000 66622 66622 66622 7 7 831650 1645 15003171158065590407649 3277197 4280017 0 7 :=
  agree (xs:=[⟨151578,2021,3404697,21087898794503865963,0⟩,⟨151980,1969,3532198,21562680204887242895,0⟩,⟨152370,1920,3659699,22039569010989890741,0⟩,⟨154318,1936,3808450,22611675766741907789,0⟩,⟨154923,1891,3957201,23167167280235420898,0⟩,⟨155399,1847,4098433,23694583509555777350,0⟩,⟨156056,1806,4257318,24290459245632901296,0⟩,⟨152379,1645,4280016,24361216709478415310,0⟩]) (by decide +kernel)
theorem region_upper_7_17 : RegionPlan 17 7 7 2390000 4280017 :=
  ⟨_,_,_,_,_,card_regionupper7_17,(cvregionupper7_17_0.join cvregionupper7_17_10)⟩
private def ns_regionwidth7_17 : List Node := unpackNodes 1 219 8 18 32 1 14609226 0x1a98afc67217f18f3dfc606d7f1727bfb0025c0165e5fc55e7bf1491afc4e967f12b5efc46c3fec003e00432eff0fd19fc3b50bf0dd39fc3340bf0bc9dfc2b03bf09b58fc229f7f07981fc1a197f0572ffc11787f0347ffc08c2ff0118afc00003f2c276fb (unpackNodes 1 723 11 21 76 7591 16509632 0xba7dc5eeba5cc5edba7a7deeba5945edba575dedba74bdeeba5315edba50bdedba6d9deeba4b75edba4875edba64bdeeba41cdedba3e0dedba5955eeba3575edba308dedba4a95eeba253dedba1eadedba36d5eeba0f5dedba065dedba1badeeb9f0ededb9e415edb1f635eeabce1dedaa8f1deda94455eea79185eda5c475ed5231f2f74406fa780d6c487d361ce1fa4317427727fbb17a1aac60fd4243c278418c42760003e8004136f27840a3aa78198310fb2653917b3f608a78320c69f80c72c07e3df212783d2852780be8907c3039a9fa3b6bc2782316697a174978fd39597a773842927700000000372e327835d94277150d80fb1f76217c33197a7727ced9f909c4507e300b0a782e3eba7708ef087d2375d9fa2a877278186151790fece0fd2643827823e35277 ([]))
private theorem card_regionwidth7_17 : RegionCard 17 7 4 153000 65072 831650 1645 10993277967269518871617 := by
  have hp : pageMix 17 7 153000 65072 831650 1645 0 14608736 ns_regionwidth7_17=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvregionwidth7_17_0 : Coverage 17 7 153000 65072 65072 65072 7 7 831650 1645 10993277967269518871617 2228207 2390000 0 7 :=
  agree (xs:=[⟨143886,2300,2389999,16460041329128939921,0⟩]) (by decide +kernel)
theorem region_width_7_17 : RegionPlan 17 7 4 2228207 2390000 :=
  ⟨_,_,_,_,_,card_regionwidth7_17,cvregionwidth7_17_0⟩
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

def altStart (b u : ℕ) : ℕ :=
  if u = 6 ∧ b = 2 then 461530 else
  if u = 6 ∧ b = 3 then 434406 else
  131071*b

def altEnd (b u : ℕ) : ℕ :=
  if u = 5 ∧ b = 15 then 2044000 else
  if u = 6 ∧ b = 2 then 1387000 else
  if u = 6 ∧ b = 3 then 1482000 else
  if u = 6 ∧ b = 4 then 1597000 else
  if u = 6 ∧ b = 5 then 1624000 else
  if u = 6 ∧ b = 6 then 1717000 else
  if u = 6 ∧ b = 7 then 1765000 else
  if u = 6 ∧ b = 8 then 1810000 else
  if u = 6 ∧ b = 9 then 1900000 else
  if u = 6 ∧ b = 10 then 1951000 else
  if u = 6 ∧ b = 11 then 1994000 else
  if u = 6 ∧ b = 12 then 2076000 else
  if u = 6 ∧ b = 13 then 2128000 else
  if u = 6 ∧ b = 14 then 2174000 else
  if u = 6 ∧ b = 15 then 2276000 else
  if u = 6 ∧ b = 16 then 2310000 else
  if u = 6 ∧ b = 17 then 2348000 else
  if u = 7 ∧ b = 9 then 1633000 else
  if u = 7 ∧ b = 10 then 1771000 else
  if u = 7 ∧ b = 11 then 1928000 else
  if u = 7 ∧ b = 12 then 1980000 else
  if u = 7 ∧ b = 13 then 2104000 else
  if u = 7 ∧ b = 14 then 2154000 else
  if u = 7 ∧ b = 15 then 2235000 else
  if u = 7 ∧ b = 16 then 2316000 else
  if u = 7 ∧ b = 17 then 2390000 else
  (b+u)*178334+1

def widthFloor (b u : ℕ) : ℕ :=
  if u = 6 ∧ b = 17 then 3 else
  if u = 7 ∧ b = 9 then 5 else
  if u = 7 ∧ b = 10 then 4 else
  if u = 7 ∧ b = 11 then 4 else
  if u = 7 ∧ b = 12 then 3 else
  if u = 7 ∧ b = 13 then 3 else
  if u = 7 ∧ b = 14 then 3 else
  if u = 7 ∧ b = 15 then 4 else
  if u = 7 ∧ b = 16 then 4 else
  if u = 7 ∧ b = 17 then 4 else
  2

theorem regions {b u h : ℕ} (hp : Pending b u h) :
    RegionPlan b u u (altEnd b u) ((b+u)*178334+1) ∧
    (altStart b u = 131071*b ∨ RegionPlan b u u (131071*b) (altStart b u)) ∧
    (widthFloor b u < start u ∨ RegionPlan b u (widthFloor b u) (131071*b) (altEnd b u)) := by
  rcases hp.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩
  · exact ⟨region_upper_5_15, .inl rfl, .inl (by decide +kernel)⟩
  · interval_cases b
    · exact ⟨region_upper_6_2, .inr region_lower_6_2, .inl (by decide +kernel)⟩
    · exact ⟨region_upper_6_3, .inr region_lower_6_3, .inl (by decide +kernel)⟩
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
    · exact ⟨region_upper_6_17, .inl rfl, .inr region_width_6_17⟩
  · interval_cases b
    · exact ⟨region_upper_7_9, .inl rfl, .inr region_width_7_9⟩
    · exact ⟨region_upper_7_10, .inl rfl, .inr region_width_7_10⟩
    · exact ⟨region_upper_7_11, .inl rfl, .inr region_width_7_11⟩
    · exact ⟨region_upper_7_12, .inl rfl, .inr region_width_7_12⟩
    · exact ⟨region_upper_7_13, .inl rfl, .inr region_width_7_13⟩
    · exact ⟨region_upper_7_14, .inl rfl, .inr region_width_7_14⟩
    · exact ⟨region_upper_7_15, .inl rfl, .inr region_width_7_15⟩
    · exact ⟨region_upper_7_16, .inl rfl, .inr region_width_7_16⟩
    · exact ⟨region_upper_7_17, .inl rfl, .inr region_width_7_17⟩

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
  have htop : altitude d H < (H.totalDegree+Raw.index H)*178334+1 := by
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
