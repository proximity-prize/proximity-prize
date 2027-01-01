import ProximityPrize.SubmissionLower.LowTrialWindows19
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
section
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
def cutoff (_b _u : ℕ) : ℕ := 590

def Pending (b u h : ℕ) : Prop :=
  590 < h ∧ cutoff b u < h ∧
    ((u = 5 ∧ b = 15) ∨ (u = 6 ∧ 2 ≤ b ∧ b ≤ 17) ∨ (u = 7 ∧ 9 ≤ b ∧ b ≤ 17))

def Discharged (b u h : ℕ) : Prop :=
  AtHeight b u h ∨ ∃ U, 0 < U ∧ U ≤ 923 ∧ h ≤ U ∧ LocalAt U b u h

theorem isolate {b u h : ℕ} (hm : h ≤ 923) (hc : Outstanding b u) :
    Discharged b u h ∨ Pending b u h := by
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩
  · by_cases hh : h ≤ 590
    · exact Or.inl (.inl (nBx3.apply (by decide) hh))
    · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
  · interval_cases b
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBy2.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBy3.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBy4.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBy5.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBy6.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBy7.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBy8.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBy9.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBx4.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBx5.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBx6.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBx7.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBx8.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBx9.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBy0.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBy1.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
  · interval_cases b
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBz8.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBz0.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBz1.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBz2.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBz3.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBz4.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBz5.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inr ⟨590,by decide,by decide,hh,nBz6.apply (by decide) hh⟩)
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · by_cases hh : h ≤ 590
      · exact Or.inl (.inl (nBz7.apply (by decide) hh))
      · exact Or.inr ⟨by omega, by change 590 < h; omega, by decide +kernel⟩
    · exact Or.inl (.inl (fun L g hd hL hg => nu5B h L g hm hd hL hg))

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
  by_cases hex : H.totalDegree=8 ∧ Raw.index H=7
  · exact (τ.haltEight g hh hex.1 hex.2).elim
  rcases ordinary_split hh.band hex with hp | hp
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

theorem short_closed : PrimeBelow 590 := by
  intro f D S R H hd τ g hh
  exact (pending_of_trace τ g hh).1.not_ge hd

end Peak7114Low
end
end
section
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

theorem rapidRegion19 (hp : pageMix b u a w l e 0 x xs=true) (hb : b ≤ a) (hu : u ≤ w)
    (hs : 2 ≤ start u) (hd : u ≤ 3*b)
    (hQ : Q ≤ u) (hc : ∀ q, start u ≤ q → q ≤ Q → Prefix71.rapid a w b u q 0 x c xs=true) :
    RegionCard b u Q a w l e c := by
  have hp' := hp
  simp only [pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
  obtain ⟨⟨_,_,_,_,_,ha,ht⟩,_⟩ := hp'
  refine regionCard hp hQ ?_
  intro q hq hk
  refine nv95 ha ht hb hu (by omega) (hk.trans hQ) ?_ (hc q hq hk)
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
end
section
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def nr6G : List Node := unpackNodes 51 0 8 18 64 1 8772347 0x27e6dcc9d38f326af5cc3d2d8cd6be7669576731d63a991d1a4023efacc8cb67306f12006dca666191dcc4ef0d98cfba337f56331eea7cc77dbb31cfa4cc2d3a4cd0a63666b98f314bc0991449c018adacc5e0ef3048f6004705665514ccc302b5987c55334a0bb3112d5cc19f60cc64523318310cc5d2d3316640cc55ec3314900cc4e8e3312b58cc47163310d40cc3f86330eed4cc37df330d00ccc3023330b0fccc285533091a4cc200f3300000cc00003300000cc00003300000cc00003300000ccb683332d5f4ccb2b332 (unpackNodes 50 33937 10 19 40 9690 12506190 0x7b9978cfd91ec65eb87632f5379197a5198cbd016465e6bc632f2abd1978f708cbc48ec65e097632ef649197736a8cbb591465d88fa32eb16319751ad8cfa1a7c65cdd6232e54d31971c688cb869c465bf2de32dd589196d7358cb60ed465aaa0e32d21e919674ef8cb2b154658d15a32c1e39192b8d4405121119a000000032f924da143f33483258ce203cc34 ([]))
private theorem ngQ0 : RegionCard 15 5 5 153000 73448 1192527 2398 6067653672940609311116 := by
  have hp : pageMix 15 5 153000 73448 1192527 2398 0 8771896 nr6G=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem nkI4 : Coverage 15 5 153000 73448 73448 73448 5 5 1192527 2398 6067653672940609311116 2104000 2923226 0 5 :=
  agreeS (xs:=ticketRows 152985 2398 65 0 0 10 0x248c180a49b2016d459164d6cc640d2555d4a4c264e02a02c889932da75a2c27341c0516d810d9b8148ae2f863e42a9daade10dc63587506752a8553241840d0d13701f1e55b8ff2525a87d67435a9f8c3bb3a70466736f677b268463bc4174e088ea55e438a85a7edd807694d0a0c73be8d928b286cf7ed29a0b04a) (by decide +kernel)
private theorem nkI5 : Coverage 15 5 153000 73448 73448 73448 5 5 1192527 2398 6067653672940609311116 2923226 3565721 0 5 :=
  agreeS (xs:=ticketRows 152985 2398 65 0 0 5 0x53cf3d527b2b1edd40db66898a56897fcbae2b5b700f6adb053e20958f7dce7c6118ec9c3fe6280eacf467453d844d7c2f64aaaa83ec339ecd7c89ae1063) (by decide +kernel)
theorem nw5g : RegionPlan 15 5 5 2104000 3565721 :=
  ⟨_,_,_,_,_,ngQ0,(nkI4.join nkI5)⟩
private def nr6P : List Node := unpackNodes 1 0 9 19 64 1 8416645 0x67400caf01f8c9b51f850518c97811d2ec6f8df89e1679327c0a65c3cf9f8c20c3f82696064998f993be181f87100b2e4b3e2cab9787f8b6debf8b40cff8b0fdbf845e1ac9682092faa0c9f8853a59320e4e64a1d9df89d343f81ed9264799999492a5ff8552872e3786ac986371f87f365f83109aca2f8bec92e42ec92cf08c92b942c92a2e0c928be0c927442c925c04c92432ec9229b8c920faac91f504c91d9cac91be02c91a3acca184aac91674ec914974c912b2ac910c72c90ed54c908e8ac900000c900000c900000c900000c900000c92d5e6c92c9fec8 (unpackNodes 100 84490 11 20 41 18692 19166938 0xfcaee8b3f8e9f163f2b922cfe3a1c58fcad78b3f8e6d163f2b262cfe393c58f920f8b3eff51163dfe562cfbc13458f777d8b3eded7163db82a2cfb298458f62eb8b3eb231163d56de2cfa555458f45e18b3e7289163ccab62cf9205c58f17a68b1e1a87167be9562c7762b459ed5428b1d84b3167a96322c745e3c59692ef3f4a7fca65800000001f5f313152edc32a5290632c523143328fa2995 ([]))
private theorem ngQ9 : RegionCard 2 6 6 153000 60624 496520 2014 4827735033056930302247 := by
  have hp : pageMix 2 6 153000 60624 496520 2014 0 8416193 nr6P=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem nkK9 : Coverage 2 6 153000 60624 60624 60624 6 6 496520 2014 4827735033056930302247 1391000 1426289 0 6 :=
  agreeS (xs:=ticketRows 152998 2014 64 0 0 4 0x8f946806cec65c8e000570dc23cbb73e5a9cb9adc00158e9e8ec97257b1313bd200055672e3aabebc071e43558001549b1) (by decide +kernel)
theorem nw5p : RegionPlan 2 6 6 1391000 1426289 :=
  ⟨_,_,_,_,_,ngQ9,nkK9⟩
private def nr6Q : List Node := unpackNodes 1 0 10 19 64 1 7107056 0x6f14984f74edc26afc54d3845869fed93384eb8f2b50577cc6ad8b6f09ebaba84caaed8d3563b1a9d438909bf34c4f951b71aba102213cdfef0900316003303542792fc2134f86469bb9334ff0e4442733909a82659c355e2ac84ee080c26484a0698f504d4d723784d971f27c857c0d4a222309cd85484cefaa9a87535cd4393d46a1be8c350d95c1a8691e0d33336e6a18c75350bf5a1a85c1ccd42c3646a150e034ca15d1a84c9d0d42435c6a110683507f549a83ad7cd31b3ba6a0c6c435059a21a827d88d4116506a0761834c30f01a813338d406f0e6a0101135000001a85dd44d2 (unpackNodes 105 91423 11 21 42 19155 19031988 0x84d3ec9584b7049484b6fc9484b6dc94845ffc9483717c9483626c9483525c9483412494832e9c94831ab4948305449482ee1c9482d51c9482b9f494829c8c94827c749482597c9482333c948209449481db1c9481a83494816fdc9481314c9480eb8c94809d8c948045e4947fe304947f72e4947ef31c947e60b4947db7f494390daa162d94a9ac00000000222951422d2881ab166be0d50b67006d2ccbf1ab2c7dc1aa ([]))
private theorem ngR0 : RegionCard 3 6 6 153000 63851 729035 2280 5572535883747598357162 := by
  have hp : pageMix 3 6 153000 63851 729035 2280 0 7106604 nr6Q=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem nkL0 : Coverage 3 6 153000 63851 63851 63851 6 6 729035 2280 5572535883747598357162 1570000 1604575 0 6 :=
  agreeS (xs:=ticketRows 152997 2280 64 0 0 3 0x29d12cc59ab85d48c00187bdea68f8de680048dbf00060cb86988613d887aad8f800180612) (by decide +kernel)
theorem nw5q : RegionPlan 3 6 6 1570000 1604575 :=
  ⟨_,_,_,_,_,ngR0,nkL0⟩
private def nr6R : List Node := unpackNodes 109 0 9 19 64 1 6020554 0xe990fb4e95a1b5e8a85b55cafa6d8acbedae717fb5b7e7b472e4e001e4d41b4e4337b52d6c200b5a1f48e1633b486950da59d7c6edee8bb5dcd55b4db643b5d9577b5562786d80840dad486bb5a7af9472a00001ce20bb4caee9b5280b8009edb748c1fffb472530db4ae2c6db75fbb5b06e7b444d6e6e434346d41efe6d40d606e3f1226d3d87a6d3be966d3a79c6e386be6d368d46d349806d32c5a6e3064a6d2e2846d2bd3c6d299606e26dee6d2441e6d21b346e1ebf26d1bde66d18e926d15f866e12c2e6d0f98e6d0c6146d05ac66e000006d000006d305406c (unpackNodes 109 96622 11 21 40 20735 20046088 0x87ccc4b187ccbcb187afd4b087cca4b187cc94b187afa4b087cc74b187cc5cb187af74b087cc34b187cc1cb187af24b087cbecb187aeecb087cbacb18691a4b1861e4cb0862204b18606dcb185cc8cb085c834b185a3ecb1855f5cb0854f0cb18500dcb084e54cb184a664b1844304b0840e5cb183b1ecb1832bc4b082ccccb13b4c72222f5a51b500000000237229482f0331b4176db8da0bc4b06e ([]))
private theorem ngR1 : RegionCard 4 6 6 153000 65482 516137 1801 6074231741761997320129 := by
  have hp : pageMix 4 6 153000 65482 516137 1801 0 6020102 nr6R=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem nkL1 : Coverage 4 6 153000 65482 65482 65482 6 6 516137 1801 6074231741761997320129 1650000 1696613 0 6 :=
  agreeS (xs:=ticketRows 152996 1801 64 0 0 10 0xb4d4a956ff5677b3830678d92d24054d20c7733f20c19ce97b44aca3933964c4782c66e726d029472baec431ee0b19a61cb3c9303dff9caae78286649bece39414397040e4a0a1980a6b353df1ce02e812e82465bb76cc6d2069e72ac49e09195da6b2e2b8c171051a858226531bacac106d502e3efbe08993cdf) (by decide +kernel)
private theorem nkL2 : Coverage 4 6 153000 65482 65482 65482 6 6 516137 1801 6074231741761997320129 1696613 1782861 0 6 :=
  agreeS (xs:=ticketRows 152996 1801 64 0 0 10 0xb855c7537841f0280006cd132dd960f7bfcfa5934001ac298b70c9163f894063f8406a383edb13c62598443caa101a78a2b67de91fce5307ea83c698cd6d8d362cb95b049360f1a4d51b5eb5e3f5744534183868ddb2d69a29ac9cd1bdd20e1a2295b561252b87a114208346836f6d46b4b019be7658a0d19f891) (by decide +kernel)
theorem nw5r : RegionPlan 4 6 6 1650000 1782861 :=
  ⟨_,_,_,_,_,ngR1,(nkL1.join nkL2)⟩
private def nr6S : List Node := unpackNodes 1 0 10 19 64 1 9046141 0x6d1af87b638bc3cabc58d781948a36af8a87aa5bd36055bd86dd28b10f6852a878a50a0d74aaddb2cc63d0f3c99f51143329b38ed5e1ec44250e802e00030655c3d7c9461e4ab7c6bb7ff551adb4c43d1d8d5b023d2236d6ffd87aa3fcc3c415946a82e22d9ced2a8796d4628877d0cd9904370f443dc874d2929b2661e4d831ade6c18214360bb319b05a97cd82bf366c95149360a2231b04dbbcd82528a6c11b4836087181b23f934d81dec46c0e02e36068581b0303b8d8163646c8a095360480d1b01fda0d809a086c0000036000001b200000d8000006c00000360c2d31b05fd8cd7 (unpackNodes 108 91251 11 21 42 19547 20149595 0x87c304ac87a5f4ab87a5b4ab87a564ab87a51cab87a4ccab87c144ac87a414ab87a3acab87a344ab87a2c4ab87a24cab87be8cac87a124ab87a084ab8522e4ab842aacab83f46cab83d54cac83785cab83312cab82e2c4ab828c3cab822c4cab81c1bcab816654ac80c584ab802fccab7f86bcab7ec6f4ab7dec6cab7d0cb4ac388aea202cff59b30000000021a291472c8941b3161058d90b14686e2c0309b32b9f41b2 ([]))
private theorem ngR2 : RegionCard 5 6 6 153000 65158 1047912 1811 6617870839527795680665 := by
  have hp : pageMix 5 6 153000 65158 1047912 1811 0 9045689 nr6S=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange6 := Coverage 5 6 153000 65158 65158 65158 6 6 1047912 1811 6617870839527795680665
private theorem nkL3 : pageRange6 1750000 1811782 0 6 :=
  agreeS (xs:=ticketRows 152995 1811 64 0 0 10 0xb8be2d40bade1c097346e9516e1747d1bf62e0905cd1b86fcb7fb80de21f3295172e6da2cede69e57268f4827dcb9b4a54b7392c310b6200f17286cafd6db8e27ec4d9f2b5dca1b113bb68e45de6021bc1a7246bda02d921f0e05973beadc91ae082b602bdf32b0765557206b2a12d779109123bc0895c81abf3a) (by decide +kernel)
private theorem nkL4 : pageRange6 1811782 1915313 0 6 :=
  agreeS (xs:=ticketRows 152995 1811 64 0 0 10 0xbde40c4567e3844075874e6c2f5761325c1e14b49d61d1088bcd4ee730d7be815750739d7ef1166ebaff115941d41cbb78bbb5d1f559d75ebd748723e42ecc695af3314c789d21c670abaadcfc605992d7f74270fa0ee8b1043e55f71eb1d09c167db9a9b95a04e1731b73a6fb9dae4d2192d29eb5371ce9bc9de) (by decide +kernel)
private theorem nkL5 : pageRange6 1915313 1961147 0 6 :=
  agreeS (xs:=ticketRows 152995 1811 64 0 0 2 0xbf6403179c78189500077b2eaf99647db64c47a54001d77f1) (by decide +kernel)
theorem nw5s : RegionPlan 5 6 6 1750000 1961147 :=
  ⟨_,_,_,_,_,ngR2,(nkL3.join (nkL4.join nkL5))⟩
private def nr6T : List Node := unpackNodes 1 0 10 19 64 1 8492322 0x6f5be89163931b709e1149dc71912d77166d8b03f0ddb2aaa25d7971129540e1b2acc9b71a68ea247df2aa4a9c0536f3c2dc4b981e224005e80064ca289719e444a9c33cda74fb2a55fb078965776b6c4a4006db6e7512d906a8948bf40db13805b7a6ec312b06c1520feda9b9333362591bf5121c10d36cdb0d9b66ab2cdb33e366d9930b36cc34c1b65e704db2d9106d95ee936ca8741b650a04db264b66d0015e00092469b645408db207e66d0f4e636c72249b634d54db184226d8b07e36c4f521b62321cdb0b1806d8000036c00001b600000db000006d8000036cc5c69b660c64d9 (unpackNodes 1 838 11 21 43 19794 20116540 0x949af527949abd27949a8d27947d7526949a0d279499cd27947cad26949935279498e527947bad2694982d279497bd27949745279479fd26949645279495ad2793f2bd26915f8527912b652790d6452690b3bd27906ead27902255278fb1cd268f6f8d278f0655278e74c5268e0bad278d7575278caf85268c0805278b282d2745287293396882250b60486d2dbaa1b738fe4a2521f1694816b830dc38853a253828222400000000 ([]))
private theorem ngR3 : RegionCard 6 6 6 153000 65985 952101 1748 7023046486487560681314 := by
  have hp : pageMix 6 6 153000 65985 952101 1748 0 8491870 nr6T=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange9 := Coverage 6 6 153000 65985 65985 65985 6 6 952101 1748 7023046486487560681314
private theorem nkL6 : pageRange9 1770000 1830207 0 6 :=
  agreeS (xs:=ticketRows 152994 1748 64 0 0 10 0xbe7317169fc9cac67e46fb4faf803a02d9958d251f79bcb39bd9af5bb866546887de6eb286f4d39ae85e693fc9f69b8e09bcdfa4e01ccbd5f87da6dd062f224b9955cc82cd1f51b5a27bc3bff3d73802df57d46d0b3aefbabf20515e56d1f41b2b75bbb340411d891b087d06c6536eddd13710b1b5581f39b0724) (by decide +kernel)
private theorem nkL7 : pageRange9 1830207 1929242 0 6 :=
  agreeS (xs:=ticketRows 152994 1748 64 0 0 10 0xc386e2b191d8454171e75c0670c12308e311ad6ba009d479bc27ad12d9f4932fa802747c0307c033bc4ff22c11fe9cf664c1690dfa8a898fba7fa7339670381dac280300c0dfc9ca64ec05dd155918ff7cc7f271fe2aff6b78b2eba46651fb1c58c6bf60a1cd25f520167ec70d016fb9132928c65111df91c0f43) (by decide +kernel)
private theorem nkL8 : pageRange9 1929242 2072508 0 6 :=
  agreeS (xs:=ticketRows 152994 1748 64 0 0 10 0xcad2ffeb8fc877967547e7eef280e1f7aa5a0e565d21f62e1c92e2e24ff63d9697487c8d8f215dd77653a27595cf1ee3e4c784b0131c7712d973c7a92bb1ac4e0589945bf05cc1e6577c5fffd161d94907573078bfd3153734130c8b4c85c99dfa71c4aca9a4965ffaaa726772613102c54d0d8743059c79d9896) (by decide +kernel)
private theorem nkL9 : pageRange9 2072508 2139433 0 6 :=
  agreeS (xs:=ticketRows 152994 1748 64 0 0 3 0x335c348bba7c1f5340020a528cc4e630005a914e50068089372e81088d239a1441d51fdc94) (by decide +kernel)
theorem nw5t : RegionPlan 6 6 6 1770000 2139433 :=
  ⟨_,_,_,_,_,ngR3,((nkL6.join nkL7).join (nkL8.join nkL9))⟩
private def nr6U : List Node := unpackNodes 1 0 10 19 64 1 7036831 0x743be8a39e4cc50b7ba4db8abf4a67293c89edabc3725b8486ee33811470f1e8a0b30e8db675b5badedd114424a5529623b9bbb67fe28d8c9513803200035b97c51a803227541ee6e3ec0152f3a3945145571b9287d23763b188a30cc54504c9246d983c0dd5ca7d8a1b0b72948ea30ddad01f1452bc389d01509ba7d610dc3d4906e1de8e370e9299b871658dc3709e6e1ac63374ce079b86347cdc2fb3a6e16d88370ae701b852e8cdc273a86e128bf3748a369b8403d0dc1d9e46e0d87037061ba9b82b820dc131a66e881df37035a91b8151ecdc07ace6e002d837000001b861d1cdb (unpackNodes 110 96272 11 21 42 19904 19649813 0x89c16cc189c15cc189c144c189c12cc189c11cc189c0fcc189c0dcc189c0c4c189c0a4c189c084c189c05cc189c034c188b264c187fab4c187e104c187c52cc187a6d4c18785b4c187617cc18739bcc1870dfcc186ddc4c186a84cc1866cfcc1862ac4c185e0b4c1858d74c1852f64c184c4bcc1844b0cc183bf84c1831e7cc13b786a2a2f6a11bb000000002384294d2f1cb1bb1766e0dd0bca70702ec3e1bb2e7799ba ([]))
private theorem ngR4 : RegionCard 7 6 6 153000 66349 913390 1974 7185731219420258633906 := by
  have hp : pageMix 7 6 153000 66349 913390 1974 0 7036379 nr6U=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange13 := Coverage 7 6 153000 66349 66349 66349 6 6 913390 1974 7185731219420258633906
private theorem nkM0 : pageRange13 1810000 1876902 0 6 :=
  agreeS (xs:=ticketRows 152993 1974 64 0 0 10 0xc3076d21970c7dad63c728e970a7586dae38c71958f1c8484c23269b98bcff6d963671958f0721c802fe21fa298d9c4642c15dcac1daa6df2b630709c8703f4fbaa0073a0e58c1c0a98c09b99b54b52e0d162c6fb83f01362d7b78f535418b1bd6b6bffdbaa2e6c2c6396266efd76ff180eba31d7de2d899baed6) (by decide +kernel)
private theorem nkM1 : pageRange13 1876902 1967217 0 6 :=
  agreeS (xs:=ticketRows 152993 1974 64 0 0 10 0xc7af7333545c01175707811c31c4dee75561c61e55c1dd5bfc676d8cc7a5f955b568769c3717f81d1b42acb0b55a1d82bcc58a8a0746683bbf6427579af147bdcd66f022da5909d3f4ac4b37d5197d12d116467480a71121b55985a533bd919d0108c3dcd48bbf9d371b64273879f0dcad690b4561479909cc2c6) (by decide +kernel)
private theorem nkM2 : pageRange13 1967217 2121359 0 6 :=
  agreeS (xs:=ticketRows 152993 1974 64 0 0 10 0xcfa9ae5afe1ab91f4c6817a3b3b5fca4a747f988931a01f99ce05a852c4308ecf59c7f829334a98190f964e5dd671fa0afcc4cb7f3342a38555907d82eb2dde2fc6088b3b55641f21e5ca9ff65b33c057a55847b8c3f275b639d00f2d1a9611ea7a1c90cb3ba4b7f9b0f57a79b0cf217b4c88fe2c32bd5e9e3852) (by decide +kernel)
private theorem nkM3 : pageRange13 2121359 2317719 0 6 :=
  agreeS (xs:=ticketRows 152993 1974 64 0 0 7 0x36522eca168ee76ec00235d96d75f2bc75d1db9d05028a8a9f58cfd6ff05962a193ca24c93d3fe844c4d5ae0f54e6869d3b4b6e59bbc1cede9d39a15114d1b5ae16f4c6dde44d483eb6b42bf7bc33402cf753520acb4) (by decide +kernel)
theorem nw5u : RegionPlan 7 6 6 1810000 2317719 :=
  ⟨_,_,_,_,_,ngR4,((nkM0.join nkM1).join (nkM2.join nkM3))⟩
private def nr6V : List Node := unpackNodes 1 370 10 19 64 1 7934872 0x735838b7981c45cb6ac4de8959ca7f19b28b6d26fb7a5af6c70e069316ef9e18b8afee8dd61ec1bedba9317414d95395b629bfae13a2dd4a25168019600347fec5b9ef8e2e51cb66f3cfcd53b2355c5d3ba2dbe2700437e037a8b6f083c5c493bc6e91df4df58aad8b99cf9a9c86b58dea4313174e2888b4f15f9be75608de398286f9be19378d9d81be693b8de333046f989f4378bde71bc5bb30df2bc146f14ff537c9f331bc4bd00df239d86f10b8c3787d6a9be39dc8de1ab7c6f8c1bd378578f9be26a60de10d306f072ca37c2eda1bc12508df067ee6f01f0337c00001bc623b0dd (unpackNodes 111 95954 11 21 42 20109 20157522 0x8b5cccce8b5ca4ce8b3f94cd8b5c3cce8b5c04ce8b3eeccd8b5b84ce8b3e6ccd8b5afcce8b5aa4ce8b3d7ccd8b59f4ce8b5994ce8b3c44cd8b58acce8b3b4ccd8b579cce8b56f4ce8b3974cd8b558cce887244ce87a584cd877f4cce87199ccd86e394ce8687d4ce8604fccd85acbcce850d8ccd849384ce83e81cce8307accd3b704a302f6129c000000000237d01512ee809bf176220e00bb648712e7c91bf2e4119bf ([]))
private theorem ngR5 : RegionCard 8 6 6 153000 67031 934830 1600 7795981177318639821435 := by
  have hp : pageMix 8 6 153000 67031 934830 1600 0 7934420 nr6V=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange17 := Coverage 8 6 153000 67031 67031 67031 6 6 934830 1600 7795981177318639821435
private theorem nkM4 : pageRange17 1890000 1951455 0 6 :=
  agreeS (xs:=ticketRows 152992 1600 64 0 0 10 0xcb17b0ece92f64b5876771b7b2a69961a597342ba1c1da28dca2fdd7e4728f193870760db32715b656c4de30d21b1d644bc9768c53fa8540c586c7533cb249b56e28c01a7ae549d3599c8d3a2b677d0518c952747903220583cca281ccee539d06e7c82e4b997ccdc77b94e73be3b1f709ce47bb2fe0e529cd835) (by decide +kernel)
private theorem nkM5 : pageRange17 1951455 2088255 0 6 :=
  agreeS (xs:=ticketRows 152992 1600 64 0 0 10 0xd26280d264062ef98a87f74fb4611010ec338d7de279f9efcd0a9fa2eb49018cb89e7d82eb3f361b474e353a6a249f2278cf06af65e381b44e8927ba59f38f9682d8aa97caa221eb055cd8b3508bdeb343d88879f1d333597eb9cb543e1e1f9e4892cc356b35aba209f787e7867872e5179c5e23845561d9deb2f) (by decide +kernel)
private theorem nkM6 : pageRange17 2088255 2298418 0 6 :=
  agreeS (xs:=ticketRows 152992 1600 64 0 0 10 0xdd8207040b3464aa73c8c48c770f9ad7e449dfe6200a2b315db0178f6f6b4ffa78028963676703b00c7081eb21fca1fe9cd895c05cb362b6257f286a2cf5d9fd85b6e92cc9df8a152c9d64956a96bf5d1767e283ff1f54a396dbfde18885f4a0acc4d4300ed46e5698417d281908b4cf93848726614662a201b80) (by decide +kernel)
private theorem nkM7 : pageRange17 2298418 2496005 0 6 :=
  agreeS (xs:=ticketRows 152992 1600 64 0 0 7 0x3a055580f940ba87ddea61604e67dd4bbb33f924c77a968a4793785e0e8172f55dd8a52f1ee3453f4f4b00886076292e96f86a545e0d6257d5dd3244597e038fa736bc6671174c8f6dcb7b24d33755011eb5cf23714c) (by decide +kernel)
theorem nw5v : RegionPlan 8 6 6 1890000 2496005 :=
  ⟨_,_,_,_,_,ngR5,((nkM4.join nkM5).join (nkM6.join nkM7))⟩
private def nr6W : List Node := unpackNodes 113 0 9 19 64 1 8479913 0xea35bc7e985bc8e7ef1c75cbfe738a52ce4e54d7c7b6a13562d9a601e23e5c7e0ebbc82c73600b236d56dd093c8836cae45707e72d8739c8d5795c7d302dc8cf8b5c752604737a244e4c8733c79da8f562712001bfec7c7bb5b1c824e780190be155b00c3c8666d0e442d2c72a26a7c89a545c73b9827339eb87238b4c7336f1c723561e7233fe273321827230954732e978722cc36722b1107328f0072271da7324e607222ce67220cd4731e766721c57c7319ee472179ac721553c7312d36720c4c6730000072000007200000730000072000007333086723227c71 (unpackNodes 113 97067 11 21 40 21603 21637408 0x8def24e48dd22ce38deedce48dd1dce38dee8ce48dd17ce38dd154e38dedece48dd0dce38ded74e48dd05ce38c6cdce48b7644e38b553ce38b4dd4e48b0aa4e38afcace48ab254e38a7ff4e38a64f4e48a0c1ce389e554e4897f4ce389493ce488d1f4e3886bfce388153ce487788ce387022ce48640a4e3859e34e484a8d4e33c0ba2392fee71c80000000023c809562f8699c817a0b0e40bb8a872 ([]))
private theorem ngR6 : RegionCard 9 6 6 153000 68221 935531 2093 8560610360828563374877 := by
  have hp : pageMix 9 6 153000 68221 935531 2093 0 8479462 nr6W=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange21 := Coverage 9 6 153000 68221 68221 68221 6 6 935531 2093 8560610360828563374877
private theorem nkM8 : pageRange21 1950000 2062372 0 6 :=
  agreeS (xs:=ticketRows 152991 2093 64 0 0 10 0xd8b24085acfb10f84f67de08f5f880be9345dfa1d3d9f3f12d70ed537ec284acf4ec7c18035948b6b672b11cf53b1ed21fd5933a6b1b69478f4e27a78f753a9df4371b3cf5d389e6f8cd4403d79dbaf768b4da79036b4ef41a92d5cd7dcd369e1c89d33a4e58c12d184c4d277e0e34b5d1572417e26cd349ddcb4) (by decide +kernel)
private theorem nkM9 : pageRange21 2062372 2269564 0 6 :=
  agreeS (xs:=ticketRows 152991 2093 64 0 0 10 0xe43b1b37a01471064588a85ef8af6410b60b05acd162239b8e13c6abc58d6d5aa4468747d77fa4ab95b440f71911a17493de930bc284036904434845cc3759e364aaad102490d20c42edc3bec3758c930ac42481c4af6d729c2624dc6aa5092032e9da7fbe46849606a15027fd29f666d07ba112271e5409fb665) (by decide +kernel)
private theorem nkN0 : pageRange21 2269564 2635903 0 6 :=
  agreeS (xs:=ticketRows 152991 2093 64 0 0 10 0xf89d6595104727b333aa0e1fbd9a8b1138088cb78c727a28af441e48417b6178831c9c2cbbc85b9b5d024ac32cc0a673d1f028578fd36d87d430297a8dfb8e926b51a40ffecef25609deaacd8462abc79983a491a823a3a27b2e85f887c0e923ed85e7235a22ec72977a38e8dc40796bb08d9b3372a88e3a3093e) (by decide +kernel)
private theorem nkN1 : pageRange21 2635903 2674291 0 6 :=
  agreeS (xs:=[⟨150744,2506,2674290,18070472454810443833,0⟩]) (by decide +kernel)
theorem nw5w : RegionPlan 9 6 6 1950000 2674291 :=
  ⟨_,_,_,_,_,ngR6,((nkM8.join nkM9).join (nkN0.join nkN1))⟩
private def nr6H : List Node := unpackNodes 1 0 10 19 64 1 8572959 0x2e58538e2f6bab1cd84a3bb7b3ee496fc11cb903ec79c4a3a3c2c6a0385a02672f7801c7708255565818c72ece068f35afe47600bf000d44031e686048ed4a889c8f61d957c9efb1e4f0ff7209ec98e7829d23cbc0711d926bd1c6484fb9561e463c66d28ab21c873968cc7c79361ae3b3bf82729d241390e33b1c86e908e435b4a7219ed138c00e580064c98e430a8472176f0390b4179c8569e0e528fd271801670009ca29c84a338e422fde72106a83907a7e9c838bc8e41a118720bdce39055b99ca25d34e40c1d8720000039000001c800000e4000007200000390cde61c8652f8e3 (unpackNodes 1 842 11 21 44 20047 20361003 0x9ace5d5e9ace2d5e9ace0d5e9acdd55e9ab0d55d9acd7d5e9acd3d5e9acd055e9aaff55d9acc7d5e9acc355e9acbed5e99b7955d98483d5e9823ed5e97fc855e97b5655d97a2f55e976fdd5e9737dd5e96de3d5d96b6855e966b855e9618555e959fd55d9554455e94e02d5e945d655e93c9655e9305b55d9260d55e9183ad5e4864b2af3c123a3c0bd878712fec81ca3ba8fa3c2375d15517ded8e63b167a3b3ad44a3b000000003aa7523c ([]))
private theorem ngQ1 : RegionCard 10 6 6 153000 68738 853740 2042 9062487478080989041815 := by
  have hp : pageMix 10 6 153000 68738 853740 2042 0 8572507 nr6H=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange25 := Coverage 10 6 153000 68738 68738 68738 6 6 853740 2042 9062487478080989041815
private theorem nkI6 : pageRange25 1990000 2094775 0 6 :=
  agreeS (xs:=ticketRows 152990 2042 64 0 0 10 0xddfe0e058047c3f55787fdadb74eab00deaa0c6a15e1fc2d5dc75b0034b7f772956e7e3bcf6f1a4d0e45f3dd4d5b9f6042db16b45922dbff255667cc64369f0c73b993be751599f080fd9dfd4adb47491ba55e7b7a376565557e6ef79f6d579eba3cd8d1bd9fb8d128955587a57af61a41b70c6af0fd5561e79ad) (by decide +kernel)
private theorem nkI7 : pageRange25 2094775 2304622 0 6 :=
  agreeS (xs:=ticketRows 152990 2042 64 0 0 10 0xe9eb3455cf621aeb4da8ca9b7a18f6e925bb8a9a936a2c2aae6d6f83fda7bdd1b4c8896b9f95ea93dfa201dcc53221fd85e41ada7058da8a314b686808b8b9bed35ed4d7cc92da14d20e1b2b54b7191453c4a683e877829ef860cd24898529a0b17bdf9bde8f17ca7d2a49a81a3677b31477fbbf2684d26a02fc8) (by decide +kernel)
private theorem nkI8 : pageRange25 2304622 2824194 0 6 :=
  agreeS (xs:=ticketRows 152990 2042 65 0 0 10 0x20ea1587207f9865e62958c00c09279dd25b9f4840bd29c2667fde007dd1aaaa5f97a52228afd3a013dc22a4b783a2a1808df5d1fe83d8adfa8c7453e0db3e23fb140af581face0a723497a3ac97bf9d35d2fa1e4c0182f0c3e66e989aebea428941ee9da400d31854e578882120759badeda68aea89b5a104239c90) (by decide +kernel)
private theorem nkI9 : pageRange25 2824194 2852577 0 6 :=
  agreeS (xs:=[⟨145703,2042,2852576,19060433369939439394,0⟩]) (by decide +kernel)
theorem nw5h : RegionPlan 10 6 6 1990000 2852577 :=
  ⟨_,_,_,_,_,ngQ1,((nkI6.join nkI7).join (nkI8.join nkI9))⟩
private def nr6I : List Node := unpackNodes 1 0 10 19 64 1 10024959 0x72a4c8ff8f2b47eb5094e587ac8acf00b38fac95db985898072dca931fed4478fcabf10e35a855cdd56911f3f64b56151591cda080e3fcccb51f002d4003272a47f8ba2a3e4e0c072ba178566f7e0c7f28d31cb24f0239da2c28feba7c47c447947286d1ae6515948fd78c3ab07b438e69466d1fc615c8f8d7bd1cc68940e532d747298c82398bf459ca5c800e52cd5073157e4394a5321ca4f244e525f727311ff139488999ca40d08e61e594728e3313946a1c1cc30ca0e51659a728a23939449039cc20180e509d78728000039800001ca00000e5000007300000394ce219ca657bce4 (unpackNodes 115 96442 11 21 41 21304 22032259 0x8fea14f38fe9d4f38fe98cf38fe934f38fe8ecf38fe884f38fe82cf38fe7c4f38fe754f38fe6dcf38fe654f38f39fcf38c9464f28c83b4f38c5324f38c1e74f38be52cf38ba6c4f38b62a4f38b1814f38ac63cf38a6c2cf38a08b4f3899a9cf38904c4f288980cf387ff7cf3875414f38692bcf385b7acf384be54f383a114f33b759a402f57d1cd000000002351015a2ed1c1cd172f50e60b92f8742e1ff1cc ([]))
private theorem ngQ2 : RegionCard 11 6 6 153000 69096 1053204 2107 9755850794469098784042 := by
  have hp : pageMix 11 6 153000 69096 1053204 2107 0 10024508 nr6I=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange29 := Coverage 11 6 153000 69096 69096 69096 6 6 1053204 2107 9755850794469098784042
private theorem nkJ0 : pageRange29 2050000 2158694 0 6 :=
  agreeS (xs:=ticketRows 152989 2107 64 0 0 10 0xe40948f5e4205cdf42c83c1978c8382773dfbd0090b20b223e238f8800bec583242081cf87862f73b3d798981d08204530e0e5e8a9b91b825b4fe8059fb816b5e21bef881353f9ff22ddfcf2f54921b1dd64f87f37737d127c369e55b3653e1fa98bdeb90d39727009c94f27e14eb791074e66d9bac7d3c9f6685) (by decide +kernel)
private theorem nkJ1 : pageRange29 2158694 2461511 0 6 :=
  agreeS (xs:=ticketRows 152989 2107 64 0 0 10 0xf5814ec83bdd395e3c6963d1bcd375058b8d22708eaa4fe02ef9deb763a8633343949013efb7cd58bddf34f388e52392d8ec5d55df8b4490bb45e8c82d7ab4287a79a1354a117a2b8f2e93ec0f1b041823e44a8944bf9f756c22940224b112a1f3cde6796c731fcff3f543a8659ab950701586967ca410ea14368) (by decide +kernel)
private theorem nkJ2 : pageRange29 2461511 2969018 0 6 :=
  agreeS (xs:=ticketRows 152989 2107 65 0 0 10 0x225235f86514998ee4096a6dcc32bfba7577c01218a9abb5c784e1faf6f4d8b1b895355e3ef06cde9b59bc67cc6282a8b89a081f5e5723ba05605054b9b0c05aad4a8a6036604cb28b89c7f783efbaad018f6196502530fc6fdaa553892d2f30e9db24df3ff28339c22022061d36347bdeb47139499b96f8f1a6208a) (by decide +kernel)
private theorem nkJ3 : pageRange29 2969018 3030863 0 6 :=
  agreeS (xs:=[⟨153460,2373,3030862,20046537869650668248,0⟩]) (by decide +kernel)
theorem nw5i : RegionPlan 11 6 6 2050000 3030863 :=
  ⟨_,_,_,_,_,ngQ2,((nkJ0.join nkJ1).join (nkJ2.join nkJ3))⟩
private def nr6J : List Node := unpackNodes 1 0 10 19 64 1 8699913 0x7726a913b45c488bca10e78d794ae75315912ea053a05d89074e73cf2272bc7910b4cb8e56cb95d1e17cf2242ff256d667f9d3b990e44d9be121802fc0035cd2489a80e24453b6273be99157732f5c8941111cf280943a61ff3912fbe3c884af88739449ae8d9b27911a13c2b688e0ce8a5759224ebcd910f2fa1d076148e739cb4741bfff39cda8b1d0697fce73343a7418a4539cbeb21d05b330e72bdd27414d9339c9f571d04b280e72371e7390b323a07c129ce39b64e81a66a738c10b3a056731ce267c0e80c75c73800003a000001ce00000e80000073800003a0d08e9ce66800e6 (unpackNodes 115 98739 11 21 42 20923 21148675 0x911aa500911a7500911a3d009119fd009119c5009119750091192d009118dd0091188d00911825009117c50091175d0090fa0cff911665009115d50091153d00911495009113e5008ebc45008d77f5008d397d008cf4b5008ca895008c5425008bda54ff8b8d3d008b1775008a92bd0089fc95008951cd00888e9d0087ae3d003d7ef2473110a9d30000000024b4895f308b19d2182218e90c20a076301169d22fce09d2 ([]))
private theorem ngQ3 : RegionCard 12 6 6 153000 69746 824846 1766 10115736252883976633874 := by
  have hp : pageMix 12 6 153000 69746 824846 1766 0 8699462 nr6J=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange33 := Coverage 12 6 153000 69746 69746 69746 6 6 824846 1766 10115736252883976633874
private theorem nkJ4 : pageRange33 2120000 2308428 0 6 :=
  agreeS (xs:=ticketRows 152988 1766 64 0 0 10 0xf173d719110007b371c8ce52fc016c084da83c51dc722dbe9ee93187a67f5455270c89fa1bb4a0f44427702b05c3222124ebba3230243f96d06fc870f07aa884f1ba5f15cc9bf217b1fe988771885524dc96ee84c9f7a2687beeba283859bba0f43be7aaf427d653e7616e482d7e79c33e0b465163835b9208c78) (by decide +kernel)
private theorem nkJ5 : pageRange33 2308428 2754684 0 6 :=
  agreeS (xs:=ticketRows 152988 1766 65 0 0 10 0x217389f0569c99c94a955043dc228b237f4d903c5d7d2938f582e2fc4aafa2514dafa50fc6102dc5e301e3bd5555d09f0dadfbad4a3c304b0deeb7533bb13eeb3616788d70f996ea5e61e7cc16ccdee72f0f0b374aa9b4f74f0f624fd4329466e930e59ea2c8eb26ae71e1cca9219293cce73a92249552e99523b5cf) (by decide +kernel)
private theorem nkJ6 : pageRange33 2754684 3209149 0 6 :=
  agreeS (xs:=ticketRows 152988 1766 65 0 0 5 0x4999e0cd342af7bd91030f7bc8f9e9cce33d108d32205e41e31b94f38420abf5154d2b8a24a29e3931cbf9c32ce95563b85c3b026c88afd1fb1d52aad800) (by decide +kernel)
theorem nw5j : RegionPlan 12 6 6 2120000 3209149 :=
  ⟨_,_,_,_,_,ngQ3,(nkJ4.join (nkJ5.join nkJ6))⟩
private def nr6K : List Node := unpackNodes 1 0 10 19 64 1 9094183 0x2f46f3a63c102c5d75d64bbba3ceb176bb1d7a302499cdc4e4c2da0c3a5b9e475f8ab44990cb155f59f4c766edcb9336a3549600bd000d7de3266a17392d4f391d4fa36961ccf19265038b754a0a40ed87b564cbea7726129b01d24f003af6574e4c67988afa22803b291cfc99381de4b3c31a759d5c93ace3db1d46f474eb35cb0751a1133a800df80064d5cea30dbe75976ad3a8b4a01d656164ea29130750015e0009c2f1d44a428eb22d96751068b3ac7a589d638640ea1a008758bc613a855069d6257fcea0bb2275800003a800001d600000ea0000075800003a8d4009d667cb4e9 (unpackNodes 1 837 11 21 44 20610 21050257 0x9f3155859f143d849f30dd859f13b5849f136d849f2ff5859f12c5849f2f3d859f1205849f1195849f2dfd859f109d849f101d849f2c5d859f0edd849f2b0d859f0d6d849f0c95849db4bd859b2ba5849ae8a5849abacd859a4d1d849a0e7d85998dc584991d458498bac5859810fd84978bb58596b9a58495e9258495148d854a17f2c23d7d2a4c0c1b7874311081d73d0b724c2453215f185f78ec3c89ca4c3c27ea4b000000003bf54a4c ([]))
private theorem ngQ4 : RegionCard 13 6 6 153000 70669 809460 1776 10924556177218346830489 := by
  have hp : pageMix 13 6 153000 70669 809460 1776 0 9093732 nr6K=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange36 := Coverage 13 6 153000 70669 70669 70669 6 6 809460 1776 10924556177218346830489
private theorem nkJ7 : pageRange36 2160000 2354450 0 6 :=
  agreeS (xs:=ticketRows 152987 1776 64 0 0 10 0xfaec0b418f8bb30f6648fb447e3eeb75d6f55c3c193a3708df78beeb39ac160a464e8c4cafd8811626dd52cce9c6a2b5c8f4d1c8788810618371a898b1bcdfca0f7828ce679c3220fc3f25d1e8181efea4270c871c87c4e021e38977b669c0217e7ff055a1ffc3d5f5eb7008515bbbdc6384cfb84f5c5bda10c5c) (by decide +kernel)
private theorem nkJ8 : pageRange36 2354450 2991956 0 6 :=
  agreeS (xs:=ticketRows 152987 1776 65 0 0 10 0x24377ab8363cc1dc49916d3a9c7756fe0ac6c6b4bd322cae4d8d091442c09433fb2b1576a8d1676a6585d31c869562ab44021f349df565ae369ea7948e9ac31b3a86c8c1b497d78a84daf8344f851143918bd2e24db04b03f96697727a4b2a5c498c88602e1eabb6f75c11ccf52c60e3f36b6996be8607bd99246994) (by decide +kernel)
private theorem nkJ9 : pageRange36 2991956 3387435 0 6 :=
  agreeS (xs:=ticketRows 152987 1776 65 0 0 3 0x139d7ae1cf2e288093dacec0aa63a72c87ea5368c48c98d346ca5c099f154283d710d2f9960) (by decide +kernel)
theorem nw5k : RegionPlan 13 6 6 2160000 3387435 :=
  ⟨_,_,_,_,_,ngQ4,(nkJ7.join (nkJ8.join nkJ9))⟩
private def nr6L : List Node := unpackNodes 1 0 10 19 64 1 10331746 0x740e49239a40490b6c08e889878aff15f391ed15eba659c6074df2f9246e7e9920afae0e95d695d3d814d24402c457953f89d3a4c2248ced5323802cf0032eecc918f51a474ee3a74ba89e57afe624912bc6dd324f9e3a5adf2922c0cdc90451247487ab4e9d1dcb9217ba52bc7ba28e9952ff24466b891cd8211d269334e9332147498cf53a4c0479d25cf64e92cda274959783a4a5e71d24f758e925f1e74920fa3a4890c9d240bbce91e6f8748e3c53a469e59d230e48e916636748a26d3a448c51d2201d4e909f7a74800003a400001d200000e90000074800003a4d19c1d266c6ce7 (unpackNodes 117 97867 11 21 42 21057 21969651 0x923615079235bd0792355d079234f5079217ad069234150792338d079233050792326d079214fd069231250792306d07922f9d07922ec5079210fd06922ccd078e5dd5078dc42d078d7d1d078d1365068cd9fd078c7c0d078c145d078ba195078b069d068a94150789f52d078942a50788795507877a950686922507856995073c3ee2492ff121d40000000023bb615f2f6601d41784b8ea0ba298752ec849d42e5801d3 ([]))
private theorem ngQ5 : RegionCard 14 6 6 153000 70190 861398 1911 11264368193127898202050 := by
  have hp : pageMix 14 6 153000 70190 861398 1911 0 10331295 nr6L=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange39 := Coverage 14 6 153000 70190 70190 70190 6 6 861398 1911 11264368193127898202050
private theorem nkK0 : pageRange39 2230000 2503382 0 6 :=
  agreeS (xs:=ticketRows 152986 1911 65 0 0 10 0x200a95e7d399c5caa9313196abf760f9ca06a1c32553a58cd07dccee853a7ed7722a749f718f95545a0c37f3e2553691a921eede1e8c9512e8bca6d1f6e2bd6228df048d527c5492371417a2382bbf8d089ba292463c7ef30c65fe1d3002bd5ee8b2cf1e42ca4a4d588a8e0bdd1467d3c46d014fe2d72d8d79224eb8) (by decide +kernel)
private theorem nkK1 : pageRange39 2503382 3386938 0 6 :=
  agreeS (xs:=ticketRows 152986 1911 65 0 0 10 0x26a7534d7115f31a056d9d71ccb3d65fe459ea8c8ccf318c21929327e8cb22f0599885f34291d941c8b8a1bc0fa3a0b6a01e337e4c604d5947bc74165780c5833d7267200e2790eabb5fa893b3100ab96a68321355a3690bc1e3c7f7820b15412a477a61147ae494fec6a6697142731c0b69b4fcef3538512626d8d9) (by decide +kernel)
private theorem nkK2 : pageRange39 3386938 3565721 0 6 :=
  agreeS (xs:=ticketRows 152986 1911 65 0 0 2 0x27f1124dfe6fe2db6001b344c4e7721377918df0188f34e167) (by decide +kernel)
theorem nw5l : RegionPlan 14 6 6 2230000 3565721 :=
  ⟨_,_,_,_,_,ngQ5,(nkK0.join (nkK1.join nkK2))⟩
private def nr6M : List Node := unpackNodes 1 0 10 19 64 1 9656989 0x2fadf3b6424d2d3dca8257bd07eef17c8e1e3aaf44afd176a572de803b5c54178390e0caf0f741675a542786f76795f6e4dcac00ba800d8b232bea95895d4f719dcfaeed68cd24d2bd06cd77ca0400f18732e57be2bf2b9283e1da4ce1bc16396e57670e4b321da23c28c6b4af3592a573baca781cf7c3bce1991de6da1cef352f67799a593b800d8800638d4ef2fff877971603bcb12f1de54be4ef283c6770015000099861de48a10ef2234277900643bc77679de373a0ef19560778b82e3bc52b29de24970ef0b17477800003bc00001de00000ef0000077800003bcd7631de69f64ee (unpackNodes 1 832 11 21 44 21004 21620927 0xa23c45a0a21f359fa23bc5a0a21ea59fa21e5d9fa23adda0a21db59fa21d559fa239c5a0a21c859fa21c0d9fa23865a0a21b059fa23745a0a219c59f9f35659f9ea375a09e4f259f9e11e59f9deacda09d84f59f9d33c59f9cf5eda09c76859f9c07ed9f9ba815a09b01fd9f9a81bda099b64d9f98ee959f9825a5a097052d9f4b2202d03e5ea2580c23107531cb11e13dc85a5724ccc166189d88f03d3baa573cd3f256000000003c9ac257 ([]))
private theorem ngQ6 : RegionCard 15 6 6 153000 72018 584382 2004 12387794404627268311426 := by
  have hp : pageMix 15 6 153000 72018 584382 2004 0 9656538 nr6M=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem nkK3 : Coverage 15 6 153000 72018 72018 72018 6 6 584382 2004 12387794404627268311426 2300000 2828508 0 6 :=
  agreeS (xs:=ticketRows 152985 2004 65 0 0 10 0x2470a15afdddacfde74d5946dc6df595e424b48b6112a936ce8bd86dddbbfeb82aa2550a51113d8bf739cd450904229db90a1bb52906bfec275e9b12fc5c42409d5eb1a4f2a893024d630837bb207315af9a526048b35b04ec8ef261ba575e4b08f74a607273474c22701a49611c513c08eafad364b0b4d927233724) (by decide +kernel)
private theorem nkK4 : Coverage 15 6 153000 72018 72018 72018 6 6 584382 2004 12387794404627268311426 2828508 3744007 0 6 :=
  agreeS (xs:=ticketRows 152985 2004 65 0 0 8 0xaefc3e053ab6e0170a072420d578d8ebac7f2a1c71ccde311298df4c19d3c83cbe485a718dd0672c32b3fc529d0afb24b0a9e068552660f473895f61fe05366d85e631c38b6c284becbe659eef44fc1e6167a6256b6f54a0ce670897681b80c4ac4b63) (by decide +kernel)
theorem nw5m : RegionPlan 15 6 6 2300000 3744007 :=
  ⟨_,_,_,_,_,ngQ6,(nkK3.join nkK4)⟩
private def nr6N : List Node := unpackNodes 1 0 10 19 64 1 10325006 0x2ef1b3b63798ad1d345e55b9caaef172c71df986dcadc7d7e562d0163b5a48177f7c1fcad0802165584a0786caaf95b5721caa00b5c00d2ad52b674b295545cf1dcf2d8d67c67912b4d7cc7749ae50f1790a656b6e772b11d041da34c0bbf5470a56625ccb2a05c23c26d7a4ad25a065538732779b7c73bcd4ee1dc67cacef3215e771839d3b800cc0005d894ee2d3c47795a423b8a6991de4f41cee25be8770013c0008f3f1dc43f90ef1fd6c770ef603bc6f531de33350ee178ee778aa4b3b84ca89de21b6cee0a30c77800003b800001de00000ee0000077800003b8d7129de69728ed (unpackNodes 1 820 11 21 44 20960 21887417 0xa1e38d9da1c6559ca1e2cd9da1c58d9ca1c51d9ca1e1859da1c4259ca1e07d9da1c30d9ca1c26d9ca1de9d9da1c10d9ca1c03d9ca1dc3d9da1be7d9ca1da459da1bc559c9ed6fd9c9d45fd9d9cdddd9c9c8a459c9c4a2d9d9bc8bd9c9b73fd9d9adb559c9a50059c99cf7d9d9904dd9c985a4d9d975f159c9660059c9556a59d4a237ace3d7afa560c1a7076310459df3cf19256243e7965184e10f03c55ba563be63a55000000003ba41256 ([]))
private theorem ngQ7 : RegionCard 16 6 6 153000 71869 657027 1886 12814447629419385863592 := by
  have hp : pageMix 16 6 153000 71869 657027 1886 0 10324555 nr6N=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem nkK5 : Coverage 16 6 153000 71869 71869 71869 6 6 657027 1886 12814447629419385863592 2340000 2905006 0 6 :=
  agreeS (xs:=ticketRows 152984 1886 65 0 0 10 0x24ea0fcd58efa7088939629d6c89b79dd1965e1629212b31268ccb995bd58c0cdf236522b311595a177aa2b40ef50ea0724623b3327e68affe92a1d39c25c391a541be88698c56ea6540585c31db4732cdaee2dd4b5c0308bdb5bd3de929495a0941ff20d6b3b298ceb2ee4b41245bcc12a7a7385191080163240ef5) (by decide +kernel)
private theorem nkK6 : Coverage 16 6 153000 71869 71869 71869 6 6 657027 1886 12814447629419385863592 2905006 3922293 0 6 :=
  agreeS (xs:=ticketRows 152984 1886 65 0 0 7 0x167c0f53ace36deb71b6ef65d2bcfdb038e8ba2caa459ccdaed498a3d2bd71d13e8a5b6b3f1a61edd495341e5ce14b6a7cd14638d661831d22e5306cf237a76e8040cb6ab16f870d89866cc2b82b46a62ac49502ae98bc) (by decide +kernel)
theorem nw5n : RegionPlan 16 6 6 2340000 3922293 :=
  ⟨_,_,_,_,_,ngQ7,(nkK5.join nkK6)⟩
private def nr6O : List Node := unpackNodes 1 0 10 19 64 1 9479863 0x79d8095fc953caec0420ee90beeb477a7995ef7613bc5f8ec78ebceb2bf4ec695cb8880ed73309e0e56f52bc40d45996b631e1c082657dcf5f2b002ee0036891cafad59e5754d4877bf08759f3b18caf44659df281363be2ade95efff44ae4b6b8779468eefd9dad95da206ace88694efa514d2bce63295cf0e59de75778ef3931c779bcd83bcd7df1de688f4ef328a677986023bcbba51de5a0a0ef2b14077948b13bc9c2f1de49e98ef22d1c77905173bc79a31de38474ef19d40778bbd43bc545f9de25598ef0b6f277800003bc00001de00000ef0000077800003bcd7751de69f94ee (unpackNodes 119 101390 11 21 42 21601 22039924 0x95f5952a95d8752995d8352995d7ed2995d79d2995d74d2995d6ed2995d68d2995d61d2995d5b52995f20d2a95d4ad2995d4252995d37d2995d2dd2995d21d2995d155299388052991efd52991aef5299183bd2a91191d2990c25d29906225298ff725298f7fa5298ef9b5298e62f5298db88d298cf6fd298c350d2a8b1c45293ef2ea593243d1e200000000258e816a31b0f9e118a358f00c6b007a312829e130c279e0 ([]))
private theorem ngQ8 : RegionCard 17 6 6 153000 72005 681254 1879 13074605765237549844666 := by
  have hp : pageMix 17 6 153000 72005 681254 1879 0 9479412 nr6O=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem nkK7 : Coverage 17 6 153000 72005 72005 72005 6 6 681254 1879 13074605765237549844666 2390000 3267070 0 6 :=
  agreeS (xs:=ticketRows 152983 1879 65 0 0 10 0x27ef1a207a3ac066c6118ecfece58c008ce1e92460df3064739747995cc61ee07aa005b98c529190ebdc5c8d009400b2016a4775d0ffc6a6037091959a28c6934d75180a87b214928ef42890249d208f1ea3427f4dfa6b0efcb165eb1999364fe9909c217fcc919473f829cb612c3d5c270005e54ebfedc96c24ffcd) (by decide +kernel)
private theorem nkK8 : Coverage 17 6 153000 72005 72005 72005 6 6 681254 1879 13074605765237549844666 3267070 4100579 0 6 :=
  agreeS (xs:=ticketRows 152983 1879 65 0 0 6 0x2e967fdebb02ba9c02b5f48f15b3857f27d2536b9474bcab20afb8655b1d3f547411972f15d58960cd4ba604162232df6692a3a36bf23afd8dc2529b1d4cd1671773a56847878c2334f86) (by decide +kernel)
theorem nw5o : RegionPlan 17 6 6 2390000 4100579 :=
  ⟨_,_,_,_,_,ngQ8,(nkK7.join nkK8)⟩
private def nr65 : List Node := unpackNodes 1 0 10 19 64 1 11218692 0x2c79b39e18062bdb9faa46af226e8961011d7628748dac71e4629f523954d7674f437bc8cf74115c5245874e55a791b1bc248a00ad800c3979235fd089192da59d0e08bd5eb6c69234721e7408e530eb5917e46a6da723103df1ce01083a53460e4658f96ae1d1943a62eafc8d0757e46327c074986fd3a0bdca1d05bfa4e82caf4749564639c00b980052d04e827d1274132d63a492219d045b18e82121a740fc213a476691d0379a0e819f88740c0ed3a058f21d0002ec001453474093353a041d39d01d1a8e909e5874000003a000001d000000e90000074000003a0d04f1d066aace7 (unpackNodes 1 799 11 21 44 20408 21877570 0x9d997d779d7c2d769d9885779d7b25769d9765779d79f5769d9625779d7895769d94a5779d7705769d92f5779d7525769d90f5779d72f5769cf43d7798d8457698ae75779846a576980fa577979945769751b57796c8dd76966c257795cb9576955365779493ed7693f7b577930f35769242d5779122f57690150d778ea9157646e152bc3ab9a2470b7378722ec721d33a02ba46226de95b1725e8ea3951724638d732450000000038889a46 ([]))
private theorem ngS5 : RegionCard 9 7 7 153000 59979 951963 1979 7977466530431940958519 := by
  have hp : pageMix 9 7 153000 59979 951963 1979 0 11218241 nr65=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange48 := Coverage 9 7 153000 59979 59979 59979 7 7 951963 1979 7977466530431940958519
private theorem nkQ6 : pageRange48 1930000 2032779 0 7 :=
  agreeS (xs:=ticketRows 152991 1979 64 0 0 10 0xb304691a537195d321a7c122aca28be15e86feba0859ed5d8b211b7db2cdb980c2167a9c9ec65f2f28af4b5b04849e7875b11ed3ce2b452985212792712c2980a04dca44e88839e1b12b03bb83d38c2dcf420e77c646bf42ff5ca3a33e40829dc80faf73729e585dc17220a768efabc58f31632c2bd08819d7f6d) (by decide +kernel)
private theorem nkQ7 : pageRange48 2032779 2150986 0 7 :=
  agreeS (xs:=ticketRows 152991 1979 64 0 0 10 0xb7b2ed0d1348b68d19e834926dcb208722feff96c66a09e67b6b4fe03beff348619a81bedad8f3327d9f66974466204104b5d29ff97d998ce9198805e0ed5a23f9188696c48889fee01b4ee04b1b2c4f66f2227efd42d1ca682fe7aef454879f909eb3f8826818f10ded21e7d87b6cdf83bd22558d314869f333b) (by decide +kernel)
private theorem nkQ8 : pageRange48 2150986 2291769 0 7 :=
  agreeS (xs:=ticketRows 152991 1979 64 0 0 10 0xbd497bd2f49d85a412c8be0e2f31b73e8da04873c6ca2c456bc3ea5a9129a9e121b28a41d6eed64fc917bd6a906ba25c93bb20174402ecca3f1ae888e0aea296c8c6cef25c06a21ea70b9f5ef6a28b2148d1a886c57ee583403c29380f186921784db8cd7280f7b7f1c51a484fcf2e0e3c7e05695defc67a1062a) (by decide +kernel)
private theorem nkQ9 : pageRange48 2291769 2444507 0 7 :=
  agreeS (xs:=ticketRows 152991 1979 64 0 0 10 0xc3592192c946d27314895336b0b089238c22389a8512513c8c2200dee5a9d2ed714493561b05ef566e62452dcc4fa49744c0da53597c3a9e0013e91640b00dd9422095421984e241ac0bf966332f7f6da301388f71fafbd3189e3c3cd3204ca39e3cbe61ad6b086db7591328d94aef73b1dbafa08c7244b232c19) (by decide +kernel)
private theorem nkR0 : pageRange48 2444507 2601268 0 7 :=
  agreeS (xs:=ticketRows 152991 1979 64 0 0 10 0xc98bbadd924a801a0e09ec4cf237bdb675a69db8c36276f8dc836fb5433a3d1d30d89cbc3f1e3b1188af72182034a6ee91c6f028149cf3ddd80d29ac64b19472745d2439f0033267492c5b12010a12b11240cc98d94314444e9fcd12053c32a5f80ec47e21758312999d0ca96fbf70fbb3649108c64a4522585eb) (by decide +kernel)
private theorem nkR1 : pageRange48 2601268 2765691 0 7 :=
  agreeS (xs:=ticketRows 152991 1979 64 0 0 10 0xd00dcd90756734cb07ca8cdeb3d4d31a2bfc213c01d29ec6ace9fbe355983be6b074a69e0737b1503ae3e84abc1ba96298cd47ed1eaf197b4806ea48bf3328befafb70a59cc1a28e35fcc01c87a8a1116b0068a292332d98464439312448382865b9cacef165b3525a720e0a0b12728dc835d0e5057303827f2d8) (by decide +kernel)
private theorem nkR2 : pageRange48 2765691 2852577 0 7 :=
  agreeS (xs:=ticketRows 152991 1979 64 0 0 5 0x34ded9dd8a497a264002b86e0d2d1ff180d2fdf4f000ad122f48b1a062a070bba420ab0235d17a3ef532035ed5082aaf983431bd16fecd6f52c1f2a7a8a) (by decide +kernel)
theorem nw5F : RegionPlan 9 7 7 1930000 2852577 :=
  ⟨_,_,_,_,_,ngS5,((nkQ6.join (nkQ7.join nkQ8)).join ((nkQ9.join nkR0).join (nkR1.join nkR2)))⟩
private def nr6X : List Node := unpackNodes 1 0 10 19 64 1 10004119 0x7659b94576721d71b06165e96e328dc7ca764ba8c8efcb4fa51e38c928967821d6d15c3b7bda8651844aab1abf1e3b765464a3abb8e50005ba00696e19473cdf4a2a32f8ec79ac0b2637c59466f173b44d11876bd3d328dbdd89448f358eb1be41dbab40528b1a5d58d03a41db392665194531289c7c23b4ddff1da6b858ec346ec76994f73b0c4c41da5f004ed2d93a7615ff33b4a7fc9d8509f4ed263e8760014300091339d844ee0ed204ca760f2f23b471089da34040ec17f14768ad283b04dfe9da2275ced0a52a76000003b400001d800000ed0000076800003b0d54a9da6889ceb (unpackNodes 1 824 11 21 43 21384 22087202 0xa08a0591a089a591a0895591a06c1d90a0889591a0881d91a087b591a06a5d90a086ad91a0861591a068ad90a084d591a0841d91a0835591a065ad90a0818d91a08085919d73dd909c2a35919be1d5919b9265919b1f1d909ada6d919a6f759199dce5909973f59198df6591983875919760bd9096a6459195b29d91949b959149cb62c83d4ee2520bf2207430e8e1dc3cb0fa51241909621835f8ee3c1baa513bafa25000000000 ([]))
private theorem ngR7 : RegionCard 10 7 7 153000 61103 921777 1871 8424844264020108719002 := by
  have hp : pageMix 10 7 153000 61103 921777 1871 0 10003668 nr6X=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange55 := Coverage 10 7 153000 61103 61103 61103 7 7 921777 1871 8424844264020108719002
private theorem nkN2 : pageRange55 1950000 2090421 0 7 :=
  agreeS (xs:=ticketRows 152990 1871 64 0 0 10 0xbc376ee6e42a55753347f96d2ee679ad6a0bd89d8cd1faca3bafc8130e5f868043307dce46e9803b58021e0e28cc1f3a80b9c28a0c21eee61c32a7c05bae49961fabe3435e8ca9ec85db88aafa164ab8fc03267a3d2edff58bef398932e0c99e5b6ab7706c30bd3b7e95320789e22dbc92ff27124f328c81df8d7) (by decide +kernel)
private theorem nkN3 : pageRange55 2090421 2252455 0 7 :=
  agreeS (xs:=ticketRows 152990 1871 64 0 0 10 0xc2f2d1e6f7f1f82a2be897a9b08aca4a57e90979cafa21604c1637a488bbec4b42b887358b027410901b256ff4ae2184c0bfd653b0363820432b084f07afcb1c302c2d1671cac20fddcbe8341ed8ad4b3ea2aa82fe6af7a520a24bd2d4d4aaa08689bd53f17b7c7eef832fc8135def319c0738b90b5a8bf201996) (by decide +kernel)
private theorem nkN4 : pageRange55 2252455 2427771 0 7 :=
  agreeS (xs:=ticketRows 152990 1871 64 0 0 10 0xca3e432616b44bd8250942deb25dc9b675472e0b89424c2d8c8ae8e364163344e24891e8db1f9fa6b75fce759892243194c7213fa36fdad7a62428fa3cb1972b3ba6a35917c90a3a050c596cc2418f685e123a8d5ebb13ba9a4897258e388ea3196cc44c10de04b3a8862c48b6cab0e804f1ad70a67a4b1229ce8) (by decide +kernel)
private theorem nkN5 : pageRange55 2427771 2629650 0 7 :=
  agreeS (xs:=ticketRows 152990 1871 64 0 0 10 0xd2a82590068efd9e1eca08047470d28793f39c4ec7b27cd0fd0dd8dacdf54e02e1e49de8333feb35f94d2fdfd87927270acf16bdf53cc71e7a1de9b501f38d72b4eec3e78b077a68105cd5378be36b1e51f1d698b80b323c10ca5835d5b075a5e560cbd03a71ccac45592569672fb2c1f0ed20f3e980095a5541c) (by decide +kernel)
private theorem nkN6 : pageRange55 2629650 2861519 0 7 :=
  agreeS (xs:=ticketRows 152990 1871 64 0 0 10 0xdc46fac6524c50c4110aea73b6d2c45a0afe3639c442b4cc0da535c2e6ff8fedd18aabbecb65835ab16d884f0462aa9768d86bd453d6799141180a8fc775d9e5219a5bc6b606029dffcd661f1fc6d5212b7176a6036f55915fcaf413dac85da92379d466b1ef4adf33b816ea3185b4e1b121ef5ae34085ba87314) (by decide +kernel)
private theorem nkN7 : pageRange55 2861519 3030863 0 7 :=
  agreeS (xs:=ticketRows 152990 1871 64 0 0 7 0x38cf21d1612b40d94002e3f4ee27557f18b36cf9912eb7a76785a31d322148ee5c4bad8857e058bb7434c26797124b49b577d3da200849209cc492cc5cade43f60584d4753111ab192ff7518b26a1a5e83b846ac0747) (by decide +kernel)
theorem nw5x : RegionPlan 10 7 7 1950000 3030863 :=
  ⟨_,_,_,_,_,ngR7,((nkN2.join (nkN3.join nkN4)).join (nkN5.join (nkN6.join nkN7)))⟩
private def nr6Y : List Node := unpackNodes 1 0 10 19 64 1 11273622 0x2f5333ce38baadfd4f9a62b9c8ef3977e31ef9892cc5c835a632ccc43c5a2c37a77ae64c7078ed6d57f227aec12898b52b64c400b0c00d0ef731669e898d41349e4f08196fc42eb31cc68479c992b8f772aae62b3bd331916631e229353d34d15a63601d8b69f67f3d25d2ccc71d3666236af27a1a9963d0cddd9e6643c8f43052c79975953cc00c08005a6b8f42b5267994e043d09f371e64c4b0f424246798012700089051e640f0cf41e636798e4303d06a001e830b40f3166047a0a1883cc48991e81fff0f40a26879800003d000001e600000f4000007a000003ccdb1c9e86b860f2 (unpackNodes 1 807 11 21 44 21404 22698208 0xa53efdbba53e65bba53db5bba53d05bba51f6dbaa53b6dbba53a95bba539a5bba538a5bba51ab5baa53665bba5351dbba533bdbba5156dbaa5309dbba52ed5bba52ce5bba52ac5bba50b9dbaa525cdbba522edbba51fbdbb9f5f75ba9dd09dbb9d40f5bb9ca0e5bb9bedfdbb9b0a55ba9a435dbb9943a5bb982105bb96bb0dba4aecdade3e1112630c288078318421ea3d5c3262248f216d1878a0f53cad12623c4ce262000000003be62262 ([]))
private theorem ngR8 : RegionCard 11 7 7 153000 62905 925562 1665 9623921119500060593409 := by
  have hp : pageMix 11 7 153000 62905 925562 1665 0 11273172 nr6Y=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange61 := Coverage 11 7 153000 62905 62905 62905 7 7 925562 1665 9623921119500060593409
private theorem nkN8 : pageRange61 1990000 2130544 0 7 :=
  agreeS (xs:=ticketRows 152989 1665 64 0 0 10 0xc95407bca237afed49e8209bf229ac1a4b9e2446d4ca0442dc80bbf0d94ea925d5328041331dbedea6155fb2ad4b9fdc6ac6c5c6774740e03252e7e8d67186d2966cbad5a6d4a1f6a47c571c0c6dfdf14a25287cc4db132094bbb4361969491ef824c42f8d6cb863e0c45247b110f0e59c70eaa9bcaf5479e9061) (by decide +kernel)
private theorem nkN9 : pageRange61 2130544 2329767 0 7 :=
  agreeS (xs:=ticketRows 152989 1665 64 0 0 10 0xd2464789218629574308e329b44d05253c6d79c290a232f43d061178d8e9e484d4288b9a873e363ebe56b4f6b12da29dffce9754e25f864f1d4b6892bf73679b107604f9c252ba1f7facca993cba6d4c1ed4ae8693e32ecdfd7e92e29c5529a151f5cadf5257cce5b35b4a684254f2826fa8c1c356c8527a0c0b1) (by decide +kernel)
private theorem nkO0 : pageRange61 2329767 2584770 0 7 :=
  agreeS (xs:=ticketRows 152989 1665 64 0 0 10 0xddbdbe795acb64993d49dc30771a61b6f46e8d924f226fe9edb3946cdba89c8773c89a5b6f681f7d054c7e67bcf0262f18d8f754ff461e825f3c09746db5fa8d3a3f3f5f35511257453d6b50ed945d0aa6044494324355fc3b78f2ec7e650ea4a4cdd46ba2495ba319dd43a911daf4d5dd56e25af99f10c23ea08) (by decide +kernel)
private theorem nkO1 : pageRange61 2584770 2895556 0 7 :=
  agreeS (xs:=ticketRows 152989 1665 64 0 0 10 0xebb253ccdf616b23300b0bb0fa90b1e709190bdbcbd2bb23fe8d82003298cc2262f4acd6f39dada47237587708dbaab938e5fae2476d9df97e36ea8f2d7921bfa0cc0cdfcb8d829c031e3197c24d64afcff360a50ebb86f2c36a57b12120f728c72ae065fd92b54857293dca1541f7c3dbda9f805b744f527e2e4) (by decide +kernel)
private theorem nkO2 : pageRange61 2895556 3209149 0 7 :=
  agreeS (xs:=ticketRows 152989 1665 64 0 0 7 0x3e5ee61dcfff69ff80030f7bcf7955aaeef3a11602b4c0d467d7f867b1c2d47444a9afad9ef2ff8d54f233e404298baa8efc5d9f36134d5b95ca62e237cefef6f6649a3291830cb672f7b47f9077289dba38c02cab46) (by decide +kernel)
theorem nw5y : RegionPlan 11 7 7 1990000 3209149 :=
  ⟨_,_,_,_,_,ngR8,((nkN8.join nkN9).join (nkO0.join (nkO1.join nkO2)))⟩
private def nr6Z : List Node := unpackNodes 1 0 10 19 64 1 11793742 0x77cc799fb594cccbcd94f58d6b6b8f4b2599ae487bd65cdac7be4d17337153999cb24a0f365fedecdca8f33417495c15be79edac59e66d291d33002b70033abf4cd95afa674f71a7a3b4a55c706094cf2d0fdea257823ddb5b099ec1a4ccc450c47a87b78f651865999793dae07b2c4f693b953345a41998d5c39ec677f8f5323dc7a985953d4bc7a1ea5b030f52c0867b151573d4a1cd1ea4d65cf524ea47a918c93d485861ec3eba0f51d7447a8dc233d466351ea2f1f8f515a127b09bfe3d445c21ea1eb80f50a6927a800003d400001ec00000f5000007a800003d4dbce1ea6c598f4 (unpackNodes 122 100450 11 21 42 22157 23556706 0x9a34d54c9a174d4b9a169d4b9a15e54b9a150d4b9a143d4b9a134d4b9a2f1d4c9a11454b9a10154b9a0ee54b9a0d854b9a0c154b9a0a7d4b9a259d4c9a06e54b9a04d54b9a02954b9a001d4b99fd554b95de6d4b9332a54c9298dd4b920d7d4b9172d54b90c6bd4b90068d4b8f2f154b8e575d4c8d2a8d4b8bf3ad4b8a91554b3e9f7a6931d5e9ee00000000252919733130d1ee184868f60c31a07d307661ee2fde11ec ([]))
private theorem ngR9 : RegionCard 12 7 7 153000 63306 925158 1781 10143755849040382559568 := by
  have hp : pageMix 12 7 153000 63306 925158 1781 0 11793291 nr6Z=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange66 := Coverage 12 7 153000 63306 63306 63306 7 7 925158 1781 10143755849040382559568
private theorem nkO3 : pageRange66 2120000 2292116 0 7 :=
  agreeS (xs:=ticketRows 152988 1781 64 0 0 10 0xd35406aa4b600b6534e8be64f49f9eded77215fc8f7a2b0f1d1a31ac09546dd413de89a13f4316d2795467b3bcf5a21fadcfeaec6b2c2567a43d6875c2f3c3e146d4a163944f4218e69ce372cfa82e30e503d085171f357360b758b58c7cf220fd25cca41db55dfb58a83c882fb8f2fa8f9762141d9b0f0a080a1) (by decide +kernel)
private theorem nkO4 : pageRange66 2292116 2547120 0 7 :=
  agreeS (xs:=ticketRows 152988 1781 64 0 0 10 0xdef78bb3f5debba12f29b76bf767f3989b4d8d230b9a66b8cdc6c789552cb95942e6980f276cfaa3e6d78c7b94dba59c06da04b8b091e65ddc36e94d10f631eb61d99fcb0b8d8a4cc80d78fdfcf050596a33629192f7595eb6b90e554528d623fcfad541dbb45d0c8a1d3588e7e6350abdd1d0b99130cd3a34235) (by decide +kernel)
private theorem nkO5 : pageRange66 2547120 2852593 0 7 :=
  agreeS (xs:=ticketRows 152988 1781 64 0 0 10 0xecee23488d73d9fc21eae1bc3ae0740cde7e0a898a5ab0a6cea08ca3641fde15a296aa37a7a237b7f494110734a2aa1165e718f03b83330baa28aa6538b968c37b58c9171689f29185ee45083ac222aee4527ca298ef8c033c7a20713de8bfa83418e1a8c989ce86aa462fe9f07d78131ffaf0841c7d0bca74fd2) (by decide +kernel)
private theorem nkO6 : pageRange66 2852593 3285270 0 7 :=
  agreeS (xs:=ticketRows 152988 1781 65 0 0 10 0x20168074e0dcd1f402e59108abfb609051b4a89e2858b183867e91ce497f90997e8b161e19cfb7363e58a369c3d1d2c17859f02d7fc8adc4f24438d7a0c53d993bd77606b4fc071aeb0467a605858c4b693a091a5c3e04f1c9949468dd440822ab497ede02afdf6dcb46f6245564a5bbb981b5ce326c8c8c87ac0373) (by decide +kernel)
private theorem nkO7 : pageRange66 3285270 3387435 0 7 :=
  agreeS (xs:=ticketRows 152988 1781 65 0 0 2 0x20adbc702903a962c2fd9d81540a37a155f04b3a6c5cb2bea3) (by decide +kernel)
theorem nw5z : RegionPlan 12 7 7 2120000 3387435 :=
  ⟨_,_,_,_,_,ngR9,((nkO3.join nkO4).join (nkO5.join (nkO6.join nkO7)))⟩
private def nr60 : List Node := unpackNodes 125 0 9 19 64 1 12134507 0xf3faff4f2387f4eff63f35f9607d8ec2afaebd57f3bb559772e98a00e77cff4e4827f32d72200b4a1f77deb8df384516fa578b47dd867ff4d45bdf3d0b75f4cc1bff3508167d7754cfac2e3ff497cd7762579000b7dfdf4b1775f322c70008867d77a4245f45ea6ef93db647d94941f48bca5f3357d27d33ff27d327827d30e847d2f4f67d2d7fe7c2c04e7d2a51c7d2895c7d26d167d2504c7d230ca7c2154c7d1f7027d1d8427d1b90c7d1996c7d177f07c159147d1384e7d1172c7d0f5be7d0ab827d000007c000007d000007d000007d000007d37d1e7d36d267b (unpackNodes 124 101803 11 21 40 23734 24989444 0x9c8275609c64cd5f9c64055f9c631d5f9c62355f9c612d5f9c601d5f9c5ef55f9c5dad5f9c5c655f9c5ae55f9c595d5f9c57a55f9c55cd5f9c53c55f9c51955f9c6c05609c4c855f9c499d5f9c466d5f9c42d55f9bd4955f94993d5f9408555f9367955f92b4c55f91ed155f910d5d5f9011b55f8ef5755f8db3155f8c43d55f3f5e3272326691f50000000025a6517931a241f418b208fb0c3ef07e ([]))
private theorem ngS0 : RegionCard 13 7 7 153000 64246 922174 1721 10923825051906481343318 := by
  have hp : pageMix 13 7 153000 64246 922174 1721 0 12134057 nr60=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange71 := Coverage 13 7 153000 64246 64246 64246 7 7 922174 1721 10923825051906481343318
private theorem nkO8 : pageRange71 2160000 2359005 0 7 :=
  agreeS (xs:=ticketRows 152987 1721 64 0 0 10 0xdcf381a733510ada3fc8ffb736ec265957aed89b4fca39719dab00aa2178a33bf3f28d105f66e2b62662a70f9120a2f114d8d32f5dcd9526ae4828aa1cb5fb3f5331fb9de6d1f225fd0d709156c2be8cb9747c885cbb589015508cffc0f11d21ce8cd541b659b51b66544748617ab517ae0889f7b96511b213d48) (by decide +kernel)
private theorem nkO9 : pageRange71 2359005 2688385 0 7 :=
  agreeS (xs:=ticketRows 152987 1721 64 0 0 10 0xec9803157ed1139f316a41603ac62f3370a848508c5a888fde9988007bbaf3376398a031e79a258a1d5428a334e3271372e506e1615ba6529638c9a5bbf8e5d40e83967ebc504a61a6be24f00b9829e024541296caa3841067452e3f87fd02254ae5df9dec6a6ce0858f40893630b78da54e70bef9c48ff24669f) (by decide +kernel)
private theorem nkP0 : pageRange71 2688385 3166516 0 7 :=
  agreeS (xs:=ticketRows 152987 1721 65 0 0 10 0x206ac894266cc548c4d582899bfd0b14e30debb16c95af052a7ea0b4f644fb5f0312b5cbe4cfb453ebadf8f794f2ccb6e485f2788d5fad1a1a325996898ebdcc131c54420ddb0aeac6d1879dc29a00898998219b569520f1ef24bac2620114336aae531e0431a6b7f3a4f3a64d514043b976593c149e1064c9a996c4) (by decide +kernel)
private theorem nkP1 : pageRange71 3166516 3565721 0 7 :=
  agreeS (xs:=ticketRows 152987 1721 65 0 0 6 0x22c27e5fadaa57764001b344c4495d6a83dde861006db523fa87f59a24b91489ab0d168bdeb0dbf84c63b28cfd01a2ceace21728d8c97be2cb0a41997bbdc1d58c1b67fe3cf047e319d3c) (by decide +kernel)
theorem nw5A : RegionPlan 13 7 7 2160000 3565721 :=
  ⟨_,_,_,_,_,ngS0,((nkO8.join nkO9).join (nkP0.join nkP1))⟩
private def nr61 : List Node := unpackNodes 1 0 10 19 64 1 13281026 0x2ecce3ea3295af5cf09274b7580fb1703a1fb8ac3cebbfa9e752c0e03e585cf7e364ba4e901ba579553067de92b39d7382e4e800a6000ca20b3ae2a489d136d01f6e61d179bb9653ac8e987d890f58fd6057675a99f93a109851f60811bef382ea7559d26bc1d5b53f2321b4eb07b5674325a67d987263ecbd9e9f65bc58fb2c5667d954c13e800aa800524f0fb278527d92edb3ec901c1f444ea0fb20b707d8f7923ec749d1f636ac8fb197f87d8bd193ec56b19f4002a40013db27d88ef53e8400a1f61c1e4fb0c0607d800003ec00001f600000fb000007d800003ece0ad9f66e6c4f9 (unpackNodes 1 779 11 21 44 22042 24236941 0xaa2e1de7aa2d35e7aa0f5de6aa2b2de7aa0d35e6aa28d5e7aa0ab5e6aa262de7aa07d5e6aa230de7aa0485e6aa1f75e7aa1d65e7a9fe65e6aa18c5e7a9f955e6aa1345e7a9f345e6aa0c95e7a4e4e5e6a22735e7a18135e6a10405e7a0406de69fa115e79ed1ede79dd065e69ce91de79bad45e69a8195e798f70de6976e95e74afc3af33e17e2750c33787c316e79f83d572a7524795978185c68fc3c662a743bf04274000000003b8afa75 ([]))
private theorem ngS1 : RegionCard 14 7 7 153000 64781 988884 1896 11693915741476838760853 := by
  have hp : pageMix 14 7 153000 64781 988884 1896 0 13280576 nr61=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange75 := Coverage 14 7 153000 64781 64781 64781 7 7 988884 1896 11693915741476838760853
private theorem nkP2 : pageRange75 2280000 2536507 0 7 :=
  agreeS (xs:=ticketRows 152986 1896 64 0 0 10 0xe95e359a9db16c6a23a9ad0eb9f51f696a8e9a6848ea637b7e655370c0d97413b2c296eccf9394a3c53c15b880b0a54910e37321099b6515512b8935bb7881c7b8717317164ae2464cae09a337b742851412ac8fca9f7dc880e52fcb21d0ab239545de4ac3502fc1d7742a28cdf8b76798f1fa8f3c290a8a30111) (by decide +kernel)
private theorem nkP3 : pageRange75 2536507 3014638 0 7 :=
  agreeS (xs:=ticketRows 152986 1896 65 0 0 10 0x20148b4d09e37d6183056fff6bf1d1c67d54c541605c2cb3e47d32ae345ac14f490b8581bc0f865d92c724318c11eaad9f6dec9fed2936c3c3643d5560ebbd0d1b593406d5d68762a1bd27858380f6d0696dd12d51f294eedac55cf303e72025aa1a019da000b6df91fd5ce4953eb613acc27a5a73b7c4c492a7457e) (by decide +kernel)
private theorem nkP4 : pageRange75 3014638 3609102 0 7 :=
  agreeS (xs:=ticketRows 152986 1896 65 0 0 10 0x23ade8d753ea3b496001b8906c6b89f96a9433017c003643978c290ff1b48c404b0306aea4115bd01d9bb1872ef060d2966e26792c9c20177fdc1919eb0ac3a0aff132c111edc2d32608b84f818e238ad78c189261d6030797694f7cd767eb124c0c0f20a710463cce1b18221d7babbc0ba168e7f22fa88443aebab2) (by decide +kernel)
private theorem nkP5 : pageRange75 3609102 3744007 0 7 :=
  agreeS (xs:=ticketRows 152986 1896 65 0 0 2 0x24817ef582250023e001c9083489b5235541fe4a280438a03c) (by decide +kernel)
theorem nw5B : RegionPlan 14 7 7 2280000 3744007 :=
  ⟨_,_,_,_,_,ngS1,((nkP2.join nkP3).join (nkP4.join nkP5))⟩
private def nr62 : List Node := unpackNodes 1 0 10 19 64 1 13054967 0x78ded9e7becacf2bd5b0fb8ed86bef56b19e2e7d43f25d9047fe61a73cf1a519e4b1db8f967a3dfcdcb9b3c417015ed5b119fbabefe79d1b593c002a00033751cf392066784f0427e3abfd5f2fd6dcf329915f9250ec3fd9f8d9e6b5814f0437347d85358fdcfe2b9e56f99af4787fcfe900e13cc3a289e0cf0f1fa642a8fc30c407e978433f0b68f9fa57b74fc2a6447e9447e3f09c161fa4a4acfc238907e90cee3f07fbf1fa3bf54fc1c3ba7e8d1ec3f061ba9fa2cd1cfc148b07e893f83f0424f1fa1d05cfc0b7ee7e800003f000001fa00000fc000007e800003f0e28a9fa6f520fb (unpackNodes 125 101295 11 21 42 22817 24719530 0x9f0b65759eedbd749eecd5749eebe5749eeadd749f0695759ee89d749ee755749ee5fd749ee48d749ee2f5749efe15759edf65749edd65749edb35749ed8d5749ef2fd759ed355749ed0257497e7ad749733ad7496ade5749635d5759577b57494c36d7493fb2574931bcd74923c8575910935748fccf5748e6705748cd055743fb5927d328fa9fd0000000025d6f18031d3b1fd189f78fe0c70308230e799fc307461fc ([]))
private theorem ngS2 : RegionCard 15 7 7 153000 65194 947067 1921 12151942345058243609663 := by
  have hp : pageMix 15 7 153000 65194 947067 1921 0 13054516 nr62=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange79 := Coverage 15 7 153000 65194 65194 65194 7 7 947067 1921 12151942345058243609663
private theorem nkP6 : pageRange79 2320000 2612193 0 7 :=
  agreeS (xs:=ticketRows 152985 1921 64 0 0 10 0xf03d7f79abd24a612249f6f83b994f2f8612df9c089274a9cec8c041b8b17ceb62169ae563abebcb370aa25f9885a63cd5e9764e544c65aaae29e970147a00225146c3c83e0a7a54e2ee687c94a591154d629293702f945487390b49acaca4a469e8e3a21913f88c4a6a28a8fdf178ae2971e2e053e80a2a3af22) (by decide +kernel)
private theorem nkP7 : pageRange79 2612193 3047823 0 7 :=
  agreeS (xs:=ticketRows 152985 1921 65 0 0 10 0x20ba522c22813d4c62c5740c740db5ca5d6481bb3c58adc6c980814e9c29167ffb8a75a1808fea6196f4404b36714eb144fdf8bc6fc66992228e38d5cb3d3e8f87e41e553b2d871aaf0767c0c2d857f73fa888da5494e2f5feadd0f7034c111b4a691b5e7fa92217628eb0a46947f343c87f3e571d0f04e08d286d24) (by decide +kernel)
private theorem nkP8 : pageRange79 3047823 3704393 0 7 :=
  agreeS (xs:=ticketRows 152985 1921 65 0 0 10 0x24c72124bc75ed5c2001c432448d6d228eda4e889c0037a647904989b2bd6391978256d8c8d1da6a527f2668bfc04ad788023565507ed535eba8061a7edd456062603ef97132026b35eaf881a3c46fd3dbc3c042637f490d983dd65a01013c084c3c07e15fafcf3ffcdbf941e18104cc216b97166e19c8a83c2f5114) (by decide +kernel)
private theorem nkP9 : pageRange79 3704393 3922293 0 7 :=
  agreeS (xs:=ticketRows 152985 1921 65 0 0 3 0x1314099fc8af14df0000ef65d25cf461acafde8102001d82d8caedd3afa77575d00003a31ee) (by decide +kernel)
theorem nw5C : RegionPlan 15 7 7 2320000 3922293 :=
  ⟨_,_,_,_,_,ngS2,((nkP6.join nkP7).join (nkP8.join nkP9))⟩
private def nr63 : List Node := unpackNodes 1 0 10 19 64 1 13262475 0x7b0b2a13d010508c1fe101912fac1f7ba5a12f712c065e5cc80ea4694273e38a14b6458ff6d98a04e11b54242b3f60960dba03b3c8684d5e6742002a1003467d5099a1928450aae80bbbe560b0cdb50b2fd1a032564c405ba7ea12c3a3d08452708087c290251647a1177ed3047a1b90192cd7424509fa10d382a046652d01319f48098065404b9c8202599ed012b2488094b8f4049ede2024beb101244ee81112c940482052023d451011cbce808d68a404637d2022dcf50114eaa808974540443c5a041da91010baae808000040400002020000101000008080000404e6182027185100 (unpackNodes 128 103777 11 21 42 23229 25150791 0xa1c6258da1c5358da1a75d8ca1c31d8da1a5258ca1c0bd8da1bf758da1a12d8ca1bc7d8da19e0d8ca1b9158da1b72d8da198458ca1b2cd8da1938d8ca1adb58da1aab58da18ab58ca1a3ed8da183358ca19ba58d9978758d98b8758c982ead8d975c958c96ac758d95c9b58d94b1658c93af458d9253ed8c9102dd8d8f65c58d40a3d286337b0206000000002659f18532a2f205191f09030c70e88231e55206313eaa04 ([]))
private theorem ngS3 : RegionCard 16 7 7 153000 66369 836970 1841 13167163679301476565737 := by
  have hp : pageMix 16 7 153000 66369 836970 1841 0 13262025 nr63=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange83 := Coverage 16 7 153000 66369 66369 66369 7 7 836970 1841 13167163679301476565737
private theorem nkQ0 : pageRange83 2380000 2807413 0 7 :=
  agreeS (xs:=ticketRows 152984 1841 65 0 0 10 0x206fa2aa38d560a1251d56b3a402c087795bad82809e2a06ee7f1bc40f88ff0a9593c529852fbcf18a808bfaa692f8a24591f3228c07c3314ca65e13f5b03d5b57dc2f9314b48baa6b41779cb9bba551cff279b84c45a6f20e275893483aee37096c2c1e1022bae1b17ed386c929f46bbbed3e7f1ed494a0d924cc6a) (by decide +kernel)
private theorem nkQ1 : pageRange83 2807413 3699920 0 7 :=
  agreeS (xs:=ticketRows 152984 1841 65 0 0 10 0x2633b7c6098ed1972149c3a67cac5334a683bddff041b682c2924875334d2b4c758b669216b2135a025d40a61f416cce5ebe3ba3b5d8ebebf0c42a594f5446a13cccdef9fc98454b1a5a28ba2ad00c2ed2f660de6159371150ba04949738b522cbb903e17615806fff5be4c42d6a28241918a25431a54390a3aba5f9) (by decide +kernel)
private theorem nkQ2 : pageRange83 3699920 4100579 0 7 :=
  agreeS (xs:=ticketRows 152984 1841 65 0 0 3 0x14660dd92c80c916300afa478a7ed045aeeb6a3d200c9e3f43ce0b3cc514d21cd5c11ba66dc) (by decide +kernel)
theorem nw5D : RegionPlan 16 7 7 2380000 4100579 :=
  ⟨_,_,_,_,_,ngS3,(nkQ0.join (nkQ1.join nkQ2))⟩
private def nr64 : List Node := unpackNodes 1 0 10 19 64 1 14121191 0x2f93d4063c6cb0bd6c3686ba891029744720798e2d0fc6602872c8043fd98e681b721350f0498983568d281ea4e3a1b41cfd0c00a3400cc52d43e3a36a193983204e84f984bd25743c967e81092649056212686aad2f43909932020aefc0d38c52865a1c0c19d64440e32dbd0f07c9286327ac8198670408bd312045b871022c338811539840400a580051fc902275948112d6c4088fec204448450220830810f5ed40873ca204364350219636818bb7140855e52020028c0013a8a8108dfb4083f48a041bc29020bece810084140800002040000102000008100000408e6b420471e1d01 (unpackNodes 1 771 11 21 44 22669 25178906 0xaef9b612aedb7611aef6ae12aed83611aef33612aed47e11aeef3e12aed03e11aeeaae12aecb4e11aee55e12aec58e11aedf2612aebece11aed7ce12aeb6ce11aecf0612aead3e11aec47e12aea19611aeb7a612ae935611aea7b612ae818e11aba32612a280d611a1a11612a06ece119f4f9e129dd4c6119c607e129a8396114c92c3093f5ad2870c7da080326082063e8bba87251b798218cee9033da3aa873d0cea86000000003c86c286 ([]))
private theorem ngS4 : RegionCard 17 7 7 153000 66622 831650 1645 13871134497867118011894 := by
  have hp : pageMix 17 7 153000 66622 831650 1645 0 14120741 nr64=true := by decide +kernel
  refine rapidRegion19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev ncR4 := Coverage 17 7 153000 66622 66622 66622 7 7 831650 1645 13871134497867118011894
private theorem nkQ3 : ncR4 2480000 3022195 0 7 :=
  agreeS (xs:=ticketRows 152983 1645 65 0 0 10 0x221ab587af010f66e75d70eb942a9a54571bbc2e98e5ac54e683f2330ae80767db9cb570ac3052338d6200ef27a40eaad76e04b33184706951fc81d4f32b3feaf3a3d43b5d59122a916d07eb4c1c71085e6ff24550e198fb2360eef4b49a0c47a9f2b1df1d192cd604738748f539261bdab6a965f641c4191aa67ebe) (by decide +kernel)
private theorem nkQ4 : ncR4 3022195 3882827 0 7 :=
  agreeS (xs:=ticketRows 152983 1645 65 0 0 10 0x27b8ef551e386bec23d9d9fa54e80316620c5618d491ba1cc29b0624ff4103d9c712371f477320f34b5ddcf3c1d226df5ece56de963f9531eabe511af2d34935d6518d8fd7bb0bc33f3998f0a67a9265cc34916d6403191ac2b52467581b392dac4221a2ee25ec2b1c1d6ca67d807bfc5068476ff7d483accfaf1679) (by decide +kernel)
private theorem nkQ5 : ncR4 3882827 4278865 0 7 :=
  agreeS (xs:=ticketRows 152983 1645 65 0 0 4 0xa91e63bca250bc630008294a14d23c482f2ee5130142feff52921418d0704a7bf6329f44c0d06e266a694f540287b3c61d1) (by decide +kernel)
theorem nw5E : RegionPlan 17 7 7 2480000 4278865 :=
  ⟨_,_,_,_,_,ngS4,(nkQ3.join (nkQ4.join nkQ5))⟩
end Aster71.Bevel
end
end
section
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
  (b+u)*178286+1

def widthFloor (_b _u : ℕ) : ℕ := 2

theorem regions {b u h : ℕ} (hp : Pending b u h) :
    RegionPlan b u u (altEnd b u) ((b+u)*178286+1) ∧
    (altStart b u = 131071*b ∨ RegionPlan b u u (131071*b) (altStart b u)) ∧
    (widthFloor b u < start u ∨ RegionPlan b u (widthFloor b u) (131071*b) (altEnd b u)) := by
  rcases hp.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩
  · exact ⟨nw5g, .inl rfl, .inl (by decide +kernel)⟩
  · interval_cases b
    · exact ⟨nw5p, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5q, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5r, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5s, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5t, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5u, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5v, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5w, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5h, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5i, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5j, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5k, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5l, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5m, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5n, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5o, .inl rfl, .inl (by decide +kernel)⟩
  · interval_cases b
    · exact ⟨nw5F, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5x, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5y, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5z, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5A, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5B, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5C, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5D, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨nw5E, .inl rfl, .inl (by decide +kernel)⟩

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
  have hd : d ≤ 131994 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hm := altitude_degree d hh.prime.ne_zero
  have hlo : 131071*H.totalDegree ≤ altitude d H :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm
  have htop : altitude d H < (H.totalDegree+Raw.index H)*178286+1 := by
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
end
section
section
set_option maxRecDepth 32000
set_option maxHeartbeats 24000000
namespace Aster71.Step14
open Bevel PackedStep14
private theorem v0:Covered ⟨9,6,3,1,0,0⟩ 6 1179639 1482930:=
 Snext 1381272 [(s231,88429,[0x7907b4c76fa7cc590c02a77a8f94c6e48e9c24b7ed3c401,0xf2045a91eda383ec000554c02aac6cf1bbfe144f098b8013f7fa,0x5143a3b7b547b6a600002d002ac22a74298d88fde84b15941e07,0x44773b9571f2db36028162a67fc3cc5671002ae58af6dfc4ddeb0a4b18144ab9,0x793daa6db5f9233c0502ae1f121f885e900005d002b0df9cef9fc0d96b5cb19547ccc,0x2817d4922fd924259002b3749f986c9798aca8b1a94b10d,0x2819d7c89d0df3bc9002b6045ba01cfa15a208b1bd4e426,0x2500ff1e6535e59602813d46f11d1bd5e1002b866d30f50b4bf92f8b1d151397])] Kq (
 Snext 1432410 [(s231,88429,[0x28a3fe3ac0a65a8f9002b8d8250c314a9d950cb1bd51c78,0x1d211270b43917b202815c5dcee8be38b9002baf025da10482cf4e8b1e5545ed,0x52a064a1cc80fb1700001d002bcb393a5a49a2d3efcb1cd568ac,0x5233d3b8828af4ec000015002be2d4be2b920f71d40b1dd585f9,0xfc1d69e36726780028f8e040422ae60b1002bf5d139e5368330e78b1e959d81,0xcc4771bfd01c526028f19ba25c8559d19002c04ebc07352ef4076cb1f15b021,0x520c7568eb990830000025002c107bb1da0993b4fb0b1f55be21,0x8b4e5b8cdc762dc028d9b0b15eda39689002c196ca306beef9e93cb1fd5c965]),(s232,88429,[0x28d1bb9c7a24abf71002c20432443529fdfda8b2015d1d0,0x2900c90393c5de6b1002c280bb437c8e541444b2015db59])] Kq (
 Snext 1451151 [(s233,88655,[0x4a0f155bae78f4602938936b59b383271002c666720bd977eeb35cb2615e336,0x7674ed39e63090405259479643377c1800000d002c6b2362380fbf3b92cb2655e8f1,0x52726e0bd7d727a2000015002c6ea2343018e6e2804b2655ed2f]),(s234,96566,[0x501e62c6d96e30f4000185002c2394c2b795c219760b1e55f559,0x281fb9f0437615f31002c27054106d216aceecb1e55fc72,0x2c2bd01e3c9e1c142e0b1e96026b,0x1935787f768b0a0000cd7b6769345c71202c3162ed576c6a74260b1e960973,0x3cd2ba89a396500001f7c0e19d8479d1202c37b176cf2bb4a50f0b1e961167,0x2949a912585609202c3eba553922bfa2a88b1f161a49,0x317bf08cce4bfc0001aa5a171fa025c1202c46e25454b4b618858b1f16248e])] Kq (
 Scheck [(s234,96566,[0x3315ac12e25f6c0001c2d91272d4a309202c4fd7f7aefdfbc4740b1f562fd8,0x2c56415961aa67a7c68b1fd637ec,0x3017b6553509360001bca8b1fda509e1202c609b4a52f22e81f78b1fd644f2,0x3b893d2524922c1202c6b67af3a858b0f4dcb1fd65284,0x459bd27f4f9c5e0002ae9bf51e10bdc9202c76b01690bf0d10768b205660b3,0x1aeaca7493ffd51202c823813eeec9ecdda8b20d66f30,0x2f2decd37954a71202c89232c4a95f412338b20d677dd,0x50473287103c5d9202c947257b030129a47cb20d6860b,0x57debc0edbd5f40003db7f4d3168cde1202c9f29e932ac88f1520b2156937b,0x11ab2c196f3b219202ca9b4d44e29bee713cb2216a0b1])] Kq)))
private theorem v1:Covered ⟨9,6,3,1,0,0⟩ 6 1482930 1531433:=
 Snext 1511206 [(s234,96566,[0x1d058812ff494400015ef399ca3d5b31202cb3bb34827b6f45d4cb2256ad3d,0x101bc07256f1f41202cba4ac61f4a4f9a8d4b2296b573,0x28f4a4b7c3dfea9202cc2d7d6026eaef2c88b2296c023,0x26cb2b528943811202ccaadfc52077da8fdcb22d6c9ee]),(s235,89898,[0x9ac673df47c2621202e7b70551f7eb51fb98b4696d7aa,0x31f019c594b0481202e831171de1cb068668b47d6e0c0,0x54e69e9dec03dd1202e8de0328500e22db9cb47d6ed97,0x29762372c04e92000287dcfddf12d7b1202e982b95fa3cfff1424b4896f9d2,0x2cc6b09ab411011202ea17a2b953471a3598b48d704de,0x13d4d9294b40d800015151f058ead501202eaa23a495da08a56e8b49570f25])] Kq (
 Snext 1521854 [(s236,90236,[0x122c515a760a37d9202f09989116e67795438b4f5717f1,0xfb8b4ffdfb257c0011f8de61086fd061202f107941e9204a47d3cb4f972003,0x15fac65035cc269202f170d0336522e2bc30b525727bd,0x4b89d00cfb43440005c1d2bdef51cb41202f1c69188f22dc0ea64b51d72e05,0x520a209f8675429202f213d569a45dbac64cb521733ae,0x46524ba0439d619202f258e7ebc729e1a40cb525738bd])] Kq (
 Snext 1529283 [(s237,93606,[0x2f4a9e3d570379b0438b55573ee2,0x5f08341fa4520000081d7a6eead6ca9202f4f7d98dedda415f6cb55574496,0x152794cfdb4d811202f538da6b69e4eea950b55574953,0x5ffef5c99ee189202f570231ed6ee313454b55974d5b,0x1c5924e9472910000296941d72658b01202f59e174171b18c5014b555750b5,0xf6210d426bbc000016d51cad5f6b931202f5c419589e61ff7240b5597537a,0x1d1c43dd4c2d9e1202f5e3629cbfcbe940d4b559755c2])] Kq (
 Scheck [(s238,94605,[0x1312ad55f95fc84a01d0b9a13638c9f2d1202f8a9d92ca991ad1354b12d757d9,0x12d9f4c6cebfbb5201d11bcea2ff217f91202f8c669eb6ca0b7d508b12d759f0,0x1348e3c984f962ae01e1f23d2fa620d7c9202f8e3536b58fea89640b10575c0e,0x1c9a96bff143d8b59202f90035fd987747c854b14175e28])] Kq)))
private theorem v2:Covered ⟨9,6,3,1,0,0⟩ 6 1531433 1561092:=
 Snext 1537913 [(s238,94605,[0x13228d36ac2238ba01eaf538deb6aeb719202f91d8900c32556b738b0f176050,0x12e639e0fd2fa0a201eb580ab67fef00e9202f93a2321632827cf0cb0f176267,0x1ebbae8e39e1ec439202f956bdfbcdc3b6ed48b0f17647e,0x16dc85559bb6f78602644b4888729bbe59202f9788c8a6ad53ef4a0afcd76705,0x2cf7b0a731628d5804c9956ea829504de00000d202f99ce410ec1e0a4bbcafcd769ab,0x160a8379bab074ca0263a5eac0595efa01202f9c15dbf310f4b49c0afd176c5a,0x26428f263f02ce9b1202f9e6906aaac99e3d10afd176f13,0x267f95094296f3ec9202fa0c612f729fe74674afc9771d8,0x14e9b429238a63260266daa4a24fbbcc71202fa328d40fc2ffa7f1cafcd774a3,0x26aaddc5222a11681202fa593c1333dc34094cafc577778])] Kq (
 Snext 1545076 [(s238,94605,[0x1433e01263f3d5ac026b3750b4a9c8a961202fa8026b683a29dd674afc577a51,0x13bc4c3ded5f21b6026a1b4fd1ad8ecc79202faa72e37b5da0005b8afc977d2c,0x26aa4e77f02ec1b99202face1af51cf65b3878afc978005,0x26b2e9601a2c21699202faf5090a4d3a640834afc9782de,0x1243518bafd29714026379088abe0360d9202fb1ac6dbcd22ccf2d4afdd7859e,0x11d2a5d45b440f22026256fe68b5aa7939202fb401c2b5a745ea508afe178858,0x26480743815a9c111202fb6540da6db1dbab2cafdd78b10,0x114d40d3013930c6026d44324912f1e3b9202fb8bb9d4427bc1a590afc978de2,0x10f060c84a1b155a026f70a159ecdacbf9202fbb1be66a3eeb83338afc5790aa,0x108773437f888c3a026ff85ef6cc41fc49202fbd7dc008a6fc85b68afc579373])] Kq (
 Snext 1553508 [(s239,90575,[0x2bc5955a5acc2ce99202fce9ff008f66c4c470af3d79677,0x5915eedb303b25c0000015202fd175fece770ec7138af21799b4,0x112566989c7023b002c5ee29ed9cd11dd1202fd43c73a723ea0c8a8af2979d07,0x2c69d5a55f47f3fb1202fd71bf6e0a8ce60bb8af297a062,0x2c74cac3245f420f9202fd9fb988ba5583e398af297a3bd,0xf7254f82040edee02c7fc1f93a7896c59202fdcdb531a8fa7c0e88af297a717,0x1dc0c92900d377d805915d092b91dd89c00000d202fdfc885651299ac904af297aa74,0x58c1e6df2d4651c800000d202fe29d0f8862e588028af317adc2,0xdb72050308952ee02c861db9e84740a89202fe56eabda8e5d20d84af2d7b118,0x2c76854cfe5eca709202fe84230ae87cbd06f8af317b463])] Kq (
 Scheck [(s239,90575,[0xc93438fda3dd51602c811d1cb3e8837d1202feb072ba0ccd034458af317b79e,0xbea7a990be529fc02c07237a2cbb06251202feda7d9c9ff4264c9caf457baab,0x2c7b155daab26f4b1202ff05bbfd44e98a696caf357bdd4,0x590b09ef48aee884000015202ff312d87f34bb2a944af357c0e7,0xa708bfb3648954202c8f5284e3d501131202ff5a2288d68d7904bcaf357c3fa,0x2c7e8621898499849202ff824277f998cc9c84af397c6e6,0x96d8b3480ba8aa802c87eda1f3faf4ec9202ffa97cc4427311f898af397c9c1,0x2c9156ae7ce4385b1202ffd0b8732984318a84af397cc9c,0x2c9c7300e8d2a4681202fff6510d3a5b21ec3caf397cf58,0x7fdf604231b338c02c88bd5fe83694d81203001af98a2cdc9b806caf3d7d203])] Kq)))
private theorem v3:Covered ⟨9,6,3,1,0,0⟩ 6 1561092 1574167:=
 Snext 1566659 [(s239,90575,[0x59230ba2602a70b100001d203003f9d101d2d321eb0af3d7d48b,0xe493d4f2874057c059337252284b0f8a0000252030061b836a33631cc1caf3d7d6f4,0x2c867b9bdec8aed71203007fb13e44d27d2c90af417d956,0xc9fafb3dcd8fbb80591c8f0d4250d71900000d20300a01eb997c7de863caf417dbb0,0x592bcdf68d49f6d300001520300bfacabf57802c574af417dde9,0x58f92cd16771d6a02c9ca700bc40397b120300dbdf8391dd12b7fcaf417e00b,0x2c89017376bc0c1f120300f81190c8bd59aed0af457e217,0x4dd12e9b13fac9602c8f67749c2c1cfd920301128887f99213fce4af457e403,0x2c95c016fc9abeb89203012d007cc338bfa698af457e5f0,0x86ea91edc9aa01805937d79d5402518900000d20301469a9781c3c915bcaf457e7c2])] Kq (
 Snext 1570158 [(s239,90575,[0x3eb28836e1da41e02ca19d06f21a580b1203015dadd1281d3b3e34af457e97a,0x5919411fab534a580000152030174b9ac19aba2b720af497eb14,0x2c919171c97ed275120301893f0c219cc3b314af497eca3,0x31abebc9afad9d202c9682c1467522561203019dbee25b94ab7304af497ee21,0x2c9b38b4c70794b7120301b1640ad49ac15810af497ef8e,0x29ec151efe4649202c9fc1538d54ed83120301c42f2a73b6d33140af497f0ec,0x2ca3e0bf9b3a4837120301d5452087c1ba1144af497f22a,0x4677d07a60c1954059556a390d14c8fe00000d20301e596570786b450ccaf497f355,0x406a00562f2a7200592298ae9c98d51e00001d20301f5b2d40e3ea54d04af4d7f464,0x5929323f85aacccc00001520302036211cc685e5e40af4d7f56d])] Kq (
 Snext 1572181 [(s239,90575,[0x1a8269848f8acb402c97aa3db5d8c110920302103a8b05ad7f8360af4d7f671,0x5935eec9c7f7741b00000d203021de595c98b6d1b08af4d7f76d,0x2c9e16f05d1708171203022ab7be58912dcc1caf4d7f85e,0x2ca0fac2fc2f41e392030236ae3449f1a91cacaf4d7f93c,0x2ca3a2d47fe86c2d92030241ca555024b46d38af4d7fa0b,0xe3f548ed9b5a6c02ca6591b261151bf1203024ce638daac2a73a8af4d7fad9,0x186cc3e9f2c3ac405953418377d2eb0400000d20302572cbbd030ff9b1caf4d7fb94,0x2cad8dfe11ca3b401203025fc8eac246f643b0af4d7fc37,0x2c924cf9fb120e1392030267652e382ba3541caf517fcc5,0xea0aec7111f06005928bb98c9e1aba100000d203026feb8e0504f01f08af517fd54])] Kq (
 Scheck [(s239,90575,[0x5eeae0dd2f381e02c95c8fa732f7f9012030275ec9ffea39e7ff4af517fdd3,0x48cf4516f7254e02c977021a9bc34ac9203027cc2ff2800bc1bccaf517fe52,0x2c991755252f57df12030283996916fb1bf81caf517fed1,0x3b3d851dc1c8a4059357d29cc79701f00000d203028a6dc68ac6381c54af517ff4a,0x2c9c3800e3087cbb920302906b81957ed96c58af517ffbf,0x30297283f3ed0d6dabcaf518003e,0x302a0526a532ebc5da8af51800ed,0x302ada71f5be2af5b58af51801eb,0x302bffbc936951fa834af5180349,0x302d8394a5c731b4498af5180516])] Kq)))
private theorem v4:Covered ⟨9,6,3,1,0,0⟩ 6 1574167 1836684:=
 Snext 1600885 [(s239,90575,[0x302f7d071549de1ac48af5580770,0x30324d16427da680d14af5580aca,0x303610579a339da71d8af5580f42,0x303b5081325af706400af5981585]),(s239,80149,[0x30449954cbe9fa5f2d8af6581d30,0x304cb87025ffa2ccde0af65826ce,0x30543deda5085780c0caf6d82fc8,0x3061a67b387aa985268af8183fab,0x30737c49c958e475f74af79854c6,0x308871ec142f48dd1e0af7986d74])] Kq (
 Snext 1666321 [(s240,76240,[0x30923445a288731c47caf9d87839,0x30acece676991b7d8dcaf9d897a3]),(s241,76240,[0x30bacdd7c72a3122d20afd58bd9f]),(s240,76240,[0x30d6f442e4ca8f0d244afc58c959,0x30fe829c894732999d0afc58f7a7]),(s241,76240,[0x31194588c4b2e217c0cb00992ca8,0x3121bdddf89d06c2e3cb01d936b1,0x31506021c98fb2b3c64b01d96d10])] Kq (
 Snext 1737308 [(s241,76240,[0x3181cd230105ecc4b70b03d9a6bc,0x318c2b1c3d177a9a58cb0659b2f4,0x31bdc1567d68cf495b4b0659ec72,0x31dabe2589102300d64ae65a0cb7,0x31eaf48b739c2f5704cafbda2068,0x32011a6508471d59f60acd9a38f6,0x320fd7c21d1ebc86624af4da4b10,0x32238218924eaf4212caa75a611a]),(s238,94605,[0x3229b3bec1639bbdf0cb03da6b12,0x323ddd95c89e7852d78afc5a825b])] Kq (
 Scheck [(s241,76240,[0x324886b0c1bd6848174aa35a8d4c,0x326a4ee7c079d97133caa35ab572,0x32917b43aa2da3e3ffcaa35ae3ba,0x329a94515f0713ba0bcaa5daef01,0x32cd28c87cb03a8ffc0aa5db2a98,0x32d3d7e20a3474665b8aa85b32ec,0x3310e7bf74c3278333caa8db7aba,0x3355afea11a9e2679b8aab5bcba3,0x33613fb86eb4bdb4880aaddbd978,0x338b022b68954e6653ca8d1c068b])] Kq)))
private theorem v5:Covered ⟨9,6,3,1,0,0⟩ 6 1836684 1950000:=
 Scheck [(s241,76240,[0x33ad8dd5348a33411fcaaddc326f,0x33d77ae0d2d32212aeca821c5fc7,0x33eb4290ce58f8779d8a9a9c78de,0x3427ffe4b23930d5f8ca9a9cbfdd,0x3450036265dac037b8ca579cecbb,0x3467ac6502b6d2637fca9a1d0a1f,0x349d646c3dbd7656f88a591d491c,0x34a6fd4513ce68a9cf8a98dd53d7,0x34e728eef7fd50d9318a57dda0f6,0xc003502856695d7b69e374a569dc12f])] Kq
theorem njc2:Covered ⟨9,6,3,1,0,0⟩ 6 1179639 1950000:=((v0.join (v1.join v2)).join (v3.join (v4.join v5)))
private theorem v6:Covered ⟨9,6,2,2,0,0⟩ 0 1179639 1846372:=
 Snext 1341850 [(s242,70204,[0x364480e3a64dc6be0000bce025baaedc75b75000fc09d552e934,0x1af190a22964d3f38e0260724f2352be7f97f89d793629c,0x795df2e65b49dc98031e12ffb930a998d0001fd002633a42f7eb6d7c558499013a5d8,0x1550cf7bdd2001c7900263621f8c58b7d2834899a93adeb,0x1a626017782480ad10026703e28938d3779c3498d940b83,0x1add034d28b3f34790026b524b471df7aaf6f498e147999])] Kq (
 Snext 1498980 [(s243,72513,[0x20169beede98832b100298c00169370353249c9d654f126,0x3df95ec1e6afc3630003250029e72356c680424d6389da956dea,0x1f3c6f363173dd9790029ea5ba250be3cc6bbc9da157950,0x3d62e1a69ce0205500005d002a3a3262502b74d16a09dd95eaef,0x2a8578e722e84ea03dc9dc96584b,0x2a8c75d66e6210133289dc96626e,0x2ae2c8400e6826510609dc96df63])] Kq (
 Snext 1634837 [(s244,75102,[0x2e0e2c6b3ecd4734ec4a099724bc,0x2e511415d2b7d718890a09977d6c,0x2ea16a5634d1ddcadeca0657e7a2,0x2ef5187c2199d6d5ab89d958584e,0x2f68e2fb64b821228449d958f214])] Kq (
 Scheck [(s245,75102,[0x2f77d91a3b934879a889de5906a4,0x30087f289b9bfffc8089de59c540,0x3017729c2917129433c99c19d471,0x3079a856fb21c80814c997da5892,0x30bb9b43ffcf9e7f4fc9895aae90,0x312e9b3e55619af8ab49895b4862,0x31480d260734781de449949b6c70,0x31d9dc47fe3ed0e786c98adc2c63])] Kq)))
private theorem v7:Covered ⟨9,6,2,2,0,0⟩ 0 1846372 1950000:=
 Scheck [(s244,75102,[0x3201690cd2893a9edb094c9c5b2e,0x326e89525b35b68b5d094c9cee2c,0x32762ab6fe093bd7ecc94ddcf8cf,0x3301f3cd9d0c65f610094dddb3c8,0x330c6ebc4ced5977ee89a29dbf26,0x1400330e1047893aaf9e2c49a29dc12f])] Kq
theorem njA4:Covered ⟨9,6,2,2,0,0⟩ 0 1179639 1950000:=(v6.join v7)
theorem nja1:Covered ⟨9,6,2,1,1,2⟩ 5 1179639 1950000:=
 Snext 1478199 [(s246,184553,[0x33e40d71a4e4c21f28e32f7417ef93d465451ad8a9d38f19,0x124f13cd4fd449ff570001c4e3429a86b128b646375a57dfd4c6ee,0x99675340db0c4908a12348533f2822fbe8fc565605552250,0x974da99d3a444afe292348ebb71738dd48d090560b952c58,0x975b751f1af45e9769234fb0db9892fe810a595613159bbd,0x260a8a2e7789e8d33a9ab617898d06a715812356dfe08a9b09244a0096129610ce,0x41518d6a845479ed1d2f6dc98be7e10855a0002bd235eb7bbc533fcf1b5145622568e36])] Kq (
 Snext 1659144 [(s247,181933,[0x12a7f1d7669432373c0002852365b5f7799e2430686bd63557090c]),(s248,178929,[0x1af8ab1cf89aa0c438ad55c686d6ec09ba200005d2377a0352b9253d7fab9d6dfd7829a]),(s249,168650,[0x3afb571ca4e41ebef9238b90d7066686d0789b575057914a,0x38fbc68175debe4d012393fef004f6c1f2fe5d575d981348]),(s250,149712,[0x6a9bcd400d14fcf7a923b320373c4b1c0b8619173dd87763,0x4c604c7908af8ff5c4421909dc15a648cb123ba51b5d93ee568ebae179518e0f8]),(s251,82339,[0x691a4641fb6d02b212033d9af874b883b94eacb14991427,0x34adb80bfe0fbb9004d187dbf5da3e9231203413436cd1f73322764b36995107])] Kq (
 Snext 1792201 [(s252,83027,[0x3b0b4d253893e61b92034fa89eb241a9afbf4cb5f195b60,0x49e13b9b8cb9200756a973a60d07a2c035bb14140940cd51ac035288b85c57cdd94fa4af2198cf4]),(s253,83552,[0x49bb937d0b1f600692b20199010dd940359fb1151f5c93bdac0360ada789cab57dff04b0259c64f,0x49698ed153652005b848bb8dc307f04035640ac6c84981582c036478db87a218396d7cb055a0592]),(s254,84045,[0x50a231fafb6fe005344208288c54f6403aa48170b6dcf4772c0372c5e4cabc7edb31e8b0e5a4728]),(s255,84641,[0x3898ca2d450dd00eac037fd9e9bc57abc55388b205a502f,0x4de596e3975400037df95b4060bd7b8038a6f95fb3dfeacdac03844aedbb02415218d0b231a9673]),(s256,84924,[0x77aad6f5fb22ada8000056c038e7c1e274bb3b4e2f0b299ad6a4]),(s257,85440,[0x3d1e0c7364d51bd29e039d84ab17753cfb07f4b381b142d,0xb6d643b94ddd30e803a322181c9fb297db603a1db8b525b1b7260c4ac65b58c8])] Kq (
 Scheck [(s258,85938,[0x3acd233c9ccd0b37b603ad5cc8ce2049e20b44ad2db620a,0x968a066cb0e8588203bd7470d91cf300eb603b201709f2f56165354ad35ba8ec]),(s259,86929,[0xa72471a91e94cfdb603c91203c1838fbc64e8b4f1bb6bb,0x2bb9de167df580aa1603ced7bef9cd3183074cb119c0df1]),(s260,88866,[0x2eca6f567116db3c96040290e8d2a7815becb0b409c7779,0x41e36557d38538bbae040698f45e7ab6408220aa39cb0a9,0x13d6f8674bf5b206e03e55c83bfda3cabf2e040dcadbb07c9d5652b4ab61d1787,0x4296b5d7a5ab517aae04153e8a491bd8559ef4aabdd81f8,0x88775f09ccd68e5f000016e0419c01c102a136de89caabddc12f])] Kq)))
theorem nj0a:Covered ⟨9,7,3,2,1,0⟩ 1 1179639 1930000:=
 Snext 1398679 [(s261,68982,[0x9c41dd51fed99e0004ba7309e39f83334028b4e111a9c8579d48c97b53b93f,0x1afc13b9e89a35130002ad00293fed699b54bdd6b7495ad48983,0x66ca6919fb59c5c80141eaac78061b9b5320297ba7b7678846dfcf4914d4ec1c,0xd631b1148ca140000322bcddff6bfbd2f0000172029c0e36c1c26cdb1a048fc155796])] Kq (
 Snext 1628511 [(s261,68982,[0x5afed01122acd7c801a8a31f3586c5ec23202a0690bc5c5f46bfa9c8f615c330,0x44c7672e188bcf48019cc807f61b9d749b202a4651fcb7a385ca5108f99624cf,0x23586636b5f613d0012539bda8ad00f7d9202a8b349609c3db0e4e890ed68e23,0x12a523bbc7fc53261202acbc904401974b494090f96f1e9,0x16ca76a4f28aaf2f9202b14c30c8a2a6a1a18090697628e,0x869a81f5256ee0100194228034e3288433002b2d216e585283131ac8bf17885d,0xf44d79f1ccbe9a340343e2e2e29a9015f000037002b63559802f4162e06c8bc17dbeb,0x6c975bbcf90b58e401af47bc59c2d1e9bb002b98eea84b95f8520348ba582ed2,0x58d2bc9a3f83534601a74d4ed3535927cb002bd0aa0e7316188bc7c8bd5884be,0x331de9913ff65c6c012f57128dfec3eb1b002c082a3390e4aa847888d1d8d95e])] Kq (
 Snext 1782388 [(s261,68982,[0x3860445a4a53a6bc01a8190832a7c30fbb002c37a3db639420579188bfd9223d,0x1b76c67006811f7a1402c6a4cce451ef4916ac8bfd9706e,0x497737d2ac49372803363c222429a9ada000075402ca26a1184bea22dfc08c4d9c653,0x6dfc46ab91e38121402ca86c32a49ba205eb08f4d9cf33,0x198bcc62754e9f8f9402cdda444e64a807578c8c6da228e,0x8a478a1ab9db92ee01ab006a472ec7893b602cfd7c2f07cde5fcb34881da53b1,0x7e7ef5926cea382201b30746b815b802eb602d2972fa032c5c369f0881da9767,0x6ab31e45b509745e01a22866dcaf37e7fb602d587447d39fe8a82348869ae055,0xb8cbc6e0435ba810034bbda0f7ca3ad77000047602d88f0ee9355e2dea0c886db2a5c,0x5a4a8c5fe435ba4e01a3d2a664b7e3514b602d8dd2e3aa2f478542c8871b3273])] Kq (
 Scheck [(s261,68982,[0x334535e4e927305c011de26d444ccf7dcb602dbde607351b376809489d5b7ba0,0x1e942c44a818b8d800d499023ff84e85eb602ded6bdaf87693600108aa1bc457,0x1a5ed18d635a38179602e12ce5dc7ad5aeda3c88a9bfe25,0x2b208714ecd0bdd601a1d2218f707c15d1602e4121f393c226eebcc88c9c45f1,0xa37264b85f65e35201924caeb6aee52dcae02e54f105a6a1eecd7e08511c6347,0x9ec04d4fa7ec148001a1de70e7e460bca2e02e77985495a8fdd676484d5c994b,0x117a743f9fabac498031caf1260f4b22d9000026e02e9dea728a9311d1d5c8549cd473,0x114633249106598b8035ad35c575d6ccb700001ee02ec48e9d3dec755500c84d9d1041,0x7b480433a0f52e8601a8746cd427f69292e02eedd307ef50aa9d59c84f9d5082,0xe8dcca71e13b147c03532e4b67a074e40000016e02f044fe4bee9fd1a5bc8501d730f])] Kq)))
theorem njc5:Covered ⟨9,6,3,1,2,1⟩ 5 1179639 1950000:=
 Snext 1533682 [(s262,86820,[0x710110a0486ad9b68c02902b0c424b2581990cb5693c74c,0x343fd0d9a0c78027d316ffec759d2700d0ff4366831dcb0c001d05002a0f1f2637eba1c91b0aa8d501e9,0x70d92af928c6f7e490029ff6fc3ab16c2f1c04a91d52904]),(s263,88429,[0x52ade40354428f179002c5b762ee0a06366758aef162e32,0x22207420ae47e00b202f8be5814783008881d082b91f4da99002cd47a530cd271e8954aad56c092]),(s264,87405,[0x37fca44f9366ea769002df477c48de6b9aa8f4b2d16ee4f,0x7a33f1793234edb29002e58444d5a8eeabf388add1766f1])] Kq (
 Snext 1718220 [(s265,82784,[0x81478fc2df7069669002f2db1f9607cfe698b8ae797b093,0xad18ae994ce3e0244eed5454bc98a3407de367b54f314a48a202f69c816420818e92c0a1e9802ab]),(s266,76240,[0x83dc3aef3d89352ea20302d000e8fc6028c974a26d811e2,0x16a221db4dee88041a6ca408364e4d681075ea13db9632af400012e2030786736f7e5384c500a2a5864e8,0x7ef37294163e2d20a2030a010d5d4d629cefd0a30d89396,0x34bf71a4c482001544ece92dfb9b0840697ee3498903dbd294030e60f1df082cf78dbca4cd8e302,0x520365b97995401d42b80cadcfb0e140a406cb72f32a5f6e0001e5403139e513a739d498054a6bd94221,0x3e42a667096371fd1403141d3de639d7f0b9f0a83594f68,0x23ddaef78115c00a97f5b2867a70d68047bb5def022b43d414031a1b0d058edc6fef90a7c19bfe7,0x221c6b3d7e29e00814103733071773604438d67afc53ae7e1403208410226e79e214f8a845a37cb])] Kq (
 Snext 1811975 [(s267,76240,[0x2ef3f53fb2367dbf940320b8570fb1d7eb8e04aa05a524f,0x2d1ed3bea12cb96b14032852e607246d8556d4aa79adfce,0x372595be57fb0ee794032e95d72127dbbc2d48a9f9b52ae,0x4c531c8427c7db461403333e31a11c5f278018a89dba606])] Kq (
 Scheck [(s267,76240,[0x309c969dd55a5e40940334c6449c757ef37138aab1bc4d9,0x4c60fccbbd657f98140338784590138bc4b854a8cdc052a,0x37cfd308cf74d7479403398f5b07655f1a7764aa55c1b54,0x33e4f9ab4eafec0a61caa55c740f,0x341070c83aa5f7a6900a685ca36c,0x342c196fb73bd129490a951cc63e,0x346fd20f296c653d670a8cdd1550,0x349ecf3a19a8adc2420a551d4cc1,0x34e3ff068da9096ff88a551d9e81,0x140035013c022d317427d6ca565dc12f])] Kq)))
theorem njZ3:Covered ⟨9,7,2,2,0,0⟩ 2 1179639 1930000:=
 Snext 1457720 [(s268,102965,[0xe143692865b7526ace4f0b9335a5]),(s269,71841,[0x2bfc94cd478002d94449d413de38,0x2c8d466c479c64576d89d414a538,0x2cd419a6e4621f642849d41505e1,0x2d024e1866c97e7dc4c9d41544c7,0x2d0f6fc241ce884eea49d41556a1,0x2d1d8b26f2cb3f228589d41569cc]),(s270,71841,[0xce04853913d98a000291e9cd83d59d79402d5b61611d4f2844a8c98b95c2d2,0x49ee5a1b1eac144001053aa415a6c4c21402db468a0743220a9db498b963e37])] Kq (
 Snext 1703027 [(s270,71841,[0x7cb92429c7fa21e001f110243104b6d61402e13bcd0814d8f5259498b96c1aa,0x2e76ed7d8b84a132ba498b9749f6,0x2ea8ceab9ad78fa1810964978d62,0x1f9e6f08eea674e000ad09feff1942b91402edf2935b36b6298c6c947d7d8fc,0x2ee7510cef158af8f3095ad7e451,0x1c37c1d1ef32e35400b2318e5b783ea09000015402f27025f8892d96ce2893e183cd0,0x2f370e891a269625bf494d1853ff,0x10747b4beebcbca0008a7928f6f5b1b41402f9ac19827c35092fcc94d18deb3,0x24022e0399d790a001aa78bb9b200cb39403000b6334fddf4a29a894d196b98,0x463b8e2fb3ec048005974ab5f27879e0940306a1e11f67df04eaa894699fc72])] Kq (
 Scheck [(s270,71841,[0xd191edb91cac59001312246e81c53625940307c569e429efe491489275a159c,0x650c9ffda9c52be01abf7a9675cc3ae394030d02354586761e02fc9179a88fd,0x3124a1c6a35e8efcdc09101afe28,0x3188c23bcda828629409101b8934,0x31ef1a83aeefebda46890d1c1620,0x323f38b0dde5b74d9648f35c8280,0x3260d58fd8062be9e689109cb2e8,0x32abeac1769d64db6648d31d18fa,0x32b1bb132dbfbda2ce48d91d2134,0xc0032ec442839b2ec715288d91d730f])] Kq))
theorem njl3:Covered ⟨14,6,3,2,2,0⟩ 5 1834994 2230000:=
 Snext 1916077 [(s271,111503,[0xa7e26325b3c31c16030079172fe4b0bb30189705d2a72,0xc8f42919c8638816030149f3c2cf81622bbc9705d3cac])] Kq (
 Snext 2131571 [(s272,100438,[0x5dd6f5a806b02331602f9adcac3656b6b46e0942dd706a,0x650043aa47734e81602fc8158590fc10be830942ddb0f6]),(s273,158838,[0xbd0565558fef7a781611b07021c1d80324af78e435dce90,0x11d14f79958f83bdcc10e435e4c27,0x11f3463a939367d49cace43decf51,0x121497c012e0006736ece43df4f77,0x1231653e5eb813021198e43dfbde1,0x12485a92d76d768cef24e43e015a6,0x1259597a4c7af1a8db7ce43e0567c,0x1265f0de8e97b1251dfce43e08672])] Kq (
 Scheck [(s274,87311,[0x328dad2fa5039add86c8d6210580,0x3310db5284b1111126c8d621c0fb,0xc00334206c3635cd79b8ac8d5e206ef])] Kq))
theorem ni4Z:Covered ⟨11,6,3,1,1,2⟩ 0 1441781 2050000:=
 Snext 1661558 [(s275,77610,[0xced096b633f59573000f5d202e88160e90fce75a8cca9e96f232,0x2d4a2d92e44aa5111202f4c56c758006c7f1fcaec97f62e,0x67e5df37169e1bb00591faeb1888b7c4700051d2030125ea9f699d12cc0caf418d583]),(s276,76240,[0x2eaf6cee21c2254a12030b920d24aafe61367cb0498e27a,0xa1d70496ab60a337000095203123c62af24515dbfacadf195a75])] Kq (
 Snext 1830231 [(s276,76240,[0x4096a1ebdae1939d1203130f8fd3bb5032ac80af3196af8,0x460bd62566fe098b00000ec0317fd7653e930bde4b4abad9c859,0x2c1038ac1bd030b82c031d56a2319dece5c440aa89a2e09,0x2bc43eb7e14b095bb60320f973a8c22764d384a43da6f45,0x2c9660a58ade3bcdb60324de31993f6f847640a43dab869,0x2c84078a55d2001ea00326190e8855bf863438aac9ad02c,0x211fd6a2ac85c0005364a7dc8b567f405854e70721646c9a0000854032adaf90bc0951a6400ab01b2531,0xe05f15ab0bcf94cc04df679537f05acb600012f6032f5c34a3aa3f54cee8a57db7a8d,0x2d2dbad7e0393e33603300b17eaf6cfa60e28aabdb880e,0x1eb5617f862843ac00f5f5fcef422845b1603356c509502966d7de0a921bed56])] Kq (
 Scheck [(s276,76240,[0x2884cdab92ee2b47ae0338513a8d458491c5309fc5c223e,0x16417b0e5523b08396033b5b5d10db1ff1f84ca85dc5d11,0x2b129550965656eb96034138ab92d56c1a0ff4a599ccc4b,0x2b728c6529bc51649603470492140a3974ffcca5c5d38b5,0x572b24c648e9a78600025d6034d2e8a8586b5a71024a5fdda68e,0x2bd884a0a972abd12e0351b4ecaf650398d9d89fe1e023c,0x683a63e29e3794ba02a98d7ff482d8d0fae0357498994549cfd130ca04de6a29,0xfdc5c9091de9f032e03581ecf5ba3f6e06950a415e78f5,0x2f1166cd28a15ccc01b9d6e55c786117998035e7c9366e552712fc4a2b1ef0d2,0x57dd6ecb9d02e840040630faa4ce0973b00000d803631b3a24abadc8c390a23df47cf])] Kq))
theorem njk0:Covered ⟨14,6,2,2,0,0⟩ 4 1834994 2230000:=
 Snext 1962842 [(s277,142348,[0x3420cce1850513f161115eb6cb41179ea35f4e8f5cd1c2,0x5600c87070ef3081611227e9a831a637692ece8f5d032d,0x649b61e5f700ec2161125ab3213c149ec5734e8f1d0fa5]),(s278,132737,[0x214928646f30fad961134c4d6636e112fa074e861d473a,0x2ac8b9dc17dab1000363c2c3fcc28a10961138061f84940b81b554e859d5403]),(s279,82906,[0x1880c7482550d8fd9602f4f9b2d656bed2a5849099d7043,0x1d4db5483141b0721602fa98a001653dd9ff1c9005df359])] Kq (
 Scheck [(s279,82906,[0x2ff599bb7c12cc1d3b49005e61f5,0x3062563761dc78fa2049005f00c4,0x30cbcc7800589ea77749005f9a22,0x31034001bc1ae6c070c8c9dfea69,0x310d9509d2038f0f5c88c7dff9be,0x316493da635e6057a488c7e07a9e,0x31cf89922ecf6779ce88c7e117c3,0x324176550137e0e29c08c7e1be20,0x3248e794622a4a70e408c7e1c8f8,0xc00327386a00661a9f60548c7e206ef])] Kq)
theorem njI9:Covered ⟨12,7,3,2,2,0⟩ 6 1572852 2120000:=
 Snext 1787291 [(s280,85227,[0xfda2c620c765600025fac33e4712da940300cad64b9d9084a17c93b9a5a95,0x1100ab9761f8c249403074e89ccd9b16c2df893b9aeb3e]),(s281,85227,[0x307dd009eb2467d8c548f89afaef,0x30b2876152c51a429848f89b459a])] Kq (
 Snext 1956187 [(s281,85227,[0x30daa30a978124798708f89b7e4e,0x311f7a0420ee121e8788f89bdf6a,0x3152993f45f948df9708f89c275a,0x3196f606b27a26b22d08f89c8753,0x31c3d3d2ac70a32b0388f89cc62b,0x31fa991b3072a5c02588f89d12bb,0x320bebee186d36d06308d1dd2ab6,0x3230c7c7a6cb6898c708cfdd5f07,0x3250d8257db4ff1961c8c0dd8d0f,0x328699d1de6d0481e548c0ddd95a])] Kq (
 Scheck [(s281,85227,[0x32ba04b87991fe0b1a48c0de2212,0x32f971036d0865f3ba48c0de7b92,0x3335511bc745e5a7cfc8c0decfde,0x3377b29892a60300dfc8c11f2d1e,0x33ac41b2a17072e804c8c0df76c0,0x33e6ded57fe27899ea48c15fc8b9,0x33f2381ca11cfb3e6a88961fd820,0x341cd1e5da5a9cad40c88a6014eb,0x344a66e60d07fa7443c88a6055a8,0x1400344d0a83fe9d8a93d7c88a60593f])] Kq))
theorem njZ1:Covered ⟨9,7,2,2,0,0⟩ 0 1179639 1930000:=
 Snext 1547661 [(s282,67343,[0x26f4ab1f5374789e63494713c128,0x279fecadd086ac2379c94714d918,0x27e713ee5c46b9e3b1092e554d5b,0x2832a8d25463a5167b490ed5cb88,0x288c740819366f200090e9374b8e60f514028802ff73443ca429cc90dd64b4d,0x4a80ac671bb163400128fc82b10e76c814028c88f02770b2ef543490dd6c1e7,0x2905818b61b045aeef890dd72580,0x292bee1a52f981cceb49061763d1,0x294f48a0856472f77b8906579d8c])] Kq (
 Snext 1653827 [(s283,72392,[0x2f749a64c32fad144bc96bd7b927,0x3f3dbd48985853c0017df09e806921a09402fbf1ef49b974e00eec958581f39,0x22e9ce4496e52620010911be2dc1fdce94030248f6e9bf4d82cd1895c18a9ef,0x989fd64a296fe8600635ffef7c1644249403090862ec62edf6dba0952d93c42])] Kq (
 Scheck [(s283,72392,[0x2b1bb4c3c44eaae001cea03b848e59641403098d95143a893af82095d5947c3,0x5f7d0cd91cbb7ae006c28885a11c201d940310c4e1c450d49a0008954d9e36c,0xeb220a2b231d4000355033f5ff7cc6a94031805a17fc72efe519095fda7ede,0xe85542ad115df0020265dea01d985a294031ae6f8b46b70537dc491e5abe35,0x3215559cb90f9f46a9491e5b4a45,0x328a5fea27ec49ed1cc91f9be927,0x32f11822e15168d683891c5c7387,0x33675051b821556a7b891cdd12ad,0x33ada4882b1a9ef664091f1d70f3,0x140033af5066b0e8a64dc5891f1d730f])] Kq))
theorem njl4:Covered ⟨15,6,2,2,0,0⟩ 0 1966065 2300000:=
 Snext 2151307 [(s284,110714,[0x11908fe9df182611d958e345ed681,0x11937e62ca34b7427170e345ee217,0x11bc1957f151aff7e978e345f8231,0x11bf5950625dfa52a538e345f8efa,0x11e0d0aa229d418c4ad4e3460125a,0x11f886365842fde6b090e34606f24,0x11fad0b0a6b8779b1b40e34607818,0x12094f0cdb314f427f50e3460b0af,0x12123f23bf894edf1cd4e3460d38a])] Kq (
 Scheck [(s285,73082,[0x330870d3ea2678276c08daa1b85b,0x33c07e405b12ff9b95c8d9a2bdbf,0xc0034007e9b5200ac065f48d763185f])] Kq)
theorem njE3:Covered ⟨11,7,2,2,0,0⟩ 1 1441781 1990000:=
 Snext 1740473 [(s286,71614,[0x2e85edeb48a905859e898997bf42,0x2ea6ccf0964215df04097c97ec9a,0x2ecea3e486214dd35809435825c7,0x19f351568158904000c504c426390dcc1402f2cb4dced6cdbcd40894358a9ed,0x224e947cf453288001662e12f8f147571402f96138619fe3c47314944593d1d,0x5f764bf2e9f93ba0066800efa2fc938a9403004f3fa3fba086bec893b19d703,0x9951b9736010ae00130e14644fe41eed9403054046296c26bd019c91f1a44b2,0x5fb2466ad94531201bfbe9d31ae409bc9403089364bd7f0613a80890b5a8eb8])] Kq (
 Scheck [(s286,71614,[0x30ddb26933705d1e5589085b04df,0x314143a80c42b93829c907db9024,0x31adc28426d2d190c7c9085c2743,0x31ed4e2d49a80224e688e99c7cf5,0x32117621a58271884009011cb113,0x3247025fd7381e885ec8c99cf978,0x325bd552d81f2d8a5ac8dedd17b6,0x32b16a5827ec96303888d4dd902a,0x32f812a7e500f2ea7b08c9ddf27d,0xc0033448da1e65ecd1f1ac8c9de5d6f])] Kq)
theorem njU9:Covered ⟨17,7,3,2,1,0⟩ 3 2228207 2480000:=
 Scheck [(s287,77765,[0x1e34b54ee53a862e1a037bf749a2d88a8d4310868e29cd3,0x3b5681505869a02100007da0380c1ab06ed7bb94e2486be3024e,0x1de2e8e88dbe169d1a0384905205e0dd89617486ce354cd,0x2359d6a39a793d4001021e555bb77b989c038b38dd81bbbf4a0dfc86ce3e50b,0x28183e82683e5d01c039304a805dd8826f21886ce48d18,0x183692ad2da92d4001c46b816f1a8a169c039b2363f92654e4e8f0871a53acd,0x7aa9668912b012c1c03a0e1945d4173778320867a5b5c8,0xfef1515e73e0719000015c03a278c037ee3c620af4867a5d77f])] Kq
theorem njR9:Covered ⟨16,7,2,2,0,0⟩ 5 2097136 2380000:=
 Scheck [(s288,158655,[0x14bfee5a5b30ba8ff9a4dcea0cfe9,0x14f9cb0895f5c6729b18dcea19726,0x15287a74d674efaf4488dcea23722,0x154e7fc0461c56cedd00dcea2b8ec,0x15652fa15491ffac9710dcea30628,0x15757a3cd35b9ed5b600dcea33d85]),(s289,81305,[0x3b3cbbf4e3a6859b05488f23eef5,0x14003b89f05a0da4fa65b8088f2450df])] Kq
theorem njp2:Covered ⟨17,6,2,2,0,0⟩ 1 2228207 2390000:=
 Scheck [(s290,72348,[0x334663f3d756d3280b88cf62f489,0x334fcb6257d34dae2608cf63020b,0x33d6543b9ce17a631648a263c79e,0x33ea1230855b7f22b1c8a4e3e4a3,0xc003450291c10455a266e88a4e477ef])] Kq
theorem ni7K:Covered ⟨16,6,2,1,0,0⟩ 3 2097136 2340000:=
 Scheck [(s291,95127,[0x4a54332f7a438ab99d0ae22299f2,0x4a82e1887db01640344ae222c091,0x14004bab3af6db2090577a0ae223b49f])] Kq
end Aster71.Step14
end
section
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Swell
open Finset
variable{a b c d e i l q u w x:ℕ}{xs:List Node}
/-- A nonzero mixed derivative assures multiplicity two for the linear case. -/
def NarrowOffer(b u a w l e q t r:ℕ):=
 (∃(k:ℕ)(y:ℚ),q*t<12*(k+1)∧y<r+1∧Offer b u a w l e k y) ∨
 (∃(k:ℕ)(y:ℚ),q*t<12*(k+1)∧y<r+1∧OfferF b u a w l e k y)
theorem narrow_mix{t:ℕ}(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:chainMix b u a w l e i x xs=true):
  NarrowOffer b u a w l e q t (bdr 5 q i x xs t):=by
 have hm:q*t/12≤u*w/(6*radius u):=by
  have hmul:=Nat.mul_le_mul hq ht
  unfold radius
  split<;>omega
 obtain⟨s,z,hs,hz,hh⟩:=march_mix he hm h
 have hx:q*t<12*(s+1):=by omega
 exact hh.imp (fun h=>⟨s,z,hx,hz,h⟩) (fun h=>⟨s,z,hx,hz,h⟩)
/-- Use the measured width and multiplicity two when bounding sample costs. -/
structure NarrowFour(b u a w l e c:ℕ):Prop extends Basics b u a w l e where
 supply:∀q,5≤q→ q≤u→ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),Banner.increment a w b u q t*r t)≤c ∧
   ∀t≤w,NarrowOffer b u a w l e q t (r t)
def narrowFourCheck(a w b u q i x c:ℕ)(xs:List Node):=
 match (ordinaryPlan a w b u q).quickList (paidRows a w b u q) w 5 q 0 i x xs with
 | none=>false
 | some v=>decide (v≤c)
theorem narrowFourCard (hp : pageMix b u a w l e i x xs=true)
    (hb : b ≤ a) (hu : u ≤ w) (hd : u ≤ 3*b)
    (hc : ∀ q, 5 ≤ q → q ≤ u → narrowFourCheck a w b u q i x c xs=true) :
    NarrowFour b u a w l e c := by
  obtain ⟨ha,hc'⟩ := page_basic hp
  refine ⟨ha,fun q hq hk => ⟨bdr 5 q i x xs,?_,fun t ht =>
    narrow_mix ha.positive hk ht hc'⟩⟩
  have he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b := by
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
    · exact ⟨0,q/3,by omega⟩
    · exact ⟨2,q/3-1,by omega⟩
    exact ⟨1,q/3,by omega⟩
  have hh := hc q hq hk
  unfold narrowFourCheck at hh
  split at hh
  · contradiction
  rename_i v hv
  rw [decide_eq_true_eq] at hh
  rw [range_eq_Ico]
  exact (RowPlan.quickList_sound (ordinaryPlan_sound ha.large ha.residual hb hu hk he) (paidRows_clear ha.large ha.residual hb hu hk he)
    (Nat.zero_le _) (by omega : 0<q) hv).trans hh
def LinearBand(b u j:ℕ):=
 ∃a w l d c,NarrowFour b u a w l d c ∧
  Bevel.Coverage b u a w w w u u l d c (131071*b) j 0 u
end Aster71.Swell
section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem selectRegularFour(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (h₇:u₁=6∨u₁=7)(htop:Clipped.endWeight H≤1)(hmix:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*2*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((cash b u₁:ℚ)+18)<shared l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hmix
 have hv':=hu
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
theorem selectFacetFour(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (h₇:u₁=6∨u₁=7)(htop:Clipped.endWeight H≤1)(hmix:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*2*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((cash b u₁:ℚ)+18)<sharpened l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hmix
 have hv':=hu
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
theorem rejectNarrowFour(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (h₇:u₁=6∨u₁=7)(htop:Clipped.endWeight H≤1)(hmix:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Basics b u₁ a w l e)
  (hs:NarrowOffer b u₁ a w l e (Banner.width H) n r)
  (hd:d≤923)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47215*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (selectRegularFour hh g hn page.floor hp hr h₇ htop hmix hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectFacetFour hh g hn page.floor hp hr h₇ htop hmix hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end Aster71.Swell
end
end
section SeventhHalt
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
theorem Trace.haltFlexibleNarrowFour(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H≤12)
  (h₇:Raw.index H=6∨Raw.index H=7)
  (htop:Clipped.endWeight (toE H)≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (h1007:D.natDegree≤923)
  (hp:LinearBand H.totalDegree (Raw.index H) j)
  (hj:altitude (131071+D.natDegree) H<j):False:=by
 let d:=131071+D.natDegree
 have⟨hlo,hhi⟩:=slope_range H
 have hm:=altitude_degree d hh.prime.ne_zero
 obtain⟨a,w,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hfund D.natDegree (altitude d H) (topSlope H-H.totalDegree) h1007 hm
   ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm) hj (Nat.zero_le _) (by omega)
 rw[Nat.add_sub_of_le hlo] at hS hS'
 have hq:=(Banner.width_bound (toE H)).trans hh.full.index.le
 obtain⟨r,hr,hs⟩:=p.supply _ (Plane.mixed_width hmix) hq
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.interpolateFull hh.toAtom τ.positive
  (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
 obtain⟨table⟩:=g.table
 exact rejectNarrowFour hh.full table hh.large hh.band (hh.toAtom.short g.seed) h₇ htop hmix hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) (h1007.trans Dp) he
  (fun z hz i j h₁ h₂=>τ.further hh hu hμ hφ hallow hy hz h₁ h₂)
end Aster71.Swell
end
end SeventhHalt
end
section
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def nr4o:List Node:=unpackNodes 1 0 10 19 64 1 9359800 0x7591a913a8c448ab9e9ce78bc8caef364a912de0a3a05bfec74e3b3722f0e04914b1748e565cddd1dd60322c19a456d5ed49d3afbee44d4fc122002ea00348ccc8b9cd8e445168273bcd2d5771bf848b37a69d026bd43a5eb4e912e1e748a4831c738ea18e8d615d91190bf2b882ea0e89e36722caf17910e6cb1d070800e836868739a9cb3a0ce8d9d063964e73054a74174d13a0b28c9ce56050e829238741387539c95109d04683ce821110738f8f23a073ed1d035638e71899a740b2ce3a04ff19ce2386ce80ace8740000039c00001d000000e80000073800003a0d1171d066688e6 (unpackNodes 115 97710 11 21 42 20941 21438967 0x91738d0291566d01915635019155e50191559501915545019154e50191548d019170f5029153b501915335019152b50191522d0191518d019150dd0191502d018f18ad028da4c5018d6955018d2845018ce0cd018c9215018c3b15018bdaad018b6f6d018b135d028a71850189da950189300501886e6d018791750186941d013d031a483091d1d300000000246a51603019d1d317d7f8e90bf828762f9159d32f2c01d2 ([]))
private theorem ngE3:NarrowFour 17 6 153000 69806 681254 1879 7051869476622553865134:=by
 have hp:pageMix 17 6 153000 69806 681254 1879 0 9359349 nr4o=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nj8R:Coverage 17 6 153000 69806 69806 69806 6 6 681254 1879 7051869476622553865134 2228207 2390000 0 6:=
 agreeS (xs:=[⟨148764,2654,2389999,17805986870759833161,0⟩]) Kq
theorem no0n:LinearBand 17 6 2390000:=
 ⟨_,_,_,_,_,ngE3,nj8R⟩
private def nr4x:List Node:=unpackNodes 1 0 10 19 64 1 11055974 0x6938689d4d789b6fa7c54bcea8513d1ce26e0a3da0dd94b1e27c7f7b1393c671b6777db738565a27735cca52635a372f2a044f71f262600552005adb789ec77344e8b814db67faea5d4a6c89e0f73370416286e9f77913cd02889c76f28d8ece95ba8df7513a8dce524d6649bb00802277885f1317115370b3519b856fd4dc2a2166e1447336c9d499b84bbe0dc2464a6e115da36c85701b83f98cdc1e1426d8011100071e49b635f04dc194ee6e0bcfd37057ac1b828354db1273e6e085803703b9f9b81a1b0db09c6e6e0000037000001b800000db000006e00000370c5729b860e30da (unpackNodes 110 89709 11 21 42 19870 21368547 0x8a4bbcbf8a4b3cbf8a4abcbf8a2d5cbe8a49a4bf8a48fcbf8a485cbf8a2accbe8a46dcbf8a4604bf8a2854be8a442cbf89a4ecbf860974bf85b104be858b7cbf854454bf84db34be84a2a4bf844664bf83e15cbf8356d4be82f814bf8270ecbf81bffcbe8134bcbf807aecbf7faaf4bf7ea6acbe7db9acbf7c8ef4bf7b3b14bf3788ba282c2da1ba0000000020ede14c2b9051ba159418dd0ab2d86f2adf11ba2a7e09ba ([]))
private theorem ngF2:NarrowFour 9 7 153000 56774 951963 1979 4389312167161663074906:=by
 have hp:pageMix 9 7 153000 56774 951963 1979 0 11055523 nr4x=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nj82:Coverage 9 7 153000 56774 56774 56774 7 7 951963 1979 4389312167161663074906 1179639 1762938 0 7:=
 agreeS (xs:=ticketRows 152991 1979 64 0 0 10 0x9733fee4367e52e21c46b99e65a553cd5a0dc3098919a9df695f0ce9e44fa97032466955d2552ff2e947c85104911a0cf1940626d090743f3624465efb24a23b0ee33c74cf88e18d29290f8fa561c692fc42326079de3ea8cf4689d1c488ae9788b98d436e8244bd8b212b459e14a2c5bce6d9547adecce957b45) Kq
private theorem nj83:Coverage 9 7 153000 56774 56774 56774 7 7 951963 1979 4389312167161663074906 1762938 1930000 0 7:=
 agreeS (xs:=ticketRows 152991 1979 64 0 0 9 0x273be25ac4c195084761d730f9c4af383122256661d874aa366e97471704fba4e8749ce20a9b01a8ecd782326e1d27266226978dab7bdea3988739c510599bb180a9d06c3c01ce70220e646134d5ebb6c690729bc00098768a3e111516de1ca6dddfa5f519cf440b62aa8711b2efb) Kq
theorem no0w:LinearBand 9 7 1930000:=
 ⟨_,_,_,_,_,ngF2,(nj82.join nj83)⟩
private def nr4p:List Node:=unpackNodes 111 0 9 19 64 1 9803319 0xdcaf7badbb59bbda3cfbb56a026e8209aded6fa3bbaa39b4b2af1601d2d8fbad124fbb29a3c00a54294ccc7bbbb794e8dd509266fc711bbbc3af3bac0c39bbbd389bb4a6e46e6ef50deb53ddbb8db714c2309a00ab96bbaa6a5bbb20b8600803e34c9ad1fbb59a2cdd3a8e06f8d0b9bb85209ba332a26f31ce06f303126e2efa86f2d4e06e2c00e6f2a44e6e28e106f2715a6e259b66f23c126e2230a6f204866e1ea246f1cad26e1af226f190d26f170706e152f06f131fc6e113686f0f1fc6e094486f000006e000006f000006e000006f000006e31b166f30b546d (unpackNodes 110 91978 11 21 40 21045 21718018 0x8a986cc48a7b44c38a7aecc38a7a8cc38a9704c48a79bcc38a7944c38a78ccc38a951cc48a77b4c38a7714c38a766cc38a928cc48a74ecc38a0014c386b8ecc3869c34c486424cc385feccc385b4e4c3857facc4850a8cc384a814c3843b14c383c1fcc383567cc482a404c381fa7cc3813b5cc3807dacc47f6c64c37e52c4c33922ea2b2d7791bc0000000021fd314e2cf359bc164dd0de0b22a870 ([]))
private theorem ngE4:NarrowFour 10 7 153000 56968 921777 1871 4278032846168008295580:=by
 have hp:pageMix 10 7 153000 56968 921777 1871 0 9802868 nr4p=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nj8S:Coverage 10 7 153000 56968 56968 56968 7 7 921777 1871 4278032846168008295580 1310710 1838125 0 7:=
 agreeS (xs:=ticketRows 152990 1871 64 0 0 10 0x9ace1319d00f42b72b27030b2681d81708fc5a030aa9bb4c59942951a5db0d7052aa6d757a60e1ecc269cf40a4ca1ae3aa96c6b42d52627b0f326690b5a56ed030215d13b60c899cdc3947906c6f5418d4b31e64ff6e4c8e558cd4361df0c698a87c91f01538b4b988cf3a260730a3886451ee886f2a8f8966c5a) Kq
private theorem nj8T:Coverage 10 7 153000 56968 56968 56968 7 7 921777 1871 4278032846168008295580 1838125 1950000 0 7:=
 agreeS (xs:=ticketRows 152990 1871 64 0 0 5 0x27ad3cd8124826878af1dc12f9dec4f6e7a4397ae2bc75a72274896aa13e3ecadcad9d12619c5b82436b96e0d82b672ebea6e4f596c05969dccac9c6393) Kq
theorem no0o:LinearBand 10 7 1950000:=
 ⟨_,_,_,_,_,ngE4,(nj8S.join nj8T)⟩
private def nr4q:List Node:=unpackNodes 113 0 9 19 64 1 11007590 0xdcea3c5db527c5da021c65665471816a4e3d5e0bc5a9b21542a1da00d1f85c6cf3b9c52913400a39fb54c9fbbc577f22e34f79672c3f07c5c0953c5bd4ebc6b9189c548c2e716c2bae3b0753c589c8154222ae01a67a3c5a0ef3c51f6e6007b8ef5494e0dc655c68e23805a728685dc57ec5dc5308e6722efea712dd14722c348712af3a722949e7127f5e72263fa7124d84722316271219be721fce6711e41e721c6a0711acbc7218eac71173ba7215528711393e7211a42710fd72720de247109a02720000071000007200000710000072000007132b527231c2a70 (unpackNodes 113 92760 11 21 40 21517 22659550 0x8dda74df8dbd04de8dbc5cde8dbba4de8dbae4de8dba14de8db934de8db84cde8db74cde8db634de8db50cde8db3ccde8db264de8db0f4de8daf4cde8dad8cde8dab9cde8da97cde8da71cde8cfcbcde878a34de871e3cde86a73cde8623b4de8591d4de850aacdf843a34de836f34de828accde8188ecde806464de7f172cde3949a2362daaa9c60000000021f311542cf631c5165470e30b13a072 ([]))
private theorem ngE5:NarrowFour 11 7 153000 58245 925562 1665 4879979471512762478199:=by
 have hp:pageMix 11 7 153000 58245 925562 1665 0 11007140 nr4q=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nj8U:Coverage 11 7 153000 58245 58245 58245 7 7 925562 1665 4879979471512762478199 1441781 1990000 0 7:=
 agreeS (xs:=ticketRows 152989 1665 64 0 0 10 0xa7451688db6e299a4207975be988f99a81f7f3f25081de457a5082ea044833ed249e75acfe8e6b523e98cbdb31269cd548a2807c76c69e649d49671829685730b519399d26d249be776a026ee97d59444da48e6d98ca7cc32193004fa445451afae29d5ed57d69814ee251068ef026a20cd399a43cfb15f990693) Kq
theorem no0p:LinearBand 11 7 1990000:=
 ⟨_,_,_,_,_,ngE5,nj8U⟩
private def nr4r:List Node:=unpackNodes 115 0 9 19 64 1 11531075 0xde299cbdcdcfccdaafdcb571947381ae0e5d71dbccaa295582a68200d29cfcccfc3dcb2950000a427f59ca457cb77c76e54f74273c450fccc07bdcbbd11dccb8ba7cb48d48736be8ce6afcfdcb890cf5821d2600a5dd3cc9fe7dcb1f524007ac9f59935d5cb5547ae6376bc73851a1cb7d4bbcb2fe92732e8d6732d2a2732bbee732a1e07228d36732751a7325c8273240fe7222a127321020731f5c0731d8f2721bfdc731a44073188467316bf07314dd8721325c731150c730f772730d8b6720a30473000007300000730000072000007300000733355c733266071 (unpackNodes 115 93741 11 21 40 21828 23163368 0x8fdf1cf08fde74f08fc0ecef8fdd04f08fdc3cf08fbe8cef8fda74f08fd97cf08fbb9cef8fd74cf08fd60cf08fb7ecef8fd34cf08fb4ecef8fd004f08fce24f08faf4cef8fc9dcf08b123cf0897d4cef892f6cf088bb6cf0882044ef87ae8cf086f6ecef86643cf085a21cf084ae2cef83d4d4f082c164f0816f3cef802694f039b9223e2df4e9cc00000000221a41582d5071cc165890e50b138073 ([]))
private theorem ngE6:NarrowFour 12 7 153000 59085 925158 1781 5289465946367677660107:=by
 have hp:pageMix 12 7 153000 59085 925158 1781 0 11530624 nr4r=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nj8V:Coverage 12 7 153000 59085 59085 59085 7 7 925158 1781 5289465946367677660107 1572852 2085000 0 7:=
 agreeS (xs:=ticketRows 152988 1781 64 0 0 10 0xafc16f4a4f15261a3747f421eb9a0a5e5d0f24014db9f47cfad1286438ac7544436e7afc5eaef09e11cf7b294cd81e365faa3bbe31289689fa360766b82a55993f6f1e28708f91d3d94a6e38ef7f6a235413dc71132295be4d41aed5c170f71baf81a40954cf77e55cf94626c68ea81581264ef0faff51899a2b9) Kq
private theorem nj8W:Coverage 12 7 153000 59085 59085 59085 7 7 925158 1781 5289465946367677660107 2085000 2120000 0 7:=
 agreeS (xs:=[⟨139507,2223,2119999,12761715471784583657,0⟩]) Kq
theorem no0q:LinearBand 12 7 2120000:=
 ⟨_,_,_,_,_,ngE6,(nj8V.join nj8W)⟩
private def nr4s:List Node:=unpackNodes 1 0 10 19 64 1 11852593 0x6f90c91b7520c8cafc98e8836b6aeec9b691ab0143a255e9474d495d2369042918a5e18e74baa5d2cc629233c6f657141919d38bd6e46c202722802a4002fa0548d74cba4648f7e73b683a57ac522c8d142fdd12224e3a536b191a843ec8c3ea58737b916e94a27991955d1ab86faf0e985d6f233edbf914c0e21d25d4a0e82d3f87415e923a0a9769d051c30e8278847492e8a3a090fc9d0454c0e82105a740faf63a077439d237f68e81a414740c4093a05aed9d029e0ce8133447488a4c3a03dc09d01b25ce80a71c74000003a000001d200000e80000074000003a0cff01d066894e7 (unpackNodes 116 94285 11 21 41 21569 23117053 0x92294504920bad03920add039209fd0392090d0392081503920705039205dd039221750492034d039201e5039200550391fea50391fcd50391fad50391f8a50392131d0491f3a50391f0c5039118ad038b1be5038aa395038a1f1503898cb50388ea850388513504876d1503868c0d03858f450384724503832f8d0381c095033a9252482e8669d30000000022b1a15f2ddcb1d316c2c0ea0b3ae8752d1da9d3 ([]))
private theorem ngE7:NarrowFour 13 7 153000 59963 922174 1721 5688106912375299894823:=by
 have hp:pageMix 13 7 153000 59963 922174 1721 0 11852142 nr4s=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nj8X:Coverage 13 7 153000 59963 59963 59963 7 7 922174 1721 5688106912375299894823 1703923 2160000 0 7:=
 agreeS (xs:=ticketRows 152987 1721 64 0 0 9 0x2dff17c486de252c8e5a0f57fb6e358e768833de239682207ed7399f3b8a995ee906201abfb3534601fcdad6ef4107ca406c70132e772095379041e8d9ab03caf3e0c83d8c349277c8ceb92b7fb18f9bd61d249d352cac594d06162210cd48871e092a5ab4ad09dbdbe59329b537b) Kq
theorem no0r:LinearBand 13 7 2160000:=
 ⟨_,_,_,_,_,ngE7,nj8X⟩
private def nr4t:List Node:=unpackNodes 1 0 10 19 64 1 13029851 0x6fd0095376464a8aeb88ec83a80b36c882952ad3a3b655dc077d3f812a6895e950a3fd0eb49b39ddcb0552a3be685913f571df8768253bfde9298028d002f0594a96ed265347f5e76b58d159ab73dca70ea75dc217e43bd198d95273d24a63d2f87678480eec811e9514b41ac86bf28ee817db2a3cad194cb9639dc59f6cee2b694769516f3b8a2f19dc4e364ed25c7877122153b88a4d1da42500ee1f6fe768efae3b8714c1dc351eced18ff8770ba6b3b856001da27b94ee121cc77082433b43a4e1dc19780ed0afcc77008603b800001da00000ee0000077000003b4d4f79dc68a74ec (unpackNodes 118 94263 11 21 42 21479 23665499 0x95c18d2295c09d2295bfa52295bea52295bd7d2295bc552295bb0d2295b9ad2295b8352295b69d2295b4e52295b30d2295b10d2295aed52295ac752295a9d52295a6fd2292b375228e9675228e224d228da32d228d17ad228c7e35228bd4f5228b19a5228a49dd228962852288602d22873e9d2285f8f5228489552282e8b5223b1eda572eec71df00000000230dd1692e1491de16cb88ef0b78107a2d5709df2cb1f9dd ([]))
private theorem ngE8:NarrowFour 14 7 153000 61371 988884 1896 6467172422946350713710:=by
 have hp:pageMix 14 7 153000 61371 988884 1896 0 13029401 nr4t=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nj8Y:Coverage 14 7 153000 61371 61371 61371 7 7 988884 1896 6467172422946350713710 1834994 2280000 0 7:=
 agreeS (xs:=ticketRows 152986 1896 64 0 0 6 0xc5ea2fbc132b37eb2928b28ff0cf6a3a408bd9a10a4a1d427c0a7b5a41d2ec3f330683783ef510b67c8cfb05c8c19fa8aabaf4d651436c22d72f67b53e6dd72c6c66b2e56d4da9d83b2) Kq
theorem no0s:LinearBand 14 7 2280000:=
 ⟨_,_,_,_,_,ngE8,nj8Y⟩
private def nr4u:List Node:=unpackNodes 1 0 10 19 64 1 12834351 0x2cd813c21b30ad7bbac25bb0054f195e061e364bacb9acd725c2a2f83bd4a4f7933ff44b6f6cf56a5193278e4b2b97314fb4b600a5800c17af2e5e66e96d29701e2dc31d6ab379f2e45be47888ab40f350fd65ca23112d8fde01e1f1363c72a68e5c55d62b49c0f03ca19174b8fbe7a5b3018478975943c4b5161e257a28f12a55e78945483c000a98004e940f125b9c78921143c489851e041c4cf11f380788ec393c46f431e234288f11852a788b45c3c452aa9e0002a00012ef278888473c03d0c9e21acccf10b86678801353c400001e200000f10000078800003c4d7b99e269fe8ef (unpackNodes 121 97357 11 21 43 21167 23318404 0x97a3a53397a2d5339785253297a0fd3397832d32979eed339780f532979c8533977e5d329799c533977b5d3297967d339777dd329792ad339773b532978e2533976ebd3294498d3390a43d32904fe5338fb9d5328f4ebd338e9f55328e1715338d4715328c9915338bb925338aa4453289a60533884fc53287048d33855565323c1cfa5d2fbf29e4000000002382216b2f0489e4172bd0f10b90a07a2e1a81e32dc0b9e42d4729e4 ([]))
private theorem ngE9:NarrowFour 15 7 153000 62208 947067 1921 6787627550814912342042:=by
 have hp:pageMix 15 7 153000 62208 947067 1921 0 12833901 nr4u=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nj8Z:Coverage 15 7 153000 62208 62208 62208 7 7 947067 1921 6787627550814912342042 1966065 2320000 0 7:=
 agreeS (xs:=ticketRows 152985 1921 64 0 0 3 0x334f453d8110442d49f23667fc978d278ff9a57d527c8869df1b2e5375a4104c44bea12296) Kq
theorem no0t:LinearBand 15 7 2320000:=
 ⟨_,_,_,_,_,ngE9,nj8Z⟩
private def nr4v:List Node:=unpackNodes 1 0 10 19 64 1 13070974 0x2e12b3da2b642ebc89a26bb4deaf796a961f37e35cd9b8c3e6b2b5f23d572e97c758bccd6fdc5d73543887c67b929b32b8c4d400a6400c75cd36614b09ad32149eee338974b90833647cdb7b88ec80f95b92e6ca753b35905841ee01433e133f9a6c5877eb91ceb33e22a994d9042f66b31ccc7c1814c3dcbaca9ee5a68cf72bdae7c14fa93d800ab00051170f726efe7b92b993e08e889ee43e38f7203b07b8f4e23e072e19ee35de0f7191fe7b8ba593dc55c61ee002a8001390e7b88d6e3dc3f199ee1bd10f80bb6e7b800003dc00001ee00000f8000007b800003dcdd149ee6d148f6 (unpackNodes 1 779 11 21 44 21720 23873595 0xa7b355d1a7958dd0a7b16dd1a79385d0a7af35d1a7912dd0a7acb5d1a78e75d0a7a9cdd1a78b5dd0a7a66dd1a787b5d0a7a27dd1a7836dd0a79dcdd1a77e55d0a7983dd1a77835d0a79185d1a60e75d09fcff5d19f2c45d09eb195d19df0d5d09d5495d19c6dfdd09ba5fdd19a8d9dd0998b75d1983095d096e02dd1952ae5d04a037ae93d39126c0c02107a30c289f13c62726b23e77972181440f93b8dda6b3b19ba6b000000003ab66a6c ([]))
private theorem ngF0:NarrowFour 16 7 153000 63836 836970 1841 7482757431695075313745:=by
 have hp:pageMix 16 7 153000 63836 836970 1841 0 13070523 nr4v=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nj80:Coverage 16 7 153000 63836 63836 63836 7 7 836970 1841 7482757431695075313745 2097136 2380000 0 7:=
 agreeS (xs:=ticketRows 152984 1841 64 0 0 2 0xdb43c160d6168ef737291437f60c7cbbdd995c624dca356df) Kq
theorem no0u:LinearBand 16 7 2380000:=
 ⟨_,_,_,_,_,ngF0,nj80⟩
private def nr4w:List Node:=unpackNodes 1 0 10 19 64 1 13994827 0x2e3d53ee2aeaaf7ca28a78b4dccfc169ab1fb7e704f1b9372782b3143e56f097eb5810cf0fcd717a53f947ee71b09df2873cee00a2000c60cf3c608aa9dd2e809f6e19997cb6da73bc72fd7e48c988fd5716678a4f053b900bf1f5f9823f52eaca7856cd2bc9c62c3f61f60cf0fe87a7730b287e9788c3f0b66d9f8583d0fc2a9ac7e1473c3ec00a30004efe8fc25e7c7e1224e3f08a969f841f6cfc1f2c67d800f600076551f837b38fc1a18e7e0c2993f05a211f829720fc12e547e0886c3f03cc91f81aa68fc0b7167e00cb83f000001f800000fc000007e000003f0e14d9f86f384fb (unpackNodes 1 767 11 21 44 22141 24705546 0xaaebc5eeaacd7dedaae8c5eeaaca4dedaac885edaae36deeaac48dedaac265edaadcddeeaabd7dedaabac5edaad49deeaab49dedaab11dedaaca1deeaaa92dedaaa49dedaabc75eeaa9a2dedaa941dedaaaa2deeaa85f5edaa7da5edaa9115eea06d3ded9e693ded9d896dee9c5755ed9b1e3ded99d825ee983105ed966f45ed4a893af73da8ba780c27007d310591fa3cc1fa772430a97a1821f0fd3bf3ca783b45fa76000000003af0a278 ([]))
private theorem ngF1:NarrowFour 17 7 153000 65072 831650 1645 8317157158399556551891:=by
 have hp:pageMix 17 7 153000 65072 831650 1645 0 13994377 nr4w=true:=by decide+kernel
 refine narrowFourCard hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem nj81:Coverage 17 7 153000 65072 65072 65072 7 7 831650 1645 8317157158399556551891 2228207 2480000 0 7:=
 agreeS (xs:=[⟨145086,2300,2479999,16799776244435652671,0⟩]) Kq
theorem no0v:LinearBand 17 7 2480000:=
 ⟨_,_,_,_,_,ngF1,nj81⟩
end Aster71.Bevel
end
end
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
theorem Trace.haltSlope{v:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hp:FlexibleCoverage H.totalDegree (Raw.index H) (131071*H.totalDegree) j v v)
  (hv:topSlope H-H.totalDegree=v)
  (ht:altitude (131071+D.natDegree) H<j):False:=by
 let d:=131071+D.natDegree
 have⟨hlo,hhi⟩:=slope_range H
 have hm:=altitude_degree d hh.prime.ne_zero
 obtain⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) τ.short hm
   ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm) ht hv.ge hv.le
 rw[Nat.add_sub_of_le hlo] at hS hS'
 have hq:=(Banner.width_bound (toE H)).trans hh.full.index.le
 obtain⟨r,hr,hs⟩:=p.supply _ (full_width hh hu) hq
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.interpolateFull hh.toAtom τ.positive
  (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
 obtain⟨table⟩:=g.table
 exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.short he
  (fun z hz i j h₁ h₂=>τ.further hh hu hμ hφ hallow hy hz h₁ h₂)
end Aster71.Swell
end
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
def excludedSlope(_b _u _g:ℕ):Prop:=False
theorem slope_bound{f:Family}{D:Polynomial baseK}{S:Banner.Axis baseK}
  {R H:Form baseK}(τ:Swell.Trace embedK f D S)(g:Inlet embedK f R extK)
  (hh:PrimeCase f (sitesK f) R H)(hi:Inside H D.natDegree):
  ¬ excludedSlope H.totalDegree (Raw.index H) (topSlope H-H.totalDegree):=by
 exact fun he=>he
def newFloor(b u:ℕ):ℕ:=widthFloor b u
theorem width_union{b u h:ℕ}(_hp:Pending b u h):
  newFloor b u=widthFloor b u∨RegionPlan b u (newFloor b u) (131071*b) (altEnd b u):=
 .inl rfl
def linearCase(b u:ℕ):Prop:=
 (u=6∧b=17)∨(u=7∧9≤b∧b≤17)
theorem linear_plan{b u:ℕ}(h:linearCase b u):
  LinearBand b u (altEnd b u):=by
 rcases h with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩
 · exact no0n
 interval_cases b
 · exact no0w
 · exact no0o
 · exact no0p
 · exact no0q
 · exact no0r
 · exact no0s
 · exact no0t
 · exact no0u
 · exact no0v
open MvPolynomial in
def linearMixed(H:Form baseK):Prop:=
 let P:=MvPolynomial.map (algebraMap (Polynomial baseK) extK) H
 Clipped.endWeight P≤1∧pderiv 2 (pderiv 3 P)≠0
/-- Restrict the unresolved case by the certified slopes and widths.
When the multiplicity estimate applies, rule out linear mixed forms too. -/
def Restricted(H:Form baseK)(h:ℕ):Prop:=
 Inside H h ∧
 ¬ excludedSlope H.totalDegree (Raw.index H) (topSlope H-H.totalDegree) ∧
 newFloor H.totalDegree (Raw.index H)< measuredWidth H ∧
 (linearCase H.totalDegree (Raw.index H)→ ¬ linearMixed H)
def Residual:Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:Banner.Axis baseK} {R H:Form baseK},
  Swell.Trace embedK f D S→Inlet embedK f R extK→ PrimeCase f (sitesK f) R H →
   Restricted H D.natDegree→False
theorem restricted_of_trace{f:Family}{D:Polynomial baseK}{S:Banner.Axis baseK}
  {R H:Form baseK}(τ:Swell.Trace embedK f D S)(g:Inlet embedK f R extK)
  (hh:PrimeCase f (sitesK f) R H):Restricted H D.natDegree:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 have hu:=(Swell.bounds hh.band).2.2.2.1
 have hi:=inside_of_trace τ g hh
 refine⟨hi,slope_bound τ g hh hi,?_,?_⟩
 · rcases width_union hi.1 with he | hp
   · rw[he]
     exact hi.2.2.2
   by_contra! hw
   have hm:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
   exact τ.haltRegion g hh hu hp hw ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm)
    hi.2.2.1
 · intro hc hm
   have h₇:Raw.index H=6∨Raw.index H=7:=hc.imp And.left And.left
   exact τ.haltFlexibleNarrowFour g hh hu h₇ hm.1 hm.2 τ.short (linear_plan hc) hi.2.2.1
theorem interior_of_residual(done:Residual):Interior:=by
 intro f D S R H τ g hh _
 exact done τ g hh (restricted_of_trace τ g hh)
end Peak7114Low
end
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Peak7114Low
open Aster71.Step14 Aster71.Swell
def naf2(b u r t:ℕ):=
 ∀g,g≤u→ ¬excludedSlope b u g→Ready14 b u r t g (altStart b u) (altEnd b u)
def na6x(b u:ℕ):=
 ∀g,g≤u→ ¬excludedSlope b u g→ PlainReady14 b u g (altStart b u) (altEnd b u)
theorem nz4s:naf2 2 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni7V
 · exact .fixed ni7W
 · exact .fixed ni7X
 · exact .fixed ni7Y
 · exact .fixed ni7Z
 · exact .fixed ni70
 · exact .fixed ni71
theorem nz4X:naf2 2 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njq5
 · exact .fixed njq6
 · exact .fixed njq7
 · exact .fixed njq8
 · exact .fixed njq9
 · exact .fixed njr0
 · exact .fixed njr1
theorem nz4t:naf2 3 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni72
 · exact .fixed ni73
 · exact .fixed ni74
 · exact .fixed ni75
 · exact .fixed ni76
 · exact .fixed ni77
 · exact .fixed ni78
theorem nz4Y:naf2 3 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njr2
 · exact .fixed njr3
 · exact .fixed njr4
 · exact .fixed njr5
 · exact .fixed njr6
 · exact .fixed njr7
 · exact .fixed njr8
theorem nz4u:naf2 3 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni79
 · exact .fixed ni8a
 · exact .fixed ni8b
 · exact .fixed ni8c
 · exact .fixed ni8d
 · exact .fixed ni8e
 · exact .fixed ni8f
theorem nz4Z:naf2 3 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njr9
 · exact .fixed njs0
 · exact .fixed njs1
 · exact .fixed njs2
 · exact .fixed njs3
 · exact .fixed njs4
 · exact .fixed njs5
theorem nz4v:naf2 4 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni8g
 · exact .fixed ni8h
 · exact .fixed ni8i
 · exact .fixed ni8j
 · exact .fixed ni8k
 · exact .fixed ni8l
 · exact .fixed ni8m
theorem nz40:naf2 4 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njs6
 · exact .fixed njs7
 · exact .fixed njs8
 · exact .fixed njs9
 · exact .fixed njt0
 · exact .fixed njt1
 · exact .fixed njt2
theorem nz4w:naf2 4 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni8n
 · exact .fixed ni8o
 · exact .fixed ni8p
 · exact .fixed ni8q
 · exact .fixed ni8r
 · exact .fixed ni8s
 · exact .fixed ni8t
theorem nz41:naf2 4 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njt3
 · exact .fixed njt4
 · exact .fixed njt5
 · exact .fixed njt6
 · exact .fixed njt7
 · exact .fixed njt8
 · exact .fixed njt9
theorem nz4x:naf2 5 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni8u
 · exact .fixed ni8v
 · exact .fixed ni8w
 · exact .fixed ni8x
 · exact .fixed ni8y
 · exact .fixed ni8z
 · exact .fixed ni8A
theorem nz42:naf2 5 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nju0
 · exact .fixed nju1
 · exact .fixed nju2
 · exact .fixed nju3
 · exact .fixed nju4
 · exact .fixed nju5
 · exact .fixed nju6
theorem nz4y:naf2 5 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni8B
 · exact .fixed ni8C
 · exact .fixed ni8D
 · exact .fixed ni8E
 · exact .fixed ni8F
 · exact .fixed ni8G
 · exact .fixed ni8H
theorem nz43:naf2 5 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nju7
 · exact .fixed nju8
 · exact .fixed nju9
 · exact .fixed njv0
 · exact .fixed njv1
 · exact .fixed njv2
 · exact .fixed njv3
theorem nz4z:naf2 6 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni8I
 · exact .fixed ni8J
 · exact .fixed ni8K
 · exact .fixed ni8L
 · exact .both rfl Dp ni8O ni8P ni8R ni8S
 · exact .pair ni8N ni8Q
 · exact .fixed ni8M
theorem nz44:naf2 6 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair njv7 njw1
 · exact .pair njv8 njw2
 · exact .pair njv9 njw3
 · exact .pair njw0 njw4
 · exact .fixed njv4
 · exact .fixed njv5
 · exact .fixed njv6
theorem nz4A:naf2 6 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni8T
 · exact .fixed ni8U
 · exact .fixed ni8V
 · exact .fixed ni8W
 · exact .fixed ni8X
 · exact .fixed ni8Y
 · exact .fixed ni8Z
theorem nz45:naf2 6 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njw5
 · exact .fixed njw6
 · exact .fixed njw7
 · exact .fixed njw8
 · exact .fixed njw9
 · exact .fixed njx0
 · exact .fixed njx1
theorem nz4B:naf2 7 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni80
 · exact .fixed ni81
 · exact .fixed ni82
 · exact .both rfl Dp ni83 ni87 ni9b ni9f
 · exact .both rfl Dp ni84 ni88 ni9c ni9g
 · exact .both rfl Dp ni85 ni89 ni9d ni9h
 · exact .both rfl Dp ni86 ni9a ni9e ni9i
theorem nz46:naf2 7 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njx2
 · exact .fixed njx3
 · exact .pair njx7 njx9
 · exact .pair njx8 njy0
 · exact .fixed njx4
 · exact .fixed njx5
 · exact .fixed njx6
theorem nz4C:naf2 7 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni9j
 · exact .fixed ni9k
 · exact .fixed ni9l
 · exact .fixed ni9m
 · exact .fixed ni9n
 · exact .fixed ni9o
 · exact .fixed ni9p
theorem nz47:naf2 7 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njy1
 · exact .fixed njy2
 · exact .pair njy6 njy8
 · exact .pair njy7 njy9
 · exact .fixed njy3
 · exact .fixed njy4
 · exact .fixed njy5
theorem nz4D:naf2 8 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp ni9q ni9x ni9E ni9L
 · exact .both rfl Dp ni9r ni9y ni9F ni9M
 · exact .both rfl Dp ni9s ni9z ni9G ni9N
 · exact .both rfl Dp ni9t ni9A ni9H ni9O
 · exact .both rfl Dp ni9u ni9B ni9I ni9P
 · exact .both rfl Dp ni9v ni9C ni9J ni9Q
 · exact .both rfl Dp ni9w ni9D ni9K ni9R
theorem nz48:naf2 8 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njz0
 · exact .fixed njz1
 · exact .fixed njz2
 · exact .fixed njz3
 · exact .fixed njz4
 · exact .fixed njz5
 · exact .fixed njz6
theorem nz4E:naf2 8 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni9S
 · exact .fixed ni9T
 · exact .fixed ni9U
 · exact .fixed ni9V
 · exact .fixed ni9W
 · exact .fixed ni9X
 · exact .fixed ni9Y
theorem nz49:naf2 8 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njz7
 · exact .fixed njz8
 · exact .fixed njz9
 · exact .fixed njA0
 · exact .fixed njA1
 · exact .fixed njA2
 · exact .fixed njA3
theorem nz4F:naf2 9 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp ni9Z ni96 nja3 njb0
 · exact .both rfl Dp ni90 ni97 nja4 njb1
 · exact .both rfl Dp ni91 ni98 nja5 njb2
 · exact .both rfl Dp ni92 ni99 nja6 njb3
 · exact .both rfl Dp ni93 nja0 nja7 njb4
 · exact .both rfl Dp ni94 nja1 nja8 njb5
 · exact .both rfl Dp ni95 nja2 nja9 njb6
theorem nz5a:naf2 9 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njA4
 · exact .fixed njA5
 · exact .fixed njA6
 · exact .fixed njA7
 · exact .fixed njA8
 · exact .fixed njA9
 · exact .fixed njB0
theorem nz4G:naf2 9 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njb7
 · exact .fixed njb8
 · exact .fixed njb9
 · exact .fixed njc0
 · exact .fixed njc1
 · exact .both rfl Dp njc3 njc4 njc5 njc6
 · exact .fixed njc2
theorem nz5b:naf2 9 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njB1
 · exact .fixed njB2
 · exact .fixed njB3
 · exact .fixed njB4
 · exact .fixed njB5
 · exact .fixed njB6
 · exact .fixed njB7
theorem nz5s:naf2 9 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njZ1
 · exact .fixed njZ2
 · exact .fixed njZ3
 · exact .fixed njZ4
 · exact .fixed njZ5
 · exact .fixed njZ6
 · exact .fixed njZ7
 · exact .fixed njZ8
theorem nz5t:naf2 9 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair njZ9 nj0h
 · exact .pair nj0a nj0i
 · exact .pair nj0b nj0j
 · exact .pair nj0c nj0k
 · exact .pair nj0d nj0l
 · exact .pair nj0e nj0m
 · exact .pair nj0f nj0n
 · exact .pair nj0g nj0o
theorem nz4e:naf2 10 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp ni3w ni3D ni3K ni3R
 · exact .both rfl Dp ni3x ni3E ni3L ni3S
 · exact .both rfl Dp ni3y ni3F ni3M ni3T
 · exact .both rfl Dp ni3z ni3G ni3N ni3U
 · exact .both rfl Dp ni3A ni3H ni3O ni3V
 · exact .both rfl Dp ni3B ni3I ni3P ni3W
 · exact .both rfl Dp ni3C ni3J ni3Q ni3X
theorem nz4H:naf2 10 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njc7
 · exact .fixed njc8
 · exact .fixed njc9
 · exact .fixed njd0
 · exact .fixed njd1
 · exact .fixed njd2
 · exact .fixed njd3
theorem nz4f:naf2 10 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp ni3Y ni35 ni4c ni4j
 · exact .both rfl Dp ni3Z ni36 ni4d ni4k
 · exact .both rfl Dp ni30 ni37 ni4e ni4l
 · exact .both rfl Dp ni31 ni38 ni4f ni4m
 · exact .both rfl Dp ni32 ni39 ni4g ni4n
 · exact .both rfl Dp ni33 ni4a ni4h ni4o
 · exact .both rfl Dp ni34 ni4b ni4i ni4p
theorem nz4I:naf2 10 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njd4
 · exact .fixed njd5
 · exact .fixed njd6
 · exact .fixed njd7
 · exact .fixed njd8
 · exact .fixed njd9
 · exact .fixed nje0
theorem nz5c:naf2 10 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njB8
 · exact .fixed njB9
 · exact .fixed njC0
 · exact .fixed njC1
 · exact .fixed njC2
 · exact .fixed njC3
 · exact .fixed njC4
 · exact .fixed njC5
theorem nz5d:naf2 10 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair njC6 njD4
 · exact .pair njC7 njD5
 · exact .pair njC8 njD6
 · exact .pair njC9 njD7
 · exact .pair njD0 njD8
 · exact .pair njD1 njD9
 · exact .pair njD2 njE0
 · exact .pair njD3 njE1
theorem nz4g:naf2 11 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp ni4q ni4x ni4E ni4L
 · exact .both rfl Dp ni4r ni4y ni4F ni4M
 · exact .both rfl Dp ni4s ni4z ni4G ni4N
 · exact .both rfl Dp ni4t ni4A ni4H ni4O
 · exact .both rfl Dp ni4u ni4B ni4I ni4P
 · exact .both rfl Dp ni4v ni4C ni4J ni4Q
 · exact .both rfl Dp ni4w ni4D ni4K ni4R
theorem nz4J:naf2 11 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair nje4 nje8
 · exact .pair nje5 nje9
 · exact .pair nje6 njf0
 · exact .pair nje7 njf1
 · exact .fixed nje1
 · exact .fixed nje2
 · exact .fixed nje3
theorem nz4h:naf2 11 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp ni4S ni4Z ni46 ni5d
 · exact .both rfl Dp ni4T ni40 ni47 ni5e
 · exact .both rfl Dp ni4U ni41 ni48 ni5f
 · exact .both rfl Dp ni4V ni42 ni49 ni5g
 · exact .both rfl Dp ni4W ni43 ni5a ni5h
 · exact .both rfl Dp ni4X ni44 ni5b ni5i
 · exact .both rfl Dp ni4Y ni45 ni5c ni5j
theorem nz4K:naf2 11 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njf2
 · exact .fixed njf3
 · exact .fixed njf4
 · exact .pair njf8 njf9
 · exact .fixed njf5
 · exact .fixed njf6
 · exact .fixed njf7
theorem nz5e:naf2 11 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njE2
 · exact .fixed njE3
 · exact .fixed njE4
 · exact .fixed njE5
 · exact .fixed njE6
 · exact .fixed njE7
 · exact .fixed njE8
 · exact .fixed njE9
theorem nz5f:naf2 11 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair njF0 njF8
 · exact .pair njF1 njF9
 · exact .pair njF2 njG0
 · exact .pair njF3 njG1
 · exact .pair njF4 njG2
 · exact .pair njF5 njG3
 · exact .pair njF6 njG4
 · exact .pair njF7 njG5
theorem nz4i:naf2 12 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp ni5k ni5r ni5y ni5F
 · exact .both rfl Dp ni5l ni5s ni5z ni5G
 · exact .both rfl Dp ni5m ni5t ni5A ni5H
 · exact .both rfl Dp ni5n ni5u ni5B ni5I
 · exact .both rfl Dp ni5o ni5v ni5C ni5J
 · exact .both rfl Dp ni5p ni5w ni5D ni5K
 · exact .both rfl Dp ni5q ni5x ni5E ni5L
theorem nz4L:naf2 12 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair njg3 njg7
 · exact .pair njg4 njg8
 · exact .pair njg5 njg9
 · exact .pair njg6 njh0
 · exact .fixed njg0
 · exact .fixed njg1
 · exact .fixed njg2
theorem nz4j:naf2 12 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp ni5M ni5T ni50 ni57
 · exact .both rfl Dp ni5N ni5U ni51 ni58
 · exact .both rfl Dp ni5O ni5V ni52 ni59
 · exact .both rfl Dp ni5P ni5W ni53 ni6a
 · exact .both rfl Dp ni5Q ni5X ni54 ni6b
 · exact .both rfl Dp ni5R ni5Y ni55 ni6c
 · exact .both rfl Dp ni5S ni5Z ni56 ni6d
theorem nz4M:naf2 12 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njh1
 · exact .fixed njh2
 · exact .fixed njh3
 · exact .fixed njh4
 · exact .fixed njh5
 · exact .fixed njh6
 · exact .fixed njh7
theorem nz5g:naf2 12 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njG6
 · exact .fixed njG7
 · exact .fixed njG8
 · exact .pair njH3 njH4
 · exact .fixed njG9
 · exact .fixed njH0
 · exact .fixed njH1
 · exact .fixed njH2
theorem nz5h:naf2 12 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair njH5 njI3
 · exact .pair njH6 njI4
 · exact .pair njH7 njI5
 · exact .pair njH8 njI6
 · exact .pair njH9 njI7
 · exact .pair njI0 njI8
 · exact .pair njI1 njI9
 · exact .pair njI2 njJ0
theorem nz4k:naf2 13 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp ni6e ni6l ni6s ni6z
 · exact .both rfl Dp ni6f ni6m ni6t ni6A
 · exact .both rfl Dp ni6g ni6n ni6u ni6B
 · exact .both rfl Dp ni6h ni6o ni6v ni6C
 · exact .both rfl Dp ni6i ni6p ni6w ni6D
 · exact .both rfl Dp ni6j ni6q ni6x ni6E
 · exact .both rfl Dp ni6k ni6r ni6y ni6F
theorem nz4N:naf2 13 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njh8
 · exact .pair nji2 nji5
 · exact .pair nji3 nji6
 · exact .pair nji4 nji7
 · exact .fixed njh9
 · exact .fixed nji0
 · exact .fixed nji1
theorem nz4l:naf2 13 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp ni6G ni6N ni6U ni61
 · exact .both rfl Dp ni6H ni6O ni6V ni62
 · exact .both rfl Dp ni6I ni6P ni6W ni63
 · exact .both rfl Dp ni6J ni6Q ni6X ni64
 · exact .both rfl Dp ni6K ni6R ni6Y ni65
 · exact .both rfl Dp ni6L ni6S ni6Z ni66
 · exact .both rfl Dp ni6M ni6T ni60 ni67
theorem nz4O:naf2 13 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nji8
 · exact .fixed nji9
 · exact .fixed njj0
 · exact .pair njj4 njj5
 · exact .fixed njj1
 · exact .fixed njj2
 · exact .fixed njj3
theorem nz5i:naf2 13 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair njJ1 njJ9
 · exact .pair njJ2 njK0
 · exact .pair njJ3 njK1
 · exact .pair njJ4 njK2
 · exact .pair njJ5 njK3
 · exact .pair njJ6 njK4
 · exact .pair njJ7 njK5
 · exact .pair njJ8 njK6
theorem nz5j:naf2 13 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair njK7 njL5
 · exact .pair njK8 njL6
 · exact .pair njK9 njL7
 · exact .pair njL0 njL8
 · exact .pair njL1 njL9
 · exact .pair njL2 njM0
 · exact .pair njL3 njM1
 · exact .pair njL4 njM2
theorem nz4m:naf2 14 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni68
 · exact .fixed ni69
 · exact .fixed ni7a
 · exact .pair ni7c ni7f
 · exact .pair ni7d ni7g
 · exact .pair ni7e ni7h
 · exact .fixed ni7b
theorem nz4P:naf2 14 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njj6
 · exact .fixed njj7
 · exact .fixed njj8
 · exact .fixed njj9
 · exact .fixed njk0
 · exact .fixed njk1
 · exact .fixed njk2
theorem nz4n:naf2 14 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni7i
 · exact .fixed ni7j
 · exact .pair ni7l ni7p
 · exact .pair ni7m ni7q
 · exact .pair ni7n ni7r
 · exact .pair ni7o ni7s
 · exact .fixed ni7k
theorem nz4Q:naf2 14 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njk3
 · exact .fixed njk4
 · exact .pair njk6 njl0
 · exact .pair njk7 njl1
 · exact .pair njk8 njl2
 · exact .pair njk9 njl3
 · exact .fixed njk5
theorem nz5k:naf2 14 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njM3
 · exact .fixed njM4
 · exact .fixed njM5
 · exact .pair njM8 njN1
 · exact .pair njM9 njN2
 · exact .pair njN0 njN3
 · exact .fixed njM6
 · exact .fixed njM7
theorem nz5u:na6x 14 7:=by
 intro g hg hn
 interval_cases g
 · exact .pair nj0p nj0x
 · exact .pair nj0q nj0y
 · exact .pair nj0r nj0z
 · exact .pair nj0s nj0A
 · exact .pair nj0t nj0B
 · exact .pair nj0u nj0C
 · exact .pair nj0v nj0D
 · exact .pair nj0w nj0E
theorem nz5l:naf2 14 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair njN4 njO2
 · exact .pair njN5 njO3
 · exact .pair njN6 njO4
 · exact .pair njN7 njO5
 · exact .pair njN8 njO6
 · exact .pair njN9 njO7
 · exact .pair njO0 njO8
 · exact .pair njO1 njO9
theorem nz4d:na6x 15 5:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni3o
 · exact .fixed ni3p
 · exact .fixed ni3q
 · exact .pair ni3u ni3v
 · refine .crest ?_
   intro d hd hb
   have hmin:14≤d:=by omega
   interval_cases d
   · exact ni3r
   · exact ni3s
 · refine .crest ?_
   intro d hd hb
   have hmin:15≤d:=by omega
   interval_cases d<;>first | exact ni3t
theorem nz4o:naf2 15 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni7t
 · exact .fixed ni7u
 · exact .fixed ni7v
 · exact .fixed ni7w
 · exact .fixed ni7x
 · exact .fixed ni7y
 · exact .fixed ni7z
theorem nz4R:naf2 15 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njl4
 · exact .fixed njl5
 · exact .fixed njl6
 · exact .fixed njl7
 · exact .fixed njl8
 · exact .fixed njl9
 · exact .fixed njm0
theorem nz4p:naf2 15 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni7A
 · exact .fixed ni7B
 · exact .fixed ni7C
 · exact .fixed ni7D
 · exact .fixed ni7E
 · exact .fixed ni7F
 · exact .fixed ni7G
theorem nz4S:naf2 15 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njm1
 · exact .fixed njm2
 · exact .pair njm5 njm8
 · exact .pair njm6 njm9
 · exact .pair njm7 njn0
 · exact .fixed njm3
 · exact .fixed njm4
theorem nz5m:naf2 15 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njP0
 · exact .fixed njP1
 · exact .fixed njP2
 · exact .fixed njP3
 · exact .fixed njP4
 · exact .fixed njP5
 · exact .fixed njP6
 · exact .fixed njP7
theorem nz5v:na6x 15 7:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nj0F
 · exact .fixed nj0G
 · exact .fixed nj0H
 · exact .fixed nj0I
 · exact .fixed nj0J
 · exact .fixed nj0K
 · exact .fixed nj0L
 · exact .fixed nj0M
theorem nz5n:naf2 15 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair njP8 njQ6
 · exact .pair njP9 njQ7
 · exact .pair njQ0 njQ8
 · exact .pair njQ1 njQ9
 · exact .pair njQ2 njR0
 · exact .pair njQ3 njR1
 · exact .pair njQ4 njR2
 · exact .pair njQ5 njR3
theorem nz4q:naf2 16 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni7H
 · exact .fixed ni7I
 · exact .fixed ni7J
 · exact .fixed ni7K
 · exact .fixed ni7L
 · exact .fixed ni7M
 · exact .fixed ni7N
theorem nz4T:naf2 16 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njn1
 · exact .fixed njn2
 · exact .fixed njn3
 · exact .fixed njn4
 · exact .pair njn7 njn8
 · exact .fixed njn5
 · exact .fixed njn6
theorem nz4r:naf2 16 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ni7O
 · exact .fixed ni7P
 · exact .fixed ni7Q
 · exact .fixed ni7R
 · exact .fixed ni7S
 · exact .fixed ni7T
 · exact .fixed ni7U
theorem nz4U:naf2 16 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njn9
 · exact .pair njo1 njo6
 · exact .pair njo2 njo7
 · exact .pair njo3 njo8
 · exact .pair njo4 njo9
 · exact .pair njo5 njp0
 · exact .fixed njo0
theorem nz5o:naf2 16 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njR4
 · exact .fixed njR5
 · exact .fixed njR6
 · exact .fixed njR7
 · exact .fixed njR8
 · exact .fixed njR9
 · exact .fixed njS0
 · exact .fixed njS1
theorem nz5w:na6x 16 7:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nj0N
 · exact .fixed nj0O
 · exact .fixed nj0P
 · exact .fixed nj0Q
 · exact .fixed nj0R
 · exact .fixed nj0S
 · exact .fixed nj0T
 · exact .fixed nj0U
theorem nz5p:naf2 16 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair njS2 njT0
 · exact .pair njS3 njT1
 · exact .pair njS4 njT2
 · exact .pair njS5 njT3
 · exact .pair njS6 njT4
 · exact .pair njS7 njT5
 · exact .pair njS8 njT6
 · exact .pair njS9 njT7
theorem nz4V:naf2 17 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njp1
 · exact .fixed njp2
 · exact .fixed njp3
 · exact .fixed njp4
 · exact .fixed njp5
 · exact .fixed njp6
 · exact .fixed njp7
theorem nz4W:naf2 17 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njp8
 · exact .fixed njp9
 · exact .fixed njq0
 · exact .fixed njq1
 · exact .fixed njq2
 · exact .fixed njq3
 · exact .fixed njq4
theorem nz5q:naf2 17 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed njT8
 · exact .fixed njT9
 · exact .fixed njU0
 · exact .fixed njU1
 · exact .fixed njU2
 · exact .fixed njU3
 · exact .fixed njU4
 · exact .fixed njU5
theorem nz5x:na6x 17 7:=by
 intro g hg hn
 interval_cases g
 · exact .fixed nj0V
 · exact .fixed nj0W
 · exact .fixed nj0X
 · exact .fixed nj0Y
 · exact .fixed nj0Z
 · exact .fixed nj00
 · exact .fixed nj01
 · exact .fixed nj02
theorem nz5r:naf2 17 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair njU6 njV4
 · exact .pair njU7 njV5
 · exact .pair njU8 njV6
 · exact .pair njU9 njV7
 · exact .pair njV0 njV8
 · exact .pair njV1 njV9
 · exact .pair njV2 njW0
 · exact .pair njV3 njW1
theorem plan_lin6{b r:ℕ}(hl:2≤b)(hr:b≤16)(hlo:2≤r)(hhi:r≤3)(hd:r≤b):
  naf2 b 6 r 1:=by
 interval_cases r
 · interval_cases b
   · exact nz4s
   · exact nz4t
   · exact nz4v
   · exact nz4x
   · exact nz4z
   · exact nz4B
   · exact nz4D
   · exact nz4F
   · exact nz4e
   · exact nz4g
   · exact nz4i
   · exact nz4k
   · exact nz4m
   · exact nz4o
   · exact nz4q
 · interval_cases b
   · exact nz4u
   · exact nz4w
   · exact nz4y
   · exact nz4A
   · exact nz4C
   · exact nz4E
   · exact nz4G
   · exact nz4f
   · exact nz4h
   · exact nz4j
   · exact nz4l
   · exact nz4n
   · exact nz4p
   · exact nz4r
theorem plan_quad6{b r:ℕ}(hl:2≤b)(hr:b≤17)(hlo:2≤r)(hhi:r≤3)(hd:r≤b):
  naf2 b 6 r 2:=by
 interval_cases r
 · interval_cases b
   · exact nz4X
   · exact nz4Y
   · exact nz40
   · exact nz42
   · exact nz44
   · exact nz46
   · exact nz48
   · exact nz5a
   · exact nz4H
   · exact nz4J
   · exact nz4L
   · exact nz4N
   · exact nz4P
   · exact nz4R
   · exact nz4T
   · exact nz4V
 · interval_cases b
   · exact nz4Z
   · exact nz41
   · exact nz43
   · exact nz45
   · exact nz47
   · exact nz49
   · exact nz5b
   · exact nz4I
   · exact nz4K
   · exact nz4M
   · exact nz4O
   · exact nz4Q
   · exact nz4S
   · exact nz4U
   · exact nz4W
theorem plan_quad7{b r:ℕ}(hl:9≤b)(hr:b≤17)(hlo:2≤r)(hhi:r≤3)(hd:r≤b):
  naf2 b 7 r 2:=by
 interval_cases r
 · interval_cases b
   · exact nz5s
   · exact nz5c
   · exact nz5e
   · exact nz5g
   · exact nz5i
   · exact nz5k
   · exact nz5m
   · exact nz5o
   · exact nz5q
 · interval_cases b
   · exact nz5t
   · exact nz5d
   · exact nz5f
   · exact nz5h
   · exact nz5j
   · exact nz5l
   · exact nz5n
   · exact nz5p
   · exact nz5r
theorem plan_seven{b:ℕ}(hl:14≤b)(hr:b≤17):na6x b 7:=by
 interval_cases b
 · exact nz5u
 · exact nz5v
 · exact nz5w
 · exact nz5x
end Peak7114Low
end
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census
theorem priceSeventeen:
  569250000000000*firstCost 16 4+discard 17 6≤(income 17 6:ℚ):=by
 have h:569250000000000*180*(6*16*4^2)+fee 17 6 17 6 ≤
   720*income 17 6+569250000000000*180*(3*4^3):=by decide+kernel
 have hh:=graph_cleared h
 push_cast at hh
 unfold firstCost
 norm_num at hh ⊢
 exact hh
end Aster71.Tests
end
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Tests Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP E 2130706433][Infinite E]
 {fam:Family}{y:K→ Coord→E}{R H:Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem PrimeCase.close_seventeen(hh:PrimeCase fam y R H)
  (table:Concrete k fam y)(seed:Seed fam y R)
  (hi:Raw.index H=6)(hb:H.totalDegree=17)
  (ht:Clipped.endWeight (toE H)≤1)
  (hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 obtain hf:=hh.full.graph_countC table (hh.toAtom.short seed)
  (show Raw.index H=4+2 from hi) (show 16≤17 by decide)
  (by decide) (by decide) ht hd (by omega) (by decide)
  (show firstCost 16 4≤firstCost 16 4 from le_rfl)
 rw[hi,hb] at hf
 apply hh.large.not_ge
 rw[hb,hi]
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using priceSeventeen))
end Aster71.Contact
end
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
section
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK
open Aster71.Swell Aster71.Bevel
theorem short_lifted:PrimeBelow 590:=short_closed
theorem height_gt_short{f:Family}{D:Polynomial baseK}{S:Banner.Axis baseK}
  {R H:Form baseK}(τ:Swell.Trace embedK f D S)(g:Inlet embedK f R extK)
  (hh:PrimeCase f (sitesK f) R H):590<D.natDegree:=
 Nat.lt_of_not_ge (fun hd=>short_lifted hd τ g hh)
def MiddleResidual:Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:Banner.Axis baseK} {R H:Form baseK},
  Swell.Trace embedK f D S→Inlet embedK f R extK→ PrimeCase f (sitesK f) R H →
   590<D.natDegree→Restricted H D.natDegree→False
theorem residual_of_middle(done:MiddleResidual):Residual:=by
 intro f D S R H τ g hh ht
 exact done τ g hh (height_gt_short τ g hh) ht
/-- The quadratic case has only two pair weights. In the linear case,
the index and total degree determine whether the mixed derivative vanishes. -/
def FormCases(H:Form baseK):Prop:=
 (Clipped.endWeight H=2∧6≤Raw.index H ∧
  (DoubleCut.topPair H=2∨DoubleCut.topPair H=3)) ∨
 (Clipped.endWeight H≤1∧(Raw.index H=6→H.totalDegree≤16) ∧
  (Raw.mixedLead extK H↔Raw.index H=5∨(Raw.index H=6∧H.totalDegree≤16)))
theorem form_cases{f:Family}{D:Polynomial baseK}
  {R H:Form baseK}(g:Inlet embedK f R extK)(hh:PrimeCase f (sitesK f) R H)
  (hi:Restricted H D.natDegree):FormCases H:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 have hp:=hi.1.1.2.2
 have hu:Raw.index H≤7:=by omega
 have ht:3*Clipped.endWeight H≤Raw.index H:=by
  have he:Clipped.endWeight H≤Raw.index H/3:=by
   refine Finset.sup_le fun x hx=> ?_
   have hx':Contact.ord x≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
   rw[Clipped.tag_eq]
   rw[Contact.ord_eq] at hx'
   omega
  omega
 by_cases h:Clipped.endWeight H=2
 · have hl:2≤DoubleCut.topPair H:=by
    refine h.ge.trans ?_
    refine Finset.sup_le fun x hx=> ?_
    have hx':Finsupp.weight DoubleCut.tag x≤DoubleCut.topPair H:=
     Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hx
    rw[Clipped.tag_eq]
    rw[DoubleCut.tag_eq] at hx'
    omega
   have hr:DoubleCut.topPair H≤3:=by
    refine Finset.sup_le fun x hx=> ?_
    have hx':Contact.ord x≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
    rw[DoubleCut.tag_eq]
    rw[Contact.ord_eq] at hx'
    omega
   exact .inl ⟨h,by omega,by omega⟩
 have h₀:Clipped.endWeight H≤1:=by omega
 have ht':Clipped.endWeight (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H)≤1:=by
  rw[Clipped.base_top]
  exact h₀
 refine .inr ⟨h₀,?_,?_,?_⟩
 · intro h₆
   by_contra! hb
   have he:H.totalDegree=17:=by omega
   obtain⟨table⟩:=g.table
   refine hh.close_seventeen table g.seed h₆ he ht' ?_
   by_contra hm
   exact hi.2.2.2 (.inl ⟨h₆,he⟩) ⟨ht',hm⟩
 · intro hm
   have hlin:¬linearCase H.totalDegree (Raw.index H):=
    fun he=>hi.2.2.2 he ⟨ht',hm⟩
   unfold linearCase at hlin
   omega
 · rintro (h₅ | ⟨h₆,hb⟩)
   · exact hh.mixed h₅
   intro he
   obtain⟨table⟩:=g.table
   exact hh.close_sixteen table g.seed h₆ (by omega) hb ht' he
def SplitResidual:Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:Banner.Axis baseK} {R H:Form baseK},
  Swell.Trace embedK f D S→Inlet embedK f R extK→ PrimeCase f (sitesK f) R H →
   590<D.natDegree→Restricted H D.natDegree→FormCases H→False
theorem middle_of_split(done:SplitResidual):MiddleResidual:=by
 intro f D S R H τ g hh ht hi
 exact done τ g hh ht hi (form_cases g hh hi)
end
section
open Aster71.Swell Aster71.Bevel MvPolynomial
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK
theorem nhY1:SplitResidual:=by
 intro f D S R H τ g hh hd hi hc
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 let P:=MvPolynomial.map (algebraMap (Polynomial baseK) extK) H
 obtain⟨⟨hp,hl,hr,_⟩,hs,hwidth,_⟩:=hi
 have hcases:=hp.2.2
 have hu:Raw.index H≤7:=by clear * - hcases;omega
 have hgate:=nv39 hcases
 let v:=topSlope H-H.totalDegree
 have hdg:topSlope H=H.totalDegree+v:=(Nat.add_sub_of_le (slope_range H).1).symm
 have hv:v≤Raw.index H:=by have:=(slope_range H).2;omega
 have hdegree:=ns9T H
 have hmax:=ncR6 hu
 rcases hc with ⟨ht,hu',hp'⟩|⟨ht,hb,hm⟩
 · have hmin:2≤Bevel.topPair H:=by
    change 2≤DoubleCut.topPair H
    omega
   have card:naf2 H.totalDegree (Raw.index H) (Bevel.topPair H) 2:=by
    rcases hcases with ⟨he,_⟩|⟨he,h₁,h₂⟩|⟨he,h₁,h₂⟩
    · omega
    · rw[he]
      exact plan_quad6 h₁ h₂ hmin hmax hdegree
    rw[he]
    exact plan_quad7 h₁ h₂ hmin hmax hdegree
   exact τ.nej8 g hh hd hgate hu ht hdg hl hr (card v hv hs)
 change newFloor H.totalDegree (Raw.index H)<Banner.width P at hwidth
 have hw:Banner.width P≤Raw.index H:=(Banner.width_bound P).trans hh.full.index.le
 rcases hcases with ⟨he,hb'⟩|⟨he,h₁,h₂⟩|⟨he,h₁,h₂⟩
 · have low:5≤Banner.width P:=Plane.mixed_width (hh.mixed he)
   have card:na6x H.totalDegree (Raw.index H):=by rw[he,hb'];exact nz4d
   exact τ.nej7 g hh hd hgate (Or.inl ⟨he,hb'⟩) ht
    ⟨le_trans (by decide:3≤5) low,le_trans hw (by omega:Raw.index H≤6)⟩ hdg hl hr (card v hv hs)
 · have hi₆:=hb he
   have hmix:pderiv 2 (pderiv 3 P)≠0:=hm.mpr (Or.inr ⟨he,hi₆⟩)
   have hmin:=(ndc1 hmix).2
   change 2≤Bevel.topPair (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H) at hmin
   rw[SlopeTrim.base_pair] at hmin
   have card:naf2 H.totalDegree (Raw.index H) (Bevel.topPair H) 1:=by
    rw[he]
    exact plan_lin6 h₁ hi₆ hmin hmax hdegree
   exact τ.nz4c g hh hd hgate he ht hmix hdg hl hr (card v hv hs)
 have hnomix:pderiv 2 (pderiv 3 P)=0:=by
  by_contra hn
  have:=hm.mp hn
  omega
 by_cases hh₁:H.totalDegree≤13
 · exact nB34 g hh he h₁ hh₁ ht hnomix
 have h₃:14≤H.totalDegree:=by omega
 have top:Clipped.endWeight P≤1:=(Clipped.base_top _).le.trans ht
 have w₆:Banner.width P≤6:=nr2W (hh.full.index.trans he) top hnomix
 have card:na6x H.totalDegree (Raw.index H):=by rw[he];exact plan_seven h₃ h₂
 have hw':3≤Banner.width P:=Plane.partial_width hh.full.derivative
 exact τ.nej7 g hh hd hgate (Or.inr ⟨he,h₃,h₂⟩) ht ⟨hw',w₆⟩ hdg hl hr (card v hv hs)
end
end Peak7114Low
end
namespace ProximityPrize.Benchmark
open Aster71
theorem nC6r:Peak7114Low.Transfer:=by
 let k:=AlgebraicClosure Koala73.Protocol.K
 let E:=FractionRing (Polynomial k)
 let _:CharP k 2130706433:=charP_of_injective_ringHom (algebraMap Koala73.Protocol.K k).injective 2130706433
 let _:CharP E 2130706433:=
  charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
 let _:Infinite E:=Infinite.of_injective (algebraMap (Polynomial k) E)
  (IsFractionRing.injective ..)
 intro f R H D S τ src fit rich band bound
 exact Aster71.Contact.relayTransfer (ρ:=algebraMap Koala73.Protocol.K k) (E:=E) Aster71.Contact.relayCards τ src fit rich band bound
theorem low_complete19:GoalPacket7101.ExcludeAt 264940000000000000 1 923:=by
 apply Peak7114Low.lower nC6r
 apply Peak7114Low.finish
 apply Peak7114Low.remaining_of_interior
 apply Peak7114Low.interior_of_residual
 apply Peak7114Low.residual_of_middle
 exact Peak7114Low.middle_of_split Peak7114Low.nhY1
end ProximityPrize.Benchmark
end
end
