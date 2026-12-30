import ProximityPrize.SubmissionLower.P16BevelTangent
import ProximityPrize.SubmissionLower.P16BevelRank
import ProximityPrize.SubmissionLower.P16BevelQuartic
import ProximityPrize.SubmissionLower.P16RillMeter
import ProximityPrize.SubmissionLower.P16TimberPrice
import ProximityPrize.SubmissionLower.P16Slateord9_17
import ProximityPrize.SubmissionLower.P16GlenRapid
import ProximityPrize.SubmissionLower.P16DuoVoucher
import ProximityPrize.SubmissionLower.P16AffineRadical
import ProximityPrize.SubmissionLower.P16LinearGraph

set_option linter.all false
set_option Elab.async false

section UnitRillLane
section RillProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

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

variable {z₀ i' : ℕ}

def RillLane (b u r i j : ℕ) :=
  ∀ h L g, h≤1030 → (131071+h)*b≤L → i≤L → L<j → g≤u →
  ∃ a w z₀ t l d c,
    (z₀=w ∧ t=u ∧ Card b u a w l d c ∨ t=r ∧ Rill b u r a w z₀ l d c) ∧
    FundsB b u a w z₀ w t u l d c g L h

def RillPlan (b u : ℕ) :=
  ∀ r,1≤r → 3*r≤u → RillLane b u r (131071*b) ((b+u)*178324+1)

theorem RillLane.plain (hc : Card b u a w l d c)
    (hx : Bevel.Coverage b u a w w w u u l d c i j 0 u) : RillLane b u r i j := by
  intro h L g hh hd hl hr hg
  exact ⟨a,w,w,u,l,d,c,.inl ⟨rfl,rfl,hc⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩

theorem RillLane.trim (hc : Rill b u r a w z₀ l d c)
    (hx : Bevel.Coverage b u a w z₀ w r u l d c i j 0 u) : RillLane b u r i j := by
  intro h L g hh hd hl hr hg
  exact ⟨a,w,z₀,r,l,d,c,.inr ⟨rfl,hc⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩

theorem RillLane.join (p : RillLane b u r i j) (q : RillLane b u r j i') :
    RillLane b u r i i' := by
  intro h L g hh hd hl hr hg
  rcases lt_or_ge L j with he|he
  · exact p h L g hh hd hl he hg
  exact q h L g hh hd he hr hg

theorem ends (hh : PrimeCase fam jets R H) :
    1 ≤ endWeight H ∧ 3*endWeight H≤Raw.index H := by
  constructor
  · have hh' := mem_vars_iff_degreeOf_ne_zero.mpr (Plane.degree_if_partial hh.full.derivative)
    obtain ⟨x,hx,h⟩ := (mem_vars_iff_mem_support 3).mp hh'
    have hz : Finsupp.weight Clipped.tag x ≤ endWeight (toE H) := Finset.le_sup hx
    rw [tag_eq,base_top] at hz
    have := Finsupp.mem_support_iff.mp h
    omega
  suffices endWeight H ≤ Raw.index H / 3 by omega
  refine Finset.sup_le fun x hx => ?_
  have hi : Contact.ord x ≤ Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
  rw [ord_eq] at hi
  rw [tag_eq]
  omega

theorem Trace.haltLane (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : RillPlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178315 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  obtain ⟨a,w,z₀,t,l,d₀,c,hchoice,hfund⟩ := hp _ hl hr D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (by omega)
  rw [FundsB,Nat.add_sub_of_le hs] at hfund
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoice with ⟨rfl,rfl,p⟩|⟨rfl,p⟩
  · have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (Plane.partial_width hh.full.derivative) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateR hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

end Pine71.Swell
end
end RillProof
end UnitRillLane

section UnitBrookLane
section BrookProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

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


def BrookLane (b u r f q i j : ℕ) :=
  ∀ h L g, h≤1030 → (131071+h)*b≤L → i≤L → L<j → g≤u →
  ∃ a w z₀ p t s l d c,
    (((z₀=w ∧ p=w ∧ t=u ∧ s=u ∧ Card b u a w l d c) ∨
     (p=w ∧ t=r ∧ s=u ∧ StreamCard b u r q a w z₀ l d c)) ∧ FundsB b u a w z₀ p t s l d c g L h) ∨
     (t=r ∧ s=f ∧ Brook b u r f q a w z₀ p l d c) ∧
    FundsBF b u a w z₀ p t s l d c g L h

def BrookPlan (b u : ℕ) :=
  ∀ r f q,1≤r → 3*r≤u → 3≤q → q≤u → 2*f≤q → q≤2*f+r → q≤3*f →
    BrookLane b u r f q (131071*b) ((b+u)*178324+1)

theorem BrookLane.lift (t : RillLane b u r i j) : BrookLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  obtain ⟨a,w,z₀,t,l,d,c,hc,hx⟩ := t h L g hh hd hl hr hg
  refine ⟨a,w,z₀,w,t,u,l,d,c,.inl ⟨?_,hx⟩⟩
  rcases hc with ⟨rfl,rfl,hc⟩|⟨rfl,hc⟩
  · exact .inl ⟨rfl,rfl,rfl,rfl,hc⟩
  exact .inr ⟨rfl,rfl,rfl,hc.toBasics,fun i hi hj => hc.supply i hi (le_min_iff.mp hj).1⟩

theorem BrookLane.short (hc : StreamCard b u r v a w z₀ l d c)
    (hx : Bevel.Coverage b u a w z₀ w r u l d c i j 0 u) (hq : q≤v) :
    BrookLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  have hk : StreamCard b u r q a w z₀ l d c := ⟨hc.toBasics,fun q' hh' ht' =>
    hc.supply q' hh' (ht'.trans (min_le_min le_rfl hq))⟩
  exact ⟨a,w,z₀,w,r,u,l,d,c,.inl ⟨.inr ⟨rfl,rfl,rfl,hk⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩⟩

theorem BrookLane.both (hc : Brook b u r f q a w z₀ p l d c)
    (hx : Bevel.CoverF b u a w z₀ p r f l d c i j 0 u) :
    BrookLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  exact ⟨a,w,z₀,p,r,f,l,d,c,.inr ⟨⟨rfl,rfl,hc⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩⟩

theorem BrookLane.join (p : BrookLane b u r f q i j) (h : BrookLane b u r f q j i') :
    BrookLane b u r f q i i' := by
  intro h' L g hh hd hl hr hg
  rcases lt_or_ge L j with he|he
  · exact p h' L g hh hd hl he hg
  exact h h' L g hh hd he hr hg

theorem brook_span (P : MvPolynomial Coord E) (hn : P≠0) :
    2*DoubleCut.topPair P ≤ Banner.width P ∧
    Banner.width P ≤ 2*DoubleCut.topPair P+endWeight P ∧
    Banner.width P ≤ 3*DoubleCut.topPair P := by
  have ht (x : Shape) (hx : x∈P.support) : x 2+x 3 ≤ DoubleCut.topPair P := by
    rw [←DoubleCut.tag_eq]
    exact Finset.le_sup hx
  have hw (x : Shape) (hx : x∈P.support) : 2*x 2+3*x 3 ≤ Banner.width P := by
    rw [←Banner.tail_eq]
    exact Finset.le_sup hx
  have he (x : Shape) (hx : x∈P.support) : x 3 ≤ endWeight P := by
    rw [←Clipped.tag_eq]
    exact Finset.le_sup hx
  obtain ⟨x,hx,h⟩ := P.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight DoubleCut.tag y)
  change DoubleCut.topPair P = _ at h
  rw [DoubleCut.tag_eq] at h
  obtain ⟨y,hy,h'⟩ := P.support.exists_mem_eq_sup (support_nonempty.mpr hn) Banner.tail
  change Banner.width P = _ at h'
  rw [Banner.tail_eq] at h'
  have := hw x hx
  have := ht y hy
  have := he y hy
  omega

theorem Trace.haltBrook (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : BrookPlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178315 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hspan := brook_span (toE H) hh.full.prime.ne_zero
  rw [DoubleCut.base_pair,DoubleCut.base_top] at hspan
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  obtain ⟨a,w,z₀,x,t,s,l,d₀,c,hchoice⟩ := hp _ _ _ hl hr hm hw hspan.1 hspan.2.1 hspan.2.2 D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateR hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlex hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr)
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (DoubleCut.roof_brook φ p.main hroof) p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

end Pine71.Swell
end
end BrookProof
end UnitBrookLane

section UnitShoreLane
section BrookProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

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


def ShoreLane (b u r f q i j : ℕ) :=
  ∀ h L g, h≤1030 → (131071+h)*b≤L → i≤L → L<j → g≤u →
  (∃ a w z₀ l d c, (StreamCard b u r q a w z₀ l d c ∨
     (b≤20 ∧ 6≤u ∧ u≤7 ∧ 90000000000≤Timber.fuel b u) ∧ r≤1 ∧ Timber.StreamCard b u r q a w z₀ l d c) ∧
     FundsBF b u a w z₀ w r u l d c g L h) ∨
  ∃ a w z₀ p t s l d c,
    (((z₀=w ∧ p=w ∧ t=u ∧ s=u ∧ Card b u a w l d c) ∨
     (p=w ∧ t=r ∧ s=u ∧ StreamCard b u r q a w z₀ l d c)) ∧ FundsB b u a w z₀ p t s l d c g L h) ∨
     (t=r ∧ s=f ∧ Brook b u r f q a w z₀ p l d c) ∧
    FundsBF b u a w z₀ p t s l d c g L h

def ShorePlan (b u : ℕ) :=
  ∀ r f q,1≤r → 3*r≤u → 3≤q → q≤u → 2*f≤q → q≤2*f+r → q≤3*f →
    ShoreLane b u r f q (131071*b) ((b+u)*178324+1)

theorem ShoreLane.short (hc : StreamCard b u r v a w z₀ l d c)
    (hx : Bevel.CoverF b u a w z₀ w r u l d c i j 0 u) (hq : q≤v) :
    ShoreLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  have hk : StreamCard b u r q a w z₀ l d c := ⟨hc.toBasics,fun q' hh' ht' =>
    hc.supply q' hh' (ht'.trans (min_le_min le_rfl hq))⟩
  exact .inl ⟨a,w,z₀,l,d,c,.inl hk,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩

theorem ShoreLane.line (hc : Timber.StreamCard b u r v a w z₀ l d c)
    (hx : Bevel.CoverF b u a w z₀ w r u l d c i j 0 u) (hq : q≤v)
    (ht : b≤20 ∧ 6≤u ∧ u≤7 ∧ 90000000000≤Timber.fuel b u) (hr' : r≤1) :
    ShoreLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  have hk : Timber.StreamCard b u r q a w z₀ l d c := ⟨hc.toBasics,fun q' hh' ht' =>
    hc.supply q' hh' (ht'.trans (min_le_min le_rfl hq))⟩
  exact .inl ⟨a,w,z₀,l,d,c,.inr ⟨ht,hr',hk⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩

theorem ShoreLane.lift (t : BrookLane b u r f q i j) : ShoreLane b u r f q i j :=
  fun h L g hh hd hl hr hg => .inr (t h L g hh hd hl hr hg)

theorem ShoreLane.join (p : ShoreLane b u r f q i j) (h : ShoreLane b u r f q j i') :
    ShoreLane b u r f q i i' := by
  intro h' L g hh hd hl hr hg
  rcases lt_or_ge L j with he|he
  · exact p h' L g hh hd hl he hg
  exact h h' L g hh hd he hr hg

theorem Trace.haltShore (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : ShorePlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178315 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hspan := brook_span (toE H) hh.full.prime.ne_zero
  rw [DoubleCut.base_pair,DoubleCut.base_top] at hspan
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hchoose := hp _ _ _ hl hr hm hw hspan.1 hspan.2.1 hspan.2.2 D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoose with ⟨a,w,z₀,l,d₀,c,p|⟨hx',htop,p⟩,hfund⟩|⟨a,w,z₀,x,t,s,l,d₀,c,hchoice⟩
  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateShore hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateShore hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    have htop' : endWeight (toE H) ≤ 1 := (DoubleCut.base_top H).le.trans htop
    exact Timber.rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hx' htop' hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateR hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlex hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr)
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (DoubleCut.roof_brook φ p.main hroof) p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

end Pine71.Swell
end
end BrookProof
end UnitShoreLane

section UnitDuoSample
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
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



local notation "pd" => MvPolynomial.pderiv

open Pine71.Contact.Triple
theorem second7_ne (ht : Clipped.endWeight H=2) :
    pd 3 (pd 3 H) ≠ 0 := by
  rw [Clipped.endWeight_eq] at ht
  have hx : ∃ x ∈ H.support, 1 < x 3 := by
    by_contra! h
    have := (degreeOf_le_iff.mpr h : H.degreeOf 3 ≤ 1)
    omega
  obtain ⟨x,hx,h⟩ := hx
  have h₂ := (le_degreeOf_of_mem_support 3 hx).trans ht.le
  obtain ⟨y,rfl⟩ := lower_term (show 0<x 3 by omega)
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h h₂
  obtain ⟨z,rfl⟩ := lower_term (show 0<y 3 by omega)
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h₂
  have hz : z 3=0 := by omega
  intro he
  have hzero := congrArg (fun f : Form k => f.coeff z) he
  have hunit : (1:Polynomial k)+1 ≠ 0 := by
    have h₀ : (2:k)≠0 := by
      exact_mod_cast (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr (by decide)
    rw [one_add_one_eq_two,←map_ofNat (Polynomial.C (R:=k))]
    exact Polynomial.C_ne_zero.mpr h₀
  simp only [coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,hz,zero_add,Nat.cast_one,
    Nat.cast_zero,mul_one] at hzero
  exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero

theorem sample15 {σ : Affine.Scheme} (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : 6≤Raw.index H) (hu' : Raw.index H≤7)
    (htop : Clipped.endWeight H=2)
    (hl : 8≤H.totalDegree) (hr : H.totalDegree≤17) (hσ : σ.1.1=10)
    (hplus : Affine.extraIncome H.totalDegree (Raw.index H)<(hits fam jets H).card) :
    ∃ B : Finset K, B ⊆ hits fam jets H ∧
      Affine.budget σ H.totalDegree (Raw.index H)<B.card ∧
      (∀ z ∈ B,eval (jets z) (pd 3 (pd 3 (toE H)))≠0) := by
  let A := hits fam jets H
  have hlo : Affine.extraIncome H.totalDegree (Raw.index H)<A.card := hplus
  obtain ⟨table⟩ := g.table
  let F := pd 3 (pd 3 H)
  have hn : F≠0 := second7_ne htop
  have hw : Raw.index F ≤ 1 := index_lo 3 (index_lo 3 hu')
  let bad := fun z : K => eval (jets z) (toE F)=0
  let B := A.filter bad
  have hbad : B.card ≤ 170000000000000 := by
    by_cases hnB : B.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hnB,card_empty]
      exact Nat.zero_le _
    have hv : toE F ∈ flat.frame E 15 1 := by
      rw [flat_mem,base_degree,base_index]
      exact ⟨(degree_step 3 (degree_step 3 hr)).trans (by decide),hw⟩
    have hd : ¬toE H ∣ toE F := by
      intro hd
      have h := (local_dvd hh.prime hh.degree_pos).mp hd
      have hx := Raw.index_factor hn h
      omega
    have hh' := hh.full.restrict (show B ⊆ A from filter_subset ..) hnB
    have hroot := hh'.intersection table.toSetup hv hd (fun z hz => (mem_filter.mp hz).2)
    have Hpay : Below H.totalDegree (Raw.index H) 15 1 170000000000000 := by
      generalize H.totalDegree = b at hl hr ⊢
      generalize Raw.index H = u at hu hu' ⊢
      interval_cases b <;> interval_cases u <;> decide
    exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
  refine ⟨A.filter (fun z => ¬bad z),filter_subset ..,?_,fun z hz => ?_⟩
  · have hsum : B.card+(A.filter (fun z => ¬bad z)).card=A.card :=
      card_filter_add_card_filter_not bad
    have hn' : 170000000000000 ≤ Affine.extraIncome H.totalDegree (Raw.index H) := by
      generalize H.totalDegree = b at hl hr ⊢
      generalize Raw.index H = u at hu hu' ⊢
      interval_cases b <;> interval_cases u <;> decide
    rw [Affine.budget,Affine.amount,hσ,if_neg (by decide : ¬30≤10),if_pos (by decide : 10<20)]
    clear * - hsum hn' hlo hbad
    omega
  rw [pderiv_map,pderiv_map]
  exact (mem_filter.mp hz).2
end Pine71.Swell
end
end UnitDuoSample

section UnitDuoStage
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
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

namespace Affine
def Stage (u f m : ℕ) (σ : Scheme) : Prop :=
  if m=0 then σ=((32,0,false),false)
  else if u=6 then ∃ q x : Bool, σ=((10,f,if q=true ∧ f=2 then x else false),q)
  else ∃ q : Bool, σ=bend7 1 q
def Firm (m b u f q a w z p l e c : ℕ) :=
  ∀ σ, Stage u f m σ → Voucher σ b u f q a w z p l e c

theorem basic_cost (b u : ℕ) : budget ((32,0,false),false) b u=extraIncome b u := by
  simp [budget]

theorem onStage (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (table : Concrete k fam jets)
    (ht : endWeight H=2)
    (hu : 6≤wt ∧ wt≤7) (hb : sz≤17)
    (hplus : extraIncome sz wt < (hits fam jets H).card)
    (hfast : m≠0 → 8≤sz ∧ (wt=7 → bw=7 ∨ tp=3 ∧ Plane.Lone (toE H) ∧ 7≤(toE H).degreeOf 1))
    (hφ : Banner.principal φ (toE H)) (hff : Fractions φ.toRingHom) :
    ∃ (σ : Scheme) (A : Finset K) (δ' : Derivation ℤ Φ Φ), Stage wt tp m σ ∧
      A⊆hits fam jets H ∧ budget σ sz wt<A.card ∧
      Highway σ φ δ' table.d (toE H) jets A sz wt := by
  by_cases hm : m=0
  · obtain ⟨δ',hd⟩ := Deck.has_shift hφ hff table.d
    exact ⟨((32,0,false),false),hits fam jets H,δ',by simp [Stage,hm],Subset.rfl,by rw [basic_cost];exact hplus,.inl ⟨rfl,rfl,hd⟩⟩
  obtain ⟨hl,hw⟩ := hfast hm
  have he : (toE H).degreeOf 3=2 := (Clipped.endWeight_eq _).symm.trans ((Clipped.base_top H).trans ht)
  have hn : pderiv 3 (pderiv 3 (toE H)) ≠ 0 := by
    rw [pderiv_map,pderiv_map]
    exact base_ne (second7_ne ht)
  have hf := hh.full
  have hp : DoubleCut.topPair (toE H)=tp := SlopeTrim.base_pair H
  rcases (show wt=6 ∨ wt=7 by omega) with hu₆|hu₇
  · rw [hu₆] at hf
    obtain ⟨fast,cut,δ',hpath⟩ := choice 10 (by decide) hp hf table hφ hff he hn hl hb (by intro _ h;omega)
    let σ : Scheme := ((10,tp,if fast=true ∧ tp=2 then cut else false),fast)
    obtain ⟨A,hA,hcard,hsecond⟩ := sample15 (σ:=σ) g hh hu.1 hu.2 ht hl hb rfl hplus
    refine ⟨σ,A,δ',?_,hA,hcard,.inr ⟨hpath,.inl hu₆,hsecond⟩⟩
    rw [Stage,if_neg hm,if_pos hu₆]
    exact ⟨fast,cut,rfl⟩
  rw [hu₇] at hf
  have pick : ∃ (fast : Bool) (δ' : Derivation ℤ Φ Φ), Path (bend7 1 fast) φ δ' table.d (toE H) sz := by
    rcases hw hu₇ with hw|⟨htp,h₁,h₂⟩
    · exact choice7 1 hw hf table hφ hff he hn hl hb
    exact choiceLone 1 h₁ (hp.trans htp) h₂ hf table hφ hff he hn hl hb
  obtain ⟨fast,δ',hpath⟩ := pick
  obtain ⟨A,hA,hcard,hsecond⟩ := sample15 (σ:=bend7 1 fast) g hh hu.1 hu.2 ht hl hb rfl hplus
  refine ⟨bend7 1 fast,A,δ',?_,hA,hcard,.inr ⟨hpath,.inr hu₇,hsecond⟩⟩
  rw [Stage,if_neg hm,if_neg (by omega : ¬wt=6)]
  exact ⟨fast,rfl⟩
end Affine
end Pine71.Swell
end
end
end UnitDuoStage

section UnitWillowLane
section BrookProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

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


def PoleShape (r f q : ℕ) :=
  ∀ i j : ℕ, 2*i+3*j=q → i+j≤f → j≤r → j=r ∧ 0 < i

theorem leadingPole (P : MvPolynomial Coord E) (hn : P≠0)
    (hp : PoleShape (endWeight P) (DoubleCut.topPair P) (Banner.width P)) :
    ∃ ν ∈ P.support, ν 3=P.degreeOf 3 ∧ 0<ν 2 := by
  obtain ⟨x,hx,he⟩ := P.support.exists_mem_eq_sup (support_nonempty.mpr hn) Banner.tail
  have he' : Banner.tail x=Banner.width P := he.symm
  rw [Banner.tail_eq] at he'
  have hf : x 2 + x 3 ≤ DoubleCut.topPair P := by
    rw [←DoubleCut.tag_eq]; exact Finset.le_sup hx
  have ht : x 3 ≤ endWeight P := by
    rw [←Clipped.tag_eq];exact Finset.le_sup hx
  have hw : endWeight P=P.degreeOf 3 := by
    rw [degreeOf_eq_sup,endWeight,weightedTotalDegree]
    exact Finset.sup_congr rfl fun y _ => Clipped.tag_eq y
  obtain ⟨h₁,h₂⟩ := hp _ _ he' hf ht
  exact ⟨x,hx,h₁.trans hw,h₂⟩

def GroveLane (b u r f q i j : ℕ) :=
  ∀ h L g, h≤1030 → (131071+h)*b≤L → i≤L → L<j → g≤u →
  (∃ a w l d c, PoleShape r f q ∧ Willow b u q a w l d c ∧
    FundsB b u a w w w u u l d c g L h) ∨
  ∃ a w z₀ p t s l d c,
    (((z₀=w ∧ p=w ∧ t=u ∧ s=u ∧ Card b u a w l d c) ∨
     (p=w ∧ t=r ∧ s=u ∧ StreamCard b u r q a w z₀ l d c)) ∧ FundsB b u a w z₀ p t s l d c g L h) ∨
     (t=r ∧ s=f ∧ Brook b u r f q a w z₀ p l d c) ∧
    FundsBF b u a w z₀ p t s l d c g L h

def GrovePlan (b u : ℕ) :=
  ∀ r f q,1≤r → 3*r≤u → 3≤q → q≤u → 2*f≤q → q≤2*f+r → q≤3*f →
    GroveLane b u r f q (131071*b) ((b+u)*178324+1)

theorem GroveLane.willow (hc : Willow b u q a w l d c)
    (hx : Bevel.Coverage b u a w w w u u l d c i j 0 u)
    (hh' : PoleShape r f q) : GroveLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  exact .inl ⟨a,w,l,d,c,hh',hc,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩

theorem GroveLane.lift (t : BrookLane b u r f q i j) : GroveLane b u r f q i j :=
  fun h L g hh hd hl hr hg => .inr (t h L g hh hd hl hr hg)

theorem GroveLane.join (p : GroveLane b u r f q i j) (h : GroveLane b u r f q j i') :
    GroveLane b u r f q i i' := by
  intro h' L g hh hd hl hr hg
  rcases lt_or_ge L j with he|he
  · exact p h' L g hh hd hl he hg
  exact h h' L g hh hd he hr hg

theorem Trace.haltGrove (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (h₅ : Raw.index H≠5) (hp : GrovePlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178315 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hspan := brook_span (toE H) hh.full.prime.ne_zero
  rw [DoubleCut.base_pair,DoubleCut.base_top] at hspan
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hchoose := hp _ _ _ hl hr hm hw hspan.1 hspan.2.1 hspan.2.2 D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoose with ⟨a,w,l,d₀,c,hshape,p,hfund⟩|⟨a,w,z₀,x,t,s,l,d₀,c,hchoice⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    have hh₀ := leadingPole (toE H) hh.full.prime.ne_zero (by
      rw [DoubleCut.base_pair,DoubleCut.base_top];exact hshape)
    exact rejectWillow hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh₀ h₅ hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateR hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlex hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr)
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (DoubleCut.roof_brook φ p.main hroof) p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

end Pine71.Swell
end
end BrookProof
end UnitWillowLane

section UnitWindCard
set_option autoImplicit false
noncomputable section
namespace Pine71.Swell
open Finset Contact Biv Clipped Koala73.Geometry.HalyardP16
open scoped Classical
variable {a b u w z r v l e c t q i j x : ℕ} {xs : List Node}


def windCheck (a w z b u r q i x c : ℕ) (xs : List Node) :=
  match (rillPlan a w z b u r q).scaled w u ((q+1)/2) 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

structure Wind (b u r q a w z l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementR r a w z b u q t*f t)≤c ∧
      ∀ t≤w,Mixed b u a w l e ((q+1)/2) t (f t)

theorem windCard (h : pageMix b u a w l e i x xs=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a ∧ 3≤q ∧ q≤u)
    (hc : windCheck a w z b u r q i x c xs=true) :
    Wind b u r q a w z l e c := by
  obtain ⟨hr,hz,hd,hu',hb,hq,hu⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',bdr u ((q+1)/2) i x xs,?_,fun t ht => bdr_mix ha'.positive (by omega) ht hc'⟩
  unfold windCheck at hc
  split at hc
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (rillPlan_sound (fits_sound ha) (fits_sound ht) hu hr hz hd hu' hb hq)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hc)

end Pine71.Swell
end
end UnitWindCard

section UnitHarvestLane
section BrookProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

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


def GardenLane (b u r f q i j : ℕ) :=
  ∀ h L g, h≤1030 → (131071+h)*b≤L → i≤L → L<j → g≤u →
  (∃ a w z₀ p l d c, Harvest.Brook b u r f q a w z₀ p l d c ∧
    FundsBF b u a w z₀ p r f l d c g L h) ∨
  (∃ a w l d c, PoleShape r f q ∧ Willow b u q a w l d c ∧
    FundsB b u a w w w u u l d c g L h) ∨
  ∃ a w z₀ p t s l d c,
    (((z₀=w ∧ p=w ∧ t=u ∧ s=u ∧ Card b u a w l d c) ∨
     (p=w ∧ t=r ∧ s=u ∧ StreamCard b u r q a w z₀ l d c)) ∧ FundsB b u a w z₀ p t s l d c g L h) ∨
     (t=r ∧ s=f ∧ Brook b u r f q a w z₀ p l d c) ∧
    FundsBF b u a w z₀ p t s l d c g L h

def GardenPlan (b u : ℕ) :=
  ∀ r f q,1≤r → 3*r≤u → 3≤q → q≤u → 2*f≤q → q≤2*f+r → q≤3*f →
    GardenLane b u r f q (131071*b) ((b+u)*178324+1)

theorem GardenLane.willow (hc : Willow b u q a w l d c)
    (hx : Bevel.Coverage b u a w w w u u l d c i j 0 u)
    (hh' : PoleShape r f q) : GardenLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  exact .inr (.inl ⟨a,w,l,d,c,hh',hc,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩)

theorem GardenLane.lift (t : BrookLane b u r f q i j) : GardenLane b u r f q i j :=
  fun h L g hh hd hl hr hg => .inr (.inr (t h L g hh hd hl hr hg))

theorem GardenLane.extra (hc : Harvest.Brook b u r f q a w z₀ p l d c)
    (hx : Bevel.CoverF b u a w z₀ p r f l d c i j 0 u) :
    GardenLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  exact .inl ⟨a,w,z₀,p,l,d,c,hc,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩

theorem GardenLane.join (p : GardenLane b u r f q i j) (h : GardenLane b u r f q j i') :
    GardenLane b u r f q i i' := by
  intro h' L g hh hd hl hr hg
  rcases lt_or_ge L j with he|he
  · exact p h' L g hh hd hl he hg
  exact h h' L g hh hd he hr hg

theorem Trace.haltGarden (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hextra : Harvest.budget H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (h₅ : Raw.index H≠5) (hp : GardenPlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178315 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hspan := brook_span (toE H) hh.full.prime.ne_zero
  rw [DoubleCut.base_pair,DoubleCut.base_top] at hspan
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hchoose := hp _ _ _ hl hr hm hw hspan.1 hspan.2.1 hspan.2.2 D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoose with ⟨a,w,z₀,x,l,d₀,c,p,hfund⟩|hchoose
  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlex hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr)
    exact Harvest.rejectB hh.full table hextra hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (DoubleCut.roof_brook φ p.main hroof) p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  rcases hchoose with ⟨a,w,l,d₀,c,hshape,p,hfund⟩|⟨a,w,z₀,x,t,s,l,d₀,c,hchoice⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    have hh₀ := leadingPole (toE H) hh.full.prime.ne_zero (by
      rw [DoubleCut.base_pair,DoubleCut.base_top];exact hshape)
    exact rejectWillow hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh₀ h₅ hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateR hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlex hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr)
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (DoubleCut.roof_brook φ p.main hroof) p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

end Pine71.Swell
end
end BrookProof
end UnitHarvestLane

section UnitWillow8x13p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x13p7k0 : List Node := [⟨775,4817358⟩,⟨1014,4894646⟩,⟨1571,5158579⟩,⟨2127,5475897⟩,⟨2870,5946964⟩,⟨2895,5963700⟩,⟨3257,5998075⟩,⟨3478,6054053⟩,⟨3774,6160814⟩,⟨4291,6413553⟩,⟨4586,6586390⟩,⟨4981,6842461⟩,⟨5670,7340130⟩,⟨6063,7645901⟩,⟨6589,8073919⟩,⟨6933,8363317⟩,⟨7796,9215411⟩,⟨8765,10192210⟩,⟨10058,11502876⟩,⟨11350,12817919⟩,⟨13074,14578011⟩,⟨16090,17665883⟩,⟨20112,21792993⟩]
theorem card_Willow8x13p7k0 : Willow 13 8 7 39500 15084 166034 357 38629488074186870782 := by
  have hp : pageMix 13 8 39500 15084 166034 357 597 4793579 ns_Willow8x13p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x13p7k0_0 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 38629488074186870782 1703923 2762857 0 8 :=
  agree (xs:=[⟨35058,532,1970964,57918460711694817,0⟩,⟨35049,515,2034315,58630779658235899,0⟩,⟨35244,516,2097667,59385645962274445,0⟩,⟨35267,503,2161018,60128306471231085,0⟩,⟨35459,504,2224370,60879849192276930,0⟩,⟨35638,504,2287721,61634857588786042,0⟩,⟨35656,492,2351072,62374093133301534,0⟩,⟨35845,493,2414423,63125883391813568,0⟩,⟨35933,493,2446099,63505550045472069,0⟩,⟨35992,491,2477775,63881965795914831,0⟩,⟨35936,481,2509450,64247278582251634,0⟩,⟨36036,482,2541126,64620529422286409,0⟩,⟨36122,482,2572802,64996693267705864,0⟩,⟨36223,483,2604478,65376230496150726,0⟩,⟨36309,483,2636153,65754595416109066,0⟩,⟨36212,471,2667829,66121791395896601,0⟩,⟨36296,471,2699505,66495753995059406,0⟩,⟨36395,472,2731181,66867931087629673,0⟩,⟨36479,472,2762856,67244106717821659,0⟩]) (by decide +kernel)

private theorem pass_Willow8x13p7k0_1 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 38629488074186870782 2762857 3364696 0 8 :=
  agree (xs:=[⟨36579,473,2794532,67622404305429356,0⟩,⟨36664,473,2826207,68005331121479328,0⟩,⟨36569,462,2857883,68371563613564237,0⟩,⟨36651,462,2889558,68743227080273948,0⟩,⟨36733,462,2921234,69117563235701442,0⟩,⟨36832,463,2952910,69493845195593547,0⟩,⟨36915,463,2984586,69875032472952834,0⟩,⟨36842,454,3016261,70243621376657934,0⟩,⟨36906,453,3047937,70617698357196759,0⟩,⟨36986,453,3079613,70988023263311119,0⟩,⟨37067,453,3111289,71365372443112595,0⟩,⟨37166,454,3142964,71745208353800211,0⟩,⟨37246,454,3174640,72120195175268844,0⟩,⟨37127,443,3206316,72491846972117185,0⟩,⟨37224,444,3237992,72864331748388658,0⟩,⟨37303,444,3269667,73237990093570299,0⟩,⟨37382,444,3301343,73614818235516638,0⟩,⟨37480,445,3333019,73992481108946324,0⟩,⟨37559,445,3364695,74370974774662636,0⟩]) (by decide +kernel)

private theorem pass_Willow8x13p7k0_2 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 38629488074186870782 3364696 3744805 0 8 :=
  agree (xs:=[⟨37445,435,3396370,74735875597402921,0⟩,⟨37523,435,3428046,75111907768673013,0⟩,⟨37620,436,3459722,75487264425260264,0⟩,⟨37697,436,3491398,75860730204027054,0⟩,⟨37775,436,3523073,76241202079240970,0⟩,⟨37651,426,3554749,76612688056874130,0⟩,⟨37747,427,3586425,76984929949580421,0⟩,⟨37823,427,3618101,77358528212038320,0⟩,⟨37920,428,3649776,77736588409186597,0⟩,⟨37996,428,3681452,78112459753203228,0⟩,⟨38072,428,3713128,78490559325865906,0⟩,⟨36639,357,3744804,78779614126229835,0⟩]) (by decide +kernel)

theorem edge_Willow8x13p7k0 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 38629488074186870782 1703923 3744805 0 8 :=
  (Coverage.join pass_Willow8x13p7k0_0 (Coverage.join pass_Willow8x13p7k0_1 pass_Willow8x13p7k0_2))
end Pine71.Bevel
end UnitWillow8x13p7

section UnitWillow8x13p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x13p8k0 : List Node := [⟨775,4817358⟩,⟨1014,4894646⟩,⟨1571,5158579⟩,⟨2127,5475897⟩,⟨2870,5946964⟩,⟨2895,5963700⟩,⟨3257,5998075⟩,⟨3478,6054053⟩,⟨3774,6160814⟩,⟨4291,6413553⟩,⟨4586,6586390⟩,⟨4981,6842461⟩,⟨5670,7340130⟩,⟨6063,7645901⟩,⟨6589,8073919⟩,⟨6933,8363317⟩,⟨7796,9215411⟩,⟨8765,10192210⟩,⟨10058,11502876⟩,⟨11350,12817919⟩,⟨13074,14578011⟩,⟨16090,17665883⟩,⟨20112,21792993⟩]
theorem card_Willow8x13p8k0 : Willow 13 8 8 39500 15084 166034 357 37226130826041380026 := by
  have hp : pageMix 13 8 39500 15084 166034 357 597 4793579 ns_Willow8x13p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x13p8k0_0 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 37226130826041380026 1703923 2889559 0 8 :=
  agree (xs:=[⟨35058,532,1970964,57918460711694817,0⟩,⟨35244,516,2097667,59385645962274445,0⟩,⟨35267,503,2161018,60128306471231085,0⟩,⟨35459,504,2224370,60879849192276930,0⟩,⟨35638,504,2287721,61634857588786042,0⟩,⟨35656,492,2351072,62374093133301534,0⟩,⟨35845,493,2414423,63125883391813568,0⟩,⟨36035,494,2477775,63886298547215998,0⟩,⟨36035,482,2509451,64616173215223525,0⟩,⟨36036,482,2541126,64620529422286409,0⟩,⟨36137,483,2572802,65000048364459422,0⟩,⟨36223,483,2604478,65376230496150726,0⟩,⟨36309,483,2636153,65754595416109066,0⟩,⟨36212,471,2667829,66121791395896601,0⟩,⟨36296,471,2699505,66495753995059406,0⟩,⟨36395,472,2731181,66867931087629673,0⟩,⟨36479,472,2762856,67244106717821659,0⟩,⟨36579,473,2794532,67622404305429356,0⟩,⟨36664,473,2826207,68005331121479328,0⟩,⟨36569,462,2857883,68371563613564237,0⟩,⟨36651,462,2889558,68743227080273948,0⟩]) (by decide +kernel)

private theorem pass_Willow8x13p8k0_1 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 37226130826041380026 2889559 3491399 0 8 :=
  agree (xs:=[⟨36733,462,2921234,69117563235701442,0⟩,⟨36832,463,2952910,69493845195593547,0⟩,⟨36915,463,2984586,69875032472952834,0⟩,⟨36842,454,3016261,70243621376657934,0⟩,⟨36906,453,3047937,70617698357196759,0⟩,⟨36986,453,3079613,70988023263311119,0⟩,⟨37067,453,3111289,71365372443112595,0⟩,⟨37166,454,3142964,71745208353800211,0⟩,⟨37246,454,3174640,72120195175268844,0⟩,⟨37127,443,3206316,72491846972117185,0⟩,⟨37224,444,3237992,72864331748388658,0⟩,⟨37303,444,3269667,73237990093570299,0⟩,⟨37382,444,3301343,73614818235516638,0⟩,⟨37480,445,3333019,73992481108946324,0⟩,⟨37559,445,3364695,74370974774662636,0⟩,⟨37445,435,3396370,74735875597402921,0⟩,⟨37523,435,3428046,75111907768673013,0⟩,⟨37620,436,3459722,75487264425260264,0⟩,⟨37697,436,3491398,75860730204027054,0⟩]) (by decide +kernel)

private theorem pass_Willow8x13p8k0_2 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 37226130826041380026 3491399 3744805 0 8 :=
  agree (xs:=[⟨37775,436,3523073,76241202079240970,0⟩,⟨37651,426,3554749,76612688056874130,0⟩,⟨37747,427,3586425,76984929949580421,0⟩,⟨37823,427,3618101,77358528212038320,0⟩,⟨37920,428,3649776,77736588409186597,0⟩,⟨37996,428,3681452,78112459753203228,0⟩,⟨38072,428,3713128,78490559325865906,0⟩,⟨36639,357,3744804,78779614126229835,0⟩]) (by decide +kernel)

theorem edge_Willow8x13p8k0 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 37226130826041380026 1703923 3744805 0 8 :=
  (Coverage.join pass_Willow8x13p8k0_0 (Coverage.join pass_Willow8x13p8k0_1 pass_Willow8x13p8k0_2))
end Pine71.Bevel
end UnitWillow8x13p8

section UnitWillow8x14p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x14p7k0 : List Node := [⟨800,4967004⟩,⟨1046,5046644⟩,⟨1620,5318613⟩,⟨2193,5645563⟩,⟨2959,6131115⟩,⟨2985,6149100⟩,⟨3352,6182518⟩,⟨3577,6238767⟩,⟨3877,6345737⟩,⟨4402,6599895⟩,⟨4702,6774223⟩,⟨5102,7031642⟩,⟨5501,7311144⟩,⟨6035,7712826⟩,⟨6635,8193070⟩,⟨6735,8275535⟩,⟨7961,9483920⟩,⟨8945,10473220⟩,⟨10258,11801564⟩,⟨11570,13135034⟩,⟨13321,14920776⟩,⟨16384,18054490⟩,⟨20468,22243321⟩]
theorem card_Willow8x14p7k0 : Willow 14 8 7 39500 15351 162523 353 41808301852160974003 := by
  have hp : pageMix 14 8 39500 15351 162523 353 616 4942273 ns_Willow8x14p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x14p7k0_0 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 41808301852160974003 1834994 3080789 0 8 :=
  agree (xs:=[⟨35070,531,1979137,60009967389747437,0⟩,⟨35445,530,2108860,61645718401140701,0⟩,⟨35389,510,2173655,62406291984556592,0⟩,⟨35575,510,2238450,63212807028882437,0⟩,⟨35774,511,2303245,64026821905519405,0⟩,⟨35797,499,2368041,64814979204569161,0⟩,⟨35979,499,2432836,65623038852419560,0⟩,⟨36175,500,2497631,66438592720293851,0⟩,⟨36181,488,2562426,67222772818817192,0⟩,⟨36374,489,2627222,68034022575528392,0⟩,⟨36396,479,2659620,68822366714709542,0⟩,⟨36398,479,2692017,68831561282774473,0⟩,⟨36557,478,2756812,69633668311017888,0⟩,⟨36747,479,2821607,70444711177751695,0⟩,⟨36639,467,2854005,70837720188539787,0⟩,⟨36724,467,2886403,71236965647825867,0⟩,⟨36909,468,2918801,72034032168664280,0⟩,⟨36911,468,2951198,72043545128516509,0⟩,⟨36996,468,2983595,72448367437037287,0⟩,⟨36978,462,3015993,72849425562065050,0⟩,⟨36993,458,3048390,73246680109982689,0⟩,⟨37076,458,3080788,73644895810683990,0⟩]) (by decide +kernel)

private theorem pass_Willow8x14p7k0_1 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 41808301852160974003 3080789 3696344 0 8 :=
  agree (xs:=[⟨37160,458,3113186,74050847986134372,0⟩,⟨37261,459,3145584,74453847889589527,0⟩,⟨37345,459,3177981,74862622282074853,0⟩,⟨37227,448,3210379,75252870185244233,0⟩,⟨37327,449,3242776,75653792565562174,0⟩,⟨37409,449,3275174,76055640417527028,0⟩,⟨37491,449,3307571,76461273872873774,0⟩,⟨37592,450,3339969,76867925954565259,0⟩,⟨37539,443,3372367,77265551805371089,0⟩,⟨37562,440,3404765,77664054619909319,0⟩,⟨37642,440,3437162,78063430230275949,0⟩,⟨37722,440,3469560,78466236654096214,0⟩,⟨37822,441,3501957,78870386617717814,0⟩,⟨37882,440,3534355,79275410291779414,0⟩,⟨37780,431,3566752,79671145411254733,0⟩,⟨37859,431,3599150,80073641055817382,0⟩,⟨37958,432,3631548,80475278138246200,0⟩,⟨38036,432,3663946,80875425250465169,0⟩,⟨38136,433,3696343,81282749692343259,0⟩]) (by decide +kernel)

private theorem pass_Willow8x14p7k0_2 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 41808301852160974003 3696344 3923129 0 8 :=
  agree (xs:=[⟨38024,424,3728741,81680504380877219,0⟩,⟨38080,423,3761139,82079087111137828,0⟩,⟨38157,423,3793537,82480242477169756,0⟩,⟨38256,424,3825934,82883820240896458,0⟩,⟨38333,424,3858332,83287740244071043,0⟩,⟨38410,424,3890730,83692679128836285,0⟩,⟨36907,353,3923128,84003490030082751,0⟩]) (by decide +kernel)

theorem edge_Willow8x14p7k0 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 41808301852160974003 1834994 3923129 0 8 :=
  (Coverage.join pass_Willow8x14p7k0_0 (Coverage.join pass_Willow8x14p7k0_1 pass_Willow8x14p7k0_2))
end Pine71.Bevel
end UnitWillow8x14p7

section UnitWillow8x14p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x14p8k0 : List Node := [⟨800,4967004⟩,⟨1046,5046644⟩,⟨1620,5318613⟩,⟨2193,5645563⟩,⟨2959,6131115⟩,⟨2985,6149100⟩,⟨3352,6182518⟩,⟨3577,6238767⟩,⟨3877,6345737⟩,⟨4402,6599895⟩,⟨4702,6774223⟩,⟨5102,7031642⟩,⟨5501,7311144⟩,⟨6035,7712826⟩,⟨6635,8193070⟩,⟨6735,8275535⟩,⟨7961,9483920⟩,⟨8945,10473220⟩,⟨10258,11801564⟩,⟨11570,13135034⟩,⟨13321,14920776⟩,⟨16384,18054490⟩,⟨20468,22243321⟩]
theorem card_Willow8x14p8k0 : Willow 14 8 8 39500 15351 162523 353 40331078737248258755 := by
  have hp : pageMix 14 8 39500 15351 162523 353 616 4942273 ns_Willow8x14p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x14p8k0_0 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 40331078737248258755 1834994 3210380 0 8 :=
  agree (xs:=[⟨35457,531,2108860,61649984771724059,0⟩,⟨35389,510,2173655,62406291984556592,0⟩,⟨35575,510,2238450,63212807028882437,0⟩,⟨35774,511,2303245,64026821905519405,0⟩,⟨35797,499,2368041,64814979204569161,0⟩,⟨35979,499,2432836,65623038852419560,0⟩,⟨36175,500,2497631,66438592720293851,0⟩,⟨36181,488,2562426,67222772818817192,0⟩,⟨36374,489,2627222,68034022575528392,0⟩,⟨36398,479,2692017,68831561282774473,0⟩,⟨36557,478,2756812,69633668311017888,0⟩,⟨36747,479,2821607,70444711177751695,0⟩,⟨36724,467,2886403,71236965647825867,0⟩,⟨36911,468,2951198,72043545128516509,0⟩,⟨37097,469,2983596,72849425562065050,0⟩,⟨37099,469,3015993,72858986629038777,0⟩,⟨37076,458,3080788,73644895810683990,0⟩,⟨37261,459,3145584,74453847889589527,0⟩,⟨37345,459,3177981,74862622282074853,0⟩,⟨37227,448,3210379,75252870185244233,0⟩]) (by decide +kernel)

private theorem pass_Willow8x14p8k0_1 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 40331078737248258755 3210380 3858333 0 8 :=
  agree (xs:=[⟨37327,449,3242777,75653792565562174,0⟩,⟨37409,449,3275174,76055640417527028,0⟩,⟨37491,449,3307571,76461273872873774,0⟩,⟨37592,450,3339969,76867925954565259,0⟩,⟨37539,443,3372367,77265551805371089,0⟩,⟨37562,440,3404765,77664054619909319,0⟩,⟨37642,440,3437162,78063430230275949,0⟩,⟨37722,440,3469560,78466236654096214,0⟩,⟨37822,441,3501957,78870386617717814,0⟩,⟨37882,440,3534355,79275410291779414,0⟩,⟨37780,431,3566752,79671145411254733,0⟩,⟨37859,431,3599150,80073641055817382,0⟩,⟨37958,432,3631548,80475278138246200,0⟩,⟨38036,432,3663946,80875425250465169,0⟩,⟨38136,433,3696343,81282749692343259,0⟩,⟨38024,424,3728741,81680504380877219,0⟩,⟨38080,423,3761139,82079087111137828,0⟩,⟨38157,423,3793537,82480242477169756,0⟩,⟨38256,424,3825934,82883820240896458,0⟩,⟨38333,424,3858332,83287740244071043,0⟩]) (by decide +kernel)

private theorem pass_Willow8x14p8k0_2 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 40331078737248258755 3858333 3923129 0 8 :=
  agree (xs:=[⟨38410,424,3890730,83692679128836285,0⟩,⟨36907,353,3923128,84003490030082751,0⟩]) (by decide +kernel)

theorem edge_Willow8x14p8k0 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 40331078737248258755 1834994 3923129 0 8 :=
  (Coverage.join pass_Willow8x14p8k0_0 (Coverage.join pass_Willow8x14p8k0_1 pass_Willow8x14p8k0_2))
end Pine71.Bevel
end UnitWillow8x14p8

section UnitWillow8x16p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x16p7k0 : List Node := [⟨779,4839335⟩,⟨1019,4916987⟩,⟨1578,5181815⟩,⟨2137,5500772⟩,⟨2883,5973656⟩,⟨2908,5990480⟩,⟨3293,6029273⟩,⟨3527,6091453⟩,⟨3840,6209015⟩,⟨4387,6485400⟩,⟨4700,6673988⟩,⟨5118,6951727⟩,⟨5665,7349742⟩,⟨6396,7926458⟩,⟨6639,8127072⟩,⟨8100,9584628⟩,⟨9126,10618679⟩,⟨10495,12006282⟩,⟨11864,13399689⟩,⟨13690,15263964⟩,⟨16885,18535231⟩,⟨18710,20407020⟩,⟨21145,22906728⟩]
theorem card_Willow8x16p7k0 : Willow 16 8 7 39500 15859 174783 344 46316286844596660638 := by
  have hp : pageMix 16 8 39500 15859 174783 344 600 4815342 ns_Willow8x16p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x16p7k0_0 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 46316286844596660638 2097136 3670629 0 8 :=
  agree (xs:=[⟨36197,525,2384651,69463386342822350,0⟩,⟨36409,512,2520017,71269651260750371,0⟩,⟨36412,499,2587700,72161187685533471,0⟩,⟨36616,500,2655383,73082616465233928,0⟩,⟨36620,488,2723066,73985669828651121,0⟩,⟨36806,488,2790749,74906169476347938,0⟩,⟨37008,489,2858432,75835643493324607,0⟩,⟨37010,478,2926115,76730074577967084,0⟩,⟨37192,478,2993798,77652496047698717,0⟩,⟨37182,467,3061481,78557689142006541,0⟩,⟨37378,468,3129164,79477890058219120,0⟩,⟨37574,469,3196847,80403582271686506,0⟩,⟨37548,458,3264530,81303268568531840,0⟩,⟨37741,459,3332213,82223129235399197,0⟩,⟨37838,455,3399896,83142695813462876,0⟩,⟨37893,449,3467579,84046258949445945,0⟩,⟨38084,450,3535262,84970884139983027,0⟩,⟨38030,439,3602945,85874421653731925,0⟩,⟨38218,440,3670628,86793841599593300,0⟩]) (by decide +kernel)

private theorem pass_Willow8x16p7k0_1 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 46316286844596660638 3670629 4279777 0 8 :=
  agree (xs:=[⟨38385,440,3738311,87717292761209471,0⟩,⟨38358,431,3805994,88617955834412208,0⟩,⟨38544,432,3873677,89540013725397918,0⟩,⟨38507,423,3941360,90448924989160860,0⟩,⟨38691,424,4009043,91367161328231194,0⟩,⟨38875,425,4076726,92289046867360305,0⟩,⟨38802,415,4144409,93192891052941322,0⟩,⟨38984,416,4212092,94113451122485091,0⟩,⟨39166,417,4279776,95038427480136710,0⟩]) (by decide +kernel)

theorem edge_Willow8x16p7k0 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 46316286844596660638 2097136 4279777 0 8 :=
  (Coverage.join pass_Willow8x16p7k0_0 pass_Willow8x16p7k0_1)
end Pine71.Bevel
end UnitWillow8x16p7

section UnitWillow8x16p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x16p8k0 : List Node := [⟨779,4839335⟩,⟨1019,4916987⟩,⟨1578,5181815⟩,⟨2137,5500772⟩,⟨2883,5973656⟩,⟨2908,5990480⟩,⟨3293,6029273⟩,⟨3527,6091453⟩,⟨3840,6209015⟩,⟨4387,6485400⟩,⟨4700,6673988⟩,⟨5118,6951727⟩,⟨5665,7349742⟩,⟨6396,7926458⟩,⟨6639,8127072⟩,⟨8100,9584628⟩,⟨9126,10618679⟩,⟨10495,12006282⟩,⟨11864,13399689⟩,⟨13690,15263964⟩,⟨16885,18535231⟩,⟨18710,20407020⟩,⟨21145,22906728⟩]
theorem card_Willow8x16p8k0 : Willow 16 8 8 39500 15859 174783 344 44637786213745815972 := by
  have hp : pageMix 16 8 39500 15859 174783 344 600 4815342 ns_Willow8x16p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x16p8k0_0 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 44637786213745815972 2097136 3738312 0 8 :=
  agree (xs:=[⟨36197,525,2384651,69463386342822350,0⟩,⟨36409,512,2520017,71269651260750371,0⟩,⟨36616,500,2655383,73082616465233928,0⟩,⟨36620,488,2723066,73985669828651121,0⟩,⟨36806,488,2790749,74906169476347938,0⟩,⟨37008,489,2858432,75835643493324607,0⟩,⟨37010,478,2926115,76730074577967084,0⟩,⟨37192,478,2993798,77652496047698717,0⟩,⟨37182,467,3061481,78557689142006541,0⟩,⟨37378,468,3129164,79477890058219120,0⟩,⟨37574,469,3196847,80403582271686506,0⟩,⟨37548,458,3264530,81303268568531840,0⟩,⟨37741,459,3332213,82223129235399197,0⟩,⟨37838,455,3399896,83142695813462876,0⟩,⟨37893,449,3467579,84046258949445945,0⟩,⟨38084,450,3535262,84970884139983027,0⟩,⟨38030,439,3602945,85874421653731925,0⟩,⟨38218,440,3670628,86793841599593300,0⟩,⟨38385,440,3738311,87717292761209471,0⟩]) (by decide +kernel)

private theorem pass_Willow8x16p8k0_1 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 44637786213745815972 3738312 4279777 0 8 :=
  agree (xs:=[⟨38358,431,3805994,88617955834412208,0⟩,⟨38544,432,3873677,89540013725397918,0⟩,⟨38507,423,3941360,90448924989160860,0⟩,⟨38691,424,4009043,91367161328231194,0⟩,⟨38875,425,4076726,92289046867360305,0⟩,⟨38802,415,4144409,93192891052941322,0⟩,⟨38984,416,4212092,94113451122485091,0⟩,⟨39166,417,4279776,95038427480136710,0⟩]) (by decide +kernel)

theorem edge_Willow8x16p8k0 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 44637786213745815972 2097136 4279777 0 8 :=
  (Coverage.join pass_Willow8x16p8k0_0 pass_Willow8x16p8k0_1)
end Pine71.Bevel
end UnitWillow8x16p8

section UnitWillow8x17p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x17p7k0 : List Node := [⟨802,4980531⟩,⟨1049,5060468⟩,⟨1624,5332842⟩,⟨2199,5660860⟩,⟨2967,6147608⟩,⟨2993,6165580⟩,⟨3384,6203767⟩,⟨3623,6266662⟩,⟨3942,6385548⟩,⟨4499,6665183⟩,⟨4817,6855717⟩,⟨5243,7137374⟩,⟨5800,7540975⟩,⟨6544,8125917⟩,⟨7287,8832190⟩,⟨8279,9823248⟩,⟨9324,10875452⟩,⟨10718,12287403⟩,⟨12111,13704496⟩,⟨13970,15601721⟩,⟨17222,18930461⟩,⟨19081,20836759⟩,⟨21560,23381256⟩]
theorem card_Willow8x17p7k0 : Willow 17 8 7 39500 16170 172111 350 50301898848820459928 := by
  have hp : pageMix 17 8 39500 16170 172111 350 618 4955783 ns_Willow8x17p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x17p7k0_0 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 50301898848820459928 2228207 3905085 0 8 :=
  agree (xs:=[⟨36603,525,2522546,74214458835844293,0⟩,⟨36722,506,2660800,76120734795346694,0⟩,⟨36940,495,2799054,78082608366949883,0⟩,⟨37132,495,2868180,79079223543654463,0⟩,⟨37123,483,2937307,80037647002303579,0⟩,⟨37328,484,3006434,81033709533815379,0⟩,⟨37306,472,3075561,82004358511322828,0⟩,⟨37507,473,3144688,82991715729575319,0⟩,⟨37709,474,3213815,83989744540198464,0⟩,⟨37688,463,3282942,84954759869899680,0⟩,⟨37887,464,3352069,85948488338829779,0⟩,⟨37853,453,3421195,86919515794719567,0⟩,⟨38049,454,3490322,87907333330507993,0⟩,⟨38246,455,3559449,88906794812857243,0⟩,⟨38216,445,3628576,89871185725479380,0⟩,⟨38410,446,3697703,90862747614331728,0⟩,⟨38348,435,3766830,91836555946691945,0⟩,⟨38539,436,3835957,92823390342765468,0⟩,⟨38731,437,3905084,93821256973544316,0⟩]) (by decide +kernel)

private theorem pass_Willow8x17p7k0_1 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 50301898848820459928 3905085 4458101 0 8 :=
  agree (xs:=[⟨38675,427,3974211,94788539155269124,0⟩,⟨38864,428,4043338,95779460079473075,0⟩,⟨38983,426,4112465,96768398819420824,0⟩,⟨39007,420,4181592,97743180338860459,0⟩,⟨39194,421,4250719,98734453484825732,0⟩,⟨39137,412,4319846,99706976005933585,0⟩,⟨39297,412,4388973,100692554359457587,0⟩,⟨39457,412,4458100,101687225174940227,0⟩]) (by decide +kernel)

theorem edge_Willow8x17p7k0 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 50301898848820459928 2228207 4458101 0 8 :=
  (Coverage.join pass_Willow8x17p7k0_0 pass_Willow8x17p7k0_1)
end Pine71.Bevel
end UnitWillow8x17p7

section UnitWillow8x17p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x17p8k0 : List Node := [⟨802,4980531⟩,⟨1049,5060468⟩,⟨1624,5332842⟩,⟨2199,5660860⟩,⟨2967,6147608⟩,⟨2993,6165580⟩,⟨3384,6203767⟩,⟨3623,6266662⟩,⟨3942,6385548⟩,⟨4499,6665183⟩,⟨4817,6855717⟩,⟨5243,7137374⟩,⟨5800,7540975⟩,⟨6544,8125917⟩,⟨7287,8832190⟩,⟨8279,9823248⟩,⟨9324,10875452⟩,⟨10718,12287403⟩,⟨12111,13704496⟩,⟨13970,15601721⟩,⟨17222,18930461⟩,⟨19081,20836759⟩,⟨21560,23381256⟩]
theorem card_Willow8x17p8k0 : Willow 17 8 8 39500 16170 172111 350 48535176760725796458 := by
  have hp : pageMix 17 8 39500 16170 172111 350 618 4955783 ns_Willow8x17p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x17p8k0_0 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 48535176760725796458 2228207 3974212 0 8 :=
  agree (xs:=[⟨36603,525,2522546,74214458835844293,0⟩,⟨36722,506,2660800,76120734795346694,0⟩,⟨36940,495,2799054,78082608366949883,0⟩,⟨36952,484,2868181,79058354555798724,0⟩,⟨37140,484,2937307,80041944568922316,0⟩,⟨37328,484,3006434,81033709533815379,0⟩,⟨37306,472,3075561,82004358511322828,0⟩,⟨37507,473,3144688,82991715729575319,0⟩,⟨37709,474,3213815,83989744540198464,0⟩,⟨37688,463,3282942,84954759869899680,0⟩,⟨37887,464,3352069,85948488338829779,0⟩,⟨37853,453,3421195,86919515794719567,0⟩,⟨38049,454,3490322,87907333330507993,0⟩,⟨38246,455,3559449,88906794812857243,0⟩,⟨38216,445,3628576,89871185725479380,0⟩,⟨38410,446,3697703,90862747614331728,0⟩,⟨38348,435,3766830,91836555946691945,0⟩,⟨38539,436,3835957,92823390342765468,0⟩,⟨38731,437,3905084,93821256973544316,0⟩,⟨38675,427,3974211,94788539155269124,0⟩]) (by decide +kernel)

private theorem pass_Willow8x17p8k0_1 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 48535176760725796458 3974212 4458101 0 8 :=
  agree (xs:=[⟨38864,428,4043338,95779460079473075,0⟩,⟨38983,426,4112465,96768398819420824,0⟩,⟨39007,420,4181592,97743180338860459,0⟩,⟨39194,421,4250719,98734453484825732,0⟩,⟨39137,412,4319846,99706976005933585,0⟩,⟨39297,412,4388973,100692554359457587,0⟩,⟨39457,412,4458100,101687225174940227,0⟩]) (by decide +kernel)

theorem edge_Willow8x17p8k0 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 48535176760725796458 2228207 4458101 0 8 :=
  (Coverage.join pass_Willow8x17p8k0_0 pass_Willow8x17p8k0_1)
end Pine71.Bevel
end UnitWillow8x17p8

section UnitWillow8x20p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x20p7k0 : List Node := [⟨929,5769600⟩,⟨1215,5862022⟩,⟨1881,6177150⟩,⟨2547,6556745⟩,⟨3436,7119767⟩,⟨3466,7139960⟩,⟨3685,7148445⟩,⟨4018,7207526⟩,⟨4350,7310005⟩,⟨4794,7499372⟩,⟨5376,7815375⟩,⟨5814,8146178⟩,⟨6396,8670567⟩,⟨7173,9395283⟩,⟨7950,10138663⟩,⟨8986,11148649⟩,⟨10078,12228484⟩,⟨11534,13683779⟩,⟨12990,15150532⟩,⟨14933,17119186⟩,⟨18332,20581439⟩,⟨20274,22565954⟩,⟨22864,25217165⟩]
theorem card_Willow8x20p7k0 : Willow 20 8 7 39500 17148 144645 336 67636540973421166098 := by
  have hp : pageMix 20 8 39500 17148 144645 336 716 5741013 ns_Willow8x20p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x20p7k0_0 : Coverage 20 8 39500 17148 17148 17148 8 8 144645 336 67636540973421166098 2621420 4993073 0 8 :=
  agree (xs:=[⟨37654,515,2936233,90474753784716211,0⟩,⟨37851,502,3083150,92886230087309149,0⟩,⟨38063,491,3230067,95309410551478367,0⟩,⟨38257,480,3376984,97734253840275996,0⟩,⟨38433,469,3523901,100159914413850877,0⟩,⟨38612,459,3670818,102594149991564882,0⟩,⟨39034,461,3817735,105078088117864773,0⟩,⟨39212,452,3964652,107502378130201849,0⟩,⟨39352,442,4111569,109924380292768469,0⟩,⟨39500,433,4258486,112353805437772899,0⟩,⟨39633,424,4405403,114784412965065419,0⟩,⟨39776,416,4552320,117213851696260202,0⟩,⟨40173,418,4699237,119695801267195012,0⟩,⟨40299,410,4846154,122122740658061852,0⟩,⟨40411,402,4993072,124545124993619150,0⟩]) (by decide +kernel)

theorem edge_Willow8x20p7k0 : Coverage 20 8 39500 17148 17148 17148 8 8 144645 336 67636540973421166098 2621420 4993073 0 8 :=
  pass_Willow8x20p7k0_0
end Pine71.Bevel
end UnitWillow8x20p7

section UnitWillow8x20p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x20p8k0 : List Node := [⟨929,5769600⟩,⟨1215,5862022⟩,⟨1881,6177150⟩,⟨2547,6556745⟩,⟨3436,7119767⟩,⟨3466,7139960⟩,⟨3685,7148445⟩,⟨4018,7207526⟩,⟨4350,7310005⟩,⟨4794,7499372⟩,⟨5376,7815375⟩,⟨5814,8146178⟩,⟨6396,8670567⟩,⟨7173,9395283⟩,⟨7950,10138663⟩,⟨8986,11148649⟩,⟨10078,12228484⟩,⟨11534,13683779⟩,⟨12990,15150532⟩,⟨14933,17119186⟩,⟨18332,20581439⟩,⟨20274,22565954⟩,⟨22864,25217165⟩]
theorem card_Willow8x20p8k0 : Willow 20 8 8 39500 17148 144645 336 65538033980760228509 := by
  have hp : pageMix 20 8 39500 17148 144645 336 716 5741013 ns_Willow8x20p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x20p8k0_0 : Coverage 20 8 39500 17148 17148 17148 8 8 144645 336 65538033980760228509 2621420 4993073 0 8 :=
  agree (xs:=[⟨37654,515,2936233,90474753784716211,0⟩,⟨37851,502,3083150,92886230087309149,0⟩,⟨38063,491,3230067,95309410551478367,0⟩,⟨38257,480,3376984,97734253840275996,0⟩,⟨38433,469,3523901,100159914413850877,0⟩,⟨38612,459,3670818,102594149991564882,0⟩,⟨39034,461,3817735,105078088117864773,0⟩,⟨39212,452,3964652,107502378130201849,0⟩,⟨39352,442,4111569,109924380292768469,0⟩,⟨39500,433,4258486,112353805437772899,0⟩,⟨39633,424,4405403,114784412965065419,0⟩,⟨39776,416,4552320,117213851696260202,0⟩,⟨40173,418,4699237,119695801267195012,0⟩,⟨40299,410,4846154,122122740658061852,0⟩,⟨40411,402,4993072,124545124993619150,0⟩]) (by decide +kernel)

theorem edge_Willow8x20p8k0 : Coverage 20 8 39500 17148 17148 17148 8 8 144645 336 65538033980760228509 2621420 4993073 0 8 :=
  pass_Willow8x20p8k0_0
end Pine71.Bevel
end UnitWillow8x20p8

section UnitWillow8x15p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x15p7k0 : List Node := [⟨762,4730486⟩,⟨996,4806259⟩,⟨1543,5065483⟩,⟨2089,5377098⟩,⟨2818,5839270⟩,⟨2843,5856580⟩,⟨3222,5894422⟩,⟨3453,5956252⟩,⟨3761,6072656⟩,⟨4300,6346352⟩,⟨4608,6532697⟩,⟨5020,6807436⟩,⟨5328,7028166⟩,⟨5739,7339095⟩,⟨6150,7665279⟩,⟨6698,8119017⟩,⟨7958,9359224⟩,⟨8969,10380141⟩,⟨10318,11749423⟩,⟨11666,13122894⟩,⟨13465,14961022⟩,⟨16612,18184819⟩,⟨20809,22493056⟩]
theorem card_Willow8x15p7k0 : Willow 15 8 7 39500 15607 179725 349 43124691483367768560 := by
  have hp : pageMix 15 8 39500 15607 179725 349 587 4706893 ns_Willow8x15p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x15p7k0_0 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 43124691483367768560 1966065 3505299 0 8 :=
  agree (xs:=[⟨35842,529,2246755,65480732911500190,0⟩,⟨36086,518,2379233,67181510077131307,0⟩,⟨36097,505,2445472,68007823341613073,0⟩,⟨36285,505,2511712,68879482778457827,0⟩,⟨36311,494,2577951,69719018188291907,0⟩,⟨36495,494,2644190,70585250498907757,0⟩,⟨36509,483,2710429,71434958531563715,0⟩,⟨36689,483,2776668,72295661884247326,0⟩,⟨36885,484,2842907,73165288127342626,0⟩,⟨36883,473,2909146,74010451081443237,0⟩,⟨37059,473,2975385,74872521504676104,0⟩,⟨37252,474,3041625,75742299763534536,0⟩,⟨37234,463,3107864,76581706957352016,0⟩,⟨37424,464,3174103,77446342533640625,0⟩,⟨37394,453,3240342,78295022491306634,0⟩,⟨37582,454,3306581,79158136365492469,0⟩,⟨37770,455,3372820,80026414453072371,0⟩,⟨37724,444,3439059,80868749832998671,0⟩,⟨37929,446,3505298,81733513942648071,0⟩]) (by decide +kernel)

private theorem pass_Willow8x15p7k0_1 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 43124691483367768560 3505299 4101453 0 8 :=
  agree (xs:=[⟨38095,446,3571538,82601872839003088,0⟩,⟨38055,436,3637777,83445143858183748,0⟩,⟨38238,437,3704016,84309222078776541,0⟩,⟨38187,427,3770255,85160981979754289,0⟩,⟨38368,428,3836495,86022038068063400,0⟩,⟨38549,429,3902734,86887721246389728,0⟩,⟨38506,420,3968973,87734957756319654,0⟩,⟨38685,421,4035212,88596441225106401,0⟩,⟨38842,421,4101452,89465587470259727,0⟩]) (by decide +kernel)

theorem edge_Willow8x15p7k0 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 43124691483367768560 1966065 4101453 0 8 :=
  (Coverage.join pass_Willow8x15p7k0_0 pass_Willow8x15p7k0_1)
end Pine71.Bevel
end UnitWillow8x15p7

section UnitWillow8x15p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x15p8k0 : List Node := [⟨762,4730486⟩,⟨996,4806259⟩,⟨1543,5065483⟩,⟨2089,5377098⟩,⟨2818,5839270⟩,⟨2843,5856580⟩,⟨3222,5894422⟩,⟨3453,5956252⟩,⟨3761,6072656⟩,⟨4300,6346352⟩,⟨4608,6532697⟩,⟨5020,6807436⟩,⟨5328,7028166⟩,⟨5739,7339095⟩,⟨6150,7665279⟩,⟨6698,8119017⟩,⟨7958,9359224⟩,⟨8969,10380141⟩,⟨10318,11749423⟩,⟨11666,13122894⟩,⟨13465,14961022⟩,⟨16612,18184819⟩,⟨20809,22493056⟩]
theorem card_Willow8x15p8k0 : Willow 15 8 8 39500 15607 179725 349 41526950039623497572 := by
  have hp : pageMix 15 8 39500 15607 179725 349 587 4706893 ns_Willow8x15p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x15p8k0_0 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 41526950039623497572 1966065 3505299 0 8 :=
  agree (xs:=[⟨35842,529,2246755,65480732911500190,0⟩,⟨36086,518,2379233,67181510077131307,0⟩,⟨36097,505,2445472,68007823341613073,0⟩,⟨36285,505,2511712,68879482778457827,0⟩,⟨36311,494,2577951,69719018188291907,0⟩,⟨36495,494,2644190,70585250498907757,0⟩,⟨36509,483,2710429,71434958531563715,0⟩,⟨36689,483,2776668,72295661884247326,0⟩,⟨36885,484,2842907,73165288127342626,0⟩,⟨36883,473,2909146,74010451081443237,0⟩,⟨37059,473,2975385,74872521504676104,0⟩,⟨37252,474,3041625,75742299763534536,0⟩,⟨37234,463,3107864,76581706957352016,0⟩,⟨37424,464,3174103,77446342533640625,0⟩,⟨37394,453,3240342,78295022491306634,0⟩,⟨37582,454,3306581,79158136365492469,0⟩,⟨37770,455,3372820,80026414453072371,0⟩,⟨37724,444,3439059,80868749832998671,0⟩,⟨37929,446,3505298,81733513942648071,0⟩]) (by decide +kernel)

private theorem pass_Willow8x15p8k0_1 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 41526950039623497572 3505299 4101453 0 8 :=
  agree (xs:=[⟨38095,446,3571538,82601872839003088,0⟩,⟨38055,436,3637777,83445143858183748,0⟩,⟨38238,437,3704016,84309222078776541,0⟩,⟨38187,427,3770255,85160981979754289,0⟩,⟨38368,428,3836495,86022038068063400,0⟩,⟨38549,429,3902734,86887721246389728,0⟩,⟨38506,420,3968973,87734957756319654,0⟩,⟨38685,421,4035212,88596441225106401,0⟩,⟨38842,421,4101452,89465587470259727,0⟩]) (by decide +kernel)

theorem edge_Willow8x15p8k0 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 41526950039623497572 1966065 4101453 0 8 :=
  (Coverage.join pass_Willow8x15p8k0_0 pass_Willow8x15p8k0_1)
end Pine71.Bevel
end UnitWillow8x15p8
