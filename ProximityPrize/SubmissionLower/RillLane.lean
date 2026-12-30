import ProximityPrize.SubmissionLower.BevelTangent
import ProximityPrize.SubmissionLower.BevelRank
import ProximityPrize.SubmissionLower.BevelQuartic
import ProximityPrize.SubmissionLower.RillMeter
import ProximityPrize.SubmissionLower.TimberPrice
import ProximityPrize.SubmissionLower.Slateord9_17
import ProximityPrize.SubmissionLower.GlenRapid
import ProximityPrize.SubmissionLower.DuoVoucher
import ProximityPrize.SubmissionLower.AffineRadical
import ProximityPrize.SubmissionLower.LinearGraph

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

variable {z₀ i' : ℕ}

def RillLane (b u r i j : ℕ) :=
  ∀ h L g, h≤1049 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
  have hd : d≤132120 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178324 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  obtain ⟨a,w,z₀,t,l,d₀,c,hchoice,hfund⟩ := hp _ hl hr D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le hL) (by omega)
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

end Aster71.Swell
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

variable {f z₀ i' : ℕ}


def BrookLane (b u r f q i j : ℕ) :=
  ∀ h L g, h≤1049 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
  have hd : d≤132120 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178324 := by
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
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le hL) (by omega)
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

end Aster71.Swell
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

variable {f z₀ i' : ℕ}


def ShoreLane (b u r f q i j : ℕ) :=
  ∀ h L g, h≤1049 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
  have hd : d≤132120 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178324 := by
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
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le hL) (by omega)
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

end Aster71.Swell
end
end BrookProof
end UnitShoreLane

section UnitDuoSample
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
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



local notation "pd" => MvPolynomial.pderiv

open Aster71.Contact.Triple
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
end Aster71.Swell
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
namespace Aster71.Swell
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
end Aster71.Swell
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
  ∀ h L g, h≤1049 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
  have hd : d≤132120 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178324 := by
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
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le hL) (by omega)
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

end Aster71.Swell
end
end BrookProof
end UnitWillowLane

section UnitWindCard
set_option autoImplicit false
noncomputable section
namespace Aster71.Swell
open Finset Contact Biv Clipped Koala73.Geometry.Halyard71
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

end Aster71.Swell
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

variable {f z₀ i' : ℕ}


def GardenLane (b u r f q i j : ℕ) :=
  ∀ h L g, h≤1049 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
  have hd : d≤132120 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178324 := by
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
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le hL) (by omega)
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

end Aster71.Swell
end
end BrookProof
end UnitHarvestLane

section UnitWillow8x13p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Aster71.Bevel
open Swell
private def ns_Willow8x13p7k0 : List Node := [⟨775,4868202⟩,⟨1014,4947003⟩,⟨1571,5216176⟩,⟨2127,5539892⟩,⟨2870,6020592⟩,⟨3257,6061095⟩,⟨3478,6121128⟩,⟨3774,6233359⟩,⟨4291,6495729⟩,⟨4586,6674092⟩,⟨4981,6937586⟩,⟨5670,7448245⟩,⟨6063,7761442⟩,⟨6589,8199411⟩,⟨6933,8505582⟩,⟨7796,9385404⟩,⟨8765,10380221⟩,⟨10058,11715065⟩,⟨11350,13054366⟩,⟨13074,14846926⟩,⟨16090,17991759⟩,⟨20112,22195000⟩]
theorem card_Willow8x13p7k0 : Willow 13 8 7 39500 15084 166034 357 39165605617593514014 := by
  have hp : pageMix 13 8 39500 15084 166034 357 597 4843966 ns_Willow8x13p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x13p7k0_0 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 39165605617593514014 1703923 2762857 0 8 :=
  agree (xs:=[⟨35056,532,1970964,57910362012379683,0⟩,⟨35047,515,2034315,58622557908281454,0⟩,⟨35242,516,2097667,59377411107849191,0⟩,⟨35265,503,2161018,60119981709761914,0⟩,⟨35457,504,2224370,60871473615338209,0⟩,⟨35636,504,2287721,61626387692559577,0⟩,⟨35654,492,2351072,62365526156182363,0⟩,⟨35843,493,2414423,63117267204942011,0⟩,⟨35931,493,2446099,63496909230174360,0⟩,⟨35990,491,2477775,63873300711057216,0⟩,⟨35934,481,2509450,64238537682962963,0⟩,⟨36035,482,2541126,64616173215223525,0⟩,⟨36120,482,2572802,64987904610929730,0⟩,⟨36221,483,2604478,65367470521785233,0⟩,⟨36307,483,2636153,65745759052447883,0⟩,⟨36210,471,2667829,66112932132994138,0⟩,⟨36294,471,2699505,66486815074022405,0⟩,⟨36394,472,2731181,66863478338049410,0⟩,⟨36478,472,2762856,67239614106135470,0⟩]) (by decide +kernel)

private theorem pass_Willow8x13p7k0_1 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 39165605617593514014 2762857 3364696 0 8 :=
  agree (xs:=[⟨36578,473,2794532,67617928543679529,0⟩,⟨36662,473,2826207,67996299670303619,0⟩,⟨36567,462,2857883,68362510069260560,0⟩,⟨36649,462,2889558,68734151257528287,0⟩,⟨36731,462,2921234,69108404567379643,0⟩,⟨36830,463,2952910,69484724817022496,0⟩,⟨36913,463,2984586,69865828857302785,0⟩,⟨36840,454,3016261,70234396103476485,0⟩,⟨36904,453,3047937,70608451247788584,0⟩,⟨36985,453,3079613,70983388904543334,0⟩,⟨37065,453,3111289,71356017748412596,0⟩,⟨37164,454,3142964,71735896307188080,0⟩,⟨37245,454,3174640,72115496077138455,0⟩,⟨37125,443,3206316,72482427772772486,0⟩,⟨37222,444,3237992,72854891507870907,0⟩,⟨37301,444,3269667,73228461008393684,0⟩,⟨37380,444,3301343,73605267967369036,0⟩,⟨37478,445,3333019,73982909756669573,0⟩,⟨37557,445,3364695,74361382438824210,0⟩]) (by decide +kernel)

private theorem pass_Willow8x13p7k0_2 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 39165605617593514014 3364696 3744805 0 8 :=
  agree (xs:=[⟨37443,435,3396370,74726263171366364,0⟩,⟨37521,435,3428046,75102203562789078,0⟩,⟨37618,436,3459722,75477611064553580,0⟩,⟨37696,436,3491398,75855857573090869,0⟩,⟨37773,436,3523073,76231436375673241,0⟩,⟨37649,426,3554749,76602902408595469,0⟩,⟨37745,427,3586425,76975124458598598,0⟩,⟨37821,427,3618101,77348628320129211,0⟩,⟨37918,428,3649776,77726743287776838,0⟩,⟨37994,428,3681452,78102519936181895,0⟩,⟨38070,428,3713128,78480599704342925,0⟩,⟨36637,357,3744804,78769639463117934,0⟩]) (by decide +kernel)

theorem edge_Willow8x13p7k0 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 39165605617593514014 1703923 3744805 0 8 :=
  (Coverage.join pass_Willow8x13p7k0_0 (Coverage.join pass_Willow8x13p7k0_1 pass_Willow8x13p7k0_2))
end Aster71.Bevel
end UnitWillow8x13p7

section UnitWillow8x13p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Aster71.Bevel
open Swell
private def ns_Willow8x13p8k0 : List Node := [⟨775,4868202⟩,⟨1014,4947003⟩,⟨1571,5216176⟩,⟨2127,5539892⟩,⟨2870,6020592⟩,⟨3257,6061095⟩,⟨3478,6121128⟩,⟨3774,6233359⟩,⟨4291,6495729⟩,⟨4586,6674092⟩,⟨4981,6937586⟩,⟨5670,7448245⟩,⟨6063,7761442⟩,⟨6589,8199411⟩,⟨6933,8505582⟩,⟨7796,9385404⟩,⟨8765,10380221⟩,⟨10058,11715065⟩,⟨11350,13054366⟩,⟨13074,14846926⟩,⟨16090,17991759⟩,⟨20112,22195000⟩]
theorem card_Willow8x13p8k0 : Willow 13 8 8 39500 15084 166034 357 37725670185109210391 := by
  have hp : pageMix 13 8 39500 15084 166034 357 597 4843966 ns_Willow8x13p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x13p8k0_0 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 37725670185109210391 1703923 2889559 0 8 :=
  agree (xs:=[⟨35056,532,1970964,57910362012379683,0⟩,⟨35242,516,2097667,59377411107849191,0⟩,⟨35265,503,2161018,60119981709761914,0⟩,⟨35457,504,2224370,60871473615338209,0⟩,⟨35636,504,2287721,61626387692559577,0⟩,⟨35654,492,2351072,62365526156182363,0⟩,⟨35843,493,2414423,63117267204942011,0⟩,⟨36033,494,2477775,63877633183860337,0⟩,⟨36035,482,2541126,64616173215223525,0⟩,⟨36221,483,2604478,65367470521785233,0⟩,⟨36307,483,2636153,65745759052447883,0⟩,⟨36210,471,2667829,66112932132994138,0⟩,⟨36294,471,2699505,66486815074022405,0⟩,⟨36394,472,2731181,66863478338049410,0⟩,⟨36478,472,2762856,67239614106135470,0⟩,⟨36578,473,2794532,67617928543679529,0⟩,⟨36662,473,2826207,67996299670303619,0⟩,⟨36567,462,2857883,68362510069260560,0⟩,⟨36649,462,2889558,68734151257528287,0⟩]) (by decide +kernel)

private theorem pass_Willow8x13p8k0_1 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 37725670185109210391 2889559 3491399 0 8 :=
  agree (xs:=[⟨36731,462,2921234,69108404567379643,0⟩,⟨36830,463,2952910,69484724817022496,0⟩,⟨36913,463,2984586,69865828857302785,0⟩,⟨36840,454,3016261,70234396103476485,0⟩,⟨36904,453,3047937,70608451247788584,0⟩,⟨36985,453,3079613,70983388904543334,0⟩,⟨37065,453,3111289,71356017748412596,0⟩,⟨37164,454,3142964,71735896307188080,0⟩,⟨37245,454,3174640,72115496077138455,0⟩,⟨37125,443,3206316,72482427772772486,0⟩,⟨37222,444,3237992,72854891507870907,0⟩,⟨37301,444,3269667,73228461008393684,0⟩,⟨37380,444,3301343,73605267967369036,0⟩,⟨37478,445,3333019,73982909756669573,0⟩,⟨37557,445,3364695,74361382438824210,0⟩,⟨37443,435,3396370,74726263171366364,0⟩,⟨37521,435,3428046,75102203562789078,0⟩,⟨37618,436,3459722,75477611064553580,0⟩,⟨37696,436,3491398,75855857573090869,0⟩]) (by decide +kernel)

private theorem pass_Willow8x13p8k0_2 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 37725670185109210391 3491399 3744805 0 8 :=
  agree (xs:=[⟨37773,436,3523073,76231436375673241,0⟩,⟨37649,426,3554749,76602902408595469,0⟩,⟨37745,427,3586425,76975124458598598,0⟩,⟨37821,427,3618101,77348628320129211,0⟩,⟨37918,428,3649776,77726743287776838,0⟩,⟨37994,428,3681452,78102519936181895,0⟩,⟨38070,428,3713128,78480599704342925,0⟩,⟨36637,357,3744804,78769639463117934,0⟩]) (by decide +kernel)

theorem edge_Willow8x13p8k0 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 37725670185109210391 1703923 3744805 0 8 :=
  (Coverage.join pass_Willow8x13p8k0_0 (Coverage.join pass_Willow8x13p8k0_1 pass_Willow8x13p8k0_2))
end Aster71.Bevel
end UnitWillow8x13p8

section UnitWillow8x14p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Aster71.Bevel
open Swell
private def ns_Willow8x14p7k0 : List Node := [⟨800,5019443⟩,⟨1046,5100641⟩,⟨1620,5378009⟩,⟨2193,5711550⟩,⟨2959,6207031⟩,⟨3352,6247396⟩,⟨3577,6307770⟩,⟨3877,6420280⟩,⟨4402,6684212⟩,⟨4702,6864157⟩,⟨5102,7129090⟩,⟨5501,7416107⟩,⟨6035,7827869⟩,⟨6635,8319459⟩,⟨6735,8415953⟩,⟨7961,9658866⟩,⟨8945,10666416⟩,⟨10258,12019263⟩,⟨11570,13377331⟩,⟨13321,15196013⟩,⟨16384,18387534⟩,⟨20468,22653634⟩]
theorem card_Willow8x14p7k0 : Willow 14 8 7 39500 15351 162523 353 42389860465217967553 := by
  have hp : pageMix 14 8 39500 15351 162523 353 616 4994237 ns_Willow8x14p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x14p7k0_0 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 42389860465217967553 1834994 3080789 0 8 :=
  agree (xs:=[⟨35455,531,2108860,61641452178311268,0⟩,⟨35387,510,2173655,62397667119540732,0⟩,⟨35573,510,2238450,63204081773683076,0⟩,⟨35772,511,2303245,64018042100317784,0⟩,⟨35795,499,2368041,64806147186914809,0⟩,⟨35977,499,2432836,65614103415116395,0⟩,⟨36173,500,2497631,66429604530918040,0⟩,⟨36179,488,2562426,67213734507182631,0⟩,⟨36372,489,2627222,68024933029891627,0⟩,⟨36396,479,2692017,68822366714709542,0⟩,⟨36555,478,2756812,69624424264221063,0⟩,⟨36745,479,2821607,70435417727613284,0⟩,⟨36637,467,2854005,70828343204170257,0⟩,⟨36722,467,2886403,71227500896594782,0⟩,⟨36909,468,2951198,72034032168664280,0⟩,⟨36994,468,2983595,72438830515159572,0⟩,⟨36976,462,3015993,72839865055463081,0⟩,⟨36991,458,3048390,73237096394171837,0⟩,⟨37075,458,3080788,73640092326579038,0⟩]) (by decide +kernel)

private theorem pass_Willow8x14p7k0_1 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 42389860465217967553 3080789 3696344 0 8 :=
  agree (xs:=[⟨37158,458,3113186,74041149743125415,0⟩,⟨37259,459,3145584,74444194575990259,0⟩,⟨37343,459,3177981,74852877454839909,0⟩,⟨37225,448,3210379,75243103187478049,0⟩,⟨37325,449,3242776,75644002942844013,0⟩,⟨37407,449,3275174,76045828272572714,0⟩,⟨37489,449,3307571,76451367130165107,0⟩,⟨37590,450,3339969,76857996580003464,0⟩,⟨37537,443,3372367,77255600453890354,0⟩,⟨37560,440,3404765,77654081394854444,0⟩,⟨37640,440,3437162,78053435236655734,0⟩,⟨37720,440,3469560,78456144136836733,0⟩,⟨37820,441,3501957,78860272202191533,0⟩,⟨37880,440,3534355,79265274086581533,0⟩,⟨37778,431,3566752,79660988067394840,0⟩,⟨37857,431,3599150,80063383311377465,0⟩,⟨37956,432,3631548,80465078303446939,0⟩,⟨38034,432,3663946,80865125042174186,0⟩,⟨38134,433,3696343,81272507817803966,0⟩]) (by decide +kernel)

private theorem pass_Willow8x14p7k0_2 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 42389860465217967553 3696344 3923129 0 8 :=
  agree (xs:=[⟨38022,424,3728741,81670162147650140,0⟩,⟨38078,423,3761139,82068724300983797,0⟩,⟨38155,423,3793537,82469776483016785,0⟩,⟨38254,424,3825934,82873416351399317,0⟩,⟨38331,424,3858332,83277232882937648,0⟩,⟨38408,424,3890730,83682151255833512,0⟩,⟨36905,353,3923128,83992946519165260,0⟩]) (by decide +kernel)

theorem edge_Willow8x14p7k0 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 42389860465217967553 1834994 3923129 0 8 :=
  (Coverage.join pass_Willow8x14p7k0_0 (Coverage.join pass_Willow8x14p7k0_1 pass_Willow8x14p7k0_2))
end Aster71.Bevel
end UnitWillow8x14p7

section UnitWillow8x14p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Aster71.Bevel
open Swell
private def ns_Willow8x14p8k0 : List Node := [⟨800,5019443⟩,⟨1046,5100641⟩,⟨1620,5378009⟩,⟨2193,5711550⟩,⟨2959,6207031⟩,⟨3352,6247396⟩,⟨3577,6307770⟩,⟨3877,6420280⟩,⟨4402,6684212⟩,⟨4702,6864157⟩,⟨5102,7129090⟩,⟨5501,7416107⟩,⟨6035,7827869⟩,⟨6635,8319459⟩,⟨6735,8415953⟩,⟨7961,9658866⟩,⟨8945,10666416⟩,⟨10258,12019263⟩,⟨11570,13377331⟩,⟨13321,15196013⟩,⟨16384,18387534⟩,⟨20468,22653634⟩]
theorem card_Willow8x14p8k0 : Willow 14 8 8 39500 15351 162523 353 40873828608766849170 := by
  have hp : pageMix 14 8 39500 15351 162523 353 616 4994237 ns_Willow8x14p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x14p8k0_0 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 40873828608766849170 1834994 3210380 0 8 :=
  agree (xs:=[⟨35455,531,2108860,61641452178311268,0⟩,⟨35387,510,2173655,62397667119540732,0⟩,⟨35573,510,2238450,63204081773683076,0⟩,⟨35772,511,2303245,64018042100317784,0⟩,⟨35795,499,2368041,64806147186914809,0⟩,⟨35977,499,2432836,65614103415116395,0⟩,⟨36173,500,2497631,66429604530918040,0⟩,⟨36179,488,2562426,67213734507182631,0⟩,⟨36372,489,2627222,68024933029891627,0⟩,⟨36396,479,2692017,68822366714709542,0⟩,⟨36555,478,2756812,69624424264221063,0⟩,⟨36745,479,2821607,70435417727613284,0⟩,⟨36722,467,2886403,71227500896594782,0⟩,⟨36909,468,2951198,72034032168664280,0⟩,⟨37097,469,3015993,72849425562065050,0⟩,⟨37075,458,3080788,73640092326579038,0⟩,⟨37259,459,3145584,74444194575990259,0⟩,⟨37343,459,3177981,74852877454839909,0⟩,⟨37225,448,3210379,75243103187478049,0⟩]) (by decide +kernel)

private theorem pass_Willow8x14p8k0_1 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 40873828608766849170 3210380 3858333 0 8 :=
  agree (xs:=[⟨37407,449,3275174,76045828272572714,0⟩,⟨37489,449,3307571,76451367130165107,0⟩,⟨37590,450,3339969,76857996580003464,0⟩,⟨37537,443,3372367,77255600453890354,0⟩,⟨37560,440,3404765,77654081394854444,0⟩,⟨37640,440,3437162,78053435236655734,0⟩,⟨37720,440,3469560,78456144136836733,0⟩,⟨37820,441,3501957,78860272202191533,0⟩,⟨37880,440,3534355,79265274086581533,0⟩,⟨37778,431,3566752,79660988067394840,0⟩,⟨37857,431,3599150,80063383311377465,0⟩,⟨37956,432,3631548,80465078303446939,0⟩,⟨38034,432,3663946,80865125042174186,0⟩,⟨38134,433,3696343,81272507817803966,0⟩,⟨38022,424,3728741,81670162147650140,0⟩,⟨38078,423,3761139,82068724300983797,0⟩,⟨38155,423,3793537,82469776483016785,0⟩,⟨38254,424,3825934,82873416351399317,0⟩,⟨38331,424,3858332,83277232882937648,0⟩]) (by decide +kernel)

private theorem pass_Willow8x14p8k0_2 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 40873828608766849170 3858333 3923129 0 8 :=
  agree (xs:=[⟨38408,424,3890730,83682151255833512,0⟩,⟨36905,353,3923128,83992946519165260,0⟩]) (by decide +kernel)

theorem edge_Willow8x14p8k0 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 40873828608766849170 1834994 3923129 0 8 :=
  (Coverage.join pass_Willow8x14p8k0_0 (Coverage.join pass_Willow8x14p8k0_1 pass_Willow8x14p8k0_2))
end Aster71.Bevel
end UnitWillow8x14p8

section UnitWillow8x16p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Aster71.Bevel
open Swell
private def ns_Willow8x16p7k0 : List Node := [⟨779,4890425⟩,⟨1019,4969597⟩,⟨1578,5239681⟩,⟨2137,5565068⟩,⟨2883,6047622⟩,⟨3293,6092979⟩,⟨3527,6159455⟩,⟨3840,6282805⟩,⟨4387,6569386⟩,⟨4700,6763842⟩,⟨5118,7049440⟩,⟨5665,7457770⟩,⟨6396,8048303⟩,⟨6639,8276989⟩,⟨8100,9761431⟩,⟨9126,10814557⟩,⟨10495,12227757⟩,⟨11864,13646868⟩,⟨13690,15545532⟩,⟨16885,18877143⟩,⟨18710,20783460⟩,⟨21145,23329280⟩]
theorem card_Willow8x16p7k0 : Willow 16 8 7 39500 15859 174783 344 46981133257285502923 := by
  have hp : pageMix 16 8 39500 15859 174783 344 600 4865972 ns_Willow8x16p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x16p7k0_0 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 46981133257285502923 2097136 3670629 0 8 :=
  agree (xs:=[⟨36195,525,2384651,69453994540950091,0⟩,⟨36407,512,2520017,71260093089770234,0⟩,⟨36410,499,2587700,72151518581018802,0⟩,⟨36615,500,2655383,73077722835084148,0⟩,⟨36618,488,2723066,73975826010924788,0⟩,⟨36804,488,2790749,74896203893565373,0⟩,⟨37006,489,2858432,75825621061667334,0⟩,⟨37008,478,2926115,76719998101387687,0⟩,⟨37190,478,2993798,77642294862636280,0⟩,⟨37180,467,3061481,78547434652996197,0⟩,⟨37376,468,3129164,79467582064429521,0⟩,⟨37572,469,3196847,80393146631469041,0⟩,⟨37546,458,3264530,81292781933278451,0⟩,⟨37739,459,3332213,82212591145366864,0⟩,⟨37836,455,3399896,83132027734934383,0⟩,⟨37891,449,3467579,84035541575354698,0⟩,⟨38082,450,3535262,84960033367677390,0⟩,⟨38028,439,3602945,85863435227271005,0⟩,⟨38216,440,3670628,86782806651799485,0⟩]) (by decide +kernel)

private theorem pass_Willow8x16p7k0_1 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 46981133257285502923 3670629 4279777 0 8 :=
  agree (xs:=[⟨38383,440,3738311,87706209775416562,0⟩,⟨38356,431,3805994,88606735000537591,0⟩,⟨38542,432,3873677,89528745997625373,0⟩,⟨38505,423,3941360,90437611719135862,0⟩,⟨38689,424,4009043,91355802741787260,0⟩,⟨38873,425,4076726,92277643489626754,0⟩,⟨38800,415,4144409,93181347986746857,0⟩,⟨38982,416,4212092,94101764710610390,0⟩,⟨39164,417,4279776,95026697412031877,0⟩]) (by decide +kernel)

theorem edge_Willow8x16p7k0 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 46981133257285502923 2097136 4279777 0 8 :=
  (Coverage.join pass_Willow8x16p7k0_0 pass_Willow8x16p7k0_1)
end Aster71.Bevel
end UnitWillow8x16p7

section UnitWillow8x16p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Aster71.Bevel
open Swell
private def ns_Willow8x16p8k0 : List Node := [⟨779,4890425⟩,⟨1019,4969597⟩,⟨1578,5239681⟩,⟨2137,5565068⟩,⟨2883,6047622⟩,⟨3293,6092979⟩,⟨3527,6159455⟩,⟨3840,6282805⟩,⟨4387,6569386⟩,⟨4700,6763842⟩,⟨5118,7049440⟩,⟨5665,7457770⟩,⟨6396,8048303⟩,⟨6639,8276989⟩,⟨8100,9761431⟩,⟨9126,10814557⟩,⟨10495,12227757⟩,⟨11864,13646868⟩,⟨13690,15545532⟩,⟨16885,18877143⟩,⟨18710,20783460⟩,⟨21145,23329280⟩]
theorem card_Willow8x16p8k0 : Willow 16 8 8 39500 15859 174783 344 45259014654348349941 := by
  have hp : pageMix 16 8 39500 15859 174783 344 600 4865972 ns_Willow8x16p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x16p8k0_0 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 45259014654348349941 2097136 3738312 0 8 :=
  agree (xs:=[⟨36195,525,2384651,69453994540950091,0⟩,⟨36407,512,2520017,71260093089770234,0⟩,⟨36615,500,2655383,73077722835084148,0⟩,⟨36618,488,2723066,73975826010924788,0⟩,⟨36804,488,2790749,74896203893565373,0⟩,⟨37006,489,2858432,75825621061667334,0⟩,⟨37008,478,2926115,76719998101387687,0⟩,⟨37190,478,2993798,77642294862636280,0⟩,⟨37180,467,3061481,78547434652996197,0⟩,⟨37376,468,3129164,79467582064429521,0⟩,⟨37572,469,3196847,80393146631469041,0⟩,⟨37546,458,3264530,81292781933278451,0⟩,⟨37739,459,3332213,82212591145366864,0⟩,⟨37836,455,3399896,83132027734934383,0⟩,⟨37891,449,3467579,84035541575354698,0⟩,⟨38082,450,3535262,84960033367677390,0⟩,⟨38028,439,3602945,85863435227271005,0⟩,⟨38216,440,3670628,86782806651799485,0⟩,⟨38383,440,3738311,87706209775416562,0⟩]) (by decide +kernel)

private theorem pass_Willow8x16p8k0_1 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 45259014654348349941 3738312 4279777 0 8 :=
  agree (xs:=[⟨38356,431,3805994,88606735000537591,0⟩,⟨38542,432,3873677,89528745997625373,0⟩,⟨38505,423,3941360,90437611719135862,0⟩,⟨38689,424,4009043,91355802741787260,0⟩,⟨38873,425,4076726,92277643489626754,0⟩,⟨38800,415,4144409,93181347986746857,0⟩,⟨38982,416,4212092,94101764710610390,0⟩,⟨39164,417,4279776,95026697412031877,0⟩]) (by decide +kernel)

theorem edge_Willow8x16p8k0 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 45259014654348349941 2097136 4279777 0 8 :=
  (Coverage.join pass_Willow8x16p8k0_0 pass_Willow8x16p8k0_1)
end Aster71.Bevel
end UnitWillow8x16p8

section UnitWillow8x17p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Aster71.Bevel
open Swell
private def ns_Willow8x17p7k0 : List Node := [⟨802,5033122⟩,⟨1049,5114624⟩,⟨1624,5392402⟩,⟨2199,5727032⟩,⟨2967,6223734⟩,⟨3384,6269248⟩,⟨3623,6336527⟩,⟨3942,6461309⟩,⟨4499,6751324⟩,⟨4817,6947817⟩,⟨5243,7237483⟩,⟨5800,7651585⟩,⟨6544,8250588⟩,⟨7287,8995114⟩,⟨8279,10004453⟩,⟨9324,11076067⟩,⟨10718,12514064⟩,⟨12111,13957298⟩,⟨13970,15889520⟩,⟨17222,19279664⟩,⟨19081,21221126⟩,⟨21560,23812560⟩]
theorem card_Willow8x17p7k0 : Willow 17 8 7 39500 16170 172111 350 51019374131825728527 := by
  have hp : pageMix 17 8 39500 16170 172111 350 618 5007900 ns_Willow8x17p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x17p7k0_0 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 51019374131825728527 2228207 3905085 0 8 :=
  agree (xs:=[⟨36601,525,2522546,74204516155291480,0⟩,⟨36720,506,2660800,76110552054536472,0⟩,⟨36938,495,2799054,78072302429618652,0⟩,⟨37130,495,2868180,79068788731370405,0⟩,⟨37121,483,2937307,80027080684423734,0⟩,⟨37326,484,3006434,81023083731528386,0⟩,⟨37304,472,3075561,81993596775193739,0⟩,⟨37505,473,3144688,82980896584512650,0⟩,⟨37707,474,3213815,83978868102540043,0⟩,⟨37686,463,3282942,84943828739214167,0⟩,⟨37885,464,3352069,85937418016273888,0⟩,⟨37851,453,3421195,86908391890683845,0⟩,⟨38047,454,3490322,87896067189178104,0⟩,⟨38244,455,3559449,88895474943300786,0⟩,⟨38214,445,3628576,89859814723811354,0⟩,⟨38408,446,3697703,90851324769925077,0⟩,⟨38346,435,3766830,91824989621652434,0⟩,⟨38537,436,3835957,92811676223012933,0⟩,⟨38729,437,3905084,93809492559331795,0⟩]) (by decide +kernel)

private theorem pass_Willow8x17p7k0_1 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 51019374131825728527 3905085 4458101 0 8 :=
  agree (xs:=[⟨38673,427,3974211,94776625063124245,0⟩,⟨38862,428,4043338,95767497236382667,0⟩,⟨38981,426,4112465,96756388062384405,0⟩,⟨39005,420,4181592,97731123081269304,0⟩,⟨39192,421,4250719,98722243468253177,0⟩,⟨39135,412,4319846,99694720708864616,0⟩,⟨39295,412,4388973,100680143920421684,0⟩,⟨39455,412,4458100,101674769506915844,0⟩]) (by decide +kernel)

theorem edge_Willow8x17p7k0 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 51019374131825728527 2228207 4458101 0 8 :=
  (Coverage.join pass_Willow8x17p7k0_0 pass_Willow8x17p7k0_1)
end Aster71.Bevel
end UnitWillow8x17p7

section UnitWillow8x17p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Aster71.Bevel
open Swell
private def ns_Willow8x17p8k0 : List Node := [⟨802,5033122⟩,⟨1049,5114624⟩,⟨1624,5392402⟩,⟨2199,5727032⟩,⟨2967,6223734⟩,⟨3384,6269248⟩,⟨3623,6336527⟩,⟨3942,6461309⟩,⟨4499,6751324⟩,⟨4817,6947817⟩,⟨5243,7237483⟩,⟨5800,7651585⟩,⟨6544,8250588⟩,⟨7287,8995114⟩,⟨8279,10004453⟩,⟨9324,11076067⟩,⟨10718,12514064⟩,⟨12111,13957298⟩,⟨13970,15889520⟩,⟨17222,19279664⟩,⟨19081,21221126⟩,⟨21560,23812560⟩]
theorem card_Willow8x17p8k0 : Willow 17 8 8 39500 16170 172111 350 49206809471355017685 := by
  have hp : pageMix 17 8 39500 16170 172111 350 618 5007900 ns_Willow8x17p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x17p8k0_0 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 49206809471355017685 2228207 3974212 0 8 :=
  agree (xs:=[⟨36601,525,2522546,74204516155291480,0⟩,⟨36720,506,2660800,76110552054536472,0⟩,⟨36938,495,2799054,78072302429618652,0⟩,⟨37138,484,2937307,80031451357013774,0⟩,⟨37326,484,3006434,81023083731528386,0⟩,⟨37304,472,3075561,81993596775193739,0⟩,⟨37505,473,3144688,82980896584512650,0⟩,⟨37707,474,3213815,83978868102540043,0⟩,⟨37686,463,3282942,84943828739214167,0⟩,⟨37885,464,3352069,85937418016273888,0⟩,⟨37851,453,3421195,86908391890683845,0⟩,⟨38047,454,3490322,87896067189178104,0⟩,⟨38244,455,3559449,88895474943300786,0⟩,⟨38214,445,3628576,89859814723811354,0⟩,⟨38408,446,3697703,90851324769925077,0⟩,⟨38346,435,3766830,91824989621652434,0⟩,⟨38537,436,3835957,92811676223012933,0⟩,⟨38729,437,3905084,93809492559331795,0⟩,⟨38673,427,3974211,94776625063124245,0⟩]) (by decide +kernel)

private theorem pass_Willow8x17p8k0_1 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 49206809471355017685 3974212 4458101 0 8 :=
  agree (xs:=[⟨38862,428,4043338,95767497236382667,0⟩,⟨38981,426,4112465,96756388062384405,0⟩,⟨39005,420,4181592,97731123081269304,0⟩,⟨39192,421,4250719,98722243468253177,0⟩,⟨39135,412,4319846,99694720708864616,0⟩,⟨39295,412,4388973,100680143920421684,0⟩,⟨39455,412,4458100,101674769506915844,0⟩]) (by decide +kernel)

theorem edge_Willow8x17p8k0 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 49206809471355017685 2228207 4458101 0 8 :=
  (Coverage.join pass_Willow8x17p8k0_0 pass_Willow8x17p8k0_1)
end Aster71.Bevel
end UnitWillow8x17p8

section UnitWillow8x20p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Aster71.Bevel
open Swell
private def ns_Willow8x20p7k0 : List Node := [⟨929,5830575⟩,⟨1215,5924803⟩,⟨1881,6246181⟩,⟨2547,6633425⟩,⟨3436,7207957⟩,⟨3685,7220073⟩,⟨4018,7285215⟩,⟨4350,7393796⟩,⟨4794,7591391⟩,⟨5376,7918259⟩,⟨5814,8296447⟩,⟨6396,8830510⟩,⟨7173,9568594⟩,⟨7950,10325687⟩,⟨8986,11354304⟩,⟨10078,12454058⟩,⟨11534,13936198⟩,⟨12990,15430008⟩,⟨14933,17434977⟩,⟨18332,20961096⟩,⟨20274,22982219⟩,⟨22864,25682336⟩]
theorem card_Willow8x20p7k0 : Willow 20 8 7 39500 17148 144645 336 68637591537312983259 := by
  have hp : pageMix 20 8 39500 17148 144645 336 716 5801442 ns_Willow8x20p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x20p7k0_0 : Coverage 20 8 39500 17148 17148 17148 8 8 144645 336 68637591537312983259 2621420 4993073 0 8 :=
  agree (xs:=[⟨37652,515,2936233,90462983713463632,0⟩,⟨37849,502,3083150,92874156110883446,0⟩,⟨38061,491,3230067,95297192949451768,0⟩,⟨38255,480,3376984,97721807780138959,0⟩,⟨38431,469,3523901,100147237302409773,0⟩,⟨38610,459,3670818,102581239006356877,0⟩,⟨39032,461,3817735,105064938533927230,0⟩,⟨39210,452,3964652,107489105965468982,0⟩,⟨39350,442,4111569,109910753871559753,0⟩,⟨39498,433,4258486,112339937529144464,0⟩,⟨39631,424,4405403,114770301840171556,0⟩,⟨39774,416,4552320,117199632242184601,0⟩,⟨40171,418,4699237,119681338042461475,0⟩,⟨40297,410,4846154,122108034441313065,0⟩,⟨40409,402,4993072,124530174433234305,0⟩]) (by decide +kernel)

theorem edge_Willow8x20p7k0 : Coverage 20 8 39500 17148 17148 17148 8 8 144645 336 68637591537312983259 2621420 4993073 0 8 :=
  pass_Willow8x20p7k0_0
end Aster71.Bevel
end UnitWillow8x20p7

section UnitWillow8x20p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Aster71.Bevel
open Swell
private def ns_Willow8x20p8k0 : List Node := [⟨929,5830575⟩,⟨1215,5924803⟩,⟨1881,6246181⟩,⟨2547,6633425⟩,⟨3436,7207957⟩,⟨3685,7220073⟩,⟨4018,7285215⟩,⟨4350,7393796⟩,⟨4794,7591391⟩,⟨5376,7918259⟩,⟨5814,8296447⟩,⟨6396,8830510⟩,⟨7173,9568594⟩,⟨7950,10325687⟩,⟨8986,11354304⟩,⟨10078,12454058⟩,⟨11534,13936198⟩,⟨12990,15430008⟩,⟨14933,17434977⟩,⟨18332,20961096⟩,⟨20274,22982219⟩,⟨22864,25682336⟩]
theorem card_Willow8x20p8k0 : Willow 20 8 8 39500 17148 144645 336 66482463865965769402 := by
  have hp : pageMix 20 8 39500 17148 144645 336 716 5801442 ns_Willow8x20p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x20p8k0_0 : Coverage 20 8 39500 17148 17148 17148 8 8 144645 336 66482463865965769402 2621420 4993073 0 8 :=
  agree (xs:=[⟨37652,515,2936233,90462983713463632,0⟩,⟨37849,502,3083150,92874156110883446,0⟩,⟨38061,491,3230067,95297192949451768,0⟩,⟨38255,480,3376984,97721807780138959,0⟩,⟨38431,469,3523901,100147237302409773,0⟩,⟨38610,459,3670818,102581239006356877,0⟩,⟨39032,461,3817735,105064938533927230,0⟩,⟨39210,452,3964652,107489105965468982,0⟩,⟨39350,442,4111569,109910753871559753,0⟩,⟨39498,433,4258486,112339937529144464,0⟩,⟨39631,424,4405403,114770301840171556,0⟩,⟨39774,416,4552320,117199632242184601,0⟩,⟨40171,418,4699237,119681338042461475,0⟩,⟨40297,410,4846154,122108034441313065,0⟩,⟨40409,402,4993072,124530174433234305,0⟩]) (by decide +kernel)

theorem edge_Willow8x20p8k0 : Coverage 20 8 39500 17148 17148 17148 8 8 144645 336 66482463865965769402 2621420 4993073 0 8 :=
  pass_Willow8x20p8k0_0
end Aster71.Bevel
end UnitWillow8x20p8

section UnitWillow8x15p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Aster71.Bevel
open Swell
private def ns_Willow8x15p7k0 : List Node := [⟨762,4780420⟩,⟨996,4857676⟩,⟨1543,5122045⟩,⟨2089,5439943⟩,⟨2818,5911566⟩,⟨3222,5956744⟩,⟨3453,6022815⟩,⟨3761,6144917⟩,⟨4300,6428664⟩,⟨4608,6620784⟩,⟨5020,6903271⟩,⟨5328,7129807⟩,⟨5739,7448495⟩,⟨6150,7782450⟩,⟨6698,8246718⟩,⟨7958,9531870⟩,⟨8969,10571619⟩,⟨10318,11966160⟩,⟨11666,13364967⟩,⟨13465,15237002⟩,⟨16612,18520267⟩,⟨20809,22907976⟩]
theorem card_Willow8x15p7k0 : Willow 15 8 7 39500 15607 179725 349 43732470626281291551 := by
  have hp : pageMix 15 8 39500 15607 179725 349 587 4756374 ns_Willow8x15p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x15p7k0_0 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 43732470626281291551 1966065 3505299 0 8 :=
  agree (xs:=[⟨35840,529,2246755,65471756076645597,0⟩,⟨36084,518,2379233,67172372395098754,0⟩,⟨36096,505,2445472,68003201083480511,0⟩,⟨36283,505,2511712,68870181853972513,0⟩,⟨36310,494,2577951,69714340729440365,0⟩,⟨36493,494,2644190,70575783449756152,0⟩,⟨36507,483,2710429,71425438341846538,0⟩,⟨36687,483,2776668,72286026232722483,0⟩,⟨36883,484,2842907,73155599403566403,0⟩,⟨36881,473,2909146,74000711417841634,0⟩,⟨37057,473,2975385,74862663577165043,0⟩,⟨37250,474,3041625,75732390652213523,0⟩,⟨37232,463,3107864,76571749083895571,0⟩,⟨37422,464,3174103,77436263605302272,0⟩,⟨37392,453,3240342,78284895395436519,0⟩,⟨37580,454,3306581,79147885294815036,0⟩,⟨37768,455,3372820,80016115206665466,0⟩,⟨37722,444,3439059,80858324940339853,0⟩,⟨37927,446,3505298,81723121929888201,0⟩]) (by decide +kernel)

private theorem pass_Willow8x15p7k0_1 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 43732470626281291551 3505299 4101453 0 8 :=
  agree (xs:=[⟨38093,446,3571538,82591354514900974,0⟩,⟨38053,436,3637777,83434581037295234,0⟩,⟨38236,437,3704016,84298530426740197,0⟩,⟨38185,427,3770255,85150246340353860,0⟩,⟨38366,428,3836495,86011171177263881,0⟩,⟨38547,429,3902734,86876810575804702,0⟩,⟨38504,420,3968973,87724004882878901,0⟩,⟨38683,421,4035212,88585446097296211,0⟩,⟨38840,421,4101452,89454458704055464,0⟩]) (by decide +kernel)

theorem edge_Willow8x15p7k0 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 43732470626281291551 1966065 4101453 0 8 :=
  (Coverage.join pass_Willow8x15p7k0_0 pass_Willow8x15p7k0_1)
end Aster71.Bevel
end UnitWillow8x15p7

section UnitWillow8x15p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Aster71.Bevel
open Swell
private def ns_Willow8x15p8k0 : List Node := [⟨762,4780420⟩,⟨996,4857676⟩,⟨1543,5122045⟩,⟨2089,5439943⟩,⟨2818,5911566⟩,⟨3222,5956744⟩,⟨3453,6022815⟩,⟨3761,6144917⟩,⟨4300,6428664⟩,⟨4608,6620784⟩,⟨5020,6903271⟩,⟨5328,7129807⟩,⟨5739,7448495⟩,⟨6150,7782450⟩,⟨6698,8246718⟩,⟨7958,9531870⟩,⟨8969,10571619⟩,⟨10318,11966160⟩,⟨11666,13364967⟩,⟨13465,15237002⟩,⟨16612,18520267⟩,⟨20809,22907976⟩]
theorem card_Willow8x15p8k0 : Willow 15 8 8 39500 15607 179725 349 42094058520661723174 := by
  have hp : pageMix 15 8 39500 15607 179725 349 587 4756374 ns_Willow8x15p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x15p8k0_0 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 42094058520661723174 1966065 3505299 0 8 :=
  agree (xs:=[⟨35840,529,2246755,65471756076645597,0⟩,⟨36084,518,2379233,67172372395098754,0⟩,⟨36096,505,2445472,68003201083480511,0⟩,⟨36283,505,2511712,68870181853972513,0⟩,⟨36310,494,2577951,69714340729440365,0⟩,⟨36493,494,2644190,70575783449756152,0⟩,⟨36507,483,2710429,71425438341846538,0⟩,⟨36687,483,2776668,72286026232722483,0⟩,⟨36883,484,2842907,73155599403566403,0⟩,⟨36881,473,2909146,74000711417841634,0⟩,⟨37057,473,2975385,74862663577165043,0⟩,⟨37250,474,3041625,75732390652213523,0⟩,⟨37232,463,3107864,76571749083895571,0⟩,⟨37422,464,3174103,77436263605302272,0⟩,⟨37392,453,3240342,78284895395436519,0⟩,⟨37580,454,3306581,79147885294815036,0⟩,⟨37768,455,3372820,80016115206665466,0⟩,⟨37722,444,3439059,80858324940339853,0⟩,⟨37927,446,3505298,81723121929888201,0⟩]) (by decide +kernel)

private theorem pass_Willow8x15p8k0_1 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 42094058520661723174 3505299 4101453 0 8 :=
  agree (xs:=[⟨38093,446,3571538,82591354514900974,0⟩,⟨38053,436,3637777,83434581037295234,0⟩,⟨38236,437,3704016,84298530426740197,0⟩,⟨38185,427,3770255,85150246340353860,0⟩,⟨38366,428,3836495,86011171177263881,0⟩,⟨38547,429,3902734,86876810575804702,0⟩,⟨38504,420,3968973,87724004882878901,0⟩,⟨38683,421,4035212,88585446097296211,0⟩,⟨38840,421,4101452,89454458704055464,0⟩]) (by decide +kernel)

theorem edge_Willow8x15p8k0 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 42094058520661723174 1966065 4101453 0 8 :=
  (Coverage.join pass_Willow8x15p8k0_0 pass_Willow8x15p8k0_1)
end Aster71.Bevel
end UnitWillow8x15p8
