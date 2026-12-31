import ProximityPrize.SubmissionLower.P17Vale6x11Group
import ProximityPrize.SubmissionLower.P17FenceSoloGroup

section PartP16LeadBound
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option linter.all false
noncomputable section

namespace Pine71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)


theorem Offer.pos {w u : ℕ} {y : ℚ} (ho : Offer b u a w l e k y)
    (ht : cash b u ≤ 2*bill b u a w) : 0<k := by
  by_contra! h
  have he : k = 0 := by omega
  subst k
  have hg := ho.gain
  have h₀ := ho.above
  have h₁ := ho.cap
  unfold Cut at hg
  have hy : 0<y := by simpa using h₀
  have hs : (0:ℚ)<y/1069 := by positivity
  have hd : (both b u a w l:ℚ)/(y/1069)<cash b u := by
    norm_num at hg
    apply lt_of_le_of_lt _ hg
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  rw [div_lt_iff₀ hs] at hd
  have hf : (cash b u:ℚ)*(y/1069) ≤ 2*bill b u a w*(l:ℚ) :=
    mul_le_mul (by exact_mod_cast ht) (by linarith) hs.le (by positivity)
  have he := hd.trans_le hf
  unfold both at he
  push_cast at he
  linarith

open Ladder Banner
variable {U₀ : Submodule E (Polynomial Φ)}
theorem leadBound (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (hw : ∀ p∈U₀,∀ j,p.coeff j∈tailView φ a w (w+1))
    (hi : i≤l) (hhw : n≤w) (cashOK : cash b u₁ ≤ 2*bill b u₁ a w)
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1069) (he : e≤m)
    (ht : ∀ h∈U₀,∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    deduction (tailView φ a w (n+1)) (tailView φ a w (w+1)) U₀ i := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨ζ₀,hδ⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn page.floor hp hr hφ hf
  have hv : Plane.Multiplicity φ ζ₀ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hδ hSet.model.law (hm rfl)
    · exact Plane.single φ ζ₀
  have hb₀ : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  have hsmall := page.small
  rw [←hh.degree] at hsmall
  have hstrict : i<2130706433 := hi.trans_lt (page.bound.trans (by decide))
  obtain ⟨_,_,hu₀,_,_,_,hs₀,ht₀,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ := ho.pos cashOK
    refine Ladder.limit (view_mono φ a w (Nat.succ_le_succ hhw)) hw hstrict hk₀
      (fun l h hr h₀ => Plane.guarded hφ hf hsep hδ hb₀ hsmall hv hu h₀ (r:=l) hr) ?_
    intro h hU h₀ hguard
    obtain ⟨hp',hl⟩ := cut_succ.mp hU
    have hroof : h∈Banner.roof φ l a w (w+1) := mem_palette.mpr ⟨hl.trans hi,hw h hp'⟩
    have hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (ζ z)) h := by
      intro z hz i j hij
      have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
      have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
      have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
      have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
      obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
        h₂ hμ.le h₃ h₄ hij
      exact ht h hp' z hz i j h₅ h₆
    have hsum := hSet.combined hf hδ ζ.injective hz
      (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
      le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (page.bound.trans (by decide))
      hμ hk hτ hguard hslant
    rw [hB.price_eq,hB.price_eq] at hsum
    exact (hcost.toll hp page.bound hμ hk).not_gt (lt_of_lt_of_le (clear_price hh g hn page.floor).1 hsum)
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine Ladder.limit (view_mono φ a w (Nat.succ_le_succ hhw)) hw hstrict hk₀
      (fun l h hr h₀ => Plane.guarded hφ hf hsep hδ hb₀ hsmall hv hu h₀ (r:=l) hr) ?_
    intro h hU h₀ hguard
    obtain ⟨hp',hl⟩ := cut_succ.mp hU
    have hroof : h∈Banner.roof φ l a w (w+1) := mem_palette.mpr ⟨hl.trans hi,hw h hp'⟩
    have hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (ζ z)) h := by
      intro z hz i j hij
      have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
      have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
      have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
      have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
      obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
        h₂ hμ.le h₃ h₄ hij
      exact ht h hp' z hz i j h₅ h₆
    have hsum := hSet.facet hf hδ ζ.injective hz
      (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
      le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (page.bound.trans (by decide))
      hμ hk₀ hk hτ hguard hslant
    rw [hB.price_eq,hB.price_eq] at hsum
    exact (hcost.toll hp page.bound hμ hk₀ hk).not_gt (lt_of_lt_of_le (clear_price hh g hn page.floor).1 hsum)
end Pine71.Swell
end
end PartP16LeadBound

section PartP16LeadLane
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option linter.all false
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


def LeadTab (b u a w d n cost : ℕ) :=
  ∀ q,start u≤q → q≤u → ∃ rd : ℕ → ℕ → ℕ,
    (∑ i∈range n,∑ t∈range (w+1),Banner.increment a w b u q t*rd i t) ≤ cost ∧
    ∀ i<n,∃ l,i≤l ∧ Basics b u a w l d ∧ ∀ t≤w,Mixed b u a w l d q t (rd i t)

theorem LeadTab.nil : LeadTab b u a w d 0 0 := by
  intro q _ _
  refine ⟨fun _ _ => 0,by simp,by simp⟩

theorem LeadTab.add {cost : ℕ} (ht : LeadTab b u a w d n cost)
    (hc : Card b u a w l d c) (hl : n≤l+1) :
    LeadTab b u a w d (l+1) (cost+(l+1-n)*c) := by
  intro q hs hq
  obtain ⟨rd,hc₀,hr⟩ := ht q hs hq
  obtain ⟨p,hc₁,hp⟩ := hc.supply q hs hq
  refine ⟨fun i => if i<n then rd i else p,?_,?_⟩
  · rw [←sum_range_add_sum_Ico _ hl]
    refine Nat.add_le_add (le_trans (le_of_eq ?_) hc₀) ?_
    · exact sum_congr rfl fun i hi => by simp only [if_pos (mem_range.mp hi)]
    rw [←Nat.card_Ico n (l+1),←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    simp only [if_neg (not_lt.mpr (mem_Ico.mp hi).1)]
    exact hc₁
  intro i hi
  dsimp only
  split
  next h => exact hr i h
  exact ⟨l,by omega,hc.toBasics,hp⟩

structure LeadCard (b u a w l d c : ℕ) : Prop where
  big : cash b u ≤ 2*bill b u a w
  tab : LeadTab b u a w d (l+1) ((l+1)*c)

theorem LeadTab.done (ht : LeadTab b u a w d (l+1) n)
    (hm : cash b u ≤ 2*bill b u a w ∧ n≤(l+1)*c) :
    LeadCard b u a w l d c := by
  refine ⟨hm.1,fun q hs hq => ?_⟩
  obtain ⟨p,hc,hp⟩ := ht q hs hq
  exact ⟨p,hc.trans hm.2,hp⟩

def LeadLane (b u r i j : ℕ) :=
  ∀ h L g, h≤1069 → (131071+h)*b≤L → i≤L → L<j → g≤u →
  ∃ a w z₀ t l d c,
    (z₀=w ∧ t=u ∧ LeadCard b u a w l d c ∨
     z₀=w ∧ t=u ∧ Card b u a w l d c ∨ t=r ∧ Rill b u r a w z₀ l d c) ∧
    FundsB b u a w z₀ w t u l d c g L h

def LeadPlan (b u : ℕ) :=
  ∀ r,1≤r → 3*r≤u → LeadLane b u r (131071*b) ((b+u)*178324+1)

theorem LeadLane.lift (hx : RillLane b u r i j) : LeadLane b u r i j := by
  intro h L g hh hd hl hr hg
  obtain ⟨a,w,z,t,l,d,c,hx,hf⟩ := hx h L g hh hd hl hr hg
  exact ⟨a,w,z,t,l,d,c,.inr hx,hf⟩

theorem LeadLane.plain (hc : LeadCard b u a w l d c)
    (hx : Bevel.Coverage b u a w w w u u l d c i j 0 u) : LeadLane b u r i j := by
  intro h L g hh hd hl hr hg
  exact ⟨a,w,w,u,l,d,c,.inl ⟨rfl,rfl,hc⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩
theorem LeadLane.join (p : LeadLane b u r i j) (q : LeadLane b u r j i') :
    LeadLane b u r i i' := by
  intro h L g hh hd hl hr hg
  rcases lt_or_ge L j with he|he
  · exact p h L g hh hd hl he hg
  exact q h L g hh hd he hr hg

theorem Trace.haltLeadTall (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 14)
    (hp : LeadPlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132140 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178305 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  obtain ⟨a,w,z₀,t,l,d₀,c,hchoice,hfund⟩ := hp _ hl hr D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178305 ≤ 178324)))) (by omega)
  rw [FundsB,Nat.add_sub_of_le hs] at hfund
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoice with ⟨rfl,rfl,p⟩|⟨rfl,rfl,p⟩|⟨rfl,p⟩
  · have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.tab _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨i,hi,n,hn,hbad⟩ := Bevel.interpolateLead hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (rd:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    obtain ⟨l',hi',bas,hmix⟩ := hs i (Nat.lt_succ_of_le hi)
    refine hbad (leadBound hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ ?_ hi' hn p.big bas (hmix n hn) τ.short he
      (fun _ hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂))
    intro y hy j
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨P,hP,rfl⟩ := hy
      exact (Banner.mem_palette.mp (Banner.project_cap φ (Banner.physically_le (Banner.archive_le hP.1)))).2 j
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [Polynomial.coeff_add];exact Submodule.add_mem _ h₁ h₂
    | smul a _ _ h => rw [Polynomial.coeff_smul];exact Submodule.smul_mem _ a h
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

theorem Trace.haltLead (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : LeadPlan H.totalDegree (Raw.index H)) : False :=
  τ.haltLeadTall g hh (hu.trans (by decide)) hp

end Pine71.Swell
end
end PartP16LeadLane

section PartP16LeadViews
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option linter.all false
noncomputable section

namespace Pine71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)


open Ladder Banner
variable {U₀ : Submodule E (Polynomial Φ)}
theorem leadShade {W' T' : Submodule E Φ} [Module.Finite E W'] (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (hw : U₀ ≤ Banner.palette s W') (hle : T' ≤ W')
    (hroof₀ : Banner.palette l W' ≤ Banner.roof φ l a w (w+1))
    (hroof' : ∀ j,Banner.palette j T' ≤ Banner.roof φ j a w (n+1))
    (hi : i≤l) (hhw : n≤w) (cashOK : cash b u₁ ≤ 2*bill b u₁ a w)
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1069) (he : e≤m)
    (ht : ∀ h∈U₀,∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    deduction T' W' U₀ i := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨ζ₀,hδ⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn page.floor hp hr hφ hf
  have hv : Plane.Multiplicity φ ζ₀ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hδ hSet.model.law (hm rfl)
    · exact Plane.single φ ζ₀
  have hb₀ : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  have hsmall := page.small
  rw [←hh.degree] at hsmall
  have hstrict : i<2130706433 := hi.trans_lt (page.bound.trans (by decide))
  obtain ⟨_,_,hu₀,_,_,_,hs₀,ht₀,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ := ho.pos cashOK
    refine Ladder.limit hle (fun _ h => (mem_palette.mp (hw h)).2) hstrict hk₀
      (fun l h hr h₀ => Plane.guarded hφ hf hsep hδ hb₀ hsmall hv hu h₀ (r:=l) (hroof' _ hr)) ?_
    intro h hU h₀ hguard
    obtain ⟨hp',hl⟩ := cut_succ.mp hU
    have hroof : h∈Banner.roof φ l a w (w+1) := hroof₀ (mem_palette.mpr ⟨hl.trans hi,(mem_palette.mp (hw hp')).2⟩)
    have hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (ζ z)) h := by
      intro z hz i j hij
      have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
      have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
      have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
      have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
      obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
        h₂ hμ.le h₃ h₄ hij
      exact ht h hp' z hz i j h₅ h₆
    have hsum := hSet.combined hf hδ ζ.injective hz
      (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
      le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (page.bound.trans (by decide))
      hμ hk hτ hguard hslant
    rw [hB.price_eq,hB.price_eq] at hsum
    exact (hcost.toll hp page.bound hμ hk).not_gt (lt_of_lt_of_le (clear_price hh g hn page.floor).1 hsum)
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine Ladder.limit hle (fun _ h => (mem_palette.mp (hw h)).2) hstrict hk₀
      (fun l h hr h₀ => Plane.guarded hφ hf hsep hδ hb₀ hsmall hv hu h₀ (r:=l) (hroof' _ hr)) ?_
    intro h hU h₀ hguard
    obtain ⟨hp',hl⟩ := cut_succ.mp hU
    have hroof : h∈Banner.roof φ l a w (w+1) := hroof₀ (mem_palette.mpr ⟨hl.trans hi,(mem_palette.mp (hw hp')).2⟩)
    have hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (ζ z)) h := by
      intro z hz i j hij
      have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
      have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
      have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
      have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
      obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
        h₂ hμ.le h₃ h₄ hij
      exact ht h hp' z hz i j h₅ h₆
    have hsum := hSet.facet hf hδ ζ.injective hz
      (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
      le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (page.bound.trans (by decide))
      hμ hk₀ hk hτ hguard hslant
    rw [hB.price_eq,hB.price_eq] at hsum
    exact (hcost.toll hp page.bound hμ hk₀ hk).not_gt (lt_of_lt_of_le (clear_price hh g hn page.floor).1 hsum)
end Pine71.Swell
end

section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {rd : ℕ → ℕ → ℕ}
variable [Fintype ι] [CharP k 2130706433]
open Ladder


theorem interpolateLeadR (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ i∈range (l+1),∑ t ∈ range (w+1),
      Clipped.incrementR t₀ a w z H.totalDegree (Raw.index H) (width (toE H)) t*rd i t ≤ (l+1)*c) :
    ∃ i≤l,∃ t≤w,∃ U : Submodule E (Polynomial L),U ≤ Banner.palette l (Clipped.tailViewC φ a w z (w+1)) ∧
      (U ≤ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (rd i t)) ∧ ¬deduction (Clipped.tailViewC φ a w z (t+1)) (Clipped.tailViewC φ a w z (w+1)) U i := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
  have h₁ := archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := Clipped.view_incrementR hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((Clipped.base_top H).trans hZ) hM.meter.cap t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨i,hi,t,hw,hy⟩ := sieveLead (project_faithful hφ hh) (Or.inl hZ) (Or.inr hp₀) hs store_le
    (Clipped.view_startC φ a w z) (Clipped.view_monoC φ a w z)
    (fun _ => Clipped.view_finiteC) (fun t _ => (hr t).1)
    (fun P hP => Clipped.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP))) ht h₁
  refine ⟨i,hi,t,hw,_,?_,?_,hy⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨P,hP,rfl⟩
    exact Clipped.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP.1))
  refine Submodule.span_mono (Set.image_mono ?_)
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Pine71.Bevel
end

section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {rd : ℕ → ℕ → ℕ}
variable [Fintype ι] [CharP k 2130706433]
open Ladder


theorem interpolateLeadFlex (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = t₀) (hQ : topPair H=r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : FundedF H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ i∈range (l+1),∑ t ∈ range (w+1),
      DoubleCut.incrementBrook t₀ a w z q₀ r₀ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₀ (toE H)) t*rd i t ≤ (l+1)*c) :
    ∃ i≤l,∃ t≤w,∃ U : Submodule E (Polynomial L),U ≤ Banner.palette l (DoubleCut.tailViewC φ a w z q₀ r₀ (w+1)) ∧
      (U ≤ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (rd i t)) ∧ ¬deduction (DoubleCut.tailViewC φ a w z q₀ r₀ (t+1)) (DoubleCut.tailViewC φ a w z q₀ r₀ (w+1)) U i := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
  have h₁ := archive_surplusFlex hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := DoubleCut.view_incrementBrook hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨i,hi,t,hw,hy⟩ := sieveLead (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
    (DoubleCut.view_startC φ a w z q₀ r₀) (DoubleCut.view_monoC φ a w z q₀ r₀)
    (fun _ => DoubleCut.view_finiteC) (fun t _ => (hr t).1)
    (fun P hP => DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h => (caps.mp (stock_le h)).1) (store_le hP))) ht h₁
  refine ⟨i,hi,t,hw,_,?_,?_,hy⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨P,hP,rfl⟩
    exact DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h => (caps.mp (stock_le h)).1) (store_le hP.1))
  refine Submodule.span_mono (Set.image_mono ?_)
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Pine71.Bevel
end
end PartP16LeadViews

section PartP16LeadGarden
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option linter.all false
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

variable {z₀ f i' : ℕ}


def LeafTab (b u r v a w z₀ d n cost : ℕ) :=
  ∀ q,3≤q → q≤min u v → ∃ rd : ℕ → ℕ → ℕ,
    (∑ i∈range n,∑ t∈range (w+1),Clipped.incrementR r a w z₀ b u q t*rd i t) ≤ cost ∧
    ∀ i<n,∃ l,i≤l ∧ Basics b u a w l d ∧ ∀ t≤w,Mixed b u a w l d q t (rd i t)

theorem LeafTab.nil : LeafTab b u r v a w z₀ d 0 0 := by
  intro q _ _
  refine ⟨fun _ _ => 0,by simp,by simp⟩

theorem LeafTab.add {cost : ℕ} (ht : LeafTab b u r v a w z₀ d n cost)
    (hc : StreamCard b u r v a w z₀ l d c) (hl : n≤l+1) :
    LeafTab b u r v a w z₀ d (l+1) (cost+(l+1-n)*c) := by
  intro q hs hq
  obtain ⟨rd,hc₀,hr⟩ := ht q hs hq
  obtain ⟨p,hc₁,hp⟩ := hc.supply q hs hq
  refine ⟨fun i => if i<n then rd i else p,?_,?_⟩
  · rw [←sum_range_add_sum_Ico _ hl]
    refine Nat.add_le_add (le_trans (le_of_eq ?_) hc₀) ?_
    · exact sum_congr rfl fun i hi => by simp only [if_pos (mem_range.mp hi)]
    rw [←Nat.card_Ico n (l+1),←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    simp only [if_neg (not_lt.mpr (mem_Ico.mp hi).1)]
    exact hc₁
  intro i hi
  dsimp only
  split
  next h => exact hr i h
  exact ⟨l,by omega,hc.toBasics,hp⟩

structure LeafCard (b u r v a w z₀ l d c : ℕ) : Prop where
  big : cash b u ≤ 2*bill b u a w
  tab : LeafTab b u r v a w z₀ d (l+1) ((l+1)*c)

theorem LeafTab.done (ht : LeafTab b u r v a w z₀ d (l+1) n)
    (hm : cash b u ≤ 2*bill b u a w ∧ n≤(l+1)*c) :
    LeafCard b u r v a w z₀ l d c := by
  refine ⟨hm.1,fun q hs hq => ?_⟩
  obtain ⟨p,hc,hp⟩ := ht q hs hq
  exact ⟨p,hc.trans hm.2,hp⟩

def StemTab (b u r f q a w z₀ p d n cost : ℕ) :=
  ∃ rd : ℕ → ℕ → ℕ,
    (∑ i∈range n,∑ t∈range (w+1),DoubleCut.incrementBrook r a w z₀ p f b u q t*rd i t) ≤ cost ∧
    ∀ i<n,∃ l,i≤l ∧ Basics b u a w l d ∧ ∀ t≤w,Mixed b u a w l d q t (rd i t)

theorem StemTab.nil : StemTab b u r f q a w z₀ p d 0 0 := by
  refine ⟨fun _ _ => 0,by simp,by simp⟩

theorem StemTab.add {cost : ℕ} (ht : StemTab b u r f q a w z₀ p d n cost)
    (hc : Brook b u r f q a w z₀ p l d c) (hl : n≤l+1) :
    StemTab b u r f q a w z₀ p d (l+1) (cost+(l+1-n)*c) := by
  obtain ⟨rd,hc₀,hr⟩ := ht
  obtain ⟨p,hc₁,hp⟩ := hc.supply
  refine ⟨fun i => if i<n then rd i else p,?_,?_⟩
  · rw [←sum_range_add_sum_Ico _ hl]
    refine Nat.add_le_add (le_trans (le_of_eq ?_) hc₀) ?_
    · exact sum_congr rfl fun i hi => by simp only [if_pos (mem_range.mp hi)]
    rw [←Nat.card_Ico n (l+1),←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    simp only [if_neg (not_lt.mpr (mem_Ico.mp hi).1)]
    exact hc₁
  intro i hi
  dsimp only
  split
  next h => exact hr i h
  exact ⟨l,by omega,hc.toBasics,hp⟩

structure StemCard (b u r f q a w z₀ p l d c : ℕ) : Prop where
  main : f≠2
  big : cash b u ≤ 2*bill b u a w
  tab : StemTab b u r f q a w z₀ p d (l+1) ((l+1)*c)

theorem StemTab.done (ht : StemTab b u r f q a w z₀ p d (l+1) n)
    (hm : f≠2 ∧ cash b u ≤ 2*bill b u a w ∧ n≤(l+1)*c) :
    StemCard b u r f q a w z₀ p l d c := by
  refine ⟨hm.1,hm.2.1,?_⟩
  obtain ⟨p,hc,hp⟩ := ht
  exact ⟨p,hc.trans hm.2.2,hp⟩

end Pine71.Swell
end
end PartP16LeadGarden

section PartP16LeadPath
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option linter.all false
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

variable {z₀ f i' : ℕ}



def ClosedAt (b u r f q i j : ℕ) :=
  ∀ (k : Type) [Field k] [CharP k 2130706433]
    {fam : Family} {ρ : K →+* k} {R H : Form k} {D : Polynomial k} {S : Axis k}
    {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    [CharP E 2130706433] [Infinite E],
    Trace ρ fam D S → Inlet ρ fam R E → PrimeCase fam (fieldJet E ρ fam) R H →
    Raw.index H ≤ 14 → Raw.index H≠5 →
    H.totalDegree=b → Raw.index H=u → endWeight H=r →
    topPair H=f → Banner.width (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)=q →
    i≤altitude (131071+D.natDegree) H → altitude (131071+D.natDegree) H<j → False

def ClosedPlan (b u : ℕ) :=
  ∀ r f q,1≤r → 3*r≤q → 3≤q → q≤u → 2*f≤q → q≤2*f+r → q≤3*f →
    ClosedAt b u r f q (131071*b) ((b+u)*178324+1)

theorem ClosedAt.join (left : ClosedAt b u r f q i j) (right : ClosedAt b u r f q j i') :
    ClosedAt b u r f q i i' := by
  intro k _ _ fam ρ R H D S E _ _ _ _ _ τ g hh hu h₅ hb hi ht hf hq lo he
  rcases lt_or_ge (altitude (131071+D.natDegree) H) j with h|h
  · exact left k τ g hh hu h₅ hb hi ht hf hq lo h
  exact right k τ g hh hu h₅ hb hi ht hf hq h he

theorem Trace.haltClosedTall (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 14)
    (h₅ : Raw.index H≠5) (hp : ClosedPlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132140 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178305 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hspan := brook_span (toE H) hh.full.prime.ne_zero
  rw [DoubleCut.base_pair,DoubleCut.base_top] at hspan
  have hd' := altitude_degree d hh.prime.ne_zero
  have hqr : 3*endWeight H≤Banner.width (toE H) := by
    rw [←Clipped.base_top (E:=E)]
    suffices endWeight (toE H) ≤ Banner.width (toE H)/3 by omega
    refine Finset.sup_le fun x hx => ?_
    rw [Clipped.tag_eq]
    have h : Banner.tail x ≤ Banner.width (toE H) := highest scale _ x hx
    rw [Banner.tail_eq] at h
    omega
  exact hp _ _ _ hl hqr hm hw hspan.1 hspan.2.1 hspan.2.2 k τ g hh hu h₅ rfl rfl rfl rfl rfl
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd')
    (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178305 ≤ 178324))))

theorem ClosedAt.grove (hp : GroveLane b u r f q i j) :
    ClosedAt b u r f q i j := by
  intro k _ _ fam ρ R H D S E _ _ _ _ _ τ g hh hu h₅ hb hi ht hf hq lo he
  subst b u r f q
  let d := 131071+D.natDegree
  have hw := (Banner.width_bound (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hchoose := hp D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd' lo he (by omega)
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
    have hh₀ := leadingPole (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H) hh.full.prime.ne_zero (by
      rw [DoubleCut.base_pair,DoubleCut.base_top];exact hshape)
    exact rejectWillow hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh₀ h₅ hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)).trans hh.full.index.le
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

theorem ClosedAt.lead (hp : LeadLane b u r i j) :
    ClosedAt b u r f q i j := by
  intro k _ _ fam ρ R H D S E _ _ _ _ _ τ g hh hu h₅ hb hi ht hf hq lo he
  subst b u r f q
  let d := 131071+D.natDegree
  have hw := (Banner.width_bound (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  obtain ⟨a,w,z₀,t,l,d₀,c,hchoice,hfund⟩ := hp D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    lo he (by omega)
  rw [FundsB,Nat.add_sub_of_le hs] at hfund
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoice with ⟨rfl,rfl,p⟩|⟨rfl,rfl,p⟩|⟨rfl,p⟩
  · have hq := hw
    obtain ⟨r,hr,hs⟩ := p.tab _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨i,hi,n,hn,hbad⟩ := Bevel.interpolateLead hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (rd:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    obtain ⟨l',hi',bas,hmix⟩ := hs i (Nat.lt_succ_of_le hi)
    refine hbad (leadBound hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ ?_ hi' hn p.big bas (hmix n hn) τ.short he
      (fun _ hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂))
    intro y hy j
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨P,hP,rfl⟩ := hy
      exact (Banner.mem_palette.mp (Banner.project_cap φ (Banner.physically_le (Banner.archive_le hP.1)))).2 j
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [Polynomial.coeff_add];exact Submodule.add_mem _ h₁ h₂
    | smul a _ _ h => rw [Polynomial.coeff_smul];exact Submodule.smul_mem _ a h
  · have hq := hw
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · have hq := hw
    obtain ⟨r,hr,hs⟩ := p.supply _ (Plane.partial_width hh.full.derivative) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateR hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

theorem ClosedAt.leaf (page : LeafCard b u r v a w z₀ l d c)
    (hx : Bevel.Coverage b u a w z₀ w r u l d c i j 0 u) (hmax : q≤v) :
    ClosedAt b u r f q i j := by
  intro k _ _ fam ρ R H D S E _ _ _ _ _ τ g hh hu h₅ hb hi ht hf hq lo he
  subst b u r f q
  let d' := 131071+D.natDegree
  have hw := (Banner.width_bound (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hd' := altitude_degree d' hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hfund := hx D.natDegree (altitude d' H) (topSlope H-H.totalDegree) τ.short hd' lo he (Nat.zero_le _) (by omega)
  rw [FundsB,Nat.add_sub_of_le hs] at hfund
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he',hallow,hF⟩ := hfund
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  obtain ⟨rd,hcost,hs⟩ := page.tab _ hm (le_min hw hmax)
  obtain ⟨i,hi,n,hn,U,hcover,hU,had⟩ := Bevel.interpolateLeadR hh.toAtom τ.positive
    rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (rd:=rd) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF
    hcost
  obtain ⟨l',hi',bas,hmix⟩ := hs i (Nat.lt_succ_of_le hi)
  exact had (leadShade hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ hcover (Clipped.view_monoC φ _ _ _ (Nat.succ_le_succ hn))
    (Clipped.widen_roof φ) (fun _ => Clipped.widen_roof φ)
    hi' hn page.big bas (hmix n hn) τ.short he'
    (fun _ hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow (hU hy) hz h₁ h₂))

theorem ClosedAt.stem (page : StemCard b u r f q a w z₀ p l d c)
    (hx : Bevel.CoverF b u a w z₀ p r f l d c i j 0 u) :
    ClosedAt b u r f q i j := by
  intro k _ _ fam ρ R H D S E _ _ _ _ _ τ g hh hu h₅ hb hi ht hf hq lo he
  subst b u r f q
  let d' := 131071+D.natDegree
  have hw := (Banner.width_bound (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hd' := altitude_degree d' hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hfund := hx D.natDegree (altitude d' H) (topSlope H-H.totalDegree) τ.short hd' lo he (Nat.zero_le _) (by omega)
  rw [FundsBF,Nat.add_sub_of_le hs] at hfund
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he',hallow,hF⟩ := hfund
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  obtain ⟨rd,hcost,hs⟩ := page.tab
  obtain ⟨i,hi,n,hn,U,hcover,hU,had⟩ := Bevel.interpolateLeadFlex hh.toAtom τ.positive
    rfl rfl hS hS'
    (rd:=rd) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF
    (by erw [DoubleCut.span_brook page.main]; exact hcost)
  obtain ⟨l',hi',bas,hmix⟩ := hs i (Nat.lt_succ_of_le hi)
  exact had (leadShade hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ hcover (DoubleCut.view_monoC φ _ _ _ _ _ (Nat.succ_le_succ hn))
    (DoubleCut.roof_brook φ page.main) (fun _ => DoubleCut.roof_brook φ page.main)
    hi' hn page.big bas (hmix n hn) τ.short he'
    (fun _ hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow (hU hy) hz h₁ h₂))

theorem Trace.haltClosed (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (h₅ : Raw.index H≠5) (hp : ClosedPlan H.totalDegree (Raw.index H)) : False :=
  τ.haltClosedTall g hh (hu.trans (by decide)) h₅ hp

end Pine71.Swell
end
end PartP16LeadPath

section PartP16FenceWall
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
open Raw Tests Contact
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)}
local notation "ix" => Raw.index

variable {ρ : K →+* k} [CharP k 2130706433]
local notation "jets" => fieldJet E ρ f

variable {W V : Trial} {A U B J p d e x : ℕ}

variable {D : Polynomial k} {S : Banner.Axis k}

theorem Strip.summit (s : Summit b u p) : Strip b u p target := by
  intro k E _ _ _ _ _ _ _ ρ f R H D S src τ cp h hn hb hu
  exact s src hb hu h hn

def Tall (b u : ℕ) :=
  core b u ∧ u≠5 ∧ u≤14 ∧ Below b u (295+b) (128+u) (income b u)
instance (b u : ℕ) : Decidable (Tall b u) := by unfold Tall core narrow;infer_instance

theorem Strip.peak (hs : Tall b u) (hp : Swell.LeadPlan b u ∨ Swell.ClosedPlan b u) :
    Strip b u (income b u) target := by
  intro k E _ _ _ _ _ _ _ ρ f R H D S src τ cp h hn hb hu
  subst b u
  obtain ⟨hb,h₅,hu,ht⟩ := hs
  have hh : PrimeCase f (fieldJet E ρ f) R H := ⟨h,hb,fun h => (h₅ h).elim,ht.sound⟩
  have g : Inlet ρ f R E := ⟨src.seed,src.fits,src.table⟩
  rcases hp with hl|hc
  · exact τ.haltLeadTall g hh hu hl
  exact τ.haltClosedTall g hh hu h₅ hc

def Wall (b u : ℕ) := Strip b u (Start b u) target
def Foot (b u : ℕ) := Summit b u (Start b u)

theorem Wall.use (w : Wall b u) (src : Source ρ f R E) (τ : Swell.Trace ρ f D S)
    (cp : Cover u f jets R) (h : Rich f jets R H p) (hb : H.totalDegree=b) (hu : ix H=u) :
    (hits f jets H).card ≤ Start b u := by
  by_contra! hbig
  exact w src τ cp ⟨h.toAtom,h.full,hbig⟩ ((card_le_card h.full.inside).trans src.seed.count.symm.le) hb hu

def Boundary (P : ℕ → ℕ → Prop) (u i j : ℕ) := ∀ b,i≤b → b<j → P b u

theorem Boundary.stop {P : ℕ → ℕ → Prop} : Boundary P u j j := by
  intro b h h';omega

theorem Boundary.push {P : ℕ → ℕ → Prop} (x : P i u) (xs : Boundary P u (i+1) j) :
    Boundary P u i j := by
  intro b h h'
  rcases eq_or_lt_of_le h with he|hl
  · exact he ▸ x
  exact xs b hl h'

def Feet := ∀ b u, InRange b u → u≤4 → court.limit u<b → Foot b u
def Walls := ∀ b u, InRange b u → 5≤u → court.limit u<b → Wall b u

theorem guard_of (src : Source ρ f R E) (τ : Swell.Trace ρ f D S)
    (held : Held f jets R) (walls : Walls) : Guard f jets R := by
  intro Q q h hin he
  by_cases hl : ix Q≤4 ∨ Q.totalDegree≤court.limit (ix Q)
  · exact held Q h hin hl
  have hx := lt_of_not_ge (mt Or.inr hl)
  have he' := he.resolve_right (mt Or.inr hl)
  rw [ceiling,if_neg (mt Or.inr hl)]
  exact Wall.use (walls _ _ hin (by omega) hx) src τ ⟨held,fun hh => by omega⟩ h rfl rfl

theorem fence_of (src : Source ρ f R E) (τ : Swell.Trace ρ f D S)
    (feet : Feet) (walls : Walls) (paid : Paid) (nc : ∀ Q, ¬Winner f jets R Q) :
    Fence f jets R := by
  have held := held_of src τ feet nc
  have guard := guard_of src τ held walls
  have md := paid.moderate src τ guard
  constructor
  · intro Q h hin hx
    have hh : (hits f jets Q).card ≤ Start Q.totalDegree (ix Q) := by
      by_cases hl : ix Q≤4
      · have hb := held Q h hin (.inl hl)
        rwa [ceiling,if_neg (not_le_of_gt hx)] at hb
      exact Wall.use (walls _ _ hin (by omega) hx) src τ ⟨held,fun _ => md⟩ h rfl rfl
    unfold Start at hh
    split at hh
    · exact ⟨by assumption,hh⟩
    exact (h.large.not_ge hh).elim
  intro Q h hb hu
  have hq : Solo Q.totalDegree (ix Q) 145000000000000000 := by rw [hb,hu];exact degreeTwenty
  exact hq.reject src h src.fits τ


end Pine71.Credits
end
end PartP16FenceWall

section PartP16FenceBase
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
open Raw Tests Contact
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)}
local notation "ix" => Raw.index

variable {ρ : K →+* k} [CharP k 2130706433]
local notation "jets" => fieldJet E ρ f

variable {W V : Trial} {A U B J p d e x : ℕ}

theorem Eliminate.grid (s : Summit b u (openingPrice b u)) : Eliminate b u := by
  intro k _ E _ _ _ _ _ _ f ρ R H src _ hb hu h
  exact Summit.use s src hb hu h

def UpperFence := ∀ b u, Edge b u → 15≤u → Eliminate b u

theorem court_inside (h : possible court b u) :
    u≤12 ∧ b≤broad.limit u ∧ ¬ special15 b u ∧
    (u≤4 → (u=3 → 15≤b) → (u=4 → 18≤b) → False) := by
  have hc : limits court (fun b u => decide (u≤12 ∧ b≤broad.limit u ∧ ¬ special15 b u ∧
      (u≤4 → (u=3 → 15≤b) → (u=4 → 18≤b) → False))) = true := by decide +kernel
  exact of_decide_eq_true (limits_sound hc h)

theorem special_inside (h : special15 b u) :
    u≤12 ∧ b≤broad.limit u ∧ court.limit u<b ∧ InRange b u := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem Fence.range (fence : Fence f y R) (hr : Seed f y R)
    (h : Rich f y R H (openingPrice H.totalDegree (ix H))) (hi : InRange H.totalDegree (ix H)) :
    ix H≤12 ∧ H.totalDegree≤broad.limit (ix H) ∧
    (ix H≤4 → (ix H=3 → 15≤H.totalDegree) → (ix H=4 → 18≤H.totalDegree) → False) ∧
    (special15 H.totalDegree (ix H) → (hits f y H).card≤65000000000000000) := by
  rcases le_or_gt H.totalDegree (court.limit (ix H)) with le|gt
  · obtain ⟨a,b,c,d⟩ := court_inside (h.possible hr le)
    exact ⟨a,b,d,fun h => (c h).elim⟩
  obtain ⟨hs,hb⟩ := fence.outer H h hi gt
  obtain ⟨a,b,_⟩ := special_inside hs
  refine ⟨a,b,?_,fun _ => hb⟩
  unfold special15 at hs
  omega

theorem Fence.released (fence : Fence f y R) (hr : Seed f y R) : Released f y R := by
  intro Q h hp
  have hc : limits phase5 (fun b u => decide (InRange b u)) = true := by decide +kernel
  obtain ⟨_,hb,hc,hd⟩ := fence.range hr h (of_decide_eq_true (limits_sound hc hp))
  exact ⟨fun h => (not_lt_of_ge hb) h.2.2.2.1,hc,hd⟩

theorem Fence.first (src : Source ρ f R E) (fence : Fence f jets R) (high : UpperFence)
    (h : Raw.Opening f jets R H)
    (edge : (ix H≤12 ∧ H.totalDegree≤broad.limit (ix H)) ∨ Edge H.totalDegree (ix H)) :
    ∃ Q,Raw.Opening f jets R Q ∧ ix Q≤12 ∧ Q.totalDegree≤broad.limit (ix Q) := by
  obtain ⟨g⟩ := src.table
  rcases edge with inside|e
  · exact ⟨H,h,inside⟩
  have small : ∀ Q : Form k, Raw.Opening f jets R Q → InRange Q.totalDegree (ix Q) →
      ix Q≤12 ∧ Q.totalDegree≤broad.limit (ix Q) := by
    intro Q hq hi
    have hh := fence.range src.seed (openRich hq g src.seed (by have := hi.2.1;omega)) hi
    exact ⟨hh.1,hh.2.1⟩
  by_contra! hno
  have no : NoInside f jets R := by
    intro Q hq hi
    obtain ⟨hu,hb⟩ := small Q hq hi
    exact (hno Q hq hu).not_ge hb
  by_cases hu : ix H≤14
  · exact no H h ⟨e.1,hu,e.2.2.1,e.2.2.2.2⟩
  exact high _ _ e (by omega) src no rfl rfl (openRich h g src.seed e.2.1)


end Pine71.Credits
end
end PartP16FenceBase

section PartP16FenceLevel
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
open Raw Tests Contact
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)}
local notation "ix" => Raw.index

variable {ρ : K →+* k} [CharP k 2130706433]
local notation "jets" => fieldJet E ρ f

variable {W V : Trial} {A U B J p d e x : ℕ}

def modestCap (d e v : ℕ) :=
  if v≤12 ∧ e≤broad.limit v ∧ d<rankCost e v (openingPrice e v+1) then
    min (ceiling e v) (openingPrice e v) else ceiling e v

def LocalCap (f : Family) (y : K → Coord → E) (R : Form k) (d : ℕ) :=
  ∀ (Q : Form k) {p}, Rich f y R Q p → InRange Q.totalDegree (ix Q) →
    Below Q.totalDegree (ix Q) (295+Q.totalDegree) (128+ix Q)
      (max p (modestCap d Q.totalDegree (ix Q))) →
    (hits f y Q).card ≤ modestCap d Q.totalDegree (ix Q)

theorem localCap_of {F : Form k} (g : Concrete k f jets) (hr : Seed f jets R)
    (cp : Capped f jets R) (pick : Ranked f jets R H)
    (hd : rankCost H.totalDegree (ix H) (hits f jets H).card ≤ d) : LocalCap f jets F d := by
  intro Q p h hin hb
  by_contra! hbig
  have h₀ : Rich f jets F Q (max p (modestCap d Q.totalDegree (ix Q))) :=
    ⟨h.toAtom,h.full,max_lt h.large hbig⟩
  have ha : Atom R Q := ⟨h.prime,return_factor hr g.toSetup h₀ hb,h.positive⟩
  have hh : Rich f jets R Q p := ⟨ha,h.full,h.large⟩
  refine hbig.not_ge ?_
  unfold modestCap
  split
  · rename_i h₁
    refine le_min (cp Q hh hin) ?_
    by_contra! hgt
    exact h₁.2.2.not_ge ((rankCost_mono hgt).trans ((pick.1 Q ha ⟨h₁.1,h₁.2.1⟩ hgt).trans hd))
  exact cp Q hh hin

structure Level where
  W : Trial
  A : ℕ
  U : ℕ
  n : ℕ
  tax : Taxed W A U

namespace Level
variable {L J : Level} {T : List Level}

def accepts (L J : Level) (e v m : ℕ) :=
  decide (J.W.r≤L.W.r+e ∧ J.W.t≤L.W.t+v ∧ L.W.z≤J.W.z ∧
    Ahead e v (L.W.price v) J.W.z ∧ L.A≤J.A+e ∧ L.U≤J.U+v ∧ L.n+m≤J.n)

def checks (d : ℕ) (L : Level) (T : List Level) :=
  decide (0<L.A ∧ 0<L.U ∧ L.n + 295 + L.W.price L.U < target) &&
  limits L.W (fun e v =>
    let m := modestCap d e v
    decide (InRange e v ∧ Below e v (295+e) (128+v) (max (L.W.price v) m)) &&
    (decide (m≤L.W.price v) || T.any (fun J => L.accepts J e v m)))

def avoids (f : Family) (y : K → Coord → E) (R : Form k) (L : Level) :=
  ∀ (P : Form k), Reserve f y R P L.W →
    R.totalDegree ≤ L.A+P.totalDegree → ix R ≤ L.U+ix P →
    (hits f y P).card ≤ L.n → False

theorem advance (g : Concrete k f y) (hr : Seed f y R)
    (hd : Reserve f y R P L.W)
    (ha : R.totalDegree ≤ L.A+P.totalDegree) (hu : ix R ≤ L.U+ix P)
    (hn : (hits f y P).card ≤ L.n) (hq : Excess f y R P Q L.W)
    (h : Rich f y R Q (L.W.price (ix Q))) (hm : (hits f y Q).card ≤ m)
    (hx : L.accepts J Q.totalDegree (ix Q) m) (hj : avoids f y R J) : False := by
  obtain ⟨hr₁,ht₁,hz,ho,ha₁,hu₁,hn₁⟩ := of_decide_eq_true hx
  obtain ⟨hd,hp⟩ := hd
  have hf := (hp.narrow le_rfl le_rfl le_rfl le_rfl hz).two (h.prior g.toSetup ho.sound) hq.coprime
  rw [←map_mul] at hf
  have he := ne_zero_of_dvd_ne_zero hr.ne hd
  refine hj (P*Q) ⟨hq.joint,hf.narrow le_rfl le_rfl hr₁ ht₁ le_rfl⟩ ?_ ?_ ?_
  · rw [totalDegree_mul_of_isDomain he h.prime.ne_zero];omega
  · rw [index_mul he h.prime.ne_zero];omega
  unfold hits
  rw [locus_mul]
  exact card_union_le .. |>.trans ((Nat.add_le_add hn hm).trans hn₁)

theorem avoid (g : Concrete k f y) (hr : Seed f y R)
    (cp : LocalCap f y R d) (ok : L.checks d T)
    (past : ∀ J ∈ T, avoids f y R J) : avoids f y R L := by
  intro P hd ha hu hn
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hA,hU,hcost⟩ := of_decide_eq_true h₀
  obtain ⟨Q,hq⟩ := hr.retry_cap (W:=L.W) g.toSetup hd.1 hu
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn _) _) hcost)
  obtain ⟨h,hb⟩ := hq.focus_tax g hr L.tax hA hU
    (by rw [limitA,if_neg (Nat.ne_of_gt hA)];exact ha)
    (by rw [limitU,if_neg (Nat.ne_of_gt hU)];exact hu) hd
  obtain ⟨hi,hj⟩ := Bool.and_eq_true_iff.mp (limits_sound h₁ (h.possible hr hb))
  obtain ⟨hin,hl⟩ := of_decide_eq_true hi
  have hm := cp Q h hin hl
  rcases Bool.or_eq_true_iff.mp hj with hd'|ht
  · exact h.large.not_ge (hm.trans (of_decide_eq_true hd'))
  obtain ⟨J,hJ,hx⟩ := List.any_eq_true.mp ht
  exact advance g hr hd ha hu hn hq h hm hx (past J hJ)

def sequence (d : ℕ) : List Level → Bool
  | [] => true
  | L::ls => checks d L ls && sequence d ls

theorem chain (g : Concrete k f y) (hr : Seed f y R) (cp : LocalCap f y R d)
    (h : sequence d T) : ∀ J ∈ T, avoids f y R J := by
  induction T with
  | nil => simp
  | cons L T ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    intro J hj
    rcases List.mem_cons.mp hj with rfl|hx
    · exact avoid g hr cp a (ih b)
    exact ih b _ hx

end Level


end Pine71.Credits
end
end PartP16FenceLevel

section PartP16FenceLow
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
open Raw Tests Contact
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)}
local notation "ix" => Raw.index

variable {ρ : K →+* k} [CharP k 2130706433]
local notation "jets" => fieldJet E ρ f

variable {W V : Trial} {A U B J p d e x : ℕ}

def Modest (b u : ℕ) :=
  ∀ {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
    {ρ : K →+* k} {f : Family} {R H : Form k},
    Source ρ f R E → Capped f (fieldJet E ρ f) R → Ranked f (fieldJet E ρ f) R H →
    Rich f (fieldJet E ρ f) R H (openingPrice b u) → H.totalDegree=b → Raw.index H=u → False

def available (b u d : ℕ) (L : Level) :=
  InRange b u ∧ L.W.r≤b ∧ L.W.t≤u ∧ Ahead b u (openingPrice b u) L.W.z ∧
  rankCost b u (ceiling b u)≤d ∧ ceiling b u ≤ L.n

instance (L : Level) : Decidable (available b u d L) := by unfold available;infer_instance

theorem Modest.check {L : Level} {T : List Level} (hs : Level.sequence d (L::T))
    (ok : available b u d L) (aux : TwinPlan b u (openingPrice b u) L.A L.U) :
    Modest b u := by
  intro k E _ _ _ _ _ _ _ ρ f R H src cp rank h hb hu
  subst b u
  obtain ⟨g⟩ := src.table
  obtain ⟨hin,hd,hi,ho,hc,h₀⟩ := ok
  have hn := cp H h hin
  obtain ⟨F,hF,hA,hU⟩ := aux.seed src h src.fits
  have hr : Rich f (fieldJet E ρ f) (H*F) H (openingPrice H.totalDegree (ix H)) :=
    ⟨⟨h.prime,dvd_mul_right ..,h.positive⟩,h.full,h.large⟩
  have ht := localCap_of (F:=H*F) g src.seed cp rank ((rankCost_mono hn).trans hc)
  have he := right_ne_zero_of_mul hF.ne
  refine Level.chain g hF ht hs L List.mem_cons_self H
    (hr.reserve g.toSetup hd hi ho.sound) ?_ ?_ (hn.trans h₀)
  · rw [totalDegree_mul_of_isDomain h.prime.ne_zero he];omega
  rw [index_mul h.prime.ne_zero he];omega

def LowCases :=
  (∀ b u, possible court b u → u≤4 → openingPrice b u < ceiling b u → Modest b u) ∧
  (∀ b u, special15 b u → Modest b u)

variable {D : Polynomial k} {S : Banner.Axis k}

theorem closeLower (src : Source ρ f R E) (τ : Swell.Trace ρ f D S)
    (feet : Feet) (walls : Walls) (upper : UpperFence) (paid : Paid) (low : LowCases)
    (nc : ∀ Q, ¬Winner f jets R Q)
    (h : Raw.Opening f jets R H)
    (e : (ix H≤12 ∧ H.totalDegree≤broad.limit (ix H)) ∨ Edge H.totalDegree (ix H)) : False := by
  obtain ⟨g⟩ := src.table
  have fence := fence_of src τ feet walls paid nc
  have cp := capped_of g src.seed fence nc
  obtain ⟨P,hP,hb,hu,pick⟩ := src.seed.start_rank g (fence.first src upper h e)
  have hin : InRange P.totalDegree (ix P) := by
    have hc : limits broad (fun b u => decide (InRange b u)) = true := by decide +kernel
    exact of_decide_eq_true (limits_sound hc hb)
  rcases le_or_gt P.totalDegree (court.limit (ix P)) with le|gt
  · have hp := hP.possible src.seed (W:=court) le
    by_cases ht : 5 ≤ ix P
    · exact paid.close src τ cp (fence.released src.seed) pick hP hp ht
    exact low.1 _ _ hp (by omega) (hP.large.trans_le (cp P hP hin)) src cp pick hP rfl rfl
  exact low.2 _ _ (fence.outer P hP hin gt).1 src cp pick hP rfl rfl

end Pine71.Credits
end
end PartP16FenceLow

section PartP16LeadHarvest
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option linter.all false
noncomputable section

namespace Pine71.Swell.Harvest
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)


theorem Offer.pos {w u : ℕ} {y : ℚ} (ho : Offer b u a w l e k y)
    (ht : fuel b u ≤ 2*bill b u a w) : 0<k := by
  by_contra! h
  have he : k = 0 := by omega
  subst k
  have hg := ho.gain
  have h₀ := ho.above
  have h₁ := ho.cap
  unfold Cut at hg
  have hy : 0<y := by simpa using h₀
  have hs : (0:ℚ)<y/1069 := by positivity
  have hd : (both b u a w l:ℚ)/(y/1069)<fuel b u := by
    norm_num at hg
    apply lt_of_le_of_lt _ hg
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  rw [div_lt_iff₀ hs] at hd
  have hf : (fuel b u:ℚ)*(y/1069) ≤ 2*bill b u a w*(l:ℚ) :=
    mul_le_mul (by exact_mod_cast ht) (by linarith) hs.le (by positivity)
  have he := hd.trans_le hf
  unfold both at he
  push_cast at he
  linarith

open Ladder Banner
variable {U₀ : Submodule E (Polynomial Φ)}
theorem leadShade {W' T' : Submodule E Φ} [Module.Finite E W'] (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (hw : U₀ ≤ Banner.palette s W') (hle : T' ≤ W')
    (hroof₀ : Banner.palette l W' ≤ Banner.roof φ l a w (w+1))
    (hroof' : ∀ j,Banner.palette j T' ≤ Banner.roof φ j a w (n+1))
    (hi : i≤l) (hhw : n≤w) (cashOK : fuel b u₁ ≤ 2*bill b u₁ a w)
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1069) (he : e≤m)
    (ht : ∀ h∈U₀,∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    deduction T' W' U₀ i := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨ζ₀,hδ⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn page.floor hp hr hφ hf
  have hv : Plane.Multiplicity φ ζ₀ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hδ hSet.model.law (hm rfl)
    · exact Plane.single φ ζ₀
  have hb₀ : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  have hsmall := page.small
  rw [←hh.degree] at hsmall
  have hstrict : i<2130706433 := hi.trans_lt (page.bound.trans (by decide))
  obtain ⟨_,_,hu₀,_,_,_,hs₀,ht₀,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ := ho.pos cashOK
    refine Ladder.limit hle (fun _ h => (mem_palette.mp (hw h)).2) hstrict hk₀
      (fun l h hr h₀ => Plane.guarded hφ hf hsep hδ hb₀ hsmall hv hu h₀ (r:=l) (hroof' _ hr)) ?_
    intro h hU h₀ hguard
    obtain ⟨hp',hl⟩ := cut_succ.mp hU
    have hroof : h∈Banner.roof φ l a w (w+1) := hroof₀ (mem_palette.mpr ⟨hl.trans hi,(mem_palette.mp (hw hp')).2⟩)
    have hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (ζ z)) h := by
      intro z hz i j hij
      have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
      have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
      have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
      have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
      obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
        h₂ hμ.le h₃ h₄ hij
      exact ht h hp' z hz i j h₅ h₆
    have hsum := hSet.combined hf hδ ζ.injective hz
      (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
      le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (page.bound.trans (by decide))
      hμ hk hτ hguard hslant
    rw [hB.price_eq,hB.price_eq] at hsum
    exact (hcost.toll hp page.bound hμ hk).not_gt (lt_of_lt_of_le (clear_price hh g hn page.floor).1 hsum)
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine Ladder.limit hle (fun _ h => (mem_palette.mp (hw h)).2) hstrict hk₀
      (fun l h hr h₀ => Plane.guarded hφ hf hsep hδ hb₀ hsmall hv hu h₀ (r:=l) (hroof' _ hr)) ?_
    intro h hU h₀ hguard
    obtain ⟨hp',hl⟩ := cut_succ.mp hU
    have hroof : h∈Banner.roof φ l a w (w+1) := hroof₀ (mem_palette.mpr ⟨hl.trans hi,(mem_palette.mp (hw hp')).2⟩)
    have hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (ζ z)) h := by
      intro z hz i j hij
      have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
      have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
      have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
      have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
      obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
        h₂ hμ.le h₃ h₄ hij
      exact ht h hp' z hz i j h₅ h₆
    have hsum := hSet.facet hf hδ ζ.injective hz
      (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
      le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (page.bound.trans (by decide))
      hμ hk₀ hk hτ hguard hslant
    rw [hB.price_eq,hB.price_eq] at hsum
    exact (hcost.toll hp page.bound hμ hk₀ hk).not_gt (lt_of_lt_of_le (clear_price hh g hn page.floor).1 hsum)
end Pine71.Swell.Harvest
end

noncomputable section

namespace Pine71.Swell.Harvest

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

variable {z₀ f i' : ℕ}


def StemTab (b u r f q a w z₀ p d n cost : ℕ) :=
  ∃ rd : ℕ → ℕ → ℕ,
    (∑ i∈range n,∑ t∈range (w+1),DoubleCut.incrementBrook r a w z₀ p f b u q t*rd i t) ≤ cost ∧
    ∀ i<n,∃ l,i≤l ∧ Basics b u a w l d ∧ ∀ t≤w,Mixed b u a w l d q t (rd i t)

theorem StemTab.nil : StemTab b u r f q a w z₀ p d 0 0 := by
  refine ⟨fun _ _ => 0,by simp,by simp⟩

theorem StemTab.add {cost : ℕ} (ht : StemTab b u r f q a w z₀ p d n cost)
    (hc : Brook b u r f q a w z₀ p l d c) (hl : n≤l+1) :
    StemTab b u r f q a w z₀ p d (l+1) (cost+(l+1-n)*c) := by
  obtain ⟨rd,hc₀,hr⟩ := ht
  obtain ⟨p,hc₁,hp⟩ := hc.supply
  refine ⟨fun i => if i<n then rd i else p,?_,?_⟩
  · rw [←sum_range_add_sum_Ico _ hl]
    refine Nat.add_le_add (le_trans (le_of_eq ?_) hc₀) ?_
    · exact sum_congr rfl fun i hi => by simp only [if_pos (mem_range.mp hi)]
    rw [←Nat.card_Ico n (l+1),←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    simp only [if_neg (not_lt.mpr (mem_Ico.mp hi).1)]
    exact hc₁
  intro i hi
  dsimp only
  split
  next h => exact hr i h
  exact ⟨l,by omega,hc.toBasics,hp⟩

structure StemCard (b u r f q a w z₀ p l d c : ℕ) : Prop where
  main : f≠2
  big : fuel b u ≤ 2*bill b u a w
  tab : StemTab b u r f q a w z₀ p d (l+1) ((l+1)*c)

theorem StemTab.done (ht : StemTab b u r f q a w z₀ p d (l+1) n)
    (hm : f≠2 ∧ fuel b u ≤ 2*bill b u a w ∧ n≤(l+1)*c) :
    StemCard b u r f q a w z₀ p l d c := by
  refine ⟨hm.1,hm.2.1,?_⟩
  obtain ⟨p,hc,hp⟩ := ht
  exact ⟨p,hc.trans hm.2.2,hp⟩

end Pine71.Swell.Harvest
end
end PartP16LeadHarvest

section PartP16LeadTimber
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option linter.all false
noncomputable section

namespace Pine71.Swell.Timber
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)


theorem Offer.pos {w u : ℕ} {y : ℚ} (ho : Offer b u a w l e k y)
    (ht : fuel b u ≤ 2*timberBill b u a w) : 0<k := by
  by_contra! h
  have he : k = 0 := by omega
  subst k
  have hg := ho.gain
  have h₀ := ho.above
  have h₁ := ho.cap
  unfold Cut at hg
  have hy : 0<y := by simpa using h₀
  have hs : (0:ℚ)<y/1069 := by positivity
  have hd : (timberBoth b u a w l:ℚ)/(y/1069)<fuel b u := by
    norm_num at hg
    apply lt_of_le_of_lt _ hg
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  rw [div_lt_iff₀ hs] at hd
  have hf : (fuel b u:ℚ)*(y/1069) ≤ 2*timberBill b u a w*(l:ℚ) :=
    mul_le_mul (by exact_mod_cast ht) (by linarith) hs.le (by positivity)
  have he := hd.trans_le hf
  unfold timberBoth at he
  push_cast at he
  linarith

open Ladder Banner
variable {U₀ : Submodule E (Polynomial Φ)}
theorem leadShade {W' T' : Submodule E Φ} [Module.Finite E W'] (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1) (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (hw : U₀ ≤ Banner.palette s W') (hle : T' ≤ W')
    (hroof₀ : Banner.palette l W' ≤ Banner.roof φ l a w (w+1))
    (hroof' : ∀ j,Banner.palette j T' ≤ Banner.roof φ j a w (n+1))
    (hi : i≤l) (hhw : n≤w) (cashOK : fuel b u₁ ≤ 2*timberBill b u₁ a w)
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1069) (he : e≤m)
    (ht : ∀ h∈U₀,∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    deduction T' W' U₀ i := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨ζ₀,hδ⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn page.floor hp hr hx' htop hφ hf
  have hv : Plane.Multiplicity φ ζ₀ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hδ hSet.model.law (hm rfl)
    · exact Plane.single φ ζ₀
  have hb₀ : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  have hsmall := page.small
  rw [←hh.degree] at hsmall
  have hstrict : i<2130706433 := hi.trans_lt (page.bound.trans (by decide))
  obtain ⟨_,_,hu₀,_,_,_,hs₀,ht₀,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ := ho.pos cashOK
    refine Ladder.limit hle (fun _ h => (mem_palette.mp (hw h)).2) hstrict hk₀
      (fun l h hr h₀ => Plane.guarded hφ hf hsep hδ hb₀ hsmall hv hu h₀ (r:=l) (hroof' _ hr)) ?_
    intro h hU h₀ hguard
    obtain ⟨hp',hl⟩ := cut_succ.mp hU
    have hroof : h∈Banner.roof φ l a w (w+1) := hroof₀ (mem_palette.mpr ⟨hl.trans hi,(mem_palette.mp (hw hp')).2⟩)
    have hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (ζ z)) h := by
      intro z hz i j hij
      have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
      have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
      have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
      have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
      obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
        h₂ hμ.le h₃ h₄ hij
      exact ht h hp' z hz i j h₅ h₆
    have hsum := hSet.combined hf hδ ζ.injective hz
      (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
      le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (page.bound.trans (by decide))
      hμ hk hτ hguard hslant
    rw [Tile.timberPrice_eq hB,Tile.timberPrice_eq hB] at hsum
    exact (hcost.toll hp page.bound hμ hk).not_gt (lt_of_lt_of_le (clear_price hh g hn page.floor).1 hsum)
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine Ladder.limit hle (fun _ h => (mem_palette.mp (hw h)).2) hstrict hk₀
      (fun l h hr h₀ => Plane.guarded hφ hf hsep hδ hb₀ hsmall hv hu h₀ (r:=l) (hroof' _ hr)) ?_
    intro h hU h₀ hguard
    obtain ⟨hp',hl⟩ := cut_succ.mp hU
    have hroof : h∈Banner.roof φ l a w (w+1) := hroof₀ (mem_palette.mpr ⟨hl.trans hi,(mem_palette.mp (hw hp')).2⟩)
    have hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (ζ z)) h := by
      intro z hz i j hij
      have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
      have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
      have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
      have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
      obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
        h₂ hμ.le h₃ h₄ hij
      exact ht h hp' z hz i j h₅ h₆
    have hsum := hSet.facet hf hδ ζ.injective hz
      (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
      le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (page.bound.trans (by decide))
      hμ hk₀ hk hτ hguard hslant
    rw [Tile.timberPrice_eq hB,Tile.timberPrice_eq hB] at hsum
    exact (hcost.toll hp page.bound hμ hk₀ hk).not_gt (lt_of_lt_of_le (clear_price hh g hn page.floor).1 hsum)
end Pine71.Swell.Timber
end

noncomputable section

namespace Pine71.Swell.Timber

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

variable {z₀ f i' : ℕ}


def StemTab (b u r f q a w z₀ p d n cost : ℕ) :=
  ∃ rd : ℕ → ℕ → ℕ,
    (∑ i∈range n,∑ t∈range (w+1),DoubleCut.incrementBrook r a w z₀ p f b u q t*rd i t) ≤ cost ∧
    ∀ i<n,∃ l,i≤l ∧ Basics b u a w l d ∧ ∀ t≤w,Mixed b u a w l d q t (rd i t)

theorem StemTab.nil : StemTab b u r f q a w z₀ p d 0 0 := by
  refine ⟨fun _ _ => 0,by simp,by simp⟩

theorem StemTab.add {cost : ℕ} (ht : StemTab b u r f q a w z₀ p d n cost)
    (hc : Brook b u r f q a w z₀ p l d c) (hl : n≤l+1) :
    StemTab b u r f q a w z₀ p d (l+1) (cost+(l+1-n)*c) := by
  obtain ⟨rd,hc₀,hr⟩ := ht
  obtain ⟨p,hc₁,hp⟩ := hc.supply
  refine ⟨fun i => if i<n then rd i else p,?_,?_⟩
  · rw [←sum_range_add_sum_Ico _ hl]
    refine Nat.add_le_add (le_trans (le_of_eq ?_) hc₀) ?_
    · exact sum_congr rfl fun i hi => by simp only [if_pos (mem_range.mp hi)]
    rw [←Nat.card_Ico n (l+1),←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    simp only [if_neg (not_lt.mpr (mem_Ico.mp hi).1)]
    exact hc₁
  intro i hi
  dsimp only
  split
  next h => exact hr i h
  exact ⟨l,by omega,hc.toBasics,hp⟩

structure StemCard (b u r f q a w z₀ p l d c : ℕ) : Prop where
  main : f≠2
  big : fuel b u ≤ 2*timberBill b u a w
  tab : StemTab b u r f q a w z₀ p d (l+1) ((l+1)*c)

theorem StemTab.done (ht : StemTab b u r f q a w z₀ p d (l+1) n)
    (hm : f≠2 ∧ fuel b u ≤ 2*timberBill b u a w ∧ n≤(l+1)*c) :
    StemCard b u r f q a w z₀ p l d c := by
  refine ⟨hm.1,hm.2.1,?_⟩
  obtain ⟨p,hc,hp⟩ := ht
  exact ⟨p,hc.trans hm.2.2,hp⟩

end Pine71.Swell.Timber
end
end PartP16LeadTimber

section PartP16LeadCanopy
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option linter.all false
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

variable {z₀ f i' : ℕ}



def CrownAt (b u r f q i j : ℕ) :=
  ∀ (k : Type) [Field k] [CharP k 2130706433]
    {fam : Family} {ρ : K →+* k} {R H : Form k} {D : Polynomial k} {S : Axis k}
    {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    [CharP E 2130706433] [Infinite E],
    Trace ρ fam D S → Inlet ρ fam R E → PrimeCase fam (fieldJet E ρ fam) R H →
    Harvest.budget H.totalDegree (Raw.index H)<(hits fam (fieldJet E ρ fam) H).card →
    Raw.index H ≤ 12 → Raw.index H≠5 →
    H.totalDegree=b → Raw.index H=u → endWeight H=r →
    topPair H=f → Banner.width (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)=q →
    i≤altitude (131071+D.natDegree) H → altitude (131071+D.natDegree) H<j → False

def CrownPlan (b u : ℕ) :=
  ∀ r f q,1≤r → 3*r≤q → 3≤q → q≤u → 2*f≤q → q≤2*f+r → q≤3*f →
    CrownAt b u r f q (131071*b) ((b+u)*178324+1)

theorem CrownAt.join (left : CrownAt b u r f q i j) (right : CrownAt b u r f q j i') :
    CrownAt b u r f q i i' := by
  intro k _ _ fam ρ R H D S E _ _ _ _ _ τ g hh hn hu h₅ hb hi ht hf hq lo he
  rcases lt_or_ge (altitude (131071+D.natDegree) H) j with h|h
  · exact left k τ g hh hn hu h₅ hb hi ht hf hq lo h
  exact right k τ g hh hn hu h₅ hb hi ht hf hq h he

theorem Trace.haltCrown (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hn : Harvest.budget H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (h₅ : Raw.index H≠5) (hp : CrownPlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132140 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178305 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hspan := brook_span (toE H) hh.full.prime.ne_zero
  rw [DoubleCut.base_pair,DoubleCut.base_top] at hspan
  have hd' := altitude_degree d hh.prime.ne_zero
  have hqr : 3*endWeight H≤Banner.width (toE H) := by
    rw [←Clipped.base_top (E:=E)]
    suffices endWeight (toE H) ≤ Banner.width (toE H)/3 by omega
    refine Finset.sup_le fun x hx => ?_
    rw [Clipped.tag_eq]
    have h : Banner.tail x ≤ Banner.width (toE H) := highest scale _ x hx
    rw [Banner.tail_eq] at h
    omega
  exact hp _ _ _ hl hqr hm hw hspan.1 hspan.2.1 hspan.2.2 k τ g hh hn hu h₅ rfl rfl rfl rfl rfl
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd')
    (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178305 ≤ 178324))))

theorem CrownAt.lift (hx : ClosedAt b u r f q i j) : CrownAt b u r f q i j := by
  intro k _ _ fam ρ R H D S E _ _ _ _ _ τ g hh _ hu h₅ hb hi ht hf hq lo he
  exact hx k τ g hh (hu.trans (by decide)) h₅ hb hi ht hf hq lo he

theorem CrownAt.stem (page : Harvest.StemCard b u r f q a w z₀ p l d c)
    (hx : Bevel.CoverF b u a w z₀ p r f l d c i j 0 u) :
    CrownAt b u r f q i j := by
  intro k _ _ fam ρ R H D S E _ _ _ _ _ τ g hh extra hu h₅ hb hi ht hf hq lo he
  subst b u r f q
  let d' := 131071+D.natDegree
  have hw := (Banner.width_bound (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hd' := altitude_degree d' hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hfund := hx D.natDegree (altitude d' H) (topSlope H-H.totalDegree) τ.short hd' lo he (Nat.zero_le _) (by omega)
  rw [FundsBF,Nat.add_sub_of_le hs] at hfund
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he',hallow,hF⟩ := hfund
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  obtain ⟨rd,hcost,hs⟩ := page.tab
  obtain ⟨i,hi,n,hn,U,hcover,hU,had⟩ := Bevel.interpolateLeadFlex hh.toAtom τ.positive
    rfl rfl hS hS'
    (rd:=rd) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF
    (by erw [DoubleCut.span_brook page.main]; exact hcost)
  obtain ⟨l',hi',bas,hmix⟩ := hs i (Nat.lt_succ_of_le hi)
  exact had (Harvest.leadShade hh.full table extra hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ hcover (DoubleCut.view_monoC φ _ _ _ _ _ (Nat.succ_le_succ hn))
    (DoubleCut.roof_brook φ page.main) (fun _ => DoubleCut.roof_brook φ page.main)
    hi' hn page.big bas (hmix n hn) τ.short he'
    (fun _ hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow (hU hy) hz h₁ h₂))

theorem ClosedAt.timber (page : Timber.StemCard b u r f q a w z₀ p l d c)
    (hx : Bevel.CoverF b u a w z₀ p r f l d c i j 0 u) (htop : r≤1)
    (srt : b ≤ 20 ∧ 6 ≤ u ∧ u ≤ 7 ∧ 90000000000 ≤ Timber.fuel b u) :
    ClosedAt b u r f q i j := by
  intro k _ _ fam ρ R H D S E _ _ _ _ _ τ g hh hu h₅ hb hi ht hf hq lo he
  subst b u r f q
  let d' := 131071+D.natDegree
  have hw := (Banner.width_bound (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hd' := altitude_degree d' hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hfund := hx D.natDegree (altitude d' H) (topSlope H-H.totalDegree) τ.short hd' lo he (Nat.zero_le _) (by omega)
  rw [FundsBF,Nat.add_sub_of_le hs] at hfund
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he',hallow,hF⟩ := hfund
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  obtain ⟨rd,hcost,hs⟩ := page.tab
  obtain ⟨i,hi,n,hn,U,hcover,hU,had⟩ := Bevel.interpolateLeadFlex hh.toAtom τ.positive
    rfl rfl hS hS'
    (rd:=rd) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF
    (by erw [DoubleCut.span_brook page.main]; exact hcost)
  obtain ⟨l',hi',bas,hmix⟩ := hs i (Nat.lt_succ_of_le hi)
  exact had (Timber.leadShade hh.full table hh.large hh.band (hh.toAtom.short g.seed) srt (by rw [Clipped.base_top];exact htop) hh.mixed hφ hf
    ρ hcover (DoubleCut.view_monoC φ _ _ _ _ _ (Nat.succ_le_succ hn))
    (DoubleCut.roof_brook φ page.main) (fun _ => DoubleCut.roof_brook φ page.main)
    hi' hn page.big bas (hmix n hn) τ.short he'
    (fun _ hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow (hU hy) hz h₁ h₂))

end Pine71.Swell
end
end PartP16LeadCanopy

section PartP16LeadArbor
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option Elab.async false
noncomputable section

namespace Pine71.Swell.Timber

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

variable {z₀ f i' : ℕ}


def LeafTab (b u r v a w z₀ d n cost : ℕ) :=
  ∀ q,3≤q → q≤min u v → ∃ rd : ℕ → ℕ → ℕ,
    (∑ i∈range n,∑ t∈range (w+1),Clipped.incrementR r a w z₀ b u q t*rd i t) ≤ cost ∧
    ∀ i<n,∃ l,i≤l ∧ Basics b u a w l d ∧ ∀ t≤w,Mixed b u a w l d q t (rd i t)

theorem LeafTab.nil : LeafTab b u r v a w z₀ d 0 0 := by
  intro q _ _
  refine ⟨fun _ _ => 0,by simp,by simp⟩

theorem LeafTab.add {cost : ℕ} (ht : LeafTab b u r v a w z₀ d n cost)
    (hc : StreamCard b u r v a w z₀ l d c) (hl : n≤l+1) :
    LeafTab b u r v a w z₀ d (l+1) (cost+(l+1-n)*c) := by
  intro q hs hq
  obtain ⟨rd,hc₀,hr⟩ := ht q hs hq
  obtain ⟨p,hc₁,hp⟩ := hc.supply q hs hq
  refine ⟨fun i => if i<n then rd i else p,?_,?_⟩
  · rw [←sum_range_add_sum_Ico _ hl]
    refine Nat.add_le_add (le_trans (le_of_eq ?_) hc₀) ?_
    · exact sum_congr rfl fun i hi => by simp only [if_pos (mem_range.mp hi)]
    rw [←Nat.card_Ico n (l+1),←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    simp only [if_neg (not_lt.mpr (mem_Ico.mp hi).1)]
    exact hc₁
  intro i hi
  dsimp only
  split
  next h => exact hr i h
  exact ⟨l,by omega,hc.toBasics,hp⟩

structure LeafCard (b u r v a w z₀ l d c : ℕ) : Prop where
  big : fuel b u ≤ 2*timberBill b u a w
  tab : LeafTab b u r v a w z₀ d (l+1) ((l+1)*c)

theorem LeafTab.done (ht : LeafTab b u r v a w z₀ d (l+1) n)
    (hm : fuel b u ≤ 2*timberBill b u a w ∧ n≤(l+1)*c) :
    LeafCard b u r v a w z₀ l d c := by
  refine ⟨hm.1,fun q hs hq => ?_⟩
  obtain ⟨p,hc,hp⟩ := ht q hs hq
  exact ⟨p,hc.trans hm.2,hp⟩

end Pine71.Swell.Timber
end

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

variable {z₀ f i' : ℕ}


theorem ClosedAt.pine (page : Timber.LeafCard b u r v a w z₀ l d c)
    (hx : Bevel.Coverage b u a w z₀ w r u l d c i j 0 u) (hmax : q≤v) (htop : r≤1)
    (srt : b ≤ 20 ∧ 6 ≤ u ∧ u ≤ 7 ∧ 90000000000 ≤ Timber.fuel b u) :
    ClosedAt b u r f q i j := by
  intro k _ _ fam ρ R H D S E _ _ _ _ _ τ g hh hu h₅ hb hi ht hf hq lo he
  subst b u r f q
  let d' := 131071+D.natDegree
  have hw := (Banner.width_bound (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hd' := altitude_degree d' hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hfund := hx D.natDegree (altitude d' H) (topSlope H-H.totalDegree) τ.short hd' lo he (Nat.zero_le _) (by omega)
  rw [FundsB,Nat.add_sub_of_le hs] at hfund
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he',hallow,hF⟩ := hfund
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  obtain ⟨rd,hcost,hs⟩ := page.tab _ hm (le_min hw hmax)
  obtain ⟨i,hi,n,hn,U,hcover,hU,had⟩ := Bevel.interpolateLeadR hh.toAtom τ.positive
    rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (rd:=rd) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF
    hcost
  obtain ⟨l',hi',bas,hmix⟩ := hs i (Nat.lt_succ_of_le hi)
  exact had (Timber.leadShade hh.full table hh.large hh.band (hh.toAtom.short g.seed) srt (by rw [Clipped.base_top];exact htop) hh.mixed hφ hf
    ρ hcover (Clipped.view_monoC φ _ _ _ (Nat.succ_le_succ hn))
    (Clipped.widen_roof φ) (fun _ => Clipped.widen_roof φ)
    hi' hn page.big bas (hmix n hn) τ.short he'
    (fun _ hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow (hU hy) hz h₁ h₂))

end Pine71.Swell
end
end PartP16LeadArbor

section PartP16LeadCoast
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option Elab.async false
noncomputable section

namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {rd : ℕ → ℕ → ℕ}
variable [Fintype ι] [CharP k 2130706433]
open Ladder


theorem interpolateLeadCoast (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : FundedF H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ i∈range (l+1),∑ t ∈ range (w+1),
      Clipped.incrementR t₀ a w z H.totalDegree (Raw.index H) (width (toE H)) t*rd i t ≤ (l+1)*c) :
    ∃ i≤l,∃ t≤w,∃ U : Submodule E (Polynomial L),U ≤ Banner.palette l (Clipped.tailViewC φ a w z (w+1)) ∧
      (U ≤ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (rd i t)) ∧ ¬deduction (Clipped.tailViewC φ a w z (t+1)) (Clipped.tailViewC φ a w z (w+1)) U i := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
  have h₁ := archive_surplusFlex hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := Clipped.view_incrementR hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((Clipped.base_top H).trans hZ) hM.meter.cap t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨i,hi,t,hw,hy⟩ := sieveLead (project_faithful hφ hh) (Or.inl hZ) (Or.inr hp₀) hs store_le
    (Clipped.view_startC φ a w z) (Clipped.view_monoC φ a w z)
    (fun _ => Clipped.view_finiteC) (fun t _ => (hr t).1)
    (fun P hP => Clipped.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP))) ht h₁
  refine ⟨i,hi,t,hw,_,?_,?_,hy⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨P,hP,rfl⟩
    exact Clipped.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP.1))
  refine Submodule.span_mono (Set.image_mono ?_)
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Pine71.Bevel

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

variable {z₀ f i' : ℕ}


theorem ClosedAt.bay (page : Timber.LeafCard b u r v a w z₀ l d c)
    (hx : Bevel.CoverF b u a w z₀ w r u l d c i j 0 u) (hmax : q≤v) (htop : r≤1)
    (srt : b ≤ 20 ∧ 6 ≤ u ∧ u ≤ 7 ∧ 90000000000 ≤ Timber.fuel b u) :
    ClosedAt b u r f q i j := by
  intro k _ _ fam ρ R H D S E _ _ _ _ _ τ g hh hu h₅ hb hi ht hf hq lo he
  subst b u r f q
  let d' := 131071+D.natDegree
  have hw := (Banner.width_bound (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hd' := altitude_degree d' hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hfund := hx D.natDegree (altitude d' H) (topSlope H-H.totalDegree) τ.short hd' lo he (Nat.zero_le _) (by omega)
  rw [FundsBF,Nat.add_sub_of_le hs] at hfund
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he',hallow,hF⟩ := hfund
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  obtain ⟨rd,hcost,hs⟩ := page.tab _ hm (le_min hw hmax)
  obtain ⟨i,hi,n,hn,U,hcover,hU,had⟩ := Bevel.interpolateLeadCoast hh.toAtom τ.positive
    rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (rd:=rd) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF
    hcost
  obtain ⟨l',hi',bas,hmix⟩ := hs i (Nat.lt_succ_of_le hi)
  exact had (Timber.leadShade hh.full table hh.large hh.band (hh.toAtom.short g.seed) srt (by rw [Clipped.base_top];exact htop) hh.mixed hφ hf
    ρ hcover (Clipped.view_monoC φ _ _ _ (Nat.succ_le_succ hn))
    (Clipped.widen_roof φ) (fun _ => Clipped.widen_roof φ)
    hi' hn page.big bas (hmix n hn) τ.short he'
    (fun _ hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow (hU hy) hz h₁ h₂))

theorem ClosedAt.coast (page : LeafCard b u r v a w z₀ l d c)
    (hx : Bevel.CoverF b u a w z₀ w r u l d c i j 0 u) (hmax : q≤v) :
    ClosedAt b u r f q i j := by
  intro k _ _ fam ρ R H D S E _ _ _ _ _ τ g hh hu h₅ hb hi ht hf hq lo he
  subst b u r f q
  let d' := 131071+D.natDegree
  have hw := (Banner.width_bound (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hd' := altitude_degree d' hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hfund := hx D.natDegree (altitude d' H) (topSlope H-H.totalDegree) τ.short hd' lo he (Nat.zero_le _) (by omega)
  rw [FundsBF,Nat.add_sub_of_le hs] at hfund
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he',hallow,hF⟩ := hfund
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  obtain ⟨rd,hcost,hs⟩ := page.tab _ hm (le_min hw hmax)
  obtain ⟨i,hi,n,hn,U,hcover,hU,had⟩ := Bevel.interpolateLeadCoast hh.toAtom τ.positive
    rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (rd:=rd) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF
    hcost
  obtain ⟨l',hi',bas,hmix⟩ := hs i (Nat.lt_succ_of_le hi)
  exact had (leadShade hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ hcover (Clipped.view_monoC φ _ _ _ (Nat.succ_le_succ hn))
    (Clipped.widen_roof φ) (fun _ => Clipped.widen_roof φ)
    hi' hn page.big bas (hmix n hn) τ.short he'
    (fun _ hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow (hU hy) hz h₁ h₂))

end Pine71.Swell
end
end PartP16LeadCoast
