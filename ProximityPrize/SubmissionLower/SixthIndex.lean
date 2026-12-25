import ProximityPrize.SubmissionLower.BendRows
import ProximityPrize.SubmissionLower.DoubleSelect
import ProximityPrize.SubmissionLower.Arc180
import ProximityPrize.SubmissionLower.Arc178
import ProximityPrize.SubmissionLower.LinearGraph
import ProximityPrize.SubmissionLower.Arc182

set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Clipped Biv Banner Contact
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w z : ℕ}
variable {L δ i' h' k' : ℕ}


def bdrLin (i x : ℕ) (xs : List Node) (t : ℕ) := march (3*t/4) i x xs

def SuitableLin (b u a w l e t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  3*t<4*(k+1) ∧ y<r+1 ∧ Offer b u a w l e k y

def sumMixed (a w b u q i x : ℕ) (xs : List Node) :=
  Contact.loop (fun t => LinearRows.count a w b u q t*bdrLin i x xs t) (w+1)

theorem mixed_eq (ha : w≤a) (ht : w-u≤a-b) (q i x : ℕ) (xs : List Node) :
    ∑ t ∈ range (w+1),Banner.incrementLin a w b u q t*bdrLin i x xs t =
      sumMixed a w b u q i x xs := by
  rw [sumMixed,Contact.loop_eq]
  simp_rw [LinearRows.count_eq ha ht]

/-- The weight in the sum varies with q, but the slant in a mixed page uses
order three at every site. The last node only needs to cover the last index
queried by that slant. Each node retains the two original cut tests. -/
def mixedChain (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (3*(w)/4≤ i)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && nodeTest b u a w l e j y &&
      mixedChain b u a w l e j y xs

variable {x : ℕ} {xs : List Node}

theorem mixedMarch (he : 0<e) (hk : k≤3*(w)/4)
    (h : mixedChain b u a w l e i x xs=true) (ho : Offer b u a w l e i x) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<(march k i x xs:ℚ)+1 ∧ Offer b u a w l e s z := by
  induction xs generalizing i x with
  | nil =>
    rw [mixedChain,decide_eq_true_eq] at h
    exact ⟨i,x,hk.trans h,by rw [march];linarith,ho⟩
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [mixedChain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    · rename_i hkj
      exact Offer.segment he hi hx hkj ho (node_sound he hj)
    · exact ih hh (node_sound he hj)

theorem mixedBoundary (he : 0<e) (ht : t≤w)
    (h : mixedChain b u a w l e i x xs=true) (ho : nodeTest b u a w l e i x=true) :
    SuitableLin b u a w l e t (bdrLin i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := mixedMarch he
    (Nat.div_le_div_right (Nat.mul_le_mul_left 3 ht)) h (node_sound he ho)
  have hr : 0<4 := by decide
  refine ⟨s,z,?_,hz,hh⟩
  rw [Nat.mul_comm 4]
  exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)

def mixedPageTest (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (90000000000≤cash b u ∧ b*a<2130706433 ∧ a≤l ∧ l<1000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && nodeTest b u a w l e i x && mixedChain b u a w l e i x xs

structure PageM (b u a w l e c : ℕ) : Prop where
  floor : 90000000000≤cash b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<1000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b
  supply : ∀ q,3≤q → q≤3 → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Banner.incrementLin a w b u q t*r t)≤c ∧
      ∀ t≤w,SuitableLin b u a w l e t (r t)

theorem pageM {x : ℕ} {xs : List Node}
    (h : mixedPageTest b u a w l e i x xs=true)
    (hs : ∀ q,3≤q → q≤3 → sumMixed a w b u q i x xs≤c) :
    PageM b u a w l e c := by
  simp only [mixedPageTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩,hc⟩ := h
  refine ⟨hf,hb,hl,hh,he,ha,ht,fun q hi hq =>
    ⟨bdrLin i x xs,?_,fun t hw => mixedBoundary he hw hc hn⟩⟩
  exact (mixed_eq ha ht q i x xs).le.trans (hs q hi hq)


end Aster71.Swell
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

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

theorem reject6 (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0)
    (hw : Banner.widthLin H ≤ 3) (heq : u₁=6)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (page : PageM b u₁ a w l e c)
    (hs : SuitableLin b u₁ a w l e n r)
    (hd : d≤930) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47331*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  obtain ⟨k,y,hu,hy,ho⟩ := hs
  obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
  refine (hcost.toll hp page.bound hμ hk).not_gt
    (select6 hh g hn page.floor hp hr htop hm hφ hf ρ h₀ hroof page.small page.bound
      hμ hk hτ ?_ ?_)
  · have h₀ := Nat.mul_le_mul_right n hw
    omega
  intro z hz i j hij
  have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
  have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
  have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
  have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
  obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47331:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
  exact ht z hz i j h₅ h₆


end Aster71.Swell
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Clipped Biv Banner Contact
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w z : ℕ}
variable {L δ i' h' k' : ℕ}

theorem Block.soundM {x : Block} (p : PageM b u a w l d c)
    (hx : x.passes b u a w l d c i=true) (hh : h≤930) (hl : i≤L) (hr : L≤x.top)
    (hd : (131071+h)*b≤L) :
    Funds b u a w l d c L h := by
  rcases x with ⟨m,e,j,δ⟩
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178402-(131071+h)≤j+178402-131071 by omega)
    unfold limitAt
    omega
  exact ⟨m,e,δ,he,allowed_down ha hr hh,meter_sound hm,p.large,p.residual,p.labels,hw,
    Good.trapezoid ha hi hj (corner_sound p.large p.residual h₀)
      (corner_sound p.large p.residual h₁) (corner_sound p.large p.residual h₂)
      (corner_sound p.large p.residual h₃) hh hl hr hd⟩

def PlanM (b u : ℕ) := ∃ a w l d c,PageM b u a w l d c ∧
  ∀ h L,h≤930 → (131071+h)*b≤L → L≤(b+u)*178402 → Funds b u a w l d c L h

theorem agreeM {xs : List Block} (p : PageM b u a w l d c)
    (hx : pack b u a w l d c j i xs=true) : Coverage b u a w l d c i j := by
  induction xs generalizing i with
  | nil =>
    rw [pack,decide_eq_true_eq] at hx
    intro h L hh hd hl hr
    omega
  | cons x xs ih =>
    rw [pack,Bool.and_eq_true] at hx
    intro h L hh hd hl hr
    by_cases he : L≤x.top
    · exact x.soundM p hx.1 hh hl he hd
    exact ih hx.2 h L hh hd (by omega) hr

theorem assembleM (p : PageM b u a w l d c)
    (hg : Coverage b u a w l d c (131071*b) ((b+u)*178402+1)) : PlanM b u := by
  refine ⟨a,w,l,d,c,p,fun h L hh hd hr => hg h L hh hd ?_ (Nat.lt_succ_of_le hr)⟩
  exact (Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd

def Options (b u : ℕ) : Prop :=
  Plan b u ∨ u=6 ∧ 5≤b ∧ b≤15 ∧ (PlanC b u ∨ PlanD b u 2 ∧ PlanD b u 3) ∧ PlanM b u

end Aster71.Swell
end
end

section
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


open Clipped

theorem cap₆ (hu : Raw.index H = 6) : endWeight H ≤ 2 := by
  refine Finset.sup_le fun x hx => ?_
  have hh : Contact.ord x ≤ 6 := (show Contact.ord x ≤ Raw.index H from
    Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
  rw [tag_eq]
  rw [ord_eq] at hh
  omega
theorem Trace.haltC (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 10)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight H = 2)
    (hp : PlanC H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132001 := (Nat.add_le_add_left τ.short 131071)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178402 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,z₀,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨m,e,δ,he,hallow,hF⟩ := hfund D.natDegree (altitude d H)
    τ.short (altitude_degree d hh.prime.ne_zero) hL
  obtain ⟨r,hr,hs⟩ := p.supply
  have hq : Banner.width (toE H)=Raw.index H := (top_width htop hu₆).trans hu₆.symm
  have hr' : ∑ t ∈ range (w+1), Clipped.incrementC a w z₀ H.totalDegree (Raw.index H) (Banner.width (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := interpolateC hh.toAtom τ.positive htop
    (π:=S.swap l) (fun P hv => stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr'
  obtain ⟨table⟩ := g.table
  exact rejectC hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p (by rw [hq]; exact hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)

theorem topPair_cases (hu : Raw.index H = 6) (htop : endWeight H = 2) :
    DoubleCut.topPair H = 2 ∨ DoubleCut.topPair H = 3 := by
  have hlo : 2 ≤ DoubleCut.topPair H := by
    rw [←htop]
    refine Finset.sup_le fun x hx => ?_
    have hj : Finsupp.weight DoubleCut.tag x ≤ DoubleCut.topPair H :=
      Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hx
    rw [Clipped.tag_eq]
    rw [DoubleCut.tag_eq] at hj
    omega
  have hhi : DoubleCut.topPair H ≤ 3 := by
    refine Finset.sup_le fun x hx => ?_
    have hh : Contact.ord x ≤ 6 := (show Contact.ord x ≤ Raw.index H from
      Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
    rw [DoubleCut.tag_eq]
    rw [ord_eq] at hh
    omega
  omega

theorem Trace.haltD {r₂ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 10)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight H = 2)
    (hpair : DoubleCut.topPair H=r₂) (hp : PlanD H.totalDegree (Raw.index H) r₂) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132001 := (Nat.add_le_add_left τ.short 131071)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178402 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,z₀,p₀,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨m,e,δ,he,hallow,hF⟩ := hfund D.natDegree (altitude d H)
    τ.short (altitude_degree d hh.prime.ne_zero) hL
  obtain ⟨r,hr,hs⟩ := p.supply
  have hq := DoubleCut.span_width (E:=E) htop hu₆ hpair
  have hr' : ∑ t ∈ range (w+1), DoubleCut.incrementC a w z₀ p₀ r₂ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₂ (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := DoubleCut.interpolateC hh.toAtom τ.positive htop hpair
    (π:=S.swap l) (fun P hv => DoubleCut.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr'
  obtain ⟨table⟩ := g.table
  exact rejectD hh.full table hh.large hh.band (hh.toAtom.short g.seed) hφ hf
    ρ h₀ hroof hq hu₆ p (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)

theorem Trace.haltM (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 10)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight (toE H) ≤ 1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0) (hp : PlanM H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132001 := (Nat.add_le_add_left τ.short 131071)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178402 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨m,e,δ,he,hallow,hF⟩ := hfund D.natDegree (altitude d H)
    τ.short (altitude_degree d hh.prime.ne_zero) hL
  have hq : Banner.widthLin (toE H) ≤ 3 := by
    refine Koala73.Loom.cap_equiv.mpr fun x hx => ?_
    have h₁ : Contact.ord x≤6 := (Koala73.Loom.highest Fin.val (toE H) _ hx).trans
      (hh.full.index.le.trans hu₆.le)
    have h₂ : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
    rw [Clipped.tag_eq] at h₂
    rw [Contact.ord_eq] at h₁
    change Banner.tailLin x ≤ 3
    rw [Banner.tail_eqLin]
    omega
  obtain ⟨r,hr,hs⟩ := p.supply _ (Plane.mixed_widthLin hmix) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Banner.interpolateLin hh.toAtom τ.positive
    (π:=S.swap l) (fun P hv => S.stable P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := g.table
  exact reject6 hh.full table hh.large hh.band (hh.toAtom.short g.seed) htop hmix hq hu₆ hφ hf
    ρ h₀ hroof p (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


theorem Trace.options (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 10)
    (hreg : Plan H.totalDegree (Raw.index H) → False)
    (hp : Options H.totalDegree (Raw.index H)) : False := by
  rcases hp with h|⟨hi,hl,hr,hc,hm⟩
  · exact hreg h
  by_cases htop : endWeight H = 2
  · rcases hc with hc|⟨h₂,h₃⟩
    · exact τ.haltC g hh hu hi htop hc
    rcases topPair_cases hi htop with hh'|hh'
    · exact τ.haltD g hh hu hi htop hh' h₂
    · exact τ.haltD g hh hu hi htop hh' h₃
  have ht : endWeight (toE H) ≤ 1 := by
    rw [base_top];have := cap₆ hi;omega
  by_cases hd : pderiv 2 (pderiv 3 (toE H))=0
  · obtain ⟨table⟩ := g.table
    let m := H.totalDegree-1
    have hf := hh.full.graph_countC table (hh.toAtom.short g.seed)
      (show Raw.index H = 4+2 from hi) (show m≤17 by unfold m;omega)
      (by decide) (by decide) ht hd (by unfold m;omega) (by unfold m;omega)
      (show firstCost m 4 ≤ firstCost m 4 from le_rfl)
    have hb : (hits fam jets H).card ≤ income H.totalDegree (Raw.index H) := by
      rw [hi] at hf ⊢
      exact (Nat.cast_le (α:=ℚ)).mp (hf.trans (sixth_cost hl hr))
    exact hh.large.not_ge hb
  exact τ.haltM g hh hu hi ht hd hm

end Aster71.Swell
end
end
