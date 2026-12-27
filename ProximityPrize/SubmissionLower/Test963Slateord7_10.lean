import ProximityPrize.SubmissionLower.Test963Caps7110
-- SpotBalance
import ProximityPrize.SubmissionLower.Test963Slateord6_21
import ProximityPrize.SubmissionLower.Test963BevelCoverage
import ProximityPrize.SubmissionLower.Test963Slateord7_17
import ProximityPrize.SubmissionLower.Test963Slateord9_20
import ProximityPrize.SubmissionLower.Test963Slateord9_18
import ProximityPrize.SubmissionLower.Test963Slateord7_18
import ProximityPrize.SubmissionLower.Test963BevelHalt

set_option autoImplicit false

section SpotBalance
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv


theorem Trace.spot_nine (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hb : H.totalDegree=11 ∨ H.totalDegree=12) :
    1594522+4*D.natDegree ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  by_cases hz : fourth H=0
  case neg => exact le_trans (by omega) (τ.fourth_reserve g hh hu hz hp 9 (by decide))
  by_cases hd' : H.totalDegree=11
  · exact le_trans (by omega) (τ.nine g hh hu ht hp hz (degree_step 3 (degree_step 3 hd'.le)))
  by_cases hs' : Bevel.topSlope H≤14
  · exact le_trans (by omega) (τ.nine g hh hu ht hp hz (fourth_short hu ht hz hs' (by omega)))
  exact le_trans (by omega) (τ.slope_three g hh hu (by omega) hp (by omega))

theorem Trace.spot_balance (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    ∀ s≤Bevel.topSlope H, Bevel.Spot.Balance H.totalDegree s (altitude (131071+D.natDegree) H) μ := by
  intro s hs M
  unfold Bevel.Spot.quota
  have hd : 131071+D.natDegree ≤ 262144 := by have := τ.short;omega
  split
  next high =>
    rw [show M=8 by omega]
    obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hh.prime.ne_zero)
      (fun y => Finsupp.weight Bevel.slope y)
    have h : Finsupp.weight Bevel.slope x = Bevel.topSlope H := he.symm
    have ha : x.degree ≤ H.totalDegree := le_totalDegree hx
    have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    have hz := h
    rw [Bevel.slope_eq,deg_eq] at hz
    have he' := deg_eq x
    rw [ord_eq] at hw
    have hc := Bevel.crest_bound (grid_inj ρ) IRSProfile.card_index hp hx h
      (by omega : x 0 < 8) (131071+D.natDegree)
    rw [show x.degree=11 by omega] at hc
    exact le_trans (by omega) hc
  split
  next hb =>
    rw [show M=9 by omega]
    exact le_trans (by omega) (τ.spot_nine g hh hu ht hp (by omega))
  split
  next hb =>
    by_cases hj : H.totalDegree=11 ∧ 15≤s
    · rw [show M=8 by omega]
      simp [hj.1,hj.2]
      have h := slope_four (m:=8) (grid_inj ρ) IRSProfile.card_index hp hj.1 hu (by omega)
        (by decide) (by decide) (by decide) _ hd
      exact le_trans (by omega) h
    by_cases hk : H.totalDegree=11 ∧ 14≤Bevel.topSlope H
    · rw [show M=8 by omega]
      have := τ.slope_eleven g hh hu hk.1 hp hk.2
      split_ifs <;> omega
    have h := τ.floor_strong g hh hu ht hp M hb.1 hb.2.1 (by
      intro hz
      by_cases h : H.totalDegree=11
      · exact (crest_short hu ht hz (by omega) h.le).trans (by omega)
      exact (degree_step 3 (degree_step 3 (show H.totalDegree≤M+2 by omega))).trans (by omega))
    split_ifs at * <;> omega
  split
  next hb =>
    have h := slope_four (m:=M) (grid_inj ρ) IRSProfile.card_index hp rfl hu (by omega)
      (by omega) (by omega) (by omega) _ hd
    exact (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.le_add_right 131071 D.natDegree)) _).trans h
  split
  next hb =>
    rw [show M=9 by omega]
    exact (Nat.le_add_right ..).trans (τ.slope_three g hh hu (by omega) hp (by omega))
  exact τ.first_order g hh hu ht hp M

end Aster71.Swell
end
end SpotBalance

section SpotHalt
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


open Clipped Bevel

theorem Trace.spotD {r₂ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight H = 2)
    (hpair : DoubleCut.topPair H=r₂) (hsz : D.natDegree≤963)
    (hhi : 250490000000000000 < (hits fam jets H).card)
    (hp : Bevel.Spot.PlanD H.totalDegree (Raw.index H) r₂) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132042 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178373 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,z₀,p₀,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := Bevel.Spot.choose_funds hfund
    hsz (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hq := DoubleCut.span_width (E:=E) htop hu₆ hpair
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  have ho : OrderedD H.totalDegree a w z₀ p₀ r₂ := by
    intro t
    have hv := (DoubleCut.view_incrementC hφ (base_ne hh.prime.ne_zero)
      ((base_degree _).le.trans hF.meter.size) ((base_index _).le.trans hF.meter.width)
      ((DoubleCut.base_top H).trans htop) hF.meter.cap ((DoubleCut.base_pair H).trans hpair) hF.meter.joint t).2
    simpa only [base_degree,base_index,hu₆,hq] using hv
  obtain ⟨r,hr,hs⟩ := p.supply ho
  have hr' : ∑ t ∈ range (w+1), DoubleCut.incrementC a w z₀ p₀ r₂ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₂ (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.Spot.interpolateSliding hh.toAtom τ.positive htop hpair hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index (τ.spot_balance g hh hu₆ htop hμ) hφ hF hr'
  obtain ⟨table⟩ := g.table
  exact Spot.rejectD hh.full table hhi hh.band (hh.toAtom.short g.seed) hφ hf
    ρ h₀ hroof hq hu₆ p (hs n hn) hsz he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)



end Aster71.Swell
end
end
end SpotHalt

#print axioms Aster71.Swell.Trace.spot_nine
