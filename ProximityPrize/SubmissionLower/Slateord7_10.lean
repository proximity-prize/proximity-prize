-- SpotBalance
import ProximityPrize.SubmissionLower.Slateord6_21
import ProximityPrize.SubmissionLower.BevelCoverage
import ProximityPrize.SubmissionLower.Slateord7_17
import ProximityPrize.SubmissionLower.Slateord9_20
import ProximityPrize.SubmissionLower.Slateord9_18
import ProximityPrize.SubmissionLower.Slateord7_18
import ProximityPrize.SubmissionLower.BevelHalt
set_option linter.all false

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


theorem Trace.spot_balance (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    ∀ s≤Bevel.topSlope H, Bevel.Spot.Balance H.totalDegree s (altitude (131071+D.natDegree) H) μ := by
  intro s hs M
  unfold Bevel.Spot.quota
  split
  case isFalse =>
    split
    next hb =>
      have hd : 131071+D.natDegree ≤ 262144 := by have := τ.short;omega
      have h := slope_four (m:=M) (grid_inj ρ) IRSProfile.card_index hp rfl hu (by omega)
        (by omega) (by omega) (by omega) _ hd
      exact (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.le_add_right 131071 D.natDegree)) _).trans h
    split
    next hb =>
      by_cases h : H.totalDegree=11
      · rw [h,show M=8 by omega]
        exact τ.slope_eleven g hh hu h hp (by omega)
      have h' : H.totalDegree=12 := by omega
      rw [h',show M=9 by omega]
      exact (Nat.le_add_right ..).trans (τ.slope_three g hh hu h' hp (by omega))
    exact Nat.zero_le _
  next hM =>
    by_cases hz : crest H = 0
    case neg =>
      have hb := τ.crest_reserve g hh hu hz hp M hM.2.1
      omega
    have hl : (pd 3 (pd 3 H)).totalDegree ≤ M :=
      (degree_step 3 (degree_step 3 hM.2.2)).trans (by omega)
    let F := pd 3 (pd 3 H)
    have hn : F ≠ 0 := twice_ne ht
    have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
    have hd : ¬ H ∣ F := by
      intro h
      have := Raw.index_factor hn h
      omega
    obtain ⟨table⟩ := g.table
    have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
      by_contra! he
      exact hh.high.not_ge (regular_section hh.toRich table.toSetup
        (full_box.mpr ⟨hl.trans (by omega : M≤220),hw.trans (by decide : 0≤95)⟩)
        hd (fun z hz _ _ => he z hz)).le
    obtain ⟨z,hz',hne⟩ := hex
    obtain ⟨J,hc,hs⟩ := chosen ρ fam hz'
    have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
    let v := fun i => if i ∈ J then μ i-2 else if M≤μ i then 1 else 0
    have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
      unfold v
      split
      next hi =>
        apply read_order (hs i hi)
        simpa only [Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
      split
      next hi =>
        rw [pow_one]
        have hdiv : lineX (grid ρ i) ∣ F :=
          crest_flat (hp i).divides hi (by omega) (by omega) hu.le hz hl
        obtain ⟨G,hG⟩ := hdiv
        rw [hG,map_mul,lineX,eval_C]
        exact dvd_mul_right _ _
      rw [pow_zero];exact one_dvd _
    have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans hdeg
    have hsum : 262144+(M-3)*178373 ≤ (∑ i,(M-μ i)) + ∑ i,v i := by
      have hu' : (∑ _ : I,(1:ℕ)) = 262144 := by simp [IRSProfile.card_index]
      have hj : (∑ i : I, if i∈J then M-3 else (0:ℕ)) = (M-3)*178373 := by
        rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
      rw [←hu',←hj,←sum_add_distrib,←sum_add_distrib]
      exact sum_le_sum (fun i _ => by unfold v;split_ifs <;> omega)
    have he : altitude (131071+D.natDegree) F + 2*(131071+D.natDegree) ≤
        altitude (131071+D.natDegree) H := twice_height hn _
    omega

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
    (hpair : DoubleCut.topPair H=r₂) (hsz : D.natDegree≤971)
    (hhi : 250490000000000000 < (hits fam jets H).card)
    (hp : Bevel.Spot.PlanD H.totalDegree (Raw.index H) r₂) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132038 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178373 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,z₀,p₀,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ :=
    Bevel.Spot.RangePlan.choose hp
      hsz (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hq := DoubleCut.span_width (E:=E) htop hu₆ hpair
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  have ho : OrderedD H.totalDegree a w z₀ p₀ r₂ := by
    intro t
    have hv := (DoubleCut.view_incrementC hφ (base_ne hh.prime.ne_zero)
      ((base_degree _).le.trans hF.meter.size) ((base_index _).le.trans hF.meter.width)
      ((DoubleCut.base_top H).trans htop) hF.meter.cap ((DoubleCut.base_pair H).trans hpair) hF.meter.joint t).2
    simpa only [base_degree,base_index,hu₆,hq] using hv
  obtain ⟨r,x₀,m₀,hr,hs,hmin,hx₀,hgift⟩ := p.supply ho
  have hr' : ∑ t ∈ range (w+1), DoubleCut.incrementC a w z₀ p₀ r₂ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₂ (toE H)) t*r t ≤ c+m₀ := by
    rw [hq];exact hr
  have hgift' : Panel.Gift
      (DoubleCut.incrementC a w z₀ p₀ r₂ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₂ (toE H)))
      (fun j t s => Spot.Mixed H.totalDegree (Raw.index H) a w j d₀ (Raw.index H) t s)
      w l x₀ (Bevel.chargeStart H.totalDegree w) m₀ := by
    rw [hq];exact hgift
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,j₀,hj₀,r₁,hpass,y,hy,hroof,h₀⟩ := Bevel.Spot.interpolateSliding hh.toAtom τ.positive htop hpair hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index (τ.spot_balance g hh hu₆ htop hμ) hφ hF (eligible:=fun j t s => Spot.Mixed H.totalDegree (Raw.index H) a w j d₀ (Raw.index H) t s) hr' hs hmin hx₀ hgift'
  obtain ⟨table⟩ := g.table
  exact Spot.rejectD hh.full table hhi hh.band (hh.toAtom.short g.seed) hφ hf
    ρ h₀ hroof hq hu₆ p hj₀ hpass hsz he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)



end Aster71.Swell
end
end
end SpotHalt
