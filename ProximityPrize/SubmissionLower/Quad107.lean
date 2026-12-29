import ProximityPrize.SubmissionLower.FourthPay107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3100000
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

open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable {f : Info} {x : Bevel.Window} {sheet : Aster71.Step14.Sheet}

open Bevel.Tilt Bevel.Tilt.Four

theorem Trace.quad14 {gap : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H)
    (hgate : floorCash (Raw.index H) ≤ cash H.totalDegree (Raw.index H))
    (hu : Raw.index H≤7) (ht : Clipped.endWeight H=2)
    (hpair : Bevel.topPair H=r) (hr₃ : r≤3) (hs : topSlope H=H.totalDegree+j)
    (hm : Means ρ fam E H (data14 H r 2 gap 0))
    (hc : sheet.check (data14 H r 2 gap 0) j x=true)
    (hl : x.lower ≤ altitude (131071+D.natDegree) H)
    (hr : altitude (131071+D.natDegree) H ≤ x.upper) : False := by
  let f := data14 H r 2 gap 0
  obtain ⟨htest,_,_,hwin⟩ := Aster71.Step14.Sheet.terms hc
  change sheet.quad f=true at htest
  have hwin' : x.quad (f.fundFor j x) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p sheet.R
      r sheet.l sheet.d sheet.c=true := hwin
  obtain ⟨hguard,hstep,hallow,plan⟩ := Bevel.Window.quad_sound hwin' τ.tight hl hr
    (altitude_degree _ hh.prime.ne_zero)
  obtain ⟨L,hL',hAL,φ,hφ,hff⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  have hdue := τ.grant g hh hm  rfl rfl hs (fun _ => ht) (by intro h; cases h) (by intro h; cases h) (fun _ => hpair)
    (by intro h; cases h) (by intro h; cases h) hμ x
  have hpay := Bevel.Window.licensed hguard hr hdue
  obtain ⟨table⟩ := g.table
  have hw : Banner.width (toE H)=6 ∨ Banner.width (toE H)=7 ∧ f.u=7 ∧ f.r=3 := by
    have hw := quadWidth14 (E:=E) ht hu (hpair.le.trans hr₃)
    rw [hpair] at hw
    exact hw
  have ht₄ := fourth14 ht hu
  have pick : ∃ (fast cut : Bool) (δ' : Derivation ℤ L L),
      f.quick=true → Affine.Path (f.prefix fast cut) φ δ' table.d (toE H) H.totalDegree := by
    by_cases hf : f.quick=true
    case neg => exact ⟨false,false,0,fun h => (hf h).elim⟩
    rw [Info.quick,decide_eq_true_eq] at hf
    obtain ⟨hu₆,hb₈,hb₁⟩ := hf
    change Raw.index H=6 at hu₆
    have hfull := hh.full
    rw [hu₆] at hfull
    have he : (toE H).degreeOf 3=2 := (Clipped.endWeight_eq _).symm.trans
      ((Clipped.base_top H).trans ht)
    have hn : pderiv 3 (pderiv 3 (toE H)) ≠ 0 := by
      rw [pderiv_map,pderiv_map]
      exact base_ne (second_ne ht)
    obtain ⟨fast,cut,δ',hpath⟩ := Affine.choice (if f.gap=2 then 20 else 10)
      (by split <;> decide) ((DoubleCut.base_pair H).trans hpair)
      hfull table hφ hff he hn hb₈ hb₁ (by intro _ h; split_ifs at h <;> omega)
    exact ⟨fast,cut,δ',fun _ => hpath⟩
  obtain ⟨fast,cut,δ',hpath⟩ := pick
  obtain ⟨N,v,hstride,hcost,hpage⟩ := pick14 htest hw fast cut
  let σ := if f.quick then f.prefix fast cut else Affine.lane f.lane
  obtain ⟨page,hchain⟩ := Affine.page_basic hpage
  have hq : Banner.width (toE H)≤Raw.index H := (Banner.width_bound _).trans hh.full.index.le
  have hpos : 0<Banner.width (toE H) := by clear * - hw;omega
  let A : FourthMotion.FrameBounds := ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.R⟩
  have hA : A.allows (toE H) := by
    unfold FourthMotion.FrameBounds.allows
    dsimp only [A]
    rw [base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,ht,hpair,ht₄]
    exact ⟨plan.meter.size,plan.meter.width,plan.meter.cap,plan.meter.joint,plan.meter.fourth⟩
  have charge : ∑ t ∈ range (sheet.w+1),FourthMotion.increment A (A.residual (toE H)) Banner.scale
      (Banner.width (toE H)) t*N.cost v (Banner.width (toE H)) t ≤ sheet.c := by
    have ho := FourthMotion.row_order (ω:=Banner.scale) hφ (base_ne hh.prime.ne_zero) hA
    change ∀ t,(FourthMotion.row _ _ (Banner.width (toE H)) t).card ≤ _ at ho
    simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
      SlopeTrim.base_pair,FourthMotion.base_tag,ht,hpair,ht₄] at ho ⊢
    simp only [Aster71.Step14.Sheet.quad,Bool.and_eq_true,decide_eq_true_eq] at htest
    exact Nodes.bound (FourthMotion.sound htest.1.1.1.1 htest.1.1.1.2 ho) hpos hcost
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.Tilt.Four.interpolateSliding hh.toAtom τ.positive ht hpair ht₄ hs.le (Or.inl hs)
    (bdr:=N.cost v (Banner.width (toE H))) (π:=S.swap sheet.l)
    (fun P hv => Bevel.Tilt.Four.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
  have hoff : (fun i => payAt x.level x.stride 0 (μ i)) = fun i => x.level-x.stride*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  have ho : Affine.Mixed σ H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d
      (Banner.width (toE H)) n (N.cost v (Banner.width (toE H)) n) := by
    have he := Affine.bdr_mix page.positive hq hn hchain
    rw [hstride] at he
    exact he
  have hp : Affine.Basics σ H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d := page
  have hi : Raw.index H ≤ 12 := hu.trans (by decide)
  by_cases hf : f.quick=true
  · specialize hpath hf
    have hσ : σ=f.prefix fast cut := if_pos hf
    rw [hσ] at ho hp
    rw [Info.quick,decide_eq_true_eq] at hf
    obtain ⟨hu₆,hb₈,hb₁⟩ := hf
    change Raw.index H=6 at hu₆
    have hw' : Banner.width (toE H)=Raw.index H := by clear * - hu₆ hw hq;omega
    have hW : DoubleCut.spanIndex 3 (toE H) = 2*3 := by
      change Banner.width (toE H)=6
      exact hw'.trans hu₆
    have ho' : Affine.Mixed (f.prefix fast cut) H.totalDegree (Raw.index H) sheet.a sheet.w
        sheet.l sheet.d (Raw.index H) n (N.cost v (Banner.width (toE H)) n) := by
      conv => arg 8;rw [←hw']
      exact ho
    have hσlt : (f.prefix fast cut).1.1 < 30 := by
      dsimp only [Info.prefix]; split <;> decide
    have hcard0 : Affine.amount (f.prefix fast cut) H.totalDegree (Raw.index H) < (hits fam jets H).card := by
      dsimp only [Info.prefix, Affine.amount]
      by_cases hg2 : f.gap = 2
      · rw [if_pos hg2, if_neg (by decide : ¬20<20)]
        have hg2' : gap = 2 := hg2
        have hm' := hm.money
        simp only [f, data14, Info.lane, hg2', Affine.lane, Affine.budget] at hm'
        simpa using hm'
      · rw [if_neg hg2, if_pos (by decide : 10<20)]
        exact hh.large
    obtain ⟨I₀,hI,hcard,hsecond⟩ := sample14 (σ:=f.prefix fast cut) g hh hu₆ ht hb₈ hb₁ hσlt hcard0
    have hh' := hh.full.restrict hI (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
    apply Affine.rejectWide hh' table hcard hh.band (hh.toAtom.short g.seed) hpath hsecond hφ hff
      ρ h₀ (FourthMotion.widen hroof) hW hu₆ hp (Or.inr rfl) ho' τ.tight hstep
    intro z hz i j h₁ h₂
    obtain ⟨hz',hr⟩ := mem_filter.mp hz
    exact τ.further hh hi hμ hφ hallow hy (mem_filter.mpr ⟨hI hz',hr⟩) h₁ h₂
  have hσ : σ=Affine.lane f.lane := if_neg hf
  rw [hσ] at ho hp
  exact rejectBExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
    hh.mixed hφ hff ρ h₀ (FourthMotion.ordinary hroof) hp ho τ.tight hstep
    (fun z hz i j h₁ h₂ => τ.further hh hi hμ hφ hallow hy hz h₁ h₂)
end Aster71.Swell
end
