import ProximityPrize.SubmissionLower.AffineSelect
import ProximityPrize.SubmissionLower.TidePack
import ProximityPrize.SubmissionLower.TideQuota
import ProximityPrize.SubmissionLower.Slateord8_11
import ProximityPrize.SubmissionLower.Slateord9_13
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
section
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


open Clipped Bevel Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv

variable {χ ξ : ℕ} {fast cut : Bool} {rm : ℕ}

def Affine.Plan (b u r χ : ℕ) := ∃ a w z p l d c,
    (∀ q cut : Bool, Affine.CardD ((χ,r,if q=true ∧ r=2 then cut else false),q) b u a w z p r l d c) ∧ Bevel.Tilt.MapReady b u a w z p 2 r l d c χ

theorem Trace.affine_sample (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (htop : Clipped.endWeight H = 2)
    (hl : 8 ≤ H.totalDegree) (hr : H.totalDegree ≤ 15)
    (hξ : ξ≠0 → 9≤H.totalDegree ∧ H.totalDegree≤14)
    (ht : ξ≠0 → χ<20 ∧ fourth H≠0)
    (hplus : χ<20 ∨ 250490000000000000 < (hits fam jets H).card) :
    ∃ B : Finset K, B ⊆ hits fam jets H ∧
      Affine.budget ((χ,rm,cut),fast) H.totalDegree (Raw.index H)<B.card ∧
      (∀ z ∈ B, ξ≠0 → eval (jets z) (toE (fourth H))≠0) ∧
      (∀ z ∈ B,eval (jets z) (pd 3 (pd 3 (toE H)))≠0) := by
  obtain ⟨A,hA,hlo,hvalid⟩ : ∃ A : Finset K, A ⊆ hits fam jets H ∧
      Affine.amount ((χ,rm,cut),fast) H.totalDegree (Raw.index H)<A.card+160000000000000 ∧
      (∀ z ∈ A, ξ≠0 → eval (jets z) (toE (fourth H))≠0) := by
    by_cases hχ : χ<20
    · by_cases hhξ : ξ=0
      · refine ⟨_,Finset.Subset.refl _,?_,fun z _ hz => (hz hhξ).elim⟩
        simp only [Affine.amount,hχ,↓reduceIte]
        exact hh.large.trans_le (Nat.le_add_right ..)
      obtain ⟨hl',hr'⟩ := hξ hhξ
      obtain ⟨A,hA,hlo,hvalid⟩ := τ.select_sample (ξ:=ξ) g hh hu
        (fun h => ⟨hl',hr',(ht h).2⟩)
      refine ⟨A,hA,?_,hvalid⟩
      rw [Tilt.budget,hu,if_pos ⟨hl',hr',rfl⟩] at hlo
      simp only [Affine.amount,hχ,↓reduceIte,hu]
      omega
    refine ⟨_,Finset.Subset.refl _,?_,fun _ _ h => (hχ (ht h).1).elim⟩
    simp only [Affine.amount,hχ,↓reduceIte]
    exact (hplus.resolve_left hχ).trans_le (Nat.le_add_right ..)
  obtain ⟨table⟩ := g.table
  let F := pd 3 (pd 3 H)
  have hn : F≠0 := second_ne htop
  have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  let bad := fun z : K => eval (jets z) (toE F)=0
  let B := A.filter bad
  have hbad : B.card ≤ 10000000000000 := by
    by_cases hnB : B.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hnB,card_empty]
      exact Nat.zero_le _
    have hv : toE F ∈ flat.frame E 14 0 := by
      rw [flat_mem,base_degree,base_index]
      exact ⟨(degree_step 3 (degree_step 3 hr)).trans (by decide),hw⟩
    have hd : ¬toE H ∣ toE F := by
      intro hd
      have h := (local_dvd hh.prime hh.degree_pos).mp hd
      have hx := Raw.index_factor hn h
      omega
    have hh' := hh.full.restrict ((show B ⊆ A from filter_subset ..).trans hA) hnB
    have hroot := hh'.intersection table.toSetup hv hd (fun z hz => (mem_filter.mp hz).2)
    rw [hu] at hroot
    have Hpay : Below H.totalDegree 6 14 0 10000000000000 := by
      generalize H.totalDegree = b at hl hr ⊢
      interval_cases b <;> decide
    exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
  refine ⟨A.filter (fun z => ¬bad z),(filter_subset ..).trans hA,?_,
    fun z hz => hvalid z (mem_filter.mp hz).1,fun z hz => ?_⟩
  · have hsum : B.card+(A.filter (fun z => ¬bad z)).card=A.card :=
      card_filter_add_card_filter_not bad
    have hn' : 170000000000000≤Affine.amount ((χ,rm,cut),fast) H.totalDegree (Raw.index H) := by
      unfold Affine.amount
      rw [hu]
      split
      · generalize H.totalDegree = b at hl hr ⊢
        interval_cases b <;> decide
      decide
    unfold Affine.budget
    omega
  rw [pderiv_map,pderiv_map]
  exact (mem_filter.mp hz).2

theorem Trace.affine {r₂ χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight H = 2)
    (hpair : DoubleCut.topPair H=r₂)
    (hbl : 8 ≤ H.totalDegree) (hbr : H.totalDegree ≤ 15)
    (hact : χ=10 → fourth H≠0)
    (hplus : χ<20 ∨ 250490000000000000 < (hits fam jets H).card)
    (hreserve : ∀ μ : I → ℕ, (∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) →
      ∀ L₀ L₁ y, (topSlope H=L₁ ∨ y≤L₀-L₁) →
      Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
        D.natDegree L₁ (L₀-L₁) y μ)
    (hp : Affine.Plan H.totalDegree (Raw.index H) r₂ χ) : False := by
  have hsz := τ.short
  let d := 131071+D.natDegree
  have hd : d≤132050 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178363 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,z₀,p₀,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := Bevel.Tilt.choose_funds hfund
    hsz (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hq := DoubleCut.span_width (E:=E) htop hu₆ hpair
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  obtain ⟨table⟩ := g.table
  have hc : (toE H).degreeOf 3=2 := (Clipped.endWeight_eq _).symm.trans
    ((DoubleCut.base_top H).trans htop)
  have hn : pd 3 (pd 3 (toE H)) ≠ 0 := by
    rw [pderiv_map,pderiv_map]
    exact base_ne (second_ne htop)
  have hfull := hh.full
  rw [hu₆] at hfull
  obtain ⟨fast,cut,δ',hpath⟩ := Affine.choice χ ((DoubleCut.base_pair H).trans hpair) hfull table hφ hf hc hn hbl hbr
  specialize p fast cut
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
  have funded : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ := hreserve μ hμ _ _ _ hS'
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateSliding hh.toAtom τ.positive htop hpair hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index funded hφ hF hr'
  obtain ⟨A,hA,hcard,hvalid,hsecond⟩ := τ.affine_sample (ξ:=ξ) (fast:=fast) (rm:=r₂) (cut:=if fast=true ∧ r₂=2 then cut else false) g hh hu₆ htop
    hbl hbr (fun hn => ⟨(hopt.resolve_left hn).1,(hopt.resolve_left hn).2.1⟩) (fun hn => ⟨by have := (hopt.resolve_left hn).2.2;omega,hact (hopt.resolve_left hn).2.2⟩) hplus
  have hh' := hh.full.restrict hA (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
  apply Affine.rejectD (m:=e-5*ξ) hh' table hcard hh.band (hh.toAtom.short g.seed) hpath hsecond hφ hf
    ρ h₀ hroof hq hu₆ p (hs n hn) hsz (by omega)
  intro z hz i j h₁ h₂
  obtain ⟨hz',hr⟩ := mem_filter.mp hz
  exact τ.further_paid hh hu₆ hμ hφ hallow hy (mem_filter.mpr ⟨hA hz',hr⟩)
    (hvalid z hz') (by omega) h₁ h₂

end Aster71.Swell

end
end

