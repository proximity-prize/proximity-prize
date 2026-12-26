-- TiltHalt
import ProximityPrize.SubmissionLower.Slateord6_21
import ProximityPrize.SubmissionLower.Slateord9_15
import ProximityPrize.SubmissionLower.PlaneTrace
import ProximityPrize.SubmissionLower.Slateord8_11
import ProximityPrize.SubmissionLower.Slateord9_13
import ProximityPrize.SubmissionLower.Arc182
import ProximityPrize.SubmissionLower.Arc177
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

theorem Trace.tiltD {r₂ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight H = 2)
    (hpair : DoubleCut.topPair H=r₂) (hsz : D.natDegree≤972)
    (hmiss : ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.Tilt.PlanD H.totalDegree (Raw.index H) r₂) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132054 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178382 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,z₀,p₀,l,d₀,c,p,hplain,hflat⟩ := hp
  have choices : ∃ χ : ℕ,Bevel.Tilt.MapReady H.totalDegree (Raw.index H) a w z₀ p₀ 2 r₂ l d₀ c χ ∧
      (H.totalDegree=11 → χ=0 → fourth H ≠ 0) ∧ (χ=1 → fourth H = 0) := by
    by_cases hn : H.totalDegree=11 ∧ fourth H=0
    · exact ⟨1,hflat hn.1,fun _ hv => (by omega),fun _ => hn.2⟩
    exact ⟨0,hplain,fun h _ h' => hn ⟨h,h'⟩,fun hv => (by omega)⟩
  obtain ⟨χ,hfund,hact,hdrop⟩ := choices
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := Bevel.Tilt.choose_funds hfund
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
  obtain ⟨z,hz,hz'⟩ := hmiss
  obtain ⟨J,hc,hs'⟩ := chosen ρ fam hz
  have bal := Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
    hs' hc hμ (fun hv => hz' (read_zero.mpr hv))
  have funded : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ := by
    refine ⟨bal,?_,?_,?_,?_⟩
    · exact fun M hm hM hb => τ.floor_reserve g hh hu₆ htop hμ M hm hM hb
    · intro hb hs hx
      have ht : 12+4 ≤ topSlope H := by
        rcases hS' with h|h
        · exact hs.trans_eq h.symm
        exact False.elim (hx.not_ge h)
      have hj := slope_four (m:=9) (grid_inj ρ) IRSProfile.card_index hμ hb hu₆ ht
        (by decide) (by decide) (by decide) d (hd.trans (by decide))
      exact le_trans (by unfold d;omega) hj
    · intro hb hs hx
      have ht : 15 ≤ topSlope H := by
        rcases hS' with h|h
        · exact hs.trans_eq h.symm
        exact False.elim (hx.not_ge h)
      exact τ.slope_three g hh hu₆ hb hμ ht
    intro hb hχ
    have hz := hdrop hχ
    have hdeg : (pd 3 (pd 3 H)).totalDegree ≤ 9 := degree_step 3 (degree_step 3 hb.le)
    by_cases hd₀ : (pd 3 (pd 3 H)).totalDegree ≤ 7
    · right
      exact le_trans (by omega) (τ.fourth_low_reserve g hh hu₆ htop hz hd₀ hμ)
    rcases (by omega : (pd 3 (pd 3 H)).totalDegree=8 ∨ (pd 3 (pd 3 H)).totalDegree=9) with hv|hv
    · left
      exact le_trans (by omega) (fourth_high (grid_inj ρ) IRSProfile.card_index hμ hu₆ htop hz hv
        (by decide) (by decide) (131071+D.natDegree))
    right
    exact le_trans (by omega) (fourth_high (grid_inj ρ) IRSProfile.card_index hμ hu₆ htop hz hv
      (by decide) (by decide) (131071+D.natDegree))
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateSliding hh.toAtom τ.positive htop hpair hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index funded hφ hF hr'
  obtain ⟨table⟩ := g.table
  obtain ⟨A,hA,hcard,hvalid⟩ := τ.select_sample (ξ:=ξ) g hh hu₆ (fun hn => by
    obtain ⟨hb,hχ⟩ := hopt.resolve_left hn
    exact ⟨hb,hact hb hχ⟩)
  have hh' := hh.full.restrict hA (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
  apply Tilt.rejectD (m:=e-5*ξ) hh' table hcard hh.band (hh.toAtom.short g.seed) hφ hf
    ρ h₀ hroof hq hu₆ p (hs n hn) hsz (by omega)
  intro z hz i j h₁ h₂
  obtain ⟨hz',hr⟩ := mem_filter.mp hz
  exact τ.further_paid hh hu₆ hμ hφ hallow hy (mem_filter.mpr ⟨hA hz',hr⟩)
    (hvalid z hz') (by omega) h₁ h₂

end Aster71.Swell
end
end
