import ProximityPrize.SubmissionLower.QuadRecastSource
import ProximityPrize.SubmissionLower.TwinJetFlow
import ProximityPrize.SubmissionLower.QuadLoomFluxRate
import ProximityPrize.SubmissionLower.QuadArrowDPair
import ProximityPrize.SubmissionLower.QuadPivotLead
import ProximityPrize.SubmissionLower.QuadAngleCertDegree
import ProximityPrize.SubmissionLower.TwinJetQuartic
import ProximityPrize.SubmissionLower.MidQuota
import Mathlib.FieldTheory.IsAlgClosed.Basic
import ProximityPrize.SubmissionLower.QuadLoomImage
import ProximityPrize.SubmissionLower.QuadJetAccount
import ProximityPrize.SubmissionLower.QuadTensorPair
import ProximityPrize.SubmissionLower.QuadLoomFiveEarnings
import ProximityPrize.SubmissionLower.QuadLensFirm
import ProximityPrize.SubmissionLower.QuadJetAltitude
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import ProximityPrize.SubmissionLower.QuadReliefGrade
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.MvPolynomial.PDeriv
import ProximityPrize.SubmissionLower.MidFulfilled
import ProximityPrize.SubmissionLower.EntryTrailFinal
import ProximityPrize.SubmissionLower.RevisedClosing
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)
open Cubic.Grid.Generic
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem Source.finish [Infinite k] [CharP k 2130706433]
    {Γ : Finset k} {g : k → k[X]} {σ : k →+* k}
    (h : Source A B) (hcap : Cross.Window k)
    (hjets : ∃ P Q:Form k, ∃ H:MvPolynomial (Fin 4) (Polynomial k), Coal.Backing Γ g P Q ∧
      Quad.Dense.Prepared P Q ∧ Coal.Size H ∧ Prime H ∧ Coal.Witness Γ g H ∧ QuadTaylor.FormalFlow P Q H)
    (he : ∀ z∈Γ, Solves (g z) z (σ z) (A,B))
    (hl : 45200000000000000 ≤ Γ.card)
    {α : Type} {I : Finset α} {site value : α → k}
    (hN : I.card≤262144)
    (hA : ∀ z∈Γ,178305 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (hs : Set.InjOn site ↑I) (hg : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree≤132162) : False := by
  have hr : ∀ z∈Γ,applyTo (g z) z (σ z) B ≠ 0 := fun z hz => (he z hz).1
  have hbad := Filter.eventually_cofinite.mp h
  let J := I.image site ∪ hbad.toFinset
  obtain ⟨ξ,hξ',hB,_⟩ := Cubic.Grid.Generic.good_point J id (S:=id) (T:=σ)
    hr (one_ne_zero : (1:Form k)≠0)
  have hξ (i) (hi:i∈I) : site i≠ξ := hξ' _ (mem_union_left _ (mem_image.mpr ⟨i,hi,rfl⟩))
  have hgood : ξ∉hbad.toFinset := fun e => hξ' ξ (mem_union_right _ e) rfl
  rw [Set.Finite.mem_toFinset] at hgood
  obtain ⟨U,V,R,W,A₀,B₀,hU,hR,⟨hA₀,ha⟩,⟨hB₀,hb⟩,hsep⟩ := not_not.mp hgood
  obtain ⟨Λ,hΛ,h₁,hu⟩ := physical_prune Γ Function.injective_id hU.1
  obtain ⟨Ω,hΩ,h₂,hw⟩ := physical_prune Λ σ.injective hR.1
  have hle := hΩ.trans hΛ
  have hbig : 45180000000000000 ≤ Ω.card := by
    have := hU.2.1
    have := hR.2.1
    omega
  obtain ⟨ht,F,G,hn,hF,hG,hsum⟩ := freeze_exact (Finset.card_pos.mp (show 0<Ω.card by omega))
    (value:=value) (σ:=σ) hN (fun z hz => hA z (hle hz)) hs (hg.mono (fun _ hz => hle hz))
    (fun z hz => hd z (hle hz)) hξ hA₀ hB₀ ha hb (fun z hz => he z (hle hz))
    (fun z hz => hB z (hle hz)) (fun z hz => hu z (hΩ hz)) hw
  obtain ⟨Δ,hΔ,hhigh,P,Q,hq,hcop,hp,hq',he',hr'⟩ := ht.reduce hbig hn hF hG hsum
  have hh := hΔ.trans hle
  have hf : Firm Δ g (tag U V) (fun z => tag R W (σ z)) I site value P Q :=
      ⟨hhigh,hN,fun z hz => hA z (hh hz),hs,hg.mono (fun _ hz => hh hz),
        fun z hz => hd z (hh hz),hq,hcop,⟨hp.1.trans Dp,hp.2⟩,⟨hq'.1.trans Dp,hq'.2⟩,he',hr'⟩

  let d := max (degreeOf 1 P) (degreeOf 1 Q+1)
  have hδ : d=max (degreeOf 1 P) (degreeOf 1 Q+1) := rfl
  obtain ⟨hl₁,hu₁⟩ := hf.range_seven hδ
  have hn₁ : 5≤d := by
    by_contra! he
    exact hf.no_four (by omega)
  have hsmall := Cross.compact hf hδ hn₁ hu₁
  have hc := hf.relay (ξ:=ξ) (by omega) (by omega) (gate_narrow V W hA₀) (gate_narrow V W hB₀)
      (fun z hz => hb.regular (hu z (hΩ (hΔ hz))) (hw z (hΔ hz)) (hB z (hh hz)))
      (fun z hz => ha.solves_full hb (he z (hh hz)) (hu z (hΩ (hΔ hz))) (hw z (hΔ hz)))
  obtain ⟨hv,hw',hx⟩ := Cross.open_axes hf hc hsmall
  refine hcap hf ?_ ?_ ?_ hδ hn₁ hu₁ ?_
  · rcases hsep with hsep|hdeep
    · exact .inl (Cross.flat hf hx hsmall hU hR hB₀ hb hv hw' hsep)
    obtain ⟨ht,a,b,c,l,htr⟩ := hdeep hv hw'
    rcases Cross.ready hf hx hsmall htr with hflat|⟨«Z»,w,hz,ho,hr⟩
    · exact .inl hflat
    exact .inr ⟨«Z»,w,hz,ho,hr,ξ,A₀,B₀,hx,ht,hsmall⟩
  · obtain ⟨L,M,H,hc',hp',hs',hf',hwit,hflow⟩ := hjets
    have hback : Coal.Backing Δ g L M := { hc' with curve := fun z hz => hc'.curve z (hh hz) }
    exact Coal.make_seal (F:=⟨V,U,hU.2.2.1,hU.2.1⟩) hf hU hv
      (fun z hz => by simp [tag,hv,Coal.Fraction.atPoint]) (fun z hz => hu z (hΩ (hΔ hz)))
      (by omega) (by omega) hback hp' hs' hf' (fun z hz => hwit z (hh hz)) hflow
  · obtain ⟨L,M,H,_,_,hs',hf',hwit,_⟩:=hjets
    exact ⟨H,hs',hf',Coal.glass_zero hf (by omega) (by omega) hs'.degree (fun z hz=>hwit z (hh hz))⟩
  rcases hf.den_range hδ with hd|⟨hd,_⟩
  · exact .inl hd
  exact .inr (hf.lower_gap hδ (by omega))

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Swell
set_option backward.isDefEq.respectTransparency false
section
open Finset
open scoped Classical
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open Plane.QuadTaylor.Singular.Fine
section
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
  {fam : Family} {ρ : K →+* k} {D : Polynomial k} {S : Axis k}
  {Λ Γ : Finset k} {g : k → Polynomial k} {P₀ Q₀ A B : Plane.QuadTaylor.Form k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
theorem FamilyFlow.arrow_grid (hf : FamilyFlow ρ fam D S Λ g P₀ Q₀)
    (hΓ : Γ ⊆ Λ) (hbad : Λ.card ≤ Γ.card + 1800000000000000)
    {σ : k →+* k} (hσ : ∀ z, σ z ^ 2130706433 = z)
    (hfix : ∀ z∈Λ, (g z).map σ = g z)
    (hsolves : ∀ z∈Γ, Solves (g z) z (σ z) (A,B))
    (hξ : ∀ ξ : k, ¬(MvPolynomial.X 0 - MvPolynomial.C ξ ∣ A ∧ MvPolynomial.X 0 - MvPolynomial.C ξ ∣ B))
    (hstable : Arrow.Source A B) (hcap : Arrow.Cross.Window k)
    {H : MvPolynomial (Fin 4) (Polynomial k)} (hflow : Plane.QuadTaylor.FormalFlow P₀ Q₀ H)
    (hsize : Plane.Cubic.Grid.Generic.Coal.Size H) (hpr : Prime H) (hwit : Plane.Cubic.Grid.Generic.Coal.Witness Λ g H)
    (hv:degreeOf 2 P₀≤3) (hq:degreeOf 2 Q₀=0) : False := by
  obtain ⟨hPy,_,hPz⟩ := hf.pair.2.1 P₀ (by simp)
  obtain ⟨hQy,_,hQz⟩ := hf.pair.2.1 Q₀ (by simp)
  have ht : 45200000000000000 ≤ Γ.card := by
    have := hf.many
    omega
  exact hstable.finish (I:=Finset.univ) (site:=grid ρ) (value:=word ρ fam)
    hcap ⟨P₀,Q₀,H,⟨hPy,hv,hPz,hQy,hq,hQz,fun z hz => hf.eq z (hΓ hz)⟩,hf.prepared,hsize,hpr,
      fun z hz => hwit z (hΓ hz),hflow⟩ hsolves ht (Finset.card_univ.trans IRSProfile.card_index).le
    (fun z hz => hf.marks z (hΓ hz)) (grid_inj ρ).injOn (hf.injective.mono fun _ hz => hΓ hz)
    (fun z hz => hf.degree z (hΓ hz))

end
section
variable {k : Type} [Field k]
  {fam : Family} {ρ : K →+* k} {D : Polynomial k} {S : Axis k}
  {Λ : Finset k} {g : k → Polynomial k} {P Q : Plane.QuadTaylor.Form k}
  {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
theorem FamilyFlow.pivot_setup (hf : FamilyFlow ρ fam D S Λ g P Q)
    (hflow : Plane.QuadTaylor.FormalFlow P Q H)
    (hweight : MvPolynomial.weightedTotalDegree Fin.val H ≤ 7)
    (htotal : H.totalDegree ≤ 18) (hlast : degreeOf 3 H = 2) (hprime : Prime H)
    (hq : degreeOf 2 Q = 0) (hactive : Plane.QuadTaylor.FormalFlow.part H 2 1 ≠ 0) :
    Setup P Q H := by
  obtain ⟨hpy,hpdeg,hpz⟩ := hf.pair.2.1 P (by simp)
  obtain ⟨hqy,_,hqz⟩ := hf.pair.2.1 Q (by simp)
  exact ⟨hflow,hweight,htotal,hlast,hprime,hpdeg,hpy,hqy,hpz,hqz,
    hf.prepared,hf.pair.1,hq,hactive⟩

variable [CharP k 2130706433] [Infinite k]

theorem FamilyFlow.pivot_line (hf : FamilyFlow ρ fam D S Λ g P Q)
    (h : Setup P Q H) (hw : Plane.Quad.Compressed P Q)
    (σ : k →+* k) (hσ : ∀ z, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hfix : ∀ z∈Λ, (g z).map σ = g z)
    (he : ∀ z∈Λ, Plane.QuadTaylor.sample z (g z) Q * (g z).derivative.derivative =
      Plane.QuadTaylor.sample z (g z) P)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
      (g z).derivative.derivative.derivative] (pderiv 3 H) ≠ 0) :
    ∃ Γ ⊆ Λ, Λ.card ≤ Γ.card + 1800000000000000 ∧
      ∃ L : Polynomial (Plane.QuadTaylor.Form k),
        Arrow.Carrier (physicalF σ P Q) (physicalG σ P Q H) L ∧
        (∀ z∈Γ, Solves (g z) z (σ z) (Arrow.pair L)) ∧
        Arrow.StrongPair P (Arrow.pair L).1 (Arrow.pair L).2 ∧
        ((Plane.QuadTaylor.Singular.Fine.pack 2 P).coeff 3 = 0 → Arrow.Separated (Arrow.pair L).2) := by
  have hm := hf.many
  have hl : 1800000000000000 < Λ.card := by omega
  have hp := h.vThree σ hσ ha Λ g hf.injective hfix he hn hl
  obtain ⟨Γ,hΓ,hc,ht⟩ := h.many h.sensor_shield σ hσ ha Λ g hf.injective hfix he hn
  obtain ⟨w,hwΓ⟩ := Finset.card_pos.mp (show 0 < Γ.card by omega)
  obtain ⟨c,hs⟩ := ht w hwΓ
  have hr := Special.ratio c hs
  obtain ⟨L,hL,hpivot⟩ := Arrow.strong_entry h hw hp σ hσ ha hr.offset hr.center hr.unit
  refine ⟨Γ,hΓ,hc,L,hL,?_,hpivot,?_⟩
  · intro z hz
    obtain ⟨d,hds⟩ := ht z hz
    exact hL.line (Special.ratio d hds)
  · intro hzero
    have hne : physicalF σ P Q ≠ 0 := by
      intro hz
      apply hr.offset
      rw [hz,Polynomial.map_zero]
    have hdeg : degreeOf 1 (Arrow.pair L).2 ≤ 170 := (Arrow.dimensions h σ hL hne).2.1
    exact Arrow.calm h.flow h.weight hp h.qdeg h.qne σ hσ ha
      (Arrow.full_cut h σ hσ ha) hL hr.offset hr.center hr.unit hdeg hzero

end
end
section
open Finset Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
section
open Plane.QuadTaylor Plane.QuadTaylor.FormalFlow Plane.QuadTaylor.Singular.Fine
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
  {fam : Family} {ρ : K →+* k} {D : Polynomial k} {S : Axis k}
  {Λ : Finset k} {g : k → Polynomial k} {P Q : Plane.QuadTaylor.Form k}
  {H : MvPolynomial (Fin 4) (Polynomial k)}
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
theorem FamilyFlow.active_grid (hf : FamilyFlow ρ fam D S Λ g P Q)
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hb : H.totalDegree≤18) (hH : degreeOf 3 H=2) (hprime : Prime H)
    (he : part H 2 1≠0) (hq : degreeOf 2 Q=0)
    (σ : k →+* k) (hσ : ∀ z, σ z ^ 2130706433=z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H)≠0)
    (hcap : Arrow.Cross.Window k) (hwit : Plane.Cubic.Grid.Generic.Coal.Witness Λ g H) : False := by
  obtain ⟨Γ,hΓ,hbad,L,hL,hsolves,hs,hsep⟩ :=
    hf.pivot_line (hf.pivot_setup h hw hb hH hprime hq he) hf.compressed σ hσ ha hfix hf.eq hn
  exact hf.arrow_grid hΓ hbad hσ hfix hsolves (Arrow.drift_prime hL.prime hL.linear) (hs.source hsep) hcap
    h ⟨hw,hb,hH⟩ hprime hwit ((hf.pivot_setup h hw hb hH hprime hq he).vThree σ hσ ha Λ g
      hf.injective hfix hf.eq hn (by have := hf.many; omega)) hq

end
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000
/-- Apply the physical chart bound to a mixed-term-zero law with a conic carrier theorem. -/
theorem FamilyFlow.inactive_grid_with_conic (hf : FamilyFlow ρ fam D S Λ g P Q)
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hH : degreeOf 3 H=2) (hzero : part H 2 1=0)
    (hq : degreeOf 2 Q=0)
    (σ : k →+* k) (hσ : ∀ z, σ z ^ 2130706433=z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H)≠0)
    (hcap : Arrow.Cross.Window k) (hb:H.totalDegree≤18) (hprime:Prime H) (hwit : Plane.Cubic.Grid.Generic.Coal.Witness Λ g H)
    (hconic : part H 3 0=0 → degreeOf 2 P≤2 → ConicCarrier σ P Q H) : False := by
  obtain ⟨Γ,hΓ,hbad,_,_,L,hL,hstable,hsep,hsolves⟩ :=
    hf.inactive_line_with_conic h hw hH hzero hq σ hσ ha hfix hn hconic
  have hcount := hbad.trans (Nat.add_le_add_left
    (show 66000000000000 ≤ 1800000000000000 by decide) Γ.card)
  exact hf.arrow_grid hΓ hcount hσ hfix hsolves (Arrow.drift_prime hL.prime hL.linear)
    (hstable.source hsep) hcap h ⟨hw,hb,hH⟩ hprime hwit
    ((hf.inactive_degree h hw hH hzero hq σ hσ ha hfix hn).trans Dp) hq

/-- Apply the physical chart bound to the mixed-term-zero weight-seven case. -/
theorem FamilyFlow.inactive_grid (hf : FamilyFlow ρ fam D S Λ g P Q)
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H=7)
    (hH : degreeOf 3 H=2) (hprime : Prime H) (hzero : part H 2 1=0)
    (hq : degreeOf 2 Q=0)
    (σ : k →+* k) (hσ : ∀ z, σ z ^ 2130706433=z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H)≠0)
    (hcap : Arrow.Cross.Window k) (hb:H.totalDegree≤18) (hwit : Plane.Cubic.Grid.Generic.Coal.Witness Λ g H) : False :=
  hf.inactive_grid_with_conic h hw.le hH hzero hq σ hσ ha hfix hn hcap hb hprime hwit
    (hf.conic_at_weight_seven h hw hH hprime hzero hq σ hσ ha)

end
end
section
open Plane.QuadTaylor.FormalFlow Plane.QuadTaylor.Singular.Fine
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
variable {k : Type} [Field k]
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
section
/-- The remaining low-weight case receives the normalized polynomial flow
and its regular labels produced by `Widespread.jet_polynomial17`. -/
def LowQuarticGrid (ρ : K →+* k) (fam : Family) (D : Polynomial k) (S : Axis k) : Prop :=
  ∀ (H : MvPolynomial (Fin 4) (Polynomial k)), weightedTotalDegree Fin.val H≤6 → H.totalDegree≤18 →
    degreeOf 3 H=2 → Prime H → part H 2 1=0 →
    ∀ {Λ : Finset k} {g : k → Polynomial k} {P Q : Plane.QuadTaylor.Form k},
      FamilyFlow ρ fam D S Λ g P Q → Plane.QuadTaylor.FormalFlow P Q H → degreeOf 2 Q=0 →
      ∀ (σ : k →+* k), (∀ z, σ z ^ 2130706433=z) →
        Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H) →
        (∀ z∈Λ, (g z).map σ=g z) →
        (∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H)≠0) → Plane.Cubic.Grid.Generic.Coal.Witness Λ g H → False

variable [Infinite k] [CharP k 2130706433]
  {fam : Family} {ρ : K →+* k} {D : Polynomial k} {S : Axis k}
  {R H : MvPolynomial (Fin 4) (Polynomial k)} {E : Type} [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP E 2130706433] [Infinite E]

/-- Reduce the principal quartic case to the physical chart bound and the
low-weight case. -/
theorem Widespread.quartic_grid (hw : Widespread ρ fam E H)
    (hh : MidPrimeCase fam (fieldJet E ρ fam) R H)
    (hb : H.totalDegree≤18) (hu : Raw.index H≤7) (ht : Clipped.endWeight H=2)
    (τ : JetTrace ρ fam D S)
    (hfixed : ∀ z∈fam.labels, Koala73.Slices.Orbit.turn (fam.g z)=fam.g z)
    (σ : k →+* k) (hσ : ∀ z, σ z ^ 2130706433=z)
    (hcap : Arrow.Cross.Window k)
    (hlow : LowQuarticGrid ρ fam D S) : False := by
  obtain ⟨Λ,g,P,Q,hf,h,hq,hassoc,hfix,hwit,hn⟩ := Widespread.jet_polynomial17 hw hh hb hu ht τ hfixed σ hσ
  have hH : degreeOf 3 H=2 := (Clipped.endWeight_eq H).symm.trans ht
  have hweight : weightedTotalDegree Fin.val H≤7 := hu
  by_cases hzero : part H 2 1=0
  · by_cases h7 : weightedTotalDegree Fin.val H=7
    · exact hf.inactive_grid h h7 hH hh.prime hzero hq σ hσ hassoc hfix hn hcap hb hwit
    exact hlow H (by omega) hb hH hh.prime hzero hf h hq σ hσ hassoc hfix hn hwit
  exact hf.active_grid h hweight hb hH hh.prime hzero hq σ hσ hassoc hfix hn hcap hwit

local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK

/-- The principal limit used by `MidLayer.resolved`. -/
theorem MidLayer.principal_limit {f : Family} {d : Polynomial baseK} {s : Axis baseK}
    (hcap : Arrow.Cross.Window baseK)
    (hlow : LowQuarticGrid embedK f d s) : MidLayer.PrincipalLimit f d s := by
  letI : CharP baseK 2130706433 := charP_of_injective_ringHom (embedK).injective 2130706433
  letI : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  letI : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  have hp : Nat.Prime 2130706433 := (CharP.char_is_prime_or_zero baseK 2130706433).resolve_right Dp
  letI : Fact (Nat.Prime 2130706433) := ⟨hp⟩
  letI : ExpChar baseK 2130706433 := ExpChar.prime hp
  let σ := (frobeniusEquiv baseK 2130706433).symm.toRingHom
  have hσ (z : baseK) : σ z ^ 2130706433=z := frobeniusEquiv_symm_pow_p baseK 2130706433 z
  intro R H τ hfixed hh hb hu ht hw
  exact Widespread.quartic_grid hw hh hb hu ht τ hfixed σ hσ hcap hlow

end
section
/-- The remaining conic case has low weight, vanishing cubic coefficient,
and nonzero quadratic discriminant coefficient. -/
def LowConicGrid (ρ : K →+* k) (fam : Family) (D : Polynomial k) (S : Axis k) : Prop :=
  ∀ (H : MvPolynomial (Fin 4) (Polynomial k)), weightedTotalDegree Fin.val H≤6 → H.totalDegree≤18 →
    degreeOf 3 H=2 → Prime H → part H 2 1=0 → part H 3 0=0 → discQuad H≠0 →
    ∀ {Λ : Finset k} {g : k → Polynomial k} {P Q : Plane.QuadTaylor.Form k},
      FamilyFlow ρ fam D S Λ g P Q → Plane.QuadTaylor.FormalFlow P Q H →
      degreeOf 2 P≤2 → degreeOf 2 Q=0 →
      ∀ (σ : k →+* k), (∀ z, σ z ^ 2130706433=z) →
        Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H) →
        (∀ z∈Λ, (g z).map σ=g z) →
        (∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H)≠0) →
        ¬Shore.StrongCut (physicalF σ P Q) (physicalG σ P Q H) → False

variable [Infinite k] [CharP k 2130706433]
  {fam : Family} {ρ : K →+* k} {D : Polynomial k} {S : Axis k}

theorem FamilyFlow.conic_of_strong_cut
    {Λ : Finset k} {g : k → Polynomial k} {P Q : Plane.QuadTaylor.Form k}
    {H : MvPolynomial (Fin 4) (Polynomial k)}
    (hf : FamilyFlow ρ fam D S Λ g P Q) (h : Plane.QuadTaylor.FormalFlow P Q H)
    (hw : weightedTotalDegree Fin.val H≤7) (hH : degreeOf 3 H=2) (hprime : Prime H)
    (hzero : part H 2 1=0) (hc : part H 3 0=0) (hdisc : discQuad H≠0)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0)
    (σ : k →+* k) (hσ : ∀ z, σ z ^ 2130706433=z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hcut : Shore.StrongCut (physicalF σ P Q) (physicalG σ P Q H)) :
    ConicCarrier σ P Q H := by
  intro φ x hF hx hG
  have hone : Arrow.OneCut σ (physicalF σ P Q) (physicalG σ P Q H) := by
    intro K _ _ _ m hm τ _ _ _ _ y hn hy hg
    exact hcut K m hm y hn hy hg
  obtain ⟨L,c⟩ := hone.light hF hx hG
  have hFn : physicalF σ P Q≠0 := fun e => hF (by rw [e,Polynomial.map_zero])
  have hGn : ¬L∣physicalG σ P Q H := by
    rintro ⟨U,hU⟩
    exact hG (by rw [hU,Polynomial.map_mul,Polynomial.eval_mul,c.test φ x hF hx hG,zero_mul])
  let E := FractionRing (Plane.QuadTaylor.Form k)
  let L₀ := AlgebraicClosure E
  let m := (algebraMap E L₀).comp (algebraMap (Plane.QuadTaylor.Form k) E)
  have hm : Function.Injective m := (algebraMap E L₀).injective.comp (IsFractionRing.injective ..)
  letI : CharP L₀ 2130706433 := charP_of_injective_ringHom
    (show Function.Injective (m.comp MvPolynomial.C) from hm.comp (MvPolynomial.C_injective _ _)) _
  obtain ⟨h₂,h₃⟩ := Shore.both hm h hw hH hprime hzero hc (fun e => (hdisc e).elim) hp hq
    hf.pair.1 hf.prepared σ hσ ha (Arrow.loom_space hf.compressed m 2 (.inl rfl))
      (Arrow.loom_space_map hf.compressed σ hσ m 3 (.inr rfl)) c hFn hGn hcut
  obtain ⟨hPy,_,hPz⟩ := hf.pair.2.1 P (by simp)
  obtain ⟨hQy,_,hQz⟩ := hf.pair.2.1 Q (by simp)
  obtain ⟨hA,hB⟩ := Arrow.raw_dimensions σ hPy hQy hPz hQz c hFn
  exact ⟨hone,L,c,Arrow.two_axes_full hm hA hB h₂ h₃⟩

theorem LowConicGrid.low_quartic (hconic : LowConicGrid ρ fam D S)
    (hcap : Arrow.Cross.Window k) :
    LowQuarticGrid ρ fam D S := by
  intro H hw hb hH hprime hzero Λ g P Q hf h hq σ hσ ha hfix hn hwit
  have hw' : weightedTotalDegree Fin.val H≤7 := hw.trans Dp
  have hP₂ := hf.inactive_degree h hw' hH hzero hq σ hσ ha hfix hn
  by_cases hrest : part H 3 0=0 ∧ discQuad H≠0
  · by_cases hcut : Shore.StrongCut (physicalF σ P Q) (physicalG σ P Q H)
    · exact hf.inactive_grid_with_conic h hw' hH hzero hq σ hσ ha hfix hn hcap hb hprime hwit (fun hc hp =>
        hf.conic_of_strong_cut h hw' hH hprime hzero hc hrest.2 hp hq σ hσ ha hcut)
    exact hconic H hw hb hH hprime hzero hrest.1 hrest.2 hf h hP₂ hq σ hσ ha hfix hn hcut
  apply hf.inactive_grid_with_conic h hw' hH hzero hq σ hσ ha hfix hn hcap hb hprime hwit
  intro hc hP₂' φ x hF hx hG
  have hdisc : discQuad H=0 := by
    by_contra he
    exact hrest ⟨hc,he⟩
  have hG' : physicalG σ P Q H≠0 := fun he => hG (by rw [he,Polynomial.map_zero,Polynomial.eval_zero])
  obtain ⟨hPy,_,hPz⟩ := hf.pair.2.1 P (by simp)
  obtain ⟨hQy,_,hQz⟩ := hf.pair.2.1 Q (by simp)
  obtain ⟨_,_,_,_,hcut⟩ := Shore.low_data h hw hdisc hH hprime hzero hc hP₂' hq hf.pair.1
    (hPz.trans_lt Dp) (hQz.trans_lt Dp) hf.prepared σ hσ ha hG'
  exact ⟨hcut, Shore.low_balance h hw hdisc hH hprime hzero hc hP₂' hq hf.pair.1
    hPy hQy hPz hQz hf.prepared hf.compressed σ hσ ha hF hx hG⟩

local notation "baseK" => AlgebraicClosure K
local notation "embedK" => algebraMap K baseK

theorem MidLayer.principal_limit_with_low_conic {f : Family} {d : Polynomial baseK} {s : Axis baseK}
    (hcap : Arrow.Cross.Window baseK)
    (hconic : LowConicGrid embedK f d s) : MidLayer.PrincipalLimit f d s := by
  letI : CharP baseK 2130706433 := charP_of_injective_ringHom (embedK).injective 2130706433
  exact MidLayer.principal_limit hcap (LowConicGrid.low_quartic hconic hcap)

end
end
end
end Aster71.Swell
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {σ : k →+* k}
    {I : Finset α} {site value : α → k} {L : Form k}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem freeze_circle [Infinite k] [CharP k 2130706433]
    (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (h : Shore.StableTriple A B L)
    (hl : 46930000000000000 ≤ Γ.card)
    (hN : I.card≤262144)
    (hA : ∀ z∈Γ,178305 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (hs : Set.InjOn site ↑I) (hg : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree≤132162)
    (he : ∀ z∈Γ,(∃ b : Fin 3, First.sample z (σ z) (g z) (curveThree A B L b)≠0) ∧
      ∑ b : Fin 3, First.sample z (σ z) (g z) (curveThree A B L b)*(g z).derivative^b.val=0) :
    ∃ Δ ⊆ Γ, 46920000000000000 ≤ Δ.card ∧ ∃ S T : k → k, ThinCurve Δ g S T ∧
      ∃ G, curveLaw Δ g S T G := by
  let F := curveThree A B L
  have hex (z : k) (hz : z∈Γ) : ∃ b : Fin 3, applyTo (g z) z (σ z) (F b)≠0 := (he z hz).1
  choose! b hb using hex
  let g' := fun z => applyTo (g z) z (σ z) (F (b z))
  let q := ∏ z∈Γ, g' z
  have hq : q≠0 := Finset.prod_ne_zero_iff.mpr hb
  obtain ⟨ξ,hξ⟩ := q.roots.toFinset.exists_notMem
  have hn : q.eval ξ≠0 := fun e => hξ (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr e))
  rw [show q=∏ z∈Γ, g' z from rfl,eval_prod] at hn
  obtain ⟨U,V,R,W,hU,hR,hfull⟩ := h ξ
  have hf (j : Fin 3) := hfull (F j) (by fin_cases j <;> simp [F,curveThree])
  choose F₀ h₀ hstep using hf
  obtain ⟨Λ,hΛ,h₁,hu⟩ := physical_prune Γ Function.injective_id hU.1
  obtain ⟨Δ,hΔ,h₂,hr⟩ := physical_prune Λ σ.injective hR.1
  have ht := hΔ.trans hΛ
  have hc : 46920000000000000 ≤ Δ.card := by
    have := hU.2.1
    have := hR.2.1
    omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<Δ.card by omega)
  have ha (z : k) (hz : z∈Δ) : U.eval z≠0 := hu z (hΔ hz)
  have hreg : MvPolynomial.eval ![ξ,(g z).eval ξ,z,σ z] (F (b z))≠0 := by
    rw [←sample_full]
    exact Finset.prod_ne_zero_iff.mp hn z (ht hz)
  refine ⟨Δ,ht,hc,tag U V,fun z => tag R W (σ z),?_,?_⟩
  · intro Ω hΩ J hJ hj hv
    have hm := hΩ.trans ht
    exact Cubic.Grid.Vanish.algebraic (S:=tag U V) (T:=fun z => tag R W (σ z)) hN
      (fun z hz => le_trans (by decide : 178304≤178305) (hA z (hm hz))) hs
      (hg.mono (fun _ hz => hm hz)) (fun z hz => hd z (hm hz)) hσ hU hR
      (fun z hz => ha z (hΩ hz)) (fun z hz => hr z (hΩ hz))
      (fun _ _ => rfl) (fun _ _ => rfl) J hJ hj.1 hj.2 hv
  exact freeze_two_exact (F:=F) (value:=value) (σ:=σ) hN (fun z hz => hA z (ht hz))
    hs (fun z hz => hd z (ht hz)) h₀ hstep (fun z hz => (he z (ht hz)).2)
    ⟨b z,(g z).eval ξ,z,σ z,ha z hz,hr z hz,hreg⟩ ha hr

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Swell
section
set_option backward.isDefEq.respectTransparency false
open Finset Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open Plane.QuadTaylor.FormalFlow Plane.QuadTaylor.Singular.Fine
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
open scoped Classical
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
structure CircleData {α : Type} (Γ : Finset k) (g : k → Polynomial k) (S T : k → k)
    (I : Finset α) (site value : α → k) (G : Fin 3 → Plane.QuadTaylor.Form k) : Prop where
  count : 46920000000000000 ≤ Γ.card
  size : I.card≤262144
  hits : ∀ z∈Γ,178305 ≤ (I.filter fun i => (g z).eval (site i)=value i).card
  sites : Set.InjOn site ↑I
  inj : Set.InjOn g ↑Γ
  degrees : ∀ z∈Γ,(g z).natDegree≤132162
  thin : Arrow.ThinCurve Γ g S T
  equation : Arrow.curveLaw Γ g S T G

def CircleLimit (k : Type) [Field k] : Prop :=
  ∀ {α : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset α} {site value : α → k} {G : Fin 3 → Plane.QuadTaylor.Form k},
    CircleData Γ g S T I site value G → False

variable [Infinite k] [CharP k 2130706433]
  {fam : Family} {ρ : K →+* k} {D : Polynomial k} {S : Axis k}

theorem CircleLimit.low_grid (hcap : CircleLimit k) : LowConicGrid ρ fam D S := by
  intro H hw hb hH hprime he hc ha Λ g P Q hf h hp hq σ hσ hassoc hfix hn hcut
  have hw' : weightedTotalDegree Fin.val H≤7 := hw.trans Dp
  obtain ⟨hPy,_,hPz⟩ := hf.pair.2.1 P (by simp)
  obtain ⟨hQy,_,hQz⟩ := hf.pair.2.1 Q (by simp)
  obtain ⟨Γ,hΓ,hcΓ,hpts⟩ := shallow_regular h hw' hp hq hf.pair.1 hPy hQy
    hPz hQz hf.prepared σ hσ hassoc Λ g hf.injective hfix hf.eq hn
  obtain ⟨A,B,L,E,ht,_,_,_,hst,_⟩ := Shore.arc_whole h hw' hH hprime he hc ha hp hq
    hf.pair.1 hPy hQy hPz hQz hf.prepared hf.compressed σ hσ hassoc hcut
  have hd := (Shore.apart_physical σ hp hq hcut).degree
  have hl : 46930000000000000 ≤ Γ.card := by
    have := hf.many
    omega
  have hN := (Finset.card_univ.trans IRSProfile.card_index).le
  obtain ⟨Δ,hΔ,hl',S',T',ht',G,hG⟩ := Arrow.freeze_circle (I:=Finset.univ) (site:=grid ρ)
    (value:=word ρ fam) hσ hst hl hN (fun z hz => hf.marks z (hΓ hz)) (grid_inj ρ).injOn
    (hf.injective.mono fun _ hz => hΓ hz) (fun z hz => hf.degree z (hΓ hz))
    (fun z hz => Arrow.triple_at ht hd (hpts z hz).2.1 (hpts z hz).2.2.1)
  have hs := hΔ.trans hΓ
  exact hcap (Γ:=Δ) (g:=g) (S:=S') (T:=T') (I:=Finset.univ) (site:=grid ρ)
    (value:=word ρ fam) (G:=G) ⟨hl',hN,fun z hz => hf.marks z (hs hz),(grid_inj ρ).injOn,
      hf.injective.mono fun _ hz => hs hz,fun z hz => hf.degree z (hs hz),ht',hG⟩

local notation "baseK" => AlgebraicClosure K

end
section
open Plane.QuadTaylor.Singular.Fine
open Plane.Cubic.Grid.Arc
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000
theorem circle_line (hc : Arrow.Closed k) : LineBound k := by
  intro α Γ g S T I site value A B h hcnt hB hr hA hB' he hl
  exact hc (S:=S) (T:=T) (A:=A) (B:=B) (Γ:=Γ) (g:=g) (I:=I) (site:=site) (value:=value)
    ⟨hcnt,h.size,h.hits,h.sites,h.inj,h.degrees,hB,hr,hA,hB',he,hl⟩

def ArcLimit (k : Type) [Field k] : Prop :=
  ∀ {α : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset α} {site value : α → k} {F : Plane.Cramer.Poly k},
    Scene Γ g S T I site value F → False


end
end Aster71.Swell
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset
open Cubic.Grid.Arc
open scoped Classical
variable {k : Type} [Field k] {U V : Polynomial k}
variable {α:Type} {Γ:Finset k} {I:Finset α} {g:k → Polynomial k} {σ:k →+* k}
    {site value:α → k} {A B L:Form k}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem freeze_marked [Infinite k] [CharP k 2130706433]
    (hσ : ∀ z : k, σ z ^ 2130706433 = z) (hb:LineBound k)
    (h : Shore.StableTriple A B L) (hl : 46930000000000000 ≤ Γ.card)
    (hs : Sample Γ g I site value)
    (he : ∀ z∈Γ,(∃ b : Fin 3, First.sample z (σ z) (g z) (curveThree A B L b)≠0) ∧
      ∑ b : Fin 3, First.sample z (σ z) (g z) (curveThree A B L b)*(g z).derivative^b.val=0) :
    ∃ (Δ:Finset k) (S T:k → k) (G:Cramer.Poly k) (ξ:k) (a b:Tag.Axis k),
      Δ⊆Γ ∧ Scene Δ g S T I site value G ∧ Tag.MatchUp ξ a b G A B L ∧
      (a.U.natDegree≤360 ∧ a.V.natDegree≤360) ∧ (b.U.natDegree≤360 ∧ b.V.natDegree≤360) := by
  obtain ⟨Λ,hΛ,hc,S,T,hth,⟨J,hJ,hbJ,hsol⟩,U,V,R,W,ξ,H,hU,hR,hh,ho,hp,hcal⟩ :=
    freeze_curve_origin hσ h hl hs.size hs.hits hs.sites hs.inj hs.degrees he
  obtain ⟨Δ,hΔ,G,_,hG⟩ := obtain_scene (S:=S) (T:=T) (H:=J) hb (hs.trim hΛ) hc hth hJ hbJ hsol
  refine ⟨Δ,S,T,G,ξ,axis_of_pair hU,axis_of_pair hR,hΔ.trans hΛ,hG,?_,axis_small hU,axis_small hR⟩
  exact Tag.calibrate hG hG.near hh ho (fun z hz => hp z (hΔ hz)) hcal

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Swell
set_option backward.isDefEq.respectTransparency false
open Finset Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open Plane.QuadTaylor.FormalFlow Plane.QuadTaylor.Singular.Fine
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
open scoped Classical
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
section
def TwoLimit (k : Type) [Field k] : Prop :=
  ∀ {α : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset α} {site value : α → k} {F : Plane.Cramer.Poly k},
    Plane.Cubic.Grid.Arc.Scene Γ g S T I site value F →
    Plane.Cubic.Grid.Arc.Tag.Shape F →
    ∀ {H P Q G:Plane.Jet.Poly k},Plane.Jet.Original Γ g H →
    Plane.Jet.Projected Γ g S T F P Q G (weightedTotalDegree Plane.Cramer.total F) 2 →
    weightedTotalDegree Plane.Jet.heat G=2 → weightedTotalDegree Plane.Jet.total G≤13 →
    degreeOf 3 G=2 → False

variable [Infinite k] [CharP k 2130706433]
  {fam : Family} {ρ : K →+* k} {D : Polynomial k} {S : Axis k}

theorem TwoLimit.low_grid (hcap : TwoLimit k) (hc₁:Arrow.Closed k) : LowConicGrid ρ fam D S := by
  intro H hw hb hH hprime he hc ha Λ g P Q hf h hp hq σ hσ hassoc hfix hn hcut
  have hw' : weightedTotalDegree Fin.val H≤7 := hw.trans Dp
  obtain ⟨hPy,_,hPz⟩ := hf.pair.2.1 P (by simp)
  obtain ⟨hQy,_,hQz⟩ := hf.pair.2.1 Q (by simp)
  obtain ⟨Γ,hΓ,hcΓ,hpts⟩ := shallow_regular h hw' hp hq hf.pair.1 hPy hQy
    hPz hQz hf.prepared σ hσ hassoc Λ g hf.injective hfix hf.eq hn
  obtain ⟨A,B,L,E,ht,_,_,_,hst,U,V,J,hU,hV,_,_,hu,hv⟩ := Shore.arc_whole h hw' hH hprime he hc ha hp hq
    hf.pair.1 hPy hQy hPz hQz hf.prepared hf.compressed σ hσ hassoc hcut
  have hd := (Shore.apart_physical σ hp hq hcut).degree
  have hl : 46930000000000000 ≤ Γ.card := by
    have := hf.many
    omega
  have hN := (Finset.card_univ.trans IRSProfile.card_index).le
  obtain ⟨Δ,S',T',G,ξ,a,b,hΔ,hG,hmatch,ha',hb'⟩ := Arrow.freeze_marked (I:=Finset.univ)
    (site:=grid ρ) (value:=word ρ fam) hσ (circle_line hc₁) hst hl
    ⟨hN,fun z hz => hf.marks z (hΓ hz),(grid_inj ρ).injOn,
      hf.injective.mono fun _ hz => hΓ hz,fun z hz => hf.degree z (hΓ hz)⟩
    (fun z hz => Arrow.triple_at ht hd (hpts z hz).2.1 (hpts z hz).2.2.1)
  let R := FractionRing (Plane.QuadTaylor.Form k)
  letI : CharP R 2130706433 := charP_of_injective_ringHom
    (IsFractionRing.injective (Plane.QuadTaylor.Form k) R) _
  have hshape : Plane.Cubic.Grid.Arc.Tag.Shape G := by
    refine hmatch.shape hG hG.near ha' hb' hU hV hu hv ?_ ?_
    exact Shore.Flat.physical_affine (K:=R) h hw' hH hprime he hc hf.pair.1 hq hp hf.prepared
      (hPz.trans_lt Dp) (hQz.trans_lt Dp) σ hσ hassoc ha hcut
      ht.content ht.base ht.top
    exact Shore.Flat.physical_flux (K:=R) h hw' hH hprime he hc hf.pair.1 hq hp hf.prepared
      (hPz.trans_lt Dp) (hQz.trans_lt Dp) σ hσ hassoc ha hcut
      ht.content ht.base ht.top ht.middle 2 (.inl rfl)
  have hsrc : Plane.Jet.Original Δ g H := by
    refine ⟨hprime,hw,hb,hH,?_,fun z hz => hn z (hΓ (hΔ hz))⟩
    exact fun z hz => Plane.Jet.third_source h hw' (hf.eq z (hΓ (hΔ hz))) (hpts z (hΔ hz)).1
  obtain ⟨P',Q',G',pp,hh',hd'⟩:=Plane.Jet.conic_thirteen hG hshape
  exact hcap hG hshape hsrc pp hh' hd'
    (Plane.Jet.scene_two hG pp hh' hd' hprime hH hb hsrc.solution)

local notation "baseK" => AlgebraicClosure K

end
section
def RankLimit (k : Type) [Field k] : Prop :=
  ∀ {α : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset α} {site value : α → k} {F : Plane.Cramer.Poly k},
    Plane.Cubic.Grid.Arc.Scene Γ g S T I site value F →
    Plane.Jet.Panel.Ranked F →
    ∀ {H P Q G:Plane.Jet.Poly k},Plane.Jet.Original Γ g H →
    Plane.Jet.Projected Γ g S T F P Q G (weightedTotalDegree Plane.Cramer.total F) 2 →
    weightedTotalDegree Plane.Jet.heat G=2 → weightedTotalDegree Plane.Jet.total G≤13 →
    degreeOf 3 G=2 → False

variable [Infinite k] [CharP k 2130706433]
  {fam : Family} {ρ : K →+* k} {D : Polynomial k} {S : Axis k}

theorem RankLimit.low_grid (hcap : RankLimit k) : LowConicGrid ρ fam D S := by
  intro H hw hb hH hprime he hc ha Λ g P Q hf h hp hq σ hσ hassoc hfix hn hcut
  have hw' : weightedTotalDegree Fin.val H≤7 := hw.trans Dp
  obtain ⟨hPy,_,hPz⟩ := hf.pair.2.1 P (by simp)
  obtain ⟨hQy,_,hQz⟩ := hf.pair.2.1 Q (by simp)
  obtain ⟨Γ,hΓ,hcΓ,hpts⟩ := shallow_regular h hw' hp hq hf.pair.1 hPy hQy
    hPz hQz hf.prepared σ hσ hassoc Λ g hf.injective hfix hf.eq hn
  obtain ⟨A,B,L,E,ht,_,_,_,hst,U,V,J,hU,hV,_,_,hu,hv⟩ := Shore.arc_whole h hw' hH hprime he hc ha hp hq
    hf.pair.1 hPy hQy hPz hQz hf.prepared hf.compressed σ hσ hassoc hcut
  have hd := (Shore.apart_physical σ hp hq hcut).degree
  have hl : 46930000000000000 ≤ Γ.card := by
    have := hf.many
    omega
  have hN := (Finset.card_univ.trans IRSProfile.card_index).le
  obtain ⟨Δ,S',T',G,ξ,a,b,hΔ,hG,hmatch,ha',hb'⟩ := Arrow.freeze_strict (I:=Finset.univ)
    (site:=grid ρ) (value:=word ρ fam) hσ ht.leading hU hV hu hv hst hl
    ⟨hN,fun z hz => hf.marks z (hΓ hz),(grid_inj ρ).injOn,
      hf.injective.mono fun _ hz => hΓ hz,fun z hz => hf.degree z (hΓ hz)⟩
    (fun z hz => Arrow.triple_at ht hd (hpts z hz).2.1 (hpts z hz).2.2.1)
  let R := FractionRing (Plane.QuadTaylor.Form k)
  letI : CharP R 2130706433 := charP_of_injective_ringHom
    (IsFractionRing.injective (Plane.QuadTaylor.Form k) R) _
  have hshape : Plane.Cubic.Grid.Arc.Tag.DoubleShape G := by
    refine hmatch.double_shape hG hG.near ha' hb' hU hV hu hv ?_ ?_ ?_
    exact Shore.Flat.physical_affine (K:=R) h hw' hH hprime he hc hf.pair.1 hq hp hf.prepared
      (hPz.trans_lt Dp) (hQz.trans_lt Dp) σ hσ hassoc ha hcut
      ht.content ht.base ht.top
    exact Shore.Flat.physical_flux (K:=R) h hw' hH hprime he hc hf.pair.1 hq hp hf.prepared
      (hPz.trans_lt Dp) (hQz.trans_lt Dp) σ hσ hassoc ha hcut
      ht.content ht.base ht.top ht.middle 2 (.inl rfl)
    exact Shore.Flat.physical_flux (K:=R) h hw' hH hprime he hc hf.pair.1 hq hp hf.prepared
      (hPz.trans_lt Dp) (hQz.trans_lt Dp) σ hσ hassoc ha hcut
      ht.content ht.base ht.top ht.middle 3 (.inr rfl)
  have hsrc : Plane.Jet.Original Δ g H := by
    refine ⟨hprime,hw,hb,hH,?_,fun z hz => hn z (hΓ (hΔ hz))⟩
    exact fun z hz => Plane.Jet.third_source h hw' (hf.eq z (hΓ (hΔ hz))) (hpts z (hΔ hz)).1
  obtain ⟨P',Q',G',pp,hh',hd'⟩:=Plane.Jet.conic_thirteen hG hshape.shape
  exact hcap hG (Plane.Jet.Panel.scene_ranked hG pp hh' hd' hsrc hshape) hsrc pp hh' hd'
    (Plane.Jet.scene_two hG pp hh' hd' hprime hH hb hsrc.solution)

local notation "baseK" => AlgebraicClosure K
theorem MidLayer.principal_limit_with_rank {f : Family} {d : Polynomial baseK} {s : Axis baseK}
    (hcap : Arrow.Cross.Window baseK) (hc : RankLimit baseK) : MidLayer.PrincipalLimit f d s := by
  letI : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  exact MidLayer.principal_limit_with_low_conic hcap hc.low_grid

end
end Aster71.Swell
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset
open Cubic.Grid.Arc
open scoped Classical
variable {k : Type} [Field k] {U V : Polynomial k}
variable {α:Type} {Γ:Finset k} {I:Finset α} {g:k → Polynomial k} {σ:k →+* k}
    {site value:α → k} {A B L:Form k}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem freeze_matched [Infinite k] [CharP k 2130706433]
    (hσ : ∀ z : k, σ z ^ 2130706433 = z) {D G J₀:Form k}
    (hlive:L≠0) (hB:B=J₀*D) (hL:L=J₀*G) (hd:Tag.Fixed D) (hg:Tag.Fixed G)
    (h : Shore.StableTriple A B L) (hl : 46930000000000000 ≤ Γ.card)
    (hfix : ∀z∈Γ,(g z).map σ=g z)
    (hs : Sample Γ g I site value)
    (he : ∀ z∈Γ,(∃ b : Fin 3, First.sample z (σ z) (g z) (curveThree A B L b)≠0) ∧
      ∑ b : Fin 3, First.sample z (σ z) (g z) (curveThree A B L b)*(g z).derivative^b.val=0) :
    ∃ (Δ:Finset k) (S T:k → k) (G:Cramer.Poly k) (ξ:k) (a b:Tag.Axis k),
      Δ⊆Γ ∧ Jet.Twin.Marked σ Δ g S T ∧ Scene Δ g S T I site value G ∧ Tag.MatchUp ξ a b G A B L ∧
      (a.U.natDegree≤360 ∧ a.V.natDegree≤360) ∧ (b.U.natDegree≤360 ∧ b.V.natDegree≤360) := by
  obtain ⟨Λ,hΛ,hc,S,T,hth,⟨J,hJ,hbJ,hsol⟩,U,V,R,W,ξ,H,hU,hR,hz,ht,hh,ho,htop,hp,hcal⟩ :=
    freeze_curve_marked hσ h hlive hl hs.size hs.hits hs.sites hs.inj hs.degrees he
  have hr : Padded.Region ξ H := ⟨hh,htop,Padded.many_flat hU hR hh hcal hB hL hd hg⟩
  obtain ⟨Δ,hΔ,G,_,hG⟩ := Station.obtain_scene (S:=S) (T:=T) (H:=J) (Station.bound hr hp) (hs.trim hΛ) hc hth hJ hbJ hsol
  refine ⟨Δ,S,T,G,ξ,axis_of_pair hU,axis_of_pair hR,hΔ.trans hΛ,?_,hG,?_,axis_small hU,axis_small hR⟩
  · refine ⟨hσ,fun z he=>hfix z (hΛ (hΔ he)),axis_of_pair hU,axis_of_pair hR,
      (axis_small hU).1,(axis_small hU).2,(axis_small hR).1,(axis_small hR).2,?_,?_⟩
    · exact fun z he=>hz z (hΔ he)
    exact fun z he=>ht z (hΔ he)
  exact Tag.calibrate hG hG.near hh ho (fun z hz => hp z (hΔ hz)) hcal

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Swell
set_option backward.isDefEq.respectTransparency false
open Finset Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open Plane.QuadTaylor.FormalFlow Plane.QuadTaylor.Singular.Fine
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
open scoped Classical
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def MatchedLimit (k : Type) [Field k] : Prop :=
  ∀ {α : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset α} {site value : α → k} {F : Plane.Cramer.Poly k},
    Plane.Cubic.Grid.Arc.Scene Γ g S T I site value F →
    Plane.Cubic.Grid.Arc.Tag.DoubleShape F →
    ∀{σ:k→+*k},Plane.Jet.Twin.Marked σ Γ g S T →
    ∀{H:Plane.Jet.Poly k},Plane.Jet.Original Γ g H → False

variable [Infinite k] [CharP k 2130706433]
  {fam : Family} {ρ : K →+* k} {D : Polynomial k} {S : Axis k}

theorem MatchedLimit.low_grid (hcap : MatchedLimit k) : LowConicGrid ρ fam D S := by
  intro H hw hb hH hprime he hc ha Λ g P Q hf h hp hq σ hσ hassoc hfix hn hcut
  have hw' : weightedTotalDegree Fin.val H≤7 := hw.trans Dp
  obtain ⟨hPy,_,hPz⟩ := hf.pair.2.1 P (by simp)
  obtain ⟨hQy,_,hQz⟩ := hf.pair.2.1 Q (by simp)
  obtain ⟨Γ,hΓ,hcΓ,hpts⟩ := shallow_regular h hw' hp hq hf.pair.1 hPy hQy
    hPz hQz hf.prepared σ hσ hassoc Λ g hf.injective hfix hf.eq hn
  obtain ⟨A,B,L,E,ht,_,_,_,hst,U,V,J,hU,hV,_,_,hu,hv⟩ := Shore.arc_whole h hw' hH hprime he hc ha hp hq
    hf.pair.1 hPy hQy hPz hQz hf.prepared hf.compressed σ hσ hassoc hcut
  have hd := (Shore.apart_physical σ hp hq hcut).degree
  have hl : 46930000000000000 ≤ Γ.card := by
    have := hf.many
    omega
  have hN := (Finset.card_univ.trans IRSProfile.card_index).le
  obtain ⟨Δ,S',T',G,ξ,a,b,hΔ,hmarked,hG,hmatch,ha',hb'⟩ := Arrow.freeze_matched (I:=Finset.univ)
    (site:=grid ρ) (value:=word ρ fam) hσ ht.leading hU hV hu hv hst hl
    (fun z hz=>hfix z (hΓ hz))
    ⟨hN,fun z hz => hf.marks z (hΓ hz),(grid_inj ρ).injOn,
      hf.injective.mono fun _ hz => hΓ hz,fun z hz => hf.degree z (hΓ hz)⟩
    (fun z hz => Arrow.triple_at ht hd (hpts z hz).2.1 (hpts z hz).2.2.1)
  let R := FractionRing (Plane.QuadTaylor.Form k)
  letI : CharP R 2130706433 := charP_of_injective_ringHom
    (IsFractionRing.injective (Plane.QuadTaylor.Form k) R) _
  have hshape : Plane.Cubic.Grid.Arc.Tag.DoubleShape G := by
    refine hmatch.double_shape hG hG.near ha' hb' hU hV hu hv ?_ ?_ ?_
    exact Shore.Flat.physical_affine (K:=R) h hw' hH hprime he hc hf.pair.1 hq hp hf.prepared
      (hPz.trans_lt Dp) (hQz.trans_lt Dp) σ hσ hassoc ha hcut
      ht.content ht.base ht.top
    exact Shore.Flat.physical_flux (K:=R) h hw' hH hprime he hc hf.pair.1 hq hp hf.prepared
      (hPz.trans_lt Dp) (hQz.trans_lt Dp) σ hσ hassoc ha hcut
      ht.content ht.base ht.top ht.middle 2 (.inl rfl)
    exact Shore.Flat.physical_flux (K:=R) h hw' hH hprime he hc hf.pair.1 hq hp hf.prepared
      (hPz.trans_lt Dp) (hQz.trans_lt Dp) σ hσ hassoc ha hcut
      ht.content ht.base ht.top ht.middle 3 (.inr rfl)
  have hsrc : Plane.Jet.Original Δ g H := by
    refine ⟨hprime,hw,hb,hH,?_,fun z hz => hn z (hΓ (hΔ hz))⟩
    exact fun z hz => Plane.Jet.third_source h hw' (hf.eq z (hΓ (hΔ hz))) (hpts z (hΔ hz)).1
  exact hcap hG hshape hmarked hsrc

local notation "baseK" => AlgebraicClosure K
theorem MidLayer.principal_limit_with_match {f : Family} {d : Polynomial baseK} {s : Axis baseK}
    (hcap : Arrow.Cross.Window baseK) (hc : MatchedLimit baseK) : MidLayer.PrincipalLimit f d s := by
  letI : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  exact MidLayer.principal_limit_with_low_conic hcap hc.low_grid

end Aster71.Swell
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor.Segre
set_option backward.isDefEq.respectTransparency false
section
open MvPolynomial Finset
section
open scoped Classical Pointwise
variable {K:Type} [Field K]
set_option maxHeartbeats 1900000
set_option maxRecDepth 21000
abbrev Plane (K:Type) [Field K] := MvPolynomial (Fin 4) K
def wt : Fin 4 → ℕ := ![0,0,1,2]
def Bound (n:ℕ) (P:Plane K) := weightedTotalDegree wt P≤n

variable {P Q D:Plane K} {m n:ℕ}

theorem Bound.add (hP:Bound m P) (hQ:Bound m Q) : Bound m (P+Q) := by
  apply Finset.sup_le
  intro u hu
  rcases mem_union.mp (support_add hu) with h | h
  · exact (le_weightedTotalDegree wt h).trans hP
  exact (le_weightedTotalDegree wt h).trans hQ

theorem Bound.sub (hP:Bound m P) (hQ:Bound m Q) : Bound m (P-Q) := by
  apply Finset.sup_le
  intro u hu
  rcases mem_union.mp (support_sub _ _ _ hu) with h | h
  · exact (le_weightedTotalDegree wt h).trans hP
  exact (le_weightedTotalDegree wt h).trans hQ

theorem Bound.mul (hP:Bound m P) (hQ:Bound n Q) : Bound (m+n) (P*Q) := by
  apply Finset.sup_le
  intro u hu
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul P Q hu)
  rw [map_add]
  exact Nat.add_le_add ((le_weightedTotalDegree _ hx).trans hP)
    ((le_weightedTotalDegree _ hy).trans hQ)

theorem Bound.mono (hP:Bound m P) (h:m≤n) : Bound n P := Nat.le_trans hP h

theorem Bound.X (i:Fin 4) : Bound (wt i) (MvPolynomial.X i : Plane K) := by
  apply Finset.sup_le
  intro m hm
  rw [support_X,mem_singleton] at hm
  rw [hm,Finsupp.weight_single,one_smul]

theorem Bound.C (a:K) : Bound 0 (MvPolynomial.C a) := by
  apply Finset.sup_le
  intro m hm
  rw [support_C] at hm
  split_ifs at hm
  · exact False.elim (Finset.notMem_empty _ hm)
  have h : m=0 := mem_singleton.mp hm
  rw [h,map_zero]

theorem wt_value (m : Fin 4→₀ℕ) : Finsupp.weight wt m=m 2+2*m 3 := by
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_succ,wt,smul_eq_mul];ring

theorem Bound.degree (hP:Bound m P) : P.degreeOf 2≤ m ∧ 2*P.degreeOf 3≤ m := by
  have h (n:Fin 4→₀ℕ) (hn:n∈P.support) : n 2+2*n 3≤ m := by
    rw [←wt_value]
    exact (le_weightedTotalDegree _ hn).trans hP
  refine ⟨degreeOf_le_iff.mpr (fun n hn=>by have:=h n hn;omega),?_⟩
  have hh : P.degreeOf 3≤ m/2 := degreeOf_le_iff.mpr (fun n hn=>by have:=h n hn;omega)
  omega

theorem forced_w (hd:D.degreeOf 3=2) (hw:weightedTotalDegree Fin.val D≤7)
    (hP:Bound 4 P) (h:D∣P) : P.degreeOf 2≤3 := by
  by_cases hn:P=0
  · simp [hn]
  obtain ⟨Q,rfl⟩ := h
  have hD : D.degreeOf 2≤3 := by
    apply degreeOf_le_iff.mpr
    intro n hn
    have hh := (le_weightedTotalDegree Fin.val hn).trans hw
    simp [Finsupp.weight_eq_sum,Fin.sum_univ_succ,smul_eq_mul] at hh
    omega
  have ht := (show Bound (weightedTotalDegree wt D) D from le_rfl).degree.2
  unfold Bound at hP
  rw [Jet.weight_mul _ (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hP
  have hQ : Bound 0 Q := by unfold Bound;omega
  exact (degreeOf_mul_le ..).trans (Nat.add_le_add hD hQ.degree.1)

end
section
open scoped Classical
section
variable {R:Type} [CommRing R]
set_option maxHeartbeats 2200000
set_option maxRecDepth 23000
abbrev Row (R:Type) := Fin 4→R

def dot (a:Row R) (s t:R) := a 0+a 1*s+a 2*t+a 3*(s*t)
def minor (a b c:Row R) (i j k:Fin 4) :=
  a i*(b j*c k-b k*c j)-a j*(b i*c k-b k*c i)+a k*(b i*c j-b j*c i)
def cr (a b c:Row R) : Row R :=
  ![minor a b c 1 2 3,minor a b c 0 2 3,minor a b c 0 1 3,minor a b c 0 1 2]
def quad (a:Row R) := a 0*a 3-a 1*a 2
def test (a b c:Row R) := quad (cr a b c)

theorem on_point {a b c : Row R} {s t:R}
    (ha:dot a s t=0) (hb:dot b s t=0) (hc:dot c s t=0) : test a b c=0 := by
  have h (a:Row R) (ha:dot a s t=0) : a 0= -(a 1*s+a 2*t+a 3*(s*t)) := by
    unfold dot at ha
    rw [add_assoc,add_assoc] at ha
    rw [add_assoc]
    exact eq_neg_of_add_eq_zero_left ha
  have h₁ : cr a b c 1 = -s*cr a b c 0 := by
    simp [cr,minor,h a ha,h b hb,h c hc]
    ring
  have h₂ : cr a b c 2 = t*cr a b c 0 := by
    simp [cr,minor,h a ha,h b hb,h c hc]
    ring
  have h₃ : cr a b c 3 = -s*t*cr a b c 0 := by
    simp [cr,minor,h a ha,h b hb,h c hc]
    ring
  rw [test,quad,h₁,h₂,h₃]
  ring

theorem test_map {S:Type} [CommRing S] (f:R→+*S) (a b c:Row R) :
    f (test a b c)=test (fun i=>f (a i)) (fun i=>f (b i)) (fun i=>f (c i)) := by
  simp [test,quad,cr,minor]

def second (b u:Row R) (w:R) : Row R := fun i=>b i-u i*w
def third (c j u:Row R) (w v:R) : Row R := fun i=>c i+j i*w-u i*v

theorem cr_expand (a b c j u:Row R) (w v:R) (i:Fin 4) :
    cr a (second b u w) (third c j u w v) i=
      (0-cr a u j i)*w^2+
        (cr a b c i+(cr a b j i-cr a u c i)*w-cr a b u i*v) := by
  fin_cases i <;>simp [cr,minor,second,third] <;> ring


end
section
variable {K:Type} [Field K]
variable {a b c j u:Row (Plane K)} {P Q D A B:Plane K}
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 23000
abbrev Cold (a:Row (Plane K)) := ∀i,Bound 0 (a i)

theorem cr_cold (ha:Cold a) (hb:Cold b) (hc:Cold c) : Cold (cr a b c) := by
  have h (i j k:Fin 4) : Bound 0 (minor a b c i j k) :=
    (((ha i).mul (((hb j).mul (hc k)).sub ((hb k).mul (hc j)))).sub
      ((ha j).mul (((hb i).mul (hc k)).sub ((hb k).mul (hc i))))).add
      ((ha k).mul (((hb i).mul (hc j)).sub ((hb j).mul (hc i))))
  intro i
  fin_cases i
  · exact h 1 2 3
  · exact h 0 2 3
  · exact h 0 1 3
  exact h 0 1 2

theorem lead_piece (ha:Cold a) (hb:Cold b) (hc:Cold c) (hj:Cold j) (hu:Cold u)
    (i:Fin 4) :
    let R := cr a (second b u («X» 2)) (third c j u («X» 2) («X» 3)) i
    Bound 2 R ∧ ∃ Q:Plane K,degreeOf 2 Q≤1 ∧ R=(0-cr a u j i)*«X» 2^2+Q := by
  let R := cr a b c i+(cr a b j i-cr a u c i)*«X» 2-cr a b u i*«X» 3
  have h₁ : Bound 0 (0-cr a u j i) :=
    (show Bound 0 (0:Plane K) by simpa using Bound.C (K:=K) 0).sub (cr_cold ha hu hj i)
  have h₂ := cr_cold ha hb hc i
  have h₃ := (cr_cold ha hb hj i).sub (cr_cold ha hu hc i)
  have h₄ := cr_cold ha hb hu i
  have hx : Bound 1 («X» 2:Plane K) := Bound.X 2
  have hy : Bound 2 («X» 3:Plane K) := Bound.X 3
  dsimp only
  rw [cr_expand]
  refine ⟨?_,R,?_,rfl⟩
  · rw [pow_two]
    exact (h₁.mul (hx.mul hx)).add
      (((h₂.mono Dp).add ((h₃.mul hx).mono Dp)).sub (h₄.mul hy))
  have hz : degreeOf (2:Fin 4) («X» 3:Plane K) = 0 := degreeOf_X_of_ne Dp
  have hz' : Bound 1 (cr a b c i+(cr a b j i-cr a u c i)*«X» 2) :=
    (h₂.mono Dp).add (h₃.mul hx)
  unfold R
  rw [sub_eq_add_neg]
  refine (degreeOf_add_le ..).trans (max_le hz'.degree.1 ?_)
  rw [degreeOf_neg]
  exact (degreeOf_mul_le ..).trans (by have := h₄.degree.1;omega)

theorem piece_product (hp : ∃ Q:Plane K,degreeOf 2 Q≤1 ∧ P=A*«X» 2^2+Q)
    (hq : ∃ P:Plane K,degreeOf 2 P≤1 ∧ Q=B*«X» 2^2+P) (ha : Bound 0 A) (hb : Bound 0 B) :
    ∃ T:Plane K,degreeOf 2 T≤3 ∧ P*Q=A*B*«X» 2^4+T := by
  obtain ⟨U,hu,rfl⟩ := hp
  obtain ⟨V,hv,rfl⟩ := hq
  refine ⟨A*«X» 2^2*V+B*«X» 2^2*U+U*V,?_,by ring⟩
  have h (A V:Plane K) (ha:Bound 0 A) (hv:degreeOf 2 V≤1) : degreeOf 2 (A*«X» 2^2*V)≤3 := by
    have h₁ := (degreeOf_mul_le (2:Fin 4) A («X» 2^2))
    rw [degreeOf_X_self_pow] at h₁
    exact (degreeOf_mul_le ..).trans (by have:=ha.degree.1;omega)
  exact (degreeOf_add_le ..).trans (max_le ((degreeOf_add_le ..).trans
    (max_le (h _ _ ha hv) (h _ _ hb hu))) ((degreeOf_mul_le ..).trans (by omega)))

end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
theorem force_test (ha:Cold a) (hb:Cold b) (hc:Cold c) (hj:Cold j) (hu:Cold u)
    (hd:D.degreeOf 3=2) (hw:weightedTotalDegree Fin.val D≤7)
    (h:D∣test a (second b u («X» 2)) (third c j u («X» 2) («X» 3))) : test a u j=0 := by
  have hp := lead_piece ha hb hc hj hu
  let f := cr a (second b u («X» 2)) (third c j u («X» 2) («X» 3))
  have hP : Bound 4 (quad f) :=
    ((hp 0).1.mul (hp 3).1).sub ((hp 1).1.mul (hp 2).1)
  have h₁ := forced_w hd hw hP h
  have hz (i:Fin 4) : Bound 0 (0-cr a u j i) :=
    (show Bound 0 (0:Plane K) by simpa using Bound.C (K:=K) 0).sub (cr_cold ha hu hj i)
  obtain ⟨U,hu',hU⟩ := piece_product (hp 0).2 (hp 3).2 (hz 0) (hz 3)
  obtain ⟨V,hv',hV⟩ := piece_product (hp 1).2 (hp 2).2 (hz 1) (hz 2)
  have h₂ : quad f=test a u j*«X» 2^4+(U-V) := by
    rw [show quad f=f 0*f 3-f 1*f 2 from rfl]
    unfold f
    rw [hU,hV,test,quad]
    ring
  have h₃ : degreeOf 2 (U-V) ≤ 3 := by
    rw [sub_eq_add_neg]
    exact (degreeOf_add_le ..).trans (max_le hu' (by rw [degreeOf_neg];exact hv'))
  by_contra hn
  have h₄ : degreeOf 2 (test a u j*«X» 2^4)=degreeOf 2 (test a u j)+4 :=
    degreeOf_mul_X_self_pow_eq_add_of_ne_zero _ _ hn
  rw [h₂,degreeOf_add_eq_of_degreeOf_lt (by omega :
    degreeOf 2 (U-V)<degreeOf 2 (test a u j*«X» 2^4))] at h₁
  omega

end
end
end
end
section
open MvPolynomial Finset QuadTaylor.Euler.Simple
section
open scoped Classical
variable {K k:Type} [Field K] [Field k]
section
variable {A B:Four k}
local notation "Fk" => RatFunc k
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
theorem narrow_grad (h:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (i:Fin 4) : narrow (pderiv i A) := by
  have hg (j:Fin 4) (h:degreeOf j A≤1) : degreeOf j (pderiv i A)≤1 := by
    rw [MvPolynomial.as_sum A,map_sum]
    apply (degreeOf_sum_le ..).trans
    apply Finset.sup_le
    intro n hn
    rw [pderiv_monomial]
    by_cases he:A.coeff n*n i=0
    · simp [he]
    rw [degreeOf_monomial_eq _ _ he]
    exact (Finsupp.le_def.mp (tsub_le_self (a:=n) (b:=Finsupp.single i 1)) j).trans ((monomial_le_degreeOf j hn).trans h)
  exact ⟨hg 2 h.1,hg 3 h.2⟩

def pinned (s t:k) : Four k→+*Plane Fk :=
  eval₂Hom (C.comp RatFunc.C) ![C RatFunc.X,«X» 0,C (RatFunc.C s),C (RatFunc.C t)]

def line (A:Four k) : Row (Plane Fk) :=
  ![pinned 0 0 A,pinned 1 0 A-pinned 0 0 A,pinned 0 1 A-pinned 0 0 A,
    pinned 1 1 A-pinned 1 0 A-pinned 0 1 A+pinned 0 0 A]

theorem pinned_cold (s t:k) (A:Four k) : Bound 0 (pinned s t A) := by
  induction A using MvPolynomial.induction_on with
  | C a => rw [pinned,eval₂Hom_C];exact Bound.C _
  | add F G h h' => rw [map_add];exact h.add h'
  | mul_X F i h =>
    rw [map_mul]
    suffices Bound 0 (pinned s t («X» i)) from h.mul this
    rw [pinned,eval₂Hom_X']
    fin_cases i
    · exact Bound.C _
    · exact Bound.X 0
    · exact Bound.C _
    exact Bound.C _

theorem line_cold (A:Four k) : Cold (line A) := by
  intro i
  fin_cases i
  · exact pinned_cold 0 0 A
  · exact (pinned_cold 1 0 A).sub (pinned_cold 0 0 A)
  · exact (pinned_cold 0 1 A).sub (pinned_cold 0 0 A)
  exact (((pinned_cold 1 1 A).sub (pinned_cold 1 0 A)).sub (pinned_cold 0 1 A)).add
    (pinned_cold 0 0 A)

theorem dot_interp (ι:k→+*K) (x y s t:K) (hA:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) :
    let V := fun u v:K=>eval₂Hom ι ![x,y,u,v] A
    V 0 0+(V 1 0-V 0 0)*s+(V 0 1-V 0 0)*t+
      (V 1 1-V 1 0-V 0 1+V 0 0)*(s*t)=V s t := by
  dsimp only
  rw [MvPolynomial.as_sum A]
  simp only [map_sum,←sum_sub_distrib,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun m hm=>?_
  have h₁ := (MvPolynomial.monomial_le_degreeOf 2 hm).trans hA.1
  have h₂ := (MvPolynomial.monomial_le_degreeOf 3 hm).trans hA.2
  rcases (by omega : m 2=0 ∨ m 2=1) with h|h <;>
    rcases (by omega : m 3=0 ∨ m 3=1) with j|j <;>
    simp [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four,h,j] <;> ring

theorem line_apply {ρ:Plane Fk→+*K} {ι:k→+*K} {x y:K}
    (hι:∀a,ρ (C (RatFunc.C a))=ι a) (hx:ρ (C RatFunc.X)=x) (hy:ρ («X» 0)=y)
    (s t:K) (hA:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) : dot (fun i=>ρ (line A i)) s t=eval₂Hom ι ![x,y,s,t] A := by
  have h (a b:k) : ρ (pinned a b A)=eval₂Hom ι ![x,y,ι a,ι b] A := by
    suffices ρ.comp (pinned a b)=eval₂Hom ι ![x,y,ι a,ι b] from DFunLike.congr_fun this A
    refine MvPolynomial.ringHom_ext (fun r=>?_) (fun i=>?_)
    · simp [pinned,hι]
    fin_cases i <;>simp [pinned,hι,hx,hy]
  simp only [dot,line,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    map_add,map_sub,h,map_zero,map_one]
  exact dot_interp ι x y s t hA

end
section
variable {A B:Four k} {ρ:Four k→+*K} {v w u:K}
local notation "d" => MvPolynomial.pderiv
set_option maxHeartbeats 2700000
set_option maxRecDepth 23000
def gust (A B:Four k) :=
  ((d 0 A)*B-A*(d 0 B))*B+((d 1 A)*B-A*(d 1 B))*A

def brisk (A B P:Four k) := B*d 0 P + A*d 1 P

def gale (A B:Four k) := brisk A B (gust A B)*B-3*gust A B*brisk A B B

def slope (ρ:Four k→+*K) (v:K) (P:Four k) := ρ (d 0 P)+v*ρ (d 1 P)
def bend (ρ:Four k→+*K) (v:K) (P:Four k) := slope ρ v (d 0 P)+v*slope ρ v (d 1 P)

theorem slope_add (ρ:Four k→+*K) (v:K) (F G:Four k) :
    slope ρ v (F+G)=slope ρ v F+slope ρ v G := by simp [slope];ring

theorem slope_sub (ρ:Four k→+*K) (v:K) (F G:Four k) :
    slope ρ v (F-G)=slope ρ v F-slope ρ v G := by simp [slope];ring

theorem slope_mul (ρ:Four k→+*K) (v:K) (F G:Four k) :
    slope ρ v (F*G)=slope ρ v F*ρ G+ρ F*slope ρ v G := by
  simp [slope,pderiv_mul];ring

theorem brisk_apply (hv:ρ A=ρ B*v) (F:Four k) : ρ (brisk A B F)=ρ B*slope ρ v F := by
  rw [brisk,map_add,map_mul,map_mul,hv,slope]
  ring

theorem gust_apply (hb:ρ B≠0) (hv:ρ A=ρ B*v) (hw:ρ (gust A B)=ρ B^3*w) :
    slope ρ v A=v*slope ρ v B+ρ B*w := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hb)
  unfold slope
  simp only [gust,map_add,map_sub,map_mul,hv] at hw
  linear_combination hw

theorem gust_slope (hv:ρ A=ρ B*v) (hw:slope ρ v A=v*slope ρ v B+ρ B*w) :
    slope ρ v (gust A B)=ρ B^2*(bend ρ v A-v*bend ρ v B+
      w*(ρ (d 1 A)-v*ρ (d 1 B)+slope ρ v B)) := by
  simp only [gust,slope_add,slope_sub,slope_mul,map_add,map_sub,map_mul,bend,hw,hv]
  have ha : ρ (d 0 A)=v*slope ρ v B+ρ B*w-v*ρ (d 1 A) :=
    eq_sub_of_add_eq hw
  have hB : ρ (d 0 B)=slope ρ v B-v*ρ (d 1 B) := eq_sub_of_add_eq rfl
  rw [ha,hB]
  ring

theorem gale_apply (hb:ρ B≠0) (hv:ρ A=ρ B*v) (hw:ρ (gust A B)=ρ B^3*w)
    (hu:ρ (gale A B)=ρ B^5*u) :
    bend ρ v A-v*bend ρ v B+w*(ρ (d 1 A)-v*ρ (d 1 B)-2*slope ρ v B)=ρ B*u := by
  apply mul_left_cancel₀ (pow_ne_zero 4 hb)
  rw [gale,map_sub,map_mul,map_mul,map_mul,map_ofNat,brisk_apply hv,brisk_apply hv,
    gust_slope hv (gust_apply hb hv hw),hw] at hu
  linear_combination hu

end
section
variable {A B:Four k} {v w u x y s t:K}
local notation "Fk" => RatFunc k
local notation "d" => MvPolynomial.pderiv
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 23000
def tangent (A:Four k) : Row (Plane Fk) :=
  fun i=>line (d 0 A) i+«X» 1*line (d 1 A) i

def accel (A:Four k) : Row (Plane Fk) :=
  fun i=>tangent (d 0 A) i+«X» 1*tangent (d 1 A) i

def speed (A B:Four k) : Row (Plane Fk) := fun i=>line A i-«X» 1*line B i
def drag (A B:Four k) : Row (Plane Fk) := fun i=>tangent A i-«X» 1*tangent B i
def lift (A B:Four k) : Row (Plane Fk) := fun i=>accel A i-«X» 1*accel B i
def jerk (A B:Four k) : Row (Plane Fk) :=
  fun i=>line (d 1 A) i-«X» 1*line (d 1 B) i-2*tangent B i

theorem Cold.tangent (A:Four k) : Cold (Segre.tangent A) :=
  fun i=>(line_cold (d 0 A) i).add ((Bound.X 1).mul (line_cold (d 1 A) i))

theorem Cold.accel (A:Four k) : Cold (Segre.accel A) :=
  fun i=>(Cold.tangent (d 0 A) i).add ((Bound.X 1).mul (Cold.tangent (d 1 A) i))

theorem Cold.speed (A B:Four k) : Cold (Segre.speed A B) :=
  fun i=>(line_cold A i).sub ((Bound.X 1).mul (line_cold B i))

theorem Cold.drag (A B:Four k) : Cold (Segre.drag A B) :=
  fun i=>(Cold.tangent A i).sub ((Bound.X 1).mul (Cold.tangent B i))

theorem Cold.lift (A B:Four k) : Cold (Segre.lift A B) :=
  fun i=>(Cold.accel A i).sub ((Bound.X 1).mul (Cold.accel B i))

theorem Cold.jerk (A B:Four k) : Cold (Segre.jerk A B) := by
  intro i
  have h : Bound 0 (2:Plane Fk) := by rw [←map_ofNat (C:Fk→+*Plane Fk)]; exact Bound.C _
  exact (Cold.speed (d 1 A) (d 1 B) i).sub (h.mul (Cold.tangent B i))

def atPoint (ρ:Plane Fk→+*K) (s t:K) (a:Row (Plane Fk)) :=
  dot (fun i=>ρ (a i)) s t

variable {ρ:Plane (RatFunc k)→+*K} {ι:k→+*K}
theorem at_add (ρ:Plane Fk→+*K) (s t:K) (a b:Row (Plane Fk)) (V:Plane Fk) :
    atPoint ρ s t (fun i=>a i+V*b i)=atPoint ρ s t a+ρ V*atPoint ρ s t b := by
  simp only [atPoint,dot,map_add,map_mul]
  ring

theorem at_sub (ρ:Plane Fk→+*K) (s t:K) (a b:Row (Plane Fk)) (V:Plane Fk) :
    atPoint ρ s t (fun i=>a i-V*b i)=atPoint ρ s t a-ρ V*atPoint ρ s t b := by
  simp only [atPoint,dot,map_sub,map_mul]
  ring

theorem tangent_apply (hι:∀a,ρ (C (RatFunc.C a))=ι a) (hx:ρ (C RatFunc.X)=x)
    (hy:ρ («X» 0)=y) (hv:ρ («X» 1)=v) (s t:K) (h:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) :
    atPoint ρ s t (tangent A)=slope (eval₂Hom ι ![x,y,s,t]) v A := by
  unfold tangent
  rw [at_add,hv,atPoint,atPoint,
    line_apply hι hx hy _ _ (narrow_grad h _),line_apply hι hx hy _ _ (narrow_grad h _)]
  rfl

theorem accel_apply (hι:∀a,ρ (C (RatFunc.C a))=ι a) (hx:ρ (C RatFunc.X)=x)
    (hy:ρ («X» 0)=y) (hv:ρ («X» 1)=v) (s t:K) (h:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) :
    atPoint ρ s t (accel A)=bend (eval₂Hom ι ![x,y,s,t]) v A := by
  unfold accel
  rw [at_add,hv,tangent_apply hι hx hy hv _ _ (narrow_grad h _),
    tangent_apply hι hx hy hv _ _ (narrow_grad h _)]
  rfl

end
section
variable {ρ:Plane (RatFunc k)→+*K} {ι:k→+*K}
set_option maxHeartbeats 2300000
set_option maxRecDepth 23000
theorem at_second (ρ:Plane Fk→+*K) (s t:K) (a b:Row (Plane Fk)) (V:Plane Fk) :
    atPoint ρ s t (second a b V)=atPoint ρ s t a-ρ V*atPoint ρ s t b := by
  simp only [atPoint,dot,second,map_sub,map_mul]
  ring

theorem at_third (ρ:Plane Fk→+*K) (s t:K) (a b c:Row (Plane Fk)) (V W:Plane Fk) :
    atPoint ρ s t (third a b c V W)=atPoint ρ s t a+ρ V*atPoint ρ s t b-ρ W*atPoint ρ s t c := by
  simp only [atPoint,dot,third,map_sub,map_add,map_mul]
  ring

theorem segre_orbit (hA:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hB:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B)
    (hι:∀a,ρ (C (RatFunc.C a))=ι a) (hx:ρ (C RatFunc.X)=x)
    (hy:ρ («X» 0)=y) (hv:ρ («X» 1)=v) (hw:ρ («X» 2)=w) (hu:ρ («X» 3)=u)
    (h:let e:=eval₂Hom ι ![x,y,s,t]
       e B≠0 ∧ e A=e B*v ∧ e (gust A B)=e B^3*w ∧ e (gale A B)=e B^5*u) :
    ρ (test (speed A B) (second (drag A B) (line B) («X» 2))
      (third (lift A B) (jerk A B) (line B) («X» 2) («X» 3)))=0 := by
  obtain ⟨hb,h₀,h₁,h₂⟩ := h
  have hL {F:Four k} (hf:Aster71.Plane.QuadTaylor.Euler.Simple.narrow F) :
      atPoint ρ s t (line F) = eval₂Hom ι ![x,y,s,t] F := line_apply hι hx hy s t hf
  rw [test_map]
  apply on_point (s:=s) (t:=t)
  · change atPoint ρ s t (speed A B)=0
    unfold speed
    rw [at_sub,hv,hL hA,hL hB,h₀]
    ring
  · change atPoint ρ s t (second (drag A B) (line B) («X» 2))=0
    rw [at_second,hw,hL hB]
    unfold drag
    rw [at_sub,hv,tangent_apply hι hx hy hv s t hA,tangent_apply hι hx hy hv s t hB,
      gust_apply hb h₀ h₁]
    ring
  change atPoint ρ s t (third (lift A B) (jerk A B) (line B) («X» 2) («X» 3))=0
  rw [at_third,hw,hu,hL hB]
  unfold lift jerk
  rw [at_sub,at_sub,at_sub,hv,map_ofNat,accel_apply hι hx hy hv s t hA,accel_apply hι hx hy hv s t hB,
    hL (narrow_grad hA _),hL (narrow_grad hB _),tangent_apply hι hx hy hv s t hB]
  linear_combination gale_apply hb h₀ h₁ h₂

end
end
end
section
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
variable {k:Type} [Field k] {A B:Four k}
local notation "Fk" => RatFunc k
set_option maxHeartbeats 2300000
set_option maxRecDepth 23000
theorem seal_test (ha:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hs:Coal.Seal A B) :
    test (speed A B) (line B) (jerk A B)=0 := by
  obtain ⟨D,hD,K,inst,ι,ψ,x,y,s,t,v,w,u,hψ,h₀,h₁,_⟩ := hs
  have hι (a:k) : ψ (RatFunc.C a)=ι a := by
    have hh := DFunLike.congr_fun hψ (Polynomial.C a)
    simpa only [RingHom.comp_apply,RatFunc.algebraMap_C,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C] using hh
  have hx : ψ RatFunc.X=x := by
    have hh := DFunLike.congr_fun hψ Polynomial.X
    simpa only [RingHom.comp_apply,RatFunc.algebraMap_X,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X] using hh
  apply force_test (Cold.speed A B) (Cold.drag A B) (Cold.lift A B)
    (Cold.jerk A B) (line_cold B) hD.top hD.weight
  apply h₁
  exact segre_orbit (ρ:=eval₂Hom ψ ![y,v,w,u]) (ι:=ι) (x:=x) (s:=s) (t:=t)
    (y:=y) (v:=v) (w:=w) (u:=u) ha hb (fun a=>by simp [hι]) (by simp [hx])
    (by simp) (by simp) (by simp) (by simp) h₀

end
end
section
open MvPolynomial Finset
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
def tailA (D : Plane K) := pderiv 3 (pderiv 3 D)
def tailB (D : Plane K) := pderiv 2 (pderiv 2 (pderiv 3 D))

def atV (φ:K→+*R) (y v:R) : Plane K→+*R := eval₂Hom φ ![y,v,0,0]

private theorem shift_weight {D : Plane K} {m:Fin 4→₀ℕ} {i:Fin 4}
    (h:m∈(pderiv i D).support) : m + Finsupp.single i 1∈D.support := by
  rw [mem_support_iff,coeff_pderiv] at h
  exact mem_support_iff.mpr (left_ne_zero_of_mul h)

theorem tailA_degree {D:Plane K} (h:weightedTotalDegree Fin.val D≤7) :
    (tailA D).degreeOf 1≤1 := by
  apply degreeOf_le_iff.mpr
  intro m hm
  have h₀ := (le_weightedTotalDegree Fin.val (shift_weight (shift_weight hm))).trans h
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_succ,smul_eq_mul,Finsupp.single_apply] at h₀
  omega

theorem tailB_degree {D:Plane K} (h:weightedTotalDegree Fin.val D≤7) :
    (tailB D).degreeOf 1≤0 := by
  apply degreeOf_le_iff.mpr
  intro m hm
  have h₀ := (le_weightedTotalDegree Fin.val (shift_weight (shift_weight (shift_weight hm)))).trans h
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_succ,smul_eq_mul,Finsupp.single_apply] at h₀
  omega

theorem atV_same {P:Plane K} (φ:K→+*R) (y v:R) (h:P.degreeOf 1≤0) :
    atV φ y v P=atV φ y 0 P := by
  rw [atV,atV,coe_eval₂Hom,coe_eval₂Hom,eval₂_eq',eval₂_eq']
  refine sum_congr rfl ?_
  intro m hm
  have hm' : m 1=0 := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h m hm)
  simp [Fin.prod_univ_four,hm']

theorem atV_pair {P:Plane K} (φ:K→+*R) (y:R) (h:P.degreeOf 1≤1) :
    atV φ y 1 P+atV φ y (-1) P=2*atV φ y 0 P := by
  simp only [atV,coe_eval₂Hom,eval₂_eq']
  rw [←sum_add_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro m hm
  have hm' : m 1=0 ∨ m 1=1 := by have := degreeOf_le_iff.mp h m hm;omega
  rcases hm' with h|h <;>simp [Fin.prod_univ_four,h] <;> ring
end
section
variable {D P Q:Plane K}
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
theorem Bound.zero2 (h:Bound 0 Q) : pderiv 2 Q=0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hi
  apply mem_vars_iff_degreeOf_ne_zero.mp hi
  have := h.degree.1
  omega

theorem Bound.zero3 (h:Bound 0 Q) : pderiv 3 Q=0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hi
  apply mem_vars_iff_degreeOf_ne_zero.mp hi
  have := h.degree.2
  omega

def balance (P:Plane K) (φ:K→+*R) (y:R) :=
  2*atV φ y 0 (tailA P)*atV φ y 1 (tailB P)*atV φ y (-1) (tailB P) =
    atV φ y 1 (tailA P)*atV φ y 0 (tailB P)*atV φ y (-1) (tailB P) +
    atV φ y (-1) (tailA P)*atV φ y 0 (tailB P)*atV φ y 1 (tailB P)

theorem balance_of_factor (φ:K→+*R) (y:R) (hd:D.degreeOf 3=2)
    (hw:weightedTotalDegree Fin.val D≤7) (hP:Bound 4 P) (h:D∣P) : balance P φ y := by
  by_cases hn:P=0
  · simp [balance,hn,tailA,tailB]
  obtain ⟨Q,rfl⟩ := h
  have ht := (show Bound (weightedTotalDegree wt D) D from le_rfl).degree.2
  unfold Bound at hP
  rw [Jet.weight_mul _ (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hP
  have hQ : Bound 0 Q := by unfold Bound;omega
  have ha : tailA (D*Q)=tailA D*Q := by simp [tailA,pderiv_mul,hQ.zero3,mul_comm]
  have hb : tailB (D*Q)=tailB D*Q := by simp [tailB,pderiv_mul,hQ.zero3,hQ.zero2,mul_comm]
  have ha' := atV_pair φ y (tailA_degree hw)
  have hb' := atV_same φ y 1 (tailB_degree hw)
  have hb'' := atV_same φ y (-1) (tailB_degree hw)
  unfold balance
  simp only [ha,hb,map_mul,hb',hb'']
  rw [←mul_assoc 2,←ha']
  ring
end
section
variable {a b c j u:Row (Plane K)}
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
def mixed (x y:Row R) := x 0*y 3 + x 3*y 0 - x 1*y 2 - x 2*y 1
def mix (a b c d:Row R) := mixed (cr a b c) (cr a b d)

theorem cr_swap (a b c:Row R) (i:Fin 4) : cr a b c i= -cr a c b i := by
  fin_cases i <;> simp [cr,minor] <;> ring

def lineTest (a b c j u:Row (Plane K)) :=
  test a (second b u («X» 2)) (third c j u («X» 2) («X» 3))

theorem jet_pieces (ha:Cold a) (hb:Cold b) (hc:Cold c) (hj:Cold j) (hu:Cold u) :
    tailA (lineTest a b c j u)=2*test a u b ∧
    tailB (lineTest a b c j u)= -2*mix a u b j := by
  let T := cr a (second b u («X» 2)) (third c j u («X» 2) («X» 3))
  have h₁ := cr_cold ha hb hc
  have h₂ := cr_cold ha hb hj
  have h₃ := cr_cold ha hu hc
  have h₄ := cr_cold ha hu hj
  have h₅ := cr_cold ha hu hb
  have d₁ (i:Fin 4) : pderiv 3 (T i) = cr a u b i := by
    rw [show T i=_ from cr_expand ..,cr_swap a b u]
    simp [pderiv_mul,pderiv_X_of_ne (by decide : (2:Fin 4)≠3),
      (h₁ i).zero3,(h₂ i).zero3,(h₃ i).zero3,(h₄ i).zero3,(h₅ i).zero3,pow_two]
  have d₂ (i:Fin 4) : pderiv 2 (pderiv 2 (T i)) = -2*cr a u j i := by
    rw [show T i=_ from cr_expand ..,cr_swap a b u]
    simp [pderiv_mul,pderiv_X_of_ne (by decide : (3:Fin 4)≠2),
      (h₁ i).zero2,(h₂ i).zero2,(h₃ i).zero2,(h₄ i).zero2,(h₅ i).zero2,pow_two]
    ring
  have d₃ : pderiv 3 (lineTest a b c j u)=mixed (cr a u b) T := by
    change pderiv 3 (quad T)=_
    simp only [quad,mixed,map_sub,pderiv_mul,d₁]
    ring
  constructor
  · rw [tailA,d₃]
    simp only [test,mixed,quad,map_add,map_sub,pderiv_mul,d₁,(h₅ _).zero3]
    ring
  rw [tailB,d₃]
  simp only [mixed,map_add,map_sub,pderiv_mul,d₂,(h₅ _).zero2,zero_mul,mul_zero,zero_add,add_zero]
  unfold mix mixed
  ring
end
section
def twiceBalance (P Q:Plane K) (φ:K→+*R) (y:R) :=
  2*atV φ y 0 P*atV φ y 1 Q*atV φ y (-1) Q =
    atV φ y 1 P*atV φ y 0 Q*atV φ y (-1) Q + atV φ y (-1) P*atV φ y 0 Q*atV φ y 1 Q

theorem twice_balance [IsDomain R] [NeZero (2:R)] {D:Plane K} (φ:K→+*R) (y:R)
    (ha:Cold a) (hb:Cold b) (hc:Cold c) (hj:Cold j) (hu:Cold u)
    (hd:D.degreeOf 3=2) (hw:weightedTotalDegree Fin.val D≤7) (h:D∣lineTest a b c j u) :
    twiceBalance (test a u b) (mix a u b j) φ y := by
  have hp := lead_piece ha hb hc hj hu
  let f := cr a (second b u («X» 2)) (third c j u («X» 2) («X» 3))
  have hP : Bound 4 (lineTest a b c j u) :=
    ((hp 0).1.mul (hp 3).1).sub ((hp 1).1.mul (hp 2).1)
  have h₀ := balance_of_factor φ y hd hw hP h
  obtain ⟨h₁,h₂⟩ := jet_pieces ha hb hc hj hu
  simp only [balance,h₁,h₂,map_mul,map_neg,map_ofNat] at h₀
  unfold twiceBalance
  apply mul_left_cancel₀ (pow_ne_zero 3 (NeZero.ne (2:R)))
  linear_combination h₀

theorem cr_shift (a b c:Row R) (v:R) :
    cr (fun i=>a i-v*b i) b c = cr a b c := by
  funext i
  fin_cases i <;> simp [cr,minor] <;> ring

theorem mix_map {S:Type} [CommRing S] (φ:R→+*S) (a b c d:Row R) :
    φ (mix a b c d)=mix (fun i=>φ (a i)) (fun i=>φ (b i))
      (fun i=>φ (c i)) (fun i=>φ (d i)) := by
  simp [mix,mixed,cr,minor]

def C0 (a b c d:Row R) (v:R) : Row R := fun i=> a i+v*b i-v*(c i+v*d i)
def D0 (b c d:Row R) (v:R) : Row R := fun i=> b i-v*d i-2*(c i+v*d i)

def Equation (a b f g r s:Row R) :=
  let P := fun v => test a b (C0 f g r s v)
  let Q := fun v => mix a b (C0 f g r s v) (D0 g r s v)
  2*P 0*Q 1*Q (-1)=P 1*Q 0*Q (-1)+P (-1)*Q 0*Q 1
end
end
section
variable {a b f g r s:Row R}
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
structure Flats (a b g r s:Row R) : Prop where
  gg : test a b g=0
  rr : test a b r=0
  ss : test a b s=0
  gr : mix a b g r=0
  gs : mix a b g s=0
  rs : mix a b r s=0

theorem cr_C (a b f g r s:Row R) (v:R) :
    cr a b (C0 f g r s v) = C0 (cr a b f) (cr a b g) (cr a b r) (cr a b s) v := by
  funext i
  fin_cases i <;> simp [cr,C0,minor] <;> ring

theorem cr_D (a b g r s:Row R) (v:R) :
    cr a b (D0 g r s v) = D0 (cr a b g) (cr a b r) (cr a b s) v := by
  funext i
  fin_cases i <;> simp [cr,D0,minor] <;> ring

theorem test_v (h:Flats a b g r s) (f:Row R) (v:R) :
    test a b (C0 f g r s v)=test a b f + v*(mix a b f g - mix a b f r)-v^2*mix a b f s := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  simp only [test,cr_C,mix,quad,mixed,C0] at *
  linear_combination v^2*h₁+v^2*h₂+v^4*h₃-v^2*h₄-v^3*h₅+v^3*h₆

theorem mix_v (h:Flats a b g r s) (f:Row R) (v:R) :
    mix a b (C0 f g r s v) (D0 g r s v)=mix a b f g - 2*mix a b f r - 3*v*mix a b f s := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  simp only [mix,test,cr_C,cr_D,quad,mixed,C0,D0] at *
  linear_combination 2*v*h₁+4*v*h₂+6*v^3*h₃-3*v*h₄-4*v^2*h₅+5*v^2*h₆

theorem Equation.eliminate [IsDomain R] [NeZero (2:R)] (e:Equation a b f g r s)
    (h:Flats a b g r s) (hn:mix a b f s≠0) :
    9*(2*test a b f)*mix a b f s +
      2*(mix a b f g-2*mix a b f r)*(2*mix a b f g-mix a b f r)=0 := by
  simp only [Equation,test_v h,mix_v h] at e
  apply mul_left_cancel₀ hn
  linear_combination -e
end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 28000
def roll (s l m:R) (a:Row R) : Row R :=
  ![a 0+s*a 1,l*a 0+m*a 1,a 2+s*a 3,l*a 2+m*a 3]

def flip (a:Row R) : Row R := ![a 0,a 2,a 1,a 3]

theorem cr_roll (s l m:R) (a b c:Row R) :
    cr (roll s l m a) (roll s l m b) (roll s l m c) =
      let h := cr a b c
      let d := m-s*l
      ![d*(m*h 0+l*h 1),d*(s*h 0+h 1),d*(m*h 2+l*h 3),d*(s*h 2+h 3)] := by
  funext i
  fin_cases i <;> simp [cr,minor,roll] <;> ring

theorem cr_flip (a b c:Row R) :
    cr (flip a) (flip b) (flip c) =
      let h := cr a b c
      ![-h 0,h 2,h 1,-h 3] := by
  funext i
  fin_cases i <;> simp [cr,minor,flip] <;> ring

structure Keeps (f:Row R→Row R) (w:R) : Prop where
  test : ∀ a b c, Segre.test (f a) (f b) (f c)= w*Segre.test a b c
  mix : ∀ a b c d, Segre.mix (f a) (f b) (f c) (f d)=w*Segre.mix a b c d
  first : ∀ a b c d v, C0 (f a) (f b) (f c) (f d) v=f (C0 a b c d v)
  second : ∀ b c d v, D0 (f b) (f c) (f d) v=f (D0 b c d v)

theorem keep_roll (s l m:R) : Keeps (roll s l m) ((m-s*l)^3) := by
  constructor
  · intro a b c
    simp [test,quad,cr_roll]; ring
  · intro a b c d
    simp [mix,mixed,cr_roll]; ring
  · intro a b c d v
    funext i
    fin_cases i <;> simp [roll,C0] <;> ring
  intro b c d v
  funext i
  fin_cases i <;> simp [roll,D0] <;> ring

theorem keep_flip : Keeps (flip (R:=R)) 1 := by
  constructor
  · intro a b c
    simp [test,quad,cr_flip]; ring
  · intro a b c d
    simp [mix,mixed,cr_flip]; ring
  · intro a b c d v
    funext i
    fin_cases i <;> simp [flip,C0]
  intro b c d v
  funext i
  fin_cases i <;> simp [flip,D0]

theorem Equation.keep {f:Row R→Row R} {w:R} {a b x y z t:Row R}
    (h:Equation a b x y z t) (k:Keeps f w) :
    Equation (f a) (f b) (f x) (f y) (f z) (f t) := by
  simp only [Equation,k.first,k.second,k.test,k.mix] at *
  linear_combination w^3*h
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
namespace Pole
def slab (a m e f:R) : Row R := ![a,m,e-m,f]
abbrev face (a m e:R) := slab a m e 0

variable {a m e h z p:R} {g r s:Row R}

theorem scaled (a m e h z p:R) (f:Row R) (i:Fin 4) :
    cr (face a m e) (face (p*h) (p*z) 0) f i=p*cr (face a m e) (face h z 0) f i := by
  fin_cases i <;> simp [cr,minor,face,slab] <;> ring

theorem scaled_test (a m e h z p:R) (f:Row R) :
    test (face a m e) (face (p*h) (p*z) 0) f=p^2*test (face a m e) (face h z 0) f := by
  simp only [test,quad,scaled]
  ring

theorem scaled_mix (a m e h z p:R) (f g:Row R) :
    mix (face a m e) (face (p*h) (p*z) 0) f g=p^2*mix (face a m e) (face h z 0) f g := by
  simp only [mix,mixed,scaled]
  ring

theorem unscale [IsDomain R] {f:Row R} (hp:p≠0)
    (he:Equation (face a m e) (face (p*h) (p*z) 0) f g r s) :
    Equation (face a m e) (face h z 0) f g r s := by
  simp only [Equation,scaled_test,scaled_mix] at he
  unfold Equation
  apply mul_left_cancel₀ (pow_ne_zero 6 hp)
  linear_combination he

theorem cofactor (a m e h z:R) (f:Row R) :
    cr (face a m e) (face h z 0) f =
      let δ := a*z-m*h
      ![-e*z*f 3, -(δ+e*h)*f 3,δ*f 3,δ*(f 1+f 2)+e*(h*f 1-z*f 0)] := by
  funext i
  fin_cases i <;> simp [cr,minor,face,slab] <;> ring

def bar (a m e h z:R) (f:Row R) :=
  (a*z-m*h)*(f 1+f 2)+e*(h*f 1-z*f 0)

theorem face_test (a m e h z:R) (f:Row R) :
    test (face a m e) (face h z 0) f =
      -e*z*f 3*bar a m e h z f+(a*z-m*h+e*h)*(a*z-m*h)*(f 3)^2 := by
  simp [test,quad,cofactor,bar]
  ring

theorem face_mix (a m e h z:R) (f:Row R) (hg:g 3=0) :
    mix (face a m e) (face h z 0) f g = -e*z*f 3*bar a m e h z g := by
  simp [mix,mixed,cofactor,bar,hg]

theorem flats (a m e h z:R) (hg:g 3=0) (hr:r 3=0) (hs:s 3=0) :
    Flats (face a m e) (face h z 0) g r s := by
  constructor <;> simp [test,mix,mixed,quad,cofactor,hg,hr,hs]
end Pole
end
section
namespace Pole
variable [IsDomain R] {a m e h z p l:R} {f g r s:Row R}

theorem steady [NeZero (2:R)] [NeZero (3:R)] (he:e≠0) (hz:z≠0)
    (hg:g 3=0) (hs:s 3=0) (h₁:bar a m e h z s≠0)
    (h₀:test (face a m e) (face h z 0) (D0 g r s 0)=0)
    (h₂:test (face a m e) (face h z 0) (D0 g r s 1)=0) : r 3=0 := by
  have ht : 2*3*e*z*bar a m e h z s*r 3=0 := by
    simp only [face_test,D0,bar,hg,hs] at h₀ h₂ ⊢
    linear_combination h₀ - h₂
  exact (mul_eq_zero.mp ht).resolve_left (by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (NeZero.ne 2) (NeZero.ne 3)) he) hz) h₁)

def meets (z x s g r : R) := 9*x*s + z*(g-2*r)*(2*g-r)=0

theorem meets_of_eq [NeZero (2:R)] (he:e≠0) (hz:z≠0)
    (hg:g 3=0) (hr:r 3=0) (hs:s 3=0) (h₁:bar a m e h z s≠0)
    (hl:l≠0) (hf:f 3= -l*e)
    (ht:Equation (face a m e) (face h z 0) f g r s) :
    meets z (z*bar a m e h z f+(a*z-m*h+e*h)*(a*z-m*h)*l)
      (bar a m e h z s) (bar a m e h z g) (bar a m e h z r) := by
  have hv : mix (face a m e) (face h z 0) f s≠0 := by
    rw [face_mix _ _ _ _ _ _ hs,hf]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr he) hz)
      (mul_ne_zero (neg_ne_zero.mpr hl) he)) h₁
  have heq := ht.eliminate (flats a m e h z hg hr hs) hv
  rw [face_test,face_mix _ _ _ _ _ _ hs,face_mix _ _ _ _ _ _ hg,face_mix _ _ _ _ _ _ hr,hf] at heq
  unfold meets
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (NeZero.ne (2:R)) (pow_ne_zero 4 he)) (pow_ne_zero 2 hl)) hz)
  linear_combination heq

end Pole
end
end
end
section
open Polynomial Finset
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
namespace Wake

def pulse (z m c d e f t:R) :=
  9*t*(e+f*t)*(2*(z+m*t)*(f-d)+d*z-c*m) +
    2*(z+m*t)*(2*e+c+(f+d)*t)*(5*e+c+(f+d)*t)
variable {z m c d e f : K}

theorem pulse_zero (h : ∀t,pulse z m c d e f t=0) :
    2*z*(2*e+c)*(5*e+c)=0 := by simpa [pulse] using h 0

theorem pulse_max (h : ∀t,pulse z m c d e f t=0) :
    12*m*(d-2*f)*(d-5*f)=0 := by
  have h1:=h 1
  have h2:=h 2
  have h3:=h (-1)
  have h0:=h 0
  simp only [pulse] at h0 h1 h2 h3
  linear_combination h2-3*h1+3*h0-h3

theorem pulse_third (h : ∀t,pulse z m c d e f t=0) :
    2*(2*z*d^2-5*z*d*f+20*z*f^2 - 4*m*d*e+32*m*e*f+4*m*c*d-5*m*c*f)=0 := by
  have h1:=h 1
  have h2:=h (-1)
  have h0:=h 0
  simp only [pulse] at h0 h1 h2
  linear_combination h1+h2-2*h0

theorem pulse_ratio (h:∀t,pulse z m c d e f t=0) (hz:z≠0) (hm:m≠0)
    (hc:d*z-c*m≠0) (h9:(9:K)≠0) : e*m=f*z := by
  have h₁ := h (-z/m)
  unfold pulse at h₁
  simp only [mul_div_cancel₀ _ hm,add_neg_cancel,mul_zero,zero_mul,zero_add,add_zero] at h₁
  have hv : e+f*(-z/m)=0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right (by
      simpa [sub_eq_add_neg] using hc))).resolve_left
      (mul_ne_zero h9 (div_ne_zero (neg_ne_zero.mpr hz) hm))
  field_simp at hv
  linear_combination hv

variable [CharP K 2130706433]

theorem pulse_impossible (h:∀t,pulse z m c d e f t=0) (hz:z≠0) (hm:m≠0)
    (hc:d*z-c*m≠0) : False := by
  have h₂:=pulse_ratio h hz hm hc (by exact_mod_cast
    (CharP.cast_eq_zero_iff K 2130706433 9).not.mpr Dp)
  have hn₂:(2:K)≠0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2130706433 2).not.mpr Dp
  have hn₁:(12:K)≠0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2130706433 12).not.mpr Dp
  have h₀ : (2*e+c)*(5*e+c)=0 := by
    apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero hn₂ hz)
    rw [←mul_assoc]
    exact pulse_zero h
  have hmax : (d-2*f)*(d-5*f)=0 := by
    apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero hn₁ hm)
    rw [←mul_assoc]
    exact pulse_max h
  have hf : f≠0 := by
    intro he
    rw [he,zero_mul] at h₂
    have ht:=(mul_eq_zero.mp h₂).resolve_right hm
    simp [he] at hmax
    simp [ht] at h₀
    exact hc (by simp [hmax,h₀])
  have h₁:=pulse_third h
  rcases mul_eq_zero.mp h₀ with h₀|h₀ <;>
    rcases mul_eq_zero.mp hmax with hd|hd <;>
    rw [eq_neg_of_add_eq_zero_left ((add_comm ..).trans h₀),
      sub_eq_zero.mp hd] at h₁
  · have hn : (72:K)*z*f^2=0 := by
      linear_combination (h₁ - (36:K)*f*h₂)
    exact (mul_ne_zero (mul_ne_zero (by exact_mod_cast (CharP.cast_eq_zero_iff K 2130706433 72).not.mpr Dp) hz) (pow_ne_zero _ hf)) hn
  · have hn : (54:K)*z*f^2=0 := by
      linear_combination (h₁ - (-36:K)*f*h₂)
    exact (mul_ne_zero (mul_ne_zero (by exact_mod_cast (CharP.cast_eq_zero_iff K 2130706433 54).not.mpr Dp) hz) (pow_ne_zero _ hf)) hn
  · have hn : (54:K)*z*f^2=0 := by
      linear_combination (h₁ - (18:K)*f*h₂)
    exact (mul_ne_zero (mul_ne_zero (by exact_mod_cast (CharP.cast_eq_zero_iff K 2130706433 54).not.mpr Dp) hz) (pow_ne_zero _ hf)) hn
  · have hn : (36:K)*z*f^2=0 := by
      linear_combination -(h₁ - (-126:K)*f*h₂)
    exact (mul_ne_zero (mul_ne_zero (by exact_mod_cast (CharP.cast_eq_zero_iff K 2130706433 36).not.mpr Dp) hz) (pow_ne_zero _ hf)) hn


theorem pulse_m (h:∀t,pulse z 0 c d e f t=0) (hz:z≠0) (hc:d*z-c*0≠0) : f≠0 := by
  intro he
  have h₀:=pulse_third h
  have h2:(2:K)≠0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2130706433 2).not.mpr Dp
  simp [he,h2,hz] at h₀
  exact hc (by simp [h₀])

theorem pulse_z (h:∀t,pulse 0 m c d e f t=0) (hm:m≠0) (hc:d*0-c*m≠0) : e≠0 := by
  intro he
  subst e
  have h1:=h 1
  have h2:=h (-1)
  have h3:=pulse_max h
  simp only [pulse] at h1 h2
  have ht : 12*m*c^2=0 := by linear_combination 3*h1-3*h2-h3
  have hn:(12:K)≠0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2130706433 12).not.mpr Dp
  simp [hn,hm] at ht
  exact hc (by simp [ht])

end Wake
end
section
namespace Wake

variable {p q:(Polynomial K)} {n m:ℕ} {a b:K}

def Tip (p:(Polynomial K)) (n:ℕ) (a:K) : Prop := ∃q:(Polynomial K), p=«X»^n*q ∧ q.eval 0=a

theorem Tip.add (hp:Tip p n a) (hq:Tip q n b) : Tip (p+q) n (a+b) := by
  obtain ⟨u,hu,rfl⟩:=hp
  obtain ⟨v,hv,rfl⟩:=hq
  exact ⟨u+v,by rw [hu,hv,mul_add],eval_add⟩
theorem Tip.sub (hp:Tip p n a) (hq:Tip q n b) : Tip (p-q) n (a-b) := by
  obtain ⟨u,hu,rfl⟩:=hp
  obtain ⟨v,hv,rfl⟩:=hq
  exact ⟨u-v,by rw [hu,hv,mul_sub],eval_sub ..⟩
theorem Tip.mul (hp:Tip p n a) (hq:Tip q m b) : Tip (p*q) (n+m) (a*b) := by
  obtain ⟨u,hu,rfl⟩:=hp
  obtain ⟨v,hv,rfl⟩:=hq
  exact ⟨u*v,by rw [hu,hv,pow_add,mul_mul_mul_comm],eval_mul⟩
theorem Tip.at_zero (p:(Polynomial K)) : Tip p 0 (p.eval 0) := ⟨p,by simp,rfl⟩
theorem Tip.num (x:ℕ) : Tip (x:(Polynomial K)) 0 (x:K) := ⟨x,by simp,by simp⟩
theorem Tip.change (hp:Tip p n a) (hm:n=m) : Tip p m a := hm ▸ hp
theorem Tip.mul_at (hp:Tip p n a) (hq:Tip q m b) (j:ℕ) (h:n+m=j) : Tip (p*q) j (a*b) :=
  (hp.mul hq).change h
theorem Tip.loosen (hp:Tip p n a) (j:ℕ) (h:j<n) : Tip p j 0 := by
  obtain ⟨u,hu,_⟩:=hp
  refine ⟨«X»^(n-j)*u,?_,?_⟩
  · rw [hu,←mul_assoc,←pow_add,Nat.add_sub_of_le h.le]
  rw [eval_mul,eval_pow,eval_X,zero_pow (by omega),zero_mul]
theorem Tip.down (hp:Tip p n 0) : ∃a, Tip p (n+1) a := by
  obtain ⟨u,hu,hv⟩:=hp
  have he : «X»∣u := by rw [X_dvd_iff,coeff_zero_eq_eval_zero]; exact hv
  obtain ⟨v,hv⟩:=he
  exact ⟨_,v,by rw [hu,hv,pow_succ,mul_assoc],rfl⟩
theorem Tip.zero (hp:Tip p n a) (h:p=0) : a=0 := by
  obtain ⟨u,hu,hv⟩:=hp
  rw [h,eq_comm] at hu
  have ht:=(mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ X_ne_zero)
  rw [←hv,ht,eval_zero]
theorem Tip.const (a:K) : Tip (C a) 0 a := ⟨C a,by simp,eval_C⟩
theorem Tip.zero_const (n:ℕ) : Tip (0:(Polynomial K)) n 0 := ⟨0,by simp,eval_zero⟩
theorem Tip.dvd_iff : (∃a, Tip p n a) ↔ «X»^n∣p := by
  constructor
  · rintro ⟨_,q,h,_⟩;exact ⟨q,h⟩
  rintro ⟨q,h⟩
  exact ⟨_,q,h,rfl⟩
theorem Tip.weak (hp:Tip p n a) (j:ℕ) (h:j≤n) : ∃b, Tip p j b :=
  dvd_iff.mpr ((pow_dvd_pow _ h).trans (dvd_iff.mp ⟨_,hp⟩))

end Wake
end
section
namespace Wake


def echo (h z a m e hx zx ax mx ex hy zy ay my ey D l b c:R) : R :=
  let j:=a*z-m*h
  let u:=2*l*h+(b-c)*z
  let v:=2*l*a+(b-c)*m
  let r:=j*(0-u)+e*(h*(D*zx-l*h-b*z)-z*(D*hx))
  let f:=j*(D*ex-v-c*e)+e*(h*(D*mx-l*a-b*m)-z*(D*ax))
  let g:=D*(j*ey+e*(h*my-z*ay))
  let s:=e*(h*zy-z*hy)
  let x:=z*f+(j+e*h)*j*l
  D*9*x*s+z*(g-2*r)*(2*g-r)

theorem echo_map {S:Type} [CommRing S] (φ:R→+*S)
    (h z a m e hx zx ax mx ex hy zy ay my ey D l b c:R) :
    φ (echo h z a m e hx zx ax mx ex hy zy ay my ey D l b c)=
      echo (φ h) (φ z) (φ a) (φ m) (φ e) (φ hx) (φ zx) (φ ax) (φ mx) (φ ex)
        (φ hy) (φ zy) (φ ay) (φ my) (φ ey) (φ D) (φ l) (φ b) (φ c) := by
  simp only [echo,map_ofNat,map_zero,map_mul,map_add,map_sub]

theorem echo_from {h z a m e hx zx ax mx ex hy zy ay my ey D l b c α β δ:R}
    {f g r s:Row R}
    (h1:D*α=l) (h2:D*β=b) (h3:D*δ=c) (hf₀:ax=f 0)
    (hf₁:mx=f 1+α*a+β*m) (hf₂:ex-mx=f 2+α*a+δ*(e-m))
    (hr₀:hx=r 0) (hr₁:zx=r 1+α*h+β*z) (hr₂:0-zx=r 2+α*h+δ*(0-z))
    (hg:g=Pole.face ay my ey) (hs:s=Pole.face hy zy 0)
    (he:Pole.meets z (z*Pole.bar a m e h z f+(a*z-m*h+e*h)*(a*z-m*h)*α)
      (Pole.bar a m e h z s) (Pole.bar a m e h z g) (Pole.bar a m e h z r)) :
    echo h z a m e hx zx ax mx ex hy zy ay my ey D l b c=0 := by
  have hf : f 1+f 2=ex-2*α*a-(β-δ)*m-δ*e := by linear_combination -hf₁-hf₂
  have hr : r 1+r 2=0-(2*α*h+(β-δ)*z) := by linear_combination -hr₁-hr₂
  have hf' : f 1=mx-α*a-β*m := by linear_combination -hf₁
  have hr' : r 1=zx-α*h-β*z := by linear_combination -hr₁
  simp only [Pole.meets,Pole.bar,hg,hs,Pole.face,Pole.slab,Matrix.cons_val,hf,hr] at he
  simp only [hf',hr',
    ←hr₀,←hf₀] at he
  rw [←h1,←h2,←h3]
  unfold echo
  linear_combination D^2*he

theorem Tip.two : Tip (2:(Polynomial K)) 0 2 := by simpa using Tip.num (K:=K) 2
theorem Tip.nine : Tip (9:(Polynomial K)) 0 9 := by simpa using Tip.num (K:=K) 9

end Wake
end
end
section
open MvPolynomial Finset QuadTaylor.Euler.Simple
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
variable {k:Type} [Field k] {A B:Four k}
local notation "Fk" => RatFunc k
variable {R:Type} [CommRing R]
set_option maxHeartbeats 2300000
set_option maxRecDepth 23000
theorem seal_pair [IsDomain R] [NeZero (2:R)] (φ:Fk→+*R) (r:R)
    (ha:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hs:Coal.Seal A B) :
    twiceBalance (test (speed A B) (line B) (drag A B))
      (mix (speed A B) (line B) (drag A B) (jerk A B)) φ r := by
  obtain ⟨D,hD,K,inst,ι,ψ,x,y,s,t,v,w,u,hψ,h₀,h₁,_⟩ := hs
  have hι (a:k) : ψ (RatFunc.C a)=ι a := by
    have hh := DFunLike.congr_fun hψ (Polynomial.C a)
    simpa only [RingHom.comp_apply,RatFunc.algebraMap_C,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C] using hh
  have hx : ψ RatFunc.X=x := by
    have hh := DFunLike.congr_fun hψ Polynomial.X
    simpa only [RingHom.comp_apply,RatFunc.algebraMap_X,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X] using hh
  apply twice_balance φ r (Cold.speed A B) (Cold.drag A B) (Cold.lift A B)
    (Cold.jerk A B) (line_cold B) hD.top hD.weight
  unfold lineTest
  apply h₁
  exact segre_orbit (ρ:=eval₂Hom ψ ![y,v,w,u]) (ι:=ι) (x:=x) (s:=s) (t:=t)
    (y:=y) (v:=v) (w:=w) (u:=u) ha hb (fun a=>by simp [hι]) (by simp [hx])
    (by simp) (by simp) (by simp) (by simp) h₀


def slit (φ:Fk→+*R) (r:R) (A:Four k) : Row R := fun i=> atV φ r 0 (line A i)

theorem line_at (φ:Fk→+*R) (r v:R) (A:Four k) (i:Fin 4) :
    atV φ r v (line A i)=slit φ r A i := by
  have h (s t:k) : atV φ r v (pinned s t A) = atV φ r 0 (pinned s t A) := by
    suffices (atV φ r v).comp (pinned s t) = (atV φ r 0).comp (pinned s t)
      from DFunLike.congr_fun this A
    apply MvPolynomial.ringHom_ext
    · intro x;simp [pinned,atV]
    intro j
    fin_cases j <;> simp [pinned,atV]
  fin_cases i <;>simp [slit,line,h]

theorem seal_equation [IsDomain R] [NeZero (2:R)] (φ:Fk→+*R) (r:R)
    (ha:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hs:Coal.Seal A B) :
    Equation (slit φ r A) (slit φ r B) (slit φ r (pderiv 0 A)) (slit φ r (pderiv 1 A))
      (slit φ r (pderiv 0 B)) (slit φ r (pderiv 1 B)) := by
  have h := seal_pair φ r ha hb hs
  have h₀ (v:R) : atV φ r v («X» 1)=v := by simp [atV]
  simp only [twiceBalance,test_map,mix_map] at h
  simp only [speed,drag,jerk,tangent,map_add,map_sub,map_mul,map_ofNat,line_at,h₀] at h
  simp only [test,mix,cr_shift] at h
  exact h
end
section
open MvPolynomial Finset
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
section
open QuadTaylor.Euler.Simple Aster71.Plane.Cubic.Grid.Generic
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
structure Frame (R:Type) where
  s:R
  t:R
  l:R
  m:R
  n:R
  f:R

namespace Frame
variable {S:Type} [CommRing S]

def along (q:Frame R) (φ:R→+*S) : Frame S :=
  ⟨φ q.s,φ q.t,φ q.l,φ q.m,φ q.n,φ q.f⟩

def act (q:Frame R) (a:Row R) : Row R :=
  flip (roll q.t q.n q.f (flip (roll q.s q.l q.m a)))

theorem act_along (q:Frame R) (φ:R→+*S) (a:Row R) :
    (q.along φ).act (fun i=>φ (a i))=fun i=>φ (q.act a i) := by
  funext i
  fin_cases i <;> simp [act,roll,flip,along]

theorem act_keep (q:Frame R) : ∃w,Keeps q.act w := by
  have hh {f g:Row R→Row R} {x y:R} (p:Keeps f x) (r:Keeps g y) :
      Keeps (fun a=>f (g a)) (x*y) :=
    ⟨fun a b c => by rw [p.test,r.test,mul_assoc],
      fun a b c d=>by rw [p.mix,r.mix,mul_assoc],
      fun a b c d v=>by rw [p.first,r.first],
      fun b c d v=>by rw [p.second,r.second]⟩
  have hw := hh keep_flip (hh (keep_roll q.t q.n q.f) (hh keep_flip (keep_roll q.s q.l q.m)))
  exact ⟨_,hw⟩

theorem strong (q:Frame R) (hs:q.m-q.s*q.l≠0) (ht:q.f-q.t*q.n≠0)
    [IsDomain R] (a b:Row R) (x y:R) (h:∀i,q.act a i*x=q.act b i*y) :
    ∀i,a i*x=b i*y := by
  have hh (s l m:R) (p:m-s*l≠0) (c d:Row R)
      (r:∀i,roll s l m c i*x=roll s l m d i*y) :
      ∀i,c i*x=d i*y := by
    have h₀ := r 0
    have h₁ := r 1
    have h₂ := r 2
    have h₃ := r 3
    simp [roll] at h₀ h₁ h₂ h₃
    intro i
    apply mul_left_cancel₀ p
    fin_cases i
    · linear_combination (norm:=ring1!) m*h₀-s*h₁
    · linear_combination (norm:=ring1!) h₁-l*h₀
    · linear_combination (norm:=ring1!) m*h₂-s*h₃
    · linear_combination (norm:=ring1!) h₃-l*h₂
  have hf (c d:Row R) (r:∀i,flip c i*x=flip d i*y) : ∀i,c i*x=d i*y := by
    intro i
    fin_cases i
    · exact r 0
    · exact r 2
    · exact r 1
    · exact r 3
  unfold act at h
  exact hh _ _ _ hs _ _ (hf _ _ (hh _ _ _ ht _ _ (hf _ _ h)))

variable {k:Type} [Field k] {A B:Four k}

theorem seal_rows [IsDomain R] [NeZero (2:R)] (q:Frame R)
    (φ:RatFunc k→+*R) (r:R)
    (ha:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hs:Coal.Seal A B) :
    let z := fun F=>q.act (slit φ r F)
    Equation (z A) (z B) (z (pderiv 0 A)) (z (pderiv 1 A))
      (z (pderiv 0 B)) (z (pderiv 1 B)) ∧
    ∀v,test (z A) (z B) (D0 (z (pderiv 1 A)) (z (pderiv 0 B)) (z (pderiv 1 B)) v)=0 := by
  obtain ⟨w,hq⟩ := q.act_keep
  refine ⟨(seal_equation φ r ha hb hs).keep hq,fun v=>?_⟩
  have h := congrArg (atV φ r v) (seal_test ha hb hs)
  have h₀ : atV φ r v («X» 1)=v := by simp [atV]
  rw [test_map] at h
  simp only [speed,jerk,tangent,map_add,map_sub,map_mul,map_ofNat,line_at,h₀,
    map_zero,test,cr_shift] at h
  rw [hq.second,hq.test]
  exact mul_eq_zero_of_right w h
end Frame
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
namespace Frame
variable {S:Type} [CommRing S] {q:Frame R} {φ:R→+*S} {d:R→S}
    {α β γ δ:S}

structure Rate (q:Frame R) (φ:R→+*S) (d:R→S) (α β γ δ:S) : Prop where
  add : ∀x y,d (x+y)=d x+d y
  mul : ∀x y,d (x*y)=d x*φ y+φ x*d y
  s : d q.s=0
  t : d q.t=0
  l : d q.l=α+β*φ q.l
  m : d q.m=α*φ q.s+β*φ q.m
  n : d q.n=γ+δ*φ q.n
  f : d q.f=γ*φ q.t+δ*φ q.f

def pushed (q:Frame R) (φ:R→+*S) (a:Row R) : Row S := fun i=> φ (q.act a i)

theorem Rate.rate (h:Rate q φ d α β γ δ) (a:Row R) :
    let b := q.pushed φ a
    let c := (q.along φ).act (fun i=>d (a i))
    d (q.act a 0)=c 0 ∧
    d (q.act a 1)=c 1+α*b 0+β*b 1 ∧
    d (q.act a 2)=c 2+γ*b 0+δ*b 2 ∧
    d (q.act a 3)=c 3+α*b 2+γ*b 1+(β+δ)*b 3 := by
  simp [act,pushed,roll,flip,along,h.add,h.mul,h.s,h.t,h.l,h.m,h.n,h.f]
  all_goals repeat' first | constructor | ring1

theorem coeffs {s t l m n f:K} (hs:m-s*l≠0) (ht:f-t*n≠0) (l' m' n' f':K) :
    ∃ α β γ δ:K, l'=α+β*l ∧ m'=α*s+β*m ∧ n'=γ+δ*n ∧ f'=γ*t+δ*f := by
  have hh (s l m x y:K) (h:m-s*l≠0) : ∃a b:K,x=a+b*l ∧ y=a*s+b*m := by
    refine ⟨x-((y-s*x)/(m-s*l))*l,(y-s*x)/(m-s*l),?_,?_⟩
    · ring
    field_simp
    ring
  obtain ⟨a,b,ha,hb⟩ := hh _ _ _ l' m' hs
  obtain ⟨c,e,hc,he⟩ := hh _ _ _ n' f' ht
  exact ⟨a,b,c,e,ha,hb,hc,he⟩

def vector (q:Frame R) : Row R := ![q.l*q.n,q.m*q.n,q.l*q.f,q.m*q.f]

theorem vector_ne [IsDomain R] (hs:q.m-q.s*q.l≠0) (ht:q.f-q.t*q.n≠0) :
    q.vector≠0 := by
  intro he
  have hm := congrFun he 1
  have hn := congrFun he 2
  have hf := congrFun he 3
  have hl := congrFun he 0
  simp [vector] at hm hn hf hl
  rcases hf with hm'|hf'
  · have hy : q.l≠0 := fun h=>hs (by simp [hm',h])
    exact ht (by simp [hn.resolve_left hy,hl.resolve_left hy])
  have hy : q.n≠0 := fun h=>ht (by simp [hf',h])
  exact hs (by simp [hm.resolve_right hy,hl.resolve_right hy])

theorem vector_dot (q:Frame R) (a:Row R) :
    ∑ i,a i*q.vector i=q.act a 3 := by
  simp [Fin.sum_univ_four,vector,act,roll,flip]
  ring
end Frame
end
section
namespace Pole
variable {p z x y s g r:R}

theorem meets.dvd (h:meets z x s g r) (hp:Prime p) (h₂:¬p∣2)
    (hz:¬p∣z) (hs:p∣x*s) (hr:p∣r) : p∣g := by
  unfold meets at h
  have hd : p∣z*(g-2*r)*(2*g-r) := by
    rw [show z*(g-2*r)*(2*g-r)= -(9*x*s) by linear_combination h]
    rw [mul_assoc]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hs _)
  rcases hp.dvd_or_dvd hd with h₀|h₀
  · have hk := (hp.dvd_or_dvd h₀).resolve_left hz
    simpa using dvd_add hk (dvd_mul_of_dvd_right hr 2)
  have hk : p∣2*g := by simpa using dvd_add h₀ hr
  exact (hp.dvd_or_dvd hk).resolve_left h₂

variable [IsDomain R] {a m h c e v w:R}

theorem meets.shorten (h:meets z (p*x) (p^2*s) (p*g) (p^2*r))
    (hp:p≠0) : meets z (p*x) s g (p*r) := by
  unfold meets at h ⊢
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  linear_combination h

theorem meets.twice (h:meets z x (p^2*s) g r) (hp:Prime p) (h₂:¬p∣2)
    (hz:¬p∣z) (hr:p∣r) (hflat:p∣g → p∣x ∧ p^2∣r) :
    p^2∣g := by
  have hg := h.dvd hp h₂ hz (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ Dp) _) _) hr
  obtain ⟨⟨d,hd⟩,⟨f,hf⟩⟩ := hflat hg
  obtain ⟨b,hb⟩ := hg
  rw [hd,hb,hf] at h
  have ht := h.shorten hp.ne_zero
  rw [pow_two,hb]
  exact mul_dvd_mul_left p (ht.dvd hp h₂ hz (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (dvd_mul_right ..))
end Pole
end
section
namespace Pole
open Polynomial
variable {a m h z p c e:R}

theorem bar_s (a m h z e p d y t:R) :
    bar a m e h z (face (d*h+p*y) (d*z+p*t) 0) = e*p*(h*t-z*y) := by
  simp [bar,face,slab]
  ring

theorem bar_r (a m h z e p d y t b:R) :
    bar a m e h z (face (d*h+p*y) (d*z+p*t) (p*b)) =
      p*((a*z-m*h)*b+e*(h*t-z*y)) := by
  simp [bar,face,slab]
  ring

theorem bar_f_dvd (f:Row R) (hp:p∣e) (hd:p∣a*z-m*h) :
    p∣bar a m e h z f := dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hp _)

theorem bar_y (a m h z e v n u:R) :
    bar a m e h z (face v n u)=(a*z-m*h)*u+e*(h*n-z*v) := by
  simp [bar,face,slab]

theorem bar_attack [IsDomain R] {l y t b:R} {f:Row R} (hp:Prime p) (h₂:¬p∣2)
    (hz:¬p∣z) (ws:R) (hv:R) (hh:¬p∣hv)
    (hne:meets z (z*bar a m (p*c) h z f+(a*z-m*h+p*c*h)*(a*z-m*h)*l)
      (p*c*p*ws) ((a*z-m*h)*hv+p*c*y) (p*((a*z-m*h)*b+p*c*t))) :
    p∣a*z-m*h ∧ p^2 ∣ (a*z-m*h)*hv+p*c*y := by
  have h₅ : p∣p*c := dvd_mul_right ..
  have hd : p∣ (a*z-m*h)*hv+p*c*y → p∣a*z-m*h := by
    intro hk
    have hx := (dvd_add_left (dvd_mul_of_dvd_left h₅ y)).mp hk
    exact (hp.dvd_or_dvd hx).resolve_right hh
  rw [show p*c*p*ws=p^2*(c*ws) by ring] at hne
  suffices ht:p^2∣(a*z-m*h)*hv+p*c*y by
    exact ⟨hd ((dvd_pow_self p (by decide : 2≠0)).trans ht),ht⟩
  apply hne.twice hp h₂ hz (dvd_mul_right ..)
  intro hh
  have hj := hd hh
  refine ⟨dvd_add (dvd_mul_of_dvd_right (bar_f_dvd f h₅ hj) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hj _) _),?_⟩
  rw [pow_two]
  exact mul_dvd_mul_left p (dvd_add (dvd_mul_of_dvd_left hj _) (dvd_mul_of_dvd_left h₅ _))
end Pole
end
section
namespace Pole
open Polynomial
variable {a m h z p c:(Polynomial K)}

theorem exposed (hp:Prime p) (hh:¬p∣p.derivative) (hc:¬p∣c) :
    ¬p∣(p*c).derivative := by
  rw [Polynomial.derivative_mul]
  have ht := dvd_mul_right p c.derivative
  rw [dvd_add_left ht]
  exact fun h => hc ((hp.dvd_or_dvd h).resolve_left hh)

theorem breach (hp:Prime p) (ha:¬p∣a) (hc:¬p∣c)
    (hw:¬p∣h*z.derivative-z*h.derivative)
    (hd:p∣a*z-m*h)
    (hd':p^2∣(a*z-m*h)*(p*c).derivative+p*c*(h*m.derivative-z*a.derivative)) :
    False := by
  obtain ⟨d,hd⟩ := hd
  have hm := congrArg Polynomial.derivative hd
  rw [Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_mul,
    Polynomial.derivative_mul] at hm
  rw [hd,Polynomial.derivative_mul,pow_two p] at hd'
  have h₀ : p∣d*(p.derivative*c+p*c.derivative)+c*(h*m.derivative-z*a.derivative) := by
    apply (mul_dvd_mul_iff_left hp.ne_zero).mp
    rwa [mul_add,←mul_assoc,←mul_assoc p c]
  have h₁ : p∣c*(a*z.derivative-m*h.derivative) := by
    have he :
        d*(p.derivative*c+p*c.derivative)+c*(h*m.derivative-z*a.derivative) =
        c*(a*z.derivative-m*h.derivative) + p*(d*c.derivative-c*d.derivative) := by
      linear_combination -c*hm
    rw [he,dvd_add_left (dvd_mul_right ..)] at h₀
    exact h₀
  have h₂ := (hp.dvd_or_dvd h₁).resolve_left hc
  have h₃ : p∣a*(h*z.derivative-z*h.derivative) := by
    rw [show a*(h*z.derivative-z*h.derivative)=
      h*(a*z.derivative-m*h.derivative)-p*d*h.derivative by linear_combination -h.derivative*hd]
    exact dvd_sub (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  exact hw ((hp.dvd_or_dvd h₃).resolve_left ha)

end Pole
end
section
namespace Pole
open Polynomial
variable {a m h z p c l:(Polynomial K)} {f g r s : Row (Polynomial K)}
theorem pole [NeZero (2:(Polynomial K))] [NeZero (3:(Polynomial K))]
    (hp:Prime p) (h₂:¬p∣2) (ha:¬p∣a) (hc:¬p∣c) (hz:¬p∣z)
    (hp':¬p∣p.derivative) (hw:¬p∣h*z.derivative-z*h.derivative)
    (hl:l≠0) (hf:f 3= -l*(p*c))
    (hg:g=face a.derivative m.derivative (p*c).derivative)
    (hs:s=face (p*h).derivative (p*z).derivative 0)
    (hr:∃ d y t b, r=face (d*h+p*y) (d*z+p*t) (p*b))
    (ht:Equation (face a m (p*c)) (face (p*h) (p*z) 0) f g r s) : False := by
  obtain ⟨d,y,t,b,hr⟩ := hr
  have he : p*c≠0 := mul_ne_zero hp.ne_zero (fun h => hc (by rw [h];exact dvd_zero _))
  have hz' : z≠0 := fun h=>hz (by rw [h];exact dvd_zero _)
  have hv : h*z.derivative-z*h.derivative≠0 :=
    fun h'=>hw (by rw [h'];exact dvd_zero _)
  have h₁ : bar a m (p*c) h z s≠0 := by
    rw [hs,Polynomial.derivative_mul,Polynomial.derivative_mul,bar_s]
    exact mul_ne_zero (mul_ne_zero he hp.ne_zero) hv
  have h₀ := meets_of_eq he hz' (g:=g) (r:=r) (s:=s) (by rw [hg];rfl)
    (by rw [hr];rfl) (by rw [hs];rfl) h₁ hl hf (unscale hp.ne_zero ht)
  rw [hs,Polynomial.derivative_mul,Polynomial.derivative_mul,bar_s,hr,bar_r,hg,bar_y] at h₀
  obtain ⟨h₃,h₄⟩ := bar_attack hp h₂ hz _ _ (exposed hp hp' hc) h₀
  exact breach hp ha hc hw h₃ h₄
end Pole
end
section
namespace Pole
open Polynomial
variable {a m h z p c α β γ δ d y t:(Polynomial K)} {f g r s : Row (Polynomial K)}
theorem force_equal [NeZero (2:(Polynomial K))] [NeZero (3:(Polynomial K))]
    (hp:Prime p) (h₂:¬p∣2) (ha:¬p∣a) (hc:¬p∣c) (hz:¬p∣z)
    (hp':¬p∣p.derivative) (hw:¬p∣h*z.derivative-z*h.derivative)
    (hf:0=f 3+α*(p*c-m)+γ*m)
    (hg:g=face a.derivative m.derivative (p*c).derivative)
    (hs:s=face (p*h).derivative (p*z).derivative 0)
    (h₀:d*h+p*y=r 0)
    (h₁:d*z+p*t=r 1+α*(p*h)+β*(p*z))
    (h₃:0=r 3+α*(0-p*z)+γ*(p*z))
    (h₄:0=r 1+α*(p*h)+β*(p*z)+(r 2+γ*(p*h)+δ*(0-p*z)))
    (ht:Equation (face a m (p*c)) (face (p*h) (p*z) 0) f g r s)
    (hu:∀v,test (face a m (p*c)) (face (p*h) (p*z) 0) (D0 g r s v)=0) :
    α=0 ∧ γ=0 := by
  have he : p*c≠0 := mul_ne_zero hp.ne_zero (fun h => hc (by rw [h];exact dvd_zero _))
  have hz' : z≠0 := fun h=>hz (by rw [h];exact dvd_zero _)
  have hv : h*z.derivative-z*h.derivative≠0 :=
    fun h'=>hw (by rw [h'];exact dvd_zero _)
  have hm : bar a m (p*c) h z s≠0 := by
    rw [hs,Polynomial.derivative_mul,Polynomial.derivative_mul,bar_s]
    exact mul_ne_zero (mul_ne_zero he hp.ne_zero) hv
  have htest (v:(Polynomial K)) : test (face a m (p*c)) (face h z 0) (D0 g r s v)=0 := by
    have hx := hu v
    rw [scaled_test] at hx
    exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hp.ne_zero)
  have hr := steady he hz' (by rw [hg];rfl) (by rw [hs];rfl) hm (htest 0) (htest 1)
  have hαγ:α=γ := by
    apply mul_right_cancel₀ (mul_ne_zero hp.ne_zero hz')
    linear_combination h₃ + hr
  have hk : α=0 := by
    by_contra hα
    refine pole hp h₂ ha hc hz hp' hw hα ?_ hg hs ?_ ht
    · rw [←hαγ] at hf
      linear_combination -hf
    refine ⟨d,y,t-α*h-β*z,-α*h-β*z-γ*h+δ*z,?_⟩
    funext i
    fin_cases i
    · exact h₀.symm
    · change r 1=_
      simp [face,slab]
      linear_combination -h₁
    · change r 2=_
      simp [face,slab]
      linear_combination h₁-h₄
    exact hr
  exact ⟨hk,hαγ.symm.trans hk⟩
end Pole
end
end
end
end Aster71.Plane.Cramer.Tensor.Segre
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open Plane.QuadTaylor.FormalFlow Plane.QuadTaylor.Singular.Fine
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
open scoped Classical
variable {k : Type} [Field k]
open Atlas71.Physical.Mixed.Numeric
theorem exclude_of_grid_limits
    (hcap : Arrow.Cross.Window (AlgebraicClosure K))
    (hc : RankLimit (AlgebraicClosure K)) :
    ¬ Rest7117 := by
  rintro ⟨g,w,t,r,B,V,f,a,c,ht,hm,hl,hu⟩
  obtain ⟨fam,D,S,h⟩ := layer_of_chord c ht hm hl hu
  exact h.resolved Entry.Trail.all_paid (MidLayer.principal_limit_with_rank hcap hc)

end Aster71.Swell
end
