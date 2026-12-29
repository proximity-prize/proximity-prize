import ProximityPrize.SubmissionLower.P16GladeSlot

set_option linter.all false
set_option Elab.async false

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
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

open Spire Spire.Third

theorem span_size (hn : H ≠ 0) : tp ≤ sz := by
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (Finsupp.weight DoubleCut.tag)
  change tp = _ at he
  rw [DoubleCut.tag_eq] at he
  have ht : x.degree ≤ sz := Finset.le_sup (f:=fun y => y.degree) hx
  have hc := triplet_degree x
  simp only [triplet,Slot.size] at hc
  omega

theorem glade_fuel (sp : Special b u) (hb : 3≤b) : 90000000000 ≤ Timber.fuel b u := by
  rcases sp with ⟨rfl,_,hr⟩|⟨rfl,hl,hr⟩
  · interval_cases b <;> decide +kernel
  · clear hb
    interval_cases b <;> decide +kernel

theorem choose_pattern (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (sp : Special sz wt) :
    ∃ l h m v, Station H v ∧ (l≤v ∧ v≤h) ∧ Pattern sz wt (endWeight H) tp bw l h m ∧
      (m=5 → pderiv 2 (pderiv 3 (toE H))≠0 ∨ bw=7) ∧
      (endWeight H=2 → m≠0 → 8≤sz ∧ (wt=7 → bw=7 ∨ tp=3 ∧ Plane.Lone (toE H) ∧ 7≤(toE H).degreeOf 1)) ∧
      (endWeight H=2 → tp=2 → bw=6) := by
  have hn := hh.prime.ne_zero
  have hn' := hh.full.prime.ne_zero
  obtain ⟨v,hv,hc,hb⟩ := origin hn
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have ha := widthSix (toE H) hn'
  rw [DoubleCut.base_top] at ha
  have span := brook_span (toE H) hn'
  rw [DoubleCut.base_pair,DoubleCut.base_top] at span
  change 2*tp≤bw ∧ bw≤2*tp+endWeight H ∧ bw≤3*tp at span
  have hs := span_size hn
  rcases sp with ⟨hu,hb₁,hb₂⟩|⟨hu,hb₁,hb₂⟩
  · have hq : endWeight H=1 ∨ endWeight H=2 := by omega
    rcases hq with he|he
    · have hp : pderiv 2 (pderiv 3 (toE H)) ≠ 0 := by
        obtain ⟨table⟩ := g.table
        have ht : endWeight (toE H) ≤ 1 := by rw [DoubleCut.base_top,he]
        by_cases hd : sz≤16
        · exact hh.close_sixteen table g.seed hu hb₁ hd ht
        exact hh.close_seventeen table g.seed hu (by omega) ht
      have hq := Plane.mixed_width hp
      have hsize := three_size hv (.inr ⟨hu,he⟩)
      by_cases hf : tp=2
      · refine ⟨3,min 6 sz,5,v,hv,by omega,?_,fun _ => .inl hp,by omega,by omega⟩
        rw [hu,he,hf,show bw=5 by omega]
        exact .sixWing (by omega)
      have hf' : tp=3 := by omega
      refine ⟨3,3,5,3,three_peak hn hu hf',by omega,?_,fun _ => .inl hp,by omega,by omega⟩
      rw [hu,he,hf',show bw=6 by omega]
      exact .sixWide (by omega)
    have hq : bw=6 := by omega
    have fast : (if 8≤sz then 1 else 0)≠0 → 8≤sz := by split <;> omega
    by_cases hf : tp=2
    · refine ⟨2,2,if 8≤sz then 1 else 0,2,two_peak hn hu he,by omega,?_,by split <;> omega,
        fun _ h => ⟨fast h,by omega⟩,by omega⟩
      rw [hu,he,hf,hq]
      exact .sixTwo
    have hf' : tp=3 := by omega
    refine ⟨3,3,if 8≤sz then 1 else 0,3,three_peak hn hu hf',by omega,?_,by split <;> omega,
      fun _ h => ⟨fast h,by omega⟩,by omega⟩
    rw [hu,he,hf',hq]
    exact .sixThree (by omega)
  have hsize := three_size hv (.inl hu)
  by_cases hq : bw=7
  · have hf : tp=3 := by omega
    have htop := seven_peak hn' hu hq
    by_cases he : endWeight H=1
    · refine ⟨3,3,5,3,htop,by omega,?_,fun _ => .inr hq,by omega,by omega⟩
      rw [hu,he,hf,hq]
      exact .sevenWide
    refine ⟨3,3,1,3,htop,by omega,?_,by omega,fun _ _ => ⟨by omega,fun _ => .inl hq⟩,by omega⟩
    rw [hu,show endWeight H=2 by omega,hf,hq]
    exact .sevenHigh
  by_cases he : endWeight H=1
  · refine ⟨3,7,6,v,hv,by omega,?_,by omega,by omega,by omega⟩
    rw [hu,he]
    rcases show tp=1 ∨ tp=2 ∨ tp=3 by omega with hf|hf|hf
    · rw [hf,show bw=3 by omega]
      exact .sevenOne
    · rcases show bw=4 ∨ bw=5 by omega with h|h
      · rw [hf,h]
        exact .sevenLow
      rw [hf,h]
      exact .sevenMid
    rw [hf,show bw=6 by omega]
    exact .sevenFull
  have he' : endWeight H=2 := by omega
  have hq' : bw=6 := by omega
  by_cases hf : tp=2
  · refine ⟨3,7,0,v,hv,by omega,?_,by omega,by omega,by omega⟩
    rw [hu,he',hf,hq']
    exact .sevenTwo
  have hf' : tp=3 := by omega
  by_cases hn₁ : sz≤15
  · refine ⟨3,7,0,v,hv,by omega,?_,by omega,by omega,by omega⟩
    rw [hu,he',hf',hq']
    exact .sevenThree hn₁
  by_cases hn₂ : v≤6
  · refine ⟨3,6,0,v,hv,by omega,?_,by omega,by omega,by omega⟩
    rw [hu,he',hf',hq']
    exact .sevenNarrow (by omega)
  have : v=7 := by omega
  subst v
  refine ⟨7,7,1,7,hv,by omega,?_,by omega,fun _ _ => ⟨by omega,fun _ => .inr ⟨hf',lone_seven hv hu hc⟩⟩,by omega⟩
  rw [hu,he',hf',hq']
  exact .sevenLone (by omega)

end Pine71.Swell
end
end
