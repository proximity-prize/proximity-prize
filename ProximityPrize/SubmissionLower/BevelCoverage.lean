-- ElevenThree
import ProximityPrize.SubmissionLower.BevelCash
import ProximityPrize.SubmissionLower.BevelCorner
set_option linter.all false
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

open Bevel
variable {x : Shape} {F : Form k}

theorem Trace.slope_eleven (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (hb : H.totalDegree=11)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (hs : 14≤topSlope H) :
    1489083 ≤ (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H := by
  let d := 131071+D.natDegree
  have hd : d ≤ 262144 := by unfold d;have := τ.short;omega
  have he : 131071 ≤ d := by unfold d;omega
  change 1489083 ≤ _ + altitude d H
  by_cases h4 : 15≤topSlope H
  · have hv := slope_four (m:=8) (grid_inj ρ) IRSProfile.card_index hp hb hu h4
      (by decide) (by decide) (by decide) d hd
    exact le_trans (by omega) hv
  have hs' : topSlope H=14 := by omega
  by_cases hn : iter 0 2 (iter 1 6 H) = 0
  case neg =>
    have hdiv {α β : k} {m : ℕ} (h : lineX α^m ∣ tube α β H) (hm : 7≤m) :
        lineX α^2 ∣ iter 0 2 (iter 1 6 H) :=
      iter_clean 0 2 (six_coord (n:=2) hu.le hs'.le (by decide) h hm)
    apply τ.linear_eleven g hh hu hp hn
    · have ha := iter_slope 0 2 (iter 1 6 H)
      have hc := iter_slope 1 6 H
      rw [show Bevel.slope 0=1 by decide] at ha
      rw [show Bevel.slope 1=2 by decide] at hc
      omega
    · have ha := iter_cost 0 hn d
      have hc := iter_cost 1 (iter_source 0 hn) d
      change altitude d _ + 8*d ≤ altitude d H
      omega
    · intro α β m h hm j _
      have hv := carries (tube α β) (iter_clean 0 j (hdiv h hm))
      exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hv
    · intro α β m h hm
      exact carries (tube α β) (hdiv h (by omega))
  by_cases hn' : iter 0 3 (iter 1 5 H) = 0
  case neg =>
    apply τ.linear_eleven g hh hu hp hn'
    · have ha := iter_slope 0 3 (iter 1 5 H)
      have hc := iter_slope 1 5 H
      rw [show Bevel.slope 0=1 by decide] at ha
      rw [show Bevel.slope 1=2 by decide] at hc
      omega
    · have ha := iter_cost 0 hn' d
      have hc := iter_cost 1 (iter_source 0 hn') d
      change altitude d _ + 8*d ≤ altitude d H
      omega
    · exact fun h hm j hj => Eleven.five_single hu.le h hm hn hj
    · exact fun h hm => Eleven.five_double hu.le h hm hn
  by_cases hm : iter 0 3 (iter 1 4 (pd 2 H)) = 0
  case neg =>
    apply τ.linear_eleven g hh hu hp hm
    · have ha := iter_slope 0 3 (iter 1 4 (pd 2 H))
      have hc := iter_slope 1 4 (pd 2 H)
      have hf : topSlope (pd 2 H) ≤ topSlope H-2 :=
        weightedTotalDegree_pderiv_le_sub Bevel.slope 2 H
      rw [show Bevel.slope 0=1 by decide] at ha
      rw [show Bevel.slope 1=2 by decide] at hc
      omega
    · have ha := iter_cost 0 hm d
      have hc := iter_cost 1 (iter_source 0 hm) d
      have hf := partial_height 2 (iter_source 1 (iter_source 0 hm)) d
      change altitude d _ + 8*d ≤ altitude d H
      omega
    · exact fun h hx j hj => Eleven.mixed_single hu.le h hx hn hj
    · exact fun h hx => Eleven.mixed_double hu.le h hx hn
  by_cases hel : ∃ x∈H.support,Finsupp.weight Bevel.slope x=14 ∧ x.degree=10
  · obtain ⟨x,hx,hx',hdeg⟩ := hel
    have ha : x 0<8 := by
      rw [slope_eq,deg_eq] at hx'
      rw [deg_eq] at hdeg
      omega
    have hc := crest_bound (grid_inj ρ) IRSProfile.card_index hp hx (hx'.trans hs'.symm) ha d
    rw [hdeg] at hc
    exact le_trans (by omega) hc
  have ht (x : Shape) (hx : x∈H.support) (hx' : Finsupp.weight Bevel.slope x=14) :
      x.degree=11 := by
    have hl : x.degree ≠ 10 := fun h => hel ⟨x,hx,hx',h⟩
    have hdeg : x.degree≤11 := (le_totalDegree hx).trans hb.le
    have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    rw [ord_eq] at hw
    rw [slope_eq] at hx'
    have he' := deg_eq x
    by_contra hc
    by_cases hx₁ : x 1=6
    · exact Eleven.six_left hx (by omega) hx₁ (by omega) (by omega) hn
    by_cases hx₂ : x 1=5
    · exact Eleven.five_left hx (by omega) hx₂ (by omega) (by omega) hn'
    exact Eleven.mixed_left hx (by omega) (by omega) (by omega) (by omega) hm
  obtain ⟨x,hx,hx'⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hh.prime.ne_zero)
    (fun y => Finsupp.weight Bevel.slope y)
  exact τ.residual_eleven hp hs' ht hx (hx'.symm.trans hs')


end Aster71.Swell
end
