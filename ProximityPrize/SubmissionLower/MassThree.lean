import ProximityPrize.SubmissionLower.MassOrdinary
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry
def PoolCap44 (P : Ideal R) (H : ℚ) := H ≤ 44 ∨ PlaneEscape P
end Iris71.Geo
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling.Tuned
open MvPolynomial (degreeOf)
open scoped Classical
variable {N : Net Ω (Fin 5)} {C h : ℕ} {g : Decoders} {w : K}
variable {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin} {F : R} {Q : Motion}

private theorem Regular.rebate561 {a b : ℚ} (q : Regular N C i j g w Γ Δ cut)
    (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hy : Q.Y = 3389035031273/1149396914400) (hg : Q.gain ≤ b)
    (he : 14500/1000 ≤ Q.E) (hv : Q.V = Dual.V)
    (E : ℚ) (pick : Ideal R → Dual.Family) (weights : Ideal R → ℚ)
    (U : Finset (Ideal R)) (hU : U ⊆ sponsors N C i Δ cut)
    (nn : ∀ P ∈ U, 0 ≤ weights P)
    (cost : ∀ P ∈ U, 303/10000 * weights P ≤ (registerRow N C i E Δ cut pick P).N)
    (hs : (∑ P ∈ U, weights P) < value 56100000000)
    (choices : (a = 35 ∧ b = 1066/1000) ∨ (a = 44 ∧ b = 1085/1000))
    (hbad : ¬ ∀ P ∈ U, weights P ≤ a ∨ PlaneEscape P) :
    firstProjection.lens.PoolRebates Q U id weights := by
  push Not at hbad
  obtain ⟨P,hP,hweight,hesc⟩ := hbad
  have hb₀ : b ≤ 1085/1000 := by rcases choices with h|h <;> linarith [h.2]
  intro F hf hm hb hlo hq hc I hI hi
  by_cases h₂ : degreeOf 2 F = 0
  · right
    have hnot : P ∉ I := by
      intro hit
      apply hesc
      refine ⟨F,(hi P hit).1,h₂,hf.ne_zero,?_⟩
      have hh := (div_lt_iff₀ Q.degree).mp (hq.trans_le (hg.trans hb₀))
      rw [hy] at hh
      linarith only [hh]
    have size : weights P + (∑ J ∈ I, weights J) ≤ ∑ J ∈ U, weights J := by
      rw [← sum_insert hnot]
      exact sum_le_sum_of_subset_of_nonneg (insert_subset hP hI) (fun k hk _ => nn k hk)

    have hsmall : (∑ J ∈ U, weights J) < 561 := hs.trans_eq (by norm_num [value,rat])
    refine (mul_le_mul_of_nonneg_left hg (sum_nonneg fun J hJ => nn J (hI hJ))).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_right (sum_nonneg nn) ((one_le_div Q.degree).mpr hlo))
    rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith only [hweight,hsmall,size]
  exact Or.inl (q.linear_rebate_pool p hu hy (hg.trans hb₀) he hv E pick weights U hU cost
    F hf hm hb h₂ hlo hq hc I hI hi)

theorem Regular.poolThree {D : Motion} (q : Regular N C i j g w Γ Δ cut)
    (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hy : Q.Y = 3389035031273/1149396914400) (hg : Q.gain ≤ 1085/1000)
    (he : 14500/1000 ≤ Q.E) (hv : Q.V = Dual.V)
    (E : ℚ) (pick : Ideal R → Dual.Family) (weights : Ideal R → ℚ)
    (U : Finset (Ideal R)) (hU : U ⊆ sponsors N C i Δ cut)
    (nn : ∀ P ∈ U, 0 ≤ weights P)
    (cost : ∀ P ∈ U, 303/10000 * weights P ≤ (registerRow N C i E Δ cut pick P).N)
    (hs : (∑ P ∈ U, weights P) < value 56100000000)
    (dy : D.Y = 3389035031273/1149396914400) (dg : D.gain ≤ 1066/1000)
    (de : 14500/1000 ≤ D.E) (dv : D.V = Dual.V) :
    (∀ P ∈ U, PoolCap P (weights P)) ∨
    ((∀ P ∈ U, PoolCap44 P (weights P)) ∧ firstProjection.lens.PoolRebates D U id weights) ∨
    firstProjection.lens.PoolRebates Q U id weights := by
  by_cases a : ∀ P ∈ U, PoolCap P (weights P)
  · exact .inl a
  by_cases b : ∀ P ∈ U, PoolCap44 P (weights P)
  · exact .inr (.inl ⟨b,q.rebate561 (a:=35) p hu dy dg de dv E pick weights U hU nn cost hs
      (.inl ⟨rfl,rfl⟩) a⟩)
  exact .inr (.inr (q.rebate561 (a:=44) p hu hy hg he hv E pick weights U hU nn cost hs
    (.inr ⟨rfl,rfl⟩) b))
end Iris71.Certificate.Corridor.Section
end
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable {b : QuotePanel} {H : Raw}
variable (q : Live72 g w t Γ h P r)
include q

theorem axisCap44 (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hb : 1 ≤ planeB F) (cap : PoolCap44 P r.H) :
    let fam := Radial.family (planeX F) (planeY F) (planeB F)
    (fam = .front → r.H ≤ 98) ∧ (fam = .full → r.H ≤ 44) := by
  rcases cap with h|h
  · exact ⟨fun _ => by linarith,fun _ => h⟩
  obtain ⟨f,w⟩ := q.axisCap hv p hb (.inr h)
  exact ⟨f,fun hh => (w hh).trans (by norm_num)⟩

theorem poolRoute44 (axis : isAxis P = false) (total : 264940000000000000 = t.card)
    (lid : Lids72 r P) (cfg : Numbers72 b.sheet.law) (ht : Tuning72 b.sheet.law.phase h) :
    ∃ v : Family, Admissible72 v P ∧ (v = .back → Iris71.Geo.Classified .back P) ∧
      ParentCase b (WithGrade r v) P ∧
      (PoolCap44 P r.H → (v = .front → r.H ≤ 98) ∧ (v = .full → r.H ≤ 44)) := by
  obtain ⟨v,hv,hb,hc,cap⟩ := q.poolRoute axis total lid cfg ht
  refine ⟨v,hv,hb,hc,?_⟩
  rintro (h|h)
  · exact ⟨fun _ => by linarith,fun _ => h⟩
  obtain ⟨f,w⟩ := cap (.inr h)
  exact ⟨f,fun hh => (w hh).trans (by norm_num)⟩
end Iris71.Certificate.Corridor.Section.Live72
end

namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual

theorem totalBelow {ι : Type} {I : Finset ι} {w t : ι → ℚ}
    {W start : ℕ} {i : Bin} {s : Supply}
    (hm : Mass I w t (value 215000) (value i.stop))
    (hp : 0 < W)
    (outer : ∀ {v A j}, s.has v A 1 j = true →
      AtMass I w t (value A) (value v))
    (go : s.has (i.stop+1) W 1 start = true) : (∑ x ∈ I, w x) < value W := by
  by_contra! hw
  have hv : 0 < value W := by unfold value rat; positivity
  have ht := hv.trans_le hw
  have h := (outer go I (Subset.refl _) ht hw).trans (mean_le hm.nonneg hm.hi ht)
  have hu : i.stop + 1 ≤ i.stop := (rat_le (by decide : 0 < 100000000)).mp h
  omega

end Iris71.Certificate.Corridor.Auction.Peak
