import ProximityPrize.SubmissionLower.FullRebate
import ProximityPrize.SubmissionLower.MassGrid

namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry
open MvPolynomial (degreeOf)
def PlaneEscape (P : Ideal R) := ∃ F : R, F ∈ P ∧ degreeOf 2 F = 0 ∧ F ≠ 0 ∧
  firstProjection.lens.magnitude F < 16/5
def PoolCap (P : Ideal R) (H : ℚ) := H ≤ 35 ∨ PlaneEscape P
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

private theorem linear_shape_pool (hy : Q.Y = 3389035031273/1149396914400) (hg : Q.gain ≤ 1085/1000)
    (h₂ : degreeOf 2 F ≠ 0) (hs : firstProjection.lens.magnitude F / Q.Y < Q.gain) :
    wt (jetF slots) F ≤ 1 ∧ wt (idxF slots) F = 2 ∧ wt (seedF slots 1) F ≤ 1 := by
  have h := (div_lt_iff₀ Q.degree).mp (hs.trans_le hg)
  rw [hy] at h
  change 3/4 * intrinsic F +
    (wt (seedF slots 1) F:ℚ)*88024/(4*((276799:ℕ)+1:ℚ)) < 1085/1000 * (3389035031273/1149396914400) at h
  norm_num at h
  have ht := (mul_le_mul_of_nonneg_left
    (show (1:ℚ) ≤ degreeOf 2 F by exact_mod_cast Nat.pos_of_ne_zero h₂)
    (show (0:ℚ) ≤ topRate by norm_num [topRate])).trans (high_factor F)
  unfold topRate at ht
  have hb : (0:ℚ) ≤ wt (seedF slots 1) F := Nat.cast_nonneg _
  have hx := Lens.linear_jet h₂ (show intrinsic F < 109/100 * topRate by
    unfold topRate
    linarith only [hb,h])
  refine ⟨hx, le_antisymm ?_ ?_, ?_⟩
  · apply Finset.sup_le
    intro d hd
    have hu := (Finset.le_sup (f:=jetF slots) hd).trans hx
    change d 0 + d 1 + d 2 ≤ 1 at hu
    change d 1 + 2*d 2 ≤ 2
    omega
  · have ha := Nat.pos_of_ne_zero h₂
    obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup F.support
      (show F.support.Nonempty from by
        by_contra hz
        rw [Finset.not_nonempty_iff_eq_empty] at hz
        simp [MvPolynomial.degreeOf_eq_sup,hz] at h₂) (fun d => d 2)
    rw [MvPolynomial.degreeOf_eq_sup,he] at ha
    refine le_trans ?_ (Finset.le_sup (f:=idxF slots) hd)
    change 2 ≤ d 1 + 2*d 2
    omega
  · by_contra! hc
    have hf : (2:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast Nat.succ_le_of_lt hc
    linarith only [ht,hf,h]

private theorem linear_size_pool (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hm : ¬ Fixed F) (hf : SmallFactor F)
    (hx : wt (jetF slots) F ≤ 1) (hy : wt (idxF slots) F = 2)
    (hb : wt (seedF slots 1) F ≤ 1) (hsub : Δ ⊆ Γ)
    (hz : ∀ z ∈ Δ, MvPolynomial.aeval (point g w z) F = 0) :
    Δ.card ≤ 1002000000000000 := by
  obtain ⟨r,U,V,F₀,a,hc,hw,hd⟩ := p
  have ha := ((box_mem slots).mp hf).2.2 0
  change wt (seedF slots 0) F ≤ 3611999 at ha
  have he : 0 < wt (seedF slots 0) F + 2130706433 * wt (seedF slots 1) F := by
    rw [seed_wt,seed_wt]
    change 0 < degreeOf 3 F + 2130706433*degreeOf 4 F
    unfold Iris71.Geo.Fixed at hm
    omega
  have hg : ∀ z ∈ Δ, (g z).natDegree ≤ 132300 := by
    intro z h
    have := hc.degree z (hsub h)
    omega
  have hs := Iris71.Geo.linear_card Δ r g w F (wt (seedF slots 0) F)
    (wt (seedF slots 1) F) le_rfl le_rfl (by omega) he hx hy hz
    (hc.inj.mono (show (Δ : Set K) ⊆ Γ from fun _ h => hsub h))
    hg (fun z h => by have := hw z (hsub h); omega)
  omega

/-- Sponsors sharing a linear equation are charged once for the union of their labels. -/
theorem Regular.linear_rebate_pool (q : Regular N C i j g w Γ Δ cut)
    (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hy : Q.Y = 3389035031273/1149396914400) (hg : Q.gain ≤ 1085/1000)
    (he : 14500/1000 ≤ Q.E) (hv : Q.V = Dual.V)
    (E : ℚ) (pick : Ideal R → Dual.Family) (weights : Ideal R → ℚ)
    (U : Finset (Ideal R)) (hU : U ⊆ sponsors N C i Δ cut)
    (cost : ∀ P ∈ U, 303/10000 * weights P ≤ (registerRow N C i E Δ cut pick P).N) :
    ∀ F : R, Prime F → ¬Fixed F → SmallFactor F → degreeOf 2 F ≠ 0 →
      Q.Y ≤ firstProjection.lens.magnitude F →
      firstProjection.lens.magnitude F / Q.Y < Q.gain →
      firstProjection.lens.magnitude F / Q.Y < firstProjection.lens.cutoff Q →
      ∀ I ⊆ U, (∀ P ∈ I, F ∈ id P ∧ weights P ≠ 0) →
      (∑ P ∈ I, weights P) ≤ 2 * Q.E * Q.V * Q.Y ^ 2 := by
  intro F _ hm hf h₂ _ hq _ I hI hi
  obtain ⟨hx,ho,ht⟩ := linear_shape_pool hy hg h₂ hq
  let map₀ := home N C i cut
  let B := I.biUnion (fiber Δ map₀)
  have hb : B ⊆ Γ := by
    intro x hx
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hx
    exact q.sub (fiber_mem.mp he).1
  have hz : ∀ x ∈ B, MvPolynomial.aeval (point g w x) F = 0 := by
    intro x hx
    obtain ⟨P,hP,he⟩ := mem_biUnion.mp hx
    exact q.sponsors_on (P:=P) x he F (hi P hP).1
  have hsize := linear_size_pool p hu hm hf hx ho ht hb hz
  have size : (∑ P ∈ I, (registerRow N C i E Δ cut pick P).N) ≤ (B.card:ℚ)/Settlement.scale := by
    unfold B map₀
    rw [card_biUnion (fiber_disjoint _ _ _),Nat.cast_sum,Finset.sum_div]
    exact sum_le_sum fun _ _ => netSamples_le _ _
  have lower : (303/10000:ℚ)*(∑ P ∈ I, weights P) ≤ (B.card:ℚ)/Settlement.scale := by
    rw [Finset.mul_sum]
    exact le_trans (sum_le_sum fun P hp => cost P (hI hp)) size
  have upper : (B.card:ℚ) ≤ 1002000000000000 := by exact_mod_cast hsize
  rw [hv,hy]
  unfold Dual.V
  unfold Settlement.scale at lower
  linarith only [he,lower,upper]


/-- On a pool for which the ordinary large-weight rows do not already suffice,
    a single heavy sponsor outside the low planes unlocks the stronger rate. -/
theorem Regular.poolSplit (q : Regular N C i j g w Γ Δ cut)
    (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hy : Q.Y = 3389035031273/1149396914400) (hg : Q.gain ≤ 1085/1000)
    (he : 14500/1000 ≤ Q.E) (hv : Q.V = Dual.V)
    (E : ℚ) (pick : Ideal R → Dual.Family) (weights : Ideal R → ℚ)
    (U : Finset (Ideal R)) (hU : U ⊆ sponsors N C i Δ cut)
    (nn : ∀ P ∈ U, 0 ≤ weights P)
    (cost : ∀ P ∈ U, 303/10000 * weights P ≤ (registerRow N C i E Δ cut pick P).N) :
    firstProjection.lens.PoolRebates Q U id weights ∨
      value 44600000000 ≤ (∑ P ∈ U, weights P) ∨ ∀ P ∈ U, PoolCap P (weights P) := by
  by_cases large : value 44600000000 ≤ ∑ P ∈ U, weights P
  · exact .inr (.inl large)
  by_cases small : ∀ P ∈ U, PoolCap P (weights P)
  · exact .inr (.inr small)
  push Not at small
  obtain ⟨P,hP,hp⟩ := small
  left
  intro F hf hm hb hlo hq hc I hI hi
  by_cases h₂ : degreeOf 2 F = 0
  · right
    have hnot : P ∉ I := by
      intro hit
      apply hp
      right
      refine ⟨F,(hi P hit).1,h₂,hf.ne_zero,?_⟩
      have hh := (div_lt_iff₀ Q.degree).mp (hq.trans_le hg)
      rw [hy] at hh
      linarith only [hh]
    have size : weights P + (∑ J ∈ I, weights J) ≤ ∑ J ∈ U, weights J := by
      rw [← sum_insert hnot]
      exact sum_le_sum_of_subset_of_nonneg (insert_subset hP hI) (fun k hk _ => nn k hk)
    have hsmall : (∑ J ∈ U, weights J) < 446 := by
      exact (lt_of_not_ge large).trans_eq (by norm_num [value,rat])
    have hx : 35 < weights P := lt_of_not_ge (fun h => hp (.inl h))
    refine (mul_le_mul_of_nonneg_left hg (sum_nonneg fun J hJ => nn J (hI hJ))).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_right (sum_nonneg nn) ((one_le_div Q.degree).mpr hlo))
    linarith only [hx,hsmall,size]
  exact Or.inl (q.linear_rebate_pool p hu hy hg he hv E pick weights U hU cost
    F hf hm hb h₂ hlo hq hc I hI hi)
end Iris71.Certificate.Corridor.Section
end
