import ProximityPrize.SubmissionLower.LiftCut7049

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringLiftBill7049 : CommRing Poly5 := inferInstance

open K1 (K)
open Koala7014.CascadePair (mixedDeg4_surf_indep sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2
  minimalPrime_surfCut_dim1)
open Koala7014.CascadePair.Surface (md md_add md_scale md_mono md_strip swap nn)
open Koala7000.StaticDiff (vertical_prime_count one_le_mixedDeg4_J0J0_of_vertical_surf
  algY_equation one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
variable {S : Ideal Poly4} {A B C : Class4} {D : ℕ}

open Koala7000.FloorBeforeFrob (exists_not_mem_finset_proper_subspace isolatedCurve22J_of_minimalPrime)
open Koala7000.Bezout3Cap (one_le_lengthAt4)
open K1_14 (L)
open Koala7034 (plane_cost coordinate_free selZ_inj selY_inj)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1 IsolatedJet22JSpec7014)
open Koala7024.Contact (minimal_triple)

/-- These conditions involve only spatial degrees. For isolation one may
    replace the last equation by a combination of earlier auxiliaries. -/
structure FitsCurve (x y z : Cap4) (l : Cap4) : Prop where
  lx : Chamber4 x
  ly : Chamber4 y
  lz : Chamber4 z
  ch : Chamber4 l
  pos : 1 ≤ l.1
  hd : l.1 ≤ 280
  hr : l.2.1 ≤ 66
  s0 : x.1 + y.1 + z.1 ≤ l.1 + 3
  s1 : x.2.1 + y.2.1 + z.2.1 ≤ l.2.1 + 2
  s2 : x.2.2.1 + y.2.2.1 + z.2.2.1 ≤ l.2.2.1 + 1
  s3 : x.2.2.2 + y.2.2.2 + z.2.2.2 ≤ l.2.2.2 + 3

lemma cut_count {u del} (M : P1.ModelAt 35289 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178963 M Γ) (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 4143)
    {p q g : Poly4} (hp : Irreducible p) (hn : ¬p ∣ q)
    (hminS : (Ideal.span {p,q}).IsMinimalPrime S) (hgP : g ∉ S)
    {x y z : Class4} {l : Cap4} (hpx : HasCap4 p x) (hqy : HasCap4 q y) (hgz : HasCap4 g z)
    (hc : FitsCurve x.1 y.1 z.1 l)
    (hU : md S z UClass4 < (p7000 : ℚ))
    {Δ : Finset K} (hs : Δ ⊆ Γ)
    (hon : ∀ γ ∈ Δ, S ≤ pointKer4 (jetPoint M F γ))
    (hv : ∀ γ ∈ Δ, g ∈ pointKer4 (jetPoint M F γ))
    (havoid : ∀ γ ∈ Δ, ∀ R, (Ideal.span {p,q}).IsMinimalPrime R →
      R ≤ pointKer4 (jetPoint M F γ) → ∃ t : Poly4, HasCap4 t (z.1,p7000*p7000) ∧
        t ∈ S ⊔ Ideal.span {g} ∧ t ∉ R) :
    10 * (Δ.card : ℚ) ≤ md S z (money l) := by
  obtain ⟨hx,hy,hz,hch,hpos,hd,hr,h0,h1,h2,h3⟩ := hc
  have hP := hminS.isPrime
  obtain ⟨hdim,hndim⟩ := minimalPrime_pair_dim2 hp hn hminS
  let J := S ⊔ Ideal.span {g}
  let Q (γ : K) := jetPoint M F γ
  let pts (C : Ideal Poly4) := Δ.filter fun γ => C ≤ pointKer4 (Q γ)
  let T := J.minimalPrimesFinset.filter fun C => (pts C).Nonempty
  have hmin : ∀ C ∈ T, J.IsMinimalPrime C := fun C hC =>
    Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
  have hall : Δ ⊆ T.biUnion pts := by
    intro γ hγ
    have he : J ≤ pointKer4 (Q γ) :=
      sup_le (hon γ hγ) ((Ideal.span_singleton_le_iff_mem _).mpr (hv γ hγ))
    have : (pointKer4 (Q γ)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨C, hm, hle⟩ := Ideal.exists_minimalPrimes_le he
    have hγC : γ ∈ pts C := Finset.mem_filter.mpr ⟨hγ,hle⟩
    exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hm,γ,hγC⟩,hγC⟩
  let k := 131071 + M.overhead.toNat
  have heps : 1000 * lamMode1 178963 k l < 129 * p7000 :=
    (plane_cost hch.2.1 hd hr (show k ≤ 135214 by unfold k;omega)).1
  have hk : Kcost1 178963 k l ≤ 89000 :=
    (plane_cost hch.2.1 hd hr (show k ≤ 135214 by unfold k;omega)).2
  have hone : ∀ C ∈ T, 10 * ((pts C).card : ℚ) ≤ curveDeg4 C (money l) := by
    intro C hC
    have hc := hmin C hC
    obtain ⟨hc1,hc0⟩ := minimalPrime_surfCut_dim1 hP hdim hndim hgP hc
    rw [money_curve hch hc1]
    have hnonneg (v : Class4) : 0 ≤ curveDeg4 C v :=
      mixedDeg4_nonneg _ C {0} (by simpa using hc1)
    have hJ := hnonneg J0Class4
    have hV := hnonneg UClass4
    have hL := hnonneg (l,0)
    by_cases hsingle : (pts C).card ≤ 1
    · have hb : ((pts C).card : ℚ) ≤ 1 := by exact_mod_cast hsingle
      obtain ⟨γ,hγ⟩ := (Finset.mem_filter.mp hC).2
      have ha : C ≤ pointKer4 (Q γ) := (Finset.mem_filter.mp hγ).2
      by_cases hx3 : MvPolynomial.X 3 - MvPolynomial.C (Q γ 3) ∈ C
      · linarith [one_le_curveDeg4_J0_of_vertical hc.isPrime hc1 hc0 ha hx3]
      · linarith [one_le_curveDeg4_U_of_domZ hc.isPrime hc1 ha hx3]
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (lt_of_not_ge hsingle)
    have hxa : C ≤ pointKer4 (Q a) := (Finset.mem_filter.mp ha).2
    have hxb : C ≤ pointKer4 (Q b) := (Finset.mem_filter.mp hb).2
    have hsub : pts C ⊆ Γ := (Finset.filter_subset _ _).trans hs
    have hz0 := coordinate_free hc.isPrime hxa hxb
      (show Q a 3 ≠ Q b 3 from fun h => hab (selZ_inj M F h))
    have hy0 := coordinate_free hc.isPrime hxa hxb
      (show Q a 0 ≠ Q b 0 from fun h => hab (selY_inj M F (hsub ha) (hsub hb) h))
    have hdeg : curveDeg4 C UClass4 < (p7000 : ℚ) := by

      have h := cut_div hP hdim hndim hz hgz hgP {C}
        (fun t ht => (Finset.mem_singleton.mp ht).symm ▸ hc) UClass4 chamber4_U
      rw [Finset.sum_singleton] at h
      exact h.trans_lt hU
    let B := (Ideal.span {p,q}).minimalPrimesFinset.filter fun R => R ≤ C
    have ht (R) (hr : R ∈ B) := havoid a (Finset.mem_filter.mp ha).1 R
      (Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hr).1)
      ((Finset.mem_filter.mp hr).2.trans hxa)
    obtain ⟨t,htc,htj,hex⟩ := combine B ht
    have hpq : Ideal.span {p,q} ≤ C := hminS.le.trans (le_sup_left.trans hc.le)
    have htr := minimal_triple hp hn hc.isPrime hc0
      (hpq (Ideal.subset_span (by simp))) (hpq (Ideal.subset_span (by simp))) (hc.le htj)
      (fun R hR hle => hex R (Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hR,hle⟩))
    have hi := isolatedCurve22J_of_minimalPrime (s2 := (z.1,p7000*p7000)) hch hpos heps hc.isPrime hc1 hz0 hy0 hdeg
      hx hy hz
      h0 h1 h2 h3 hpx hqy htc htr
    have hi' := Koala7014.IsolatedJet22J.selected_jet_7034 true M F hlo hhi l C (Or.inl rfl) hi
      (pts C) hsub (fun γ hγ f hf => by
        have h0 : C ≤ pointKer4 (Q γ) := (Finset.mem_filter.mp hγ).2
        exact RingHom.mem_ker.mp (h0 hf))
    rw [deg4Cap_eq_curveDeg4 hc1 hch] at hi'
    push_cast at hi'
    have hkk : (Kcost1 178963 k l : ℚ) ≤ 89000 := by exact_mod_cast hk
    have hll := mul_le_mul_of_nonneg_right hkk hL
    unfold k at hll
    linarith
  have hb : (Δ.card : ℚ) ≤ ∑ C ∈ T, ((pts C).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hall).trans (Finset.card_biUnion_le)
  have ht := Finset.sum_le_sum hone

  rw [←Finset.mul_sum] at ht
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℚ) ≤ 10)).trans
    (ht.trans (cut_div hP hdim hndim hz hgz hgP T hmin (money l) (money_ch hch)))

end
end Koala7049.Lift
