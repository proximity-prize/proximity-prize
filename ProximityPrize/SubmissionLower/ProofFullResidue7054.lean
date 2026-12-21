import ProximityPrize.SubmissionLower.ProofFullDeriv7054

set_option autoImplicit false
set_option Elab.async false

section FullResidue7054

set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}

open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)

lemma coeff_dvd (F : Polynomial (Polynomial L)) {q : Polynomial L} (hq : q ≠ 0)
    (h : ∀ c : L, q ∣ F.eval (Polynomial.C c)) (j : ℕ) : q ∣ F.coeff j := by
  by_cases h0 : F.coeff j = 0
  · rw [h0];exact dvd_zero _
  rw [IsAlgClosed.dvd_iff_roots_le_roots hq h0,Multiset.le_iff_count]
  intro x
  rw [Polynomial.count_roots,Polynomial.count_roots,Polynomial.le_rootMultiplicity_iff h0]
  exact coeff_contact F x _ (fun c => (Polynomial.pow_rootMultiplicity_dvd q x).trans (h c)) j

abbrev specialize (P : Source2) (z : K) : Row 3 :=
  MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z)) P

lemma atJet_eq (P : Source2) (z : K) (T : Polynomial L) :
    atJet (specialize P z) T = atL P z T := by
  change MvPolynomial.eval (jet T) (MvPolynomial.map _ P) = _
  rw [MvPolynomial.eval_map]
  have jets : jet T (n:=3) = ![T,T.derivative,hasse2 T] := by
    funext i
    fin_cases i <;> simp [jet,hasse2,Polynomial.hasseDeriv_one]
  rw [jets]
  rfl

lemma spread (k : ℕ) (hk : 2 ≤ k) (e : Fin 3 →₀ ℕ) :
    (∑ i ∈ e.support, (k-i.val)*e i) + jetOrder2 e = grade2 e * k := by
  change e.sum (fun i a => (k-i.val)*a) + _ = _
  rw [Finsupp.sum_fintype _ _ (by intro i; simp),Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,jetOrder2,grade2]
  have h1 := Nat.sub_add_cancel (show 1 ≤ k by omega)
  have h2 := Nat.sub_add_cancel hk
  nlinarith [congrArg (fun x => x * e 1) h1,congrArg (fun x => x * e 2) h2]


end
end Koala7054.Contact

end FullResidue7054

section FullBound7054

set_option maxHeartbeats 530000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}

open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)

variable {D w t u A₀ A₁ k W m τ : ℕ} {P : Source2}

lemma degree_row (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (z : K) (e : Fin 3 →₀ ℕ) (he : e ∈ (specialize P z).support) :
    ((specialize P z).coeff e).natDegree + ∑ i ∈ e.support, (k-i.val)*e i ≤ W-1 := by
  rw [MvPolynomial.mem_support_iff,specialize,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom] at he
  rw [specialize,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom]
  set d0 := ((P.coeff e).map (evalSeedAt z)).natDegree
  have hnz : ((P.coeff e).map (evalSeedAt z)).coeff d0 ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr he
  rw [Polynomial.coeff_map] at hnz
  have hne : (P.coeff e).coeff d0 ≠ 0 := fun h => hnz (by rw [h, map_zero])
  have hmem_s : ((P.coeff e).coeff d0).support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨s, hs⟩ := hmem_s
  have hel : triWeightedEligible D w t u A₀ A₁ k W e d0 s := by
    by_contra hnot; exact MvPolynomial.mem_support_iff.mp hs (hP e d0 s hnot)

  have hb := hel.2.2
  have hs := spread k hk e
  omega

lemma loss_degree (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (z : K) {T U : Polynomial L} (hT : T.natDegree ≤ k)
    (hU : U.natDegree ≤ k + τ) (j : ℕ) :
    ((line (specialize P z) T U).coeff j).natDegree < W + τ*j := by
  have hq := line_degree hk _ T U (W-1) (degree_row hP hk z) hT hU j
  omega

lemma mixed_amb (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (a b : ℕ) :
    mixed a b P ∈ TriWeightedAmbient D w t u A₀ A₁ k W := by
  have each (i : Fin 2) (m : ℕ) (Q : Source2)
      (hq : Q ∈ TriWeightedAmbient D w t u A₀ A₁ k W) :
      (src i)^[m] Q ∈ TriWeightedAmbient D w t u A₀ A₁ k W := by
    induction m with
    | zero => exact hq
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← hasse_seed]
      exact sourceHasse2_mem_triWeightedAmbient _ _ ih
  exact each 1 b _ (each 0 a _ hP)

lemma mixed_phys {word : I → L} (hP : P ∈ physical2 word m) (a b : ℕ) :
    mixed a b P ∈ physical2 word m := by
  have each (i : Fin 2) (r : ℕ) (Q : Source2) (hq : Q ∈ physical2 word m) :
      (src i)^[r] Q ∈ physical2 word m := by
    induction r with
    | zero => exact hq
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← hasse_seed]
      exact mem_physical2_sourceHasse2 _ _ _ _ ih
  exact each 1 b _ (each 0 a _ hP)


end
end Koala7054.Contact

end FullBound7054

section FullAlong7054

set_option maxHeartbeats 650000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}

open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)

variable {D w t u A₀ A₁ k W m τ : ℕ} {P : Source2}

open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable {word : I → L} {S T : ℕ} {z : K} {f : Polynomial K}

theorem along (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical2 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly f).eval (nodeL j) = word j)
    {H B : Polynomial L} (hH : H ≠ 0) (hB : B ≠ 0) (hnode : ∀ j, B.eval (nodeL j) ≠ 0)
    (hPole : ∀ F, H ∣ F - liftPoly f → B ∣ atL P z F)
    (hsize : T + H.natDegree + 2 ≤ k + τ)
    (hcost : W + τ*m ≤ S*T + B.natDegree) :
    OrderAt (specialize P z) (liftPoly f) (m+1) := by
  obtain ⟨A,hsub,hcardA⟩ := Finset.exists_subset_card_eq hcard
  let R := locator nodeL A
  have hR : R ≠ 0 := (locator_monic nodeL A).ne_zero
  apply order_of_locator_lines _ _ (R*H) (mul_ne_zero hR hH)
  intro V hV j hj
  let U := R * H * V
  let F := line (specialize P z) (liftPoly f) U
  have hU : U.natDegree ≤ k+τ := by
    have hlen : R.natDegree = T := (locator_natDegree _ _).trans hcardA
    exact Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_mul hR hH,hlen]
      omega)
  have hA (i : I) (hi : i ∈ A) :
      (Polynomial.X - Polynomial.C (nodeL i)) ^ S ∣ F.coeff j := by
    apply coeff_contact F _ _
    intro c
    rw [show F = _ from rfl,eval_line,atJet_eq]
    apply contact_lift hp
    have hzero : R.eval (nodeL i) = 0 := locator_eval_zero nodeL A i hi
    simp only [Polynomial.eval_add,Polynomial.eval_smul,U,Polynomial.eval_mul,hzero,zero_mul,
      smul_zero,add_zero]
    exact hhits i (hsub hi)
  have hpole : B ∣ F.coeff j := by
    apply coeff_dvd F hB
    intro c
    rw [show F = _ from rfl,eval_line,atJet_eq]
    apply hPole
    rw [add_sub_cancel_left,Algebra.smul_def]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  change F.coeff j = 0
  by_contra hne
  have hjm : j ≤ m := Nat.le_of_lt_succ hj
  have hlt : (F.coeff j).natDegree < S*T + B.natDegree :=
    (loss_degree hP hk hW z hdeg hU j).trans_le
      ((Nat.add_le_add_left (Nat.mul_le_mul_left τ hjm) W).trans hcost)
  obtain ⟨q,hq⟩ := hpole
  have hnq : q ≠ 0 := fun e => hne (by rw [hq,e,mul_zero])
  rw [hq,Polynomial.natDegree_mul hB hnq] at hlt
  have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  apply hnq
  apply K1_11.eq_zero_of_many_contacts A nodeL hinj S
  · intro i hi
    have cop : IsCoprime (Polynomial.X - Polynomial.C (nodeL i)) B :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
        rw [Polynomial.dvd_iff_isRoot];exact hnode i)
    exact cop.pow_left.dvd_of_dvd_mul_left (hq ▸ hA i hi)
  · rw [hcardA];omega


end
end Koala7054.Contact

end FullAlong7054
