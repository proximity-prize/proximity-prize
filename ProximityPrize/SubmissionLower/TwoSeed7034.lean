import ProximityPrize.SubmissionLower.Box7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.FloorBeforeFrob (hasseZ4 coeff_hasseZ4 hasseZ4_zero σB σB_jetPoint_fixed)
open Koala7000.Cascade26A (prime_not_dvd_hasse pow_dvd_of_forall_hasseZ4_dvd exactClass4)
open Koala7000.StaticDiff (pderivX support_pderivX_subset dX dX_eval dX_C dX_algebraMap dX_pow dX_zero)
open scoped Pointwise

open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt
  otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add
  hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2 physical2
  evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triLayerCount triCount
  triDegreeSum triIndexSum triDegSqSum triRank LocalJet)
open Koala7000.Plucker (jetMon3 triSupportFinset mem_triSupportFinset card_triSupportFinset
  sum_deg_triSupportFinset sum_idx_triSupportFinset sum_degSq_triSupportFinset sourceCoeff2
  forward2Gen sourceHasse2Gen coeff_sourceHasse2Gen SingleSeedSlice SimplePoleKer
  singleLift TriWeightedAmbient triWeightedEligible)
open Koala7000.Anchor25Q (localVal t_pow_dvd_forward2Gen_iff IsPrimitiveX IsOnePole toPoly4 ofPoly4
  isOnePole_ofPoly4 toPoly4_ofPoly4 ofPoly4_toPoly4 gauss_lemma_onePole)
open scoped Polynomial

abbrev FourX := MvPolynomial (Fin 4) (Polynomial L)
abbrev Idx4 := Fin 4 →₀ ℕ
abbrev Idx3 := Fin 3 →₀ ℕ
abbrev Idx2 := Fin 2 →₀ ℕ
def twoSeed : SeedPoly →+* FourX :=
  eval₂Hom (MvPolynomial.C.comp Polynomial.C) ![MvPolynomial.X 3,MvPolynomial.X 0]

def pre : Source2 →+* FourX :=
  eval₂Hom (Polynomial.eval₂RingHom twoSeed (MvPolynomial.C Polynomial.X))
    ![MvPolynomial.X 1,MvPolynomial.X 2,0]

def thaw : FourX →+* Source2 :=
  eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom MvPolynomial.C))
    ![MvPolynomial.C (Polynomial.C (MvPolynomial.X 1)),MvPolynomial.X 0,MvPolynomial.X 1,
      MvPolynomial.C (Polynomial.C (MvPolynomial.X 0))]

def toBase : Source2 →+* Poly4 :=
  (MvPolynomial.map (algebraMap (Polynomial L) BaseField)).comp pre

def Flat (P : Source2) := ∀ e ∈ P.support, e 2 = 0

lemma Flat.zero : Flat 0 := by intro e he;simp at he

lemma Flat.mul {P Q : Source2} (hp : Flat P) (hq : Flat Q) : Flat (P*Q) := by
  intro e he
  obtain ⟨p,hp',q,hq',rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  simp [hp p hp', hq q hq']

lemma Flat.rect {D j A B : ℕ} {P : Source2} (h : P ∈ TriRectAmbient D j j 0 A B) : Flat P := by
  intro e he
  by_contra hne
  apply mem_support_iff.mp he
  apply Polynomial.ext; intro i; apply MvPolynomial.ext;intro u
  change coeffAt2 P e i u = 0
  exact h e i u (fun hh => hne (Nat.eq_zero_of_le_zero hh.1.2.2.1))

lemma Flat.add {P Q : Source2} (hp : Flat P) (hq : Flat Q) : Flat (P+Q) := by
  intro e he
  exact (mem_union.mp (support_add he)).elim (hp e) (hq e)

lemma Flat.C (c : Polynomial SeedPoly) : Flat (MvPolynomial.C c) := by
  intro e he
  have h : e = 0 := mem_singleton.mp (support_C_subset he)
  rw [h]; rfl

lemma flat_thaw (Q : FourX) : Flat (thaw Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp only [thaw,eval₂Hom_C,RingHom.comp_apply];apply Flat.C
  | add a b ha hb => rw [map_add];exact ha.add hb
  | mul_X p i hp =>
    rw [map_mul]
    apply hp.mul
    have hv (j : Fin 3) (hj : (2 : Fin 3) ≠ j) : Flat (MvPolynomial.X j) := by
      intro e he
      rw [support_X,mem_singleton] at he
      rw [he,Finsupp.single_eq_of_ne hj]
    fin_cases i <;> simp [thaw] <;> first | exact hv _ (by decide) | exact Flat.C _

lemma pre_thaw (Q : FourX) : pre (thaw Q) = Q := by
  have hhom : pre.comp thaw = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro f
      simp only [RingHom.comp_apply, RingHom.id_apply, thaw, MvPolynomial.eval₂Hom_C,
        Polynomial.coe_mapRingHom, pre]
      induction f using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
      | monomial k c =>
        rw [Polynomial.map_monomial, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
        simp only [twoSeed, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, ← map_pow, ← map_mul]
        congr 1; rw [Polynomial.C_mul_X_pow_eq_monomial]
    · intro j
      fin_cases j <;> simp [thaw,pre,twoSeed]
  exact RingHom.congr_fun hhom Q

lemma thaw_pre_seed (c : SeedPoly) :
    thaw (twoSeed c) = MvPolynomial.C (Polynomial.C c) := by
  induction c using MvPolynomial.induction_on with
  | C r => simp [twoSeed,thaw]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X p i hp =>
    simp only [map_mul,hp]
    fin_cases i <;> simp [twoSeed,thaw]

lemma thaw_pre_C (c : Polynomial SeedPoly) :
    thaw (pre (MvPolynomial.C c)) = MvPolynomial.C c := by
  induction c using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add,ha,hb]
  | monomial k c =>
    rw [pre,eval₂Hom_C,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,map_mul,
      thaw_pre_seed,map_pow]
    simp [thaw,← Polynomial.C_mul_X_pow_eq_monomial]

lemma thaw_pre {P : Source2} (h : Flat P) : thaw (pre P) = P := by
  conv_lhs => rw [P.as_sum,map_sum,map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro j;simp),Fin.prod_univ_three,
    h e he,pow_zero,mul_one,map_mul,map_mul,thaw_pre_C]
  simp [thaw,pre]

lemma toBase_ne {P : Source2} (hp : Flat P) (hn : P ≠ 0) : toBase P ≠ 0 := by
  intro h0
  have hpre : pre P = 0 := by
    apply MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial L) BaseField)
    rw [map_zero]
    exact h0
  exact hn (by rw [← thaw_pre hp,hpre,map_zero])

def vars (m : Idx4) : Idx3 := Finsupp.equivFunOnFinite.symm ![m 1,m 2,0]
def seeds (m : Idx4) : Idx2 := Finsupp.equivFunOnFinite.symm ![m 3,m 0]
def combine (e : Idx3) (u : Idx2) : Idx4 := Finsupp.equivFunOnFinite.symm ![u 1,e 0,e 1,u 0]

lemma thaw_monomial (m : Idx4) (c : Polynomial L) :
    thaw (monomial m c) =
      monomial (vars m) ((c.map MvPolynomial.C) * Polynomial.C (monomial (seeds m) 1)) := by
  rw [monomial_eq,monomial_eq,monomial_eq,
    Finsupp.prod_fintype _ _ (by intro j;simp),Fin.prod_univ_four,
    Finsupp.prod_fintype _ _ (by intro j;simp),Fin.prod_univ_two,
    Finsupp.prod_fintype _ _ (by intro j;simp),Fin.prod_univ_three]
  simp [thaw,vars,seeds]
  ring

lemma combine_vars (m : Idx4) : combine (vars m) (seeds m) = m := by
  ext i; fin_cases i <;> rfl

lemma coeff_thaw (Q : FourX) (m : Idx4) (a : ℕ) :
    coeffAt2 (thaw Q) (vars m) a (seeds m) = ((Q.coeff m).coeff a) := by
  conv_lhs => rw [Q.as_sum,map_sum]
  simp only [coeffAt2,coeff_sum,Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single m]
  · rw [thaw_monomial,coeff_monomial,ite_eq_left rfl,Polynomial.coeff_mul_C,Polynomial.coeff_map,
      MvPolynomial.C_mul_monomial,mul_one,coeff_monomial,ite_eq_left rfl]
  · intro d _ hne
    rw [thaw_monomial,coeff_monomial]
    split
    next he =>
      rw [Polynomial.coeff_mul_C,Polynomial.coeff_map,MvPolynomial.C_mul_monomial,mul_one,coeff_monomial]
      split
      next hu => exact (hne (by rw [← combine_vars d,he,hu,combine_vars])).elim
      next => rfl
    next => simp
  · intro hm
    simp [notMem_support_iff.mp hm]

lemma coeff_pre {P : Source2} (h : Flat P) (m : Idx4) (a : ℕ) :
    ((pre P).coeff m).coeff a = coeffAt2 P (vars m) a (seeds m) := by
  rw [← coeff_thaw,thaw_pre h]

end
end Koala7034
