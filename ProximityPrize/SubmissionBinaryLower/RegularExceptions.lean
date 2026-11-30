import ProximityPrize.SubmissionBinaryLower.FibreSlice
import ProximityPrize.SubmissionBinaryLower.QuarticProfile
import ProximityPrize.SubmissionBinaryLower.P64Incidence
set_option Elab.async false

-- merged module OrderTwoFibres
section Merged_OrderTwoFibres
set_option Elab.async false

/-! At a site of order two the translated slope coefficient is a single
quartic monomial. If it vanishes, w³ times a nonzero degree-two factor
describes the entire spatial fibre. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402OrderTwoFibres
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402FibreSlice B6402PrimarySystem B6402MixedDegree B6402LocalInput B6402ExceptionalQuartic
open B6402ExceptionalSystem B6402ExceptionalSupport P64LineOrder
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {K : Type*} [Field K] [CharP K 2]
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing

theorem lower_slices {w WF : ℕ} (hw : 0<w) (x : K) (y : K[X])
    (fc : KerDIdx w WF 1 → K[X]) (F : ContactPoly (Polynomial K))
    (he : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (hord : twOrdGE (localized x y fc) 2) :
    ∀ j<3,(ordinateHom x y (F.coeff 0)).coeff j=0 ∧ (ordinateHom x y (F.coeff 1)).coeff j=0 := by
  have h := biOrdGE_sf0_sf1_of_twOrdGE (k:=2) hw x y fc hord
  intro j hj
  rw [he,ordinate_coeff,ordinate_coeff]
  exact ⟨h.1 0 j (by omega),h.2 0 j (by omega)⟩

theorem form {w WF : ℕ} (hw : 0<w) (x : K) (y : K[X]) (fc : KerDIdx w WF 1 → K[X])
    (F : ContactPoly (Polynomial K)) (he : F=∑ e,cC (fc e)*kerDBasisPoly e.1)
    (hord : twOrdGE (localized x y fc) 2) (slope : F.natDegree=1) (dF : contactDeriv F=0)
    (hd4 : (F.coeff 1).natDegree≤4) :
    let p := ordinateHom x y (F.coeff 1)
    p=monomial 4 (p.coeff 4) := by
  intro p
  have hf2 : F.coeff 2=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have dz : dXBi (0 : BiPoly (Polynomial K))=0 := by apply Polynomial.ext; intro j; simp [coeff_dXBi]
  have hf1 : (F.coeff 1).derivative=0 := by
    have h := congrArg (fun g : ContactPoly (Polynomial K) => g.coeff 2) dF
    simpa [coeff_contactDeriv,hf2,dz] using h
  have dp : p.derivative=0 := by
    change (taylor y ((F.coeff 1).map (evalRingHom (C x)))).derivative=0
    rw [←taylor_derivative,derivative_map,hf1,Polynomial.map_zero,map_zero]
  have h3 : p.coeff 3=0 := by
    have hz := congrArg (fun h : Polynomial (Polynomial K) => h.coeff 2) dp
    have three : (3 : Polynomial K)=1 := by
      have two : (2 : Polynomial K)=0 := CharTwo.two_eq_zero
      calc (3:Polynomial K)=2+1 := by norm_num
           _ = _ := by rw [two,zero_add]
    have hcoef : p.coeff 3*((2:Polynomial K)+1)=0 := by simpa only [coeff_derivative,Nat.cast_ofNat,coeff_zero] using hz
    rwa [CharTwo.two_eq_zero,zero_add,mul_one] at hcoef
  have hdeg : p.natDegree≤4 := by
    change (taylor y ((F.coeff 1).map (evalRingHom (C x)))).natDegree≤4
    rw [natDegree_taylor]; exact natDegree_map_le.trans hd4
  apply Polynomial.ext; intro j
  rw [coeff_monomial,Finsupp.single_apply]
  by_cases hj : 4=j
  · subst j; simp
  · rw [if_neg hj]
    by_cases big : 4<j
    · exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt big)
    by_cases low : j<3
    · exact (lower_slices hw x y fc F he hord j low).2
    · have e : j=3 := by omega
      exact e ▸ h3

theorem bad_site {w WF q H : ℕ} (hw : 0<w) (x : K) (y : K[X]) (hy : y.natDegree≤q)
    (fc : KerDIdx w WF 1 → K[X]) (F : ContactPoly (Polynomial K))
    (he : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (hirr : Irreducible F) (hs : F.natDegree=1)
    (height : mixed q F≤H) (ordeg : ∀ j,(F.coeff j).natDegree≤5)
    (hord : twOrdGE (localized x y fc) 2) (bad : evalXAt (F.coeff 1) x=0) :
    let p := (localized x y fc).coeff 0
    p=(Polynomial.X : Fibre K)^3*tail p ∧ tail p≠0 ∧ Bounds (tail p) 0 2 H := by
  intro p
  have h0 : ordinateHom x y (F.coeff 1)=0 := by
    change taylor y (evalXAt (F.coeff 1) x)=0
    rw [bad,map_zero]
  have ep : p=(ordinateHom x y (F.coeff 0)).map C := by
    change (localized x y fc).coeff 0=_
    rw [localized_slice,←he,linear_slice _ _ F hs.le,h0,Polynomial.map_zero,zero_mul,add_zero]
  have hn : p≠0 := by
    rw [ep]; exact (Polynomial.map_ne_zero_iff C_injective).mpr (nonzero_slice x y F hirr hs bad)
  have st := factor_series hw x y hy fc F he height ordeg 0
  have hsl : P64Found.WtLE 1 0 0 0 p := by
    intro a b l hh
    by_cases ha : a=0
    · simp [ha]
    · exfalso; apply hh
      rw [ep]; simp [P64Found.c3,coeff_map,coeff_C,ha]
  apply B6402ExceptionalQuartic.factor p H hn ⟨hsl,st.ordinate,st.seed⟩
  intro j hj
  have hz := (lower_slices hw x y fc F he hord j hj).1
  rw [ep,coeff_map,hz,map_zero]

end ProximityPrize.SubmissionBinaryLower.B6402OrderTwoFibres

end Merged_OrderTwoFibres

-- merged module RegularWitness
section Merged_RegularWitness
set_option Elab.async false

/-! At a regular quartic site, discard only zeros of its original seed
coefficient. Every retained witness that misses the site receives 2b roots. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402RegularWitness
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402MixedDegree
open B6402FibreSlice B6402MissedFibres B6402PrimarySystem P64LineOrder
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [CharP K 2]

noncomputable def quartic (F : ContactPoly (Polynomial K)) (x : K) := ((F.coeff 1).coeff 4).eval (C x)

theorem top (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (h : (F.coeff 1).natDegree≤4) :
    (ordinateHom x y (F.coeff 1)).coeff 4=quartic F x := by
  let p := evalXAt (F.coeff 1) x
  have hdeg : p.natDegree≤4 := natDegree_map_le.trans h
  have he : p.coeff 4=quartic F x := by simp [p,evalXAt,quartic,coeff_map]
  rw [←he]; change (taylor y p).coeff 4=p.coeff 4
  by_cases heq : p.natDegree=4
  · rw [←heq,coeff_taylor_natDegree,coeff_natDegree]
  · have h' : (taylor y p).natDegree<4 := by rw [natDegree_taylor]; omega
    rw [coeff_eq_zero_of_natDegree_lt h',coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<4)]

theorem quartic_degree {q H : ℕ} (F : ContactPoly (Polynomial K)) (x : K) (hf : mixed q F≤H) :
    (quartic F x).natDegree≤H := by
  unfold quartic
  apply P64Resultant.natDegree_eval_C_le_of_coeff ((F.coeff 1).coeff 4) x H
  intro a; by_cases hz : ((F.coeff 1).coeff 4).coeff a=0
  · simp [hz]
  · have hi := (mixed_le_iff _ _ _).mp hf 1 4 a hz; omega

theorem unit_at_miss_of_monomial (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (z : K) (P : K[X])
    (r : ℕ) (c : K[X])
    (quart : ordinateHom x y (F.coeff 1)=monomial r c)
    (retained : c.eval z≠0) (miss : P.eval x≠y.eval z) :
    IsCoprime (Polynomial.X-C x) (((evalZContact F z).coeff 1).eval P) := by
  apply (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  intro hv
  have hz := dvd_iff_isRoot.mp hv
  have ec : (evalZContact F z).coeff 1=BCHKSSubstitutionVanish.specializeZ (F.coeff 1) z := by
    unfold evalZContact BCHKSSubstitutionVanish.specializeZ; rw [coeff_map]; rfl
  rw [IsRoot.def,ec] at hz
  change (BCHKSSubstitutionVanish.triEval (F.coeff 1) z P).eval x=0 at hz
  have siteZero := (P64Resultant.eval_triEval_eq_biEval_triSpecializeX (F.coeff 1) P x z).symm.trans hz
  let a := P.eval x-y.eval z
  have ha : a≠0 := sub_ne_zero.mpr miss
  have hs := congrArg (fun p : Polynomial (Polynomial K) => (p.map (evalRingHom z)).eval a) quart
  have he : ((ordinateHom x y (F.coeff 1)).map (evalRingHom z)).eval a=
      P64Resultant.biEval (P64Resultant.triSpecializeX (F.coeff 1) x) (P.eval x) z := by
    change (((evalXAt (F.coeff 1) x).comp (Polynomial.X+C y)).map (evalRingHom z)).eval a=_
    rw [Polynomial.map_comp]; simp [eval_comp,a,P64Resultant.biEval,P64Resultant.triSpecializeX,evalXAt]
  change ((ordinateHom x y (F.coeff 1)).map (evalRingHom z)).eval a= _ at hs
  rw [he,siteZero] at hs
  have neq : c.eval z*a^r ≠0 := mul_ne_zero retained (pow_ne_zero _ ha)
  apply neq
  simpa [Polynomial.map_monomial,eval_monomial] using hs.symm

theorem unit_at_miss (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (z : K) (P : K[X])
    (quart : ordinateHom x y (F.coeff 1)=monomial 4 (quartic F x))
    (retained : (quartic F x).eval z≠0) (miss : P.eval x≠y.eval z) :
    IsCoprime (Polynomial.X-C x) (((evalZContact F z).coeff 1).eval P) :=
  unit_at_miss_of_monomial F x y z P 4 (quartic F x) quart retained miss

theorem regular_miss (F G : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (z : K) (P : K[X]) (s b : ℕ)
    (hF : F.natDegree≤1) (hG : G.natDegree≤s) (onF : evalContact (evalZContact F z) P=0)
    (quart : ordinateHom x y (F.coeff 1)=monomial 4 (quartic F x))
    (retained : (quartic F x).eval z≠0) (miss : P.eval x≠y.eval z)
    (hd : C ((Polynomial.X : (Polynomial K)[X])-C (C x))^(2*b) ∣ resultant F G 1 s) :
    (Polynomial.X-C x)^(2*b) ∣ evalContact (evalZContact G z) P := by
  let φ := Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
  apply missed_roots_of_resultant (evalZContact F z) (evalZContact G z) P x s b
    (natDegree_map_le.trans hF) (natDegree_map_le.trans hG) onF (unit_at_miss F x y z P quart retained miss)
  obtain ⟨p,hp⟩ := hd
  refine ⟨φ p,?_⟩
  have he := congrArg φ hp
  rw [map_mul,map_pow] at he
  have hj : φ (C ((Polynomial.X : (Polynomial K)[X])-C (C x))) = C (Polynomial.X-C x) := by simp [φ]
  rw [hj] at he
  change Polynomial.resultant (F.map φ) (G.map φ) 1 s=_
  exact (Polynomial.resultant_map_map F G 1 s φ).trans he

theorem miss_of_monomial (F G : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (z : K) (P : K[X]) (s b : ℕ)
    (hF : F.natDegree≤1) (hG : G.natDegree≤s) (onF : evalContact (evalZContact F z) P=0)
    (r : ℕ) (c : K[X])
    (quart : ordinateHom x y (F.coeff 1)=monomial r c)
    (retained : c.eval z≠0) (miss : P.eval x≠y.eval z)
    (hd : C ((Polynomial.X : (Polynomial K)[X])-C (C x))^(2*b) ∣ resultant F G 1 s) :
    (Polynomial.X-C x)^(2*b) ∣ evalContact (evalZContact G z) P := by
  let φ := Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
  apply missed_roots_of_resultant (evalZContact F z) (evalZContact G z) P x s b
    (natDegree_map_le.trans hF) (natDegree_map_le.trans hG) onF (unit_at_miss_of_monomial F x y z P r c quart retained miss)
  obtain ⟨p,hp⟩ := hd
  refine ⟨φ p,?_⟩
  have he := congrArg φ hp
  rw [map_mul,map_pow] at he
  have hj : φ (C ((Polynomial.X : (Polynomial K)[X])-C (C x))) = C (Polynomial.X-C x) := by simp [φ]
  rw [hj] at he
  change Polynomial.resultant (F.map φ) (G.map φ) 1 s=_
  exact (Polynomial.resultant_map_map F G 1 s φ).trans he

end ProximityPrize.SubmissionBinaryLower.B6402RegularWitness

end Merged_RegularWitness

-- merged module RegularExceptions
section Merged_RegularExceptions
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6402RegularExceptions
open Polynomial B6401ContactKerD B6402MixedDegree B6402RegularWitness B6402FibreSlice P64LineOrder
open scoped BigOperators
set_option autoImplicit false
variable {K : Type} {I : Type*} [Field K] [CharP K 2]

theorem nonzero_quartic (F : ContactPoly (Polynomial K)) (x : K) (y : K[X])
    (reg : evalXAt (F.coeff 1) x≠0)
    (form : ordinateHom x y (F.coeff 1)=monomial 4 (quartic F x)) :
    quartic F x≠0 := by
  intro hz
  rw [hz,monomial_zero_right] at form
  change taylor y (evalXAt (F.coeff 1) x)=0 at form
  exact reg ((taylor_eq_zero _ _).mp form)

theorem excluded (F : ContactPoly (Polynomial K)) (q H : ℕ) (height : mixed q F≤H)
    (x : I → K) (good : Finset I) (nonzero : ∀ i∈good,quartic F (x i)≠0) :
    ∃ E : Finset K,E.card≤good.card*H ∧ ∀ z∉E,∀ i∈good,(quartic F (x i)).eval z≠0 := by
  classical
  let E := good.biUnion fun i => (quartic F (x i)).roots.toFinset
  refine ⟨E,?_,?_⟩
  · calc E.card ≤ ∑ i∈good,(quartic F (x i)).roots.toFinset.card := Finset.card_biUnion_le
         _ ≤ ∑ _i∈good,H := by
             apply Finset.sum_le_sum; intro i _
             exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (quartic_degree F (x i) height))
         _ = _ := by simp
  · intro z hz i hi he
    apply hz; apply Finset.mem_biUnion.mpr
    exact ⟨i,hi,Multiset.mem_toFinset.mpr ((mem_roots (nonzero _ hi)).mpr he)⟩

end ProximityPrize.SubmissionBinaryLower.B6402RegularExceptions

end Merged_RegularExceptions
