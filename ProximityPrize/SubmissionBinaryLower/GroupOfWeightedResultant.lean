import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
import ProximityPrize.SubmissionBinaryLower.P64Charging
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.ExteriorNativeSyzygy6407
import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorRootCount6407
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixResultantScale6407
import ProximityPrize.SubmissionBinaryLower.PrefixBranch6407
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.Polynomial.Expand

-- Source unit HardAuxiliary.lean
section UnitOfHardAuxiliary
set_option Elab.async false

/-! The actual order-two profile of a slope-linear invariant factor supplies
both types of local equations. Every retained original label is handled by
the same properly intersecting auxiliary, regardless of its agreement set. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402HardAuxiliary
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402PrimarySystem B6402MixedDegree B6402RegularSystem
open B6402ExceptionalSystem B6402ExceptionalQuartic B6402InterpolationPrice B6402DimensionBudget
open B6402RegularWitness B6402FibreSlice B6402RegularLocator P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def marked (k : I → ℕ) := Finset.univ.filter fun i => k i=2
noncomputable def regular (k : I → ℕ) (x : I ↪ K) (F : ContactPoly (Polynomial K)) :=
  (marked k).filter fun i => evalXAt (F.coeff 1) (x i)≠0
noncomputable def exceptional (k : I → ℕ) (x : I ↪ K) (F : ContactPoly (Polynomial K)) :=
  (marked k).filter fun i => evalXAt (F.coeff 1) (x i)=0

def mi (m b : ℕ) (k : ℕ) := if k=2 then m else m-b

theorem auxiliary {w W WF s q T H m b J : ℕ} (hw : 1< w) (hs : 1≤ s) (hH : H≤ T)
    (hJ : W/(w-1)≤ J) (hJ2 : 2≤ J) (hmJ : 2*m≤ J+s) (hb : b≤ m)
    (globalCap : q*(W/(w-1))≤ T-H+1) (localCap : q*(s+2*m)≤ T-H+1)
    (x : I ↪ K) (y : I → K[X]) (hy : ∀ i,(y i).natDegree≤ q) (k : I → ℕ)
    (fc : KerDIdx w WF 1 → K[X]) (F : ContactPoly (Polynomial K)) (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1)
    (hfw : wdeg w F=WF) (hh : mixed q F=H) (slope : F.natDegree=1) (dF : contactDeriv F=0)
    (hirr : Irreducible F) (hirrK : Irreducible (liftCRat F)) (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (f4 : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (exactOrd : ∀ i,∃ a b,a+b=k i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (budget : (∑ i,(localSize (mi m b (k i)) s q T-localSize (mi m b (k i)-k i) (s-1) q (T-H)))+
      ((regular k x F).card:ℤ)*(regularCost J s m b*(T+s*H+1):ℕ)+
      ((exceptional k x F).card:ℤ)*(exceptionalCost s b*(T+1+(J+16*b+2)*H):ℕ) <
      sourceSize w W s q T-sourceSize w (W-WF) (s-1) q (T-H)) :
    ∃ (u : Global K w W s q T) (E : Finset K),
      let G:=source q T u
      E.card≤(regular k x F).card*H ∧ resultant F G 1 s≠0 ∧
      (∀ i,OrdGE (resultant F G 1 s) (x i) (y i)
        (if k i=0 then 2*mi m b (k i)-s else 2*mi m b (k i)+s*(2*k i-1))) ∧
      (∀ i∈regular k x F,C ((Polynomial.X : (Polynomial K)[X])-C (C (x i)))^(2*b) ∣ resultant F G 1 s) ∧
      (∀ z∉E,∀ (P : K[X]) (fits : Finset I),P.natDegree≤ w →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) → evalContact (evalZContact F z) P=0 →
        W<2*((m-b)*fits.card+b*(marked k).card) → BCHKSSubstitutionVanish.triEval (resultant F G 1 s) z P=0) := by
  classical
  let R := ↥(regular k x F)
  let B := ↥(exceptional k x F)
  let f0 (i : I) := (localized (x i) (y i) fc).coeff 0
  let L (i : B) := tail (f0 i.val)
  have bad (i : B) := Finset.mem_filter.mp i.property
  have good (i : R) := Finset.mem_filter.mp i.property
  have mark (i : I) (hi : i∈marked k) : k i=2 := (Finset.mem_filter.mp hi).2
  have ord2 (i : I) (hi : i∈marked k) := (mark i hi) ▸ ord i
  have bl (i : B) := B6402OrderTwoFibres.bad_site (by omega : 0< w) (x i.val) (y i.val) (hy i.val)
    fc F heq hirr slope hh.le fdeg (ord2 i.val (bad i).1) (bad i).2
  have cLocal i : q*(s+2*mi m b (k i))≤ T-H+1 := by
    have le : mi m b (k i)≤ m := by unfold mi; split <;> omega
    exact (Nat.mul_le_mul_left q (by omega)).trans localCap
  have paid := B6402DimensionBudget.surplus (R:=R) (B:=B) w W WF s q T H m b J
    (fun i => mi m b (k i)) k hw hH globalCap cLocal hJ2 hmJ hb
    (by simpa only [R,B,Fintype.card_coe] using budget)
  have cube := B6402ExceptionalQuartic.ordinate_cube (K:=K)
  obtain ⟨u,v,proper,pr,regTests,badTests,inv,deg,weight,height⟩ :=
    B6402MissedInterpolation.exists_interpolant hw hs hH (fun i => mi m b (k i)) k x y hy
      (fun i : R => i.val) (fun i : B => i.val) fc F heq hh.le fdeg hirr slope dF hirrK ord exactOrd
      m b J hJ (fun _ => (Polynomial.X : Fibre K)^3) L (fun _=>2) (fun _=>hJ2)
      (fun i => (bl i).2.1) (fun _ => cube) (fun i => (bl i).2.2) (by simpa only [hfw,hh] using paid)
  let G := source q T u
  have hf1 : F.coeff 1≠0 := by rw [←slope,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hirr.ne_zero
  have orderR (i : I) : OrdGE (resultant F G 1 s) (x i) (y i)
      (if k i=0 then 2*mi m b (k i)-s else 2*mi m b (k i)+s*(2*k i-1)) := by
    rw [heq]
    exact ordGE_resultant_deg1_ge (by omega) hs (x i) (y i) fc (decode (width q T) u)
      (decode (localWidth q (T-H)) (v i)) (heq ▸ hf1) (ord i) (pr i)
  have qForm (i : I) (hi : i∈regular k x F) :=
    B6402OrderTwoFibres.form (by omega : 0< w) (x i) (y i) fc F heq (ord2 i (Finset.mem_filter.mp hi).1) slope dF f4.le
  have quart (i : I) (hi : i∈regular k x F) :
      ordinateHom (x i) (y i) (F.coeff 1)=monomial 4 (quartic F (x i)) := by
    simpa only [top F (x i) (y i) f4.le] using qForm i hi
  have ex := B6402RegularExceptions.excluded F q H hh.le x (regular k x F)
    (fun i hi => B6402RegularExceptions.nonzero_quartic F (x i) (y i) (Finset.mem_filter.mp hi).2 (quart i hi))
  obtain ⟨E,hE,heE⟩ := ex
  have loc (i : I) (hi : i∈regular k x F) : C ((Polynomial.X : (Polynomial K)[X])-C (C (x i)))^(2*b) ∣ resultant F G 1 s := by
    apply regular_locator F G (x i) (y i) m b s J slope.le deg dF inv
    · intro h
      have hiF := (Finset.mem_filter.mp hi).2
      obtain ⟨a,ha⟩ := h
      apply hiF
      simp [evalXAt,ha]
    · exact ordinate_cap hw hJ F G weight (fdeg 0) f4.le
    · have ho := orderR i
      simpa only [mark i (Finset.mem_filter.mp hi).1,mi,ite_true,show (2:ℕ)≠0 by decide,ite_false,show 2*2-1=3 by decide,Nat.mul_comm s 3] using ho
    · exact regTests ⟨i,hi⟩
  refine ⟨u,E,hE,proper,orderR,loc,?_⟩
  intro z hz P fits hp hfit onF load
  apply (B6402WitnessRootLoad.witness_vanish (d:=1) (by omega : 1≤ w) x y z P hp fc (decode (width q T) u)
    (fun i => multiplier (decode (localWidth q (T-H)) (v i))) F G heq rfl slope le_rfl deg weight (marked k) fits m b hb
    (fun i => by simpa only [mi,marked,Finset.mem_filter,Finset.mem_univ,true_and] using pr i)
    onF (fun i hi => (hfit i).mp hi) ?_ load).2
  intro i hi hm
  have miss : P.eval (x i)≠(y i).eval z := fun h => hm ((hfit i).mpr h)
  by_cases hgood : evalXAt (F.coeff 1) (x i)≠0
  · have hiR : i∈regular k x F := Finset.mem_filter.mpr ⟨hi,hgood⟩
    exact regular_miss F G (x i) (y i) z P s b slope.le deg onF (quart i hiR) (heE z hz i hiR) miss (loc i hiR)
  · let r : B := ⟨i,Finset.mem_filter.mpr ⟨hi,not_ne_iff.mp hgood⟩⟩
    exact B6402MissWitness.exceptional_miss (x i) (y i) z P fc (decode (width q T) u) 3 b (L r)
      (bl r).1 (badTests r) (heq ▸ onF) miss

end ProximityPrize.SubmissionBinaryLower.B6402HardAuxiliary
end UnitOfHardAuxiliary

-- Source unit LocatorOrder.lean
section UnitOfLocatorOrder
set_option Elab.async false

-- merged module LocatorDivision
section Merged_LocatorDivision
set_option Elab.async false

/-! Divide by the simultaneous regular-fibre locator and account for
the exact weight removed, line orders and original-label specializations. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402LocatorDivision
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402MixedDegree
open P64Caps.Weighted P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {K I : Type*} [Field K] [CharP K 2] [DecidableEq I]
local notation "Tri" => BiPoly (Polynomial K)

noncomputable def fibre (x : K) : Tri := C (Polynomial.X-C (C x))
noncomputable def locator (x : I ↪ K) (S : Finset I) (b : ℕ) : Tri := ∏ i∈S,(fibre (x i))^(2*b)

theorem fibre_ne (x : K) : fibre x≠0 := C_ne_zero.mpr (X_sub_C_ne_zero _)
theorem loc_ne (x : I ↪ K) (S : Finset I) (b : ℕ) : locator x S b≠0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (fibre_ne (x i))

theorem factored (x : I ↪ K) (S : Finset I) (b : ℕ) (p : Tri) (hp : p≠0)
    (hd : ∀ i∈S, fibre (x i)^(2*b) ∣ p) :
    ∃ q : Tri, q≠0 ∧ p=locator x S b*q := by
  have h : locator x S b ∣ p := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hne
      have hu : IsUnit (x i-x j) := (sub_ne_zero.mpr (x.injective.ne hne)).isUnit
      have hu' : IsUnit (C (x i)-C (x j)) := by rw [←map_sub]; exact hu.map C
      exact ((isCoprime_X_sub_C_of_isUnit_sub hu').map C).pow
    · exact hd
  obtain ⟨q,eq⟩ := h
  exact ⟨q,fun hz => hp (by rw [eq,hz,mul_zero]),eq⟩

theorem weight_C (w : ℕ) (p : (Polynomial K)[X]) (hn : p≠0) :
    weightedSupportDegree (C p) w=p.natDegree := by
  unfold weightedSupportDegree
  rw [support_C hn]
  simp

private theorem weight_one (w : ℕ) : weightedSupportDegree (1 : Tri) w=0 := by
  rw [show (1:Tri)=C (1 : (Polynomial K)[X]) by simp,weight_C _ _ one_ne_zero,natDegree_one]

theorem weighted_fibre (x : K) (w : ℕ) : weightedSupportDegree (fibre x) w=1 := by
  unfold fibre; rw [weight_C _ _ (X_sub_C_ne_zero _),natDegree_X_sub_C]

theorem weighted_locator (x : I ↪ K) (S : Finset I) (b w : ℕ) :
    weightedSupportDegree (locator x S b) w=2*b*S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [locator,weight_one]
  | insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.mul_add,Nat.mul_one]
    change weightedSupportDegree (∏ j∈insert i S,fibre (x j)^(2*b)) w=_
    rw [Finset.prod_insert hi]
    change weightedSupportDegree (fibre (x i)^(2*b)*locator x S b) w=_
    rw [weightedSupportDegree_mul _ _ _ (pow_ne_zero _ (fibre_ne _)) (loc_ne x S b)]
    have hpow (n : ℕ) : weightedSupportDegree (fibre (x i)^n) w=n := by
      induction n with
      | zero => simp [weight_one]
      | succ n h => rw [pow_succ,weightedSupportDegree_mul _ _ _ (pow_ne_zero _ (fibre_ne _)) (fibre_ne _),h,weighted_fibre]
    rw [hpow]; change 2*b+weightedSupportDegree (locator x S b) w=_
    rw [ih,add_comm]

theorem fibre_curve (x z : K) (P : K[X]) : BCHKSSubstitutionVanish.triEval (fibre x) z P=Polynomial.X-C x := by
  rw [←P64Cofactor.triEvalHom_apply]
  simp [fibre,P64Cofactor.triEvalHom]

theorem curve_ne (x : I ↪ K) (S : Finset I) (b : ℕ) (z : K) (P : K[X]) :
    BCHKSSubstitutionVanish.triEval (locator x S b) z P≠0 := by
  rw [←P64Cofactor.triEvalHom_apply]
  simp only [locator,map_prod,map_pow]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (by
    rw [P64Cofactor.triEvalHom_apply,fibre_curve]; exact X_sub_C_ne_zero _))

theorem quotient_seed (p l r : Tri) (hp : p≠0) (eq : p=l*r) (H : ℕ)
    (hcap : ∀ j a, ((p.coeff j).coeff a).natDegree≤ H) :
    ∀ j a, ((r.coeff j).coeff a).natDegree≤ H := by
  have hl : l≠0 := fun hz => hp (by rw [eq,hz,zero_mul])
  have hr : r≠0 := fun hz => hp (by rw [eq,hz,mul_zero])
  have hCp : mixed 0 (C p)≤ H := by
    rw [mixed_le_iff]; intro k j a hn
    by_cases hz : k=0
    · subst k; simpa using hcap j a
    · simp [coeff_C,hz] at hn
  have hmul : mixed 0 (C p)=mixed 0 (C l : ContactPoly (Polynomial K))+mixed 0 (C r) := by
    rw [eq,map_mul,mixed_mul 0 (C_ne_zero.mpr hl) (C_ne_zero.mpr hr)]
  have hCr : mixed 0 (C r)≤ H := by omega
  intro j a; by_cases hz : (r.coeff j).coeff a=0
  · simp [hz]
  · have hn : (((C r : ContactPoly (Polynomial K)).coeff 0).coeff j).coeff a≠0 := by simpa using hz
    simpa using (mixed_le_iff 0 H (C r)).mp hCr 0 j a hn

end ProximityPrize.SubmissionBinaryLower.B6402LocatorDivision

end Merged_LocatorDivision

-- merged module LocatorOrder
section Merged_LocatorOrder
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6402LocatorOrder
open Polynomial B6401ContactKerD B6401ResLineOrd B6402LocatorDivision P64LineOrder
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {K I : Type*} [Field K] [CharP K 2] [DecidableEq I]

theorem fibre_ord (a x : K) (y : K[X]) : lineOrd (fibre a) x y ≤ (if a=x then 1 else 0) := by
  by_cases h : a=x
  · subst a; rw [if_pos rfl]
    by_contra bad
    have hz := (ordGE_iff (fibre_ne x) x y 2).mpr (by omega) 1 0 (by decide)
    change (((lineShiftHom x y (fibre x)).coeff 0).coeff 1)=0 at hz
    have he : lineShiftHom x y (fibre x)=C (Polynomial.X : Polynomial (Polynomial K)) := by
      unfold fibre
      rw [map_sub,map_sub,lineShiftHom_CX,lineShiftHom_CC,←map_sub,add_sub_cancel_right]
    simp [he] at hz
  · rw [if_neg h]
    have ne : evalXAt (fibre a) x ≠ 0 := by
      have hx : x-a≠0 := sub_ne_zero.mpr (Ne.symm h)
      simpa [fibre,evalXAt,←map_sub] using hx
    exact (lineOrd_le_natDegree x y ne).trans_eq (natDegree_C _)

theorem ord_le (x : I ↪ K) (S : Finset I) (b : ℕ) (i : I) (y : K[X]) :
    lineOrd (locator x S b) (x i) y ≤ if i∈S then 2*b else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h := lineOrd_pow (fibre_ne (x i)) (x i) y 0
    simpa [locator,h] using le_of_eq h
  | insert j S hj ih =>
    have hp : locator x (insert j S) b=fibre (x j)^(2*b)*locator x S b := by simp [locator,hj]
    rw [hp,lineOrd_mul (pow_ne_zero _ (fibre_ne _)) (loc_ne x S b),lineOrd_pow (fibre_ne _)]
    have h := fibre_ord (x j) (x i) y
    by_cases hji : j=i
    · subst j
      simp only [ite_true] at h
      simp only [hj,ite_false] at ih
      rw [if_pos (Finset.mem_insert_self _ _)]
      have hh := Nat.mul_le_mul_left (2*b) h
      omega
    · have hne := x.injective.ne hji
      rw [if_neg hne] at h
      rw [show lineOrd (fibre (x j)) (x i) y=0 by omega,Nat.mul_zero,Nat.zero_add]
      simpa [Finset.mem_insert,Ne.symm hji] using ih

theorem residual_line (x : I ↪ K) (S : Finset I) (b : ℕ) (i : I) (y : K[X])
    (p r : BiPoly (Polynomial K)) (hr : r≠0) (eq : p=locator x S b*r) :
    lineOrd p (x i) y ≤ (if i∈S then 2*b else 0)+lineOrd r (x i) y := by
  rw [eq,lineOrd_mul (loc_ne x S b) hr]
  exact Nat.add_le_add_right (ord_le x S b i y) _

end ProximityPrize.SubmissionBinaryLower.B6402LocatorOrder

end Merged_LocatorOrder
end UnitOfLocatorOrder

-- Source unit ResidualGap.lean
section UnitOfResidualGap
set_option Elab.async false

/-! Removing the regular-site locator gives the gap charged to the native
P64 label theorem. The remaining debit is only 2b per exceptional site. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402ResidualGap
open Polynomial B6401ContactKerD P64LineOrder P64Caps.Weighted
open B6402HardAuxiliary B6402LocatorDivision B6402LocatorOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [DecidableEq I] [Fintype I]

def charge (k : ℕ) : ℤ := 2*(min k 3:ℕ)-1

theorem point (m b s k : ℕ) (hb : b≤ m) (good : Prop) [Decidable good] (hk : good → k=2)
    (before after : ℕ)
    (h1 : (if k=0 then 2*mi m b k-s else 2*mi m b k+s*(2*k-1))≤ before)
    (h2 : before≤(if good then 2*b else 0)+after) :
    2*(m-b:ℕ)+(s:ℤ)*charge k≤(after:ℤ) := by
  by_cases ze : k=0
  · subst k
    have no : ¬good := by intro h; have := hk h; omega
    simp [mi,no,charge] at h1 h2 ⊢
    omega
  · have hkmin : 2*min k 3-1≤2*k-1 := by omega
    have pos : 1≤ min k 3 := by omega
    have hk0 : 1≤2*min k 3 := by omega
    have hc := Nat.mul_le_mul_left s hkmin
    have ec : ((2*min k 3-1 : ℕ):ℤ)=charge k := by unfold charge; rw [Nat.cast_sub hk0]; push_cast; rfl
    by_cases g : good
    · have ek := hk g; subst k
      simp [mi,g] at h1 h2
      norm_num [charge]
      omega
    · rw [if_neg ze] at h1; simp [g] at h2
      have lower : m-b≤ mi m b k := by unfold mi; split <;> omega
      have h : 2*(m-b)+s*(2*min k 3-1)≤ after := by omega
      rw [←ec]; exact_mod_cast h

theorem cleaned_gap (x : I ↪ K) (y : I → K[X]) (k : I → ℕ) (F : ContactPoly (Polynomial K))
    (p r : BiPoly (Polynomial K)) (hr : r≠0) (m b s w A W WF D : ℕ)
    (hb : b≤ m) (hw : 1≤ w) (hwF : w-1≤ WF)
    (edge : p=locator x (regular k x F) b*r) (fits : Finset I)
    (ord : ∀ i,OrdGE p (x i) (y i) (if k i=0 then 2*mi m b (k i)-s else 2*mi m b (k i)+s*(2*k i-1)))
    (weight : weightedSupportDegree p w≤ W+s*(WF-(w-1)))
    (load : W<2*((m-b)*A+b*(marked k).card))
    (gap : (s:ℤ)*((WF:ℤ)-(w-1:ℕ)-(∑ i∈fits,charge (k i)))≤ D) :
    (weightedSupportDegree r w:ℤ)-(∑ i∈fits,(lineOrd r (x i) (y i):ℤ))+
      2*(m-b:ℕ)*((fits.card:ℤ)-A)≤(D:ℤ)+2*(b:ℤ)*(exceptional k x F).card := by
  classical
  have hpart : (regular k x F).card+(exceptional k x F).card=(marked k).card := by
    unfold regular exceptional
    simpa only [not_ne_iff] using Finset.card_filter_add_card_filter_not (s:=marked k) (p:=fun i => evalXAt (F.coeff 1) (x i)≠0)
  have hp : p≠0 := edge ▸ mul_ne_zero (loc_ne x _ _) hr
  have line (i : I) : 2*(m-b:ℕ)+(s:ℤ)*charge (k i)≤(lineOrd r (x i) (y i):ℤ) :=
    point m b s (k i) hb (i∈regular k x F) (fun hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2) _ _
      ((ordGE_iff hp _ _ _).mp (ord i)) (residual_line x (regular k x F) b i (y i) p r hr edge)
  have sumOrd := Finset.sum_le_sum (fun i (_:i∈fits) => line i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at sumOrd
  rw [edge,weightedSupportDegree_mul _ _ _ (loc_ne x _ _) hr,weighted_locator] at weight
  have hwQ := Int.ofNat_le.mpr weight
  have hload := Int.ofNat_lt.mpr load
  have hparts := congrArg (fun n : ℕ => (n:ℤ)) hpart
  push_cast [Nat.cast_sub hwF] at hwQ
  push_cast at hload hparts
  nlinarith only [hwQ,hload,sumOrd,gap,congrArg (fun t:ℤ => 2*(b:ℤ)*t) hparts]

end ProximityPrize.SubmissionBinaryLower.B6402ResidualGap
end UnitOfResidualGap

-- Source unit WeightedResultant.lean
section UnitOfWeightedResultant
set_option Elab.async false

-- merged module WeightedMultiplicity
section Merged_WeightedMultiplicity
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402ResidualGap
open B6402PrimarySystem B6402SeedCoordinates B6402MixedDegree B6402QuotientSpace
open B6402DimensionBudget B6402WitnessRootLoad BCHKSSubstitutionVanish P64LineOrder P64Caps.Weighted
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

def mult (m d k : ℕ) := (m-d)+(3-min k 3)*d

theorem point (m d k : ℕ) (hd : d≤ m) :
    2*(mult m d k:ℤ)+(d:ℤ)*charge k=2*(m:ℤ)+3*d := by
  have h : min k 3≤3 := Nat.min_le_right _ _
  unfold mult charge
  push_cast [Nat.cast_sub hd,Nat.cast_sub h]
  ring

/-- The lower endpoint on the gap pays for the roots of every witness in
the slot, including witnesses with more agreements than the threshold. -/
theorem root_load {I : Type*} (S : Finset I) (k : I → ℕ) (m d A W : ℕ) (a lo : ℤ)
    (hd : d≤ m) (fits : A≤ S.card) (gap : lo≤ a-∑ i∈S,charge (k i))
    (budget : (W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-lo)) :
    (W:ℤ)+2*(m-d:ℕ)*((S.card:ℤ)-A)<∑ i∈S,(2*(mult m d (k i):ℤ)) := by
  have all := Finset.sum_congr (s₁:=S) rfl (fun i _ => point m d (k i) hd)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at all
  have hd0 : (0:ℤ)≤ d := by positivity
  have extra : (0:ℤ)≤(S.card:ℤ)-A := sub_nonneg.mpr (by exact_mod_cast fits)
  rw [Nat.cast_sub hd]
  rw [←Finset.mul_sum]
  nlinarith only [all,budget,mul_le_mul_of_nonneg_left gap hd0,mul_nonneg hd0 extra]

/-- The same root load leaves the original upper gap available for pricing. -/
theorem residual {I : Type*} (S : Finset I) (k : I → ℕ) (m d s A W : ℕ) (a lo hi : ℤ)
    (hd : d≤ m) (fits : A≤ S.card) (lg : lo≤ a-∑ i∈S,charge (k i))
    (ug : a-∑ i∈S,charge (k i)≤ hi)
    (budget : (W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-lo)) (L : I → ℤ)
    (ord : ∀ i∈S,2*(mult m d (k i):ℤ)+(s:ℤ)*charge (k i)≤ L i) :
    (W:ℤ)+s*a-(∑ i∈S,L i)+2*(m-d:ℕ)*((S.card:ℤ)-A)≤ s*hi := by
  have paid := root_load S k m d A W a lo hd fits lg budget
  have total := Finset.sum_le_sum ord
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at total paid
  nlinarith only [total,paid,mul_le_mul_of_nonneg_left ug (Int.natCast_nonneg s)]

theorem roots_vanish {K I : Type*} [Field K] (x : I ↪ K)
    (S : Finset I) (k : I → ℕ) (m d A W : ℕ) (a lo : ℤ)
    (hd : d≤ m) (fits : A≤ S.card) (lg : lo≤ a-∑ i∈S,charge (k i))
    (budget : (W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-lo)) (p : K[X])
    (deg : p.natDegree≤ W) (fit : ∀ i∈S,((Polynomial.X : K[X])-C (x i))^(2*mult m d (k i)) ∣ p) : p=0 := by
  classical
  have div : (∏ i∈S,((Polynomial.X : K[X])-C (x i))^(2*mult m d (k i))) ∣ p := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      apply IsCoprime.pow
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr (fun he => hij (x.injective he))))
    · exact fit
  by_contra ne
  have h := (natDegree_le_of_dvd div ne).trans deg
  rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at h
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one] at h
  have paid := root_load S k m d A W a lo hd fits lg budget
  have e : (0:ℤ)≤(S.card:ℤ)-A := sub_nonneg.mpr (by exact_mod_cast fits)
  have hn : (∑ i∈S,2*(mult m d (k i):ℤ))≤ W := by exact_mod_cast h
  nlinarith only [hn,paid,mul_nonneg (Int.natCast_nonneg (m-d)) e]

end ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity

end Merged_WeightedMultiplicity

-- merged module WeightedResultant
section Merged_WeightedResultant
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402ResidualGap
open B6402PrimarySystem B6402SeedCoordinates B6402MixedDegree B6402QuotientSpace
open B6402DimensionBudget B6402WitnessRootLoad BCHKSSubstitutionVanish P64LineOrder P64Caps.Weighted
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem resultant_for_slot {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]
    {w W WF s q H T m d A : ℕ} (hw : 1< w) (hs : 1≤ s) (height : H≤ T) (hd : d≤ m)
    (x : I ↪ K) (y : I → K[X]) (hy : ∀ i,(y i).natDegree≤ q) (k : I → ℕ)
    (fc : KerDIdx w WF 1 → K[X]) (F : ContactPoly (Polynomial K))
    (repr : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (weight : wdeg w F=WF)
    (hF : mixed q F=H) (sl : F.natDegree=1) (inv : contactDeriv F=0)
    (irr : Irreducible F) (lift : Irreducible (liftCRat F))
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (exactOrd : ∀ i,∃ a b,a+b=k i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (gcap : q*(W/(w-1))≤ T-H+1)
    (lcap : ∀ i,q*(s+2*mult m d (k i))≤ T-H+1)
    (budget : (∑ i,(localSize (mult m d (k i)) s q T-localSize (mult m d (k i)-k i) (s-1) q (T-H))) <
      sourceSize w W s q T-sourceSize w (W-WF) (s-1) q (T-H))
    (a lo hi : ℤ) (load : (W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-lo)) :
    ∃ G : ContactPoly (Polynomial K), let R := resultant F G 1 s
      R≠0 ∧ wdeg w G≤ W ∧ mixed q G≤ T ∧
      (∀ i,2*(mult m d (k i):ℤ)+(s:ℤ)*charge (k i)≤ lineOrd R (x i) (y i)) ∧
      ∀ (z : K) (P : K[X]) (S : Finset I), P.natDegree≤ w → A≤ S.card →
        (∀ i∈S,P.eval (x i)=(y i).eval z) → evalContact (evalZContact F z) P=0 →
        lo≤ a-∑ i∈S,charge (k i) → a-∑ i∈S,charge (k i)≤ hi →
        triEval R z P=0 ∧
        (W:ℤ)+s*a-(∑ i∈S,(lineOrd R (x i) (y i):ℤ))+2*(m-d:ℕ)*((S.card:ℤ)-A)≤ s*hi := by
  classical
  let mi i := mult m d (k i)
  have loc i := localSize_eq (mi i) s q T ((lcap i).trans (by omega : T-H+1≤ T+1))
  have loc' i := localSize_eq (mi i-k i) (s-1) q (T-H)
    ((Nat.mul_le_mul_left q (by dsimp [mi]; omega : s-1+2*(mi i-k i)≤ s+2*mult m d (k i))).trans (lcap i))
  have glob := sourceSize_eq w W s q T hw (by omega)
  have glob' := sourceSize_eq w (W-WF) (s-1) q (T-H) hw
    ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W WF))).trans gcap)
  have dim : (∑ i,Fintype.card (Seeds (mi i) s q T))+
      Fintype.card (Slots w (W-WF) (s-1) q (T-H)) <
      Fintype.card (Slots w W s q T)+(∑ i,Fintype.card (Seeds (mi i-k i) (s-1) q (T-H))) := by
    change (∑ i,(localSize (mi i) s q T-localSize (mi i-k i) (s-1) q (T-H))) < _ at budget
    simp_rw [←loc,←loc'] at budget
    rw [←glob,←glob',Finset.sum_sub_distrib] at budget
    apply Int.ofNat_lt.mp
    push_cast
    omega
  obtain ⟨u,v,_,_,proper,primary,_,gS,gW,gT⟩ := B6402CombinedInterpolation.interpolate
    (β:=Fin 0) (ε:=Fin 0) (by omega : 0< w) hs height mi k x y hy fc F repr hF.le irr
    (by omega : 0< F.natDegree) inv lift ord exactOrd 0 (fun z _ => funext fun j => Fin.elim0 j)
    (by simpa only [weight,hF,sl,Fintype.card_fin,add_zero] using dim)
  rw [sl] at proper
  let G := source q T u
  let R := resultant F G 1 s
  have hf1 : F.coeff 1≠0 := by rw [←sl,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr irr.ne_zero
  have hline i : 2*(mi i:ℤ)+(s:ℤ)*charge (k i)≤(lineOrd R (x i) (y i):ℤ) := by
    have h := lineOrd_resultant_deg1_ge (by omega : 0< w) hs (x i) (y i) fc (decode (width q T) u)
      (decode (localWidth q (T-H)) (v i)) (repr ▸ hf1) (ord i) (primary i) (repr ▸ proper)
    have hc : charge (k i)≤2*(k i:ℤ)-1 := by unfold charge; omega
    change _ ≤ (lineOrd (resultant F G 1 s) (x i) (y i):ℤ)
    rw [repr]
    dsimp only at h
    change _ ≤ (lineOrd (resultant (∑ e,cC (fc e)*kerDBasisPoly e.1) (source q T u) 1 s) (x i) (y i):ℤ) at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg s)]
  refine ⟨G,proper,gW,gT,hline,?_⟩
  intro z P S deg count agree onF lower upper
  have bound := natDegree_evalContact_le w W (by omega) (evalZContact G z) P deg (specialize_degree w W G gW z)
  have zero := roots_vanish x S k m d A W a lo hd count lower load _ bound (fun i mem =>
    fitted (x i) (y i) z P fc (decode (width q T) u) _ _ (primary i) (repr ▸ onF) (agree i mem))
  exact ⟨triEval_resultant_eq_zero F G 1 s sl.le gS (by omega) z P onF zero,
    residual S k m d s A W a lo hi hd count lower upper load _ (fun i _ => hline i)⟩

end ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity

end Merged_WeightedResultant
end UnitOfWeightedResultant

-- Source unit ExteriorNativeWeights6407.lean
section UnitOfExteriorNativeWeights6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401KerDOrders B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorHasse
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def planeIndices {D : KerD45Data} (S : KerD45Syzygy D) : Finset I :=
  Finset.univ.filter S.isU0

theorem R_degree_plus_Q2_native {D : KerD45Data} (S : KerD45Syzygy D) :
    S.R.natDegree+S.Q2.natDegree≤2*D.W_F-5*wY+1 := by
  have lo := D.hWF_lo
  by_cases hz : S.R=0
  · have e := S.two_mul_natDegree_p_add_Q2_le
    rw [hz,natDegree_zero]
    omega
  have h20 := S.natDegree_R_mul_M20_le
  have h21 := S.natDegree_R_mul_M21_le
  have h10 := S.natDegree_R_mul_M10_le
  have eq : S.R^2*S.Q2.comp (X^2)=(S.R*S.M20.comp (X^2))^2+
      (S.R*S.M21.comp (X^2))*(S.R*S.M10.comp (X^2)) := by
    simp only [KerD45Syzygy.Q2,add_comp,mul_comp,pow_comp]
    ring
  have b1 := natDegree_pow_le_of_le 2 h20
  have b2 : ((S.R*S.M21.comp (X^2))*(S.R*S.M10.comp (X^2))).natDegree≤2*(2*D.W_F-5*wY+1) :=
    natDegree_mul_le.trans (by omega)
  have deg : (S.R^2*S.Q2.comp (X^2)).natDegree≤2*(2*D.W_F-5*wY+1) := by
    rw [eq]
    exact (natDegree_add_le _ _).trans (max_le b1 b2)
  have qn : S.Q2.comp (X^2)≠0 := fun z => S.Q2_ne_zero ((comp_X_sq_eq_zero_iff _).mp z)
  rw [natDegree_mul (pow_ne_zero _ hz) qn,natDegree_pow,natDegree_comp_X_sq] at deg
  omega

theorem R_degree_plus_Q2 {D : KerD45Data} (S : KerD45Syzygy D) (wf : D.W_F≤5511799) :
    S.R.natDegree+S.Q2.natDegree≤5780724 := by
  have h := R_degree_plus_Q2_native S
  norm_num [wY] at h
  omega

theorem plane_degree_budget {D : KerD45Data} (S : KerD45Syzygy D)
    (wf : D.W_F≤5511799) (uniform : ∀ i,D.k i=2) :
    let l := 2097152-(planeIndices S).card
    let e := max (S.p.comp (X^2)).natDegree (S.R.natDegree-1048575)
    (planeIndices S).card+l=2097152 ∧ e+2*l≤537845 ∧
      (S.p.comp (X^2)).natDegree≤ e ∧ S.R.natDegree≤1048575+e := by
  dsimp only
  let G := planeIndices S
  let l := 2097152-G.card
  let e := max (S.p.comp (X^2)).natDegree (S.R.natDegree-1048575)
  have ng : G.card≤2097152 := by
    rw [←BinaryIRSProfile.card_index,←Finset.card_univ]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have count : G.card+l=2097152 := by unfold l; omega
  have filter_none (P : I→ Prop) [DecidablePred P] (hn : ∀ i,¬P i) :
      ((Finset.univ : Finset I).filter P)=∅ := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    exact hn i
  have n1 : D.n1=0 := by
    unfold KerD45Data.n1
    rw [filter_none _ (fun i => by rw [uniform i]; decide),Finset.card_empty]
  have n2 : D.n2=2097152 := by
    unfold KerD45Data.n2
    have e : (Finset.univ.filter fun i : I => D.k i=2)=Finset.univ := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,uniform i,and_self]
    rw [e,Finset.card_univ,BinaryIRSProfile.card_index]
  have n3 : D.n3=0 := by
    unfold KerD45Data.n3
    rw [filter_none _ (fun i => by rw [uniform i]; decide),Finset.card_empty]
  have nt : D.nt=0 := by
    unfold KerD45Data.nt
    apply Finset.sum_eq_zero
    intro i _
    rw [uniform i]
    decide
  have n2U : S.n2U=G.card := by
    unfold KerD45Syzygy.n2U G planeIndices
    apply congrArg Finset.card
    ext i
    simp only [planeIndices,Finset.mem_filter,Finset.mem_univ,uniform i,true_and,G]
  have q := S.Q2_U_bound
  rw [n1,n2,n3,nt,n2U] at q
  have qlo : 2*2097152+2*l≤ S.Q2.natDegree := by omega
  have pdeg := S.two_mul_natDegree_p_add_Q2_le
  norm_num [wY] at pdeg
  have δbound : (S.p.comp (X^2)).natDegree+2*l≤537845 := by
    rw [natDegree_comp_X_sq]
    omega
  have Rbound := R_degree_plus_Q2 S wf
  have Rb : (S.R.natDegree-1048575)+2*l≤537845 := by omega
  have eb : e+2*l≤537845 := by
    unfold e
    rw [←max_add_add_right]
    exact max_le δbound Rb
  have de : (S.R.natDegree-1048575)≤ e := le_max_right _ _
  have rb : S.R.natDegree≤1048575+e := by omega
  exact ⟨count,eb,le_max_left _ _,rb⟩

theorem in_plane_value {D : KerD45Data} (S : KerD45Syzygy D) {i : I}
    (hi : i∈planeIndices S) :
    S.R.eval (BinaryIRSProfile.domain i)=
      (S.p.comp (X^2)).eval (BinaryIRSProfile.domain i)*D.y i := by
  have h : S.isU0 i := (Finset.mem_filter.mp hi).2
  unfold KerD45Syzygy.isU0 KerD45Syzygy.U_eval at h
  rw [eval_comp,eval_pow,eval_X]
  have e := CharTwo.add_self_eq_zero (S.p.eval (BinaryIRSProfile.domain i^2)*D.y i)
  linear_combination h-e

private theorem f1_at_scalar (D : KerD45Data) (y : K) :
    D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0 := by
  rw [D.f1_eq_sum,Fin.sum_univ_three]
  simp [eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring

private theorem shifted_constant {L : Type*} [Field L] (p : B6401ContactKerD.BiPoly L) (x y : L) :
    (p.eval (C y)).comp (C x+X)=(shiftBi x y p).coeff 0 := by
  rw [coeff_zero_eq_eval_zero]
  unfold shiftBi
  rw [eval_comp,eval_add,eval_C,eval_X,add_zero]
  have e := (Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=p) (C y)).symm
  simpa only [coe_compRingHom,C_comp] using e

theorem receiver_cube (D : KerD45Data) (i : I) (uniform : D.k i=2) :
    (X-C (BinaryIRSProfile.domain i))^3∣
      D.gj 2*(C (D.y i))^4+D.gj 1*(C (D.y i))^2+D.gj 0 := by
  set x := BinaryIRSProfile.domain i
  set y := D.y i
  rw [←f1_at_scalar D y]
  apply pow_dvd_of_shift_coeff_zero _ x _
  intro j hj
  rw [shifted_constant D.f1 x y]
  exact (D.local_biMult_f0_f1 i).2 j 0 (by rw [uniform]; omega)

theorem receiver_middle_zero (D : KerD45Data) (i : I) (uniform : D.k i=2) :
    (D.gj 1).eval (BinaryIRSProfile.domain i)=0 := by
  set x := BinaryIRSProfile.domain i
  set y := D.y i
  have s := (D.local_biMult_f0_f1 i).2
  rw [uniform] at s
  have e := s 0 2 (by decide)
  change ((shiftBi x y D.f1).coeff 2).coeff 0=0 at e
  rw [D.shiftBi_f1_eq,Fin.sum_univ_three] at e
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] at e
  norm_num at e
  simpa [coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_comp,
    KerD45Data.A1sh,KerD45Data.Bsh,KerD45Data.gj] using e

theorem native_op_zero_with_coefficient {D : KerD45Data} (S : KerD45Syzygy D)
    (wf : D.W_F≤5511799) (uniform : ∀ i,D.k i=2) :
    ∃ κ : K[X],κ.natDegree≤0 ∧ hasseDeriv 2 Ndom=κ*Ndom.derivative ∧
      op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0 := by
  obtain ⟨κ,κd,κeq⟩ := locator_operator_coefficient
  obtain ⟨cnt,cap,δD,RD⟩ := plane_degree_budget S wf uniform
  let good := (planeIndices S).map BinaryIRSProfile.domain
  let y (x : K) := if h : ∃ i : I,BinaryIRSProfile.domain i=x then D.y (Classical.choose h) else 0
  have y_eq (i : I) : y (BinaryIRSProfile.domain i)=D.y i := by
    unfold y
    have hi : ∃ j : I,BinaryIRSProfile.domain j=BinaryIRSProfile.domain i := ⟨i,rfl⟩
    rw [dif_pos hi]
    exact congrArg D.y (BinaryIRSProfile.domain.injective (Classical.choose_spec hi))
  refine ⟨κ,κd,κeq,?_⟩
  apply op_zero_band _ _ _ _ _ Ndom κ κeq (derivative_comp_square S.p) good y
    (2097152-(planeIndices S).card) (max (S.p.comp (X^2)).natDegree (S.R.natDegree-1048575))
    (by simpa only [good,Finset.card_map] using cnt) cap
    (by have h := D.natDegree_gj_le 2; norm_num [wY] at h; omega) (by have h := D.natDegree_gj_le 1; norm_num [wY] at h; omega)
    (by have h := D.natDegree_gj_le 0; norm_num [wY] at h; omega) δD RD locator_degree.le κd
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact locator_root i
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    rw [y_eq]
    exact in_plane_value S hi
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact receiver_middle_zero D i (uniform i)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    rw [y_eq]
    exact receiver_cube D i (uniform i)

theorem native_op_zero {D : KerD45Data} (S : KerD45Syzygy D)
    (wf : D.W_F≤5511799) (uniform : ∀ i,D.k i=2) :
    ∃ κ : K[X],κ.natDegree≤0 ∧
      op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0 := by
  obtain ⟨κ,kd,_,van⟩ := native_op_zero_with_coefficient S wf uniform
  exact ⟨κ,kd,van⟩

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
end UnitOfExteriorNativeWeights6407

-- Source unit PrefixNativeOpening6407.lean
section UnitOfPrefixNativeOpening6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401QuotInterp B6401KerDOrders B6401ResLineOrd P64LineOrder
open B6407MixedRegular (mapCPoly)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common
open B6401FactorBound (cLiftZ cLiftZ_sum_kerDBasisPoly)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private theorem lifted_local_shift {w W s : ℕ} (x y : K) (fc : KerDIdx w W s→ K) :
    mapCPoly Polynomial.C (∑ e,locC (fc e)*kerDLocalPoly x y e.val)=
      ∑ e,locC (C (fc e))*kerDLocalPoly (C x) (C y) e.val := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [mapCPoly,kerDLocalPoly,locC,locT,locW,locR,localU,
    Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]

private theorem lifted_order {w W s m : ℕ} (x y : K) (fc : KerDIdx w W s→ K)
    (h : twOrdGE (∑ e,locC (fc e)*kerDLocalPoly x y e.val) m) :
    twOrdGE (∑ e,locC (C (fc e))*kerDLocalPoly (C x) (C y) e.val) m := by
  rw [←lifted_local_shift]
  intro i j ij
  unfold twCoeff at *
  simp only [mapCPoly,coe_mapRingHom,coeff_map]
  have e := h i j ij
  unfold twCoeff at e
  rw [e,Polynomial.map_zero]

theorem map_shiftBi {R S : Type*} [CommRing R] [CommRing S]
    (ι : R→+*S) (x y : R) (p : BiPoly R) :
    (shiftBi x y p).map (mapRingHom ι)=shiftBi (ι x) (ι y) (p.map (mapRingHom ι)) := by
  unfold shiftBi
  rw [Polynomial.map_comp,Polynomial.map_map,Polynomial.map_map,Polynomial.map_add,
    Polynomial.map_C,Polynomial.map_X,coe_mapRingHom,Polynomial.map_C]
  have coh : (mapRingHom ι).comp (compRingHom (C x+X))=
      (compRingHom (C (ι x)+X)).comp (mapRingHom ι) := by
    apply RingHom.ext
    intro q
    change (q.comp (C x+X)).map ι=(q.map ι).comp (C (ι x)+X)
    rw [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X]
  rw [coh]

private theorem lineShift_lifted (p : BiPoly K) (x y : K) :
    lineShift (p.map (mapRingHom Polynomial.C)) x (C y)=
      (shiftBi x y p).map (mapRingHom Polynomial.C) := by
  rw [map_shiftBi,←lineShiftHom_apply]
  unfold lineShiftHom shiftBi
  simp only [RingHom.comp_apply,coe_mapRingHom,coe_compRingHom]
  rw [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  simp only [coe_compRingHom,C_comp,add_comm]

theorem corrected_order_of_native_at (D : KerD45Data) (i : I) :
    OrdinaryOrder (corrected (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0)
      (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1)) (2*D.k i+1) := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  let fc (e : KerDIdx wY D.W_F 1) := C (D.f_coord e)
  have seeded := lifted_order x y D.f_coord (D.hvan i)
  have q := biOrdGE_v_sf1_add_s_sf0 (k:=D.k i) D.hwY_pos x (C y) fc seeded
  have factor : (∑ e,cC (fc e)*kerDBasisPoly e.val)=cLiftZ D.F := by
    unfold KerD45Data.F
    exact (cLiftZ_sum_kerDBasisPoly D.f_coord).symm
  rw [factor] at q
  dsimp only at q
  have f0 : ((cLiftZ D.F).coeff 0)=D.f0.map (mapRingHom Polynomial.C) := by
    unfold cLiftZ KerD45Data.f0
    simp only [coeff_map,coe_mapRingHom]
  have f1 : ((cLiftZ D.F).coeff 1)=D.f1.map (mapRingHom Polynomial.C) := by
    unfold cLiftZ KerD45Data.f1
    simp only [coeff_map,coe_mapRingHom]
  rw [f0,f1,lineShift_lifted,lineShift_lifted] at q
  let p := corrected (shiftBi x y D.f0) (shiftBi x y D.f1)
  have e : p.map (mapRingHom (Polynomial.C : K→+*K[X])) =
      X*((shiftBi x y D.f1).map (mapRingHom Polynomial.C))+
        C (X:(Polynomial K)[X])*((shiftBi x y D.f0).map (mapRingHom Polynomial.C)) := by
    simp [p,corrected,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_X,add_comm]
  intro a b ab
  have h := q a b (by simpa using ab)
  rw [←e,coeff_map,Polynomial.coe_mapRingHom,coeff_map] at h
  exact C_injective (h.trans C_0.symm)

theorem corrected_order_of_native (D : KerD45Data) (i : I) (two : D.k i=2) :
    OrdinaryOrder (corrected (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0)
      (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1)) 5 := by
  simpa only [two,show (2*2+1:ℕ)=5 by decide] using corrected_order_of_native_at D i

theorem shift_degree {R : Type*} [CommRing R] (p : BiPoly R) (x y : R) :
    (shiftBi x y p).natDegree=p.natDegree := by
  let f : R[X]→+*R[X] := compRingHom (C x+X)
  have injective : Function.Injective f := by
    have e : (⇑f : R[X]→ R[X])=taylor x := by
      funext p
      simp [f,taylor_apply,add_comm]
    rw [e]
    exact (taylorEquiv x).injective
  change ((p.map f).comp (C (C y)+X)).natDegree=p.natDegree
  rw [add_comm]
  exact (natDegree_taylor (p.map f) (C y)).trans (natDegree_map_eq_of_injective injective _)

theorem shift_resultant_exact_left {R : Type*} [CommRing R] (f g : BiPoly R)
    (x y : R) (m n : ℕ) (fd : f.natDegree=m) (gd : g.natDegree≤ n) :
    resultant (shiftBi x y f) (shiftBi x y g) m n=(resultant f g m n).comp (C x+X) := by
  let mapX : R[X]→+*R[X] := compRingHom (C x+X)
  have inj : Function.Injective mapX := by
    have e : (⇑mapX : R[X]→ R[X])=taylor x := by
      funext p
      simp [mapX,taylor_apply,add_comm]
    rw [e]
    exact (taylorEquiv x).injective
  have e := B6407ShearOrdinate.slope_resultant_translation
    (f.map mapX) (g.map mapX) (C y) m n
    ((natDegree_map_eq_of_injective inj _).trans fd)
    ((natDegree_map_eq_of_injective inj _).le.trans gd)
  change resultant ((f.map mapX).comp (C (C y)+X)) ((g.map mapX).comp (C (C y)+X)) m n=_
  rw [show C (C y)+X=X+C (C y) by ring]
  change resultant (taylor (C y) (f.map mapX)) (taylor (C y) (g.map mapX)) m n=_
  rw [e,resultant_map_map]
  rfl

theorem native_slope_fibre (D : KerD45Data) (i : I) (two : D.k i=2) :
    (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).map (evalRingHom 0)=
      monomial 4 ((D.gj 2).eval (BinaryIRSProfile.domain i)) := by
  set x := BinaryIRSProfile.domain i
  set y := D.y i
  let h := shiftBi x y D.f1
  have ord (a b : ℕ) (lo : a+b<3) : (h.coeff b).coeff a=0 :=
    (D.local_biMult_f0_f1 i).2 a b (by rw [two]; exact lo)
  have rise : (h.coeff 4).eval 0=(D.gj 2).eval x := by
    dsimp only [h]
    rw [D.shiftBi_f1_eq,Fin.sum_univ_three]
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
    norm_num
    simp [KerD45Data.A1sh,KerD45Data.Bsh,KerD45Data.gj,eval_comp]
  have odd : h.coeff 3=0 := by
    dsimp only [h]
    rw [D.shiftBi_f1_eq,Fin.sum_univ_three]
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
    norm_num
  have cap : h.natDegree≤4 := (shift_degree _ _ _).le.trans D.f1_natDegree_eq.le
  apply Polynomial.ext
  intro j
  rw [coeff_map]
  change (h.coeff j).eval 0=(monomial 4 ((D.gj 2).eval x)).coeff j
  by_cases eq : j=4
  · subst j
    simpa only [coeff_monomial_same] using rise
  rw [coeff_monomial,Finsupp.single_apply,if_neg (Ne.symm eq)]
  by_cases small : j<3
  · rw [←coeff_zero_eq_eval_zero,ord 0 j (by omega)]
  by_cases e : j=3
  · rw [e,odd,eval_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]

theorem open_regular_at {L : Type*} [Field L] [CharP L 2]
    (f h : BiPoly L) (x y a : L) (fd : f.natDegree≤5) (hd : h.natDegree=4) (regular : a≠0)
    (ho : OrdinaryOrder (shiftBi x y h) 3)
    (ko : OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)
    (fibre : (shiftBi x y h).map (evalRingHom 0)=monomial 4 a) :
    let sf := shiftBi x y f
    let sh := shiftBi x y h
    ∃ V W : BiPoly L,
      OrdinaryOrder sh 3 ∧ OrdinaryOrder (corrected sf sh) 5 ∧ ¬OrdinaryOrder (corrected sf sh) 6 ∧
      blow sh=C (X:L[X])^3*V ∧ blow (corrected sf sh)=C (X:L[X])^5*W ∧
      (X:L[X])^11*resultant V W 4 5=(resultant f h 5 4).comp (C x+X) := by
  intro sf sh
  have exactK := corrected_exact_five sf sh a regular fibre ko
  obtain ⟨V,hv⟩ := blow_divisible sh 3 ho
  obtain ⟨W,hw⟩ := blow_divisible (corrected sf sh) 5 ko
  have degree : sh.natDegree=4 := (shift_degree _ _ _).trans hd
  refine ⟨V,W,ho,exactK.1,exactK.2,hv,hw,?_⟩
  have swap : resultant h f 4 5 = resultant f h 5 4 := by
    simpa only [show (-1 : L[X]) ^ (4 * 5 : ℕ) = 1 by norm_num, one_mul] using
      (resultant_comm h f 4 5)
  exact (regular_opening_resultant sf sh V W degree.le hv hw).trans
    ((shift_resultant_exact_left h f x y 4 5 hd fd).trans
      (congrArg (fun q : L[X] => q.comp (C x+X)) swap))


end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixNativeOpening6407

-- Source unit PrefixPrimitive6407.lean
section UnitOfPrefixPrimitive6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
local notation (priority := high) "X" => Polynomial.X

variable {K : Type*} [Field K] [CharP K 2]

/-- Irreducibility of a slope-linear graph equation rules out any
simultaneously vanishing finite spatial fibre. -/
theorem primitive_finite_fibre (f h : BiPoly K) (hn : h≠0)
    (ir : Irreducible (C f+C h*X : ContactPoly K)) (x : K) :
    f.map (evalRingHom x)≠0 ∨ h.map (evalRingHom x)≠0 := by
  by_contra! z
  let a : K[X] := X-C x
  have factor (p : BiPoly K) (pzero : p.map (evalRingHom x)=0) : C a∣p := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    apply dvd_iff_isRoot.mpr
    have eq := congrArg (fun q : K[X] => q.coeff j) pzero
    rw [coeff_map,coeff_zero] at eq
    exact eq
  obtain ⟨f',df⟩ := factor f z.1
  obtain ⟨h',dh⟩ := factor h z.2
  have hn' : h'≠0 := by intro hz; exact hn (by rw [dh,hz,mul_zero])
  let a' : ContactPoly K := C (C a : BiPoly K)
  have eq : (C f+C h*X : ContactPoly K)=a'*(C f'+C h'*X) := by
    change _=C (C a : BiPoly K)*_
    rw [df,dh,Polynomial.C_mul,Polynomial.C_mul]
    ring
  rcases ir.isUnit_or_isUnit eq with ha | hb
  · have u := isUnit_C.mp (isUnit_C.mp ha)
    have d := natDegree_eq_zero_of_isUnit u
    have e : a.natDegree=1 := natDegree_X_sub_C x
    omega
  · have d := natDegree_eq_zero_of_isUnit hb
    have c : (C f'+C h'*X : ContactPoly K).coeff 1=h' := by
      rw [coeff_add,coeff_C,coeff_C_mul_X]
      simp
    have zero := coeff_eq_zero_of_natDegree_lt (p := (C f'+C h'*X : ContactPoly K))
      (n := 1) (by omega)
    exact hn' (c.symm.trans zero)

theorem spatial_shift_primitive (f h : BiPoly K) (hn : h≠0)
    (ir : Irreducible (C f+C h*X : ContactPoly K)) (x : K) :
    residue (shiftBi x 0 f)≠0 ∨ residue (shiftBi x 0 h)≠0 := by
  have e (p : BiPoly K) : residue (shiftBi x 0 p)=p.map (evalRingHom x) := by
    unfold residue shiftBi
    simp only [C_0,zero_add,comp_X,map_map]
    congr 1
    apply RingHom.ext
    intro q
    change (q.comp (C x+X)).eval 0=q.eval x
    simp [eval_comp]
  rw [e,e]
  exact primitive_finite_fibre f h hn ir x

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixPrimitive6407

-- Source unit PrefixInfinityResultant6407.lean
section UnitOfPrefixInfinityResultant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K]

private noncomputable abbrev loc : K[X]→+* RatFunc K := algebraMap _ _
private noncomputable abbrev xrat : RatFunc K := loc (X : K[X])
private theorem xrat_ne : (xrat : RatFunc K)≠0 :=
  fun e => X_ne_zero ((IsFractionRing.injective K[X] (RatFunc K)) (e.trans (map_zero _).symm))

noncomputable local instance : Invertible (xrat : RatFunc K) := invertibleOfNonzero xrat_ne

private noncomputable def reciprocal : K[X]→+*RatFunc K :=
  eval₂RingHom (loc.comp Polynomial.C) (⅟(xrat : RatFunc K))

private theorem inverse_ne : (⅟(xrat : RatFunc K))≠0 := by
  intro h
  have e := invOf_mul_self (xrat : RatFunc K)
  rw [h,zero_mul] at e
  exact zero_ne_one e

private theorem evaluate_formal_X (p : K[X]) :
    p.eval₂ (loc.comp (Polynomial.C : K→+*K[X])) (xrat : RatFunc K)=loc p := by
  have e : eval₂RingHom (loc.comp (Polynomial.C : K→+*K[X])) (xrat : RatFunc K)=loc := by
    apply ringHom_ext <;> simp [xrat]
  exact DFunLike.congr_fun e p

private theorem loc_reflect (p : K[X]) (d : ℕ) (cap : p.natDegree≤ d) :
    loc (p.reflect d)=(xrat : RatFunc K)^d*reciprocal p := by
  have cap' : (p.reflect d).natDegree≤ d :=
    natDegree_reflect_le.trans (max_le le_rfl cap)
  have e := eval₂_reflect_mul_pow (loc.comp (Polynomial.C : K→+*K[X])) (xrat : RatFunc K)
    d (p.reflect d) cap'
  rw [reflect_reflect,evaluate_formal_X] at e
  rw [←e,mul_comm]
  rfl

private theorem cancel_pow (n k : ℕ) (h : k≤ n) :
    (xrat : RatFunc K)^n*(⅟(xrat : RatFunc K))^k=(xrat : RatFunc K)^(n-k) := by
  conv_lhs => rw [←Nat.sub_add_cancel h,pow_add,mul_assoc,←mul_pow,mul_invOf_self,one_pow,mul_one]

private theorem infinity_mapped (p : BiPoly K) (w W : ℕ) (pW : WeightedCap w W p) :
    (infinityChart w W p).map loc=C ((xrat : RatFunc K)^W)*
      (p.map reciprocal).comp (C ((⅟(xrat : RatFunc K))^w)*X) := by
  apply Polynomial.ext
  intro j
  rw [coeff_map,infinity_coeff,coeff_C_mul,comp_C_mul_X_coeff,coeff_map]
  by_cases z : p.coeff j=0
  · simp [z,reflect_zero]
  have bound := pW j z
  rw [loc_reflect _ _ (by omega),←pow_mul]
  calc
    _ = (xrat : RatFunc K)^W*(⅟(xrat : RatFunc K))^(w*j)*reciprocal (p.coeff j) := by
      rw [show w*j=j*w by ring,cancel_pow _ _ (by omega)]
    _ = _ := by ring

/-- Exact padded resultant transformation under the polynomial infinity
charts. Using the declared degree caps accommodates a drop in actual
ordinate degree in either chart. -/
theorem infinity_resultant (f h : BiPoly K) (w W H m n D : ℕ)
    (fW : WeightedCap w W f) (hW : WeightedCap w H h)
    (degree : (resultant f h m n).natDegree≤ D)
    (balance : W*n+H*m=D+w*(m*n)) :
    resultant (infinityChart w W f) (infinityChart w H h) m n=
      reflect D (resultant f h m n) := by
  apply IsFractionRing.injective K[X] (RatFunc K)
  rw [←resultant_map_map,infinity_mapped f w W fW,infinity_mapped h w H hW,
    resultant_C_mul_left,resultant_C_mul_right,
    resultant_scale_variable _ _ m n _ (pow_ne_zero _ inverse_ne),
    resultant_map_map,loc_reflect _ _ degree]
  simp only [←pow_mul,←mul_assoc,←pow_add]
  rw [show w*m*n=w*(m*n) by ring,balance,cancel_pow _ _ (by omega)]
  simp only [Nat.add_sub_cancel]

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixInfinityResultant6407

-- Source unit PrefixOverlap6407.lean
section UnitOfPrefixOverlap6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X

variable {K : Type*} [Field K] [CharP K 2]

private theorem finite_orders_le (p : K[X]) (ne : p≠0) (S : Finset K) :
    (∑ x∈S,rootMultiplicity x p)≤ p.natDegree := by
  have h : (∏ x∈S,(X-C x)^(rootMultiplicity x p))∣p := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ ne
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))).pow
    · exact fun x _ => pow_rootMultiplicity_dvd _ _
  have e := natDegree_le_of_dvd h ne
  rw [natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at e
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using e

/-- Sum finite valuation expenditures together with the padded
valuation at infinity. -/
theorem place_orders_budget (p : K[X]) (ne : p≠0) (cap : ℕ)
    (degree : p.natDegree≤ cap) (sites : Finset K) (cost : K→ℕ) (atInfinity : ℕ)
    (finite : ∀ x∈sites, (X-C x)^(cost x)∣p)
    (infinity : X^atInfinity∣reflect cap p) :
    (∑ x∈sites,cost x)+atInfinity≤ cap := by
  have e : (∑ x∈sites,cost x)≤ p.natDegree :=
    (Finset.sum_le_sum fun x hx => (le_rootMultiplicity_iff ne).mpr (finite x hx)).trans
      (finite_orders_le p ne sites)
  have infne : reflect cap p≠0 := fun e => ne (reflect_eq_zero_iff.mp e)
  have le : atInfinity≤ rootMultiplicity 0 (reflect cap p) := by
    apply (le_rootMultiplicity_iff infne).mpr
    simpa only [C_0,sub_zero] using infinity
  rw [reflection_order p cap ne degree] at le
  omega

/-- A pair of distinct bounded-degree sections shares at most w coordinates
across finite charts and infinity. Each shared coordinate specifies a
distinct depth in its own chart. The supplied power divisibility records
that the pair agrees through that Taylor coefficient. -/
theorem shared_prefix_count {J : Type*} (P Q : K[X]) (w : ℕ)
    (p : P.natDegree≤ w) (q : Q.natDegree≤ w) (ne : P≠Q)
    (coords : Finset J) (chart : J→ Option K) (depth : J→ℕ)
    (distinct : Set.InjOn (fun j => (chart j,depth j)) (coords : Set J))
    (share : ∀ j∈coords,match chart j with
      | some x => X^(depth j+1)∣taylor x (P-Q)
      | none => X^(depth j+1)∣reflect w (P-Q)) :
    coords.card≤ w := by
  let f := P-Q
  have fn : f≠0 := sub_ne_zero.mpr ne
  have fw : f.natDegree≤ w := (natDegree_sub_le P Q).trans (max_le p q)
  let ord : Option K→ℕ := fun b => b.elim (w-f.natDegree) (fun x => rootMultiplicity x f)
  have ords (j : J) (hj : j∈coords) : depth j< ord (chart j) := by
    have h := share j hj
    cases e : chart j with
    | none =>
      rw [e] at h
      have ne' : reflect w f≠0 := fun z => fn (reflect_eq_zero_iff.mp z)
      have l : depth j+1≤ rootMultiplicity 0 (reflect w f) := by
        apply (le_rootMultiplicity_iff ne').mpr
        simpa only [C_0,sub_zero] using h
      rw [reflection_order f w fn fw] at l
      exact Nat.lt_of_succ_le l
    | some x =>
      rw [e] at h
      exact Nat.lt_of_succ_le ((le_rootMultiplicity_iff fn).mpr ((taylor_power_dvd x f _).mp h))
  let charts := coords.image chart
  have fiber (b : Option K) : (coords.filter fun j => chart j=b).card≤ ord b := by
    let t := coords.filter fun j => chart j=b
    have inj : Set.InjOn depth (t : Set J) := by
      intro i hi j hj e
      obtain ⟨inI,ci⟩ := Finset.mem_filter.mp hi
      obtain ⟨inJ,cj⟩ := Finset.mem_filter.mp hj
      exact distinct inI inJ (Prod.ext (ci.trans cj.symm) e)
    have emb : t.image depth⊆Finset.range (ord b) := by
      intro n hn
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hc,hb⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_range.mpr (hb ▸ ords j hc)
    have c := Finset.card_le_card emb
    rw [Finset.card_range,Finset.card_image_of_injOn inj] at c
    exact c
  have bound : coords.card≤∑ b∈charts,ord b := by
    rw [Finset.card_eq_sum_card_image chart coords]
    exact Finset.sum_le_sum fun b _ => fiber b
  have sub : charts⊆charts.eraseNone.insertNone := by
    intro b hb
    cases b with
    | none => simp
    | some x => exact Finset.some_mem_insertNone.mpr (Finset.mem_eraseNone.mpr hb)
  have m := Finset.sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => Nat.zero_le (ord b))
  rw [Finset.sum_insertNone] at m
  have finite := finite_orders_le f fn charts.eraseNone
  change (∑ b∈charts,ord b)≤(w-f.natDegree)+∑ x∈charts.eraseNone,rootMultiplicity x f at m
  omega

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixOverlap6407

-- Source unit PrefixExactOrder6407.lean
section UnitOfPrefixExactOrder6407
set_option Elab.async false

-- merged module PrefixChartReceipts6407
section Merged_PrefixChartReceipts6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L : Type*} [Field L] [CharP L 2] [Infinite L]

structure ChartEvents (r : L[X]) (initial : ℕ) where
  entries : List (Event L)
  distinct : entries.Pairwise (fun x y => x.1≠y.1)
  positive : ∀ e∈entries,0< e.2
  nonemptyKey : ∀ e∈entries,e.1≠[]
  spend : X^(initial+eventCost entries)∣r
  weight_le : ∀ j∈entries,j.2≤5

private theorem resultant_swapped (f h : BiPoly L) : resultant h f 4 5=resultant f h 5 4 := by
  simpa only [show (-1 : L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
    (resultant_comm h f 4 5)

private theorem nonzero_of_resultant (f h : BiPoly L) (hz : resultant f h 5 4≠0) :
    f≠0 ∧ h≠0 := by
  constructor
  · intro e
    apply hz
    rw [e,resultant_zero_left]
    simp
  · intro e
    apply hz
    rw [e,resultant_zero_right]
    simp

private theorem rootMultiplicity_taylor0 (p : L[X]) (x : L) (pn : p≠0) :
    rootMultiplicity 0 (taylor x p)=rootMultiplicity x p := by
  have tn : taylor x p≠0 := fun z => pn ((taylorEquiv x).injective (by simpa using z))
  have e (m : ℕ) : m≤ rootMultiplicity 0 (taylor x p) ↔ m≤ rootMultiplicity x p := by
    rw [le_rootMultiplicity_iff tn,le_rootMultiplicity_iff pn,C_0,sub_zero]
    exact taylor_power_dvd _ _ _
  exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)

theorem finite_raw_chart (B : ℕ) (f h : BiPoly L) (x : L)
    (fc : f.natDegree≤5) (hc : h.natDegree=4)
    (ir : Irreducible (C f+C h*X : ContactPoly L)) (rn : resultant f h 5 4≠0) :
    ∃ E : ChartEvents (taylor x (resultant f h 5 4)) 0, ∀ P : L[X],
      h.eval P≠0 → f.eval P=h.eval P*P.derivative → rootMultiplicity x (h.eval P)≤ B →
      eventReward E.entries (taylor x P)=rootMultiplicity x (h.eval P) := by
  let fₓ := shiftBi x 0 f
  let hₓ := shiftBi x 0 h
  have hd : hₓ.natDegree=4 := (shift_degree h x 0).trans hc
  have fd : fₓ.natDegree≤5 := (shift_degree f x 0).le.trans fc
  have en : resultant hₓ fₓ 4 5=taylor x (resultant f h 5 4) := by
    rw [shift_resultant_exact_left h f x 0 4 5 hc fc,resultant_swapped]
    simp [taylor_apply,add_comm]
  have nz : resultant fₓ hₓ 5 4≠0 := by
    rw [←resultant_swapped,en]
    exact fun z => rn ((taylorEquiv x).injective (by simpa using z))
  obtain ⟨fne,hne⟩ := nonzero_of_resultant _ _ nz
  have hh : h≠0 := (nonzero_of_resultant _ _ rn).2
  obtain ⟨E⟩ := local_receipt B hₓ fₓ 4 5 (by decide) (by decide) hd.le fd hne fne
    ((spatial_shift_primitive f h hh ir x).symm)
  refine ⟨⟨E.events,E.distinct,E.positive,E.nonemptyKey,?_,by simpa using E.weightUpper⟩,?_⟩
  · simpa only [zero_add,←en] using E.spend
  · intro P hn graph bound
    have he : hₓ.eval (taylor x P)=taylor x (h.eval P) := by
      simpa only [C_0,sub_zero] using shifted_eval P h x 0
    have fe : fₓ.eval (taylor x P)=taylor x (f.eval P) := by
      simpa only [C_0,sub_zero] using shifted_eval P f x 0
    have hn' : hₓ.eval (taylor x P)≠0 := by
      rw [he]
      exact fun z => hn ((taylorEquiv x).injective (by simpa using z))
    have eq : fₓ.eval (taylor x P)=hₓ.eval (taylor x P)*(taylor x P).derivative := by
      rw [he,fe,graph,taylor_mul,taylor_derivative]
    have er : commonEvalOrder hₓ fₓ (taylor x P)=rootMultiplicity x (h.eval P) := by
      rw [graph_reward hₓ fₓ _ _ hn' eq,he]
      exact rootMultiplicity_taylor0 _ _ hn
    exact (E.earn _ hn' (by rw [er]; exact bound)).trans er

theorem infinity_cap_primitive (w H : ℕ) (q : BiPoly L)
    (hit : ∃ j,(q.coeff j)≠0 ∧ (q.coeff j).natDegree+j*w=H) :
    residue (infinityChart w H q)≠0 := by
  obtain ⟨j,hj,e⟩ := hit
  have le : j*w≤ H := by omega
  intro zero
  have key := congrArg (fun p : L[X] => p.coeff j) zero
  change ((infinityChart w H q).map (evalRingHom 0)).coeff j=0 at key
  rw [coeff_map,infinity_coeff] at key
  change (reflect (H-j*w) (q.coeff j)).eval 0=0 at key
  rw [←coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (by omega : 0≤ H-j*w),Nat.sub_zero,
    show H-j*w=(q.coeff j).natDegree by omega,coeff_natDegree] at key
  exact hj (leadingCoeff_eq_zero.mp key)

theorem infinity_raw_chart (B w W H D : ℕ) (f h : BiPoly L)
    (wpos : 0< w) (balanceW : W=H+(w-1)) (balance : W*4+H*5=D+w*(5*4))
    (fc : f.natDegree≤5) (hc : h.natDegree≤4)
    (fw : WeightedCap w W f) (hw : WeightedCap w H h)
    (rn : resultant f h 5 4≠0) (rd : (resultant f h 5 4).natDegree≤ D)
    (prim : residue (infinityChart w W f)≠0 ∨ residue (infinityChart w H h)≠0) :
    ∃ E : ChartEvents (reflect D (resultant f h 5 4)) 0, ∀ P : L[X],
      P.natDegree≤ w → h.eval P≠0 → f.eval P=h.eval P*P.derivative →
      H-(h.eval P).natDegree≤ B →
      eventReward E.entries (reflect w P)=H-(h.eval P).natDegree := by
  let fInf := infinityChart w W f
  let hInf := infinityChart w H h
  have en : resultant hInf fInf 4 5=reflect D (resultant f h 5 4) := by
    rw [resultant_swapped]
    exact infinity_resultant f h w W H 5 4 D fw hw rd balance
  have nz : resultant fInf hInf 5 4≠0 := by
    rw [←resultant_swapped,en]
    exact fun z => rn (reflect_eq_zero_iff.mp z)
  obtain ⟨fne,hne⟩ := nonzero_of_resultant _ _ nz
  obtain ⟨E⟩ := local_receipt B hInf fInf 4 5 (by decide) (by decide)
    ((infinity_ordinate w H h).trans hc) ((infinity_ordinate w W f).trans fc)
    hne fne prim.symm
  refine ⟨⟨E.events,E.distinct,E.positive,E.nonemptyKey,?_,by simpa using E.weightUpper⟩,?_⟩
  · simpa only [zero_add,←en] using E.spend
  · intro P pd hn root b
    have he : hInf.eval (reflect w P)=reflect H (h.eval P) := infinity_eval w H h P pd hw
    have hn' : hInf.eval (reflect w P)≠0 := by
      rw [he]
      exact fun z => hn (reflect_eq_zero_iff.mp z)
    have eq : fInf.eval (reflect w P)=hInf.eval (reflect w P)*
        (C (w:L)*reflect w P+X*(reflect w P).derivative) := by
      unfold fInf hInf
      rw [balanceW] at fw ⊢
      exact infinity_graph w H wpos f h P pd fw hw root
    have er : commonEvalOrder hInf fInf (reflect w P)=H-(h.eval P).natDegree := by
      rw [graph_reward hInf fInf _ _ hn' eq,he]
      exact reflection_order _ _ hn (eval_degree_le_of_cap _ _ _ _ pd hw)
    exact (E.earn _ hn' (by rw [er]; exact b)).trans er

theorem finite_regular_chart (B : ℕ) (f h : BiPoly L) (x y a : L)
    (fc : f.natDegree≤5) (hc : h.natDegree=4) (regular : a≠0)
    (rn : resultant f h 5 4≠0)
    (ho : OrdinaryOrder (shiftBi x y h) 3)
    (ko : OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)
    (fibre : residue (shiftBi x y h)=monomial 4 a) :
    ∃ E : ChartEvents (taylor x (resultant f h 5 4)) 11,
      (∀ e∈E.entries,1< e.1.length) ∧ ∀ P : L[X],
      h.eval P≠0 → f.eval P=h.eval P*P.derivative → rootMultiplicity x (h.eval P)≤ B →
      eventReward E.entries (taylor x P)+ (if P.eval x=y then 3 else 0) =
        rootMultiplicity x (h.eval P) := by
  obtain ⟨V,W,_,_,ex,dv,dw,det⟩ := open_regular_at f h x y a fc hc regular ho ko fibre
  have eq : (X:L[X])^11*resultant V W 4 5=taylor x (resultant f h 5 4) := by
    simpa [taylor_apply,add_comm] using det
  have resn : resultant W V 5 4≠0 := by
    intro z
    have t : resultant V W 4 5=0 := (resultant_swapped W V).trans z
    rw [t,mul_zero] at eq
    exact rn ((taylorEquiv x).injective (by simpa using eq.symm))
  obtain ⟨wn,vn⟩ := nonzero_of_resultant W V resn
  have blow_le (q : BiPoly L) : (blow q).natDegree≤ q.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [blow_coeff,coeff_eq_zero_of_natDegree_lt hj,mul_zero]
  have vD : V.natDegree≤4 := by
    have lh := (blow_le (shiftBi x y h)).trans ((shift_degree h x y).le.trans hc.le)
    rw [dv,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) vn,natDegree_pow,natDegree_C,
      mul_zero,zero_add] at lh
    exact lh
  have wD : W.natDegree≤5 := by
    have fw : (corrected (shiftBi x y f) (shiftBi x y h)).natDegree≤5 := by
      unfold corrected
      apply (natDegree_add_le _ _).trans
      apply max_le
      · exact (natDegree_C_mul_le _ _).trans ((shift_degree f x y).le.trans fc)
      · have t := natDegree_mul_le (p := (X : BiPoly L)) (q := shiftBi x y h)
        rw [natDegree_X,shift_degree,hc] at t
        exact t
    have bw := (blow_le _).trans fw
    rw [dw,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) wn,natDegree_pow,natDegree_C,
      mul_zero,zero_add] at bw
    exact bw
  have wr : residue W≠0 := reduced_nonzero_of_exact _ _ _ ko ex dw
  obtain ⟨R⟩ := local_receipt B V W 4 5 (by decide) (by decide) vD wD vn wn (Or.inr wr)
  let entries := R.events.map (fun e => (y::e.1,e.2))
  have pos (e : Event L) (he : e∈entries) : 1< e.1.length := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    have len := List.length_pos_iff.mpr (R.nonemptyKey _ hj)
    simpa only [List.length_cons] using Nat.succ_lt_succ len
  refine ⟨⟨entries,?_,?_,?_,?_,?_⟩,pos,?_⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {a b} ne eq => ne (List.cons.inj eq).2) R.distinct
  · intro e he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    exact R.positive j hj
  · intro e he z
    have t := pos e he
    rw [z,List.length_nil] at t
    omega
  · change X^(11+eventCost entries)∣_
    have e : eventCost entries=eventCost R.events := by simp [eventCost,entries,List.map_map,Function.comp_def]
    rw [e,pow_add,←eq]
    exact mul_dvd_mul dvd_rfl R.spend
  · intro j hj
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hj
    exact (R.weightUpper e hm).trans (by decide)
  · intro P hn graph bd
    by_cases fit : P.eval x=y
    · obtain ⟨U,sec,un,ord⟩ := regular_opening_reward f h V W P x y fit graph hn ho ko dv dw
      have cut : commonEvalOrder V W U≤ B := by omega
      have pp : taylor x P=C y+X*U := by rw [sec]; ring
      change eventReward entries (taylor x P)+_ = _
      rw [prepended_event_reward _ _ _ _ pp,R.earn _ un cut,if_pos fit]
      omega
    · have fn : (taylor x P).eval 0≠y := by simpa [taylor_eval] using fit
      have e : eventReward entries (taylor x P)=0 := prepended_event_no_reward _ _ _ fn
      rw [e,if_neg fit,zero_add]
      symm
      apply rootMultiplicity_eq_zero
      intro root
      have ev := shifted_eval P h x y
      have H := congrArg (eval 0) ev
      rw [eval_residue,fibre,eval_monomial,eval_sub,eval_C,taylor_eval,zero_add,taylor_eval,zero_add] at H
      rw [show (h.eval P).eval x=0 from root] at H
      exact (mul_ne_zero regular (pow_ne_zero _ (sub_ne_zero.mpr fit))) H

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixChartReceipts6407

-- merged module PrefixThirdChart6407
section Merged_PrefixThirdChart6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L : Type*} [Field L] [CharP L 2]

/-- The order-three opening is the same padded determinant scaling with
total exponents five and seven. -/
theorem third_opening_resultant (f h V W : BiPoly L) (hd : h.natDegree≤4)
    (hv : blow h=C (X:L[X])^5*V)
    (hw : blow (corrected f h)=C (X:L[X])^7*W) :
    (X:L[X])^29*resultant V W 4 5=resultant h f 4 5 := by
  have r : resultant (blow h) (blow (corrected f h)) 4 5=
      (X:L[X])^(4*5)*resultant h (corrected f h) 4 5 :=
    resultant_scale_variable h (corrected f h) 4 5 X X_ne_zero
  rw [hv,hw,←C_pow,←C_pow,resultant_C_mul_left,resultant_C_mul_right,corrected_resultant f h hd] at r
  simp only [←pow_mul,←mul_assoc,←pow_add] at r
  have l : (7*4+5*5:ℕ)=24+29 := by decide
  have rr : (4*5+4:ℕ)=24 := by decide
  have eq : (X:L[X])^24*(X^29*resultant V W 4 5)=X^24*resultant h f 4 5 := by
    simpa only [l,rr,pow_add,mul_assoc] using r
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) eq

/-- An arbitrary pure opening of exponents m and m+2 leaves one
slope evaluation and a multiple of it on every fitting graph. -/
theorem pure_opening_evaluation (m : ℕ) (f h V W : BiPoly L) (P : L[X]) (x y : L)
    (fit : P.eval x=y) (root : f.eval P=h.eval P*P.derivative)
    (dv : blow (shiftBi x y h)=C (X:L[X])^m*V)
    (dw : blow (corrected (shiftBi x y f) (shiftBi x y h))=C (X:L[X])^(m+2)*W) :
    ∃ U : L[X],X*U=taylor x P-C y ∧ (X:L[X])^m*V.eval U=taylor x (h.eval P) ∧
      V.eval U∣W.eval U := by
  have first : (taylor x P-C y).eval 0=0 := by simp [taylor_eval,fit]
  obtain ⟨U,u⟩ := X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using first)
  have s1 := congrArg (fun p : BiPoly L => p.eval U) dv
  have s2 := congrArg (fun p : BiPoly L => p.eval U) dw
  have e : (C (X:L[X])*X : BiPoly L).eval U=taylor x P-C y := by
    rw [eval_mul,eval_C,eval_X]
    exact u.symm
  simp only [blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,shifted_eval] at s1
  simp only [blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C] at s2
  have s2' : X*taylor x (f.eval P)+(taylor x P-C y)*taylor x (h.eval P)=X^(m+2)*W.eval U := by
    unfold corrected at s2
    simpa only [eval_add,eval_mul,eval_C,eval_X,shifted_eval] using s2
  rw [root,taylor_mul,taylor_derivative] at s2'
  have rem : X^2∣taylor x P-C y+X*(taylor x P).derivative := by
    rw [X_pow_dvd_iff]
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · simp [coeff_add,coeff_sub,coeff_X_mul,taylor_coeff_zero,fit]
    · rw [coeff_add,coeff_sub]
      have e : (X*(taylor x P).derivative).coeff 1=(taylor x P).coeff 1 := by
        rw [mul_comm,show (1:ℕ)=0+1 by decide,coeff_mul_X,coeff_derivative]
        simp
      simp [e,CharTwo.add_self_eq_zero]
  obtain ⟨D,d⟩ := rem
  have w : X^(m+2)*W.eval U=X^(m+2)*(V.eval U*D) := by
    rw [←s2']
    calc
      _ = taylor x (h.eval P)*(taylor x P-C y+X*(taylor x P).derivative) := by ring
      _ = _ := by rw [s1,d,pow_add]; ring
  exact ⟨U,u.symm,s1.symm,⟨D,mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) w⟩⟩

theorem pure_opening_reward (m : ℕ) (f h V W : BiPoly L) (P : L[X]) (x y : L)
    (fit : P.eval x=y) (root : f.eval P=h.eval P*P.derivative) (nz : h.eval P≠0)
    (dv : blow (shiftBi x y h)=C (X:L[X])^m*V)
    (dw : blow (corrected (shiftBi x y f) (shiftBi x y h))=C (X:L[X])^(m+2)*W) :
    ∃ U : L[X],X*U=taylor x P-C y ∧ V.eval U≠0 ∧
      m+commonEvalOrder V W U=rootMultiplicity x (h.eval P) := by
  obtain ⟨U,sec,eq,dvd⟩ := pure_opening_evaluation m f h V W P x y fit root dv dw
  have vn : V.eval U≠0 := by
    intro h0
    rw [h0,mul_zero] at eq
    exact nz ((taylorEquiv x).injective (by simpa using eq.symm))
  have er (j : ℕ) : j≤ commonEvalOrder V W U ↔ j+m≤ rootMultiplicity x (h.eval P) := by
    rw [commonEvalOrder_powers V W U vn,show j+m=m+j by omega,le_rootMultiplicity_iff nz,
      ←taylor_power_dvd,←eq,pow_add]
    rw [mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
    exact ⟨fun ⟨h,_⟩ => h,fun h => ⟨h,h.trans dvd⟩⟩
  have lo := (er (commonEvalOrder V W U)).mp le_rfl
  have hi : rootMultiplicity x (h.eval P)≤ m+commonEvalOrder V W U := by
    by_contra! g
    exact (Nat.not_succ_le_self _) ((er (commonEvalOrder V W U+1)).mpr (by omega))
  exact ⟨U,sec,vn,by omega⟩

theorem finite_third_chart [Infinite L] (B : ℕ) (f h : BiPoly L) (x y : L)
    (fc : f.natDegree≤5) (hc : h.natDegree=4)
    (rn : resultant f h 5 4≠0)
    (ho : OrdinaryOrder (shiftBi x y h) 5)
    (he : ¬OrdinaryOrder (shiftBi x y h) 6)
    (ko : OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 7) :
    ∃ E : ChartEvents (taylor x (resultant f h 5 4)) 29,
      (∀ e∈E.entries,1< e.1.length) ∧ ∀ P : L[X],
      P.eval x=y → h.eval P≠0 → f.eval P=h.eval P*P.derivative →
      rootMultiplicity x (h.eval P)≤ B →
      eventReward E.entries (taylor x P)+5=rootMultiplicity x (h.eval P) := by
  let sf := shiftBi x y f
  let sh := shiftBi x y h
  obtain ⟨V,dv⟩ := blow_divisible sh 5 ho
  obtain ⟨W,dw⟩ := blow_divisible (corrected sf sh) 7 ko
  have hs : sh.natDegree=4 := (shift_degree h x y).trans hc
  have resEq : (X:L[X])^29*resultant V W 4 5=taylor x (resultant f h 5 4) := by
    rw [third_opening_resultant sf sh V W hs.le dv dw]
    change resultant (shiftBi x y h) (shiftBi x y f) 4 5=_
    rw [shift_resultant_exact_left h f x y 4 5 hc fc]
    have sw : resultant h f 4 5 = resultant f h 5 4 := by
      simpa only [show (-1 : L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using resultant_comm h f 4 5
    rw [sw]
    simp [taylor_apply,add_comm]
  have resn : resultant V W 4 5≠0 := by
    intro z
    rw [z,mul_zero] at resEq
    exact rn ((taylorEquiv x).injective (by simpa using resEq.symm))
  have vn : V≠0 := by
    intro hz
    apply resn
    rw [hz,resultant_zero_left]
    simp
  have wn : W≠0 := by
    intro hz
    apply resn
    rw [hz,resultant_zero_right]
    simp
  have blow_le (q : BiPoly L) : (blow q).natDegree≤ q.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [blow_coeff,coeff_eq_zero_of_natDegree_lt hj,mul_zero]
  have vD : V.natDegree≤4 := by
    have e := (blow_le sh).trans hs.le
    rw [dv,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) vn,natDegree_pow,natDegree_C,
      mul_zero,zero_add] at e
    exact e
  have wD : W.natDegree≤5 := by
    have fw : (corrected sf sh).natDegree≤5 := by
      unfold corrected
      apply (natDegree_add_le _ _).trans
      apply max_le
      · exact (natDegree_C_mul_le _ _).trans ((shift_degree f x y).le.trans fc)
      · have t := natDegree_mul_le (p := (X : BiPoly L)) (q := sh)
        rw [natDegree_X,hs] at t
        exact t
    have bw := (blow_le _).trans fw
    rw [dw,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) wn,natDegree_pow,natDegree_C,
      mul_zero,zero_add] at bw
    exact bw
  have vr : residue V≠0 := reduced_nonzero_of_exact _ _ _ ho he dv
  obtain ⟨R⟩ := local_receipt B V W 4 5 (by decide) (by decide) vD wD vn wn (Or.inl vr)
  let entries := R.events.map (fun e => (y::e.1,e.2))
  have pos (e : Event L) (he : e∈entries) : 1< e.1.length := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    have len := List.length_pos_iff.mpr (R.nonemptyKey _ hj)
    simpa only [List.length_cons] using Nat.succ_lt_succ len
  refine ⟨⟨entries,?_,?_,?_,?_,?_⟩,pos,?_⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {a b} ne eq => ne (List.cons.inj eq).2) R.distinct
  · intro e he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    exact R.positive j hj
  · intro e he z
    have t := pos e he
    rw [z,List.length_nil] at t
    omega
  · change X^(29+eventCost entries)∣_
    have e : eventCost entries=eventCost R.events := by simp [eventCost,entries,List.map_map,Function.comp_def]
    rw [e,pow_add,←resEq]
    exact mul_dvd_mul dvd_rfl R.spend
  · intro j hj
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hj
    exact (R.weightUpper e hm).trans (by decide)
  · intro P fit hn graph bd
    obtain ⟨U,sec,un,ord⟩ := pure_opening_reward 5 f h V W P x y fit graph hn dv dw
    have cut : commonEvalOrder V W U≤ B := by omega
    have pp : taylor x P=C y+X*U := by rw [sec]; ring
    change eventReward entries (taylor x P)+_ = _
    rw [prepended_event_reward _ _ _ _ pp,R.earn _ un cut]
    omega

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixThirdChart6407

-- merged module PrefixTangent6407
section Merged_PrefixTangent6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
local notation (priority := high) "X" => Polynomial.X

variable {L : Type*} [Field L] [CharP L 2]

theorem residual_coefficient (p q : BiPoly L) (m j : ℕ) (jm : j≤ m)
    (eq : blow p=C (X:L[X])^m*q) :
    (residue q).coeff j=(p.coeff j).coeff (m-j) := by
  have eqn := congrArg (fun p : BiPoly L => p.coeff j) eq
  simp only [blow_coeff,←C_pow,coeff_C_mul] at eqn
  have pows : (X:L[X])^j*(p.coeff j)=(X:L[X])^j*(X^(m-j)*(q.coeff j)) := by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le jm]
    exact eqn
  have e := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) pows
  have ce := congrArg (fun q : L[X] => q.coeff (m-j)) e
  have ec : ((X:L[X])^(m-j)*q.coeff j).coeff (m-j)=(q.coeff j).coeff 0 := by
    simpa only [zero_add] using coeff_X_pow_mul (q.coeff j) (m-j) 0
  rw [ec] at ce
  rw [residue,coeff_map]
  exact (coeff_zero_eq_eval_zero _).symm.trans ce.symm

theorem residual_even (p q : BiPoly L) (m : ℕ)
    (zero : ∀ j,j%2=1 → j≤ m → (p.coeff j).coeff (m-j)=0)
    (eq : blow p=C (X:L[X])^m*q) :
    ∀ j,j%2=1 → (residue q).coeff j=0 := by
  intro j e
  by_cases h : j≤ m
  · rw [residual_coefficient p q m j h eq,zero j e h]
  · exact coeff_eq_zero_of_natDegree_lt ((reduced_degree_le _ _ _ eq).trans_lt (by omega))

private theorem parity_sum_nonzero (a b : L[X])
    (ae : ∀ i,i%2=1 → a.coeff i=0)
    (be : ∀ i,i%2=1 → b.coeff i=0) (nz : a≠0 ∨ b≠0) :
    a+X*b≠0 := by
  intro z
  have eb (i : ℕ) : b.coeff i=0 := by
    by_cases odd : i%2=1
    · exact be i odd
    · have e := congrArg (fun p : L[X] => p.coeff (i+1)) z
      rw [coeff_add,coeff_X_mul,coeff_zero,ae _ (by omega),zero_add] at e
      exact e
  have hb : b=0 := Polynomial.ext fun i => (eb i).trans (coeff_zero _).symm
  rw [hb,mul_zero,add_zero] at z
  exact nz.elim (fun n => n z) (fun n => n hb)

/-- The nonzero degree-≤m+1 polynomial defining all fitting tangent
slopes when a raw site has even common order m. -/
theorem fitting_tangent_polynomial (m : ℕ) (f h v w : BiPoly L) (x y : L)
    (dv : blow (shiftBi x y f)=C (X:L[X])^m*v)
    (dw : blow (shiftBi x y h)=C (X:L[X])^m*w)
    (ve : ∀ i,i%2=1 → (residue v).coeff i=0)
    (we : ∀ i,i%2=1 → (residue w).coeff i=0)
    (primitive : residue v≠0 ∨ residue w≠0) :
    ∃ G : L[X],G≠0 ∧ G.natDegree≤ m+1 ∧ ∀ P : L[X],
      P.eval x=y → f.eval P=h.eval P*P.derivative →
      G.eval ((taylor x P).coeff 1)=0 := by
  let G := residue v+X*residue w
  refine ⟨G,parity_sum_nonzero _ _ ve we primitive,?_,?_⟩
  · apply (natDegree_add_le _ _).trans
    have u := reduced_degree_le _ _ _ dv
    have v := reduced_degree_le _ _ _ dw
    have t := natDegree_mul_le (p := (X:L[X])) (q := residue w)
    rw [natDegree_X] at t
    exact max_le (by omega) (t.trans (by omega))
  · intro P fit eq
    have candidate : (taylor x P-C y).eval 0=0 := by simp [taylor_eval,fit]
    obtain ⟨U,u⟩ := X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using candidate)
    have q (a b : BiPoly L) (d : blow (shiftBi x y a)=C (X:L[X])^m*b) :
        (X:L[X])^m*b.eval U=taylor x (a.eval P) := by
      have e : (C (X:L[X])*X : BiPoly L).eval U=taylor x P-C y := by
        rw [eval_mul,eval_C,eval_X]
        exact u.symm
      have t := congrArg (fun a : BiPoly L => a.eval U) d
      simp only [blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,shifted_eval] at t
      exact t.symm
    have order : v.eval U=w.eval U*(taylor x P).derivative := by
      apply mul_left_cancel₀ (pow_ne_zero m X_ne_zero)
      rw [←mul_assoc,q _ _ dv,q _ _ dw,eq,taylor_mul,taylor_derivative]
    have J := congrArg (eval (0:L)) order
    have der : (taylor x P).derivative.eval 0=(taylor x P).coeff 1 := by
      rw [←coeff_zero_eq_eval_zero,coeff_derivative]
      simp
    rw [eval_residue v U,eval_mul,eval_residue w U,der] at J
    have first : U.eval 0=(taylor x P).coeff 1 := by
      have E := congrArg (fun p : L[X] => p.coeff 1) u
      rw [coeff_sub,coeff_C] at E
      have ed : (X*U).coeff 1=U.coeff 0 := by simpa only [Nat.zero_add] using coeff_X_mul U 0
      rw [if_neg (by decide : (1:ℕ)≠0),sub_zero,ed,coeff_zero_eq_eval_zero] at E
      exact E.symm
    rw [first] at J
    simp only [G,eval_add,eval_mul,eval_X,J,mul_comm ((taylor x P).coeff 1),
      CharTwo.add_self_eq_zero]

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixTangent6407

-- merged module PrefixNativeTangent6407
section Merged_PrefixNativeTangent6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6407Table4Common B6401ContactKerD B6401KerDOrders
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem native_shift_slope_parity (D : KerD45Data) (i : I) (j : ℕ) (odd : j%2=1) :
    (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff j=0 := by
  rw [D.shiftBi_f1_eq,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k _
  rw [coeff_C_mul_X_pow,if_neg (by omega)]

theorem native_shift_constant_parity (D : KerD45Data) (i : I) (a b : ℕ)
    (oa : a%2=1) (ob : b%2=1) :
    ((shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0).coeff b).coeff a=0 := by
  rw [D.shiftBi_f0_eq,finsetSum_coeff,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),zero_add]
  split_ifs
  · rw [←expand_eq_comp_X_pow,coeff_expand (by decide : 0<2)]
    have no : ¬2∣a := by
      intro d
      have e := Nat.mod_eq_zero_of_dvd d
      omega
    rw [if_neg no]
  · simp


end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixNativeTangent6407

-- merged module PrefixExactOrder6407
section Merged_PrefixExactOrder6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401QuotInterp B6401KerDOrders B6407Table4Common
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

section Common
variable {L : Type*} [CommRing L] [CharP L 2]

private def weighed (Q : LocalPoly L) (m : ℕ) : Prop :=
  ∀ i j,i+2*j< m → twCoeff Q i j=0

private theorem weighed_zero (Q : LocalPoly L) : weighed Q 0 :=
  fun _ _ h => False.elim (by omega)

private theorem weighed_mono {Q : LocalPoly L} {m n : ℕ} (le : m≤ n) (h : weighed Q n) :
    weighed Q m := fun _ _ k => h _ _ (k.trans_le le)

private theorem weighed_add {f g : LocalPoly L} {m : ℕ} (hf : weighed f m) (hg : weighed g m) :
    weighed (f+g) m := by
  intro i j q
  have a := hf i j q
  have b := hg i j q
  unfold twCoeff at a b ⊢
  simp [a,b]

private theorem weighed_mul {f g : LocalPoly L} {m n : ℕ} (hf : weighed f m) (hg : weighed g n) :
    weighed (f*g) (m+n) := by
  intro i j q
  unfold twCoeff
  rw [coeff_mul,finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro a ha
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro b hb
  have x := Finset.mem_antidiagonal.mp ha
  have y := Finset.mem_antidiagonal.mp hb
  by_cases h : a.1+2*b.1< m
  · have z := hf a.1 b.1 h
    unfold twCoeff at z
    rw [z,zero_mul]
  · have z := hg a.2 b.2 (by omega)
    unfold twCoeff at z
    rw [z,mul_zero]

private theorem weighed_pow {f : LocalPoly L} {n : ℕ} (h : weighed f n) (m : ℕ) :
    weighed (f^m) (n*m) := by
  induction m with
  | zero => simpa using weighed_zero (1:LocalPoly L)
  | succ m ih => simpa only [pow_succ,Nat.mul_succ] using weighed_mul ih h

private theorem weighed_sum {J : Type*} (s : Finset J) (m : ℕ) (f : J→ LocalPoly L)
    (each : ∀ j∈s,weighed (f j) m) : weighed (∑ j∈s,f j) m := by
  intro i j ij
  unfold twCoeff
  rw [finsetSum_coeff,finsetSum_coeff]
  exact Finset.sum_eq_zero fun r hr => each r hr i j ij

private noncomputable def locScalar : L→+*LocalPoly L :=
  Polynomial.C.comp (Polynomial.C.comp Polynomial.C)

private noncomputable def locBase (x : L) : L[X]→+*LocalPoly L :=
  eval₂RingHom locScalar (locC x+locT)

private noncomputable def locBi (x y : L) : BiPoly L→+*LocalPoly L :=
  eval₂RingHom (locBase x) (locC y+(locW+locT*locR))

private noncomputable def locContact (x y : L) : ContactPoly L→+*LocalPoly L :=
  eval₂RingHom (locBi x y) locR

private theorem local_expansion (x y : L) {w W : ℕ} (fc : KerDIdx w W 1→ L) :
    expand _ 2 (∑ e,locC (fc e)*kerDLocalPoly x y e.val)=
      locContact x y (∑ e,cC (fc e)*kerDBasisPoly e.val) := by
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  have t : (expand (L[X][X]) 2 (locT : LocalPoly L))=locT^2 := by simp [locT]
  have u :
      (expand (L[X][X]) 2 (localU : LocalPoly L))=(locW+locT*locR)^2 := by
    unfold localU
    have z : (2:LocalPoly L)=0 := CharTwo.two_eq_zero
    simp only [map_add,map_mul,map_pow,locW,locR,locT,expand_C,expand_X]
    linear_combination -(C (Polynomial.X:L[X][X])*X*C (C Polynomial.X))*z
  unfold kerDLocalPoly kerDBasisPoly
  simp only [map_mul,map_pow,map_add,u,t,locT,locW,locR,locC,expand_C,expand_X]
  simp [locContact,locBi,locBase,locScalar,cC,cX,cY,cR,locC,locR,locW,locT,
    map_mul,map_pow,map_add,CharTwo.add_self_eq_zero]
  have reduction (r s z u v : LocalPoly L) :
      u+(v+r*s)+(z+s)*r=u+z*r+v := by
    have z : (2:LocalPoly L)=0 := CharTwo.two_eq_zero
    linear_combination r*s*z
  rw [reduction]
  try simp only [CharTwo.add_sq]
  ring_nf
  simp [CharTwo.two_eq_zero]
  ring

private theorem locBi_shift (x y : L) (p : BiPoly L) :
    locBi x y p=locBi 0 0 (shiftBi x y p) := by
  have e₀ : locBase x=(locBase 0).comp (compRingHom (C x+X)) := by
    ext <;> simp [locBase,locScalar,locC,locT]
  let m : BiPoly L→+*BiPoly L := (compRingHom (C (C y)+X)).comp
    (mapRingHom (compRingHom (C x+X)))
  have e : locBi x y=(locBi 0 0).comp m := by
    ext <;> simp [locBi,locBase,locScalar,locC,locW,locT,locR,m,Dvd.dvd]
  change locBi x y p=(locBi 0 0).comp m p
  rw [e]

private theorem map_locContact {M : Type*} [CommRing M] (ι : L→+*M)
    (x y : L) (P : ContactPoly L) :
    B6407MixedRegular.mapCPoly ι (locContact x y P)=
      locContact (ι x) (ι y) (B6407MixedRegular.mapCPoly ι P) := by
  let phi := B6407MixedRegular.mapCPoly ι
  have e : phi.comp (locContact x y) = (locContact (ι x) (ι y)).comp phi := by
    ext <;> simp [phi,B6407MixedRegular.mapCPoly,locContact,locBi,locBase,locScalar,
      locC,locR,locT,locW,map_mul,map_add]
  exact congrArg (fun g : ContactPoly L→+*ContactPoly M => g P) e

/-- Exact localization commutes with a constant seed lift. -/
theorem local_constant_lift {w W : ℕ} (x y : L)
    (f0 : KerDIdx w W 1→ L) (f1 : KerDIdx w W 1 → Polynomial L)
    (h :
      (∑ e,cC (f1 e)*kerDBasisPoly e.val)=
        B6407MixedRegular.mapCPoly Polynomial.C (∑ e,cC (f0 e)*kerDBasisPoly e.val)) :
    (∑ e,locC (f1 e)*kerDLocalPoly (C x) (C y) e.val)=
      B6407MixedRegular.mapCPoly Polynomial.C (∑ e,locC (f0 e)*kerDLocalPoly x y e.val) := by
  apply Polynomial.expand_injective (R := L[X][X][X]) (by decide : 0<2)
  let local0 := ∑ e,locC (f0 e)*kerDLocalPoly x y e.val
  let local1 := ∑ e,locC (f1 e)*kerDLocalPoly (C x) (C y) e.val
  let factor := ∑ e,cC (f0 e)*kerDBasisPoly e.val
  let factor' := ∑ e,cC (f1 e)*kerDBasisPoly e.val
  let seed : ContactPoly L→+*ContactPoly L[X] :=
    B6407MixedRegular.mapCPoly Polynomial.C
  change expand _ 2 local1=expand _ 2 (seed local0)
  have e : expand _ 2 local1=locContact (C x) (C y) factor' := local_expansion _ _ _
  have e0 : expand _ 2 local0=locContact x y factor := local_expansion _ _ _
  have eq : factor'=seed factor := h
  have M : seed (locContact x y factor)=locContact (C x) (C y) (seed factor) :=
    map_locContact Polynomial.C x y factor
  have inner : seed (expand _ 2 local0)=expand _ 2 (seed local0) :=
    Polynomial.map_expand
  exact e.trans ((congrArg (locContact (C x) (C y)) eq).trans
    (M.symm.trans ((congrArg seed e0.symm).trans inner)))

end Common

section Field
variable {L : Type*} [Field L] [CharP L 2]

private theorem locBi_order (p : BiPoly L) (m : ℕ)
    (low : OrdinaryOrder p m) : weighed (locBi 0 0 p) m := by
  have wtT : weighed (locT : LocalPoly L) 1 := by
    intro i j small
    have hi : i=0 := by omega
    have hj : j=0 := by omega
    subst i
    subst j
    simp [twCoeff,locT]
  have wtW : weighed (locW : LocalPoly L) 1 := by
    intro i j small
    have hi : i=0 := by omega
    have hj : j=0 := by omega
    subst i
    subst j
    simp [twCoeff,locW]
  have wtU : weighed (locW+locT*locR : LocalPoly L) 1 :=
    weighed_add wtW (by simpa using weighed_mul wtT (weighed_zero (locR:LocalPoly L)))
  rw [p.as_sum_range_C_mul_X_pow, map_sum]
  refine weighed_sum _ _ _ (fun j _ => ?_)
  rw [(p.coeff j).as_sum_range_C_mul_X_pow,map_mul]
  have e : locBi 0 0 (C (∑ i ∈ Finset.range ((p.coeff j).natDegree+1),
      C ((p.coeff j).coeff i)*X^i)) =
      ∑ i ∈ Finset.range ((p.coeff j).natDegree+1),
        locC ((p.coeff j).coeff i)*locT^i := by
    simp [locBi,locBase,locScalar,locC,map_sum,map_mul,map_pow]
  rw [e,Finset.sum_mul]
  refine weighed_sum _ _ _ (fun i _ => ?_)
  by_cases test : m ≤ i+j
  · have z := weighed_mul (weighed_zero (locC ((p.coeff j).coeff i)))
      (weighed_pow wtT i)
    have z' := weighed_mul z (weighed_pow wtU j)
    have h : locBi 0 0 (X^j : BiPoly L) = (locW+locT*locR)^j :=
      by simp [locBi,locC]
    rw [h]
    apply weighed_mono test
    simpa only [one_mul,zero_add] using z'
  · have zero : (p.coeff j).coeff i=0 := low i j (by omega)
    rw [zero]
    simp [locC,zero_mul,weighed,twCoeff]

/-- Ordinary coefficient vanishing on both shifted inputs upgrades the
native contact order. This detects the exact raw common multiplicity. -/
theorem native_order_converse (x y : L) {w W k : ℕ} (fc : KerDIdx w W 1→ L)
    (f h : BiPoly L)
    (shape : (∑ e,cC (fc e)*kerDBasisPoly e.val)=(C f+C h*X : ContactPoly L))
    (fo : OrdinaryOrder (shiftBi x y f) (2*k+1))
    (ho : OrdinaryOrder (shiftBi x y h) (2*k+1)) :
    twOrdGE (∑ e,locC (fc e)*kerDLocalPoly x y e.val) (k+1) := by
  let A := ∑ e,locC (fc e)*kerDLocalPoly x y e.val
  have relation : expand (L[X][X]) 2 A=locBi x y f+locBi x y h*locR := by
    have e := local_expansion x y fc
    rw [shape,map_add,map_mul] at e
    simpa [A,locContact] using e
  have e : weighed (expand (L[X][X]) 2 A) (2*k+1) := by
    rw [relation,locBi_shift x y f,locBi_shift x y h]
    apply weighed_add (locBi_order _ _ fo)
    simpa using weighed_mul (locBi_order _ _ ho) (weighed_zero (locR:LocalPoly L))
  intro i j small
  have z := e (2*i) j (by omega)
  unfold twCoeff at z ⊢
  change ((expand (L[X][X]) 2 A).coeff (2*i)).coeff j=0 at z
  rw [coeff_expand_mul' (by decide : 0<2)] at z
  exact z

end Field
end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixExactOrder6407
end UnitOfPrefixExactOrder6407

-- Source unit PrefixThirdNative6407.lean
section UnitOfPrefixThirdNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6407Table4Common B6401ContactKerD B6401KerDOrders
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-- The two odd coefficient positions share the same native kernel-D
coefficient. At order three this is the top coefficient of the nonzero
slope-free fibre. -/
theorem native_pure_third_coefficient (D : KerD45Data) (i : I) :
    ((shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff 4).coeff 1 =
      ((shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0).coeff 5).coeff 0 := by
  rw [D.shiftBi_f1_eq,D.shiftBi_f0_eq,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
  norm_num
  have one (p : K[X]) : (X*p).coeff 1=p.coeff 0 := by
    simpa only [Nat.zero_add] using (coeff_X_mul p 0)
  have even (p : K[X]) : (p.comp (X^2)).coeff 1=0 := by
    rw [←expand_eq_comp_X_pow,coeff_expand (by decide : 0<2)]
    simp
  exact even _

theorem native_third_orders (D : KerD45Data) (i : I) (three : D.k i=3)
    (nz : ((shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0).coeff 5).coeff 0≠0) :
    let f := shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0
    let h := shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1
    OrdinaryOrder h 5 ∧ ¬OrdinaryOrder h 6 ∧ OrdinaryOrder (corrected f h) 7 := by
  refine ⟨?_,?_,?_⟩
  · intro u v b
    exact (D.local_biMult_f0_f1 i).2 u v (by rw [three]; exact b)
  · intro ord
    exact nz ((native_pure_third_coefficient D i).symm.trans (ord 1 4 (by decide)))
  · simpa only [three,show (2*3+1:ℕ)=7 by decide] using corrected_order_of_native_at D i

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixThirdNative6407

-- Source unit PrefixRawProfile6407.lean
section UnitOfPrefixRawProfile6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401QuotInterp B6401KerDOrders B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor B6402PrimarySystem B6407MixedRegular B6401FactorBound
open B6407HybridP64 (linePow)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

theorem shifted_fibre {M : Type*} [Field M] [CharP M 2] (p : BiPoly M) (x y : M) :
    residue (shiftBi x y p)=taylor y (p.map (evalRingHom x)) := by
  unfold residue shiftBi
  rw [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_map]
  have eq : (evalRingHom (0:M)).comp (compRingHom (C x+X))=evalRingHom x := by
    apply RingHom.ext
    intro q
    change (q.comp (C x+X)).eval 0=q.eval x
    simp [eval_comp]
  rw [eq]
  simp [taylor_apply,add_comm]

theorem third_native_pure (D : KerD45Data) (i : I) (three : D.k i=3)
    (ir : Irreducible (C D.f0+C D.f1*X : ContactPoly K)) :
    let sf := shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0
    let sh := shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1
    OrdinaryOrder sh 5 ∧ ¬OrdinaryOrder sh 6 ∧ OrdinaryOrder (corrected sf sh) 7 := by
  intro sf sh
  have raw := D.local_biMult_f0_f1 i
  have h1 (a b : ℕ) (ab : a+b<5) : (sh.coeff b).coeff a=0 :=
    raw.2 a b (by rw [three]; exact ab)
  have f0 (a b : ℕ) (ab : a+b<5) : (sf.coeff b).coeff a=0 :=
    raw.1 a b (by rw [three]; exact ab)
  have hcap : sh.natDegree≤4 := (shift_degree _ _ _).le.trans D.f1_natDegree_eq.le
  have fcap : sf.natDegree≤5 := (shift_degree _ _ _).le.trans D.f0_natDegree_le
  have zero : residue sh=0 := by
    apply Polynomial.ext
    intro j
    rw [residue,coeff_map,coeff_zero]
    change (sh.coeff j).eval 0=0
    by_cases jsmall : j<5
    · rw [←coeff_zero_eq_eval_zero,h1 0 j (by omega)]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
  have hne : D.f1≠0 := by
    intro z
    have b := D.f1_natDegree_eq
    rw [z,natDegree_zero] at b
    omega
  have fs : residue sf≠0 := by
    intro e
    have both := primitive_finite_fibre D.f0 D.f1 hne ir (BinaryIRSProfile.domain i)
    have h := zero
    unfold sf at e
    unfold sh at h
    rw [shifted_fibre] at e h
    have ze := (taylorEquiv (D.y i)).injective (by simpa using e)
    have zh := (taylorEquiv (D.y i)).injective (by simpa using h)
    exact both.elim (fun v => v ze) (fun v => v zh)
  have sz : (sf.coeff 5).coeff 0≠0 := by
    intro s0
    apply fs
    apply Polynomial.ext
    intro j
    rw [residue,coeff_map,coeff_zero]
    change (sf.coeff j).eval 0=0
    by_cases h5 : j=5
    · rwa [h5,←coeff_zero_eq_eval_zero]
    by_cases under : j<5
    · rw [←coeff_zero_eq_eval_zero,f0 0 j (by omega)]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
  exact native_third_orders D i three sz

/-- At a positive native order the actual raw root has one of exactly
the two multiplicities used by the elementary nonuniform proof. -/
theorem raw_common_order (D : KerD45Data) (i : I)
    (shape : D.F=(C D.f0+C D.f1*X : ContactPoly K))
    (exactContact : ¬twOrdGE
      (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1))
    (pos : 0< D.k i) :
    let f := shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0
    let h := shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1
    ∃ m, (m=2*D.k i-1 ∨ m=2*D.k i) ∧ OrdinaryOrder f m ∧ OrdinaryOrder h m ∧
      (¬OrdinaryOrder f (m+1) ∨ ¬OrdinaryOrder h (m+1)) := by
  intro f h
  have g := D.local_biMult_f0_f1 i
  have ff : OrdinaryOrder f (2*D.k i-1) := g.1
  have hh : OrdinaryOrder h (2*D.k i-1) := g.2
  have gshape : (∑ e,cC (D.f_coord e)*kerDBasisPoly e.val)=
      (C D.f0+C D.f1*X : ContactPoly K) := by
    rw [←shape,KerD45Data.F]
  by_cases v : OrdinaryOrder f (2*D.k i) ∧ OrdinaryOrder h (2*D.k i)
  · refine ⟨2*D.k i,Or.inr rfl,v.1,v.2,?_⟩
    by_contra! high
    exact exactContact (native_order_converse (BinaryIRSProfile.domain i) (D.y i)
      D.f_coord D.f0 D.f1 gshape high.1 high.2)
  · refine ⟨2*D.k i-1,Or.inl rfl,ff,hh,?_⟩
    have e : 2*D.k i-1+1=2*D.k i := by omega
    rwa [e,←not_and_or]

theorem zero_native_no_raw_root (D : KerD45Data) (i : I) (zero : D.k i=0)
    (shape : D.F=(C D.f0+C D.f1*X : ContactPoly K))
    (exactContact : ¬twOrdGE
      (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)) :
    ¬((residue (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0)).eval 0=0 ∧
      (residue (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1)).eval 0=0) := by
  rintro ⟨f,h⟩
  have gshape : (∑ e,cC (D.f_coord e)*kerDBasisPoly e.val)=
      (C D.f0+C D.f1*X : ContactPoly K) := by
    rw [←shape,KerD45Data.F]
  have fo := (shift_order_one_iff _ 0).mpr f
  have ho := (shift_order_one_iff _ 0).mpr h
  have z (p : BiPoly K) : shiftBi 0 0 p=p := by
    have e : compRingHom (C (0:K)+X)=RingHom.id (K[X]) := by
      apply RingHom.ext
      intro q
      change q.comp (C (0:K)+X)=q
      simp
    unfold shiftBi
    rw [e,Polynomial.map_id]
    simp
  rw [z] at fo ho
  apply exactContact
  rw [zero]
  exact native_order_converse (BinaryIRSProfile.domain i) (D.y i)
    D.f_coord D.f0 D.f1 gshape fo ho

private theorem exact_constant_local {u : I→ K} (f : Model u (fun _=>0) 1)
    (W : ℕ) (weight : W=f.WF) (fc : KerDIdx B6401Params.wY W 1→ K)
    (shape : f.F=mapCPoly C (∑ e,cC (fc e)*kerDBasisPoly e.val))
    (x y : K) (k : ℕ) (exactOrd : ∃ a b,a+b=k ∧
      twCoeff (localized x (C y) f.fc) a b≠0) :
    ¬twOrdGE (∑ e,locC (fc e)*kerDLocalPoly x y e.val) (k+1) := by
  subst W
  intro high
  obtain ⟨a,b,ab,ne⟩ := exactOrd
  have q : (∑ e,cC (f.fc e)*kerDBasisPoly e.val)=
      mapCPoly C (∑ e,cC (fc e)*kerDBasisPoly e.val) := f.eq.symm.trans shape
  have e := local_constant_lift x y fc f.fc q
  unfold localized at ne
  rw [e] at ne
  simp only [twCoeff,mapCPoly,coeff_map,coe_mapRingHom] at ne
  have zero := high a b (by omega)
  unfold twCoeff at zero
  rw [zero,Polynomial.map_zero] at ne
  exact ne rfl

/-- The exact order of a constant scalar model is its native
constant-coefficient contact order. -/
theorem exact_contact_of_model {u : I→ K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (D : KerD45Data)
    (wd : D.W_F=f.WF) (fd : D.F=F₀) (kd : D.k=f.k) (yd : D.y=u) (i : I) :
    ¬twOrdGE (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val)
      (D.k i+1) := by
  apply exact_constant_local f D.W_F wd D.f_coord
  · rw [←KerD45Data.F,fd,lift]
    rfl
  · have y : B6402HybridP64.linePow u (fun _=>0) 1 i=C (D.y i) := by
      rw [yd]
      simp [B6402HybridP64.linePow]
    have e := f.exactOrd i
    rwa [←y,kd]

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixRawProfile6407
