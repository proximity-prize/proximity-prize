import ProximityPrize.SubmissionBinaryLower.HomogeneousShearProper6407
import ProximityPrize.SubmissionBinaryLower.ScaledShearTicketBudget6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousContact6407
import ProximityPrize.SubmissionBinaryLower.RectangularScalarBudget6407
import ProximityPrize.SubmissionBinaryLower.AdaptiveScalar6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousScalar

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ cLiftZ_natDegree)
open B6407HybridP64 (A linePow)
open B6407HardScalarResidual (fits)
open B6402MixedDegree B6407RectangularOrdinate B6407RectangularScalarBudget
open B6402PrimarySystem P64LineOrder B6402RegularSystem
open B6407ScaledShearPullback B6407HomogeneousShear
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index


private theorem lift_degree {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (j : ℕ) : (F₀.coeff j).natDegree=(f.F.coeff j).natDegree := by
  rw [lift,cLiftZ,coeff_map]
  exact (natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _).symm

private theorem lift_regular (F₀ : ContactPoly K) (x : K)
    (a : ((F₀.coeff 1).coeff 4).eval x≠0) : evalXAt ((cLiftZ F₀).coeff 1) x≠0 := by
  intro h
  have eq := congrArg (fun p : Polynomial K[X] => p.coeff 4) h
  have g : (((F₀.coeff 1).coeff 4).map (Polynomial.C : K→+*K[X])).eval (C x)=0 := by
    simpa only [evalXAt,cLiftZ,coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,coeff_zero] using eq
  rw [Polynomial.eval_map_apply] at g
  exact a (Polynomial.C_injective (by simpa only [Polynomial.C_0] using g))

private theorem scalar_count_zero {F : Type*} [Field F] [Fintype F]
    (Q : BiPoly (Polynomial F)) (proper : Q≠0) (weight : P64Found.WtLE (F:=F) 0 0 1 0 Q)
    (E : Finset F) (room : E.card<Fintype.card F) (S : Finset (F[X]))
    (capture : ∀ z∉E,∀ P∈S,BCHKSSubstitutionVanish.triEval Q z P=0) :
    S.card≤Q.natDegree := by
  have zcap (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤0 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n large
    by_contra ne
    have h := weight a j n ne
    simp [show ¬n≤0 by omega] at h
  exact B6402ScalarEquation.count Q proper 0 zcap E (by simpa only [add_zero] using room) S capture

private theorem log_relation (F : ContactPoly K) (lin : F.natDegree≤1)
    (inv : contactDeriv F=0) :
    (F.coeff 0).coeff 5=((F.coeff 1).coeff 4).derivative := by
  have rel := (B6407ScalarSecant.contact_coefficients F lin inv).2
  have hc := congrArg (fun t : BiPoly K => t.coeff 4) rel
  rw [coeff_derivative,coeff_dXPoly] at hc
  have two : (2:K[X])=0 := CharP.cast_eq_zero _ 2
  have four : (4:K[X])=0 := by linear_combination 2*two
  simpa only [show (4:ℕ)+1=5 by decide,Nat.cast_ofNat,four,zero_add,mul_one] using hc

private theorem native_equation {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (two : ∀ i,f.k i=2)
    (site : ∀ i,((F₀.coeff 1).coeff 4).eval (BinaryIRSProfile.domain i)≠0)
    (m s b J W : ℕ) (hs : 1≤s) (hm : 2*m≤J+s) (hb : b≤m)
    (a : K[X]) (an : a≠0) (ab : IsCoprime a a.derivative)
    (rel : a*((F₀.coeff 1).coeff 4).derivative=a.derivative*(F₀.coeff 1).coeff 4)
    (budget : Budget a wY W s J a.natDegree m b (Fintype.card I) F₀)
    (load : W<2*((m-b)*A+b*Fintype.card I)) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤J+4*s ∧
      P64Found.WtLE (F:=K) 0 0 1 0 Q ∧ E.card<Fintype.card K ∧
      ∀ z∉E,∀ P : K[X],P.natDegree≤wY → A≤(fits u P).card →
        evalContact F₀ P=0 → BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  let y (i : I) := C (u i)
  have ye (i : I) : linePow u (fun _=>0) 1 i=y i := by simp [y,B6407HybridP64.linePow]
  have ord (i : I) : twOrdGE (localized (BinaryIRSProfile.domain i) (y i) f.fc) 2 := by
    rw [←ye i,←two i]
    exact f.ord i
  have exactOrd (i : I) : ∃ k l,k+l=2 ∧ twCoeff (localized (BinaryIRSProfile.domain i) (y i) f.fc) k l≠0 := by
    rw [←ye i,←two i]
    exact f.exactOrd i
  have h0 : mixed 0 f.F=0 := by
    have t : tilt 0 f.F=f.F := by simp [tilt,slopeScale]
    rw [mixed,t,lift]
    exact B6402ScalarLift.constant_height F₀
  have sl : F₀.natDegree=1 := by simpa only [lift,cLiftZ_natDegree] using f.slope
  have fd : contactDeriv F₀=0 := by
    have sp : evalZContact f.F 0=F₀ := by rw [lift,evalZContact_cLiftZ]
    rw [←sp,←B6401Main.evalZContact_contactDeriv,f.invariant]
    simp [evalZContact]
  have fdeg := (lift_degree F₀ f lift 0).le.trans (f.degree 0)
  have hdeg := (lift_degree F₀ f lift 1).trans f.quartic
  have cap := changedOrdinate_factor sl fdeg hdeg (log_relation F₀ sl.le fd) a an rel
  have fn : F₀≠0 := by
    intro hz
    rw [hz,natDegree_zero] at sl
    exact (by decide : (0:ℕ)≠1) sl
  have reg (i : I) : evalXAt ((cLiftZ F₀).coeff 1) (BinaryIRSProfile.domain i)≠0 :=
    lift_regular F₀ _ (site i)
  have heq : cLiftZ F₀=∑ e,cC (f.fc e)*kerDBasisPoly e.1 := lift ▸ f.eq
  have height : mixed 0 (cLiftZ F₀)≤0 := lift ▸ h0.le
  obtain ⟨uc,v,out,pri,extra⟩ := interpolate_homogeneous (w:=wY) (W:=W) (WF:=f.WF)
    (s:=s) (m:=m) (b:=b) (J:=J)
    (by decide) hs a an ab BinaryIRSProfile.domain y
    (fun i => (natDegree_C (u i)).le) f.fc F₀ heq height sl fn fd cap
    ord exactOrd hm hb budget
  have irr : Irreducible (cLiftZ F₀) := lift ▸ f.irreducible
  have irrK : Irreducible (liftCRat (cLiftZ F₀)) := lift ▸ f.lifted
  obtain ⟨hp,hq⟩ := proper_homogeneous (by decide : 1<wY) a an ab F₀ irr irrK sl cap uc out
  have slZ : (cLiftZ F₀).natDegree=1 := by rw [cLiftZ_natDegree,sl]
  obtain ⟨G,E,proper,gz,cap,eps,all⟩ := B6407RectangularRegular.equation_from_solution
    (w:=wY) (W:=W) (WF:=f.WF) (s:=s) (q:=0) (T:=0) (H:=0) (m:=m) (b:=b) (J:=J)
    (by decide) hs hb BinaryIRSProfile.domain y f.fc (cLiftZ F₀)
    heq height irr slZ (lift ▸ f.invariant) (lift ▸ f.quartic) ord reg
    (shearNativeLM a wY W s J uc) v hp hq pri extra
  let Q : BiPoly (Polynomial K) := resultant (cLiftZ F₀) G 1 s
  have wQ : P64Found.WtLE (F:=K) 0 0 1 0 Q :=
    B6402RegularSystem.resultant_weight (cLiftZ F₀) G 0 0 0 s height gz
  have room : E.card<Fintype.card K := by
    have e : E.card≤0 := eps.trans (by simp)
    rw [BF64.card_ext3]
    exact e.trans_lt (by decide +kernel)
  refine ⟨Q,E,proper,cap,wQ,room,?_⟩
  intro z hz P pd pa root
  apply all z hz P (fits u P) pd
  · intro i; simp only [fits,Finset.mem_filter,Finset.mem_univ,true_and,y,eval_C]
  · rw [evalZContact_cLiftZ]
    exact root
  · exact load.trans_le
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left (m-b) pa) _))

/-- Native scalar list bound for a checked homogeneous-shear dimension ticket. -/
theorem list_of_ticket {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (two : ∀ i,f.k i=2)
    (site : ∀ i,((F₀.coeff 1).coeff 4).eval (BinaryIRSProfile.domain i)≠0)
    (m s b J W : ℕ) (hs : 1≤s) (hm : 2*m≤J+s) (hb : b≤m)
    (budget : let a := denominator ((F₀.coeff 1).coeff 4)
      Budget a wY W s J a.natDegree m b (Fintype.card I) F₀)
    (load : W<2*((m-b)*A+b*Fintype.card I))
    (S : Finset (K[X])) (pd : ∀ P∈S,P.natDegree≤wY)
    (pa : ∀ P∈S,A≤(fits u P).card) (root : ∀ P∈S,evalContact F₀ P=0) :
    S.card≤J+4*s := by
  let c := (F₀.coeff 1).coeff 4
  have cn : c≠0 := by
    intro z
    have h := site (0 : I)
    exact h (by change c.eval _=0; simp [z])
  obtain ⟨an,rel⟩ := denominator_nonzero_and_relation c cn
  have ab := reduced_coprime c cn
  obtain ⟨Q,E,proper,cap,weight,room,all⟩ :=
    native_equation F₀ f lift two site m s b J W hs hm hb
      (denominator c) an ab rel budget load
  have good (z : K) (hz : z∉E) (P : K[X]) (hP : P∈S) : BCHKSSubstitutionVanish.triEval Q z P=0 :=
    all z hz P (pd P hP) (pa P hP) (root P hP)
  exact (scalar_count_zero (F:=K) Q proper weight E room S good).trans cap

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousScalar
