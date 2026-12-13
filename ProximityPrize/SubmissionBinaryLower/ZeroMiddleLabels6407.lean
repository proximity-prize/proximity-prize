import ProximityPrize.SubmissionBinaryLower.QuarticPencil6407
import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
import ProximityPrize.SubmissionBinaryLower.LabelAlphabet6407
import ProximityPrize.SubmissionBinaryLower.GradedShearNativeFactor6407
import ProximityPrize.SubmissionBinaryLower.RegularExceptions
import ProximityPrize.SubmissionBinaryLower.ExteriorNativeContent6407
import ProximityPrize.SubmissionBinaryLower.UniformEscape6407
set_option Elab.async false

-- merged module ZeroMiddleNative6407
section Merged_ZeroMiddleNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401ResLineOrd B6401KerDOrders B6401QuotInterp B6402PrimarySystem B6402HardFactor
open B6407GradedShear
open B6407HybridP64 (A linePow)
open P64LineOrder
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "R" => Polynomial K
local notation (priority := high) "X" => Polynomial.X

def ZeroMiddle {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  (f.F.coeff 1).coeff 2=0

theorem slope_form {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (mid : ZeroMiddle f) :
    f.F.coeff 1=monomial 4 ((f.F.coeff 1).coeff 4)+C ((f.F.coeff 1).coeff 0) := by
  have hf2 : f.F.coeff 2=0 := coeff_eq_zero_of_natDegree_lt (by rw [f.slope]; decide)
  have dz : dXBi (0 : BiPoly (Polynomial K))=0 := by
    ext j
    simp [coeff_dXBi]
  have df1 : (f.F.coeff 1).derivative=0 := by
    have h := congrArg (fun g : ContactPoly (Polynomial K) => g.coeff 2) f.invariant
    simpa [coeff_contactDeriv,hf2,dz] using h
  have c1 := congrArg (fun p : BiPoly R => p.coeff 0) df1
  have c3 := congrArg (fun p : BiPoly R => p.coeff 2) df1
  have three : (3:R[X])=1 := by
    rw [show (3:R[X])=2+1 by norm_num,CharTwo.two_eq_zero,zero_add]
  have odd₁ : (f.F.coeff 1).coeff 1=0 := by simpa [coeff_derivative] using c1
  have odd₃ : (f.F.coeff 1).coeff 3=0 := by
    simpa [coeff_derivative,three,CharTwo.two_eq_zero] using c3
  have mid' : (f.F.coeff 1).coeff 2=0 := mid
  apply Polynomial.ext
  intro j
  by_cases h : 4<j
  · have hz : (f.F.coeff 1).coeff j=0 := coeff_eq_zero_of_natDegree_lt (f.quartic.symm ▸ h)
    rw [hz,coeff_add,coeff_monomial,Finsupp.single_apply,if_neg (by omega : 4≠j),
      coeff_C,if_neg (by omega : j≠0),zero_add]
  · interval_cases j <;> simp [odd₁,odd₃,mid']

private theorem shifted_constant {L : Type*} [Field L] (p : BiPoly (Polynomial L))
    (x : L) (y : L[X]) :
    (p.eval (C y)).comp (X+C (C x))=(lineShift p x y).coeff 0 := by
  change _=((p.comp (X+C (C y))).map (compRingHom (X+C (C x)))).coeff 0
  rw [coeff_map,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add]
  rfl

private theorem cube_from_shift (p : R[X]) (x : K)
    (h : ∀ i<3,(p.comp (X+C (C x))).coeff i=0) :
    (X-C (C x))^3∣p := by
  obtain ⟨Q,hQ⟩ := X_pow_dvd_iff.mpr h
  refine ⟨Q.comp (X-C (C x)),?_⟩
  have hb := congrArg (fun f : R[X] => f.comp (X-C (C x))) hQ
  simp only [comp_assoc,add_comp,mul_comp,pow_comp,X_comp,C_comp,sub_add_cancel,comp_X] at hb
  exact hb

theorem local_cube {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (mid : ZeroMiddle f)
    (uniform : ∀ i,f.k i=2) (i : I) :
    (X-C (C (BinaryIRSProfile.domain i)))^3∣
      ((f.F.coeff 1).coeff 4)*(C (linePow u₀ u₁ q i))^4+(f.F.coeff 1).coeff 0 := by
  let x := BinaryIRSProfile.domain i
  let y := linePow u₀ u₁ q i
  have evalForm : (f.F.coeff 1).eval (C y)=
      ((f.F.coeff 1).coeff 4)*(C y)^4+(f.F.coeff 1).coeff 0 := by
    conv_lhs => rw [slope_form f mid]
    simp [eval_monomial,eval_add,eval_C,mul_comm]
  rw [←evalForm]
  apply cube_from_shift
  intro j hj
  rw [shifted_constant]
  have o : twOrdGE (localized x y f.fc) 2 := by rw [←uniform i]; exact f.ord i
  have e := (biOrdGE_sf0_sf1_of_twOrdGE (k:=2) (by decide : 0<wY) x y f.fc o).2 j 0 (by omega)
  rwa [←f.eq] at e

theorem regular_leading {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (mid : ZeroMiddle f)
    (uniform : ∀ i,f.k i=2) (i : I)
    (regular : evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0) :
    ((f.F.coeff 1).coeff 4).eval (C (BinaryIRSProfile.domain i))≠0 := by
  intro ha
  have dv := (pow_dvd_pow (X-C (C (BinaryIRSProfile.domain i)))
    (by decide : 1≤3)).trans (local_cube f mid uniform i)
  rw [pow_one] at dv
  have r := dvd_iff_isRoot.mp dv
  have hc : ((f.F.coeff 1).coeff 0).eval (C (BinaryIRSProfile.domain i))=0 := by
    simpa [IsRoot,eval_add,eval_mul,eval_pow,ha] using r
  apply regular
  rw [slope_form f mid]
  simp [evalXAt,Polynomial.map_add,ha,hc]

theorem spatial_degrees {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    ((f.F.coeff 1).coeff 4).natDegree≤f.WF-(5*wY-1) ∧
    ((f.F.coeff 1).coeff 0).natDegree≤f.WF-(wY-1) := by
  have aux j : ((f.F.coeff 1).coeff j).natDegree≤f.WF-(wY-1+j*wY) := by
    by_cases hz : (f.F.coeff 1).coeff j=0
    · simp [hz]
    have b := (wdeg_le_iff wY f.WF f.F).mp f.fw.le 1 j _
      (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hz)
    omega
  obtain ⟨h₁,h₂⟩ := And.intro (aux 4) (aux 0)
  have ee : wY-1+4*wY=5*wY-1 := by decide
  simpa only [ee,zero_mul,add_zero] using And.intro h₁ h₂

private theorem line_relprime (d : R[X]) (p : (line d d.derivative).IsPrimitive) :
    IsRelPrime d d.derivative := by
  intro e hd hd'
  apply (isPrimitive_iff_isUnit_of_C_dvd.mp p) e
  unfold line
  exact dvd_add (dvd_mul_of_dvd_left (_root_.map_dvd Polynomial.C hd) _) (_root_.map_dvd Polynomial.C hd')

theorem native_reduced_bound {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (wf : f.WF≤5512419) (mid : ZeroMiddle f) (uniform : ∀ i,f.k i=2)
    (regular : ∀ i,evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0) :
    ∃ d e : R[X],IsReduced ((f.F.coeff 1).coeff 4) d ∧ e≠0 ∧
      e∣(f.F.coeff 1).coeff 4 ∧ e∣(f.F.coeff 1).coeff 0 ∧
      3*d.natDegree≤f.WF-(5*wY-1)+2*e.natDegree := by
  classical
  let a := (f.F.coeff 1).coeff 4
  let c := (f.F.coeff 1).coeff 0
  have an : a≠0 := by
    change (f.F.coeff 1).coeff 4≠0
    rw [←f.quartic,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro z
    have t := f.quartic
    rw [z,natDegree_zero] at t
    omega
  letI : NormalizedGCDMonoid R[X] := Classical.choice inferInstance
  obtain ⟨g,d,gn,dn,flat,ad,ade,prim⟩ := exists_primitive_denominator a an
  let x : I↪R := ⟨fun i => C (BinaryIRSProfile.domain i),Polynomial.C_injective.comp BinaryIRSProfile.domain.injective⟩
  let M : R[X] := Ndom.map (Polynomial.C : K→+*R)
  obtain ⟨κ₀,kDeg,hκ₀⟩ := B6407ExteriorNative.locator_operator_coefficient
  let κ : R[X] := κ₀.map (Polynomial.C : K→+*R)
  have hκ : hasseDeriv 2 M=κ*M.derivative := by
    unfold M κ
    rw [hasseDeriv_map,hκ₀,Polynomial.map_mul,derivative_map]
  have dom (i : I) : M.eval (x i)=0 := by
    change (Ndom.map Polynomial.C).eval (C (BinaryIRSProfile.domain i))=0
    rw [eval_map_apply,B6407ExteriorNative.locator_root,map_zero]
  have degree := spatial_degrees f
  have budget : 2*a.natDegree+M.natDegree+c.natDegree<4*Fintype.card I := by
    have b : M.natDegree≤2097152 := natDegree_map_le.trans B6407ExteriorNative.locator_degree.le
    rw [BinaryLargeGap.index_card,show N=2097152 from rfl]
    have w : wY=1048575 := rfl
    change a.natDegree≤_ ∧ c.natDegree≤_ at degree
    omega
  have op := operator_dvd x (linePow u₀ u₁ q) a c M κ hκ (natDegree_map_le.trans kDeg)
    (fun i => local_cube f mid uniform i) dom budget
  have dreg (i : I) : d.eval (x i)≠0 := by
    intro z
    have ne := regular_leading f mid uniform i (regular i)
    change a.eval (x i)≠0 at ne
    exact ne (by rw [ad,eval_mul,z,mul_zero])
  have each (i : I) : IsRelPrime d (X-C (x i)) := by
    exact ((irreducible_X_sub_C (x i)).isRelPrime_iff_not_dvd.mpr
      (fun h => dreg i (dvd_iff_isRoot.mp h))).symm
  have eqM : M=∏ i : I,(X-C (x i)) := by
    unfold M Ndom
    rw [←Polynomial.coe_mapRingHom,map_prod]
    simp [x,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X]
  have away : IsRelPrime d M := by
    rw [eqM]
    have prod (s : Finset I) : IsRelPrime d (∏ i∈s,(X-C (x i))) := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.prod_empty]; exact isRelPrime_one_right
      | insert i s h ih => rw [Finset.prod_insert h]; exact (each i).mul_right ih
    exact prod _
  rw [ad] at op
  obtain ⟨e,en,ed,ec,b⟩ := reduced_bound_of_dvd g d c M gn dn flat (line_relprime d prim) away op
  have ea : e∣a := ed.trans ⟨g,by rw [ad,mul_comm]⟩
  refine ⟨d,e,⟨dn,prim,g,gn,ad,ade⟩,en,ea,ec,?_⟩
  rw [←ad] at b
  change 3*d.natDegree≤a.natDegree+2*e.natDegree at b
  have da : a.natDegree≤f.WF-(5*wY-1) := degree.1
  exact b.trans (Nat.add_le_add_right da (2*e.natDegree))

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle

end Merged_ZeroMiddleNative6407

-- merged module ZeroMiddleWitness6407
section Merged_ZeroMiddleWitness6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401ResLineOrd B6401KerDOrders B6401QuotInterp B6402PrimarySystem B6402HardFactor
open B6407Table4Common B6407Table4Common.KerD45Data
open B6401PointSurplus (evalZContact_sum_kerD twOrdGE_evalZLocal_sum)
open B6401ListAndMCA (evalZBiPoly)
open B6407HybridP64 (A linePow eval_linePow)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def retained_data {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (hi : f.WF≤5872020)
    (z : K) (P : K[X]) (Az : Finset I)
    (deg : P.natDegree≤wY) (many : A≤Az.card)
    (fit : ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (van : evalContact (evalZContact f.F z) P=0)
    (quart : (evalZBiPoly (f.F.coeff 1) z).natDegree=4)
    (res : resultant (evalZBiPoly (f.F.coeff 0) z) (evalZBiPoly (f.F.coeff 1) z) 5 4≠0) :
    {D : KerD45Data // D.W_F=f.WF ∧ D.k=f.k ∧ D.f1=evalZBiPoly (f.F.coeff 1) z ∧ D.P=P ∧ D.Az=Az} := by
  let fc (e : KerDIdx wY f.WF 1) := (f.fc e).eval z
  have eq : evalZContact f.F z=∑ e,cC (fc e)*kerDBasisPoly e.1 := by
    rw [f.eq,evalZContact_sum_kerD]
  have coeff (j : ℕ) : (∑ e,cC (fc e)*kerDBasisPoly e.1).coeff j=evalZBiPoly (f.F.coeff j) z := by
    rw [←eq]
    simp only [evalZContact,evalZBiPoly,coeff_map,Polynomial.coe_mapRingHom]
  let D : KerD45Data := {
    W_F:=f.WF
    hWF_lo:=by have hw : wY=1048575 := rfl; omega
    hWF_hi:=by have hw : wY=1048575 := rfl; omega
    f_coord:=fc
    y:=fun i => u₀ i+z^q*u₁ i
    k:=f.k
    hvan:=fun i => by
      have h := twOrdGE_evalZLocal_sum (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc z (f.ord i)
      simpa only [eval_linePow] using h
    P:=P
    hPdeg:=deg
    Az:=Az
    hAz_card:=many
    hagree:=fit
    hFvan:=by rw [←eq]; exact van
    hf1_deg:=by rw [coeff]; exact quart
    hRes_ne:=by rw [coeff 0,coeff 1]; exact res }
  refine ⟨D,rfl,rfl,?_,rfl,rfl⟩
  unfold KerD45Data.f1 KerD45Data.F
  exact coeff 1

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle

end Merged_ZeroMiddleWitness6407
