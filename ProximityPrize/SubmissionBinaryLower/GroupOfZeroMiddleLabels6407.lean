import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
import ProximityPrize.SubmissionBinaryLower.GradedShearResultant6407
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.QuarticPencil6407
import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearResultant6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalNativeResultant6407

-- Source unit GradedShearNativeFactor6407.lean
section UnitOfGradedShearNativeFactor6407
set_option Elab.async false

-- merged module GradedShearFactor6407
section Merged_GradedShearFactor6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6407HomogeneousShear B6402MixedDegree
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1700000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)

section General
variable {R F : Type*} [CommRing R] [IsDomain R]
  [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]
private noncomputable abbrev loc : R→+*F := algebraMap R F

theorem factor_cap (r : F) (P : PP R) (lin : P.natDegree=1)
    (f0 : (P.coeff 0).natDegree≤5) (f1 : (P.coeff 1).natDegree=4)
    (cancel : loc ((P.coeff 0).coeff 5)+r*loc ((P.coeff 1).coeff 4)=0) :
    (changedOrdinate r P).natDegree=4 := by
  have inject := IsFractionRing.injective R F
  let Q := shift r (baseChange (F:=F) P)
  have eqQ : Q=C ((P.coeff 0).map loc+C r*X*(P.coeff 1).map loc)+
      C ((P.coeff 1).map loc)*X := by
    have shape : baseChange (F:=F) P=C ((P.coeff 0).map loc)+C ((P.coeff 1).map loc)*X := by
      have sl : (baseChange (F:=F) P).natDegree=1 := (baseChange_slope (F:=F) P).trans lin
      apply Polynomial.ext
      intro k
      rcases k with _|(_|k)
      · rw [baseCoeff]
        simp [coeff_mul_X]
      · rw [baseCoeff]
        simp [coeff_mul_X]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : (baseChange (F:=F) P).natDegree< k+2)]
        simp [coeff_mul_X]
    change taylor (C r*X) (baseChange (F:=F) P)=_
    rw [shape]
    simp [taylor_mul,mul_add,C_mul,add_comm,add_left_comm] <;> ring
  have q0 : Q.coeff 0=(P.coeff 0).map loc+C r*X*(P.coeff 1).map loc := by
    rw [eqQ]
    simp [coeff_mul_X]
  have q1 : Q.coeff 1=(P.coeff 1).map loc := by
    rw [eqQ]
    simp [coeff_mul_X]
  have sl : Q.natDegree=1 := by
    change (taylor (C r*X) (baseChange (F:=F) P)).natDegree=1
    rw [natDegree_taylor,baseChange_slope,lin]
  have eq1 : (Q.coeff 1).natDegree=4 := by
    rw [q1,natDegree_map_eq_of_injective inject,f1]
  have h0 : (Q.coeff 0).natDegree≤4 := by
    rw [q0]
    have bd : ((P.coeff 0).map loc+C r*X*(P.coeff 1).map loc).natDegree≤5 := by
      apply (natDegree_add_le _ _).trans
      apply max_le (natDegree_map_le.trans f0)
      rw [mul_assoc]
      apply (natDegree_C_mul_le _ _).trans
      exact natDegree_mul_le.trans (Nat.add_le_add natDegree_X_le (natDegree_map_le.trans f1.le))
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j jh
    by_cases e : j=5
    · subst j
      rw [coeff_add,coeff_map,mul_assoc,coeff_C_mul,show (5:ℕ)=4+1 by decide,coeff_X_mul,coeff_map]
      exact cancel
    · exact coeff_eq_zero_of_natDegree_lt (bd.trans_lt (by omega))
  apply Nat.le_antisymm
  · apply (changedOrdinate_cap r P 4).mpr
    intro k
    change (Q.coeff k).natDegree≤4
    rcases k with _|(_|k)
    · exact h0
    · exact eq1.le
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),natDegree_zero]
      decide
  · have le := (changedOrdinate_cap r P _).mp le_rfl 1
    change (Q.coeff 1).natDegree≤_ at le
    simpa only [eq1] using le


end General

section Native
variable {K : Type*} [Field K] [CharP K 2]

theorem contact_coefficients (F : ContactPoly (Polynomial K)) (linear : F.natDegree≤1)
    (inv : contactDeriv F=0) :
    (F.coeff 1).derivative=0 ∧ (F.coeff 0).derivative=dXPoly (F.coeff 1) := by
  have one := congrArg (fun f : ContactPoly (Polynomial K) => f.coeff 1) inv
  have two := congrArg (fun f : ContactPoly (Polynomial K) => f.coeff 2) inv
  rw [coeff_contactDeriv,coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < 2)] at two
  have hz : (F.coeff 1).derivative=0 := by
    simpa [B6401ContactKerD.dXBi] using two
  refine ⟨hz,?_⟩
  rw [coeff_contactDeriv,coeff_zero] at one
  have same : dXBi (F.coeff 1)=dXPoly (F.coeff 1) := by
    ext j
    rw [coeff_dXBi,coeff_dXPoly]
  simp only [one_ne_zero,if_false,Nat.sub_self,same] at one
  have neg_two (p : BiPoly (Polynomial K)) : -p=p := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [←two_mul]
    have hz : (2 : BiPoly (Polynomial K))=0 := CharP.cast_eq_zero (BiPoly (Polynomial K)) 2
    rw [hz,zero_mul]
  calc
    (F.coeff 0).derivative = -dXPoly (F.coeff 1) := by linear_combination one
    _ = dXPoly (F.coeff 1) := neg_two _


theorem contact_leading (P : ContactPoly (Polynomial K)) (sl : P.natDegree≤1)
    (inv : contactDeriv P=0) : (P.coeff 0).coeff 5=((P.coeff 1).coeff 4).derivative := by
  have e := congrArg (fun p : BiPoly (Polynomial K) => p.coeff 4) (contact_coefficients P sl inv).2
  rw [coeff_derivative,coeff_dXPoly] at e
  have five : (5 : (Polynomial K)[X])=1 := by
    have z : (2 : (Polynomial K)[X])=0 := CharTwo.two_eq_zero
    linear_combination 2*z
  norm_num at e
  rw [five,mul_one] at e
  exact e

end Native

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearFactor6407

-- merged module GradedShearNativeFactor6407
section Merged_GradedShearNativeFactor6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6402MixedDegree
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "R" K => Polynomial (Polynomial K)
local notation "CP" K => ContactPoly (Polynomial K)

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def shearRatio (d : R K) : FractionRing (R K) :=
  algebraMap (R K) (FractionRing (R K)) d.derivative /
  algebraMap (R K) (FractionRing (R K)) d

def IsReduced (a d : R K) : Prop :=
  d≠0 ∧ (line d d.derivative).IsPrimitive ∧
    ∃ g : R K,g≠0 ∧ a=g*d ∧ a.derivative=g*d.derivative

theorem factor_shear_of_reduction (P : CP K) (q w : ℕ)
    (sl : P.natDegree=1) (inv : contactDeriv P=0)
    (f0 : (P.coeff 0).natDegree≤5) (f1 : (P.coeff 1).natDegree=4)
    (d : R K) (reduced : IsReduced ((P.coeff 1).coeff 4) d) :
    (changedOrdinate (shearRatio d) P).natDegree=4 ∧
      d.natDegree+4*w+(w-1)≤ wdeg w P ∧ seedDegree d+5*q≤ mixed q P := by
  let a := (P.coeff 1).coeff 4
  have an : a≠0 := by
    change (P.coeff 1).coeff 4≠0
    rw [←f1,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro z
    rw [z,natDegree_zero] at f1
    contradiction
  obtain ⟨dn,_,g,gn,ad,ae⟩ := reduced
  change a=g*d at ad
  change a.derivative=g*d.derivative at ae
  refine ⟨?_,?_,?_⟩
  · let i := algebraMap (R K) (FractionRing (R K))
    have di : i d≠0 := fun h => dn ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
    have c : i a.derivative=(shearRatio d)*i a := by
      change i a.derivative=(i d.derivative/i d)*i a
      rw [ae,ad,map_mul,map_mul]
      field_simp [di]
    apply factor_cap _ _ sl f0 f1
    rw [contact_leading P sl.le inv]
    change i a.derivative+shearRatio d*i a=0
    rw [←c]
    exact CharTwo.add_self_eq_zero _
  · have z : a.coeff a.natDegree≠0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr an
    have wt := (wdeg_le_iff w _ P).mp le_rfl 1 4 a.natDegree z
    have da : d.natDegree≤ a.natDegree := natDegree_le_of_dvd ⟨g,ad.trans (mul_comm _ _)⟩ an
    omega
  · have low : 5*q≤ mixed q P := quartic_lower q P f1
    have bd : seedDegree a≤ mixed q P-5*q := by
      apply (seedDegree_le _ _).mpr
      intro i
      by_cases e : a.coeff i=0
      · simp [e]
      · have v := (mixed_le_iff q _ P).mp le_rfl 1 4 i e
        change (a.coeff i).natDegree+q*(4+1)≤ mixed q P at v
        omega
    rw [ad,seedDegree_mul gn dn] at bd
    omega


end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearNativeFactor6407
end UnitOfGradedShearNativeFactor6407

-- Source unit UniformEscape6407.lean
section UnitOfUniformEscape6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407UniformEscape
open Polynomial B6401Params B6407Table4Common
open B6401KerDOrders
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index




private noncomputable def shifted (p c b : K[X]) (x y : K) : K[X] := b+C x*c+C y*p

/-- The shifted syzygy identity does not require a nonzero witness evaluation. -/
private theorem shifted_syzygy (D : KerD45Data) (p c b : K[X])
    (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) (x y : K) (j : Fin 3) :
    p*D.A0sh y j+c*D.A1sh x y j+shifted p c b x y*D.Bsh y j=0 := by
  have h0 := syz 0; have h1 := syz 1; have h2 := syz 2
  fin_cases j
  · simp only [KerD45Data.A0sh,KerD45Data.A1sh,KerD45Data.Bsh,shifted,Fin.val_zero]
    have hz1 := CharTwo.add_self_eq_zero (C y*p*(D.Bj 0+C (y^2)*D.Bj 1+C (y^4)*D.Bj 2))
    have hz2 := CharTwo.add_self_eq_zero (C x*c*(D.Bj 0+C (y^2)*D.Bj 1+C (y^4)*D.Bj 2))
    linear_combination h0+C (y^2)*h1+C (y^4)*h2+hz1+hz2
  · simp only [KerD45Data.A0sh,KerD45Data.A1sh,KerD45Data.Bsh,shifted,Fin.val_one]
    have hz1 := CharTwo.add_self_eq_zero (C y*p*D.Bj 1)
    have hz2 := CharTwo.add_self_eq_zero (C x*c*D.Bj 1)
    linear_combination h1+hz1+hz2
  · simp only [KerD45Data.A0sh,KerD45Data.A1sh,KerD45Data.Bsh,shifted,Fin.val_two]
    have hz1 := CharTwo.add_self_eq_zero (C y*p*D.Bj 2)
    have hz2 := CharTwo.add_self_eq_zero (C x*c*D.Bj 2)
    linear_combination h2+hz1+hz2









end ProximityPrize.SubmissionBinaryLower.B6407UniformEscape
end UnitOfUniformEscape6407

-- Source unit ZeroMiddleLabels6407.lean
section UnitOfZeroMiddleLabels6407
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

def ZeroMiddle {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  (f.F.coeff 1).coeff 2=0

theorem slope_form {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (mid : ZeroMiddle f) :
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
  by_cases h : 4< j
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

theorem local_cube {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (mid : ZeroMiddle f)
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
  have e := (biOrdGE_sf0_sf1_of_twOrdGE (k:=2) (by decide : 0< wY) x y f.fc o).2 j 0 (by omega)
  rwa [←f.eq] at e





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

noncomputable def retained_data {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q)
    (lo : 5242874≤ f.WF) (hi : f.WF≤5872020)
    (z : K) (P : K[X]) (Az : Finset I)
    (deg : P.natDegree≤ wY) (many : A≤ Az.card)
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
end UnitOfZeroMiddleLabels6407
