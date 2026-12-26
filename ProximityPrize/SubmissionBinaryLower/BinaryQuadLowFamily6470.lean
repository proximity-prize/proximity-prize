/- Private 64.70 positive soundness proof. Apache-2.0, Proximity Prize Contributors; #913 4456876687b36f168dbb89ba3944d5de01f152f1 and previous own #910-derived original proof. -/
/- Binary 64.69: new rank-surplus proof for middle interval quadratics through the actual agreement set.
Uses the GoodmanHighWeightQuadratic6470 generic primary and resultant lemmas. -/
import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleGeom6470
import ProximityPrize.SubmissionBinaryLower.BinaryQuadMiddle6470
import ProximityPrize.SubmissionBinaryLower.B6401KerD2
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowFamily6470
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401KerDOrders
open B6401KerD2
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402QuotientSpace
open B6402DimensionBudget B6402LocalMoments B6402Moments
open P64Caps.Weighted P64LineOrder BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6407HybridP64 (linePow linePow_natDegree_le eval_linePow BadOn6407)
open B6401PointSurplus B6402FibreSlice B6401ListAndMCA
open BinaryQuadCore6470
open scoped BigOperators Classical
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Poly" => ContactPoly (Polynomial Fld)

open BinaryQuadMiddle6470 (IsCandidate)
theorem low_relation_of_coverage {u₀ u₁:Idx→Fld}
 (cover:BinaryQuadSimple6470.Covers (2097148/(wY:ℚ)) (15179999/(wY:ℚ)))
 (F:Poly) (irr:Irreducible F) (inv:contactDeriv F=0) (slope:F.natDegree=2)
 (lo:2097148≤wdeg wY F) (hi:wdeg wY F≤15179999)
 (height:wYZ 1 F≤195) (f1ne:F.coeff 1≠0)
:
 ∃ Q:BiPoly (Polynomial Fld), Q≠0∧Q.natDegree≤224∧
 (∀j a,((Q.coeff j).coeff a).natDegree≤105726345)∧
 (∀ z p T,IsCandidate u₀ u₁ F z p T → triEval Q z p=0):=by
 classical
 have f2ne:F.coeff 2≠0:=by
  rw[←slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 obtain ⟨fc,eqF,_⟩:=(mem_kerD_iff_exists_unique_coords (wY:=wY)
   (W:=wdeg wY F) (s:=2) (by decide) F).mp ⟨inv,slope.le,le_rfl⟩
 let lc (i:Idx):LocalPoly (Polynomial Fld):=
   localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) fc
 have nz (i:Idx):lc i≠0:=
   localShift_ne_zero (Polynomial.C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) fc (eqF ▸ irr.ne_zero)
 let k (i:Idx):ℕ:=exactTwOrd (lc i)
 have ord (i:Idx):twOrdGE (lc i) (k i):=twOrdGE_exactTwOrd (nz i)
 have exactOrd (i:Idx):∃a b,a+b=k i∧twCoeff (lc i) a b≠0:=
   exists_twCoeff_exactTwOrd (nz i)

 have w0:=B6401FactorBound.wdegBiDom_ge_natDegree_mul wY (F.coeff 1) f1ne
 have w1:=B6401FactorBound.wdegBiDom_coeff_le_of_wdeg (le_refl (wdeg wY F)) 1 f1ne
 change (F.coeff 1).natDegree*1048575≤_ at w0
 change _+1*(1048575-1)≤_ at w1
 have fdeg:(F.coeff 1).natDegree≤14:=by omega
 have fht:DegZLe (F.coeff 1) 195:=natDegree_Z_le_of_wYZ height 1
 by_cases allz:∀z p T,IsCandidate u₀ u₁ F z p T → triEval (F.coeff 1) z p=0
 ·refine ⟨F.coeff 1,f1ne,by omega,?_,allz⟩
  intro a b
  exact (fht a b).trans (by decide)
 push Not at allz
 obtain ⟨z0,p0,T0,h0,hnz⟩:=allz
 obtain ⟨d0,o0,sz,ag0⟩:=h0
 let fy := ∑e:KerDIdx wY (wdeg wY F) 2,cC ((fc e).eval z0)*kerDBasisPoly e.1
 have fyz:fy.coeff 1=evalZBiPoly (F.coeff 1) z0:=by
  have ht:=evalZContact_sum_kerD fc z0
  rw[←eqF] at ht
  change ((∑e:KerDIdx wY (wdeg wY F) 2,cC ((fc e).eval z0)*kerDBasisPoly e.1).coeff 1)=_
  rw[←ht];simp only[evalZContact,evalZBiPoly,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
 have fzp:(fy.coeff 1).eval p0≠0:=by rw[fyz];exact hnz
 have fyn:fy.coeff 1≠0:=fun e=>fzp (by rw[e,Polynomial.eval_zero])
 have wfy:wdeg wY fy≤wdeg wY F:=by
  have ht:=evalZContact_sum_kerD fc z0
  rw[←eqF] at ht
  change wdeg wY (∑e:KerDIdx wY (wdeg wY F) 2,cC ((fc e).eval z0)*kerDBasisPoly e.1)≤_
  rw[←ht]
  exact B6402WitnessRootLoad.specialize_degree wY _ F le_rfl z0
 have fw:=wdegBi_coeff_le_of_wdeg wfy 1 fyn
 have ordsite (i:Idx):biMultGE (BinaryIRSProfile.domain i) (u₀ i+z0*u₁ i) (fy.coeff 1) (2*k i-1):=by
  have e:=twOrdGE_evalZLocal_sum (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) fc z0 (ord i)
  have r:=kerD2_local_ords (by decide : 0<wY) (BinaryIRSProfile.domain i)
    ((linePow u₀ u₁ 1 i).eval z0) (fun e=>(fc e).eval z0) e
  simpa only [eval_linePow,pow_one,fy] using r.2.1
 have moment:=sum_biMultGE_eval_le BinaryIRSProfile.domain T0 wY (wdeg wY F-1048574) (fy.coeff 1)
   p0 (fun i=>2*k i-1) d0 (by change _+1*1048574≤_ at fw;omega) fzp
   (fun i h=>by rw[ag0 i h];exact ordsite i)
 have nwm:0<(wY:ℚ):=by norm_num[wY]
 have nwl:(2097148:ℚ)/wY≤((wdeg wY F:ℕ):ℚ)/wY:=div_le_div_of_nonneg_right (by exact_mod_cast lo) nwm.le
 have nwu:((wdeg wY F:ℕ):ℚ)/wY≤(15179999:ℚ)/wY:=div_le_div_of_nonneg_right (by exact_mod_cast hi) nwm.le
 obtain ⟨plan,ok,pdeg,pht,hl,hu⟩:=cover _ nwl nwu
 let model:BinaryQuadModel6470.Model u₀ u₁:={
  WF:=wdeg wY F,fc:=fc,F:=F,eq:=eqF,weight:=rfl,slope:=slope,invariant:=inv,irreducible:=irr,
  lifted:=Dot6470Lift.irreducible_liftCRat_of_irred irr (by omega),k:=k,ord:=ord,exactOrd:=exactOrd,lower:=lo}
 have seed:mixed 1 F≤197:=by have h:=at_most_input 1 F;rw[slope] at h;omega
 have paid:(∑ i∈T0,((2*k i-1:ℕ):ℚ))≤((((wdeg wY F:ℕ):ℚ)/wY)-1)*wY+1:=by
  have v:(∑ i∈T0,((2*k i-1:ℕ):ℚ))≤((wdeg wY F-1048574:ℕ):ℚ):=by exact_mod_cast moment
  rw[Nat.cast_sub (by omega : 1048574≤wdeg wY F)] at v
  have ex:((((wdeg wY F:ℕ):ℚ)/wY)-1)*wY+1=((wdeg wY F:ℕ):ℚ)-1048574:=by
   rw[sub_mul,div_mul_cancel₀ _ nwm.ne'];norm_num[wY];ring
  simpa only [ex,Nat.cast_ofNat] using v
 obtain ⟨R,nonzero,dy,dh,roots⟩:=BinaryQuadSimple6470.from_plan model seed plan ok T0 hl hu sz paid
 have hzR:DegZLe R 105726150:=fun j a=>(dh j a).trans pht
 have yd:R.natDegree≤210:=dy.trans pdeg
 refine ⟨(F.coeff 1)*R,mul_ne_zero f1ne nonzero,Polynomial.natDegree_mul_le.trans ((Nat.add_le_add fdeg yd).trans (by decide)),
   degZLe_mul fht hzR,?_⟩
 intro z p T candidate
 obtain ⟨pd,pf,pc,hit⟩:=candidate
 have e:triEval (F.coeff 1*R) z p=triEval (F.coeff 1) z p*triEval R z p:=by
  simp[triEval]
 rw[e]
 by_cases bad:triEval (F.coeff 1) z p=0
 ·simp[bad]
 ·exact mul_eq_zero_of_right _ (roots z p T pd pc hit pf bad)
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowFamily6470
#print axioms ProximityPrize.SubmissionBinaryLower.BinaryQuadLowFamily6470.low_relation_of_coverage
