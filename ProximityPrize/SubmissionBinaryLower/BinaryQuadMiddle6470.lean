import ProximityPrize.SubmissionBinaryLower.Derivations68
/- Private 64.70 positive soundness proof. Apache-2.0, Proximity Prize Contributors; #913 4456876687b36f168dbb89ba3944d5de01f152f1 and previous own #910-derived original proof. -/
/- Binary 64.69: new rank-surplus proof for middle interval quadratics through the actual agreement set.
Uses the GoodmanHighWeightQuadratic6470 generic primary and resultant lemmas. -/
import ProximityPrize.SubmissionBinaryLower.BinaryBand6470Receipts
import ProximityPrize.SubmissionBinaryLower.B6401KerD2
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadMiddle6470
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

private theorem linear_pay (R A P C U Q l t : ℕ) (agg:A≤Q+149705*(l-1048574)) (ft:U≤C) (le0:l≤t) (bill:R+C+149705*(t-1048574)<P+A): R+U<P+Q:=by omega

def IsCandidate (u₀ u₁:Idx→Fld) (F:Poly) (z:Fld) (p:Polynomial Fld) (T:Finset Idx):Prop:=
 p.natDegree≤wY∧evalContact (evalZContact F z) p=0∧1477300≤T.card∧
  ∀i∈T,p.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i

theorem middle_relation_6470 {u₀ u₁:Idx→Fld}
 (F:Poly) (irr:Irreducible F) (inv:contactDeriv F=0) (slope:F.natDegree=2)
 (lo:15180000≤wdeg wY F) (hi:wdeg wY F≤17189999)
 (height:wYZ 1 F≤195) (f1ne:F.coeff 1≠0)
:
 ∃ Q:BiPoly (Polynomial Fld), Q≠0∧Q.natDegree≤104∧
 (∀j a,((Q.coeff j).coeff a).natDegree≤200788)∧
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
 by_cases allz:∀z p T,IsCandidate u₀ u₁ F z p T → triEval (F.coeff 1) z p=0
 ·have w0:=B6401FactorBound.wdegBiDom_ge_natDegree_mul wY (F.coeff 1) f1ne
  have w1:=B6401FactorBound.wdegBiDom_coeff_le_of_wdeg (le_refl (wdeg wY F)) 1 f1ne
  change (F.coeff 1).natDegree*1048575≤_ at w0
  change _+1*(1048575-1)≤_ at w1
  refine ⟨F.coeff 1,f1ne,by omega,?_,allz⟩
  intro j a
  exact (natDegree_Z_le_of_wYZ height 1 j a).trans (by decide)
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
 have agg0: (∑ _i∈T0,1646754)≤∑i∈T0,(Fintype.card (Seeds (6-k i) 2 1 99803)+149705*(2*k i-1)):=
   Finset.sum_le_sum fun i _=>local_pay (k i)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum] at agg0
 have extend:(∑i∈T0,Fintype.card (Seeds (6-k i) 2 1 99803))≤∑i:Idx,Fintype.card (Seeds (6-k i) 2 1 99803):=
   Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have agg:1477300*1646754≤(∑i:Idx,Fintype.card (Seeds (6-k i) 2 1 99803))+149705*(wdeg wY F-1048574):=
   ((Nat.mul_le_mul_right 1646754 sz).trans agg0).trans (Nat.add_le_add extend (Nat.mul_le_mul_left 149705 moment))
 let H:=197
 let T:=100000
 let W:=17727599
 have Fz:mixed 1 F≤H:=by
  have h:=at_most_input 1 F
  rw[slope] at h
  dsimp[H]
  omega
 have hHT:H≤T:=by dsimp[H,T];omega
 have hsur: (∑ i:Idx,Fintype.card (Seeds 6 4 1 T))+
  Fintype.card (Slots wY (W-wdeg wY F) (4-F.natDegree) 1 (T-mixed 1 F))<
  Fintype.card (Slots wY W 4 1 T)+
   ∑ i,Fintype.card (Seeds (6-k i) (4-2) 1 (T-H)):=by
  rw[slope]
  have rowtot:(∑ _i:Idx,Fintype.card (Seeds 6 4 1 T))=29149246783488:=by
    dsimp only[T];simp only[row_dim,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index];decide
  rw[rowtot]
  change 29149246783488+Fintype.card (Slots wY (W-wdeg wY F) 2 1 (T-mixed 1 F))<
    Fintype.card (Slots wY 17727599 4 1 100000)+(∑i:Idx,Fintype.card (Seeds (6-k i) 2 1 99803))
  rw[source_dim]
  have seg {v t cap:ℕ} (hlo:v≤wdeg wY F) (up:wdeg wY F≤t)
    (act:Fintype.card (Slots wY (17727599-v) 2 1 100000)=cap) (price:29149246783488+cap+149705*(t-1048574)<
      29177134580346+1477300*1646754):
    29149246783488+Fintype.card (Slots wY (W-wdeg wY F) 2 1 (T-mixed 1 F))<
      29177134580346+(∑i:Idx,Fintype.card (Seeds (6-k i) 2 1 99803)):=by
    have fee:=BinaryQuadCore6470.slots_card_mono (w:=wY) (W:=W-wdeg wY F) (W':=17727599-v) (s:=2) (q:=1)
      (T:=T-mixed 1 F) (T':=100000) (by decide) (by dsimp[W];omega) (Nat.sub_le _ _)
    have ft:=fee.trans (le_of_eq act)
    exact linear_pay _ _ _ _ _ _ _ _ agg ft up price
  by_cases d0:wdeg wY F≤15181612
  ·exact seg (v:=15180000) (t:=15181612) (by omega) d0 fee0 (by decide)
  by_cases d1:wdeg wY F≤15184844
  ·exact seg (v:=15181613) (t:=15184844) (by omega) d1 fee1 (by decide)
  by_cases d2:wdeg wY F≤15191321
  ·exact seg (v:=15184845) (t:=15191321) (by omega) d2 fee2 (by decide)
  by_cases d3:wdeg wY F≤15204301
  ·exact seg (v:=15191322) (t:=15204301) (by omega) d3 fee3 (by decide)
  by_cases d4:wdeg wY F≤15230312
  ·exact seg (v:=15204302) (t:=15230312) (by omega) d4 fee4 (by decide)
  by_cases d5:wdeg wY F≤15282436
  ·exact seg (v:=15230313) (t:=15282436) (by omega) d5 fee5 (by decide)
  by_cases d6:wdeg wY F≤15386889
  ·exact seg (v:=15282437) (t:=15386889) (by omega) d6 fee6 (by decide)
  by_cases d7:wdeg wY F≤15596206
  ·exact seg (v:=15386890) (t:=15596206) (by omega) d7 fee7 (by decide)
  by_cases d8:wdeg wY F≤16015663
  ·exact seg (v:=15596207) (t:=16015663) (by omega) d8 fee8 (by decide)
  by_cases d9:wdeg wY F≤16470260
  ·exact seg (v:=16015664) (t:=16470260) (by omega) d9 fee9 (by decide)
  by_cases d10:wdeg wY F≤16925754
  ·exact seg (v:=16470261) (t:=16925754) (by omega) d10 fee10 (by decide)
  exact seg (v:=16925755) (t:=17189999) (by omega) hi fee11 (by decide)
 obtain ⟨G,Q,gc,vc,eqG,eqQ,proper,Gs,Gw,Gz,pg⟩:=
  quadratic_primary_data (w:=wY) (WF:=wdeg wY F) (W:=W) (s:=4)
   (q:=1) (H:=H) (T:=T) (by decide) (by decide) hHT
   (fun _=>6) k BinaryIRSProfile.domain (linePow u₀ u₁ 1)
   (linePow_natDegree_le u₀ u₁ 1) F fc eqF Fz slope irr inv
   (Dot6470Lift.irreducible_liftCRat_of_irred irr (by omega)) ord exactOrd hsur
 have roots:=quadratic_family_roots
  (w:=wY) (WF:=wdeg wY F) (W:=W) (s:=4) (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ 1) (fun _=>6) k
  F G Q fc gc vc eqF eqG eqQ slope.le Gs Gw pg
 have van:∀z p T,IsCandidate u₀ u₁ F z p T → triEval Q z p=0:=by
  intro z p T cand
  obtain ⟨pd,pf,ps,pa⟩:=cand
  apply roots z p T pd pf
  ·intro i hi
   rw[eval_linePow]
   simpa only[pow_one] using pa i hi
  ·simp only[Finset.sum_const,nsmul_eq_mul]
   dsimp[W]
   omega
 have cb (f:Poly) (h:ℕ) (hf:mixed 1 f≤h):∀k j a,(((f.coeff k).coeff j).coeff a).natDegree≤h:=by
  intro k j a
  by_cases hn:((f.coeff k).coeff j).coeff a=0
  ·simp[hn]
  ·have hb:=(mixed_le_iff 1 h f).mp hf k j a hn
   omega
 have hs:∀ j a,((Q.coeff j).coeff a).natDegree≤200788:=by
  rw[eqQ]
  exact degZ_resultant_le F G 2 4 H T (cb F H Fz) (cb G T Gz)
 have wt:weightedSupportDegree Q wY≤109835778:=by
  have ht:=quadratic_resultant_spatial_of_eq F G Q wY (wdeg wY F) W 4
   eqQ le_rfl Gw (by change 2097148≤wdeg wY F;omega)
  change weightedSupportDegree Q wY≤2*17727599+4*(wdeg wY F-2097148) at ht
  omega
 have qb:=natDegree_le_weightedSupportDegree_div Q wY (by decide)
 have b:Q.natDegree≤104:=qb.trans ((Nat.div_le_div_right wt).trans (by decide))
 exact ⟨Q,proper,b,hs,van⟩

theorem all_middle_quadratic_6470 {u₀ u₁:Idx→Fld}
 (F:Poly) (irr:Irreducible F) (inv:contactDeriv F=0) (slope:F.natDegree=2)
 (lo:15180000≤wdeg wY F) (hi:wdeg wY F≤17189999)
 (height:wYZ 1 F≤195) (f1ne:F.coeff 1≠0)
 (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
 (deg:∀z∈S,(P z).natDegree≤wY) (onF:∀z∈S,evalContact (evalZContact F z) (P z)=0)
 (many:∀z∈S,1477300≤(Az z).card)
 (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
 (bad:∀z∈S,BadOn6407 u₀ u₁ (Az z)):
 S.card≤1000000000000000:=by
 obtain ⟨Q,proper,b,hs,van⟩:=middle_relation_6470 (u₀:=u₀) (u₁:=u₁) F irr inv slope lo hi height f1ne
 have v:∀z∈S,triEval Q z (P z)=0:=fun z hz=>van z (P z) (Az z)
  ⟨deg z hz,onF z hz,many z hz,fun i hi=>(agree z hz i).mp hi⟩
 have hcount:=Dot6470Cubic.card_le_of_biPoly_pow
  u₀ u₁ 1 (by decide) Q 104 200788 proper b hs
  S P Az deg v many (fun z hz i hi=>by simpa using (agree z hz i).mp hi) bad
 have price:(S.card:ℚ)≤(1000000000000000:ℚ):=
  hcount.trans (by norm_num[Dot6470Cubic.arklibBoundPowQ,Dot6470Cubic.A,wY,N])
 exact_mod_cast price

end ProximityPrize.SubmissionBinaryLower.BinaryQuadMiddle6470
#print axioms ProximityPrize.SubmissionBinaryLower.BinaryQuadMiddle6470.all_middle_quadratic_6470

#print axioms ProximityPrize.SubmissionBinaryLower.BinaryQuadMiddle6470.middle_relation_6470
