/- Private 64.70 positive soundness proof. Apache-2.0, Proximity Prize Contributors; #913 4456876687b36f168dbb89ba3944d5de01f152f1 and previous own #910-derived original proof. -/
/- Binary 64.69: new rank-surplus proof for every high quadratic without further shape callbacks.
Uses the GoodmanHighWeightQuadratic6470 generic primary and resultant lemmas. -/
import ProximityPrize.SubmissionBinaryLower.BinaryQuadCore6470
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadHigh6470
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401KerDOrders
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

private theorem source_dim : Fintype.card (Slots wY 17727599 4 1 40000)=11669920700346:=by
 have z:=sourceSize_eq wY 17727599 4 1 40000 (by decide) (by decide)
 have eq:sourceSize wY 17727599 4 1 40000=11669920700346:=by
  unfold sourceSize
  rw[fmE_eq,fmG_eq]
  decide +kernel
 exact_mod_cast z.trans eq
private theorem cofactor_dim : Fintype.card (Slots wY 537599 2 1 40000)=10752268800:=by
 have z:=sourceSize_eq wY 537599 2 1 40000 (by decide) (by decide)
 have eq:sourceSize wY 537599 2 1 40000=10752268800:=by
  unfold sourceSize
  rw[fmE_eq,fmG_eq]
  decide +kernel
 exact_mod_cast z.trans eq
private theorem row_dim : Fintype.card (Seeds 6 4 1 40000)=5559444:=by
 have z:=localSize_eq 6 4 1 40000 (by decide)
 have eq:localSize 6 4 1 40000=5559444:=by
  unfold localSize
  rw[fmR_eq,fmL_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem all_high_quadratic_6470 {u₀ u₁:Idx→Fld}
 (F:Poly) (irr:Irreducible F) (inv:contactDeriv F=0) (slope:F.natDegree=2)
 (lo:17190000≤wdeg wY F) (hi:wdeg wY F≤20692293)
 (height:wYZ 1 F≤195)
 (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
 (deg:∀z∈S,(P z).natDegree≤wY) (onF:∀z∈S,evalContact (evalZContact F z) (P z)=0)
 (many:∀z∈S,1477300≤(Az z).card)
 (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
 (bad:∀z∈S,BadOn6407 u₀ u₁ (Az z)):
 S.card≤100000000000000:=by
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
 let H:=197
 let T:=40000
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
  have cf0:=BinaryQuadCore6470.slots_card_mono (w:=wY)
    (W:=W-wdeg wY F) (W':=537599) (s:=2) (q:=1)
    (T:=T-mixed 1 F) (T':=40000) (by decide) (by dsimp[W]; omega) (Nat.sub_le _ _)
  have cf:Fintype.card (Slots wY (W-wdeg wY F) 2 1 (T-mixed 1 F))≤10752268800:=
    cf0.trans (le_of_eq cofactor_dim)
  have rowtot:(∑ _i:Idx,Fintype.card (Seeds 6 4 1 T))=11658999103488:=by
    dsimp only[T]
    simp only[row_dim,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index]
    decide
  rw[rowtot]
  change _ < Fintype.card (Slots wY 17727599 4 1 40000) + _
  rw[source_dim]
  simp only [show 4-2=2 by decide]
  omega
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
 have van:∀z∈S,triEval Q z (P z)=0:=by
  intro z hz
  apply roots z (P z) (Az z) (deg z hz) (onF z hz)
  ·intro i hi
   rw[eval_linePow]
   simpa only[pow_one] using (agree z hz i).mp hi
  ·simp only[Finset.sum_const,nsmul_eq_mul]
   dsimp[W]
   have h:=many z hz
   omega
 have cb (f:Poly) (h:ℕ) (hf:mixed 1 f≤h):∀k j a,(((f.coeff k).coeff j).coeff a).natDegree≤h:=by
  intro k j a
  by_cases hn:((f.coeff k).coeff j).coeff a=0
  ·simp[hn]
  ·have hb:=(mixed_le_iff 1 h f).mp hf k j a hn
   omega
 have hs:∀ j a,((Q.coeff j).coeff a).natDegree≤80788:=by
  rw[eqQ]
  exact degZ_resultant_le F G 2 4 H T (cb F H Fz) (cb G T Gz)
 have wt:weightedSupportDegree Q wY≤109835778:=by
  have ht:=quadratic_resultant_spatial_of_eq F G Q wY (wdeg wY F) W 4
   eqQ le_rfl Gw (by change 2097148≤wdeg wY F;omega)
  change weightedSupportDegree Q wY≤2*17727599+4*(wdeg wY F-2097148) at ht
  omega
 have qb:=natDegree_le_weightedSupportDegree_div Q wY (by decide)
 have b:Q.natDegree≤104:=qb.trans ((Nat.div_le_div_right wt).trans (by decide))
 have hcount:=Dot6470Cubic.card_le_of_biPoly_pow
  u₀ u₁ 1 (by decide) Q 104 80788 proper b hs
  S P Az deg van many (fun z hz i hi=>by simpa using (agree z hz i).mp hi) bad
 have price:(S.card:ℚ)≤(100000000000000:ℚ):=
  hcount.trans (by norm_num[Dot6470Cubic.arklibBoundPowQ,Dot6470Cubic.A,wY,N])
 exact_mod_cast price

end ProximityPrize.SubmissionBinaryLower.BinaryQuadHigh6470
#print axioms ProximityPrize.SubmissionBinaryLower.BinaryQuadHigh6470.all_high_quadratic_6470
