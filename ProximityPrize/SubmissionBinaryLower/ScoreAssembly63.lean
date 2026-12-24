import ProximityPrize.SubmissionBinaryLower.FactorAssemblyS36410
import ProximityPrize.SubmissionBinaryLower.GradedTail6410
import ProximityPrize.SubmissionBinaryLower.WeightedQuadraticK6410
set_option Elab.async false
section
/-! The first scalar interpolant from the 64.19 scalar assembly, specialized
to agreement 1,477,860 and weight 20,653,757 (three surplus dimensions). -/
namespace ProximityPrize.SubmissionBinaryLower.B6430ScalarFirst
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
abbrev agreement:ℕ:=1477860
abbrev weight:ℕ:=20653757
def Agrees (u:I→K) (P:K[X]):Prop:=
 P.natDegree≤wY ∧
  agreement≤(Finset.univ.filter fun i:I=> P.eval (BinaryIRSProfile.domain i)=u i).card
def ScalarListBound (cap:ℕ):Prop:=
 ∀ (u:I→K) (T:Finset (K[X])),(∀ P∈T,Agrees u P)→T.card≤cap
theorem scalar_first_surplus:
  2097152*rankKerD 7 3<varsKerDExact wY weight 3:=by
 have hr:rankKerD 7 3=158:=by
  unfold rankKerD
  rw[show min (3+1) 7=4 by rfl]
  rw[Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num
 have hv:varsKerDExact wY weight 3=331350019:=by
  unfold varsKerDExact wY weight
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,show (2:ℕ)=1+1 by rfl]
  norm_num
 rw[hr,hv]
 norm_num
theorem scalar_first (u:I→K):
  ∃ Q:ContactPoly K,Q≠0∧contactDeriv Q=0∧Q.natDegree≤3∧wdeg wY Q≤weight ∧
   ∀ P:K[X],Agrees u P→evalContact Q P=0:=by
 classical
 have hsurp:Fintype.card I*rankKerD 7 3*(0+1)+0*yWeightSum wY weight 3 <
   varsKerDExact wY weight 3*(0+1):=by
  have hcard:Fintype.card I=2097152:=BinaryIRSProfile.card_index
  have h0:0*yWeightSum wY weight 3=0:=Nat.zero_mul _
  have h1:(0:ℕ)+1=1:=rfl
  rw[hcard,h0,h1,Nat.add_zero,Nat.mul_one,Nat.mul_one]
  exact scalar_first_surplus
 obtain ⟨Qz,q_coord,hQz_eq,hQz_ne,_,hQz_deg,hQz_wdeg,hQz_wYZ,_,hQz_van⟩:=
  exists_global_contact_interpolant_wtd BinaryIRSProfile.domain (fun i=> Polynomial.C (u i))
   (dy:=0) (wY:=wY) (W0:=weight) (s0:=3) (m0:=7) (D_ZF:=0)
   (by norm_num[wY]) (fun _=> by simp) (by simp) hsurp
 let Q0:ContactPoly K:=evalZContact Qz 0
 have hQ0_ne:Q0≠0:=by
  intro h0;apply hQz_ne
  apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  have hdeg0:(((Qz.coeff k).coeff j).coeff i).natDegree=0:=
   Nat.eq_zero_of_le_zero (natDegree_Z_le_of_wYZ hQz_wYZ k j i)
  have hC:=Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hev0:(((Qz.coeff k).coeff j).coeff i).eval 0=0:=by
   have h1:=congrArg (fun Q:ContactPoly K=> ((Q.coeff k).coeff j).coeff i) h0
   simpa [Q0,evalZContact] using h1
  rw[hC,Polynomial.eval_C] at hev0
  rw[hC,hev0,map_zero,Polynomial.coeff_zero,Polynomial.coeff_zero,Polynomial.coeff_zero]
 have hQ0_deg:Q0.natDegree≤3:=Polynomial.natDegree_map_le.trans hQz_deg
 have hQ0_wdeg:wdeg wY Q0≤weight:=by
  rw[wdeg_le_iff]
  intro k j i hnz
  have hnz':((Qz.coeff k).coeff j).coeff i≠0:=
   fun h=> hnz (by simp[Q0,evalZContact,h])
  exact (wdeg_le_iff wY weight Qz).mp hQz_wdeg k j i hnz'
 let term (e:KerDIdx wY weight 3):ContactPoly K:=
  cC ((q_coord e).eval 0)*kerDBasisPoly e.1
 have hsum:Q0 = ∑ e,term e:=by
  dsimp only[Q0]
  rw[hQz_eq]
  unfold evalZContact
  rw[Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw[Polynomial.map_mul]
  exact congrArg₂ (· * ·) (evalZContact_cC (q_coord e) 0)
   (evalZContact_kerDBasisPoly e.1 0)
 have hQ0_deriv:contactDeriv Q0=0:=by
  have hz (U:Finset (KerDIdx wY weight 3)):contactDeriv (∑ e∈U,term e)=0:=by
   induction U using Finset.induction_on with
   | empty=> ext k j i;simp[coeff_contactDeriv,coeff_dXBi]
   | insert e U he ih=>
    rw[Finset.sum_insert he,contactDeriv_add,ih]
    simp[term,contactDeriv_mul,contactDeriv_cC,contactDeriv_kerDBasisPoly]
  rw[hsum]
  exact hz Finset.univ
 refine ⟨Q0,hQ0_ne,hQ0_deriv,hQ0_deg,hQ0_wdeg, ?_⟩
 intro P hP
 obtain ⟨hPdeg,hPcard⟩:=hP
 dsimp only[Q0]
 rw[hQz_eq]
 refine evalContact_eq_zero_of_global_coords BinaryIRSProfile.domain (fun i=> Polynomial.C (u i))
  (A:=agreement)
  (by norm_num[wY]) (by norm_num[weight,agreement]) q_coord hQz_van 0 P hPdeg
  (Finset.univ.filter fun i:I=> P.eval (BinaryIRSProfile.domain i)=u i) hPcard ?_
 intro i hi
 simpa [Polynomial.eval_C] using (Finset.mem_filter.mp hi).2
end ProximityPrize.SubmissionBinaryLower.B6430ScalarFirst
end
namespace ProximityPrize.SubmissionBinaryLower.B6412ScalarAlphabet
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A linePow eval_linePow arklibBoundPowQ)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ
 PjZ CjZ BjZ degZ_PjZ_le degZ_CjZ_le degZ_BjZ_le
 degZ_prod_poly_le degZ_mul_poly_le card_evalZ_poly_eq_zero_le
 makeEscapeUZ makeEscapeUZ_ne_zero makeEscapeUZ_natDegree_le makeEscapeUZ_degZ_le triEval_makeEscapeUZ)
open B6407HardScalarResidual (fits)
open BCHKSSubstitutionVanish
open B6407LabelFibre
open B6407GradedTailBox (InBox)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem scalar_mixed_le_five {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀):
  mixed 1 f.F≤5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact B6402ScalarLift.constant_height F₀
 have coeff: ∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree≤0:=
  natDegree_Z_le_of_wYZ zero.le
 rw[mixed_le_iff]
 intro k j i hne
 have hkj:f.F.coeff k≠0:=fun h0=> hne (by simp[h0])
 have hk:k≤1:=(Polynomial.le_natDegree_of_ne_zero hkj).trans f.slope.le
 have hja:(f.F.coeff k).coeff j≠0:=fun h0=> hne (by simp[h0])
 have hj:j≤5:=(Polynomial.le_natDegree_of_ne_zero hja).trans (f.degree k)
 have hdeg0:=coeff k j i
 have h4:k=1→j≤4:=by
  intro hk1;subst hk1
  exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.quartic.le
 rcases (show k=0∨k=1 by omega) with rfl | rfl
 ·omega
 ·have:=h4 rfl;omega
theorem scalar_wYZ_le_192 {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀):
  wYZ 1 f.F≤192:=by
 have h5:=scalar_mixed_le_five f lift
 rw[wYZ_le_iff]
 intro k j i hne
 have h:=(mixed_le_iff 1 5 f.F).mp h5 k j i hne
 omega
theorem grouped_alphabet_scalar_6412 {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀)
  (big:475200≤ B6410GroupedAlphabet.twiceCharge f)
  (S:Finset (K[X])) (deg: ∀ P∈S,P.natDegree≤ wY)
  (many: ∀ P∈S,1477860≤(fits u P).card)
  (roots: ∀ P∈S,evalContact F₀ P=0):
  S.card≤31942:=by
 classical
 have Hcap:mixed 1 f.F≤118*1:=(scalar_mixed_le_five f lift).trans (by decide)
 obtain ⟨E,F,B,half,sE,sF,sB,cF,charge⟩:=
  B6410GroupedAlphabet.select (B6407LabelAlphabet.exceptions f) (B6407BetaMarked.finiteOnes f)
   (B6407LabelAlphabet.forced f) big
 have two (i:I) (hi:i∈E):f.k i=2:=(Finset.mem_filter.mp (sE hi)).2.1
 have eex (i:I) (hi:i∈E):exceptional f i:=(Finset.mem_filter.mp (sE hi)).2.2
 have one (i:I) (hi:i∈F):f.k i=1∧exceptional f i:=by
  have p:=sF hi
  change i∈Finset.univ.filter (fun j=> f.k j=1∧exceptional f j) at p
  exact (Finset.mem_filter.mp p).2
 have three_mem (i:I) (hi:i∈B):f.k i=3:=(Finset.mem_filter.mp (sB hi)).2
 have bex (i:I) (hi:i∈B):exceptional f i:=order_three_exceptional f i (three_mem i hi)
 have ef:Disjoint E F:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(2:ℕ)≠1) ((two i e).symm.trans (one i h).1)
 have eb:Disjoint E B:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(2:ℕ)≠3) ((two i e).symm.trans (three_mem i h))
 have fb:Disjoint F B:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(1:ℕ)≠3) ((one i e).1.symm.trans (three_mem i h))
 let tails:=E ∪ F
 have tex (i:I) (hi:i∈tails):exceptional f i:=
  (Finset.mem_union.mp hi).elim (eex i) (fun h=> (one i h).2)
 choose tail tdegree tlead tform twitness using fun i:tails=> ordinate_alternative f i.1 (tex i.1 i.2)
 let Tfun (i:I):Polynomial K[X]:=if h:i∈tails then tail ⟨i,h⟩ else 1
 have lookup (i:I) (h:i∈tails):Tfun i=tail ⟨i,h⟩:=dite_eq_left h
 have tn (i:I) (hi:i∈tails):Tfun i≠0:=by
  rw[lookup i hi];apply Polynomial.leadingCoeff_ne_zero.mp
  rw[tlead ⟨i,hi⟩];exact leading_ne f i (tex i hi)
 have tb (i:I) (hi:i∈tails):InBox (Tfun i) (B6410GroupedAlphabet.degreeCap E i) (118*1):=by
  rw[lookup i hi]
  refine ⟨?_,tail_seed_cap f i Hcap (tex i hi) _ (tform ⟨i,hi⟩)⟩
  by_cases e:i∈E
  ·simpa [B6410GroupedAlphabet.degreeCap,e,two i e] using tdegree ⟨i,hi⟩
  ·have ff:i∈F:=(Finset.mem_union.mp hi).resolve_left e
   simpa [B6410GroupedAlphabet.degreeCap,e,(one i ff).1] using tdegree ⟨i,hi⟩
 have seedRoom:1*B6410GroupedAlphabet.dG≤ B6410GroupedAlphabet.seedG 1:=by decide
 have width (i:I) (_:i∈tails):B6410GroupedAlphabet.degreeCap E i*B6410GroupedAlphabet.tailDepth E i≤ B6410GroupedAlphabet.dG:=by
  unfold B6410GroupedAlphabet.degreeCap B6410GroupedAlphabet.tailDepth;split_ifs<;>decide
 have heightRoom (i:I) (_:i∈tails):118*1*B6410GroupedAlphabet.tailDepth E i≤ B6410GroupedAlphabet.seedG 1:=by
  unfold B6410GroupedAlphabet.tailDepth;split_ifs<;>decide +kernel
 have fee:=B6410GroupedAlphabet.dimension BinaryLargeGap.index_card 1 (Or.inl rfl) E F B ef eb fb half cF charge
 obtain ⟨G,Gn,Gd,Gz,Gspace,_,Gord,Gjet⟩:=
  B6407GroupedTail.interpolate BinaryIRSProfile.domain (linePow u (fun _=> 0) 1)
   (B6407HybridP64.linePow_natDegree_le _ _ _) (B6410GroupedAlphabet.primary E F B) tails Tfun
   (B6410GroupedAlphabet.degreeCap E) (B6410GroupedAlphabet.tailDepth E) tn tb
   (by decide:1048575*B6410GroupedAlphabet.dG≤ B6410GroupedAlphabet.WG) seedRoom width heightRoom fee
 let sites:=tails ∪ B
 let Ebad:=sites.biUnion fun i=> (leading f i).roots.toFinset
 have hEbad:Ebad.card≤475200*(118*1):=by
  calc
   Ebad.card
    ≤ ∑ i∈sites,(leading f i).roots.toFinset.card:=Finset.card_biUnion_le
   _ ≤ ∑ _i∈sites,(118*1):=by
     apply Finset.sum_le_sum;intro i hi
     exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (leading_seed_cap f Hcap i))
   _=sites.card*(118*1):=by simp
   _≤475200*(118*1):=Nat.mul_le_mul_right _
     ((Finset.card_union_le tails B).trans ((Nat.add_le_add_right (Finset.card_union_le E F) _).trans
      (by rcases charge with h | ⟨he,hh,hb⟩<;>omega)))
 have hroom:Ebad.card+B6410GroupedAlphabet.seedG 1<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact (Nat.add_le_add_right hEbad _).trans_lt (by norm_num)
 have tailLoad:1600*237600≤(∑ i∈tails,B6410GroupedAlphabet.tailDepth E i)+4800*B.card:=by
  change 1600*237600≤(∑ i∈E ∪ F,B6410GroupedAlphabet.tailDepth E i)+4800*B.card
  rw[Finset.sum_union ef]
  have ee:(∑ i∈E,B6410GroupedAlphabet.tailDepth E i)=1600*E.card:=by
   rw[show 1600*E.card = ∑ _i∈E,1600 by simp[nsmul_eq_mul,Nat.mul_comm]]
   exact Finset.sum_congr rfl fun i h=> by simp[B6410GroupedAlphabet.tailDepth,h]
  have ff:(∑ i∈F,B6410GroupedAlphabet.tailDepth E i)=800*F.card:=by
   rw[show 800*F.card = ∑ _i∈F,800 by simp[nsmul_eq_mul,Nat.mul_comm]]
   apply Finset.sum_congr rfl;intro i hi
   have n:i ∉ E:=fun h=> Finset.disjoint_left.mp ef h hi
   simp[B6410GroupedAlphabet.tailDepth,n]
  rw[ee,ff]
  rcases charge with h | ⟨he,hh,hb⟩<;>omega
 have hvan: ∀ z ∉ Ebad,∀ P∈S,triEval G z P=0:=by
  intro z hz P hP
  have safe (i:I) (hi:i∈sites):(leading f i).eval z≠0:=by
   intro h0
   have hex:exceptional f i:=(Finset.mem_union.mp hi).elim (tex i) (bex i)
   exact hz (Finset.mem_biUnion.mpr ⟨i,hi,
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (leading_ne f i hex)).mpr h0)⟩)
  have vanz:evalContact (evalZContact f.F z) P=0:=by
   rw[lift,evalZContact_cLiftZ];exact roots P hP
  have on (i:I) (hi:i∈fits u P):
    P.eval (BinaryIRSProfile.domain i)=(linePow u (fun _=> 0) 1 i).eval z:=by
   rw[eval_linePow];simpa using (Finset.mem_filter.mp hi).2
  have bfit:B ⊆ fits u P:=by
   intro i hi
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
   simpa using order_three_fits f i (three_mem i hi) z (safe i (Finset.mem_union_right _ hi)) P vanz
  have miss (i:I) (hi:i∈tails) (no:i ∉ fits u P):
    ((Tfun i).map (evalRingHom z)).eval (P.eval (BinaryIRSProfile.domain i)-(linePow u (fun _=> 0) 1 i).eval z)=0:=by
   rw[lookup i hi,eval_linePow]
   rcases (twitness ⟨i,hi⟩ z (safe i (Finset.mem_union_left _ hi))).2 P vanz with matchFit | bad
   ·exact False.elim (no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using matchFit⟩))
   ·exact bad
  have load:B6410GroupedAlphabet.WG<B6410GroupedAlphabet.mG*(fits u P).card +
    (∑ i∈tails,B6410GroupedAlphabet.tailDepth E i)+4800*B.card:=by
   rw[add_assoc]
   exact (by decide:B6410GroupedAlphabet.WG<B6410GroupedAlphabet.mG*1477860+1600*237600).trans_le
    (Nat.add_le_add (Nat.mul_le_mul_left B6410GroupedAlphabet.mG (many P hP)) tailLoad)
  exact B6407GroupedTail.capture BinaryIRSProfile.domain (linePow u (fun _=> 0) 1) G z P
   B6410GroupedAlphabet.mG 4800 B6410GroupedAlphabet.WG (fits u P) tails B bfit Tfun
   (B6410GroupedAlphabet.tailDepth E) on Gord Gjet miss (Gspace z P (deg P hP)) load
 exact ((B6402ScalarEquation.count G Gn (B6410GroupedAlphabet.seedG 1) Gz Ebad hroom S hvan).trans Gd).trans (by decide)
end ProximityPrize.SubmissionBinaryLower.B6412ScalarAlphabet
namespace ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1200000
theorem protocol_of_counts63
  (linear:B6410FactorCases.LinearFactorBound 6_140_000_000_000_000_000 12_280_000_000_000_000_000)
  (hquad:B6410FactorCases.QuadraticCount 9_000_000_000_000_000_000)
  (scalar:B6410Protocol.ScalarListBound 24_000_000_000_051_424):
  ProtocolClaim 6463 79269503 268435456:=by
 have hcubic:B6410FactorCases.CubicCount 50_000_100_000_000_000:=by
  intro u₀ u₁ F hirr hD hdeg hW hZ
  exact B6410CubicCase.cubic u₀ u₁ F hirr hD hdeg (hW.trans (by decide)) hZ
 obtain ⟨mcaCap,hbudget,hLine⟩:=B6410FactorAssembly.assemble_s3
  linear hquad hcubic
  (by decide) (by decide)
  (by decide +kernel:B6410FactorAssembly.lineCap
   6_140_000_000_000_000_000 12_280_000_000_000_000_000
   9_000_000_000_000_000_000 50_000_100_000_000_000+24_000_000_000_051_424≤2^64)
 exact B6410Protocol.protocolClaim6410_of_lineAndList
  (mcaCap:=mcaCap) (listCap:=24_000_000_000_051_424)
  (by omega) hbudget hLine scalar

end ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete
