import ProximityPrize.SubmissionBinaryLower.BetaTwin65
import ProximityPrize.SubmissionBinaryLower.PlanEight62
import ProximityPrize.SubmissionBinaryLower.BetaResult60
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open P64LineOrder B6402HardFactor B6402MixedDegree B6407Table4Common B6407NativePlace
open B6407NativeLabelAssembly B6407GradedShear B6407ScaledShearPullback
open B6401FactorBound (G_val)
open B6407MixedTotal (three)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open BetaKernel.NativeTypes
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem reduced_den_le_weight {u₀ u₁:I→Fld} {q:ℕ}
  (f:Model u₀ u₁ q) (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den):
  (den.natDegree:ℤ)≤(f.WF:ℤ)-5242874:=by
 have part:=factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red
 have w:=part.2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 omega
/-  We only request the credit on the sites that use a high multiplicity of Q.
The degree budget then fits inside the fixed cap selected before specialization. -/
private theorem limit60 {D:KerD45Data} {p Q r:Fld[X]}
  (G:PlaceInputs D p Q r) (T:Finset I) (wf:D.W_F≤5634299+T.card)
  (ht:∀ i∈T,1≤Q.rootMultiplicity (BinaryIRSProfile.domain i))
  (J:Finset I) (sep:Disjoint J T) (b:ℕ)
  (many:∀ i∈J,b≤Q.rootMultiplicity (BinaryIRSProfile.domain i)):J.card*b≤1440000:=by
 have limits:=sum_multiplicities_le_degree Q ((J∪T).map BinaryIRSProfile.domain)
 rw[Finset.sum_map,Finset.sum_union sep] at limits
 have low:=Finset.sum_le_sum (s:=J) (fun i hi=>many i hi)
 have high:=Finset.sum_le_sum (s:=T) (fun i hi=>ht i hi)
 rw[Finset.sum_const,nsmul_eq_mul] at low high
 have points:=le_trans (Nat.add_le_add low high) limits
 simp only[Nat.cast_id,mul_one] at points
 have qdeg:2*Q.natDegree≤(D.gj 2).natDegree+(D.gj 1).natDegree:=by
  rw[← natDegree_pow,G.qSquare]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 have f2:=D.natDegree_gj_le 2
 have f1:=D.natDegree_gj_le 1
 change (D.gj 2).natDegree≤ D.W_F+1-5242875 at f2
 change (D.gj 1).natDegree≤ D.W_F+1-3145725 at f1
 omega
theorem beta_direct_close_6430 {u₀ u₁:I→Fld} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5645500) (height:mixed q f.F≤42*q)
  (cap: ∀ i,f.k i≤3)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤504800)
  (middle38:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤313582256+1145*count f.k 3)
  (ev38:exceptionalCount f+3*(three f).card≤244800)
  (deriv:3*(f.WF-5242874)+4*(count f.k 0+count f.k 1)<1048576+2*count f.k 3)
  (h01:count f.k 0+count f.k 1≤252400)
  (hEn3:exceptionalCount f+(three f).card≤244800)
  (hn3:(three f).card≤81600)
  (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (S:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<72501)
  {z:Fld} (d:NativeAt f z (P z) (Az z))
  (s:KerD45Syzygy d.D) (p0:s.P0=0) (m21:s.M21≠0)
  {p Q r:Fld[X]} (data:NativeFlatBetaData s p Q r) (G:PlaceInputs d.D p Q r)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree) (no:¬J60.other d.D):
  FamilyPayment u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 have capD: ∀ i,d.D.k i≤3:=fun i=> d.orders.symm ▸ cap i
 have sc:=same_counts d cap
 have hwt:betaWeight d.D=(f.WF:ℤ)-5242874:=by
  unfold betaWeight;rw[d.weight]
 have hn0_eq:(d.D.n0:ℤ)=(count f.k 0:ℤ):=by exact_mod_cast sc.1
 have hn1_eq:(d.D.n1:ℤ)=(count f.k 1:ℤ):=by exact_mod_cast sc.2.1
 have hn3_eq:(d.D.n3:ℤ)=(count f.k 3:ℤ):=by exact_mod_cast sc.2.2.2
 have htau_le:(den.natDegree:ℤ)≤(f.WF:ℤ)-5242874:=reduced_den_le_weight f den red
 have hthree_eq:(three f).card=count f.k 3:=rfl
 obtain ⟨F⟩:=native_root_level_exists data
 let threshold:=if F.j≤2 then 16 else 32
 let chosen (U:Finset I):Finset I:=U.filter (fun i=>threshold≤Q.rootMultiplicity (BinaryIRSProfile.domain i))
 let J:=chosen (eligible46 f)
 let J₄:=chosen (tightOnes54 f)
 have threeQ (i:I) (hi:i∈three f):1≤Q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have k:d.D.k i=3:=by rw[d.orders];exact (Finset.mem_filter.mp hi).2
  obtain ⟨_,_,_,_,row,high,_⟩:=native_beta_node_orders_k3 data i ((capD i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
  have y:=row.source_order
  have h:=high k
  have w:=row.wronskian_order
  clear * - y h w;split_ifs at y<;>omega
 have w:d.D.W_F≤5634299+(three f).card:=by
  rw[d.weight,hthree_eq]
  clear * - deriv;omega
 have budget (U:Finset I) (subU:U⊆eligible46 f):
   (chosen U).card≤(if F.j≤2 then 2 else 1)*min 45000 U.card:=by
  have sub:(chosen U).card≤U.card:=Finset.card_le_card (Finset.filter_subset _ _)
  have sep:Disjoint (chosen U) (three f):=by
   refine Finset.disjoint_left.mpr ?_
   intro i hi ht
   have k:f.k i=3:=(Finset.mem_filter.mp ht).2
   rcases Finset.mem_union.mp (subU (Finset.mem_filter.mp hi).1) with a|a
   ·exact (by decide:(2:ℕ)≠3) ((mem_thinTwos46.mp a).1.symm.trans k)
   exact (by decide:(1:ℕ)≠3) ((mem_shallowOnes.mp a).1.symm.trans k)
  have few:=limit60 G (three f) w threeQ (chosen U) sep threshold (fun i h=>(Finset.mem_filter.mp h).2)
  unfold threshold at few
  clear * - few sub;split_ifs at *<;>omega
 have b1:J.card≤(if F.j≤2 then 2 else 1)*(selected46 f).card:=by
  rw[selected46_card];exact budget _ (Finset.Subset.refl _)
 have b2:J₄.card≤(if F.j≤2 then 2 else 1)*(tightMarked54 f).card:=
  (budget (tightOnes54 f) (fun _ h=>Finset.mem_union_right _ (Finset.mem_filter.mp h).1)).trans
   (Nat.mul_le_mul_left _ tightMarked54_bound)
 have M:J60.Marks F J J₄:=by
  refine ⟨capD,d.primitiveFibre,?_,?_⟩
  ·intro i k b t
   refine Finset.mem_filter.mpr ⟨?_,t⟩
   rcases k with ⟨k,a⟩|⟨k,a⟩
   ·exact Finset.mem_union_right _ (hit_shallowOnes45 d i k G.middle a (by clear * - b;omega))
   ·exact Finset.mem_union_left _ (hit_thinTwos46 d i k G.middle a b)
  exact fun i k a b t c=>Finset.mem_filter.mpr ⟨hit54 d i k G.middle a b c,t⟩
 have raw:=J60.choose F G M p0 m21 no
 have exc:(nativeExceptionalTwoSites d.D).card=exceptionalCount f:=by
  rw[nativeExceptionalTwoSites_fibre,B6407H16Total.exceptional_eq_native d]
  rfl
 rw[hwt,hn0_eq,hn1_eq,hn3_eq,stable,exc] at raw
 rcases raw with raw | raw | ⟨sm,raw⟩ | ⟨sm,raw⟩
 ·obtain ⟨raw,win⟩:=raw
  have common:J60.Rate.paid ⟨6238036,2964491,3664274,1022186,16528,306547,46904⟩ 3945405 ((f.WF:ℤ)-5242874)
   (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
   (selected46 f).card (tightMarked54 f).card:=by
   clear * - raw b1 b2
   simp only[J60.Rate.paid,J60.twin65] at raw ⊢
   split_ifs at b1 b2
   all_goals omega
  have hpass:TwinPayer65.AffinePassFor f den.natDegree false:=
   TwinPayer65.affinePass_of_common q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
    (by rw[← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega) win common
  exact TwinPayer65.payment_6430_of_surplus hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
   (TwinPayer65.surplus_of_affine hq f wfLo height cap den red hpass)
 ·have common:J60.Rate.paid (J60.low false) 4004610 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
    (selected46 f).card (tightMarked54 f).card:=by
   clear * - raw b1 b2
   by_cases sm:F.j≤2
   ·simp only[J60.Rate.paid,J60.low,decide_eq_true sm,ite_eq_left sm,ite_true,Bool.false_eq_true,ite_false] at raw b1 b2 ⊢;omega
   simp only[J60.Rate.paid,J60.low,decide_eq_false sm,ite_eq_right sm,Bool.false_eq_true,ite_false] at raw b1 b2 ⊢;omega
  have hpass:UnifiedPayer42.AffinePassFor f den.natDegree false:=
   UnifiedPayer42.affinePass_of_common q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
    (by rw[← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega) common
  exact UnifiedPayer42.payment_6430_of_surplus hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
   (UnifiedPayer42.surplus_of_affine hq f wfLo height cap den red hpass)
 ·have common:J60.Rate.paid J60.tall 4028856 ((f.WF:ℤ)-5242874)
   (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
   (selected46 f).card (tightMarked54 f).card:=by
   clear * - raw b1 b2 sm
   simp only[J60.Rate.paid,J60.tall,ite_eq_right sm] at raw b1 b2 ⊢
   omega
  have hpass:TallPayer52.AffinePassFor f den.natDegree false:=
   TallPayer52.affinePass_of_common q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
    (by rw[← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega) common
  exact TallPayer52.payment_6430_of_surplus hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
   (TallPayer52.surplus_of_affine hq f wfLo height cap den red hpass)
 ·have common:J60.Rate.paid J60.eight62 4007354 ((f.WF:ℤ)-5242874)
   (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
   (selected46 f).card (tightMarked54 f).card:=by
   clear * - raw b1 b2 sm
   simp only[J60.Rate.paid,J60.eight62,ite_eq_right sm] at raw b1 b2 ⊢
   omega
  have hpass:TallEight62.AffinePassFor f den.natDegree false:=
   TallEight62.affinePass_of_common q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
    (by rw[← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega) common
  exact TallEight62.payment_6430_of_surplus hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
   (TallEight62.surplus_of_affine hq f wfLo height cap den red hpass)
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
end
