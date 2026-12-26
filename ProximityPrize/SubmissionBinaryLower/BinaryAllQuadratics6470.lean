/- Private 64.70 positive soundness proof. Apache-2.0, Proximity Prize Contributors; #913 4456876687b36f168dbb89ba3944d5de01f152f1 and previous own #910-derived original proof. -/
import ProximityPrize.SubmissionBinaryLower.BinaryQuadLowFamily6470
import ProximityPrize.SubmissionBinaryLower.BinaryQuadLowCover6470
import ProximityPrize.SubmissionBinaryLower.BinaryQuadHigh6470
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BinaryAllQuadratics6470
open Polynomial B6401ContactKerD B6401ResLineOrd B6401QuotInterp B6407HybridP64
open B6401Params (wY N)
open P64Caps.Weighted BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ListAndMCA
open BinaryQuadMiddle6470 (IsCandidate)
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Poly" => ContactPoly (Polynomial Fld)
theorem low_relation_6470 {u₀ u₁:Idx→Fld}
 (F:Poly) (irr:Irreducible F) (inv:contactDeriv F=0) (slope:F.natDegree=2)
 (lo:2097148≤wdeg wY F) (hi:wdeg wY F≤15179999)
 (height:wYZ 1 F≤195) (f1ne:F.coeff 1≠0)
:
 ∃ Q:BiPoly (Polynomial Fld), Q≠0∧Q.natDegree≤224∧
 (∀j a,((Q.coeff j).coeff a).natDegree≤105726345)∧
 (∀ z p T,IsCandidate u₀ u₁ F z p T → triEval Q z p=0):=by
 apply BinaryQuadLowFamily6470.low_relation_of_coverage _ F irr inv slope lo hi height f1ne
 rw[show (2097148:ℚ)/(wY:ℚ)=2097148/1048575 by norm_num[wY],
    show (15179999:ℚ)/(wY:ℚ)=15179999/1048575 by norm_num[wY]]
 exact BinaryQuadLowCover6470.covered
theorem all_low_quadratic_6470 {u₀ u₁:Idx→Fld}
 (F:Poly) (irr:Irreducible F) (inv:contactDeriv F=0) (slope:F.natDegree=2)
 (lo:2097148≤wdeg wY F) (hi:wdeg wY F≤15179999)
 (height:wYZ 1 F≤195) (f1ne:F.coeff 1≠0)
 (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
 (deg:∀z∈S,(P z).natDegree≤wY) (onF:∀z∈S,evalContact (evalZContact F z) (P z)=0)
 (many:∀z∈S,1477300≤(Az z).card)
 (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
 (bad:∀z∈S,BadOn6407 u₀ u₁ (Az z)):
 S.card≤1000000000000000000:=by
 obtain ⟨Q,proper,b,hs,van⟩:=low_relation_6470 (u₀:=u₀) (u₁:=u₁) F irr inv slope lo hi height f1ne
 have v:∀z∈S,triEval Q z (P z)=0:=fun z hz=>van z (P z) (Az z)
  ⟨deg z hz,onF z hz,many z hz,fun i hi=>(agree z hz i).mp hi⟩
 have hcount:=Dot6470Cubic.card_le_of_biPoly_pow
  u₀ u₁ 1 (by decide) Q 224 105726345 proper b hs
  S P Az deg v many (fun z hz i hi=>by simpa using (agree z hz i).mp hi) bad
 have price:(S.card:ℚ)≤(1000000000000000000:ℚ):=
  hcount.trans (by norm_num[Dot6470Cubic.arklibBoundPowQ,Dot6470Cubic.A,wY,N])
 exact_mod_cast price

theorem all_quadratic_6470 {u₀ u₁:Idx→Fld}
 (F:Poly) (irr:Irreducible F) (inv:contactDeriv F=0) (slope:F.natDegree=2)
 (hi:wdeg wY F≤20692293)
 (height:wYZ 1 F≤195) (f1ne:F.coeff 1≠0)
 (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
 (deg:∀z∈S,(P z).natDegree≤wY) (onF:∀z∈S,evalContact (evalZContact F z) (P z)=0)
 (many:∀z∈S,1477300≤(Az z).card)
 (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
 (bad:∀z∈S,BadOn6407 u₀ u₁ (Az z)):
 S.card≤1000000000000000000 :=by
 have f2:F.coeff 2≠0:=by rw[←slope,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have amt:=B6401FactorBound.wdegBiDom_coeff_le_of_wdeg (le_refl (wdeg wY F)) 2 f2
 change _+2*1048574≤wdeg wY F at amt
 by_cases low:wdeg wY F≤15179999
 ·exact all_low_quadratic_6470 F irr inv slope (by omega) low height f1ne S P Az deg onF many agree bad
 by_cases mid:wdeg wY F≤17189999
 ·exact (BinaryQuadMiddle6470.all_middle_quadratic_6470 F irr inv slope (by omega) mid height f1ne S P Az deg onF many agree bad).trans (by decide)
 ·exact (BinaryQuadHigh6470.all_high_quadratic_6470 F irr inv slope (by omega) hi height S P Az deg onF many agree bad).trans (by decide)

end ProximityPrize.SubmissionBinaryLower.BinaryAllQuadratics6470
#print axioms ProximityPrize.SubmissionBinaryLower.BinaryAllQuadratics6470.all_quadratic_6470
#print axioms ProximityPrize.SubmissionBinaryLower.BinaryAllQuadratics6470.low_relation_6470
