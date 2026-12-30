import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import Mathlib.FieldTheory.Minpoly.Field
import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Defs
set_option linter.all false
set_option Elab.async false
section UnitGroupOfTerminalNativeResultant6407
namespace ProximityPrize.SubmissionBinaryLower.uACs
structure Yf where
 W:ℕ
 CHi:ℕ
 m:ℕ
 s:ℕ
 b:ℕ
 J:ℕ
 q:ℕ
 Kw:ℕ
 lo:ℚ
 hi:ℚ
deriving Repr
end ProximityPrize.SubmissionBinaryLower.uACs
section
namespace ProximityPrize.SubmissionBinaryLower.ucP
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ubl
open ubY ubY.Mt
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def GRr (D:Mt):K[X]:=
 EuclideanDomain.gcd (D.gj 2) (EuclideanDomain.gcd (D.gj 1) (D.gj 0))
theorem Rqt (D:Mt):GRr D∣D.gj 2:=
 EuclideanDomain.gcd_dvd_left _ _
end
section
open ubl ubi ubw ubY
open udk ueP uby
open ucF (ueT)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable abbrev ι:K→+*L:=algebraMap K L
theorem uk2 {D:Mt} (S:Ra D) (j:Fin 3):
  (D.gj j*S.R).derivative=(S.p.comp (X^2))*((D.Pj j).comp (X^2)):=by
 have h:=congrArg (fun f:K[X]=>f.comp (X^2)) (S.EeH j)
 simp only[add_comp,mul_comp,zero_comp] at h
 unfold Mt.gj Ra.R
 rw[derivative_mul,ID3,ID3]
 have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
 linear_combination h-two*((S.p.comp (X^2))*((D.Pj j).comp (X^2)))+
  two*(X*(D.Bj j).comp (X^2)*S.c.comp (X^2))
theorem ulj (D:Mt) (j:Fin 3):
  (D.gj j).derivative=(D.Bj j).comp (X^2):=
 ID3 _ _
theorem u0m (x:L) (AOM:∀ i:I,ι (BinaryIRSProfile.domain i)≠x):
  (LY.map ι).eval x≠0:=by
 unfold LY
 rw[Polynomial.map_prod,eval_prod]
 apply Finset.prod_ne_zero_iff.mpr
 intro i _
 simp only[Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C]
 exact sub_ne_zero.mpr (Ne.symm (AOM i))
end
end ProximityPrize.SubmissionBinaryLower.ucP
namespace ProximityPrize.SubmissionBinaryLower.uBQq
set_option maxHeartbeats 1500000
end ProximityPrize.SubmissionBinaryLower.uBQq
namespace ProximityPrize.SubmissionBinaryLower.uBQr
open uACs
set_option maxHeartbeats 1500000
structure TGi where
 f0:ℚ
 f1:ℚ
 f2:ℚ
 f3:ℚ
 AKg:ℚ
 c:ℚ
 v:ℚ
 bound:ℚ
 deriving DecidableEq,Repr
end ProximityPrize.SubmissionBinaryLower.uBQr
namespace ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
open ubl ubi ueS ubt u9O
open uAYM uACs
open scoped BigOperators
set_option maxHeartbeats 2000000
end ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAQR
open ubl ubi umb usf ubx udo
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish uiw ucV
open scoped BigOperators
set_option maxHeartbeats 1600000
private lemma N8
  (Kc Kl:Idx->Fld) (d m B H W_Phi Dmr q₀:ℕ) (w:AQc)
  (B9X:q₀=1\/q₀=2)
  (L6:IAu d m B W_Phi Dmr q₀ w=true)
  (Φ:Polynomial (Polynomial (Polynomial Fld)))
  (hΦ:Φ≠0)
  (EeA:ucT.Weighted.Vi Φ wY<=W_Phi)
  (hB:Φ.natDegree<=B)
  (hH:∀ j a,((Φ.coeff j).coeff a).natDegree<=H)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP:∀ z∈S,(P z).natDegree<=wY)
  (Asl:∀ z∈S,triEval Φ z (P z)=0)
  (AeP:∀ z∈S,ubx.A<=(Az z).card)
  (AV1:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q₀*Kl i)
  (Ar4:∀ z∈S,ufs Kc Kl (Az z))
  (FH1:∀ z∈S,
   (ucT.Weighted.Vi Φ wY:ℤ) -
    (∑ i∈Az z,(ucV.YJ Φ (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i):ℤ))+
    (2*m:ℤ)*((Az z).card-(ubx.A:ℤ))<=(Dmr:ℤ)):
  (S.card:ℚ)<=
   (((w.Cd+max ((4*W_Phi)/wY) (4*B)+B+1:ℕ):ℚ)/(1:ℕ))*(H:ℚ)+
   ((((w.Cd+max ((4*W_Phi)/wY) (4*B)+B)*q₀*B+w.Ch*B:ℕ):ℚ)/(1:ℕ)):=by
 unfold IAu at L6
 simp only[Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at L6
 rcases L6 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,Hrv⟩,Heb⟩,Tj⟩,hqaux⟩,EYP⟩,hBmul⟩,hC0h⟩,h4Bq⟩,
  HaI⟩,hP0⟩,hM0eq⟩,hMh⟩,EXd⟩,IdE⟩,Fot⟩,FHq⟩,IiJ⟩,
  Cxl⟩,GYK⟩,GYJ⟩
 set M_W:ℕ:=(4*W_Phi)/wY
 set M_B:ℕ:=max M_W (4*B)
 set AOF:ℕ:=(ubx.A-wY)+Dmr
 set BeK:ℕ:=N-wY
 set Azu:ℕ:=ubx.A-wY
 have K7:0<Azu:=by norm_num[Azu,ubx.A,wY]
 have K3:(0:ℚ)<(Azu:ℚ):=by exact_mod_cast K7
 have EMr:(0:ℚ)<(w.M0:ℚ):=by exact_mod_cast EYP
 have LL:Fintype.card Fld=2^192:=BF64.card_ext3
 have Mp:2*B*W_Phi<Fintype.card Fld:=by
  rw[LL];exact lt_trans Hrv (by norm_num)
 have Mc:(4*W_Phi/wY+B)*(4*W_Phi)<Fintype.card Fld:=by
  rw[LL];exact lt_trans Heb (by norm_num)
 have N2:8*(wY:ℤ)*w.A2o*(w.h0+1:ℤ)^2+
   16*(wY:ℤ)*((ubx.A:ℤ)-wY+10000)*(w.h0+1:ℤ)+((wY:ℤ)+2)^2<=
   64*(wY:ℤ)*w.P0*(w.h0+1:ℤ)^2:=by
  have AQ2:((ubx.A-wY:ℕ):ℤ)=(ubx.A:ℤ)-wY:=by norm_num[ubx.A,wY]
  have hZ:((8*wY*w.A2o*(w.h0+1)^2+
    16*wY*(ubx.A-wY+10000)*(w.h0+1)+(wY+2)^2:ℕ):ℤ)<=
    ((64*wY*w.P0*(w.h0+1)^2:ℕ):ℤ):=by exact_mod_cast hP0
  push_cast [AQ2] at hZ;exact hZ
 have N0:(w.M0:ℤ)+w.P0=(ubx.A:ℤ)-wY:=by
  have AQ2:((ubx.A-wY:ℕ):ℤ)=(ubx.A:ℤ)-wY:=by norm_num[ubx.A,wY]
  have hZ:((w.M0+w.P0:ℕ):ℤ)=((ubx.A-wY:ℕ):ℤ):=by exact_mod_cast hM0eq
  push_cast [AQ2] at hZ;exact hZ
 have Md:(AOF:ℤ)=(ubx.A:ℤ)-wY+Dmr:=by
  dsimp only[AOF];push_cast [show ((ubx.A-wY:ℕ):ℤ)=(ubx.A:ℤ)-wY by norm_num[ubx.A,wY]];rfl
 have Lw:(2*(w.h0:ℚ)-1)+(((N-wY:ℕ):ℚ)/((ubx.A-wY:ℕ):ℚ))*
   (1+(2*(wY:ℚ)-1)*(2*(w.h0:ℚ)-1)+2*((w.h0-(2*wY+1):ℕ):ℚ))<=(w.Cd:ℚ):=by
  have h2h:1<=2*w.h0:=by clear * - Tj; omega
  have h2w:1<=2*wY:=by norm_num[wY]
  have hQ:(((2*w.h0-1)*Azu+BeK*(1+(2*wY-1)*(2*w.h0-1)+2*(w.h0-(2*wY+1))):ℕ):ℚ)<=
    (w.Cd:ℚ)*(Azu:ℚ):=by exact_mod_cast EXd
  push_cast [Nat.cast_sub h2h,Nat.cast_sub h2w] at hQ
  change (2*(w.h0:ℚ)-1)+((BeK:ℚ)/(Azu:ℚ))*_<=(w.Cd:ℚ)
  have UA:(Azu:ℚ)≠0:=K3.ne'
  rw[show (2*(w.h0:ℚ)-1)+((BeK:ℚ)/(Azu:ℚ))*
     (1+(2*(wY:ℚ)-1)*(2*(w.h0:ℚ)-1)+2*((w.h0-(2*wY+1):ℕ):ℚ))=
    ((2*(w.h0:ℚ)-1)*(Azu:ℚ)+(BeK:ℚ)*
     (1+(2*(wY:ℚ)-1)*(2*(w.h0:ℚ)-1)+2*((w.h0-(2*wY+1):ℕ):ℚ)))/(Azu:ℚ) by
   rw[add_div,mul_div_cancel_right₀ _ UA,mul_div_right_comm]]
  rw[div_le_iff₀ K3];linarith only[hQ]
 have MM:((2*AOF*2003000*4:ℕ):ℚ)/(w.M0:ℚ)+(N:ℚ)<=(w.Cd:ℚ):=by
  have hQ:((2*AOF*2003000*4+N*w.M0:ℕ):ℚ)<=(w.Cd:ℚ)*(w.M0:ℚ):=by exact_mod_cast Fot
  rw[show ((2*AOF*2003000*4:ℕ):ℚ)/(w.M0:ℚ)+(N:ℚ)=
    (((2*AOF*2003000*4:ℕ):ℚ)+(N:ℚ)*(w.M0:ℚ))/(w.M0:ℚ) by
   rw[add_div,mul_div_cancel_right₀ _ EMr.ne']]
  rw[div_le_iff₀ EMr];push_cast at hQ ⊢;linarith only[hQ]
 have M9:((16*AOF*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ)<=(w.Cd:ℚ):=by
  have hQ:((16*AOF*N+N*10000^2:ℕ):ℚ)<=(w.Cd:ℚ)*(10000^2:ℚ):=by exact_mod_cast FHq
  rw[show ((16*AOF*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ)=
    (((16*AOF*N:ℕ):ℚ)+(N:ℚ)*(10000^2:ℚ))/(10000^2:ℚ) by ring]
  rw[div_le_iff₀ (by norm_num)];push_cast at hQ ⊢;linarith only[hQ]
 have Lx:(q₀:ℚ)*((((N-wY:ℕ):ℚ)/((ubx.A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ))<=(w.Ch:ℚ):=by
  have hQ:((q₀*(BeK+(N-wY-1)*Azu):ℕ):ℚ)<=(w.Ch:ℚ)*(Azu:ℚ):=by exact_mod_cast Cxl
  change (q₀:ℚ)*(((BeK:ℚ)/(Azu:ℚ))+((N-wY-1:ℕ):ℚ))<=(w.Ch:ℚ)
  rw[show (q₀:ℚ)*(((BeK:ℚ)/(Azu:ℚ))+((N-wY-1:ℕ):ℚ))=
    ((q₀:ℚ)*((BeK:ℚ)+((N-wY-1:ℕ):ℚ)*(Azu:ℚ)))/(Azu:ℚ) by field_simp[K3.ne']]
  rw[div_le_iff₀ K3];push_cast at hQ;linarith only[hQ]
 have MP:((2*AOF*2003000*(2*q₀+2):ℕ):ℚ)/(w.M0:ℚ)<=(w.Ch:ℚ):=by
  rw[div_le_iff₀ EMr];exact_mod_cast GYK
 have MN:((2*AOF*(4*q₀+1):ℕ):ℚ)/(10000:ℚ)<=(w.Ch:ℚ):=by
  rw[div_le_iff₀ (by norm_num)];exact_mod_cast GYJ
 have N1:79<=w.h0/\ w.P0<=1500/\
   (2*(ubx.A -wY)<=w.M0*(w.h0+1)/\
    (2*(w.h0:ℚ) -1)+(((N -wY:ℕ):ℚ)/((ubx.A -wY:ℕ):ℚ))*
     (1+(2*(wY:ℚ) -1)*(2*(w.h0:ℚ) -1)+2*((w.h0 -(2*wY+1):ℕ):ℚ))+
     ((max (4*W_Phi/wY) (4*B):ℕ):ℚ)<=(w.Cd:ℚ)/\
    (1:ℚ)+((max (4*W_Phi/wY) (4*B):ℕ):ℚ)<=(w.Cd:ℚ)/\
    ((2*AOF*2003000*4:ℕ):ℚ)/(w.M0:ℚ)+(N:ℚ)+
     ((max (4*W_Phi/wY) (4*B):ℕ):ℚ)<=(w.Cd:ℚ)/\
    (q₀:ℚ)*((((N -wY:ℕ):ℚ)/((ubx.A -wY:ℕ):ℚ))+((N -wY -1:ℕ):ℚ))+
     (q₀:ℚ)*((w.Arv:ℚ)+(4*W_Phi/wY:ℕ))<=(w.Ch:ℚ)/\
    ((2*AOF*2003000*(2*q₀+2):ℕ):ℚ)/(w.M0:ℚ)+
     (q₀:ℚ)*((w.Arv:ℚ)+(4*W_Phi/wY:ℕ))<=(w.Ch:ℚ)):=by
  obtain ⟨⟨CjN,Ett⟩,⟨⟨⟨⟨⟨hA,hCa⟩,hC1⟩,hC7⟩,hHa⟩,hH7⟩⟩:=hMh
  . refine ⟨CjN,Ett,hA,?_,?_,?_,?_,?_⟩
    . have h2h : 1 <= 2 * w.h0 := by clear * - Tj; omega
      have h2w:1<=2*wY:=by norm_num [wY]
      have hQ:(((2*w.h0 -1)*Azu+BeK*(1+(2*wY -1)*(2*w.h0 -1)+2*(w.h0 -(2*wY+1)))+
        M_B*Azu:ℕ):ℚ)<=(w.Cd:ℚ)*(Azu:ℚ):=by exact_mod_cast hCa
      push_cast [Nat.cast_sub h2h,Nat.cast_sub h2w] at hQ
      change (2*(w.h0:ℚ) -1)+((BeK:ℚ)/(Azu:ℚ))*_+(M_B:ℚ)<=(w.Cd:ℚ)
      apply le_of_mul_le_mul_right _ K3
      rw [add_mul,add_mul,mul_right_comm ((BeK:ℚ)/(Azu:ℚ)),div_mul_cancel₀ _ K3.ne']
      linarith only[hQ]
    . exact_mod_cast hC1
    . have hQ:((2*AOF*2003000*4+(N+M_B)*w.M0:ℕ):ℚ)<=(w.Cd:ℚ)*(w.M0:ℚ):=by
       exact_mod_cast hC7
      change ((2*AOF*2003000*4:ℕ):ℚ)/(w.M0:ℚ)+(N:ℚ)+(M_B:ℚ)<=(w.Cd:ℚ)
      apply le_of_mul_le_mul_right _ EMr
      rw [add_mul,add_mul,div_mul_cancel₀ _ EMr.ne']
      push_cast at hQ ⊢;linarith only[hQ]
    . have hQ:((q₀*(BeK+(N -wY -1)*Azu)+q₀*(w.Arv+M_W)*Azu:ℕ):ℚ)<=
        (w.Ch:ℚ)*(Azu:ℚ):=by exact_mod_cast hHa
      change (q₀:ℚ)*(((BeK:ℚ)/(Azu:ℚ))+((N -wY -1:ℕ):ℚ))+
        (q₀:ℚ)*((w.Arv:ℚ)+(M_W:ℚ))<=(w.Ch:ℚ)
      apply le_of_mul_le_mul_right _ K3
      rw [add_mul,mul_assoc,add_mul,div_mul_cancel₀ _ K3.ne']
      push_cast at hQ;linarith only[hQ]
    . have hQ:((2*AOF*2003000*(2*q₀+2)+q₀*(w.Arv+M_W)*w.M0:ℕ):ℚ)<=
        (w.Ch:ℚ)*(w.M0:ℚ):=by exact_mod_cast hH7
      change ((2*AOF*2003000*(2*q₀+2):ℕ):ℚ)/(w.M0:ℚ)+
        (q₀:ℚ)*((w.Arv:ℚ)+(M_W:ℚ))<=(w.Ch:ℚ)
      apply le_of_mul_le_mul_right _ EMr
      rw [add_mul,div_mul_cancel₀ _ EMr.ne']
      push_cast at hQ ⊢;linarith only[hQ]
 have DIg:=RWP Kc Kl q₀ B9X Φ B H W_Phi m Dmr hΦ hB hH EeA Mp Mc
  S P Az hP Asl AeP AV1 Ar4 FH1
  w.h0 w.Arv w.A2o w.P0 w.M0 AOF Tj hqaux EYP hBmul hC0h h4Bq HaI N2 N0 Md
  (w.Cd:ℚ) (w.Ch:ℚ) N1 Lw (by exact_mod_cast IdE) MM M9
  (by exact_mod_cast IiJ) Lx MP MN
 dsimp only at DIg
 have Mx:(w.Cd:ℚ)*((H:ℚ)+(q₀:ℚ)*(B:ℚ))+
   ((max (4*W_Phi/wY:ℕ) (4*B):ℕ)+(B:ℚ))*((H:ℚ)+(q₀:ℚ)*(B:ℚ))+
   (w.Ch:ℚ)*(B:ℚ)+(H:ℚ)=
   (((w.Cd+M_B+B+1:ℕ):ℚ)/(1:ℕ))*(H:ℚ)+
   ((((w.Cd+M_B+B)*q₀*B+w.Ch*B:ℕ):ℚ)/(1:ℕ)):=by
  dsimp only[M_B,M_W];push_cast;ring
 rw[Mx] at DIg
 exact DIg
private lemma Lo (B H q₀ BeK Azu WV c0:ℚ) (K7:Azu≠0):
  (2*B-1)*H+(BeK/Azu)*(q₀*B+H*WV)+q₀*c0*B=
  (((2*B-1)*Azu+BeK*WV)/Azu)*H+
  ((BeK*q₀*B+q₀*c0*B*Azu)/Azu):=by
 field_simp[K7];ring
private lemma N5 (K2 N_ A_ B H q₀:ℕ)
  (hB1:1<=B) (L7:1<=2*K2) (K7:0<A_-K2):
  let BeK:ℕ:=N_-K2
  let Azu:ℕ:=A_-K2
  let WV:ℕ:=1+(2*K2-1)*(2*B-1)+2*(B-(2*K2+1))
  let K4:ℕ:=(2*B-1)*Azu+BeK*WV
  let K6:ℕ:=BeK*q₀*B+q₀*(N_-K2-1)*B*Azu
  (2*(B:ℚ)-1)*(H:ℚ)+
   (((BeK:ℕ):ℚ)/((Azu:ℕ):ℚ))*((q₀:ℚ)*(B:ℚ)+(H:ℚ)*
    (1+(2*(K2:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*K2+1):ℕ):ℚ)))+
   (q₀:ℚ)*((N_-K2-1:ℕ):ℚ)*(B:ℚ)=
  (((K4:ℕ):ℚ)/(Azu:ℚ))*(H:ℚ)+(((K6:ℕ):ℚ)/(Azu:ℚ)):=by
 intro BeK Azu WV K4 K6
 have K3:(0:ℚ)<(Azu:ℚ):=by exact_mod_cast K7
 have LI:1<=2*B:=by omega
 have Mr:1+(2*(K2:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*K2+1):ℕ):ℚ)=(WV:ℚ):=by
  dsimp only[WV]
  push_cast [Nat.cast_sub L7,Nat.cast_sub LI]
  ring
 have M8:(K4:ℚ)=(2*(B:ℚ)-1)*(Azu:ℚ)+(BeK:ℚ)*(WV:ℚ):=by
  dsimp only[K4]
  rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub LI,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
 have M5:(K6:ℚ)=
   (BeK:ℚ)*(q₀:ℚ)*(B:ℚ)+(q₀:ℚ)*((N_-K2-1:ℕ):ℚ)*(B:ℚ)*(Azu:ℚ):=by
  dsimp only[K6]
  simp only[Nat.cast_add,Nat.cast_mul]
 rw[Mr,M8,M5]
 exact Lo (B:ℚ) (H:ℚ) (q₀:ℚ) (BeK:ℚ) (Azu:ℚ) (WV:ℚ) ((N_-K2-1:ℕ):ℚ) K3.ne'
private lemma N4 (K2 N_ A_ B H q₀:ℕ)
  (hB1:1<=B) (K7:0<A_-K2):
  let BeK:ℕ:=N_-K2
  let Azu:ℕ:=A_-K2
  let WV:ℕ:=1+(2*K2-1)*(2*B-1)+2*(B-(2*K2+1))
  let K4:ℕ:=(2*B-1)*Azu+BeK*WV
  let K6:ℕ:=BeK*q₀*B+q₀*(N_-K2-1)*B*Azu
  (H:ℚ)<=(((K4:ℕ):ℚ)/(Azu:ℚ))*(H:ℚ)+(((K6:ℕ):ℚ)/(Azu:ℚ)):=by
 intro BeK Azu WV K4 K6
 have K3:(0:ℚ)<(Azu:ℚ):=by exact_mod_cast K7
 have h1:(1:ℚ)<=((K4:ℕ):ℚ)/(Azu:ℚ):=by
  rw[le_div_iff₀ K3,one_mul]
  have MZ:1<=2*B-1:=by omega
  have:Azu<=K4:=Nat.le_trans (Nat.le_mul_of_pos_left Azu MZ) (Nat.le_add_right _ _)
  exact_mod_cast this
 have h2:(0:ℚ)<=((K6:ℕ):ℚ)/(Azu:ℚ):=by positivity
 have hH0:(0:ℚ)<=(H:ℚ):=by positivity
 calc
  (H:ℚ)=1*(H:ℚ)+0:=by ring
  _<=(((K4:ℕ):ℚ)/(Azu:ℚ))*(H:ℚ)+(((K6:ℕ):ℚ)/(Azu:ℚ)):=
   add_le_add (mul_le_mul_of_nonneg_right h1 hH0) h2
private lemma N7
  (Kc Kl:Idx->Fld) (B H q₀:ℕ) (EW4:1<=q₀) (hB1:1<=B)
  (Φ:Polynomial (Polynomial (Polynomial Fld)))
  (hΦ:Φ≠0) (hB:Φ.natDegree<=B) (hH:∀ j a,((Φ.coeff j).coeff a).natDegree<=H)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP:∀ z∈S,(P z).natDegree<=wY)
  (Asl:∀ z∈S,triEval Φ z (P z)=0)
  (AeP:∀ z∈S,ubx.A<=(Az z).card)
  (AV1:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q₀*Kl i)
  (Ar4:∀ z∈S,ufs Kc Kl (Az z)):
  let BeK:ℕ:=N-wY
  let Azu:ℕ:=ubx.A-wY
  let WV:ℕ:=1+(2*wY-1)*(2*B-1)+2*(B-(2*wY+1))
  let K4:ℕ:=(2*B-1)*Azu+BeK*WV
  let K6:ℕ:=BeK*q₀*B+q₀*(N-wY-1)*B*Azu
  (S.card:ℚ)<=(((K4:ℕ):ℚ)/(Azu:ℚ))*(H:ℚ)+(((K6:ℕ):ℚ)/(Azu:ℚ)):=by
 have C9i:=un4 Kc Kl q₀ EW4 Φ B H hΦ hB hH S P Az
  hP Asl AeP (fun z hz i hi=>(AV1 z hz i).mp hi) Ar4
 have K7:0<ubx.A-wY:=by norm_num[ubx.A,wY]
 have L7:1<=2*wY:=by norm_num[wY]
 have MT:uhQ q₀ B H=_:=N5 wY N ubx.A B H q₀ hB1 L7 K7
 rw[MT] at C9i
 exact C9i.trans (max_le (N4 wY N ubx.A B H q₀ hB1 K7) le_rfl)
theorem M2V
  (Kc Kl:Idx->Fld) (m B H W_Phi Dmr q₀ Kw:ℕ) (w:AQc)
  (B9X:q₀=1\/q₀=2)
  (checked:uhe.A1e m B W_Phi Dmr q₀ H Kw w=true)
  (Φ:Polynomial (Polynomial (Polynomial Fld)))
  (hΦ:Φ≠0)
  (EeA:ucT.Weighted.Vi Φ wY<=W_Phi)
  (hB:Φ.natDegree<=B)
  (hH:∀ j a,((Φ.coeff j).coeff a).natDegree<=H)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP:∀ z∈S,(P z).natDegree<=wY)
  (Asl:∀ z∈S,triEval Φ z (P z)=0)
  (AeP:∀ z∈S,ubx.A<=(Az z).card)
  (AV1:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q₀*Kl i)
  (Ar4:∀ z∈S,ufs Kc Kl (Az z))
  (FH1:∀ z∈S,
   (ucT.Weighted.Vi Φ wY:ℤ) -
    (∑ i∈Az z,(ucV.YJ Φ (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i):ℤ))+
    (2*m:ℤ)*((Az z).card-(ubx.A:ℤ))<=(Dmr:ℤ)):
  (S.card:ℚ)<=(Kw:ℚ):=by
 by_cases hh:w.Inb=true
 .simp only[uhe.A1e,hh,if_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  have EZv:=N8 Kc Kl 1 m B H W_Phi Dmr q₀ w B9X checked.1 Φ hΦ EeA hB hH S P Az hP Asl AeP AV1 Ar4 FH1
  simp only[Nat.cast_one,div_one] at EZv
  apply EZv.trans
  have C6V:=checked.2
  rw[Nat.add_assoc] at C6V
  exact_mod_cast C6V
 .simp only[uhe.A1e,if_neg hh,decide_eq_true_eq] at checked
  have hq:1<=q₀:=by omega
  have C9i:=N7 Kc Kl B H q₀ hq checked.1 Φ hΦ hB hH S P Az hP Asl AeP AV1 Ar4
  apply C9i.trans
  let den:=ubx.A-wY
  let num:=N-wY
  let WV:=1+(2*wY-1)*(2*B-1)+2*(B-(2*wY+1))
  let k:=(2*B-1)*den+num*WV
  let c:=num*q₀*B+q₀*(N-wY-1)*B*den
  change ((k:ℚ)/(den:ℚ))*(H:ℚ)+(c:ℚ)/(den:ℚ)<=(Kw:ℚ)
  rw[div_mul_eq_mul_div,<-add_div]
  apply (div_le_iff₀ (by decide:(0:ℚ)<(den:ℚ))).mpr
  have HaD:k*H+c<=Kw*den:=by
   simpa only [k,c,den,num,WV,N,wY,ubx.A,Nat.add_assoc] using checked.2
  exact_mod_cast HaD
end uAQR
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ucK uACs
open u9O ucU ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (A Tg ufs)
open scoped BigOperators
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure Bju where
 AHA:Yf
 d:ℕ
 WP:ℕ
 B:ℕ
 D:ℕ
 witness:udo.AQc
def Ofk (q:ℕ):=q*2100000000000000000
def Sxp (BJ1 BbC budget:ℕ) (t:Bju) (q:ℕ):Bool:=
 let p:=t.AHA
 let h:=1902+q
 decide (p.q=q/\0<p.m/\t.d<=p.m/\1<=p.s/\p.lo<p.hi/\p.hi*wY<=p.CHi/\
  p.CHi<=p.W/\p.s*h+h+q*max (p.W/(wY-1)) (p.s+2*(p.m+2*t.d))<=p.Kw/\
  (p.W:ℤ)<(2*(p.m:ℤ)+3*t.d)*A-t.d*((p.CHi:ℤ)-(wY-1:ℕ)-(BJ1:ℤ))/\
  p.W+p.s*(p.CHi-(wY-1))<=t.WP/\t.WP/wY<=t.B/\p.s*BbC<=t.D) &&
 uhe.A1e (p.m-t.d) t.B t.WP t.D q p.Kw budget t.witness
def Sxq (BbC:ℕ) (t:Bju) (q:ℕ):Bool:=
 Sxp 20972 BbC (Ofk q) t q
end ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
section
namespace ProximityPrize.SubmissionBinaryLower.BinaryRowFive
open BinaryWeightedMultiplicity
open u3W udo
set_option maxHeartbeats 2000000
end ProximityPrize.SubmissionBinaryLower.BinaryRowFive
end
section
namespace ProximityPrize.SubmissionBinaryLower.BinaryLargeGap
open BinaryWeightedMultiplicity
open uACs
end ProximityPrize.SubmissionBinaryLower.BinaryLargeGap
end
section
namespace ProximityPrize.SubmissionBinaryLower.BinaryLargeGap
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw
open ubx (A ufs)
open udD (VJ)
open BinaryWeightedMultiplicity u9O ucU ucK
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def Fkd (k:I->ℕ) (S:Finset I) (j:ℕ):ℕ:=
 (S.filter fun i=>min (k i) 3=j).card
theorem AsL:Fintype.card I=N:=by
 rw[BinaryIRSProfile.card_index]
 rfl
def LI5 (ON A6W:ℕ->ℕ) (W:ℕ) (j:Fin 23):ℚ:=
 if j.val<4 then (ON j.val:ℚ)/N
 else if 5<=j.val/\j.val<=8 then (A6W (j.val-5):ℚ)/N
 else if j.val=22 then (W:ℚ)/wY else 0
noncomputable def Ask (k:I->ℕ) (S:Finset I) (W:ℕ):Fin 23->ℚ:=
 LI5 (count k) (Fkd k S) W
end ProximityPrize.SubmissionBinaryLower.BinaryLargeGap
end
section
namespace ProximityPrize.SubmissionBinaryLower.u3U
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open u9O ucU
open BinaryWeightedMultiplicity
open BinaryLargeGap (Fkd Ask LI5 AsL)
open scoped BigOperators
set_option maxRecDepth 2500
set_option maxHeartbeats 800000
local notation "I" => BinaryIRSProfile.Index
noncomputable def EXb (k:I->ℕ) (U:Finset I):ℤ:=
 (Fkd k U 1:ℤ)+2*Fkd k U 2+4*Fkd k U 3+count k 2+2*count k 3
structure TGH (q:ℕ) (t:Bju):Prop where
 sound:Sxq 20971 t q=true
 uniform:t.d=0
 degree:t.B<=1314
 TGB:t.AHA.Kw<2^192
 lo:t.AHA.lo=5242874/1048575
 hi:t.AHA.hi=28/5
end ProximityPrize.SubmissionBinaryLower.u3U
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAYQ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open scoped BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation (priority := high) "X" => Polynomial.X
theorem SVl {R:Type*} [CommRing R] (h g:R[X]) (p:R) (hd:h.natDegree=4)
  (gd:g.natDegree<=5):
  (taylor p h).resultant (taylor p g) 4 5=h.resultant g 4 5:=by
 obtain ⟨k,e⟩:=Nat.exists_eq_add_of_le gd
 have th:(taylor p h).natDegree=4:=(natDegree_taylor _ _).trans hd
 have tg:(taylor p g).natDegree=g.natDegree:=natDegree_taylor _ _
 conv_lhs=>arg 4;rw[e,<-tg]
 conv_rhs=>arg 4;rw[e]
 rw[resultant_add_right_deg _ _ _ _ k le_rfl,resultant_add_right_deg _ _ _ _ k le_rfl]
 have e1:(taylor p h).coeff 4=h.coeff 4:=by
  calc
   _=(taylor p h).leadingCoeff:=by rw[<-th,coeff_natDegree]
   _=h.leadingCoeff:=leadingCoeff_taylor _ _
   _=_:=by rw[<-coeff_natDegree,hd]
 rw[e1]
 have commute:=resultant_taylor h g p
 rw[natDegree_taylor,natDegree_taylor,hd] at commute
 rw[tg,commute]
end ProximityPrize.SubmissionBinaryLower.uAYQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uBQy
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucn ukp ubY
open uAYQ
open scoped BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uBQy
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucB
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
section Ring
variable {R:Type*} [CommRing R]
noncomputable def Uu (a b c:R):R[X]:=C a*X^4+C b*X^2+C c
theorem u8H (a b c:R):(Uu a b c).natDegree<=4:=by
 unfold Uu
 apply (natDegree_add_le _ _).trans
 apply max_le
 .apply (natDegree_add_le _ _).trans
  exact max_le (natDegree_C_mul_X_pow_le a 4) ((natDegree_C_mul_X_pow_le b 2).trans (by decide))
 .simp
private def block (a b c A B D:R):Matrix (Fin 4) (Fin 4) R:=
 Matrix.of ![![D,0,c,0],![B,D,b,c],![A,B,a,b],![0,A,0,a]]
private def K8:Fin 4 ⊕ Fin 4 ≃ Fin 8 where
 toFun:=Sum.elim (fun i=>⟨2*i.val,by omega⟩) (fun i=>⟨2*i.val+1,by omega⟩)
 invFun i:=if i.val % 2=0 then Sum.inl ⟨i.val/2,by omega⟩
  else Sum.inr ⟨i.val/2,by omega⟩
 left_inv:=by rintro (i|i)<;>fin_cases i<;>decide
 right_inv:=by intro i;fin_cases i<;>decide
private lemma L5 (a b c:R) (k:ℕ):
  (Uu a b c).coeff k=if k=4 then a else if k=2 then b else if k=0 then c else 0:=by
 unfold Uu;simp only[coeff_add,coeff_C_mul_X_pow,coeff_C]
 rcases k with _|_|_|_|_|k<;>simp
private lemma LC (a b c:R) (k:ℕ) (hk:k % 2=1):(Uu a b c).coeff k=0:=by
 rw[L5];split_ifs<;>first | rfl | omega
private lemma Kj (p q:R[X]) (i j:Fin 8):
  Polynomial.sylvester p q 4 4 i j=
   if j.val<4 then
    if j.val<=i.val/\ i.val<=j.val+4 then q.coeff (i.val -j.val) else 0
   else
    if j.val -4<=i.val/\ i.val<=j.val then p.coeff (i.val -(j.val -4)) else 0:=by
 simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases]
 by_cases h:j.val<4
 .simp only[h,↓reduceDIte,↓reduceIte,Fin.castLT,Set.mem_Icc]
 .have hj4:j.val -4+4=j.val:=by omega
  simp only[h,↓reduceDIte,↓reduceIte,Fin.subNat,Fin.val_cast,Set.mem_Icc,hj4,eqRec_eq_cast,cast_eq]
private theorem N6 (a b c A B D:R):
  Matrix.reindex K8.symm K8.symm
   (Polynomial.sylvester (Uu a b c) (Uu A B D) 4 4)=
   Matrix.fromBlocks (block a b c A B D) 0 0 (block a b c A B D):=by
 ext i j
 rcases i with i|i<;>rcases j with j|j
 .simp only[Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.fromBlocks_apply₁₁,
   Equiv.symm_symm,K8,Equiv.coe_fn_mk,Sum.elim_inl,Kj]
  fin_cases i<;>fin_cases j<;>(dsimp only;simp only[block,Matrix.of_apply,Fin.isValue,Fin.val_zero,Fin.val_one,Fin.val_two,Fin.val_mk,show (3:Fin 4).val=3 from rfl,L5];split_ifs<;>first | rfl | contradiction | omega)
 .simp only[Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.fromBlocks_apply₁₂,
   Matrix.zero_apply,Equiv.symm_symm,K8,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,Kj]
  split_ifs<;>first | rfl | exact LC _ _ _ _ (by omega)
 .simp only[Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.fromBlocks_apply₂₁,
   Matrix.zero_apply,Equiv.symm_symm,K8,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,Kj]
  split_ifs<;>first | rfl | exact LC _ _ _ _ (by omega)
 .simp only[Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.fromBlocks_apply₂₂,
   Equiv.symm_symm,K8,Equiv.coe_fn_mk,Sum.elim_inr,Kj]
  fin_cases i<;>fin_cases j<;>(dsimp only;simp only[block,Matrix.of_apply,Fin.isValue,Fin.val_zero,Fin.val_one,Fin.val_two,Fin.val_mk,show (3:Fin 4).val=3 from rfl,L5];split_ifs<;>first | rfl | contradiction | omega)
variable [CharP R 2]
private theorem Lq (a b c A B D:R):
  (block a b c A B D).det=(a*D+c*A)^2+(a*B+b*A)*(b*D+c*B):=by
 rw[Matrix.det_succ_row_zero]
 simp[Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,block,Matrix.of_apply,
  show Fin.succAbove (2:Fin 4) (2:Fin 3)=3 by decide]
 have DeW:(2:R)=0:=CharP.cast_eq_zero R 2
 linear_combination -DeW*(a*b*B*D+2*a*c*A*D+b*c*A*B)
theorem SB6 (a b c A B D:R):
  resultant (Uu a b c) (Uu A B D) 4 4=
   ((a*D+c*A)^2+(a*B+b*A)*(b*D+c*B))^2:=by
 rw[resultant,<-Matrix.det_reindex_self K8.symm,N6,
  Matrix.det_fromBlocks_zero₂₁,Lq]
 ring
end Ring
theorem SfX {R:Type*} [CommRing R] [Nontrivial R] (h v:R[X])
  (hd:h.natDegree<=4) (vd:v.natDegree<=4):
  h.resultant (X*v) 4 5=(h.coeff 0)*(h.resultant v 4 4):=by
 obtain ⟨l,e⟩:=Nat.exists_eq_add_of_le vd
 have dx:(X*v).natDegree<=1+v.natDegree:=natDegree_mul_le.trans (by simp)
 have hg:=resultant_mul_right h (Polynomial.X:R[X]) v 4 hd
 simp only[natDegree_X] at hg
 have hx:h.resultant Polynomial.X 4 1=h.coeff 0:=by
  calc
   _=h.resultant ((Polynomial.X:R[X])^(1:ℕ)) 4 1:=by rw[pow_one]
   _=(-1:R)^(4*1:ℕ)*(h.coeff 0)^(1:ℕ):=resultant_X_pow_right h 4 1 hd
   _=_:=by ring
 rw[hx] at hg
 calc
  _=(h.coeff 4)^l*h.resultant (X*v) 4 (1+v.natDegree):=by
   have num:(5:ℕ)=(1+v.natDegree)+l:=by omega
   conv_lhs=>arg 4;rw[num]
   exact resultant_add_right_deg _ _ _ _ _ dx
  _=_:=by
   have pad:h.resultant v 4 4=(h.coeff 4)^l*h.resultant v 4 v.natDegree:=by
    conv_lhs=>arg 4;rw[e]
    exact resultant_add_right_deg _ _ _ _ l le_rfl
   rw[pad,hg]
   ring
section Domain
variable {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
omit [IsDomain R] in
private theorem IC5 (a b c v:R):
  taylor v (Uu a b c)=Uu a b (c+b*v^2+a*v^4):=by
 have f4:(X+C v:R[X])^4=X^4+(C v)^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,<-pow_mul,<-pow_mul]
 unfold Uu
 simp only[map_add,taylor_mul,taylor_C,taylor_X_pow]
 rw[f4,add_pow_char _ _ 2]
 simp only[<-map_pow,map_mul]
 ring
omit [IsDomain R] [CharP R 2] in
private theorem Nr (a b c:R) (an:a≠0):(Uu a b c).natDegree=4:=by
 apply le_antisymm (u8H _ _ _)
 apply le_natDegree_of_ne_zero
 simpa [Uu,coeff_C_mul_X_pow,coeff_add,coeff_C] using an
theorem Rqs (a b c A B D v w p q r M k:R)
  (an:a≠0)
  (pa:a*D+c*A=p^2) (qb:a*B+b*A=q^2) (rc:b*D+c*B=r^2)
  (K9:p^2+q*r=M^2*k):
  let h:=Uu a b c
  let g:=Uu A B D
  let f:=(X+C v)*g+C w*h
  h.resultant f 4 5=(c+b*v^2+a*v^4)*M^8*k^4:=by
 dsimp only
 let h:=Uu a b c
 let g:=Uu A B D
 let f:=(X+C v)*g+C w*h
 change h.resultant f 4 5=_
 have hD:h.natDegree=4:=Nr _ _ _ an
 have fd:f.natDegree<=5:=by
  apply (natDegree_add_le _ _).trans
  apply max_le
  .exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_add_C v).le (u8H _ _ _))
  .exact natDegree_mul_le.trans (by rw[natDegree_C,hD];decide)
 let d:=c+b*v^2+a*v^4
 let E:=D+B*v^2+A*v^4
 let h1:=Uu a b d
 let g1:=Uu A B E
 have f1:taylor v f=X*g1+C w*h1:=by
  have dv:(C v+C v:R[X])=0:=CharTwo.add_self_eq_zero _
  unfold f
  simp only[map_add,taylor_mul,taylor_X,taylor_C,add_assoc,dv,add_zero,h,g,
   IC5,h1,g1,d,E]
 have clean:h1.resultant (X*g1+C w*h1) 4 5=h1.resultant (X*g1) 4 5:=by
  rw[mul_comm (C w) h1]
  exact resultant_add_mul_right h1 _ (C w) 4 5 (by rw[natDegree_C];decide) (u8H _ _ _)
 have transform:h.resultant f 4 5=h1.resultant (X*g1) 4 5:=by
  rw[<-uAYQ.SVl h f v hD fd,f1]
  change (taylor v (Uu a b c)).resultant _ _ _=_
  rw[IC5]
  exact clean
 rw[transform,SfX _ _ (u8H _ _ _) (u8H _ _ _)]
 have Ls:h1.coeff 0=d:=by simp[h1,Uu,coeff_C]
 rw[Ls,show h1.resultant g1 4 4=_ from SB6 _ _ _ _ _ _]
 have p':a*E+d*A=p^2+q^2*v^2:=by
  unfold E d
  linear_combination pa+v^2*qb+CharTwo.add_self_eq_zero (a*A*v^4)
 have r':b*E+d*B=r^2+q^2*v^4:=by
  unfold E d
  linear_combination rc+v^4*qb+CharTwo.add_self_eq_zero (b*B*v^2)
 rw[p',r',qb]
 have e:(p^2+q^2*v^2)^2+q^2*(r^2+q^2*v^4)=(p^2+q*r)^2:=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination CharTwo.add_self_eq_zero (q^4*v^4)
 rw[e,K9]
 ring
end Domain
section Field
variable {K:Type*} [Field K] [CharP K 2]
end Field
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubY
open ucP udk
local notation "K" => BinaryIRSProfile.Field
end ProximityPrize.SubmissionBinaryLower.ucB
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucB
open Polynomial ubY ucP udk
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
noncomputable abbrev KT:K[X]→+*E:=algebraMap K[X] E
noncomputable abbrev iV {D:Mt} (S:Ra D):E:=
 KT S.R/KT (S.p.comp (X^2))
noncomputable abbrev HRt {D:Mt} (S:Ra D):E:=
 KT S.R.derivative/KT (S.p.comp (X^2))
private theorem Nt {F:Type*} [Field F] (d r rp a ap p:F)
  (dn:d≠0) (line:ap*r+a*rp=d*p):
  p=ap*(r/d)+a*(rp/d):=by
 field_simp
 linear_combination -line
theorem unF {D:Mt} (S:Ra D):
  D.f1.map KT=Uu (KT (D.gj 2)) (KT (D.gj 1)) (KT (D.gj 0))/\
  D.f0.map KT=(X+C (iV S))*
    Uu (KT (D.gj 2).derivative) (KT (D.gj 1).derivative)
     (KT (D.gj 0).derivative)+C (HRt S)*(D.f1.map KT):=by
 have form:D.f1.map KT=Uu (KT (D.gj 2)) (KT (D.gj 1)) (KT (D.gj 0)):=by
  rw[D.umE,Fin.sum_univ_three]
  simp[Uu]
  ring
 have δn:S.p.comp (X^2)≠0:=fun z=>S.hp ((uhb _).mp z)
 have dn:KT (S.p.comp (X^2))≠0:=fun h=>
  δn ((IsFractionRing.injective K[X] E) (h.trans (map_zero KT).symm))
 have pj (j:Fin 3):KT ((D.Pj j).comp (X^2))=
   KT (D.gj j).derivative*iV S+KT (D.gj j)*HRt S:=by
  have e:=congrArg KT (uk2 S j)
  rw[derivative_mul,map_add,map_mul,map_mul,map_mul] at e
  exact Nt _ _ _ _ _ _ dn e
 refine ⟨form,?_⟩
 rw[form,D.uwq,Fin.sum_univ_three]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,Polynomial.map_add,Polynomial.map_mul,
  Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,pj,<-ulj,Uu,
  map_add,map_mul]
 norm_num
 ring
private theorem N9 {F:Type*} [Field F] [CharP F 2]
  (h f:F[X]) (a b c a' b' c' v vd p q r M k:F)
  (hf:h=Uu a b c) (ff:f=(X+C v)*Uu a' b' c'+C vd*h)
  (an:a≠0) (pa:a*c'+c*a'=p^2) (qb:a*b'+b*a'=q^2) (rc:b*c'+c*b'=r^2)
  (K9:p^2+q*r=M^2*k):
  resultant f h 5 4=(h.eval v)*M^8*k^4:=by
 rw[resultant_comm,show (5*4:ℕ)=20 by decide,show (-1:F)^20=1 by ring,one_mul,ff,hf]
 rw[Rqs a b c a' b' c' v vd p q r M k an pa qb rc K9]
 simp only[Uu,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 ring
theorem ICX {D:Mt} (S:Ra D)
  (p q r M k:E)
  (pa:KT (D.gj 2*D.gj 0).derivative=p^2)
  (qb:KT (D.gj 2*D.gj 1).derivative=q^2)
  (rc:KT (D.gj 1*D.gj 0).derivative=r^2)
  (K9:p^2+q*r=M^2*k):
  KT D.APd=((D.f1.map KT).eval (iV S))*M^8*k^4:=by
 obtain ⟨h,f⟩:=unF S
 have an:KT (D.gj 2)≠0:=fun z=>
  D.ucc ((IsFractionRing.injective K[X] E) (z.trans (map_zero KT).symm))
 have ap (u v:K[X]):KT (u*v).derivative=
   KT u*KT v.derivative+KT v*KT u.derivative:=by
  rw[derivative_mul,map_add,map_mul,map_mul]
  ring
 rw[ap] at pa qb rc
 have e:=N9 (D.f1.map KT) (D.f0.map KT)
  (KT (D.gj 2)) (KT (D.gj 1)) (KT (D.gj 0))
  (KT (D.gj 2).derivative) (KT (D.gj 1).derivative) (KT (D.gj 0).derivative)
  (iV S) (HRt S) p q r M k h f an pa qb rc K9
 unfold Mt.APd
 rw[<-resultant_map_map]
 exact e
theorem SPr {D:Mt} (S:Ra D)
  (p q r M k lam U At8:E)
  (pa:KT (D.gj 2*D.gj 0).derivative=p^2)
  (qb:KT (D.gj 2*D.gj 1).derivative=q^2)
  (rc:KT (D.gj 1*D.gj 0).derivative=r^2)
  (K9:p^2+q*r=M^2*k)
  (van:(D.f1.map KT).eval (iV S)=lam*KT (D.gj 2)*M^3*U*At8^4):
  KT D.APd=lam*M^11*KT (D.gj 2)*U*(k*At8)^4:=by
 rw[ICX S p q r M k pa qb rc K9,van]
 ring
end ProximityPrize.SubmissionBinaryLower.ucB
end
end
end UnitGroupOfTerminalNativeResultant6407
section UnitHasseEliminantRoot6407
section
section
namespace ProximityPrize.SubmissionBinaryLower.uBQv
open Polynomial ubl ubY ubY.Mt
open ubY.Ra udk
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uBQv
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAYN
open Polynomial ubl ubi ucn
open ubY ubY.Mt
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uAYN
end
section
namespace ProximityPrize.SubmissionBinaryLower.uef
open Polynomial ubl ubY ubY.Mt
open ubY.Ra udk ucP ueP
open uAYN
open scoped Classical BigOperators
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uef
end
section
namespace ProximityPrize.SubmissionBinaryLower.uef
open Polynomial ubl ubi ubY ubY.Mt
open ubY.Ra ucP uAYN
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open uby udk
open scoped Classical BigOperators
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uef
end
namespace ProximityPrize.SubmissionBinaryLower.uAYP
open Polynomial ubY ubi ubw ucn ucD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 5300
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem Lg (f:Nd K) (x y:K):
  (f.eval (C y)).comp (C x+X)=(VZ x y f).coeff 0:=by
 rw[coeff_zero_eq_eval_zero]
 unfold VZ
 rw[eval_comp,eval_add,eval_C,eval_X,add_zero]
 have e:=(Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=f) (C y)).symm
 simpa only [coe_compRingHom,C_comp] using e
section Field
variable {F:Type*} [Field F] [CharP F 2]
private theorem LP (p:F[X]) (x:F) (pn:p≠0)
  (odd:p.rootMultiplicity x%2=1):
  p.derivative≠0/\p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let ell:=X-C x
 obtain ⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
 have gn:g.eval x≠0:=fun z=>gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at odd
  omega
 have mp:m-1+1=m:=by change m%2=1 at odd;omega
 let H:=C (m:F)*g+ell*g.derivative
 have Hx:H.eval x≠0:=by
  simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
 have Hn:H≠0:=fun z=>Hx (by simp[z])
 have h:p.derivative=ell^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
  conv_lhs=>arg 2;arg 1;rw[<-mp,pow_succ]
  unfold H
  ring
 have en:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
 refine ⟨en,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
  rootMultiplicity_eq_zero Hx]
 change ((X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
theorem SP8 (a c δ U f:F[X]) (x:F)
  (ax:a.eval x≠0) (cn:c≠0) (cx:c.rootMultiplicity x=1) (dn:δ≠0)
  (origin:f.eval x=0) (linear:δ∣(a*U).derivative)
  (constant:(c*U).derivative=δ*f):
  U=0\/δ.rootMultiplicity x<U.rootMultiplicity x:=by
 by_cases un:U=0
 .exact Or.inl un
 right
 by_contra! le
 have an:a≠0:=fun z=>ax (by simp[z])
 have aU:=rootMultiplicity_mul (x:=x) (mul_ne_zero an un)
 rw[rootMultiplicity_eq_zero ax,zero_add] at aU
 have even:U.rootMultiplicity x%2=0:=by
  rcases Nat.mod_two_eq_zero_or_one (U.rootMultiplicity x) with he|ho
  .exact he
  .have ⟨ne,ord⟩:=LP (a*U) x (mul_ne_zero an un) (by rwa [aU])
   have dl:=rootMultiplicity_le_rootMultiplicity_of_dvd ne linear x
   omega
 have cU:=rootMultiplicity_mul (x:=x) (mul_ne_zero cn un)
 rw[cx] at cU
 have ⟨ne,ord⟩:=LP (c*U) x (mul_ne_zero cn un) (by rw[cU];omega)
 have fn:f≠0:=fun z=>ne (by rw[constant,z,mul_zero])
 have MDp:0<f.rootMultiplicity x:=(rootMultiplicity_pos fn).mpr origin
 rw[constant,rootMultiplicity_mul (mul_ne_zero dn fn),cU] at ord
 omega
end Field
open ucP udk
theorem SSe {D:Mt} (S:Ra D) (y:K):
  ((D.f1.eval (C y))*(S.R+(S.p.comp (X^2))*C y)).derivative=
   (S.p.comp (X^2))*(D.f0.eval (C y)):=by
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*C y
 have flat:δ.derivative=0:=uif _
 have AwS (j:Fin 3):(D.gj j*U).derivative=
   δ*((D.Pj j).comp (X^2)+(D.gj j).derivative*C y):=by
  unfold U
  rw[mul_add,derivative_add,uk2 S j]
  simp only[derivative_mul,flat,derivative_C,zero_mul,mul_zero,add_zero]
  ring
 change ((D.f1.eval (C y))*U).derivative=δ*(D.f0.eval (C y))
 rw[D.umE,D.uwq,Fin.sum_univ_three,Fin.sum_univ_three]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,eval_add,eval_mul,eval_C,eval_pow,eval_X,
  <-ulj]
 norm_num only [Nat.reduceMul,Nat.reduceAdd,pow_zero,pow_one,mul_one]
 have de0:=AwS 0
 have de1:=AwS 1
 have de2:=AwS 2
 have eq:(D.gj 0+D.gj 1*(C y)^2+D.gj 2*(C y)^4)*U=
   D.gj 0*U+(D.gj 1*U)*(C y)^2+(D.gj 2*U)*(C y)^4:=by ring
 rw[eq,derivative_add,derivative_add,derivative_mul (f:=D.gj 1*U) (g:=(C y)^2),
  derivative_mul (f:=D.gj 2*U) (g:=(C y)^4),de0,de1,de2]
 simp only[uc9,ufG,mul_zero,add_zero]
 ring
theorem SSg {D:Mt} (S:Ra D)
  (i:I) (one:D.k i=1) (j:Fin 3) (reg:(D.gj j).eval (BinaryIRSProfile.domain i)≠0)
  (cn:D.f1.eval (C (D.y i))≠0)
  (simple:(D.f1.eval (C (D.y i))).rootMultiplicity (BinaryIRSProfile.domain i)=1):
  let δ:=S.p.comp (X^2)
  let U:=S.R+δ*C (D.y i)
  U=0\/δ.rootMultiplicity (BinaryIRSProfile.domain i)<U.rootMultiplicity (BinaryIRSProfile.domain i):=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let y:=D.y i
 let a:=D.gj j
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*C y
 have v:(D.f0.eval (C y)).eval x=0:=by
  have e:=(D.unm i).1 0 0 (by rw[one];decide)
  rw[<-Lg,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at e
  exact e
 have dn:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have d:δ∣(a*U).derivative:=by
  unfold U
  rw[mul_add,derivative_add,show (a*S.R).derivative=δ*((D.Pj j).comp (X^2)) from uk2 S j]
  apply dvd_add (dvd_mul_right _ _)
  simp only[derivative_mul,show δ.derivative=0 from uif _,
   derivative_C,zero_mul,mul_zero,add_zero]
  rw[show a.derivative*(δ*C y)=δ*(a.derivative*C y) by ring]
  exact dvd_mul_right _ _
 exact SP8 a (D.f1.eval (C y)) δ U (D.f0.eval (C y)) x
  reg cn simple dn v d (SSe S y)
theorem SSf {D:Mt} (S:Ra D)
  (i:I) (one:D.k i=1) (reg:(D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
  (cn:D.f1.eval (C (D.y i))≠0)
  (simple:(D.f1.eval (C (D.y i))).rootMultiplicity (BinaryIRSProfile.domain i)=1):
  let δ:=S.p.comp (X^2)
  let U:=S.R+δ*C (D.y i)
  U=0\/δ.rootMultiplicity (BinaryIRSProfile.domain i)<U.rootMultiplicity (BinaryIRSProfile.domain i):=
 SSg S i one 2 reg cn simple
section NormalForm
variable {F:Type*} [Field F] [CharP F 2]
private theorem K5 (p:F[X]) (pn:p≠0) (x:F) (n:ℕ):
  (p^n).rootMultiplicity x=n*p.rootMultiplicity x:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ pn) pn),ih,Nat.succ_mul]
private theorem L9 (p q:F[X]) (x:F) (pn:p≠0)
  (d:(X-C x)^(p.rootMultiplicity x+1)∣q):
  p+q≠0/\(p+q).rootMultiplicity x=p.rootMultiplicity x:=by
 have sub (u:ℕ) (e:(X-C x)^u∣p+q) (f:(X-C x)^u∣q):(X-C x)^u∣p:=by
  simpa using dvd_sub e f
 have h:=pow_rootMultiplicity_not_dvd pn x
 have hn:p+q≠0:=fun z=>h (sub _ (z.symm ▸ dvd_zero _) d)
 refine ⟨hn,le_antisymm ((rootMultiplicity_le_iff hn _ _).mpr (fun e=>h (sub _ e d))) ?_⟩
 apply (le_rootMultiplicity_iff hn).mpr
 exact dvd_add (pow_rootMultiplicity_dvd _ _) ((pow_dvd_pow _ (Nat.le_succ _)).trans d)
private theorem Nn (M A B:F[X]) (x:F)
  (M1:M.rootMultiplicity x=1) (Mn:M≠0)
  (nz:M^3*A^4+M^4*B^4≠0):
  (M^3*A^4+M^4*B^4).rootMultiplicity x%4=0 \/
   (M^3*A^4+M^4*B^4).rootMultiplicity x%4=3:=by
 by_cases na:A=0
 .have nb:B≠0:=fun z=>nz (by simp[na,z])
  left
  rw[na,zero_pow (by decide:4≠0),mul_zero,zero_add,
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ nb)),
   K5 M Mn,K5 B nb,M1]
  omega
 by_cases nb:B=0
 .right
  rw[nb,zero_pow (by decide:4≠0),mul_zero,add_zero,
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ na)),
   K5 M Mn,K5 A na,M1]
  omega
 let p:=M^3*A^4
 let q:=M^4*B^4
 have pn:p≠0:=mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ na)
 have qn:q≠0:=mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ nb)
 have mp:p.rootMultiplicity x=3+4*A.rootMultiplicity x:=by
  unfold p
  rw[rootMultiplicity_mul pn,K5 M Mn,K5 A na,M1]
 have mq:q.rootMultiplicity x=4+4*B.rootMultiplicity x:=by
  unfold q
  rw[rootMultiplicity_mul qn,K5 M Mn,K5 B nb,M1]
 by_cases lt:p.rootMultiplicity x<q.rootMultiplicity x
 .right
  have e:=(L9 p q x pn ((le_rootMultiplicity_iff qn).mp (by omega))).2
  change (p+q).rootMultiplicity x%4=3
  rw[e,mp]
  omega
 .left
  have e:=(L9 q p x qn ((le_rootMultiplicity_iff pn).mp (by omega))).2
  change (p+q).rootMultiplicity x%4=0
  rw[add_comm,e,mq]
  omega
theorem SP7 (a b c δ U:F[X]) (x:F)
  (cn:c≠0) (dn:δ≠0)
  (matched:U=0\/δ.rootMultiplicity x<U.rootMultiplicity x)
  (simple:c.rootMultiplicity x=1):
  let h:=δ^4*c+b*δ^2*U^2+a*U^4
  h≠0/\h.rootMultiplicity x=4*δ.rootMultiplicity x+1:=by
 let p:=δ^4*c
 let h:=δ^4*c+b*δ^2*U^2+a*U^4
 have pn:p≠0:=mul_ne_zero (pow_ne_zero _ dn) cn
 have pm:p.rootMultiplicity x=4*δ.rootMultiplicity x+1:=by
  unfold p
  rw[rootMultiplicity_mul pn,K5 δ dn,simple]
 have hd:h≠0/\h.rootMultiplicity x=p.rootMultiplicity x:=by
  rcases matched with z|lt
  .simpa [h,p,z] using (show p≠0/\p.rootMultiplicity x=p.rootMultiplicity x from ⟨pn,rfl⟩)
  let n:=p.rootMultiplicity x+1
  have hU:(X-C x)^(δ.rootMultiplicity x+1)∣U:=
   (pow_dvd_pow _ (Nat.succ_le_of_lt lt)).trans (pow_rootMultiplicity_dvd _ _)
  have hd:(X-C x)^δ.rootMultiplicity x∣δ:=pow_rootMultiplicity_dvd _ _
  have d1:(X-C x)^n∣b*δ^2*U^2:=by
   have e:=mul_dvd_mul (pow_dvd_pow_of_dvd hd 2) (pow_dvd_pow_of_dvd hU 2)
   rw[<-pow_mul,<-pow_mul,<-pow_add] at e
   have en:n<=δ.rootMultiplicity x*2+(δ.rootMultiplicity x+1)*2:=by unfold n;omega
   have q:=(pow_dvd_pow _ en).trans e
   simpa only [mul_assoc] using (dvd_mul_of_dvd_right q b)
  have d2:(X-C x)^n∣a*U^4:=by
   have e:=pow_dvd_pow_of_dvd hU 4
   rw[<-pow_mul] at e
   exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by unfold n;omega)).trans e) _
  have ACX:=L9 p (b*δ^2*U^2+a*U^4) x pn (dvd_add d1 d2)
  simpa only [p,h,add_assoc] using ACX
 exact ⟨hd.1,hd.2.trans pm⟩
theorem STl
  (a b c δ U M A B Q:F[X]) (x:F) (ax:a.eval x≠0)
  (cn:c≠0) (dn:δ≠0) (Qn:Q≠0) (Mn:M≠0) (M1:M.rootMultiplicity x=1)
  (matched:U=0\/δ.rootMultiplicity x<U.rootMultiplicity x)
  (simple:c.rootMultiplicity x=1)
  (form:Q^4*(δ^4*c+b*δ^2*U^2+a*U^4)=a*δ^4*(M^3*A^4+M^4*B^4)):False:=by
 let h:=δ^4*c+b*δ^2*U^2+a*U^4
 have hd:=SP7 a b c δ U x cn dn matched simple
 have an:a≠0:=fun z=>ax (by simp[z])
 have nonzero:M^3*A^4+M^4*B^4≠0:=by
  intro z
  rw[z,mul_zero] at form
  exact (mul_ne_zero (pow_ne_zero _ Qn) hd.1) form
 have e:=congrArg (Polynomial.rootMultiplicity x) form
 change (Q^4*h).rootMultiplicity x=_
  at e
 rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Qn) hd.1),K5 Q Qn,hd.2,
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero an (pow_ne_zero _ dn)) nonzero),
  rootMultiplicity_mul (mul_ne_zero an (pow_ne_zero _ dn)),rootMultiplicity_eq_zero ax,
  zero_add,K5 δ dn] at e
 rcases Nn M A B x M1 Mn nonzero with AeD|BgM<;>omega
end NormalForm
open ubl
private theorem NL (i:I):
  LY≠0/\LY.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 let x:=BinaryIRSProfile.domain i
 obtain ⟨line,mu,_⟩:=ue4
 have dn:LY.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have nn:LY≠0:=fun z=>dn (by rw[z,derivative_zero])
 have dm:LY.derivative.rootMultiplicity x=0:=by rw[line,rootMultiplicity_C]
 have lo:0<LY.rootMultiplicity x:=(rootMultiplicity_pos nn).mpr (ujw i)
 have hi:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero LY x dn
 rw[dm] at hi
 refine ⟨nn,?_⟩
 change LY.rootMultiplicity x=1
 omega
theorem SUf {D:Mt} (S:Ra D)
  (i:I) (one:D.k i=1) (reg:(D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
  (A B Q:K[X]) (Qn:Q≠0)
  (form:
   let a:=D.gj 2
   let b:=D.gj 1
   let c:=D.f1.eval (C (D.y i))
   let δ:=S.p.comp (X^2)
   let U:=S.R+δ*C (D.y i)
   Q^4*(δ^4*c+b*δ^2*U^2+a*U^4)=a*δ^4*(LY^3*A^4+LY^4*B^4)):
  (X-C (BinaryIRSProfile.domain i))^2∣D.f1.eval (C (D.y i)):=by
 let x:=BinaryIRSProfile.domain i
 let y:=D.y i
 let c:=D.f1.eval (C y)
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*C y
 by_cases cn:c=0
 .change _∣c
  rw[cn]
  exact dvd_zero _
 by_contra h
 have root:c.eval x=0:=by
  have e:=(D.unm i).2 0 0 (by rw[one];decide)
  rw[<-Lg,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at e
  exact e
 have lo:0<c.rootMultiplicity x:=(rootMultiplicity_pos cn).mpr root
 have hi:¬2<=c.rootMultiplicity x:=fun e=>h ((le_rootMultiplicity_iff cn).mp e)
 have simple:c.rootMultiplicity x=1:=by omega
 obtain ⟨Mn,M1⟩:=NL i
 have dn:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 exact STl (D.gj 2) (D.gj 1) c δ U LY A B Q x
  reg cn dn Qn Mn M1 (SSf S i one reg cn simple) simple form
open ucB
local notation "E" => FractionRing K[X]
private theorem Nz {F:Type*} [Field F] [CharP F 2] (d r a b c y M A B Q:F)
  (dn:d≠0) (an:a≠0) (qn:Q≠0)
  (normal:(a*(r/d)^4+b*(r/d)^2+c)/a=M^3*(A/Q)^4+M^4*(B/Q)^4):
  Q^4*(d^4*(a*y^4+b*y^2+c)+b*d^2*(r+d*y)^2+a*(r+d*y)^4)=
   a*d^4*(M^3*A^4+M^4*B^4):=by
 have eq (u v:F):(u+v)^4=u^4+v^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,<-pow_mul,<-pow_mul]
 rw[eq,add_pow_char _ _ 2]
 have ADd:d^4*(a*y^4+b*y^2+c)+b*d^2*(r^2+(d*y)^2)+a*(r^4+(d*y)^4)=
   a*r^4+b*d^2*r^2+d^4*c:=by
  linear_combination CharTwo.add_self_eq_zero (d^4*a*y^4+d^4*b*y^2)
 rw[ADd]
 calc
  _=Q^4*d^4*a*((a*(r/d)^4+b*(r/d)^2+c)/a):=by field_simp<;>ring
  _=_:=by rw[normal];field_simp<;>ring
theorem SUg {D:Mt} (S:Ra D)
  (i:I) (one:D.k i=1) (reg:(D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
  (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4):
  (X-C (BinaryIRSProfile.domain i))^2∣D.f1.eval (C (D.y i)):=by
 let y:=D.y i
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*C y
 obtain ⟨A,Q₁,Q₁n,r⟩:=IsFractionRing.div_surjective K[X] R
 obtain ⟨B,Q₂,Q₂n,t⟩:=IsFractionRing.div_surjective K[X] T
 let Q:=Q₁*Q₂
 have Qn:Q≠0:=mul_ne_zero (nonZeroDivisors.ne_zero Q₁n) (nonZeroDivisors.ne_zero Q₂n)
 have inj:=IsFractionRing.injective K[X] E
 have nz (q:K[X]) (qn:q≠0):KT q≠0:=
  fun z=>qn (inj (z.trans (map_zero KT).symm))
 have q1:=nz Q₁ (nonZeroDivisors.ne_zero Q₁n)
 have q2:=nz Q₂ (nonZeroDivisors.ne_zero Q₂n)
 have R':KT (A*Q₂)/KT Q=R:=by
  rw[<-r]
  simp only[Q,map_mul]
  field_simp
 have T':KT (B*Q₁)/KT Q=T:=by
  rw[<-t]
  simp only[Q,map_mul]
  field_simp
 have Mo:=(unF S).1
 have eq:D.f1.eval (C y)=a*(C y)^4+b*(C y)^2+c:=by
  rw[D.umE,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_C,eval_pow,eval_X,a,b,c]
  ring
 have dn:KT δ≠0:=nz δ (fun z=>S.hp ((uhb _).mp z))
 have an:KT a≠0:=nz a D.ucc
 rw[Mo,<-R',<-T'] at normal
 simp only[Uu,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal
 apply SUf S i one reg (A*Q₂) (B*Q₁) Q Qn
 dsimp only
 apply inj
 change KT (Q^4*(δ^4*D.f1.eval (C y)+b*δ^2*U^2+a*U^4))=
  KT (a*δ^4*(LY^3*(A*Q₂)^4+LY^4*(B*Q₁)^4))
 rw[eq]
 simp only[U,map_add,map_mul,map_pow]
 simpa only [map_mul] using Nz (KT δ) (KT S.R) (KT a) (KT b) (KT c)
  (KT (C y)) (KT LY) (KT (A*Q₂)) (KT (B*Q₁)) (KT Q)
  dn an (nz Q Qn) normal
open uby
open ucF (ueT)
end ProximityPrize.SubmissionBinaryLower.uAYP
namespace ProximityPrize.SubmissionBinaryLower.ujA
open Polynomial ubY ubi ucn ucD
open ucP udk
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem u2c {D:Mt} (i:I) (three:D.k i=3)
  (ADn:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  let x:=BinaryIRSProfile.domain i
  let y:=D.y i
  D.f1.map (evalRingHom x)=0/\
  taylor y (D.f0.map (evalRingHom x))=monomial 5 ((D.gj 2).derivative.eval x)/\
  (D.gj 2).derivative.eval x≠0/\(D.gj 2).rootMultiplicity x=1:=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let y:=D.y i
 let sf:=VZ x y D.f0
 let sh:=VZ x y D.f1
 have raw:=D.unm i
 have h0 (j:ℕ) (lo:j<5):(sh.coeff j).coeff 0=0:=
  raw.2 0 j (by rw[three];simpa using lo)
 have f0 (j:ℕ) (lo:j<5):(sf.coeff j).coeff 0=0:=
  raw.1 0 j (by rw[three];simpa using lo)
 have hc:sh.natDegree<=4:=(uo8 _ _ _).le.trans D.uhq.le
 have fc:sf.natDegree<=5:=(uo8 _ _ _).le.trans D.uj0
 have zero:residue sh=0:=by
  apply Polynomial.ext_iff.mpr
  intro j
  rw[residue,coeff_map,coeff_zero]
  change (sh.coeff j).eval 0=0
  by_cases ht:j<5
  .rw[<-coeff_zero_eq_eval_zero,h0 _ ht]
  .rw[coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
 have zr:D.f1.map (evalRingHom x)=0:=by
  change residue (VZ x y D.f1)=0 at zero
  rw[urd] at zero
  exact (taylorEquiv y).injective (by simpa using zero)
 have top:(residue sf).coeff 5=(D.gj 2).derivative.eval x:=by
  change (residue (VZ x y D.f0)).coeff 5=_
  rw[residue,coeff_map,D.uwD,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
  norm_num[ulj,Mt.Bsh,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_pow]
 have e:residue sf=monomial 5 ((D.gj 2).derivative.eval x):=by
  apply Polynomial.ext_iff.mpr
  intro j
  by_cases h:j=5
  .simpa [h] using top
  .rw[coeff_monomial,Finsupp.single_eq_of_ne h]
   change (residue sf).coeff j=0
   rw[residue,coeff_map]
   change (sf.coeff j).eval 0=0
   by_cases ht:j<5
   .rw[<-coeff_zero_eq_eval_zero,f0 _ ht]
   .rw[coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
 have dn:(D.gj 2).derivative.eval x≠0:=by
  intro z
  rw[z,monomial_zero_right] at e
  change residue (VZ x y D.f0)=0 at e
  rw[urd] at e
  have ff:=(taylorEquiv y).injective (by simpa using e)
  exact ((ADn.resolve_right (fun nz=>nz zr)) ff)
 have az:(D.gj 2).eval x=0:=by
  have z:=congrArg (fun p:K[X]=>p.coeff 4) zr
  rw[coeff_map,coeff_zero,D.umE,Fin.sum_univ_three] at z
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] at z
  norm_num at z
  exact z
 have dd:(D.gj 2).derivative≠0:=fun z=>dn (by simp[z])
 have dl:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 2) x dd
 rw[rootMultiplicity_eq_zero dn] at dl
 have pos:=(rootMultiplicity_pos D.ucc).mpr az
 change 0<(D.gj 2).rootMultiplicity x at pos
 change residue (VZ x y D.f0)=_ at e
 rw[urd] at e
 refine ⟨zr,e,dn,?_⟩
 change (D.gj 2).rootMultiplicity x=1
 omega
private theorem u1D {F:Type*} [Field F] (f:Nd F) (x y:F) (j:ℕ):
  ((taylor (C y) f).coeff j).comp (C x+X)=(VZ x y f).coeff j:=by
 let BPm:=compRingHom (C x+X)
 have inside:(X+C (C y):Nd F).map BPm=C (C y)+X:=by
  rw[Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  change X+C ((C y).comp (C x+X))=C (C y)+X
  rw[C_comp,add_comm]
 have e:(taylor (C y) f).map BPm=VZ x y f:=by
  rw[taylor_apply,Polynomial.map_comp,inside]
  rfl
 have h:=congrArg (fun p:Nd F=>p.coeff j) e
 rw[coeff_map] at h
 exact h
private theorem LR (D:Mt) (x y:K) (j n:ℕ):
  ((VZ x y D.f0).coeff j).coeff (2*n+1)=0:=by
 rw[D.uwD,finsetSum_coeff,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro k _
 rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
 split_ifs<;>simp only[coeff_add,coeff_zero,zero_add,add_zero]<;>
  first | exact uvd _ n | rw[uvd,uvd,add_zero]
private theorem L8 {D:Mt}
  (i:I) (three:D.k i=3) (j:ℕ) (BPm:j=0\/j=2\/j=4):
  (X-C (BinaryIRSProfile.domain i))^(6-j)∣(taylor (C (D.y i)) D.f0).coeff j:=by
 apply uum
 intro n hn
 rw[u1D]
 by_cases lo:n+j<5
 .exact (D.unm i).1 n j (by rw[three];exact lo)
 .have e:n=2*(n/2)+1:=by omega
  rw[e]
  exact LR D _ _ j (n/2)
theorem u7s {D:Mt} (i:I) (j:ℕ)
  (hj:j=0\/j=2\/j=4):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-j)∣(taylor (C (D.y i)) D.f0).coeff j:=by
 apply uum
 intro n hn
 rw[u1D]
 by_cases lo:n+j<2*D.k i-1
 .exact (D.unm i).1 n j lo
 .have e:n=2*(n/2)+1:=by rcases hj with rfl|rfl|rfl<;>omega
  rw[e]
  exact LR D _ _ j (n/2)
private theorem Ln {R:Type*} [CommRing R] (P:R[X])
  (AKn y z:R) (j:ℕ) (divides:z∣AKn-y) (h:z∣(taylor y P).coeff j):
  z∣(taylor AKn P).coeff j:=by
 rw[taylor_coeff] at h ⊢
 let H:=hasseDeriv j P
 change z∣H.eval y at h
 have d:=_root_.map_dvd (evalRingHom AKn) (X_sub_C_dvd_sub_C_eval (p:=H) (a:=y))
 have e:AKn-y∣H.eval AKn-H.eval y:=by
  simpa only [map_sub,coe_evalRingHom,eval_X,eval_C] using d
 have e':=dvd_add (divides.trans e) h
 simpa only [sub_add_cancel] using e'
theorem SRh {D:Mt} (i:I) (j:ℕ)
  (hj:j=0\/j=2\/j=4) (small:D.k i<=4) (AKn:K[X])
  (lift:(X-C (BinaryIRSProfile.domain i))^8∣AKn-C (D.y i)):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-j)∣(taylor AKn D.f0).coeff j:=by
 exact Ln D.f0 AKn (C (D.y i)) _ j
  ((pow_dvd_pow _ (by omega)).trans lift) (u7s i j hj)
theorem SUh {D:Mt} (i:I) (three:D.k i=3):
  let x:=BinaryIRSProfile.domain i
  let y:=D.y i
  (X-C x)^5∣D.f1.eval (C y)/\
  (X-C x)^6∣D.f0.eval (C y)/\
  (X-C x)^4∣(taylor (C y) D.f0).coeff 2/\
  (X-C x)^2∣(taylor (C y) D.f0).coeff 4:=by
 dsimp only
 have eq (f:Nd K):(taylor (C (D.y i)) f).coeff 0=f.eval (C (D.y i)):=by
  rw[coeff_zero_eq_eval_zero,taylor_eval,zero_add]
 refine ⟨?_,?_,?_,?_⟩
 .rw[<-eq]
  apply uum
  intro n hn
  rw[u1D]
  exact (D.unm i).2 n 0 (by rw[three];simpa using hn)
 .rw[<-eq]
  exact L8 i three 0 (Or.inl rfl)
 .exact L8 i three 2 (Or.inr (Or.inl rfl))
 .exact L8 i three 4 (Or.inr (Or.inr rfl))
theorem ul2 {D:Mt} (i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-3)∣D.gj 1:=by
 let y:=D.y i
 have sq:(X+C (C y):Nd K)^2=X^2+C ((C y)^2):=by
  rw[add_pow_char _ _ 2,map_pow]
 have mX:(X+C (C y):Nd K)^4=X^4+C ((C y)^4):=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,sq,add_pow_char _ _ 2,<-pow_mul,<-map_pow,
   <-pow_mul]
 have mid:(taylor (C y) D.f1).coeff 2=D.gj 1:=by
  have constCoeff (n:ℕ):(((C (C y):Nd K)^n).coeff 2)=0:=by
   rw[<-map_pow (C:K[X]→+*Nd K),coeff_C]
   rfl
  rw[taylor_apply,D.umE,Fin.sum_univ_three]
  simp only[add_comp,mul_comp,pow_comp,C_comp,X_comp,Fin.val_zero,Fin.val_one,Fin.val_two]
  norm_num[sq,mX,mul_add,coeff_add,coeff_C_mul_X_pow]
  rw[constCoeff,constCoeff,mul_zero,mul_zero,add_zero,add_zero]
 rw[<-mid]
 apply uum
 intro n hn
 rw[u1D]
 exact (D.unm i).2 n 2 (by omega)
theorem M1u {D:Mt} (i:I) (three:D.k i=3):
  (X-C (BinaryIRSProfile.domain i))^3∣D.gj 1:=by
 have h:=ul2 (D:=D) i
 rw[three] at h
 exact h
theorem G3M {D:Mt} (i:I)
  (small:D.k i<=4) (AKn:K[X])
  (lift:(X-C (BinaryIRSProfile.domain i))^8∣AKn-C (D.y i)):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.f1.eval AKn:=by
 rw[<-taylor_coeff_zero]
 apply Ln D.f1 AKn (C (D.y i)) _ 0 ((pow_dvd_pow _ (by omega)).trans lift)
 apply uum
 intro n hn
 rw[u1D]
 exact (D.unm i).2 n 0 (by omega)
private theorem u5W (D:Mt) (y:K):
  (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y/\
  (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y:=by
 have noShift (j:ℕ):(taylor (C y) D.f0).coeff j=(VZ 0 y D.f0).coeff j:=by
  have e:=u1D D.f0 0 y j
  simpa only [map_zero,zero_add,comp_X] using e
 rw[noShift 2,noShift 4,D.uwD,Fin.sum_univ_three]
 constructor<;>
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]<;>
  norm_num[ulj,Mt.AlS,Mt.Bsh,add_comp,mul_comp,C_comp]<;>ring
theorem u0q {D:Mt} (S:Ra D)
  (i:I) (small:D.k i<=4) (AKn:K[X]) (flat:AKn.derivative=0)
  (lift:(X-C (BinaryIRSProfile.domain i))^8∣AKn-C (D.y i)):
  let z:=X-C (BinaryIRSProfile.domain i)
  let δ:=S.p.comp (X^2)
  let U:=S.R+δ*AKn
  (z^(2*D.k i)*δ∣((D.f1.eval AKn)*U).derivative)/\
  (z^(2*D.k i-2)*δ∣(D.gj 1*U).derivative)/\
  (z^(2*D.k i-4)*δ∣(D.gj 2*U).derivative):=by
 dsimp only
 let z:=X-C (BinaryIRSProfile.domain i)
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*AKn
 have AwS (j:Fin 3):(D.gj j*U).derivative=
   δ*((D.Pj j).comp (X^2)+(D.gj j).derivative*AKn):=by
  unfold U
  rw[mul_add,derivative_add,uk2 S j]
  simp only[derivative_mul,show δ.derivative=0 from uif _,flat,
   zero_mul,mul_zero,add_zero]
  ring
 have main:((D.f1.eval AKn)*U).derivative=δ*(D.f0.eval AKn):=by
  rw[D.umE,D.uwq,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,eval_add,eval_mul,eval_C,eval_pow,
   eval_X,<-ulj]
  norm_num only [Nat.reduceMul,Nat.reduceAdd,pow_zero,pow_one,mul_one]
  have eq:(D.gj 0+D.gj 1*AKn^2+D.gj 2*AKn^4)*U=
    D.gj 0*U+(D.gj 1*U)*AKn^2+(D.gj 2*U)*AKn^4:=by ring
  rw[eq,derivative_add,derivative_add,derivative_mul (f:=D.gj 1*U),
   derivative_mul (f:=D.gj 2*U),AwS 0,AwS 1,AwS 2]
  simp only[uc9,ufG,mul_zero,add_zero]
  ring
 have dc:=SRh i 0 (Or.inl rfl) small AKn lift
 rw[taylor_coeff_zero,Nat.sub_zero] at dc
 obtain ⟨h1,h2⟩:=u5W D (D.y i)
 have dm (j:Fin 3) (n:ℕ) (nle:n<=8)
   (h:z^n∣(D.Pj j).comp (X^2)+(D.gj j).derivative*C (D.y i)):
   z^n∣(D.Pj j).comp (X^2)+(D.gj j).derivative*AKn:=by
  have d:z^n∣(D.gj j).derivative*(AKn-C (D.y i)):=
   dvd_mul_of_dvd_right ((pow_dvd_pow z nle).trans lift) _
  convert dvd_add h d using 1<;>ring
 refine ⟨?_,?_,?_⟩
 .rw[main,mul_comm (z^(2*D.k i)) δ]
  exact mul_dvd_mul_left _ dc
 .rw[AwS 1,mul_comm (z^(2*D.k i-2)) δ]
  apply mul_dvd_mul_left δ
  apply dm 1 _ (by omega)
  rw[<-h1]
  exact u7s i 2 (Or.inr (Or.inl rfl))
 .rw[AwS 2,mul_comm (z^(2*D.k i-4)) δ]
  apply mul_dvd_mul_left δ
  apply dm 2 _ (by omega)
  rw[<-h2]
  exact u7s i 4 (Or.inr (Or.inr rfl))
section Chart
variable {F:Type*} [Field F] [CharP F 2]
end Chart
section OriginalChart
variable {F:Type*} [Field F] [CharP F 2]
end OriginalChart
end ProximityPrize.SubmissionBinaryLower.ujA
namespace ProximityPrize.SubmissionBinaryLower.uee
open Polynomial udk
section
open scoped Classical BigOperators
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
section Field
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def L (κ T:K[X]):K[X]:=
 hasseDeriv 2 T+κ*T.derivative
end Field
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubY ucP
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end
section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5700
section Field
variable {K:Type*} [Field K] [CharP K 2]
theorem Mwp (T:K[X]):(hasseDeriv 2 T).derivative=hasseDeriv 3 T:=by
 have e:=LinearMap.congr_fun (hasseDeriv_comp (R:=K) 1 2) T
 simp only[LinearMap.comp_apply,LinearMap.smul_apply,hasseDeriv_one] at e
 change (hasseDeriv 2 T).derivative=_
 have three:(3:K[X])=1:=by
  have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  linear_combination two
 change _=3 • _ at e
 have h:((3:ℕ):K[X])=1:=by exact_mod_cast three
 simpa only [nsmul_eq_mul,h,one_mul] using e
end Field
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubY ucP
local notation "K" => BinaryIRSProfile.Field
local notation "E" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end
end ProximityPrize.SubmissionBinaryLower.uee
end
end UnitHasseEliminantRoot6407
