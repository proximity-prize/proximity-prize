import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import Mathlib.FieldTheory.Minpoly.Field
import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Defs
set_option linter.all false
set_option Elab.async false
section UnitGroupOfTerminalNativeResultant6407
namespace ProximityPrize.SubmissionBinaryLower.dgX
structure Do where
 W:ℕ
 WFhi:ℕ
 m:ℕ
 s:ℕ
 b:ℕ
 J:ℕ
 q:ℕ
 cap:ℕ
 lo:ℚ
 hi:ℚ
deriving Repr
end ProximityPrize.SubmissionBinaryLower.dgX
section
namespace ProximityPrize.SubmissionBinaryLower.Hv
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ubl
open lY lY.kA
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
noncomputable def cOU (D:kA):K[X]:=
 EuclideanDomain.gcd (D.gj 2) (EuclideanDomain.gcd (D.gj 1) (D.gj 0))
lemma lr7 (D:kA):cOU D∣D.gj 2:=
 EuclideanDomain.gcd_dvd_left _ _
end
section
open ubl ubi ubw lY
open VE ueP sY
open BE (ueT)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
noncomputable abbrev ι:K→+*L:=algebraMap K L
lemma uk2 {D:kA} (S:pX D) (j:Fin 3):
  (D.gj j*S.R).derivative=(S.p.comp (X^2))*((D.Pj j).comp (X^2)):=by
 have h:=congrArg (fun f:K[X]=>f.comp (X^2)) (S.hsyz j)
 simp only[add_comp,mul_comp,zero_comp] at h
 unfold kA.gj pX.R
 rw[derivative_mul,eib,eib]
 have a:(2:K[X])=0:=CharP.cast_eq_zero _ 2
 linear_combination h-a*((S.p.comp (X^2))*((D.Pj j).comp (X^2)))+
  a*(X*(D.Bj j).comp (X^2)*S.c.comp (X^2))
lemma ulj (D:kA) (j:Fin 3):
  (D.gj j).derivative=(D.Bj j).comp (X^2):=
 eib _ _
lemma u0m (x:L) (a: ∀ i:I,ι (BinaryIRSProfile.domain i)≠x):
  (jF.map ι).eval x≠0:=by
 unfold jF
 rw[Polynomial.map_prod,eval_prod]
 apply Finset.prod_ne_zero_iff.mpr
 intro i _
 simp only[Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C]
 exact sub_ne_zero.mpr (Ne.symm (a i))
end
end ProximityPrize.SubmissionBinaryLower.Hv
namespace ProximityPrize.SubmissionBinaryLower.uBQq
set_option maxHeartbeats 1500000
end ProximityPrize.SubmissionBinaryLower.uBQq
namespace ProximityPrize.SubmissionBinaryLower.le9
open dgX
set_option maxHeartbeats 1500000
structure nwF where
 f0:ℚ
 f1:ℚ
 f2:ℚ
 f3:ℚ
 SK:ℚ
 c:ℚ
 v:ℚ
 bound:ℚ
 deriving DecidableEq,Repr
end ProximityPrize.SubmissionBinaryLower.le9
namespace ProximityPrize.SubmissionBinaryLower.blQ
open ubl ubi Sf lK u9O
open fl1 dgX
open scoped BigOperators
set_option maxHeartbeats 2000000
end ProximityPrize.SubmissionBinaryLower.blQ
section
namespace ProximityPrize.SubmissionBinaryLower
namespace flt
open ubl ubi umb usf ubx Og
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish uiw Fa
open scoped BigOperators
set_option maxHeartbeats 1600000
private lemma lo0
  (r s:Idx->Fld) (d m B H f h b:ℕ) (w:aax)
  (wf:b=1\/b=2)
  (o:eed d m B f h b w=true)
  (Φ:Polynomial (Polynomial (Polynomial Fld)))
  (wr:Φ≠0)
  (wo:Fe.Gl.tG Φ wY<=f)
  (hB:Φ.natDegree<=B)
  (hH: ∀ j a,((Φ.coeff j).coeff a).natDegree<=H)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (Q: ∀ z∈S,triEval Φ z (P z)=0)
  (wc: ∀ z∈S,ubx.A<=(Az z).card)
  (R: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=r i+z^b*s i)
  (wp: ∀ z∈S,ufs r s (Az z))
  (T: ∀ z∈S,
   (Fe.Gl.tG Φ wY:ℤ) -
    (∑ i∈Az z,(Fa.Da Φ (BinaryIRSProfile.domain i) (linePow r s b i):ℤ)) +
    (2*m:ℤ)*((Az z).card-(ubx.A:ℤ))<=(h:ℤ)):
  (S.card:ℚ) <=
   (((w.Cd+max ((4*f)/wY) (4*B)+B+1:ℕ):ℚ)/(1:ℕ))*(H:ℚ) +
   ((((w.Cd+max ((4*f)/wY) (4*B)+B)*b*B+w.Ch*B:ℕ):ℚ)/(1:ℕ)):=by
 unfold eed at o
 simp only[Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at o
 rcases o with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,wk⟩,wa⟩,wd⟩,we⟩,q⟩,F⟩,wj⟩,wi⟩,
  hslack⟩,hP0⟩,hM0eq⟩,hMh⟩,hCd_ark⟩,hCd_light⟩,hCd_c7⟩,hCd_c6⟩,hCh_aux⟩,
  hCh_ark⟩,hCh_c7⟩,hCh_c6⟩
 set t:ℕ:=(4*f)/wY
 set p:ℕ:=max t (4*B)
 set c:ℕ:=(ubx.A-wY)+h
 set k:ℕ:=N-wY
 set e:ℕ:=ubx.A-wY
 have wh:0<e:=by norm_num[e,ubx.A,wY]
 have g:(0:ℚ)<(e:ℚ):=by exact_mod_cast wh
 have l:(0:ℚ)<(w.M0:ℚ):=by exact_mod_cast q
 have U:Fintype.card Fld=2^192:=BF64.card_ext3
 have wb:2*B*f<Fintype.card Fld:=by
  rw[U];exact lt_trans wk (by norm_num)
 have M:(4*f/wY+B)*(4*f)<Fintype.card Fld:=by
  rw[U];exact lt_trans wa (by norm_num)
 have wn:8*(wY:ℤ)*w.slack*(w.h0+1:ℤ)^2 +
   16*(wY:ℤ)*((ubx.A:ℤ)-wY+10000)*(w.h0+1:ℤ)+((wY:ℤ)+2)^2 <=
   64*(wY:ℤ)*w.P0*(w.h0+1:ℤ)^2:=by
  have J:((ubx.A-wY:ℕ):ℤ)=(ubx.A:ℤ)-wY:=by norm_num[ubx.A,wY]
  have hZ:((8*wY*w.slack*(w.h0+1)^2 +
    16*wY*(ubx.A-wY+10000)*(w.h0+1)+(wY+2)^2:ℕ):ℤ) <=
    ((64*wY*w.P0*(w.h0+1)^2:ℕ):ℤ):=by exact_mod_cast hP0
  push_cast [J] at hZ;exact hZ
 have wl:(w.M0:ℤ)+w.P0=(ubx.A:ℤ)-wY:=by
  have J:((ubx.A-wY:ℕ):ℤ)=(ubx.A:ℤ)-wY:=by norm_num[ubx.A,wY]
  have hZ:((w.M0+w.P0:ℕ):ℤ)=((ubx.A-wY:ℕ):ℤ):=by exact_mod_cast hM0eq
  push_cast [J] at hZ;exact hZ
 have O:(c:ℤ)=(ubx.A:ℤ)-wY+h:=by
  dsimp only[c];push_cast [show ((ubx.A-wY:ℕ):ℤ)=(ubx.A:ℤ)-wY by norm_num[ubx.A,wY]];rfl
 have u:(2*(w.h0:ℚ)-1)+(((N-wY:ℕ):ℚ)/((ubx.A-wY:ℕ):ℚ)) *
   (1+(2*(wY:ℚ)-1)*(2*(w.h0:ℚ)-1)+2*((w.h0-(2*wY+1):ℕ):ℚ))<=(w.Cd:ℚ):=by
  have V:1<=2*w.h0:=by clear*-wd;omega
  have W:1<=2*wY:=by norm_num[wY]
  have n:(((2*w.h0-1)*e+k*(1+(2*wY-1)*(2*w.h0-1)+2*(w.h0-(2*wY+1))):ℕ):ℚ) <=
    (w.Cd:ℚ)*(e:ℚ):=by exact_mod_cast hCd_ark
  push_cast [Nat.cast_sub V,Nat.cast_sub W] at n
  change (2*(w.h0:ℚ)-1)+((k:ℚ)/(e:ℚ))*_<=(w.Cd:ℚ)
  have wq:(e:ℚ)≠0:=g.ne'
  rw[show (2*(w.h0:ℚ)-1)+((k:ℚ)/(e:ℚ)) *
     (1+(2*(wY:ℚ)-1)*(2*(w.h0:ℚ)-1)+2*((w.h0-(2*wY+1):ℕ):ℚ)) =
    ((2*(w.h0:ℚ)-1)*(e:ℚ)+(k:ℚ) *
     (1+(2*(wY:ℚ)-1)*(2*(w.h0:ℚ)-1)+2*((w.h0-(2*wY+1):ℕ):ℚ)))/(e:ℚ) by
   rw[add_div,mul_div_cancel_right₀ _ wq,mul_div_right_comm]]
  rw[div_le_iff₀ g];linarith only[n]
 have y:((2*c*(if 839<=w.h0/\w.P0<=160 then 1687800 else if 565<=w.h0 then 1704700 else if 199<=w.h0 then 1704700 else 1788000:ℕ)*4:ℕ):ℚ)/(w.M0:ℚ)+(N:ℚ)<=(w.Cd:ℚ):=by
  have n:((2*c*(if 839<=w.h0/\w.P0<=160 then 1687800 else if 565<=w.h0 then 1704700 else if 199<=w.h0 then 1704700 else 1788000:ℕ)*4+N*w.M0:ℕ):ℚ)<=(w.Cd:ℚ)*(w.M0:ℚ):=by exact_mod_cast hCd_c7
  rw[show ((2*c*(if 839<=w.h0/\w.P0<=160 then 1687800 else if 565<=w.h0 then 1704700 else if 199<=w.h0 then 1704700 else 1788000:ℕ)*4:ℕ):ℚ)/(w.M0:ℚ)+(N:ℚ) =
    (((2*c*(if 839<=w.h0/\w.P0<=160 then 1687800 else if 565<=w.h0 then 1704700 else if 199<=w.h0 then 1704700 else 1788000:ℕ)*4:ℕ):ℚ)+(N:ℚ)*(w.M0:ℚ))/(w.M0:ℚ) by
   rw[add_div,mul_div_cancel_right₀ _ l.ne']]
  rw[div_le_iff₀ l];push_cast at n ⊢;linarith only[n]
 have x:((16*c*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ)<=(w.Cd:ℚ):=by
  have n:((16*c*N+N*10000^2:ℕ):ℚ)<=(w.Cd:ℚ)*(10000^2:ℚ):=by exact_mod_cast hCd_c6
  rw[show ((16*c*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ) =
    (((16*c*N:ℕ):ℚ)+(N:ℚ)*(10000^2:ℚ))/(10000^2:ℚ) by ring]
  rw[div_le_iff₀ (by norm_num)];push_cast at n ⊢;linarith only[n]
 have v:(b:ℚ)*((((N-wY:ℕ):ℚ)/((ubx.A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ))<=(w.Ch:ℚ):=by
  have n:((b*(k+(N-wY-1)*e):ℕ):ℚ)<=(w.Ch:ℚ)*(e:ℚ):=by exact_mod_cast hCh_ark
  change (b:ℚ)*(((k:ℚ)/(e:ℚ))+((N-wY-1:ℕ):ℚ))<=(w.Ch:ℚ)
  rw[show (b:ℚ)*(((k:ℚ)/(e:ℚ))+((N-wY-1:ℕ):ℚ)) =
    ((b:ℚ)*((k:ℚ)+((N-wY-1:ℕ):ℚ)*(e:ℚ)))/(e:ℚ) by field_simp[g.ne']]
  rw[div_le_iff₀ g];push_cast at n;linarith only[n]
 have D:((2*c*(if 839<=w.h0/\w.P0<=160 then 1687800 else if 565<=w.h0 then 1704700 else if 199<=w.h0 then 1704700 else 1788000:ℕ)*(2*b+2):ℕ):ℚ)/(w.M0:ℚ)<=(w.Ch:ℚ):=by
  rw[div_le_iff₀ l];exact_mod_cast hCh_c7
 have C:((2*c*(4*b+1):ℕ):ℚ)/(10000:ℚ)<=(w.Ch:ℚ):=by
  rw[div_le_iff₀ (by norm_num)];exact_mod_cast hCh_c6
 have wm:79<=w.h0/\w.P0<=1500 /\
   (2 * (ubx.A-wY)<=w.M0 * (w.h0 + 1) /\
    (2 * (w.h0:ℚ)-1) + (((N-wY:ℕ):ℚ)/((ubx.A-wY:ℕ):ℚ)) *
     (1 + (2 * (wY:ℚ)-1) * (2 * (w.h0:ℚ)-1) + 2 * ((w.h0-(2 * wY + 1):ℕ):ℚ)) +
     ((max (4 * f/wY) (4 * B):ℕ):ℚ)<=(w.Cd:ℚ) /\
    (1:ℚ) + ((max (4 * f/wY) (4 * B):ℕ):ℚ)<=(w.Cd:ℚ) /\
    ((2 * c * (if 839<=w.h0/\w.P0<=160 then 1687800 else if 565<=w.h0 then 1704700 else if 199<=w.h0 then 1704700 else 1788000:ℕ) * 4:ℕ):ℚ)/(w.M0:ℚ) + (N:ℚ) +
     ((max (4 * f/wY) (4 * B):ℕ):ℚ)<=(w.Cd:ℚ) /\
    (b:ℚ) * ((((N-wY:ℕ):ℚ)/((ubx.A-wY:ℕ):ℚ)) + ((N-wY-1:ℕ):ℚ)) +
     (b:ℚ) * ((w.q_aux:ℚ) + (4 * f/wY:ℕ))<=(w.Ch:ℚ) /\
    ((2 * c * (if 839<=w.h0/\w.P0<=160 then 1687800 else if 565<=w.h0 then 1704700 else if 199<=w.h0 then 1704700 else 1788000:ℕ) * (2 * b + 2):ℕ):ℚ)/(w.M0:ℚ) +
     (b:ℚ) * ((w.q_aux:ℚ) + (4 * f/wY:ℕ))<=(w.Ch:ℚ)):=by
  obtain⟨⟨hsize,hPtop⟩,⟨⟨⟨⟨⟨hA,hCa⟩,hC1⟩,hC7⟩,hHa⟩,hH7⟩⟩:=hMh
  · refine⟨hsize,hPtop,hA, ?_, ?_, ?_, ?_, ?_⟩
    · have V:1<=2 * w.h0:=by clear*-wd;omega
      have W:1<=2 * wY:=by norm_num[wY]
      have n:(((2 * w.h0-1) * e + k * (1 + (2 * wY-1) * (2 * w.h0-1) + 2 * (w.h0-(2 * wY + 1))) +
        p * e:ℕ):ℚ)<=(w.Cd:ℚ) * (e:ℚ):=by exact_mod_cast hCa
      push_cast [Nat.cast_sub V,Nat.cast_sub W] at n
      change (2 * (w.h0:ℚ)-1) + ((k:ℚ)/(e:ℚ)) * _ + (p:ℚ)<=(w.Cd:ℚ)
      apply le_of_mul_le_mul_right _ g
      rw[add_mul,add_mul,mul_right_comm ((k:ℚ)/(e:ℚ)),div_mul_cancel₀ _ g.ne']
      linarith only[n]
    ·exact_mod_cast hC1
    · have n:((2 * c * (if 839<=w.h0/\w.P0<=160 then 1687800 else if 565<=w.h0 then 1704700 else if 199<=w.h0 then 1704700 else 1788000:ℕ) * 4 + (N + p) * w.M0:ℕ):ℚ)<=(w.Cd:ℚ) * (w.M0:ℚ):=by
       exact_mod_cast hC7
      change ((2 * c * (if 839<=w.h0/\w.P0<=160 then 1687800 else if 565<=w.h0 then 1704700 else if 199<=w.h0 then 1704700 else 1788000:ℕ) * 4:ℕ):ℚ)/(w.M0:ℚ) + (N:ℚ) + (p:ℚ)<=(w.Cd:ℚ)
      apply le_of_mul_le_mul_right _ l
      rw[add_mul,add_mul,div_mul_cancel₀ _ l.ne']
      push_cast at n ⊢;linarith only[n]
    · have n:((b * (k + (N-wY-1) * e) + b * (w.q_aux + t) * e:ℕ):ℚ) <=
        (w.Ch:ℚ) * (e:ℚ):=by exact_mod_cast hHa
      change (b:ℚ) * (((k:ℚ)/(e:ℚ)) + ((N-wY-1:ℕ):ℚ)) +
        (b:ℚ) * ((w.q_aux:ℚ) + (t:ℚ))<=(w.Ch:ℚ)
      apply le_of_mul_le_mul_right _ g
      rw[add_mul,mul_assoc,add_mul,div_mul_cancel₀ _ g.ne']
      push_cast at n;linarith only[n]
    · have n:((2 * c * (if 839<=w.h0/\w.P0<=160 then 1687800 else if 565<=w.h0 then 1704700 else if 199<=w.h0 then 1704700 else 1788000:ℕ) * (2 * b + 2) + b * (w.q_aux + t) * w.M0:ℕ):ℚ) <=
        (w.Ch:ℚ) * (w.M0:ℚ):=by exact_mod_cast hH7
      change ((2 * c * (if 839<=w.h0/\w.P0<=160 then 1687800 else if 565<=w.h0 then 1704700 else if 199<=w.h0 then 1704700 else 1788000:ℕ) * (2 * b + 2):ℕ):ℚ)/(w.M0:ℚ) +
        (b:ℚ) * ((w.q_aux:ℚ) + (t:ℚ))<=(w.Ch:ℚ)
      apply le_of_mul_le_mul_right _ l
      rw[add_mul,div_mul_cancel₀ _ l.ne']
      push_cast at n ⊢;linarith only[n]
 have G:=k4m r s b wf Φ B H f m h wr hB hH wo wb M
  S P Az hP Q wc R wp T
  w.h0 w.q_aux w.slack w.P0 w.M0 c wd we q F wj wi hslack wn wl O
  (w.Cd:ℚ) (w.Ch:ℚ) wm u (by exact_mod_cast hCd_light) y x
  (by exact_mod_cast hCh_aux) v D C
 dsimp only at G
 have wg:(w.Cd:ℚ)*((H:ℚ)+(b:ℚ)*(B:ℚ)) +
   ((max (4*f/wY:ℕ) (4*B):ℕ)+(B:ℚ))*((H:ℚ)+(b:ℚ)*(B:ℚ)) +
   (w.Ch:ℚ)*(B:ℚ)+(H:ℚ) =
   (((w.Cd+p+B+1:ℕ):ℚ)/(1:ℕ))*(H:ℚ) +
   ((((w.Cd+p+B)*b*B+w.Ch*B:ℕ):ℚ)/(1:ℕ)):=by
  dsimp only[p,t];push_cast;ring
 rw[wg] at G
 exact G
private lemma iu0 (B H b c a e f:ℚ) (d:a≠0):
  (2*B-1)*H+(c/a)*(b*B+H*e)+b*f*B =
  (((2*B-1)*a+c*e)/a)*H +
  ((c*b*B+b*f*B*a)/a):=by
 field_simp[d];ring
private lemma lgZ (b p q B H c:ℕ)
  (r:1<=B) (m:1<=2*b) (o:0<q-b):
  let d:ℕ:=p-b
  let a:ℕ:=q-b
  let j:ℕ:=1+(2*b-1)*(2*B-1)+2*(B-(2*b+1))
  let f:ℕ:=(2*B-1)*a+d*j
  let e:ℕ:=d*c*B+c*(p-b-1)*B*a
  (2*(B:ℚ)-1)*(H:ℚ) +
   (((d:ℕ):ℚ)/((a:ℕ):ℚ))*((c:ℚ)*(B:ℚ)+(H:ℚ) *
    (1+(2*(b:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*b+1):ℕ):ℚ))) +
   (c:ℚ)*((p-b-1:ℕ):ℚ)*(B:ℚ) =
  (((f:ℕ):ℚ)/(a:ℚ))*(H:ℚ)+(((e:ℕ):ℚ)/(a:ℚ)):=by
 intro d a j f e
 have k:(0:ℚ)<(a:ℚ):=by exact_mod_cast o
 have l:1<=2*B:=by omega
 have n:1+(2*(b:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*b+1):ℕ):ℚ)=(j:ℚ):=by
  dsimp only[j]
  push_cast [Nat.cast_sub m,Nat.cast_sub l]
  ring
 have h:(f:ℚ)=(2*(B:ℚ)-1)*(a:ℚ)+(d:ℚ)*(j:ℚ):=by
  dsimp only[f]
  rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub l,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
 have g:(e:ℚ) =
   (d:ℚ)*(c:ℚ)*(B:ℚ)+(c:ℚ)*((p-b-1:ℕ):ℚ)*(B:ℚ)*(a:ℚ):=by
  dsimp only[e]
  simp only[Nat.cast_add,Nat.cast_mul]
 rw[n,h,g]
 exact iu0 (B:ℚ) (H:ℚ) (c:ℚ) (d:ℚ) (a:ℚ) (j:ℚ) ((p-b-1:ℕ):ℚ) k.ne'
private lemma lgY (d n m B H h:ℕ)
  (q:1<=B) (j:0<m-d):
  let e:ℕ:=n-d
  let a:ℕ:=m-d
  let k:ℕ:=1+(2*d-1)*(2*B-1)+2*(B-(2*d+1))
  let b:ℕ:=(2*B-1)*a+e*k
  let c:ℕ:=e*h*B+h*(n-d-1)*B*a
  (H:ℚ)<=(((b:ℕ):ℚ)/(a:ℚ))*(H:ℚ)+(((c:ℕ):ℚ)/(a:ℚ)):=by
 intro e a k b c
 have g:(0:ℚ)<(a:ℚ):=by exact_mod_cast j
 have o:(1:ℚ)<=((b:ℕ):ℚ)/(a:ℚ):=by
  rw[le_div_iff₀ g,one_mul]
  have f:1<=2*B-1:=by omega
  have:a<=b:=Nat.le_trans (Nat.le_mul_of_pos_left a f) (Nat.le_add_right _ _)
  exact_mod_cast this
 have p:(0:ℚ)<=((c:ℕ):ℚ)/(a:ℚ):=by positivity
 have l:(0:ℚ)<=(H:ℚ):=by positivity
 calc
  (H:ℚ)=1*(H:ℚ)+0:=by ring
  _<=(((b:ℕ):ℚ)/(a:ℚ))*(H:ℚ)+(((c:ℕ):ℚ)/(a:ℚ)):=
   add_le_add (mul_le_mul_of_nonneg_right o l) p
private lemma loW
  (g h:Idx->Fld) (B H b:ℕ) (d:1<=b) (s:1<=B)
  (Φ:Polynomial (Polynomial (Polynomial Fld)))
  (u:Φ≠0) (w:Φ.natDegree<=B) (x: ∀ j a,((Φ.coeff j).coeff a).natDegree<=H)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (y: ∀ z∈S,(P z).natDegree<=wY)
  (k: ∀ z∈S,triEval Φ z (P z)=0)
  (p: ∀ z∈S,ubx.A<=(Az z).card)
  (l: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=g i+z^b*h i)
  (t: ∀ z∈S,ufs g h (Az z)):
  let n:ℕ:=N-wY
  let c:ℕ:=ubx.A-wY
  let v:ℕ:=1+(2*wY-1)*(2*B-1)+2*(B-(2*wY+1))
  let r:ℕ:=(2*B-1)*c+n*v
  let q:ℕ:=n*b*B+b*(N-wY-1)*B*c
  (S.card:ℚ)<=(((r:ℕ):ℚ)/(c:ℚ))*(H:ℚ)+(((q:ℕ):ℚ)/(c:ℚ)):=by
 have m:=un4 g h b d Φ B H u w x S P Az
  y k p (fun z D i C=>(l z D i).mp C) t
 have f:0<ubx.A-wY:=by norm_num[ubx.A,wY]
 have o:1<=2*wY:=by norm_num[wY]
 have e:uhQ b B H=_:=lgZ wY N ubx.A B H b s o f
 rw[e] at m
 exact m.trans (max_le (lgY wY N ubx.A B H b s f) le_rfl)
lemma hOZ
  (g h:Idx->Fld) (m B H l e d cap:ℕ) (w:aax)
  (v:d=1\/d=2)
  (b:uhe.ail m B l e d H cap w=true)
  (Φ:Polynomial (Polynomial (Polynomial Fld)))
  (D:Φ≠0)
  (y:Fe.Gl.tG Φ wY<=l)
  (J:Φ.natDegree<=B)
  (M: ∀ j a,((Φ.coeff j).coeff a).natDegree<=H)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (O: ∀ z∈S,(P z).natDegree<=wY)
  (o: ∀ z∈S,triEval Φ z (P z)=0)
  (q: ∀ z∈S,ubx.A<=(Az z).card)
  (p: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=g i+z^d*h i)
  (u: ∀ z∈S,ufs g h (Az z))
  (t: ∀ z∈S,
   (Fe.Gl.tG Φ wY:ℤ) -
    (∑ i∈Az z,(Fa.Da Φ (BinaryIRSProfile.domain i) (linePow g h d i):ℤ)) +
    (2*m:ℤ)*((Az z).card-(ubx.A:ℤ))<=(e:ℤ)):
  (S.card:ℚ)<=(cap:ℚ):=by
 by_cases Q:w.useP64=true
 ·simp only[uhe.ail,Q,if_true,Bool.and_eq_true,decide_eq_true_eq] at b
  have r:=lo0 g h 1 m B H l e d w v b.1 Φ D y J M S P Az O o q p u t
  simp only[Nat.cast_one,div_one] at r
  apply r.trans
  have f:=b.2
  rw[Nat.add_assoc] at f
  exact_mod_cast f
 ·simp only[uhe.ail,if_neg Q,decide_eq_true_eq] at b
  have R:1<=d:=by omega
  have C:=loW g h B H d R b.1 Φ D J M S P Az O o q p u
  apply C.trans
  let n:=ubx.A-wY
  let x:=N-wY
  let G:=1+(2*wY-1)*(2*B-1)+2*(B-(2*wY+1))
  let k:=(2*B-1)*n+x*G
  let c:=x*d*B+d*(N-wY-1)*B*n
  change ((k:ℚ)/(n:ℚ))*(H:ℚ)+(c:ℚ)/(n:ℚ)<=(cap:ℚ)
  rw[div_mul_eq_mul_div,<-add_div]
  apply(div_le_iff₀ (by decide:(0:ℚ)<(n:ℚ))).mpr
  have s:k*H+c<=cap*n:=by
   simpa only[k,c,n,x,G,N,wY,ubx.A,Nat.add_assoc] using b.2
  exact_mod_cast s
end flt
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.blQ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ucK dgX
open u9O ucU Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (A linePow ufs)
open scoped BigOperators
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure aBW where
 plan:Do
 d:ℕ
 WP:ℕ
 B:ℕ
 D:ℕ
 witness:Og.aax
def iBE (q:ℕ):=q*2100000000000000000
def mGi (c b a:ℕ) (t:aBW) (q:ℕ):Bool:=
 let p:=t.plan
 let h:=1902+q
 decide (p.q=q/\0< p.m/\t.d<=p.m/\1<=p.s/\p.lo< p.hi/\p.hi*wY<=p.WFhi /\
  p.WFhi<=p.W/\p.s*h+h+q*max (p.W/(wY-1)) (p.s+2*(p.m+2*t.d))<=p.cap /\
  (p.W:ℤ)<(2*(p.m:ℤ)+3*t.d)*A-t.d*((p.WFhi:ℤ)-(wY-1:ℕ)-(c:ℤ)) /\
  p.W+p.s*(p.WFhi-(wY-1))<=t.WP/\t.WP/wY<=t.B/\p.s*b<=t.D) &&
 uhe.ail (p.m-t.d) t.B t.WP t.D q p.cap a t.witness
def mGj (a:ℕ) (t:aBW) (q:ℕ):Bool:=
 mGi 20972 a (iBE q) t q
end ProximityPrize.SubmissionBinaryLower.blQ
section
namespace ProximityPrize.SubmissionBinaryLower.ijj
open blQ
open u3W Og
set_option maxHeartbeats 2000000
end ProximityPrize.SubmissionBinaryLower.ijj
end
section
namespace ProximityPrize.SubmissionBinaryLower.ahk
open blQ
open dgX
end ProximityPrize.SubmissionBinaryLower.ahk
end
section
namespace ProximityPrize.SubmissionBinaryLower.ahk
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw
open ubx (A ufs)
open udD (G_val)
open blQ u9O ucU ucK
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def ctg (k:I->ℕ) (S:Finset I) (j:ℕ):ℕ:=
 (S.filter fun i=>min (k i) 3=j).card
lemma ahW:Fintype.card I=N:=by
 rw[BinaryIRSProfile.card_index]
 rfl
def fQY (b a:ℕ->ℕ) (W:ℕ) (j:Fin 23):ℚ:=
 if j.val<4 then (b j.val:ℚ)/N
 else if 5<=j.val/\j.val<=8 then (a (j.val-5):ℚ)/N
 else if j.val=22 then (W:ℚ)/wY else 0
noncomputable def profile (k:I->ℕ) (S:Finset I) (W:ℕ):Fin 23→ℚ:=
 fQY (count k) (ctg k S) W
end ProximityPrize.SubmissionBinaryLower.ahk
end
section
namespace ProximityPrize.SubmissionBinaryLower.u3U
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open u9O ucU
open blQ
open ahk (ctg profile fQY ahW)
open scoped BigOperators
set_option maxRecDepth 2500
set_option maxHeartbeats 800000
local notation "I" => BinaryIRSProfile.Index
noncomputable def b02 (k:I->ℕ) (U:Finset I):ℤ:=
 (ctg k U 1:ℤ)+2*ctg k U 2+4*ctg k U 3+count k 2+2*count k 3
structure nvF (q:ℕ) (t:aBW):Prop where
 sound:mGj 20971 t q=true
 uniform:t.d=0
 degree:t.B<=1314
 fieldRoom:t.plan.cap<2^192
 lo:t.plan.lo=5242874/1048575
 hi:t.plan.hi=28/5
end ProximityPrize.SubmissionBinaryLower.u3U
end
section
namespace ProximityPrize.SubmissionBinaryLower.fl5
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open scoped BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation (priority:=high) "X" => Polynomial.X
lemma l9t {R:Type*} [CommRing R] (h g:R[X]) (p:R) (b:h.natDegree=4)
  (f:g.natDegree<=5):
  (taylor p h).resultant (taylor p g) 4 5=h.resultant g 4 5:=by
 obtain⟨k,e⟩:=Nat.exists_eq_add_of_le f
 have j:(taylor p h).natDegree=4:=(natDegree_taylor _ _).trans b
 have c:(taylor p g).natDegree=g.natDegree:=natDegree_taylor _ _
 conv_lhs=>arg 4;rw[e,<-c]
 conv_rhs=>arg 4;rw[e]
 rw[resultant_add_right_deg _ _ _ _ k le_rfl,resultant_add_right_deg _ _ _ _ k le_rfl]
 have d:(taylor p h).coeff 4=h.coeff 4:=by
  calc
   _=(taylor p h).leadingCoeff:=by rw[<-j,coeff_natDegree]
   _=h.leadingCoeff:=leadingCoeff_taylor _ _
   _=_:=by rw[<-coeff_natDegree,b]
 rw[d]
 have a:=resultant_taylor h g p
 rw[natDegree_taylor,natDegree_taylor,b] at a
 rw[c,a]
end ProximityPrize.SubmissionBinaryLower.fl5
end
section
namespace ProximityPrize.SubmissionBinaryLower.lfg
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw NQ ukp lY
open fl5
open scoped BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.lfg
end
section
namespace ProximityPrize.SubmissionBinaryLower.Fl
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
section Ring
variable {R:Type*} [CommRing R]
noncomputable def quartic (a b c:R):R[X]:=C a*X^4+C b*X^2+C c
lemma u8H (a b c:R):(quartic a b c).natDegree<=4:=by
 unfold quartic
 apply(natDegree_add_le _ _).trans
 apply max_le
 ·apply(natDegree_add_le _ _).trans
  exact max_le (natDegree_C_mul_X_pow_le a 4) ((natDegree_C_mul_X_pow_le b 2).trans (by decide))
 ·simp
private def block (a b c A B D:R):Matrix (Fin 4) (Fin 4) R:=
 Matrix.of ![![D,0,c,0],![B,D,b,c],![A,B,a,b],![0,A,0,a]]
private def ceN:Fin 4 ⊕ Fin 4 ≃ Fin 8 where
 toFun:=Sum.elim (fun i=>⟨2*i.val,by omega⟩) (fun i=>⟨2*i.val+1,by omega⟩)
 invFun i:=if i.val % 2=0 then Sum.inl ⟨i.val/2,by omega⟩
  else Sum.inr ⟨i.val/2,by omega⟩
 left_inv:=by rintro(i|i)<;>fin_cases i<;>decide
 right_inv:=by intro i;fin_cases i<;>decide
private lemma enI (a b c:R) (k:ℕ):
  (quartic a b c).coeff k=if k=4 then a else if k=2 then b else if k=0 then c else 0:=by
 unfold quartic;simp only[coeff_add,coeff_C_mul_X_pow,coeff_C]
 rcases k with _|_|_|_|_|k<;>simp
private lemma fAv (a b c:R) (k:ℕ) (d:k % 2=1):(quartic a b c).coeff k=0:=by
 rw[enI];split_ifs<;>first | rfl | omega
private lemma dxo (p q:R[X]) (i j:Fin 8):
  Polynomial.sylvester p q 4 4 i j =
   if j.val < 4 then
    if j.val<=i.val/\i.val<=j.val + 4 then q.coeff (i.val-j.val) else 0
   else
    if j.val-4<=i.val/\i.val<=j.val then p.coeff (i.val-(j.val-4)) else 0:=by
 simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases]
 by_cases h:j.val < 4
 ·simp only[h,↓reduceDIte,↓reduceIte,Fin.castLT,Set.mem_Icc]
 ·have a:j.val-4 + 4=j.val:=by omega
  simp only[h,↓reduceDIte,↓reduceIte,Fin.subNat,Fin.val_cast,Set.mem_Icc,a,eqRec_eq_cast,cast_eq]
private lemma ljn (a b c A B D:R):
  Matrix.reindex ceN.symm ceN.symm
   (Polynomial.sylvester (quartic a b c) (quartic A B D) 4 4)=
   Matrix.fromBlocks (block a b c A B D) 0 0 (block a b c A B D):=by
 ext i j
 rcases i with i|i<;>rcases j with j|j
 ·simp only[Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.fromBlocks_apply₁₁,
   Equiv.symm_symm,ceN,Equiv.coe_fn_mk,Sum.elim_inl,dxo]
  fin_cases i<;>fin_cases j<;>(dsimp only;simp only[block,Matrix.of_apply,Fin.isValue,Fin.val_zero,Fin.val_one,Fin.val_two,Fin.val_mk,show (3:Fin 4).val=3 from rfl,enI];split_ifs<;>first | rfl | contradiction | omega)
 ·simp only[Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.fromBlocks_apply₁₂,
   Matrix.zero_apply,Equiv.symm_symm,ceN,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,dxo]
  split_ifs<;>first | rfl | exact fAv _ _ _ _ (by omega)
 ·simp only[Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.fromBlocks_apply₂₁,
   Matrix.zero_apply,Equiv.symm_symm,ceN,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,dxo]
  split_ifs<;>first | rfl | exact fAv _ _ _ _ (by omega)
 ·simp only[Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.fromBlocks_apply₂₂,
   Equiv.symm_symm,ceN,Equiv.coe_fn_mk,Sum.elim_inr,dxo]
  fin_cases i<;>fin_cases j<;>(dsimp only;simp only[block,Matrix.of_apply,Fin.isValue,Fin.val_zero,Fin.val_one,Fin.val_two,Fin.val_mk,show (3:Fin 4).val=3 from rfl,enI];split_ifs<;>first | rfl | contradiction | omega)
variable [CharP R 2]
private lemma iDK (a b c A B D:R):
  (block a b c A B D).det=(a*D+c*A)^2+(a*B+b*A)*(b*D+c*B):=by
 rw[Matrix.det_succ_row_zero]
 simp[Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,block,Matrix.of_apply,
  show Fin.succAbove (2:Fin 4) (2:Fin 3)=3 by decide]
 have d:(2:R)=0:=CharP.cast_eq_zero R 2
 linear_combination -d*(a*b*B*D+2*a*c*A*D+b*c*A*B)
lemma lM4 (a b c A B D:R):
  resultant (quartic a b c) (quartic A B D) 4 4=
   ((a*D+c*A)^2+(a*B+b*A)*(b*D+c*B))^2:=by
 rw[resultant,<-Matrix.det_reindex_self ceN.symm,ljn,
  Matrix.det_fromBlocks_zero₂₁,iDK]
 ring
end Ring
lemma mgu {R:Type*} [CommRing R] [Nontrivial R] (h v:R[X])
  (d:h.natDegree<=4) (j:v.natDegree<=4):
  h.resultant (X*v) 4 5=(h.coeff 0)*(h.resultant v 4 4):=by
 obtain⟨l,e⟩:=Nat.exists_eq_add_of_le j
 have f:(X*v).natDegree<=1+v.natDegree:=natDegree_mul_le.trans (by simp)
 have a:=resultant_mul_right h (Polynomial.X:R[X]) v 4 d
 simp only[natDegree_X] at a
 have g:h.resultant Polynomial.X 4 1=h.coeff 0:=by
  calc
   _=h.resultant ((Polynomial.X:R[X])^(1:ℕ)) 4 1:=by rw[pow_one]
   _=(-1:R)^(4*1:ℕ)*(h.coeff 0)^(1:ℕ):=resultant_X_pow_right h 4 1 d
   _=_:=by ring
 rw[g] at a
 calc
  _=(h.coeff 4)^l*h.resultant (X*v) 4 (1+v.natDegree):=by
   have b:(5:ℕ)=(1+v.natDegree)+l:=by omega
   conv_lhs=>arg 4;rw[b]
   exact resultant_add_right_deg _ _ _ _ _ f
  _=_:=by
   have c:h.resultant v 4 4=(h.coeff 4)^l*h.resultant v 4 v.natDegree:=by
    conv_lhs=>arg 4;rw[e]
    exact resultant_add_right_deg _ _ _ _ l le_rfl
   rw[c,a]
   ring
section Domain
variable {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
omit [IsDomain R] in
private lemma flI (a b c v:R):
  taylor v (quartic a b c)=quartic a b (c+b*v^2+a*v^4):=by
 have d:(X+C v:R[X])^4=X^4+(C v)^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,<-pow_mul,<-pow_mul]
 unfold quartic
 simp only[map_add,taylor_mul,taylor_C,taylor_X_pow]
 rw[d,add_pow_char _ _ 2]
 simp only[<-map_pow,map_mul]
 ring
omit [IsDomain R] [CharP R 2] in
private lemma mhn (a b c:R) (d:a≠0):(quartic a b c).natDegree=4:=by
 apply le_antisymm (u8H _ _ _)
 apply le_natDegree_of_ne_zero
 simpa [quartic,coeff_C_mul_X_pow,coeff_add,coeff_C] using d
lemma lr6 (a b c A B D v w p q r M k:R)
  (x:a≠0)
  (J:a*D+c*A=p^2) (t:a*B+b*A=q^2) (O:b*D+c*B=r^2)
  (s:p^2+q*r=M^2*k):
  let h:=quartic a b c
  let g:=quartic A B D
  let f:=(X+C v)*g+C w*h
  h.resultant f 4 5=(c+b*v^2+a*v^4)*M^8*k^4:=by
 dsimp only
 let h:=quartic a b c
 let g:=quartic A B D
 let f:=(X+C v)*g+C w*h
 change h.resultant f 4 5=_
 have u:h.natDegree=4:=mhn _ _ _ x
 have G:f.natDegree<=5:=by
  apply(natDegree_add_le _ _).trans
  apply max_le
  ·exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_add_C v).le (u8H _ _ _))
  ·exact natDegree_mul_le.trans (by rw[natDegree_C,u];decide)
 let d:=c+b*v^2+a*v^4
 let E:=D+B*v^2+A*v^4
 let m:=quartic a b d
 let o:=quartic A B E
 have z:taylor v f=X*o+C w*m:=by
  have y:(C v+C v:R[X])=0:=CharTwo.add_self_eq_zero _
  unfold f
  simp only[map_add,taylor_mul,taylor_X,taylor_C,add_assoc,y,add_zero,h,g,
   flI,m,o,d,E]
 have n:m.resultant (X*o+C w*m) 4 5=m.resultant (X*o) 4 5:=by
  rw[mul_comm (C w) m]
  exact resultant_add_mul_right m _ (C w) 4 5 (by rw[natDegree_C];decide) (u8H _ _ _)
 have j:h.resultant f 4 5=m.resultant (X*o) 4 5:=by
  rw[<-fl5.l9t h f v u G,z]
  change (taylor v (quartic a b c)).resultant _ _ _=_
  rw[flI]
  exact n
 rw[j,mgu _ _ (u8H _ _ _) (u8H _ _ _)]
 have l:m.coeff 0=d:=by simp[m,quartic,coeff_C]
 rw[l,show m.resultant o 4 4=_ from lM4 _ _ _ _ _ _]
 have H:a*E+d*A=p^2+q^2*v^2:=by
  unfold E d
  linear_combination J+v^2*t+CharTwo.add_self_eq_zero (a*A*v^4)
 have N:b*E+d*B=r^2+q^2*v^4:=by
  unfold E d
  linear_combination O+v^4*t+CharTwo.add_self_eq_zero (b*B*v^2)
 rw[H,N,t]
 have e:(p^2+q^2*v^2)^2+q^2*(r^2+q^2*v^4)=(p^2+q*r)^2:=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination CharTwo.add_self_eq_zero (q^4*v^4)
 rw[e,s]
 ring
end Domain
section Field
variable {K:Type*} [Field K] [CharP K 2]
end Field
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary lY
open Hv VE
local notation "K" => BinaryIRSProfile.Field
end ProximityPrize.SubmissionBinaryLower.Fl
end
section
namespace ProximityPrize.SubmissionBinaryLower.Fl
open Polynomial lY Hv VE
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
noncomputable abbrev ji:K[X] →+* E:=algebraMap K[X] E
noncomputable abbrev Ec {D:kA} (S:pX D):E:=
 ji S.R/ji (S.p.comp (X^2))
noncomputable abbrev dut {D:kA} (S:pX D):E:=
 ji S.R.derivative/ji (S.p.comp (X^2))
private lemma mhu {F:Type*} [Field F] (d r e a c p:F)
  (f:d≠0) (b:c*r+a*e=d*p):
  p=c*(r/d)+a*(e/d):=by
 field_simp
 linear_combination -b
lemma unF {D:kA} (S:pX D):
  D.f1.map ji=quartic (ji (D.gj 2)) (ji (D.gj 1)) (ji (D.gj 0)) /\
  D.f0.map ji=(X+C (Ec S))*
    quartic (ji (D.gj 2).derivative) (ji (D.gj 1).derivative)
     (ji (D.gj 0).derivative)+C (dut S)*(D.f1.map ji):=by
 have a:D.f1.map ji=quartic (ji (D.gj 2)) (ji (D.gj 1)) (ji (D.gj 0)):=by
  rw[D.umE,Fin.sum_univ_three]
  simp[quartic]
  ring
 have δn:S.p.comp (X^2)≠0:=fun z=>S.hp ((uhb _).mp z)
 have b:ji (S.p.comp (X^2))≠0:=fun h=>
  δn ((IsFractionRing.injective K[X] E) (h.trans (map_zero ji).symm))
 have c (j:Fin 3):ji ((D.Pj j).comp (X^2))=
   ji (D.gj j).derivative*Ec S+ji (D.gj j)*dut S:=by
  have e:=congrArg ji (uk2 S j)
  rw[derivative_mul,map_add,map_mul,map_mul,map_mul] at e
  exact mhu _ _ _ _ _ _ b e
 refine⟨a,?_⟩
 rw[a,D.uwq,Fin.sum_univ_three]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,Polynomial.map_add,Polynomial.map_mul,
  Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,c,<-ulj,quartic,
  map_add,map_mul]
 norm_num
 ring
private lemma l2z {F:Type*} [Field F] [CharP F 2]
  (h f:F[X]) (a b c d e c' v j p q r M k:F)
  (n:h=quartic a b c) (m:f=(X+C v)*quartic d e c'+C j*h)
  (l:a≠0) (o:a*c'+c*d=p^2) (s:a*e+b*d=q^2) (t:b*c'+c*e=r^2)
  (g:p^2+q*r=M^2*k):
  resultant f h 5 4=(h.eval v)*M^8*k^4:=by
 rw[resultant_comm,show (5*4:ℕ)=20 by decide,show (-1:F)^20=1 by ring,one_mul,m,n]
 rw[lr6 a b c d e c' v j p q r M k l o s t g]
 simp only[quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 ring
lemma egH {D:kA} (S:pX D)
  (p q r M k:E)
  (b:ji (D.gj 2*D.gj 0).derivative=p^2)
  (c:ji (D.gj 2*D.gj 1).derivative=q^2)
  (d:ji (D.gj 1*D.gj 0).derivative=r^2)
  (a:p^2+q*r=M^2*k):
  ji D.ResY=((D.f1.map ji).eval (Ec S))*M^8*k^4:=by
 obtain⟨h,f⟩:=unF S
 have g:ji (D.gj 2)≠0:=fun z=>
  D.GV ((IsFractionRing.injective K[X] E) (z.trans (map_zero ji).symm))
 have j (u v:K[X]):ji (u*v).derivative=
   ji u*ji v.derivative+ji v*ji u.derivative:=by
  rw[derivative_mul,map_add,map_mul,map_mul]
  ring
 rw[j] at b c d
 have e:=l2z (D.f1.map ji) (D.f0.map ji)
  (ji (D.gj 2)) (ji (D.gj 1)) (ji (D.gj 0))
  (ji (D.gj 2).derivative) (ji (D.gj 1).derivative) (ji (D.gj 0).derivative)
  (Ec S) (dut S) p q r M k h f g b c d a
 unfold kA.ResY
 rw[<-resultant_map_map]
 exact e
lemma l2y {D:kA} (S:pX D)
  (p q r M k lam U a:E)
  (d:ji (D.gj 2*D.gj 0).derivative=p^2)
  (e:ji (D.gj 2*D.gj 1).derivative=q^2)
  (f:ji (D.gj 1*D.gj 0).derivative=r^2)
  (b:p^2+q*r=M^2*k)
  (c:(D.f1.map ji).eval (Ec S)=lam*ji (D.gj 2)*M^3*U*a^4):
  ji D.ResY=lam*M^11*ji (D.gj 2)*U*(k*a)^4:=by
 rw[egH S p q r M k d e f b,c]
 ring
end ProximityPrize.SubmissionBinaryLower.Fl
end
end
end UnitGroupOfTerminalNativeResultant6407
section UnitHasseEliminantRoot6407
section
section
namespace ProximityPrize.SubmissionBinaryLower.lfd
open Polynomial ubl lY lY.kA
open lY.pX VE
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation (priority:=high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.lfd
end
section
namespace ProximityPrize.SubmissionBinaryLower.fl2
open Polynomial ubl ubi NQ
open lY lY.kA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.fl2
end
section
namespace ProximityPrize.SubmissionBinaryLower.uef
open Polynomial ubl lY lY.kA
open lY.pX VE Hv ueP
open fl2
open scoped Classical BigOperators
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uef
end
section
namespace ProximityPrize.SubmissionBinaryLower.uef
open Polynomial ubl ubi lY lY.kA
open lY.pX Hv fl2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open sY VE
open scoped Classical BigOperators
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uef
end
namespace ProximityPrize.SubmissionBinaryLower.fl4
open Polynomial lY ubi ubw NQ Ew
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 5300
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma hSk (f:BiPoly K) (x y:K):
  (f.eval (C y)).comp (C x+X)=(tU x y f).coeff 0:=by
 rw[coeff_zero_eq_eval_zero]
 unfold tU
 rw[eval_comp,eval_add,eval_C,eval_X,add_zero]
 have e:=(Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=f) (C y)).symm
 simpa only[coe_compRingHom,C_comp] using e
section Field
variable {F:Type*} [Field F] [CharP F 2]
private lemma hIz (p:F[X]) (x:F) (n:p≠0)
  (b:p.rootMultiplicity x%2=1):
  p.derivative≠0/\p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let a:=X-C x
 obtain⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd n x
 have k:g.eval x≠0:=fun z=>gd (dvd_iff_isRoot.mpr z)
 have l:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at b
  omega
 have mp:m-1+1=m:=by change m%2=1 at b;omega
 let H:=C (m:F)*g+a*g.derivative
 have f:H.eval x≠0:=by
  simpa [H,a,eval_add,eval_mul] using (mul_ne_zero l k)
 have c:H≠0:=fun z=>f (by simp[z])
 have h:p.derivative=a^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*a^(m-1)*g+a^m*g.derivative=_
  conv_lhs=>arg 2;arg 1;rw[<-mp,pow_succ]
  unfold H
  ring
 have j:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) c
 refine⟨j,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) c),
  rootMultiplicity_eq_zero f]
 change ((X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
lemma l2T (a c δ U f:F[X]) (x:F)
  (l:a.eval x≠0) (m:c≠0) (q:c.rootMultiplicity x=1) (r:δ≠0)
  (e:f.eval x=0) (d:δ∣(a*U).derivative)
  (b:(c*U).derivative=δ*f):
  U=0\/δ.rootMultiplicity x< U.rootMultiplicity x:=by
 by_cases g:U=0
 ·exact Or.inl g
 right
 by_contra! v
 have k:a≠0:=fun z=>l (by simp[z])
 have j:=rootMultiplicity_mul (x:=x) (mul_ne_zero k g)
 rw[rootMultiplicity_eq_zero l,zero_add] at j
 have n:U.rootMultiplicity x%2=0:=by
  rcases Nat.mod_two_eq_zero_or_one (U.rootMultiplicity x) with s|u
  ·exact s
  ·have⟨ne,ord⟩:=hIz (a*U) x (mul_ne_zero k g) (by rwa [j])
   have t:=rootMultiplicity_le_rootMultiplicity_of_dvd ne d x
   omega
 have h:=rootMultiplicity_mul (x:=x) (mul_ne_zero m g)
 rw[q] at h
 have⟨ne,ord⟩:=hIz (c*U) x (mul_ne_zero m g) (by rw[h];omega)
 have o:f≠0:=fun z=>ne (by rw[b,z,mul_zero])
 have p:0< f.rootMultiplicity x:=(rootMultiplicity_pos o).mpr e
 rw[b,rootMultiplicity_mul (mul_ne_zero r o),h] at ord
 omega
end Field
open Hv VE
lemma l5H {D:kA} (S:pX D) (y:K):
  ((D.f1.eval (C y))*(S.R+(S.p.comp (X^2))*C y)).derivative=
   (S.p.comp (X^2))*(D.f0.eval (C y)):=by
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*C y
 have b:δ.derivative=0:=uif _
 have a (j:Fin 3):(D.gj j*U).derivative=
   δ*((D.Pj j).comp (X^2)+(D.gj j).derivative*C y):=by
  unfold U
  rw[mul_add,derivative_add,uk2 S j]
  simp only[derivative_mul,b,derivative_C,zero_mul,mul_zero,add_zero]
  ring
 change ((D.f1.eval (C y))*U).derivative=δ*(D.f0.eval (C y))
 rw[D.umE,D.uwq,Fin.sum_univ_three,Fin.sum_univ_three]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,eval_add,eval_mul,eval_C,eval_pow,eval_X,
  <-ulj]
 norm_num only[Nat.reduceMul,Nat.reduceAdd,pow_zero,pow_one,mul_one]
 have c:=a 0
 have d:=a 1
 have e:=a 2
 have h:(D.gj 0+D.gj 1*(C y)^2+D.gj 2*(C y)^4)*U=
   D.gj 0*U+(D.gj 1*U)*(C y)^2+(D.gj 2*U)*(C y)^4:=by ring
 rw[h,derivative_add,derivative_add,derivative_mul (f:=D.gj 1*U) (g:=(C y)^2),
  derivative_mul (f:=D.gj 2*U) (g:=(C y)^4),c,d,e]
 simp only[RA,ufG,mul_zero,add_zero]
 ring
lemma l5K {D:kA} (S:pX D)
  (i:I) (c:D.k i=1) (j:Fin 3) (f:(D.gj j).eval (BinaryIRSProfile.domain i)≠0)
  (g:D.f1.eval (C (D.y i))≠0)
  (b:(D.f1.eval (C (D.y i))).rootMultiplicity (BinaryIRSProfile.domain i)=1):
  let δ:=S.p.comp (X^2)
  let U:=S.R+δ*C (D.y i)
  U=0\/δ.rootMultiplicity (BinaryIRSProfile.domain i)< U.rootMultiplicity (BinaryIRSProfile.domain i):=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let y:=D.y i
 let a:=D.gj j
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*C y
 have v:(D.f0.eval (C y)).eval x=0:=by
  have e:=(D.unm i).1 0 0 (by rw[c];decide)
  rw[<-hSk,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at e
  exact e
 have h:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have d:δ∣(a*U).derivative:=by
  unfold U
  rw[mul_add,derivative_add,show (a*S.R).derivative=δ*((D.Pj j).comp (X^2)) from uk2 S j]
  apply dvd_add (dvd_mul_right _ _)
  simp only[derivative_mul,show δ.derivative=0 from uif _,
   derivative_C,zero_mul,mul_zero,add_zero]
  rw[show a.derivative*(δ*C y)=δ*(a.derivative*C y) by ring]
  exact dvd_mul_right _ _
 exact l2T a (D.f1.eval (C y)) δ U (D.f0.eval (C y)) x
  f g b h v d (l5H S y)
lemma l5J {D:kA} (S:pX D)
  (i:I) (b:D.k i=1) (c:(D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
  (d:D.f1.eval (C (D.y i))≠0)
  (a:(D.f1.eval (C (D.y i))).rootMultiplicity (BinaryIRSProfile.domain i)=1):
  let δ:=S.p.comp (X^2)
  let U:=S.R+δ*C (D.y i)
  U=0\/δ.rootMultiplicity (BinaryIRSProfile.domain i)< U.rootMultiplicity (BinaryIRSProfile.domain i):=
 l5K S i b 2 c d a
section NormalForm
variable {F:Type*} [Field F] [CharP F 2]
private lemma bzn (p:F[X]) (a:p≠0) (x:F) (n:ℕ):
  (p^n).rootMultiplicity x=n*p.rootMultiplicity x:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ a) a),ih,Nat.succ_mul]
private lemma fwi (p q:F[X]) (x:F) (c:p≠0)
  (d:(X-C x)^(p.rootMultiplicity x+1)∣q):
  p+q≠0/\(p+q).rootMultiplicity x=p.rootMultiplicity x:=by
 have a (u:ℕ) (e:(X-C x)^u∣p+q) (f:(X-C x)^u∣q):(X-C x)^u∣p:=by
  simpa using dvd_sub e f
 have h:=pow_rootMultiplicity_not_dvd c x
 have b:p+q≠0:=fun z=>h (a _ (z.symm ▸ dvd_zero _) d)
 refine⟨b,le_antisymm ((rootMultiplicity_le_iff b _ _).mpr (fun e=>h (a _ e d))) ?_⟩
 apply(le_rootMultiplicity_iff b).mpr
 exact dvd_add (pow_rootMultiplicity_dvd _ _) ((pow_dvd_pow _ (Nat.le_succ _)).trans d)
private lemma l6Y (M A B:F[X]) (x:F)
  (d:M.rootMultiplicity x=1) (a:M≠0)
  (j:M^3*A^4+M^4*B^4≠0):
  (M^3*A^4+M^4*B^4).rootMultiplicity x%4=0 \/
   (M^3*A^4+M^4*B^4).rootMultiplicity x%4=3:=by
 by_cases b:A=0
 ·have c:B≠0:=fun z=>j (by simp[b,z])
  left
  rw[b,zero_pow (by decide:4≠0),mul_zero,zero_add,
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ a) (pow_ne_zero _ c)),
   bzn M a,bzn B c,d]
  omega
 by_cases c:B=0
 ·right
  rw[c,zero_pow (by decide:4≠0),mul_zero,add_zero,
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ a) (pow_ne_zero _ b)),
   bzn M a,bzn A b,d]
  omega
 let p:=M^3*A^4
 let q:=M^4*B^4
 have f:p≠0:=mul_ne_zero (pow_ne_zero _ a) (pow_ne_zero _ b)
 have g:q≠0:=mul_ne_zero (pow_ne_zero _ a) (pow_ne_zero _ c)
 have mp:p.rootMultiplicity x=3+4*A.rootMultiplicity x:=by
  unfold p
  rw[rootMultiplicity_mul f,bzn M a,bzn A b,d]
 have h:q.rootMultiplicity x=4+4*B.rootMultiplicity x:=by
  unfold q
  rw[rootMultiplicity_mul g,bzn M a,bzn B c,d]
 by_cases k:p.rootMultiplicity x< q.rootMultiplicity x
 ·right
  have e:=(fwi p q x f ((le_rootMultiplicity_iff g).mp (by omega))).2
  change (p+q).rootMultiplicity x%4=3
  rw[e,mp]
  omega
 ·left
  have e:=(fwi q p x g ((le_rootMultiplicity_iff f).mp (by omega))).2
  change (p+q).rootMultiplicity x%4=0
  rw[add_comm,e,h]
  omega
lemma l2S (a b c δ U:F[X]) (x:F)
  (o:c≠0) (l:δ≠0)
  (d:U=0\/δ.rootMultiplicity x< U.rootMultiplicity x)
  (f:c.rootMultiplicity x=1):
  let h:=δ^4*c+b*δ^2*U^2+a*U^4
  h≠0/\h.rootMultiplicity x=4*δ.rootMultiplicity x+1:=by
 let p:=δ^4*c
 let h:=δ^4*c+b*δ^2*U^2+a*U^4
 have k:p≠0:=mul_ne_zero (pow_ne_zero _ l) o
 have v:p.rootMultiplicity x=4*δ.rootMultiplicity x+1:=by
  unfold p
  rw[rootMultiplicity_mul k,bzn δ l,f]
 have j:h≠0/\h.rootMultiplicity x=p.rootMultiplicity x:=by
  rcases d with z|u
  ·simpa [h,p,z] using (show p≠0/\p.rootMultiplicity x=p.rootMultiplicity x from ⟨k,rfl⟩)
  let n:=p.rootMultiplicity x+1
  have m:(X-C x)^(δ.rootMultiplicity x+1)∣U:=
   (pow_dvd_pow _ (Nat.succ_le_of_lt u)).trans (pow_rootMultiplicity_dvd _ _)
  have j:(X-C x)^δ.rootMultiplicity x∣δ:=pow_rootMultiplicity_dvd _ _
  have r:(X-C x)^n∣b*δ^2*U^2:=by
   have e:=mul_dvd_mul (pow_dvd_pow_of_dvd j 2) (pow_dvd_pow_of_dvd m 2)
   rw[<-pow_mul,<-pow_mul,<-pow_add] at e
   have t:n<=δ.rootMultiplicity x*2+(δ.rootMultiplicity x+1)*2:=by unfold n;omega
   have q:=(pow_dvd_pow _ t).trans e
   simpa only[mul_assoc] using (dvd_mul_of_dvd_right q b)
  have s:(X-C x)^n∣a*U^4:=by
   have e:=pow_dvd_pow_of_dvd m 4
   rw[<-pow_mul] at e
   exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by unfold n;omega)).trans e) _
  have g:=fwi p (b*δ^2*U^2+a*U^4) x k (dvd_add r s)
  simpa only[p,h,add_assoc] using g
 exact⟨j.1,j.2.trans v⟩
lemma l6X
  (a b c δ U M A B Q:F[X]) (x:F) (o:a.eval x≠0)
  (t:c≠0) (k:δ≠0) (l:Q≠0) (s:M≠0) (r:M.rootMultiplicity x=1)
  (g:U=0\/δ.rootMultiplicity x< U.rootMultiplicity x)
  (j:c.rootMultiplicity x=1)
  (f:Q^4*(δ^4*c+b*δ^2*U^2+a*U^4)=a*δ^4*(M^3*A^4+M^4*B^4)):False:=by
 let h:=δ^4*c+b*δ^2*U^2+a*U^4
 have m:=l2S a b c δ U x t k g j
 have n:a≠0:=fun z=>o (by simp[z])
 have d:M^3*A^4+M^4*B^4≠0:=by
  intro z
  rw[z,mul_zero] at f
  exact(mul_ne_zero (pow_ne_zero _ l) m.1) f
 have e:=congrArg (Polynomial.rootMultiplicity x) f
 change (Q^4*h).rootMultiplicity x=_
  at e
 rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ l) m.1),bzn Q l,m.2,
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero n (pow_ne_zero _ k)) d),
  rootMultiplicity_mul (mul_ne_zero n (pow_ne_zero _ k)),rootMultiplicity_eq_zero o,
  zero_add,bzn δ k] at e
 rcases l6Y M A B x r s d with p|q<;>omega
end NormalForm
open ubl
private lemma l5I (i:I):
  jF≠0/\jF.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 let x:=BinaryIRSProfile.domain i
 obtain⟨line,mu,_⟩:=ue4
 have a:jF.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have b:jF≠0:=fun z=>a (by rw[z,derivative_zero])
 have c:jF.derivative.rootMultiplicity x=0:=by rw[line,rootMultiplicity_C]
 have e:0< jF.rootMultiplicity x:=(rootMultiplicity_pos b).mpr (ujw i)
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero jF x a
 rw[c] at d
 refine⟨b,?_⟩
 change jF.rootMultiplicity x=1
 omega
lemma l8e {D:kA} (S:pX D)
  (i:I) (j:D.k i=1) (l:(D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
  (A B Q:K[X]) (n:Q≠0)
  (g:
   let a:=D.gj 2
   let b:=D.gj 1
   let c:=D.f1.eval (C (D.y i))
   let δ:=S.p.comp (X^2)
   let U:=S.R+δ*C (D.y i)
   Q^4*(δ^4*c+b*δ^2*U^2+a*U^4)=a*δ^4*(jF^3*A^4+jF^4*B^4)):
  (X-C (BinaryIRSProfile.domain i))^2∣D.f1.eval (C (D.y i)):=by
 let x:=BinaryIRSProfile.domain i
 let y:=D.y i
 let c:=D.f1.eval (C y)
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*C y
 by_cases f:c=0
 ·change _∣c
  rw[f]
  exact dvd_zero _
 by_contra h
 have m:c.eval x=0:=by
  have e:=(D.unm i).2 0 0 (by rw[j];decide)
  rw[<-hSk,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at e
  exact e
 have r:0< c.rootMultiplicity x:=(rootMultiplicity_pos f).mpr m
 have q: ¬2<=c.rootMultiplicity x:=fun e=>h ((le_rootMultiplicity_iff f).mp e)
 have d:c.rootMultiplicity x=1:=by omega
 obtain⟨Mn,M1⟩:=l5I i
 have o:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 exact l6X (D.gj 2) (D.gj 1) c δ U jF A B Q x
  l f o n Mn M1 (l5J S i j l f d) d g
open Fl
local notation "E" => FractionRing K[X]
private lemma mju {F:Type*} [Field F] [CharP F 2] (d r a b c y M A B Q:F)
  (j:d≠0) (h:a≠0) (k:Q≠0)
  (e:(a*(r/d)^4+b*(r/d)^2+c)/a=M^3*(A/Q)^4+M^4*(B/Q)^4):
  Q^4*(d^4*(a*y^4+b*y^2+c)+b*d^2*(r+d*y)^2+a*(r+d*y)^4)=
   a*d^4*(M^3*A^4+M^4*B^4):=by
 have g (u v:F):(u+v)^4=u^4+v^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,<-pow_mul,<-pow_mul]
 rw[g,add_pow_char _ _ 2]
 have f:d^4*(a*y^4+b*y^2+c)+b*d^2*(r^2+(d*y)^2)+a*(r^4+(d*y)^4)=
   a*r^4+b*d^2*r^2+d^4*c:=by
  linear_combination CharTwo.add_self_eq_zero (d^4*a*y^4+d^4*b*y^2)
 rw[f]
 calc
  _=Q^4*d^4*a*((a*(r/d)^4+b*(r/d)^2+c)/a):=by field_simp<;>ring
  _=_:=by rw[e];field_simp<;>ring
lemma l8f {D:kA} (S:pX D)
  (i:I) (h:D.k i=1) (j:(D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
  (R T:E)
  (d:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  (X-C (BinaryIRSProfile.domain i))^2∣D.f1.eval (C (D.y i)):=by
 let y:=D.y i
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*C y
 obtain⟨A,Q₁,Q₁n,r⟩:=IsFractionRing.div_surjective K[X] R
 obtain⟨B,Q₂,Q₂n,t⟩:=IsFractionRing.div_surjective K[X] T
 let Q:=Q₁*Q₂
 have l:Q≠0:=mul_ne_zero (nonZeroDivisors.ne_zero Q₁n) (nonZeroDivisors.ne_zero Q₂n)
 have f:=IsFractionRing.injective K[X] E
 have g (q:K[X]) (qn:q≠0):ji q≠0:=
  fun z=>qn (f (z.trans (map_zero ji).symm))
 have v:=g Q₁ (nonZeroDivisors.ne_zero Q₁n)
 have w:=g Q₂ (nonZeroDivisors.ne_zero Q₂n)
 have m:ji (A*Q₂)/ji Q=R:=by
  rw[<-r]
  simp only[Q,map_mul]
  field_simp
 have n:ji (B*Q₁)/ji Q=T:=by
  rw[<-t]
  simp only[Q,map_mul]
  field_simp
 have e:=(unF S).1
 have u:D.f1.eval (C y)=a*(C y)^4+b*(C y)^2+c:=by
  rw[D.umE,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_C,eval_pow,eval_X,a,b,c]
  ring
 have s:ji δ≠0:=g δ (fun z=>S.hp ((uhb _).mp z))
 have o:ji a≠0:=g a D.GV
 rw[e,<-m,<-n] at d
 simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at d
 apply l8e S i h j (A*Q₂) (B*Q₁) Q l
 dsimp only
 apply f
 change ji (Q^4*(δ^4*D.f1.eval (C y)+b*δ^2*U^2+a*U^4))=
  ji (a*δ^4*(jF^3*(A*Q₂)^4+jF^4*(B*Q₁)^4))
 rw[u]
 simp only[U,map_add,map_mul,map_pow]
 simpa only[map_mul] using mju (ji δ) (ji S.R) (ji a) (ji b) (ji c)
  (ji (C y)) (ji jF) (ji (A*Q₂)) (ji (B*Q₁)) (ji Q)
  s o (g Q l) d
open sY
open BE (ueT)
end ProximityPrize.SubmissionBinaryLower.fl4
namespace ProximityPrize.SubmissionBinaryLower.ujA
open Polynomial lY ubi NQ Ew
open Hv VE
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma u2c {D:kA} (i:I) (b:D.k i=3)
  (a:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  let x:=BinaryIRSProfile.domain i
  let y:=D.y i
  D.f1.map (evalRingHom x)=0 /\
  taylor y (D.f0.map (evalRingHom x))=monomial 5 ((D.gj 2).derivative.eval x) /\
  (D.gj 2).derivative.eval x≠0/\(D.gj 2).rootMultiplicity x=1:=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let y:=D.y i
 let c:=tU x y D.f0
 let f:=tU x y D.f1
 have d:=D.unm i
 have u (j:ℕ) (lo:j<5):(f.coeff j).coeff 0=0:=
  d.2 0 j (by rw[b];simpa using lo)
 have f0 (j:ℕ) (lo:j<5):(c.coeff j).coeff 0=0:=
  d.1 0 j (by rw[b];simpa using lo)
 have A:f.natDegree<=4:=(uo8 _ _ _).le.trans D.uhq.le
 have w:c.natDegree<=5:=(uo8 _ _ _).le.trans D.uj0
 have zero:residue f=0:=by
  apply Polynomial.ext_iff.mpr
  intro j
  rw[residue,coeff_map,coeff_zero]
  change (f.coeff j).eval 0=0
  by_cases l:j<5
  ·rw[<-coeff_zero_eq_eval_zero,u _ l]
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
 have o:D.f1.map (evalRingHom x)=0:=by
  change residue (tU x y D.f1)=0 at zero
  rw[urd] at zero
  exact(taylorEquiv y).injective (by simpa using zero)
 have n:(residue c).coeff 5=(D.gj 2).derivative.eval x:=by
  change (residue (tU x y D.f0)).coeff 5=_
  rw[residue,coeff_map,D.uwD,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
  norm_num[ulj,kA.Bsh,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_pow]
 have e:residue c=monomial 5 ((D.gj 2).derivative.eval x):=by
  apply Polynomial.ext_iff.mpr
  intro j
  by_cases h:j=5
  ·simpa [h] using n
  ·rw[coeff_monomial,Finsupp.single_eq_of_ne h]
   change (residue c).coeff j=0
   rw[residue,coeff_map]
   change (c.coeff j).eval 0=0
   by_cases l:j<5
   ·rw[<-coeff_zero_eq_eval_zero,f0 _ l]
   ·rw[coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
 have g:(D.gj 2).derivative.eval x≠0:=by
  intro z
  rw[z,monomial_zero_right] at e
  change residue (tU x y D.f0)=0 at e
  rw[urd] at e
  have t:=(taylorEquiv y).injective (by simpa using e)
  exact((a.resolve_right (fun v=>v o)) t)
 have q:(D.gj 2).eval x=0:=by
  have z:=congrArg (fun p:K[X]=>p.coeff 4) o
  rw[coeff_map,coeff_zero,D.umE,Fin.sum_univ_three] at z
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] at z
  norm_num at z
  exact z
 have r:(D.gj 2).derivative≠0:=fun z=>g (by simp[z])
 have s:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 2) x r
 rw[rootMultiplicity_eq_zero g] at s
 have m:=(rootMultiplicity_pos D.GV).mpr q
 change 0<(D.gj 2).rootMultiplicity x at m
 change residue (tU x y D.f0)=_ at e
 rw[urd] at e
 refine⟨o,e,g,?_⟩
 change (D.gj 2).rootMultiplicity x=1
 omega
private lemma u1D {F:Type*} [Field F] (f:BiPoly F) (x y:F) (j:ℕ):
  ((taylor (C y) f).coeff j).comp (C x+X)=(tU x y f).coeff j:=by
 let b:=compRingHom (C x+X)
 have a:(X+C (C y):BiPoly F).map b=C (C y)+X:=by
  rw[Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  change X+C ((C y).comp (C x+X))=C (C y)+X
  rw[C_comp,add_comm]
 have e:(taylor (C y) f).map b=tU x y f:=by
  rw[taylor_apply,Polynomial.map_comp,a]
  rfl
 have h:=congrArg (fun p:BiPoly F=>p.coeff j) e
 rw[coeff_map] at h
 exact h
private lemma hNp (D:kA) (x y:K) (j n:ℕ):
  ((tU x y D.f0).coeff j).coeff (2*n+1)=0:=by
 rw[D.uwD,finsetSum_coeff,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro k _
 rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
 split_ifs<;>simp only[coeff_add,coeff_zero,zero_add,add_zero]<;>
  first | exact uvd _ n | rw[uvd,uvd,add_zero]
private lemma fuo {D:kA}
  (i:I) (a:D.k i=3) (j:ℕ) (b:j=0\/j=2\/j=4):
  (X-C (BinaryIRSProfile.domain i))^(6-j)∣(taylor (C (D.y i)) D.f0).coeff j:=by
 apply uum
 intro n d
 rw[u1D]
 by_cases c:n+j<5
 ·exact(D.unm i).1 n j (by rw[a];exact c)
 ·have e:n=2*(n/2)+1:=by omega
  rw[e]
  exact hNp D _ _ j (n/2)
lemma u7s {D:kA} (i:I) (j:ℕ)
  (a:j=0\/j=2\/j=4):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-j)∣(taylor (C (D.y i)) D.f0).coeff j:=by
 apply uum
 intro n c
 rw[u1D]
 by_cases b:n+j<2*D.k i-1
 ·exact(D.unm i).1 n j b
 ·have e:n=2*(n/2)+1:=by rcases a with rfl|rfl|rfl<;>omega
  rw[e]
  exact hNp D _ _ j (n/2)
private lemma hSQ {R:Type*} [CommRing R] (P:R[X])
  (b y z:R) (j:ℕ) (c:z∣b-y) (h:z∣(taylor y P).coeff j):
  z∣(taylor b P).coeff j:=by
 rw[taylor_coeff] at h ⊢
 let H:=hasseDeriv j P
 change z∣H.eval y at h
 have d:=_root_.map_dvd (evalRingHom b) (X_sub_C_dvd_sub_C_eval (p:=H) (a:=y))
 have e:b-y∣H.eval b-H.eval y:=by
  simpa only[map_sub,coe_evalRingHom,eval_X,eval_C] using d
 have f:=dvd_add (c.trans e) h
 simpa only[sub_add_cancel] using f
lemma l4B {D:kA} (i:I) (j:ℕ)
  (d:j=0\/j=2\/j=4) (c:D.k i<=4) (a:K[X])
  (b:(X-C (BinaryIRSProfile.domain i))^8∣a-C (D.y i)):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-j)∣(taylor a D.f0).coeff j:=by
 exact hSQ D.f0 a (C (D.y i)) _ j
  ((pow_dvd_pow _ (by omega)).trans b) (u7s i j d)
lemma l8h {D:kA} (i:I) (a:D.k i=3):
  let x:=BinaryIRSProfile.domain i
  let y:=D.y i
  (X-C x)^5∣D.f1.eval (C y) /\
  (X-C x)^6∣D.f0.eval (C y) /\
  (X-C x)^4∣(taylor (C y) D.f0).coeff 2 /\
  (X-C x)^2∣(taylor (C y) D.f0).coeff 4:=by
 dsimp only
 have b (f:BiPoly K):(taylor (C (D.y i)) f).coeff 0=f.eval (C (D.y i)):=by
  rw[coeff_zero_eq_eval_zero,taylor_eval,zero_add]
 refine⟨?_,?_,?_,?_⟩
 ·rw[<-b]
  apply uum
  intro n c
  rw[u1D]
  exact(D.unm i).2 n 0 (by rw[a];simpa using c)
 ·rw[<-b]
  exact fuo i a 0 (Or.inl rfl)
 ·exact fuo i a 2 (Or.inr (Or.inl rfl))
 ·exact fuo i a 4 (Or.inr (Or.inr rfl))
lemma ul2 {D:kA} (i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-3)∣D.gj 1:=by
 let y:=D.y i
 have d:(X+C (C y):BiPoly K)^2=X^2+C ((C y)^2):=by
  rw[add_pow_char _ _ 2,map_pow]
 have b:(X+C (C y):BiPoly K)^4=X^4+C ((C y)^4):=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,d,add_pow_char _ _ 2,<- pow_mul,<- map_pow,
   <- pow_mul]
 have c:(taylor (C y) D.f1).coeff 2=D.gj 1:=by
  have a (n:ℕ):(((C (C y):BiPoly K)^n).coeff 2)=0:=by
   rw[<- map_pow (C:K[X] →+* BiPoly K),coeff_C]
   rfl
  rw[taylor_apply,D.umE,Fin.sum_univ_three]
  simp only[add_comp,mul_comp,pow_comp,C_comp,X_comp,Fin.val_zero,Fin.val_one,Fin.val_two]
  norm_num[d,b,mul_add,coeff_add,coeff_C_mul_X_pow]
  rw[a,a,mul_zero,mul_zero,add_zero,add_zero]
 rw[<- c]
 apply uum
 intro n e
 rw[u1D]
 exact(D.unm i).2 n 2 (by omega)
lemma hOg {D:kA} (i:I) (a:D.k i=3):
  (X-C (BinaryIRSProfile.domain i))^3∣D.gj 1:=by
 have h:=ul2 (D:=D) i
 rw[a] at h
 exact h
lemma djb {D:kA} (i:I)
  (c:D.k i<=4) (a:K[X])
  (b:(X-C (BinaryIRSProfile.domain i))^8∣a-C (D.y i)):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.f1.eval a:=by
 rw[<- taylor_coeff_zero]
 apply hSQ D.f1 a (C (D.y i)) _ 0 ((pow_dvd_pow _ (by omega)).trans b)
 apply uum
 intro n d
 rw[u1D]
 exact(D.unm i).2 n 0 (by omega)
private lemma u5W (D:kA) (y:K):
  (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y /\
  (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y:=by
 have a (j:ℕ):(taylor (C y) D.f0).coeff j=(tU 0 y D.f0).coeff j:=by
  have e:=u1D D.f0 0 y j
  simpa only[map_zero,zero_add,comp_X] using e
 rw[a 2,a 4,D.uwD,Fin.sum_univ_three]
 constructor<;>
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]<;>
  norm_num[ulj,kA.ahV,kA.Bsh,add_comp,mul_comp,C_comp]<;>ring
lemma u0q {D:kA} (S:pX D)
  (i:I) (e:D.k i<=4) (a:K[X]) (g:a.derivative=0)
  (c:(X-C (BinaryIRSProfile.domain i))^8∣a-C (D.y i)):
  let z:=X-C (BinaryIRSProfile.domain i)
  let δ:=S.p.comp (X^2)
  let U:=S.R+δ*a
  (z^(2*D.k i)*δ∣((D.f1.eval a)*U).derivative) /\
  (z^(2*D.k i-2)*δ∣(D.gj 1*U).derivative) /\
  (z^(2*D.k i-4)*δ∣(D.gj 2*U).derivative):=by
 dsimp only
 let z:=X-C (BinaryIRSProfile.domain i)
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*a
 have b (j:Fin 3):(D.gj j*U).derivative =
   δ*((D.Pj j).comp (X^2)+(D.gj j).derivative*a):=by
  unfold U
  rw[mul_add,derivative_add,uk2 S j]
  simp only[derivative_mul,show δ.derivative=0 from uif _,g,
   zero_mul,mul_zero,add_zero]
  ring
 have l:((D.f1.eval a)*U).derivative=δ*(D.f0.eval a):=by
  rw[D.umE,D.uwq,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,eval_add,eval_mul,eval_C,eval_pow,
   eval_X,<- ulj]
  norm_num only[Nat.reduceMul,Nat.reduceAdd,pow_zero,pow_one,mul_one]
  have q:(D.gj 0+D.gj 1*a^2+D.gj 2*a^4)*U =
    D.gj 0*U+(D.gj 1*U)*a^2+(D.gj 2*U)*a^4:=by ring
  rw[q,derivative_add,derivative_add,derivative_mul (f:=D.gj 1*U),
   derivative_mul (f:=D.gj 2*U),b 0,b 1,b 2]
  simp only[RA,ufG,mul_zero,add_zero]
  ring
 have m:=l4B i 0 (Or.inl rfl) e a c
 rw[taylor_coeff_zero,Nat.sub_zero] at m
 obtain⟨h1,h2⟩:=u5W D (D.y i)
 have o (j:Fin 3) (n:ℕ) (nle:n<=8)
   (h:z^n∣(D.Pj j).comp (X^2)+(D.gj j).derivative*C (D.y i)):
   z^n∣(D.Pj j).comp (X^2)+(D.gj j).derivative*a:=by
  have d:z^n∣(D.gj j).derivative*(a-C (D.y i)):=
   dvd_mul_of_dvd_right ((pow_dvd_pow z nle).trans c) _
  convert dvd_add h d using 1<;>ring
 refine⟨?_, ?_, ?_⟩
 ·rw[l,mul_comm (z^(2*D.k i)) δ]
  exact mul_dvd_mul_left _ m
 ·rw[b 1,mul_comm (z^(2*D.k i-2)) δ]
  apply mul_dvd_mul_left δ
  apply o 1 _ (by omega)
  rw[<- h1]
  exact u7s i 2 (Or.inr (Or.inl rfl))
 ·rw[b 2,mul_comm (z^(2*D.k i-4)) δ]
  apply mul_dvd_mul_left δ
  apply o 2 _ (by omega)
  rw[<- h2]
  exact u7s i 4 (Or.inr (Or.inr rfl))
section Chart
variable {F:Type*} [Field F] [CharP F 2]
end Chart
section OriginalChart
variable {F:Type*} [Field F] [CharP F 2]
end OriginalChart
end ProximityPrize.SubmissionBinaryLower.ujA
namespace ProximityPrize.SubmissionBinaryLower.uee
open Polynomial VE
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
open ubl lY Hv
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
end
section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5700
section Field
variable {K:Type*} [Field K] [CharP K 2]
lemma hIw (T:K[X]):(hasseDeriv 2 T).derivative=hasseDeriv 3 T:=by
 have e:=LinearMap.congr_fun (hasseDeriv_comp (R:=K) 1 2) T
 simp only[LinearMap.comp_apply,LinearMap.smul_apply,hasseDeriv_one] at e
 change (hasseDeriv 2 T).derivative=_
 have a:(3:K[X])=1:=by
  have b:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  linear_combination b
 change _=3 • _ at e
 have h:((3:ℕ):K[X])=1:=by exact_mod_cast a
 simpa only[nsmul_eq_mul,h,one_mul] using e
end Field
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl lY Hv
local notation "K" => BinaryIRSProfile.Field
local notation "E" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
