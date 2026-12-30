import ProximityPrize.SubmissionBinaryLower.Round71
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
section _Merged_ShortOct72
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 720000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => algebraMap K L
private lemma uAHC {a:K[X]}(b:a≠0) : planeMap a≠0 :=
 (_root_.map_ne_zero_iff planeMap (IsFractionRing.injective K[X] E)).mpr b
private lemma uDFz {F:Type*} [Field F] [CharP F 2] {u v a b c:F}(e:a≠0)(f:b≠0)(h:u*b^128=a^4*v+c^128) :
 v / b^128=(u+(c/b)^128)/a^4:=by
 have d:=pow_ne_zero 128 f
 rw[div_pow,div_eq_div_iff d (pow_ne_zero 4 e),add_mul,div_mul_cancel₀ _ d,h,
    add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
lemma uDL2 (J e:K[X])(v:e≠0)(aa:A.secondG B=J^(2^5))(m:B.den=e^(2^5)) :
 let l:=ext (A.terminalY B)
 let G:=ext (planeMap J)/ext (planeMap e)
 (∃ P T:EL,P≠0 /\ (∀x,0<=ord x P) /\ spatialDegree P<64 /\
     l/rationalDerivative l=P+(T^8)^8) /\
 (∃ L₀:EL,G+L₀^8≠0 -> 128*spatialDegree (G+L₀^8) <= max 1023 (spatialDegree l)):=by
 intro l G
 let f:=ext (planeMap J)
 let d:=ext (planeMap e)
 let i:=ext (planeMap (C A.gamma))
 let g:=ext (A.terminalY B)
 have an:=extN5 (C_ne_zero.mpr A.gamma_ne)
 have ee:=extN5 v
 have dy:rationalDerivative g=d^128:=by
  dsimp only[g,d]
  rw[z5dy67,m,map_pow,map_pow,<-pow_mul]
  rfl
 have r:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
 rw[aa,m,<-pow_mul e,<-pow_mul J,show (2:ℕ)^5*4=128 from rfl] at r
 have h:=congrArg (fun p:K[X]=>ext (planeMap p)) r
 simp only[map_mul,map_pow,map_add] at h
 have w:g/rationalDerivative g=(ext (planeMap Ndom)+(f/d)^128)/i^4:=by
  rw[dy]
  apply uDFz (a:=i) (b:=d) (c:=f) an ee
  dsimp only[g,NativeAlphaData.terminalY,f,i,d]
  rw[m]
  exact h
 constructor
 ·
  obtain ⟨low,high,pos,deg,_,rep⟩:=usP (5+1) (by omega)
  have k:low≠0:=by intro q;rw[q,natDegree_zero] at pos;omega
  obtain ⟨t,ht⟩:=IsAlgClosed.exists_pow_nat_eq ((jK A.gamma)^4) (n:=2^(5+1)) (by positivity)
  let c:=algebraMap L[X] EL (C t)
  have hc:c^(2^(5+1))=i^4:=by
   change (algebraMap L[X] EL (C t))^_=(ext (algebraMap K[X] E (C A.gamma)))^4
   rw[extend_algebraMap,Polynomial.map_C,<-map_pow,<-map_pow,ht,map_pow,map_pow]
  let V:=(ext (planeMap high)+(f/d)^(2^(6-5)))/c
  refine ⟨ext (planeMap low)/i^4,V,div_ne_zero (extN5 k) (pow_ne_zero 4 an),?_,?_,?_⟩
  .intro x
   rw[ord_div x (extN5 k) (pow_ne_zero 4 an),ord_pow x an,uiZ,ucj]
   simp
  .rw[ufz (extN5 k) (pow_ne_zero 4 an),udA an,
      uec jK _ (uAHC k),uec jK _ (uAHC (C_ne_zero.mpr A.gamma_ne))]
   simp only[planeMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,mul_zero,sub_zero]
   norm_num at deg
   exact_mod_cast deg
  .rw[w,rep,map_add,map_add,map_pow,map_pow,<-pow_mul V,show 8*8=(2:ℕ)^(5+1) from rfl]
   dsimp only[V]
   rw[div_pow _ c,hc,Z5.cancel_pow,<-pow_mul (f/d),show (2:ℕ)^(6-5)*2^(5+1)=128 by decide,
       <-add_div,add_assoc]
 obtain ⟨low,high,pos,deg,_,rep⟩:=usP 10 (by decide)
 have k:low≠0:=by intro q;rw[q,natDegree_zero] at pos;omega
 let j:=ext (planeMap high)
 let lo:=ext (planeMap low)
 refine ⟨j,?_⟩
 intro o
 change f/d+j^8≠0 at o
 have yn:g≠0:=(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.ulL B)
 have s:rationalDerivative g≠0:=by rw[dy];exact pow_ne_zero 128 ee
 have y:(f/d+j^8)^128=lo+i^4*(g/rationalDerivative g):=by
  rw[w,mul_div_cancel₀ _ (pow_ne_zero _ an),rep,map_add,map_pow,map_add,map_pow]
  change (f/d+j^8)^(2^7)=lo+(lo+j^1024+(f/d)^128)
  rw[Z5.cancel_pow,<-pow_mul,<-add_assoc,<-add_assoc,CharTwo.add_self_eq_zero,zero_add,add_comm]
  rfl
 have ht:=pow_ne_zero 128 o
 rw[y] at ht
 have z:=ukm ht
 rw[<-y,udA o,uc8 (pow_ne_zero _ an) (div_ne_zero yn s),
    udA an,ufz yn s,dy,udA ee] at z
 have ge:0<=spatialDegree d:=by
  dsimp only[d]
  rw[uec jK _ (uAHC v),spatialDegree_algebraMap]
  exact Int.natCast_nonneg _
 have ga:spatialDegree i=0:=by
  dsimp only[i]
  rw[uec jK _ (uAHC (C_ne_zero.mpr A.gamma_ne)),spatialDegree_algebraMap,natDegree_C]
  rfl
 have gl:spatialDegree lo<1024:=by
  dsimp only[lo]
  rw[uec jK _ (uAHC k),spatialDegree_algebraMap]
  norm_num at deg
  exact_mod_cast deg
 change 128*spatialDegree (f/d+j^8)<=max 1023 (spatialDegree g)
 norm_num at z
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60
end _Merged_ShortOct72
section ProofsAffineRatio72
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial ubQ
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
variable {Y₀ M U f C₀:FractionRing (Polynomial F)}
lemma uBTJ {l:ℕ}(s:Split Y₀)(d:M≠0)(c:∂ M≠0)(f:l<4)(i:M/∂ M+Y₀/∂ Y₀=U^(2^l))(a:∂ U≠0) :
 spatialDegree ((∂ U)^(2^l)/(M/∂ M)) <= 0:=by
 obtain ⟨P,W,pn,_,hd,wn,dw,e⟩:=shifted s _ f i a;have h:=div_ne_zero d c;have k:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have deg:=ukm k;rw[e,udA wn,Nat.cast_pow,Nat.cast_ofNat] at deg;have g:∂ W≠0:=by rw[dw];exact a
 have b:=ujh W g;rw[dw] at b;have j:=uAk0 d c
 rw[ufz (pow_ne_zero _ a) h,udA a,
   Nat.cast_pow,Nat.cast_ofNat]
 clear*-f hd deg b j
 interval_cases l <;> norm_num at * <;> omega
end ProximityPrize.SubmissionBinaryLower.T60.Z5
end ProofsAffineRatio72
section ProofsOctBounds72
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.T60.Oct72
open Polynomial ubQ
open scoped Classical Matrix
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
variable {M P Q W Y₀ U f:FractionRing F[X]}
lemma uBGM (x:F)(g:M≠0)(b:P≠0)(c:Q≠0)(a:W≠0)(p0:0<=ord x P)(i:∂ M=W^8)(e:Q^8=M+W^8*P) :
    ord x M%8<=1 /\ ord x M/8<=ord x Q /\ ord x M/8<=ord x W:=by
  have j:∂ M≠0:=by rw[i];exact pow_ne_zero _ a
  have o:=ugV x g j;rw[i,ord_pow x a] at o;have k:M+W^8*P≠0:=e ▸ pow_ne_zero _ c;have d:=ulG x g (mul_ne_zero (pow_ne_zero 8 a) b) k;rw[<-e,ord_pow x c,ord_mul x (pow_ne_zero 8 a) b,ord_pow x a] at d;norm_num at o d
  have upper: min (8*ord x Q) (8*ord x W+ord x P) <= ord x M:=by
    have f:Q^8+W^8*P=M:=by rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have h:=ulG x (pow_ne_zero 8 c) (mul_ne_zero (pow_ne_zero 8 a) b)
      (show Q^8+W^8*P≠0 by rwa[f])
    rw[ord_pow x c,ord_mul x (pow_ne_zero 8 a) b,ord_pow x a,f] at h;norm_num at h;omega
  clear*-o d upper p0;omega
lemma uCAY (i:M≠0)(g:P≠0)(c:Q≠0)(a:W≠0)(j:spatialDegree P<64)(e:∂ M=W^8)(d:Q^8=M+W^8*P) :
    8*spatialDegree Q<=spatialDegree M+63 /\ 8*spatialDegree W<=spatialDegree M:=by
  have f:∂ M≠0:=by rw[e];exact pow_ne_zero _ a
  have o:=ujh _ f;rw[e,udA a] at o;have h:M+W^8*P≠0:=by rw[<-d];exact pow_ne_zero _ c
  have b:=ukm h
  rw[<-d,udA c,uc8 (pow_ne_zero 8 a) g,
    udA a] at b
  norm_num at o b;omega
structure SupplyOct72 (Y₀ f Q W T V:E) : Prop where
  deg : 8*spatialDegree (Q+T^8*W)<=spatialDegree (Y₀*f)+63 /\ 8*spatialDegree W<=spatialDegree (Y₀*f)
  site : ∀ x:F,let m:=ord x (Y₀*f)
    m%8<=1 /\ m/8<=ord x (Q+T^8*W) /\ m/8<=ord x W
  near : ∀ x:F,Z5.Near Y₀ f x -> let n:=ord x Y₀+ord x (f+1)
    n%8<=1 /\ n/8<=ord x Q /\ n/8<=ord x (W+V^8)
lemma uDhE {T V:E}(s:Z5.Split Y₀)(e:∂ f≠0)(c:∂ (Y₀*f)=W^8)(i:∂ W≠0)(ut:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^8)(g:∂ U≠0)(m:P≠0)(y:∀ x:F,0<=ord x P)(w:spatialDegree P<64)(z:Y₀/∂ Y₀=P+(T^8)^8)(p:∂ Y₀=(V^8)^8) :
    SupplyOct72 Y₀ f (U*W) W T V:=by
  have b:=Z5.nz i;have w8:=pow_ne_zero 8 b;have un:=Z5.nz g;have l:=mul_ne_zero s.nz (Z5.nz e)
  have j:(U*W)^8=Y₀*f+W^8*(Y₀/∂ Y₀):=by
    rw[mul_pow,<-ut,c,add_mul,div_mul_cancel₀ _ w8,mul_comm (Y₀/∂ Y₀)]
  have o (a:E):∂ (a^8)=0:=by rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
  have n:U*W+T^8*W≠0:=by
    rw[<-add_mul];exact mul_ne_zero (Z5.nz (by rw[Z5.ds_shift (o T)];exact g)) b
  have d:(U*W+T^8*W)^8=Y₀*f+W^8*P:=by
    rw[show (8:ℕ)=2^3 from rfl,Z5.cancel_pow];change (U*W)^8+(T^8*W)^8=_
    rw[j,z,mul_add,mul_pow (T^8),mul_comm ((T^8)^8),add_assoc,add_assoc,
      CharTwo.add_self_eq_zero,add_zero]
    rfl
  refine ⟨uCAY l m n b w c d,fun x=>uBGM x l m n b (y x) c d,?_⟩
  intro x near;obtain ⟨en,_,ny,_,_⟩:=near;have wv:W+V^8≠0:=Z5.nz (by rw[Z5.ds_shift (o V)];exact i)
  have q:=div_ne_zero s.nz s.dy;have p0:0<=ord x (Y₀/∂ Y₀):=by rw[ord_div x s.nz s.dy,ny,sub_zero];exact en
  have k:f+1≠0:=Z5.nz (by rw[Z5.ds_shift Z5.derivative_one];exact e)
  have t:∂ (Y₀*(f+1))=(W+V^8)^8:=by
    rw[mul_add,mul_one,ufR,c,p];exact (Z5.cancel_pow W (V^8) 3).symm
  have r:(U*W)^8=Y₀*(f+1)+(W+V^8)^8*(Y₀/∂ Y₀):=by
    have v:(W+V^8)^8=W^8+∂ Y₀:=by rw[p];exact Z5.cancel_pow W (V^8) 3
    rw[v,add_mul,mul_div_cancel₀ _ s.dy,mul_add Y₀ f,mul_one,j];rw[add_assoc (Y₀*f),add_comm _ Y₀,<-add_assoc Y₀,CharTwo.add_self_eq_zero,zero_add]
  have h:=uBGM x (mul_ne_zero s.nz k) q (mul_ne_zero un b) wv p0 t r;rw[ord_mul x s.nz k] at h;exact h
end ProximityPrize.SubmissionBinaryLower.T60.Oct72
end
end ProofsOctBounds72
