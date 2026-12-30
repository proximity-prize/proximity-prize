import ProximityPrize.SubmissionBinaryLower.Round71
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 720000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
local notation "jK" => algebraMap K L
private lemma K2 {a:K[X]} (ha:a≠0):KT a≠0:=
 (_root_.map_ne_zero_iff KT (IsFractionRing.injective K[X] E)).mpr ha
private lemma K3 {F:Type*} [Field F] [CharP F 2] {u v a b c:F}
 (an:a≠0) (bn:b≠0) (h:u*b^128=a^4*v+c^128):
 v/b^128=(u+(c/b)^128)/a^4:=by
 have nb:=pow_ne_zero 128 bn
 rw[div_pow,div_eq_div_iff nb (pow_ne_zero 4 an),add_mul,div_mul_cancel₀ _ nb,h,
    add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
theorem M8d (J e:K[X]) (en:e≠0) (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5)):
 let Ws:=ext (A.AHp B)
 let G:=ext (KT J)/ext (KT e)
 (∃ P T:EL,P≠0/\ (∀x,0<=ord x P)/\ Mb P<64/\
     Ws/Ou Ws=P+(T^8)^8)/\
 (∃ L₀:EL,G+L₀^8≠0 ->128*Mb (G+L₀^8)<=max 1023 (Mb Ws)):=by
 intro Ws G
 let BPm:=ext (KT J)
 let AeD:=ext (KT e)
 let XY:=ext (KT (C A.gamma))
 let y₀:=ext (A.AHp B)
 have an:=At2 (C_ne_zero.mpr A.AoP)
 have ee:=At2 en
 have dy:Ou y₀=AeD^128:=by
  dsimp only[y₀,AeD]
  rw[EYt,Zm,map_pow,map_pow,<-pow_mul]
  rfl
 have loc:LY*B.den^4=(C A.gamma)^4*ACN (C A.eta) B.num B.den+(A.WT B)^4:=B.A1h
 rw[lB,Zm,<-pow_mul e,<-pow_mul J,show (2:ℕ)^5*4=128 from rfl] at loc
 have h:=congrArg (fun p:K[X]=>ext (KT p)) loc
 simp only[map_mul,map_pow,map_add] at h
 have eq:y₀/Ou y₀=(ext (KT LY)+(BPm/AeD)^128)/XY^4:=by
  rw[dy]
  apply K3 (a:=XY) (b:=AeD) (c:=BPm) an ee
  dsimp only[y₀,Ym.AHp,BPm,XY,AeD]
  rw[Zm]
  exact h
 constructor
 ·
  obtain ⟨low,high,pos,deg,_,rep⟩:=usP (5+1) (by omega)
  have ln:low≠0:=by intro hz;rw[hz,natDegree_zero] at pos;omega
  obtain ⟨t,ht⟩:=IsAlgClosed.exists_pow_nat_eq ((jK A.gamma)^4) (n:=2^(5+1)) (by positivity)
  let c:=algebraMap L[X] EL (C t)
  have hc:c^(2^(5+1))=XY^4:=by
   change (algebraMap L[X] EL (C t))^_=(ext (algebraMap K[X] E (C A.gamma)))^4
   rw[BJl,Polynomial.map_C,<-map_pow,<-map_pow,ht,map_pow,map_pow]
  let V:=(ext (KT high)+(BPm/AeD)^(2^(6-5)))/c
  refine ⟨ext (KT low)/XY^4,V,div_ne_zero (At2 ln) (pow_ne_zero 4 an),?_,?_,?_⟩
  .intro x
   rw[AOi x (At2 ln) (pow_ne_zero 4 an),Vj x an,uiZ,ucj]
   simp
  .rw[ufz (At2 ln) (pow_ne_zero 4 an),udA an,
      uec jK _ (K2 ln),uec jK _ (K2 (C_ne_zero.mpr A.AoP))]
   simp only[KT,AAJ,natDegree_C,Nat.cast_zero,mul_zero,sub_zero]
   norm_num at deg
   exact_mod_cast deg
  .rw[eq,rep,map_add,map_add,map_pow,map_pow,<-pow_mul V,show 8*8=(2:ℕ)^(5+1) from rfl]
   dsimp only[V]
   rw[div_pow _ c,hc,Z5.DZU,<-pow_mul (BPm/AeD),show (2:ℕ)^(6-5)*2^(5+1)=128 by decide,
       <-add_div,add_assoc]
 obtain ⟨low,high,pos,deg,_,rep⟩:=usP 10 (by decide)
 have ln:low≠0:=by intro hz;rw[hz,natDegree_zero] at pos;omega
 let hd:=ext (KT high)
 let lo:=ext (KT low)
 refine ⟨hd,?_⟩
 intro hn
 change BPm/AeD+hd^8≠0 at hn
 have yn:y₀≠0:=(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.ulL B)
 have df:Ou y₀≠0:=by rw[dy];exact pow_ne_zero 128 ee
 have hh:(BPm/AeD+hd^8)^128=lo+XY^4*(y₀/Ou y₀):=by
  rw[eq,mul_div_cancel₀ _ (pow_ne_zero _ an),rep,map_add,map_pow,map_add,map_pow]
  change (BPm/AeD+hd^8)^(2^7)=lo+(lo+hd^1024+(BPm/AeD)^128)
  rw[Z5.DZU,<-pow_mul,<-add_assoc,<-add_assoc,CharTwo.add_self_eq_zero,zero_add,add_comm]
  rfl
 have ht:=pow_ne_zero 128 hn
 rw[hh] at ht
 have hx:=ukm ht
 rw[<-hh,udA hn,uc8 (pow_ne_zero _ an) (div_ne_zero yn df),
    udA an,ufz yn df,dy,udA ee] at hx
 have ge:0<=Mb AeD:=by
  dsimp only[AeD]
  rw[uec jK _ (K2 en),AAJ]
  exact Int.natCast_nonneg _
 have ga:Mb XY=0:=by
  dsimp only[XY]
  rw[uec jK _ (K2 (C_ne_zero.mpr A.AoP)),AAJ,natDegree_C]
  rfl
 have gl:Mb lo<1024:=by
  dsimp only[lo]
  rw[uec jK _ (K2 ln),AAJ]
  norm_num at deg
  exact_mod_cast deg
 change 128*Mb (BPm/AeD+hd^8)<=max 1023 (Mb y₀)
 norm_num at hx
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60
