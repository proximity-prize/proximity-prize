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
private lemma uAHC {a:K[X]} (ha:a≠0) : planeMap a≠0 :=
 (_root_.map_ne_zero_iff planeMap (IsFractionRing.injective K[X] E)).mpr ha
private lemma uDFz {F:Type*} [Field F] [CharP F 2] {u v a b c:F}
 (an:a≠0) (bn:b≠0) (h:u*b^128=a^4*v+c^128) :
 v / b^128=(u+(c/b)^128)/a^4:=by
 have nb:=pow_ne_zero 128 bn
 rw[div_pow,div_eq_div_iff nb (pow_ne_zero 4 an),add_mul,div_mul_cancel₀ _ nb,h,
    add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
theorem uDL2 (J e:K[X]) (en:e≠0) (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5)) :
 let Y₀:=ext (A.terminalY B)
 let G:=ext (planeMap J)/ext (planeMap e)
 (∃ P T:EL,P≠0 /\ (∀x,0<=ord x P) /\ spatialDegree P<64 /\
     Y₀/rationalDerivative Y₀=P+(T^8)^8) /\
 (∃ L₀:EL, G+L₀^8≠0 -> 128*spatialDegree (G+L₀^8) <= max 1023 (spatialDegree Y₀)) := by
 intro Y₀ G
 let j₀:=ext (planeMap J)
 let e₀:=ext (planeMap e)
 let a₀:=ext (planeMap (C A.gamma))
 let y₀:=ext (A.terminalY B)
 have an:=extN5 (C_ne_zero.mpr A.gamma_ne)
 have ee:=extN5 en
 have dy:rationalDerivative y₀=e₀^128:=by
  dsimp only[y₀,e₀]
  rw[z5dy67,dPow,map_pow,map_pow,<-pow_mul]
  rfl
 have loc:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
 rw[gPow,dPow,<-pow_mul e,<-pow_mul J,show (2:ℕ)^5*4=128 from rfl] at loc
 have h:=congrArg (fun p:K[X]=>ext (planeMap p)) loc
 simp only[map_mul,map_pow,map_add] at h
 have eq:y₀/rationalDerivative y₀=(ext (planeMap Ndom)+(j₀/e₀)^128)/a₀^4:=by
  rw[dy]
  apply uDFz (a:=a₀) (b:=e₀) (c:=j₀) an ee
  dsimp only[y₀,NativeAlphaData.terminalY,j₀,a₀,e₀]
  rw[dPow]
  exact h
 constructor
 ·
  obtain ⟨low,high,pos,deg,_,rep⟩:=usP (5+1) (by omega)
  have ln:low≠0:=by intro hz;rw[hz,natDegree_zero] at pos;omega
  obtain ⟨t,ht⟩:=IsAlgClosed.exists_pow_nat_eq ((jK A.gamma)^4) (n:=2^(5+1)) (by positivity)
  let c:=algebraMap L[X] EL (C t)
  have hc:c^(2^(5+1))=a₀^4:=by
   change (algebraMap L[X] EL (C t))^_=(ext (algebraMap K[X] E (C A.gamma)))^4
   rw[extend_algebraMap,Polynomial.map_C,<-map_pow,<-map_pow,ht,map_pow,map_pow]
  let V:=(ext (planeMap high)+(j₀/e₀)^(2^(6-5)))/c
  refine ⟨ext (planeMap low)/a₀^4,V,div_ne_zero (extN5 ln) (pow_ne_zero 4 an),?_,?_,?_⟩
  .intro x
   rw[ord_div x (extN5 ln) (pow_ne_zero 4 an),ord_pow x an,uiZ,ucj]
   simp
  .rw[ufz (extN5 ln) (pow_ne_zero 4 an),udA an,
      uec jK _ (uAHC ln),uec jK _ (uAHC (C_ne_zero.mpr A.gamma_ne))]
   simp only[planeMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,mul_zero,sub_zero]
   norm_num at deg
   exact_mod_cast deg
  .rw[eq,rep,map_add,map_add,map_pow,map_pow,<-pow_mul V,show 8*8=(2:ℕ)^(5+1) from rfl]
   dsimp only[V]
   rw[div_pow _ c,hc,Z5.cancel_pow,<-pow_mul (j₀/e₀),show (2:ℕ)^(6-5)*2^(5+1)=128 by decide,
       <-add_div,add_assoc]
 obtain ⟨low,high,pos,deg,_,rep⟩:=usP 10 (by decide)
 have ln:low≠0:=by intro hz;rw[hz,natDegree_zero] at pos;omega
 let hd:=ext (planeMap high)
 let lo:=ext (planeMap low)
 refine ⟨hd,?_⟩
 intro hn
 change j₀/e₀+hd^8≠0 at hn
 have yn:y₀≠0:=(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.ulL B)
 have df:rationalDerivative y₀≠0:=by rw[dy];exact pow_ne_zero 128 ee
 have hh:(j₀/e₀+hd^8)^128=lo+a₀^4*(y₀/rationalDerivative y₀):=by
  rw[eq,mul_div_cancel₀ _ (pow_ne_zero _ an),rep,map_add,map_pow,map_add,map_pow]
  change (j₀/e₀+hd^8)^(2^7)=lo+(lo+hd^1024+(j₀/e₀)^128)
  rw[Z5.cancel_pow,<-pow_mul,<-add_assoc,<-add_assoc,CharTwo.add_self_eq_zero,zero_add,add_comm]
  rfl
 have ht:=pow_ne_zero 128 hn
 rw[hh] at ht
 have hx:=ukm ht
 rw[<-hh,udA hn,uc8 (pow_ne_zero _ an) (div_ne_zero yn df),
    udA an,ufz yn df,dy,udA ee] at hx
 have ge:0<=spatialDegree e₀:=by
  dsimp only[e₀]
  rw[uec jK _ (uAHC en),spatialDegree_algebraMap]
  exact Int.natCast_nonneg _
 have ga:spatialDegree a₀=0:=by
  dsimp only[a₀]
  rw[uec jK _ (uAHC (C_ne_zero.mpr A.gamma_ne)),spatialDegree_algebraMap,natDegree_C]
  rfl
 have gl:spatialDegree lo<1024:=by
  dsimp only[lo]
  rw[uec jK _ (uAHC ln),spatialDegree_algebraMap]
  norm_num at deg
  exact_mod_cast deg
 change 128*spatialDegree (j₀/e₀+hd^8)<=max 1023 (spatialDegree y₀)
 norm_num at hx
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60
