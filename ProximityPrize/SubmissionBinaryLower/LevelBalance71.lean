import ProximityPrize.SubmissionBinaryLower.PartRank71
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 7400
namespace ProximityPrize.SubmissionBinaryLower.DE.u57
open Polynomial Fq
open scoped Classical BigOperators
noncomputable section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
variable {S:Source K}{p:K[X]}
private lemma B(u:ℕ)(n:512<u)(m:u<3200)
 (l:256∣u)(p:u≠1024)(o:u≠2048):
 Function.Injective (fun z:Fin (1+1)×Fin (128+1)×Fin (0+1)×Fin (255+1)=>
   z.1.val*8192+z.2.1.val*u+z.2.2.1.val*0+z.2.2.2.val):=by
 have a (i j i' j' x x':ℕ)(li:i<=1)(lxx:x<=255)(lx:x'<=255)
     (h:i*8192+j*u+x=i'*8192+j'*u+x')(li':i'<=1):j<=j':=by
   by_contra! e
   obtain⟨v,hv⟩ := Nat.exists_eq_add_of_le e.le
   rw[hv,add_mul] at h
   have q:v<=11:=by
     by_contra! b
     have c:12*768<=v*u:=Nat.mul_le_mul b oT
     omega
   have f:1<=v:=by omega
   interval_cases v<;>omega
 rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
 simp only[Nat.mul_zero,add_zero] at eq
 have g:=a _ _ _ _ _ _ oT oT oT eq oT
 have d:=a _ _ _ _ _ _ oT oT oT eq.symm oT
 rw[le_antisymm g d] at eq
 ext<;>dsimp only<;>omega
private def A:uk4.aSI 6 2 FY:=
 ⟨[iU 16159883573197050522,iU 2523204786373641144],
  [iU 2822645208414217044,iU 15326909119535608888],by decide,by decide,by decide+kernel,by decide+kernel⟩
local notation "emb" => (algebraMap BF64 K)
local notation "Hi" => linear emb FY
local notation "Lo" => linear emb Ih
lemma l3G(f:Frame S 256 8192 Hi Lo p)(m:S.U.Separable)(y:S.U.natDegree<=2304):
 ∃ M:ℕ,Witness S M/\(2*M<=S.U.natDegree+8 \/
   (768<=S.U.natDegree/\S.e.natDegree=0/\256*M<=8768+129*S.U.natDegree)):=by
 have k:(Hi).natDegree=8192:=Kt emb FY 13 unA.1 unA.2
 have top:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 by_cases o:0<S.e.natDegree
 ·by_cases z:S.U.natDegree<512
  ·let M:=(24639+67*S.U.natDegree)/256
   have a:Pb S M:=Frame.uv6 emb A f k o 3 63 1 67 256 _
    oQ oQ oT oQ oQ (by unfold M;omega) oQ
   exact⟨M,f.witness a,Or.inl (by unfold M;omega)⟩
  by_cases x:S.U.natDegree<768
  ·let M:=(24639+70*S.U.natDegree)/256
   have a:Pb S M:=Frame.uv6 emb A f k o 3 63 2 70 256 _
    oQ oQ oT oQ oQ (by unfold M;omega) oQ
   exact⟨M,f.witness a,Or.inl (by unfold M;omega)⟩
  let M:=(24639+91*S.U.natDegree)/256
  have a:Pb S M:=Frame.uv6 emb A f k o 3 63 9 91 256 _
    oQ oQ oT oQ oQ (by unfold M;omega) oQ
  exact⟨M,f.witness a,Or.inl (by unfold M;omega)⟩
 have g:S.e.natDegree=0:=by omega
 by_cases h:S.U.natDegree=128
 ·exact⟨64,f.witness (mio f g h),Or.inl oT⟩
 by_cases r:S.U.natDegree=256
 ·exact⟨128,f.witness (mip f g r),Or.inl oT⟩
 by_cases s:S.U.natDegree=512
 ·exact⟨256,f.witness (mis f g s),Or.inl oT⟩
 have t:768<=S.U.natDegree:=by omega
 let c:=S.U.natDegree/256
 have q:max S.e.natDegree p.natDegree<=c:=by unfold c;omega
 have j:∃ M:ℕ,Witness S M/\M+64*c<S.U.natDegree:=by
  by_cases l:S.U.natDegree=2048
  ·exact⟨1112,f.witness (hCP.MS emb f g l),by unfold c;omega⟩
  by_cases b:S.U.natDegree=1024
  ·have w:=f.witness (hCQ.MS emb f g b)
   have n:=f.ujm m k w 4 171 130 256 553 oT oT oQ
    oQ oQ oT oQ
   exact⟨553,n,by unfold c;omega⟩
  have d:0+max 0 p.natDegree<=12:=by omega
  obtain⟨u,v⟩:=f.ae1 g (T:=S.U.natDegree) oT d
  have a:Pb S ((8447+128*S.U.natDegree)/246):=by
   apply FU u v (flat S) 1 128 0 255 246 _ oQ (by rw[f.len];decide)
   ·exact B _ oT oT oT b l
   ·omega
   ·decide
  exact⟨_,f.witness a,by unfold c;omega⟩
 obtain⟨M,u,room⟩:=j
 let T:=(8768+129*S.U.natDegree)/256
 have v:=f.ujm m k u c (64*c) 129 256 T q room (by unfold T c;omega)
    oQ oQ (by unfold T c;omega) oT
 exact⟨T,v,Or.inr ⟨t,g,by unfold T;omega⟩⟩
