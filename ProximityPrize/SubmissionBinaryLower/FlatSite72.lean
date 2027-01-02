import ProximityPrize.SubmissionBinaryLower.FlatBill72
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 5500
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
open jZ ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
set_option maxHeartbeats 3600000 in
lemma hKj(data:A.OR B r)(m:aeF A r)
  (J e:K[X])(s:J≠0)(en:e≠0)
  (d:A.tA B=J^(2^5))(b:B.den=e^(2^5))
  (o:(J*e).derivative≠0)
  (f:EL)(C:rationalDerivative f≠0)(M:rho data=f^(2^0))
  (h3:Z5.bHp (ext (A.Rq B)) f):
  let y:=ext (A.Rq B)
  let c:=ext (ji (A.tA B))
  let den:=ext (ji B.den)
  ∃ δ:EL,128*jO δ<=2229*(1024+jO y+8*jO den) /\
   ∀ x:L,let g:=ord x c
          let z:=ord x den
          let a:=ord x y
          let u:=ord x f
          let n:=ord x (f+1)
          let l:=ord x (rationalDerivative f/f)
          let j:=(g-z)/32
          let w:=2229*(j-j%2+2*(z/32))
          (a+u)%8<=1 /\
          (u=0->0<n->0<g->n-n%2<=l/\(l+a<=0\/8∣l+2*a)) /\
          w-200*((a+u)%8)<=ord x δ /\
          (u=0->0<n->0<g->(n+a)%8<=1 /\
            w+800*((n+a)/8-((n+a)/8)%2)-200*a<=ord x δ):=by
 intro y c den
 obtain⟨δ,top,site,KI⟩:=lOB data m J e s en d b o f C M h3
 have U:=cpH J e en d b
 refine⟨δ,?_,?_⟩
 ·have O:jO den=32*jO (ext (ji e)):=by
    dsimp only[den]
    rw[b,map_pow,map_pow,El (agf en)]
    norm_num
  rw[O]
  change 128*jO δ<=2229*(1024+jO y+256*jO (ext (ji e))) at top
  clear*-top;omega
 intro x
 let G:=ext (ji J)/ext (ji e)
 have D:ord x G=(ord x c-ord x den)/32:=by
   dsimp only[G,den,c]
   rw[Xq x (agf s) (agf en),d,b,map_pow,map_pow,map_pow,map_pow,
       tI x (agf s),tI x (agf en)]
   norm_num;omega
 have H:ord x (ext (ji e))=ord x den/32:=by
   dsimp only[den]
   rw[b,map_pow,map_pow,tI x (agf en)]
   norm_num<;>omega
 have R:ord x (y*f)=ord x y+ord x f:=sC x U.nz (Z5.nz C)
 have st:=site x
 dsimp only at st ⊢
 rw[R,D,H] at st
 have N (q:ord x f=0)(v:0<ord x (f+1))(p:0<ord x c):=
  have t:=aWT data m 5 0 (by decide) (.inr (by decide)) J e s en d b f C M x
  have I:ord x den=0:=by
   rcases t.cases with h|h
   ·exact False.elim ((ne_of_gt p) h.1)
   exact h.2.1
  have T:Z5.aqf y f x:=by
   refine⟨t.st.en,t.st.eu,?_,q,v⟩
   have S:B.den≠0:=by rw[b];exact pow_ne_zero _ en
   dsimp only[y]
   rw[aZU,tI x (agf S),I,mul_zero]
  have Q:0<ord x G:=by
   have P:32∣ord x c:=by
    dsimp only[c];rw[d,map_pow,map_pow,tI x (agf s)]
    norm_num
   clear*-P I D p;omega
  KI x T Q
 refine⟨st.1,fun q v p=>⟨Z5.bdY C x q,(N q v p).2.1⟩,st.2,?_⟩
 intro q v p
 have k:=N q v p
 dsimp only at k
 rw[D,H,add_comm (ord x y) (ord x (f+1))] at k
 exact⟨k.1,k.2.2⟩
set_option maxHeartbeats 3600000 in
lemma gb9(data:A.OR B r)(m:aeF A r)
  (J e:K[X])(s:J≠0)(en:e≠0)
  (d:A.tA B=J^(2^5))(b:B.den=e^(2^5))
  (o:(J*e).derivative≠0)
  (f:EL)(w:rationalDerivative f≠0)(D:rho data=f^(2^0))
  (h3:Z5.bHp (ext (A.Rq B)) f):
  let y:=ext (A.Rq B)
  let c:=ext (ji (A.tA B))
  let den:=ext (ji B.den)
  ∃ δ₁ δ₂:EL,128*jO δ₁<=1024+jO y+8*jO den/\jO δ₂<=0 /\
   ∀ x:L,let g:=ord x c
          let z:=ord x den
          let a:=ord x y
          let u:=ord x f
          let n:=ord x (f+1)
          let l:=ord x (rationalDerivative f/f)
          let j:=(g-z)/32
          (a+u)%8<=1 /\
          (u=0->0<n->0<g->n-n%2<=l/\(l+a<=0\/8∣l+2*a)) /\
          j-j%2+2*(z/32)<=ord x δ₁ /\
          -2*((a+u)%8)<=ord x δ₂ /\
          (u=0->0<n->0<g->(n+a)%8<=1 /\
            8*((n+a)/8-((n+a)/8)%2)-2*a<=ord x δ₂):=by
 intro y c den
 obtain⟨δ₁,δ₂,top,top2,site,KI⟩:=iZ5 data m J e s en d b o f w D h3
 have T:=cpH J e en d b
 refine⟨δ₁,δ₂,?_,top2,?_⟩
 ·have M:jO den=32*jO (ext (ji e)):=by
    dsimp only[den]
    rw[b,map_pow,map_pow,El (agf en)]
    norm_num
  rw[M]
  change 128*jO δ₁<=1024+jO y+256*jO (ext (ji e)) at top
  clear*-top;omega
 intro x
 let G:=ext (ji J)/ext (ji e)
 have H:ord x G=(ord x c-ord x den)/32:=by
   dsimp only[G,den,c]
   rw[Xq x (agf s) (agf en),d,b,map_pow,map_pow,map_pow,map_pow,
       tI x (agf s),tI x (agf en)]
   norm_num;omega
 have N:ord x (ext (ji e))=ord x den/32:=by
   dsimp only[den]
   rw[b,map_pow,map_pow,tI x (agf en)]
   norm_num<;>omega
 have Q:ord x (y*f)=ord x y+ord x f:=sC x T.nz (Z5.nz w)
 have st:=site x
 dsimp only at st ⊢
 rw[Q,H,N] at st
 have I (q:ord x f=0)(v:0<ord x (f+1))(p:0<ord x c):=
  have t:=aWT data m 5 0 (by decide) (.inr (by decide)) J e s en d b f w D x
  have C:ord x den=0:=by
   rcases t.cases with h|h
   ·exact False.elim ((ne_of_gt p) h.1)
   exact h.2.1
  have S:Z5.aqf y f x:=by
   refine⟨t.st.en,t.st.eu,?_,q,v⟩
   have R:B.den≠0:=by rw[b];exact pow_ne_zero _ en
   dsimp only[y]
   rw[aZU,tI x (agf R),C,mul_zero]
  have P:0<ord x G:=by
   have O:32∣ord x c:=by
    dsimp only[c];rw[d,map_pow,map_pow,tI x (agf s)]
    norm_num
   clear*-O C H p;omega
  KI x S P
 refine⟨st.1,fun q v p=>⟨Z5.bdY w x q,(I q v p).2.1⟩,st.2.1,st.2.2,?_⟩
 intro q v p
 have k:=I q v p
 dsimp only at k
 rw[add_comm (ord x y) (ord x (f+1))] at k
 exact⟨k.1,k.2.2⟩
