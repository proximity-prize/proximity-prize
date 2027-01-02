import ProximityPrize.SubmissionBinaryLower.ProbePass72
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.DE.umB
open Polynomial ubl lY Fl ubQ jZ ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open Fq
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma flg(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(P:J≠0)(D:e≠0)
  (r:A.tA B=J^(2^j))(o:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (b:Finset L)(d:ℤ):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let z:ℤ:=B.den.natDegree
  let H:ℤ:=((2^j:ℕ):ℤ)
  (∀k:ℤ,(k=1024\/k=2048\/k=4096)\/k=4608∨k=2560->4*z+k<=y->
   (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
     <=8*z+(y-4*z-k))->k<=d)->min H 2048=64->Cases z y (Sw (A.tA B) U b) d ∧ (y<=4*z+4095∨4*z+4097<=y∨18688<=y∨y<=9215∨2560<=d∨3*(Sw (A.tA B) U b)+256<=y):=by
 intro U y z H m I
 have hj:j=6:=by
  have N:((2^j:ℕ):ℤ)=64:=by unfold H at I;omega
  have h:(2:ℕ)^j=2^6:=by exact_mod_cast N
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) h
 subst j
 by_cases c:19712<=y
 ·refine ⟨?_,.inr (.inr (.inl (by omega)))⟩
  exact⟨Or.inr (.inl (by omega)),Or.inr (.inl (by omega)),⟨Or.inr (.inr (.inl (by omega))),Or.inr (.inr (.inl c))⟩,Or.inr (.inr (.inl (by omega))),Or.inr (.inl (by omega)),Or.inr (.inl (by omega)),Or.inr (.inr (.inl (by omega))),Or.inr (.inr (.inl (by omega)))⟩
 have v:(linear emb Ih).natDegree=128:=Kt emb Ih 7 ujt.1 ujt.2
 have u:(linear emb FY).natDegree=8192:=Kt emb FY 13 unA.1 unA.2
 obtain⟨S,a,f,ej,_,dy,_,dz,bound⟩:=bNk A B 6 J e P D r o num b Ih FY 8192
  (by decide) v aLI
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change Frame S 256 8192 (linear emb FY) (linear emb Ih) a at f
 have w:S.e=e:=by
  have x:=A.u0d B 6 J e r o (linear emb Ih) (linear emb FY) v aLI
  change U.natDegree=max (128+4*B.den.natDegree) (256*(J+linear emb FY*e).natDegree) at x
  have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  have G:linear emb FY*(S.e-e)=J+linear emb FY*e-a:=by
   rw[<-ej,f.ej]
   linear_combination -(linear emb FY*e)*CharTwo.two_eq_zero (R:=K[X])
  by_contra W
  have M:linear emb FY≠0:=by intro n;rw[n,natDegree_zero] at u;omega
  have V:=(natDegree_sub_le (J+linear emb FY*e) a)
  rw[<-G,natDegree_mul M (sub_ne_zero.mpr W),u] at V
  unfold y at c
  omega
 apply jao emb f z y _ d (by unfold z;omega) (by unfold y;omega)
   (fun t O=>bound t (f.witness O))
 intro k F l g
 apply m k F l
 intro i
 change 256*((Ny i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
 rw[bcN,natDegree_map_eq_of_injective (algebraMap K L).injective,<-ej,<-w]
 exact g i
def cta(z y j d:ℤ):Prop:=
 4*z+4608<=y\/8448<=y\/76*j<=108543+6*y \/
 (y=4*z+2048/\2048<=d)\/(y=4*z+4096/\1024<=d)
end ProximityPrize.SubmissionBinaryLower.DE.umB
end
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
open DE.umB
def a5L(z y m d:ℚ):Prop:=
 (y<=7000\/13568<=y\/11*m<=20480+3*y \/
 (4*z+8192<=y/\4096<=d)\/(4*z+4096<=y/\y<=8448) \/
 (4*z+4096<=y/\y<=8960/\15*m<=61439+y/\1024<=d) \/
 (4*z+4096<=y/\9216<=y/\15*m<=61439+y/\1024<=d) \/
 (4*z+4096<=y/\9472<=y/\15*m<=61439+y) \/
 (4*z+4096<=y/\10240<=y/\13*m<=53247+y)) /\
 (y<=5376\/16384<=y\/(y<=9344/\10*m<=4*y+1500)\/(9472<=y/\11*m<=17770+3*y)\/(y=4*z+8192/\4096<=d)\/(y=4*z+4096/\2048<=d)\/(y=4*z+4096/\1024<=d/\4*m<=7600+y)\/(y=4*z+12288/\16*m<=69631+y)\/(y<=6912/\4*z+2048<=y)) /\
 ((y<=4*z+8191\/4*z+8193<=y\/18176<=y\/4096<=d\/256*m<=88*y+2047) /\
 (y<=4*z+8191\/4*z+8193<=y\/19712<=y\/4608<=d\/256*m<=84*y+1023)) /\
 (y<=4*z+4095\/4*z+4097<=y\/9216<=y\/2048<=d\/100*m<=37*y+1000\/(1024<=d/\37*m<=81919+3*y)) /\
 (y<=4*z+16383\/18688<=y\/4096<=d\/3*m<=y) /\
 (4*z+4096<=y\/12800<=y\/y<=6144\/5*m<=7000+y) /\
 (y<=4*z+4096\/4*z+8192<=y\/10753<=y\/100*m<=39*y) /\
 (y<=4*z+4095\/4*z+4097<=y\/16640<=y\/y<=9215\/2048<=d\/3*m<=y)
def hDN(P:ℤ)(sel:Gj.KO)(z y Δ S W:ℚ):Prop:=
 4*S+42*P<=21*(8*z+(y-4*z))+12*max 0 Δ /\
 match sel with
 | .psi=>2*W+10*P<=28*z+5*(y-4*z)+2*max 0 Δ
 | .aux=>2*W+10*P<=36*z+5*(y-4*z)
 | .skip=>2*W<=0
lemma fmA{P z y Δ d S W:ℤ}{sel:Gj.KO}
 (extra:2*P<=d)
 (g:4*S<=21*(8*z+(y-4*z-d))+12*max 0 Δ)
 (p:2*W<=sel.umu z (y-4*z-d) Δ):
 hDN P sel z y Δ S W:=by
 constructor
 ·exact_mod_cast (show 4*S+42*P<=21*(8*z+(y-4*z))+12*max 0 Δ by omega)
 ·cases sel<;>simp only[Gj.KO.umu] at p
  ·exact_mod_cast (show 2*W+10*P<=28*z+5*(y-4*z)+2*max 0 Δ by omega)
  ·exact_mod_cast (show 2*W+10*P<=36*z+5*(y-4*z) by omega)
  ·exact_mod_cast p
lemma jaG(f:ℕ->ℤ)(y z t:ℤ)(c:0<=t)(bound:4*z+t<=y)
 (cap:∀i,f i<=8*z+(y-4*z-t)):
 ∃d:ℤ,0<=d/\0<=y-4*z-d/\(∀i,f i<=8*z+(y-4*z-d)) /\
 (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d)/\t<=d:=by
 obtain⟨d,dn,Tj,ok,top⟩:=i8A f y z (by omega) (fun i=>(cap i).trans (by omega))
 refine⟨max d t,by omega,by omega,?_,fun k h a b=>(top k h a b).trans (le_max_left _ _),le_max_right _ _⟩
 intro i
 have h:=ok i
 have g:=cap i
 omega
def bZ4(P:ℤ)(z y Δ S W:ℚ):Prop:=
 (4*S<=21*(8*z)+12*max 0 Δ /\ 2*W<=28*z+2*max 0 Δ) \/
 (4*S+84*P<=21*(8*z+(y-4*z))+12*max 0 Δ /\ 2*W+20*P<=28*z+5*(y-4*z)+2*max 0 Δ)
lemma bZ4.eCh{P z y Δ d S W:ℤ}
 (g:4*S<=21*(8*z+(y-4*z-d))+12*max 0 Δ)
 (p:2*W<=28*z+5*(y-4*z-d)+2*max 0 Δ)
 (cap:y-4*z<=d\/4*P<=d):bZ4 P z y Δ S W:=by
 rcases cap with t|t
 ·left
  exact⟨by exact_mod_cast (show 4*S<=21*(8*z)+12*max 0 Δ by omega),
    by exact_mod_cast (show 2*W<=28*z+2*max 0 Δ by omega)⟩
 right
 exact⟨by exact_mod_cast (show 4*S+84*P<=21*(8*z+(y-4*z))+12*max 0 Δ by omega),
   by exact_mod_cast (show 2*W+20*P<=28*z+5*(y-4*z)+2*max 0 Δ by omega)⟩
def cb6(z y j S W:ℚ):Prop:=
 4*z+4608<=y\/8448<=y\/76*j<=108543+6*y \/
 (y<=4*z+2048/\4*z+2048<=y /\
  4*S+21*2048<=21*(8*z+(y-4*z))/\2*W+5*2048<=28*z+5*(y-4*z)) \/
 (y<=4*z+4096/\4*z+4096<=y /\
  4*S+21*1024<=21*(8*z+(y-4*z))/\2*W+5*1024<=28*z+5*(y-4*z))
lemma cb6.eCh{z y j Δ d S W:ℤ}
 (g:4*S<=21*(8*z+(y-4*z-d))+12*max 0 Δ)
 (p:2*W<=28*z+5*(y-4*z-d)+2*max 0 Δ)
 (a:cta z y j d)(b:(Δ:ℚ)<0):cb6 z y j S W:=by
 have e:Δ<0:=by exact_mod_cast b
 rw[max_eq_left e.le] at g p
 unfold cb6
 have t:
 4*z+4608<=y\/8448<=y\/76*j<=108543+6*y \/
 (y<=4*z+2048/\4*z+2048<=y /\
  4*S+21*2048<=21*(8*z+(y-4*z))/\2*W+5*2048<=28*z+5*(y-4*z)) \/
 (y<=4*z+4096/\4*z+4096<=y /\
  4*S+21*1024<=21*(8*z+(y-4*z))/\2*W+5*1024<=28*z+5*(y-4*z)):=by
  unfold cta at a
  omega
 exact_mod_cast t
def ujI(P:ℤ)(sel:Gj.KO)(z y j Δ S W:ℚ):Prop:=
 hDN P sel z y Δ S W /\
 ((P=64->sel=.psi->∃ d:ℚ,
   4*S+21*d<=21*(8*z+(y-4*z))+12*max 0 Δ /\
   2*W+5*d<=28*z+5*(y-4*z)+2*max 0 Δ /\
   a5L z y j d) /\
  (P=128->sel=.psi→Δ<0->cb6 z y j S W))/\(sel=.psi->bZ4 P z y Δ S W)
lemma mjA{P z y j Δ d S W:ℤ}{sel:Gj.KO}
 (g:4*S<=21*(8*z+(y-4*z-d))+12*max 0 Δ)
 (p:2*W<=sel.umu z (y-4*z-d) Δ)
 (extra:2*P<=d)(h:P=64->Cases z y j d)(l:y-4*z<=d\/4*P<=d)(c:P=128->cta z y j d):ujI P sel z y j Δ S W:=by
 refine⟨fmA extra g p,⟨?_,by
  intro a b f
  subst sel
  exact cb6.eCh g p (c a) f⟩,by
  intro e
  subst sel
  exact bZ4.eCh g p l⟩
 intro k ψ
 subst sel
 simp only[Gj.KO.umu] at p
 refine⟨d,?_,?_,?_⟩
 ·exact_mod_cast (show 4*S+21*d<=21*(8*z+(y-4*z))+12*max 0 Δ by omega)
 ·exact_mod_cast (show 2*W+5*d<=28*z+5*(y-4*z)+2*max 0 Δ by omega)
 ·have t:=h k
  unfold Cases at t
  unfold a5L
  exact_mod_cast t
lemma mfr{z y Δ d S W:ℤ}{sel:Gj.KO}(a:0<=d)
 (g:4*S<=21*(8*z+(y-d))+12*max 0 Δ)
 (p:2*W<=sel.umu z (y-d) Δ):
  4*S<=21*(8*z+y)+12*max 0 Δ /\ 2*W<=sel.umu z y Δ:=by
 cases sel<;>simp only[Gj.KO.umu] at *<;>omega
