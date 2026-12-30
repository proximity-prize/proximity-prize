import ProximityPrize.SubmissionBinaryLower.FlexActive60
import ProximityPrize.SubmissionBinaryLower.PlainSharp60
set_option Elab.async false
set_option linter.all false
section UnitBlockFourthTNodeReady50
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open Wz ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:Ra D} {t:K[X]}
section
theorem OpL (h g v A B F l m n N κ:K[X])
  (tv:t=g*v)
  (a:(v*h^2)^2*h∣op A κ (N*(B*mix A B F (v*l) m n+F*base A B F))):
  let a:=t^4*(g*A)
  let b:=t^2*(g*B)
  let c:=g*F
  t^18*g^5*h^5∣op a κ (N*(b*mix a b c l (t*(g*m)) (t^3*(g*n))+c*base a b c)):=by
 dsimp only
 rw[FGw,GUA]
 let J:=N*g^2*(B*mix A B F (t*l) (g*m) (g*n)+g^2*F*base A B F)
 have e:N*(t^2*(g*B)*(t^6*g^2*mix A B F (t*l) (g*m) (g*n))+g*F*(t^8*g^4*base A B F))=
   (t^2)^4*(g*J):=by unfold J;ring
 rw[e,vP.AAA.Reduced.Equiv.LKT,ukk _ _ _
  _ (ufG _) (uku _),mul_comm g A,udK.AXl.IC1]
 have ej:J=g^4*(N*(B*mix A B F (v*l) m n+F*base A B F)):=by
  unfold J;rw[tv,u7n];ring
 obtain ⟨W,hw⟩:=a
 exact ⟨W,by rw[ej,ukk _ _ _ _ (ufG _) (uku _),hw,tv];ring⟩
theorem LHx {H m t g h J F L₀ v:K[X]}
  (cp:IsCoprime t H) (gn:g≠0) (tv:t=g*v)
  (pm:t*h∣H*(m+t*J)+L₀*(g*F)):
  ∃a:K[X],m=g*a/\v*h∣H*(a+v*J)+L₀*F:=by
 have gt:g∣t:=by rw[tv];exact dvd_mul_right _ _
 have gf:=(dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_right g F) L₀)).mp
  ((dvd_mul_of_dvd_left gt _).trans pm)
 obtain ⟨a,ma⟩:=(dvd_add_left (dvd_mul_of_dvd_left gt J)).mp
  ((cp.of_isCoprime_of_dvd_left gt).dvd_of_dvd_mul_left gf)
 refine ⟨a,ma,(mul_dvd_mul_iff_left gn).mp ?_⟩
 rw[tv,ma] at pm
 convert pm using 1<;>ring
open ucD
theorem Myf (s:Ra D):
  let a:=D.gj 2
  let b:=D.gj 1
  let c:=D.gj 0
  let M:=mix a b c (Mi D 0) (Mi D 1) (Mi D 2)
  let At7:=base a b c
  D.APd=a*M^2+b*M*At7+c*At7^2:=by
 obtain ⟨p,hp⟩:=(uiP _).mp (ukK (D.gj 2*D.gj 0))
 obtain ⟨q,hq⟩:=(uiP _).mp (ukK (D.gj 2*D.gj 1))
 obtain ⟨r,hr⟩:=(uiP _).mp (ukK (D.gj 1*D.gj 0))
 let M:=mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)
 let At7:=base (D.gj 2) (D.gj 1) (D.gj 0)
 have e:At7*s.R^2=(delta s)^2*M:=by
  unfold At7 M base mix
  rw[add_mul,<-mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
   oI s 2 0,oI s 2 1,oI s 1 0]
  ring
 have en:KT (delta s)≠0:=fun v=>uiH s
  ((IsFractionRing.injective K[X] RatK) (by simpa using v))
 have em:KT M=KT At7*(iV s)^2:=by
  change _=_*(KT s.R/KT (delta s))^2
  rw[div_pow,<-mul_div_assoc,eq_div_iff (pow_ne_zero _ en),<-map_pow,<-map_pow,
   <-map_mul,<-map_mul,e,mul_comm]
 have eL:At7=(p^2+q*r)^2:=by unfold At7 base;rw[hp,hq,hr,add_pow_char _ _ 2,mul_pow]
 have res:=ICX s (KT p) (KT q) (KT r) 1 (KT (p^2+q*r))
  (by rw[hp,map_pow]) (by rw[hq,map_pow]) (by rw[hr,map_pow])
  (by rw[one_pow,one_mul,map_add,map_pow,map_mul])
 rw[(unF s).1] at res
 simp only[Uu,eval_add,eval_mul,eval_X,eval_C,eval_pow,one_pow,mul_one] at res
 change D.APd=D.gj 2*M^2+D.gj 1*M*At7+D.gj 0*At7^2
 apply (IsFractionRing.injective K[X] RatK)
 change KT D.APd=KT _
 simp only[map_add,map_mul,map_pow,em,eL] at res ⊢
 rw[res]
 ring
theorem S2r (s:Ra D) (tp:uh7 D t) (ct:AYY D)
  (h g:K[X]) (hd:h.derivative=1) (hm:h∣LY) (ht:h∣t) (hf:h∣D.gj 0) (ge:g=EuclideanDomain.gcd t (D.gj 0))
  (p:Brj D t h):
  (∀f:Yx s,f.C0.derivative=0→t^18*g^5*h^5∣f.E*f.C0^2)/\t^19*g^6*h^6∣D.APd:=by
 have hg:h∣g:=by rw[ge];exact EuclideanDomain.dvd_gcd ht hf
 obtain ⟨r,re,rt,_,rc,rp⟩:=IBb tp ct
 rw[<-ge] at re
 subst r
 have gn:g≠0:=ne_zero_of_dvd_ne_zero tp.tn rt
 obtain ⟨v,tv⟩:=rt
 have d0 (A:K[X]) (k:t^2*h∣(t*p.H*A).derivative):t^2∣(t*p.H*A).derivative:=
  (dvd_mul_right _ h).trans k
 obtain ⟨A,aa⟩:=rp _ (uw3 tp.tn p.hc (d0 _ p.pa) (d0 _ p.pc))
 obtain ⟨B,bb⟩:=rp _ (uw3 tp.tn p.hc (d0 _ p.pb) (d0 _ p.pc))
 obtain ⟨F,ec⟩:=rc
 have ea:=p.ea;have eb:=p.eb;have pa:=p.pa;have pb:=p.pb;have pc:=p.pc;have pl:=p.pl
 have pm:=p.pm;have pn:=p.pn;have pz:=p.pz
 rw[aa] at ea pa pz
 rw[bb] at eb pb
 rw[ec] at pc pl
 rw[ec,mul_assoc t p.B.derivative] at pm
 rw[bb,mul_assoc t p.A.derivative] at pn
 obtain ⟨m,mm,h0⟩:=LHx p.hc gn tv pm
 obtain ⟨n,nn,h1⟩:=LHx p.hc gn tv pn
 rw[bb,<-mul_assoc v] at h0
 rw[aa,<-mul_assoc v] at h1
 have em:=p.em;have en:=p.en
 rw[mm] at em
 rw[nn] at en
 have fz:v*h∣p.L0*A:=by
  apply (mul_dvd_mul_iff_left gn).mp
  rwa [<-mul_assoc,<-tv,mul_left_comm g]
 obtain ⟨core,div⟩:=OgC s h g v A B F (Mi D 0) m n p.H p.L0 p.y tp.tn gn tv hd hm hg ea eb ec rfl em en p.hc
  (S2K gn tv ec ge) p.ld p.yd pa pb pc pl h0 h1 fz
 constructor
 case right=>
  rw[Myf s,ea,eb,ec,em,en,FGw,GUA,tv,u7n]
  obtain ⟨W,hw⟩:=div
  refine ⟨W,?_⟩
  linear_combination g^25*v^16*hw
 intro f fc
 have cp:=Fk5 tp
 have cg:IsCoprime t (loc (ueL s)):=cp.of_isCoprime_of_dvd_right
  (vP.AAA.site_dvd s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
 have co:IsCoprime t (loc (off s)):=cp.of_isCoprime_of_dvd_right
  (vP.AAA.site_dvd s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩))
 have cc:IsCoprime t (loc (ueL s)^8*loc (off s)^8):=cg.pow_right.mul_right co.pow_right
 have cr:=cc.of_isCoprime_of_dvd_left (show g∣t from ⟨v,tv⟩)
 apply ((cc.pow_left.mul_left cr.pow_left).mul_left (cc.of_isCoprime_of_dvd_left ht).pow_left).dvd_of_dvd_mul_left
 rw[<-LKw f fc,ea,eb,ec,em,en]
 exact OpL h g v A B F _ _ _ _ _ tv (core f)
end
section
open ucD.uc3 Wz.vP.AAA.Reduced.uez
attribute [local irreducible] uhK
end
section
open ucD.uc3 Wz.vP.AAA.Reduced.uez
attribute [local irreducible] uhK
theorem M1d (s:Ra D) (tp:uh7 D t) (ct:ucD.AYY D)
  (g:K[X]) (ge:g=EuclideanDomain.gcd t (D.gj 0)) (i:I)
  (hk:D.k i=1) (hx:t.eval (BinaryIRSProfile.domain i)=0)
  (p:Brj D t (X-C (BinaryIRSProfile.domain i))):
  (∀f:Yx s,f.C0.derivative=0→t^18*g^5*(X-C (BinaryIRSProfile.domain i))^5∣f.E*f.C0^2)/\
  t^19*g^6*(X-C (BinaryIRSProfile.domain i))^6∣D.APd:=by
 have hd:(X-C (BinaryIRSProfile.domain i):K[X]).derivative=1:=by rw[map_sub,derivative_C,derivative_X,sub_zero]
 have hf:X-C (BinaryIRSProfile.domain i)∣D.gj 0:=by
  have q0:=uqS (D:=D) i
  rw[hk,show 2*1-1=1 by decide,pow_one,uuk,p.ea,p.eb] at q0
  have e:=dvd_iff_isRoot.mp q0
  simp only[IsRoot,eval_add,eval_mul,eval_pow,hx,zero_pow (by decide:(4:ℕ)≠0),
   zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
  exact dvd_iff_isRoot.mpr e
 exact S2r s tp ct _ g hd (dvd_iff_isRoot.mpr (ujw i)) (dvd_iff_isRoot.mpr hx) hf ge p
theorem IcG (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D t) (oI:Brs D t) (ct:ucD.AYY D)
  (nodes:∀i:I,D.k i=1->t.eval (BinaryIRSProfile.domain i)=0->Nonempty (Brj D t (X-C (BinaryIRSProfile.domain i)))):
  ∃A:Finset I,loc A∣t/\A.card=YX D t/\t^18*(EuclideanDomain.gcd t (D.gj 0))^5*(loc A)^5∣f.E*f.C0^2:=by
 obtain ⟨g,ge,gt,_,dvd⟩:=RpA f fc tp oI ct
 let A:=Finset.univ.filter fun i=>D.k i=1/\t.eval (BinaryIRSProfile.domain i)=0
 have at':loc A∣t:=by
  rw[<-pow_one (loc A)]
  apply umV
  intro i hi
  rw[pow_one]
  exact dvd_iff_isRoot.mpr (Finset.mem_filter.mp hi).2.2
 refine ⟨A,at',rfl,?_⟩
 rw[<-ge]
 have nn:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 (ne_zero_of_dvd_ne_zero tp.tn gt))
 obtain ⟨W,hw⟩:=dvd
 rw[hw]
 apply mul_dvd_mul (dvd_refl _)
 apply umV
 intro i hi
 obtain ⟨_,hk,hx⟩:=Finset.mem_filter.mp hi
 obtain ⟨p⟩:=nodes i hk hx
 have charge:=(M1d s tp ct g ge i hk hx p).1 f fc
 rw[hw] at charge
 exact (mul_dvd_mul_iff_left nn).mp charge
theorem STX (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D t) (oI:Brs D t) (ct:ucD.AYY D)
  (nodes:∀i:I,D.k i=1->t.eval (BinaryIRSProfile.domain i)=0->Nonempty (Brj D t (X-C (BinaryIRSProfile.domain i))))
  {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
  (rt:IsCoprime r t) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2):
  12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+11*D.n3+
   5*(YX D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=(f.E.natDegree:ℤ)+2*f.C0.natDegree:=by
 obtain ⟨A,at',ae,vd⟩:=IcG f fc tp oI ct nodes
 let h:=EuclideanDomain.gcd t (D.gj 0)
 have ht:h∣t:=EuclideanDomain.gcd_dvd_left _ _
 have p:=HSv r cp
 have q:=HSv t (Fk5 tp)
 have nn:h≠0:=ne_zero_of_dvd_ne_zero tp.tn ht
 have r1:IsCoprime (r^12*U^7) t:=rt.pow_left.mul_left
  (rt.pow_left.of_isCoprime_of_dvd_left ur).pow_left
 have r2:IsCoprime (r^12*U^7) (t^18*h^5*(loc A)^5):=
  (r1.pow_right.mul_right (r1.of_isCoprime_of_dvd_right ht).pow_right).mul_right (r1.of_isCoprime_of_dvd_right at').pow_right
 have r3:IsCoprime (r^12*U^7*(t^18*h^5*(loc A)^5)) (loc (Bj6 D)):=
  (p.pow_left.mul_left (p.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
   ((q.pow_left.mul_left (q.of_isCoprime_of_dvd_left ht).pow_left).mul_left (q.of_isCoprime_of_dvd_left at').pow_left)
 have div:=r3.pow_right.mul_dvd (r2.mul_dvd d vd) (EGh f)
 have MO:=natDegree_le_of_dvd div (mul_ne_zero f.en (pow_ne_zero _ f.cn))
 have a:=mul_ne_zero (pow_ne_zero 12 rn) (pow_ne_zero 7 un)
 have b:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 nn)
 have c:=mul_ne_zero b (pow_ne_zero 5 (udS A))
 rw[natDegree_mul (mul_ne_zero a c) (pow_ne_zero _ (udS _)),natDegree_mul a c,natDegree_mul b (pow_ne_zero _ (udS A)),
  natDegree_mul (pow_ne_zero _ rn) (pow_ne_zero _ un),natDegree_mul (pow_ne_zero _ tp.tn) (pow_ne_zero _ nn),
  natDegree_mul f.en (pow_ne_zero _ f.cn),natDegree_pow,natDegree_pow,natDegree_pow,
  natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,AXZ,AXZ] at MO
 have pe:(Bj6 D).card=D.n3:=by unfold Bj6 n3;congr 1
 rw[pe,ae] at MO
 unfold h at MO
 omega
theorem Mrg (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D t) (oI:Brs D t) (ct:ucD.AYY D)
  (nodes:∀i:I,D.k i=1->t.eval (BinaryIRSProfile.domain i)=0->Nonempty (Brj D t (X-C (BinaryIRSProfile.domain i))))
  {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
  (rt:IsCoprime r t) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) {ix:ℕ} (H:uj3 D ix) (M:uro D ix):
  12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*ix+2*uhK D ix+11*D.n3+
   5*(YX D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 have a:=STX f fc tp oI ct nodes rn un ur rt cp d
 have b:=M3g f H M
 omega
end
section
theorem Sjb (t h A B F l m n H L₀:K[X]) (tn:t≠0) (ht:h∣t)
  (cp:IsCoprime t H)
  (pa:t^2∣(t*H*(h*A)).derivative) (pb:t^2∣(t*H*(h*B)).derivative)
  (pc:t^2∣(t*H*(h*F)).derivative)
  (pm:t∣H*m+L₀*(h*F)) (pn:t∣H*n+L₀*(h*B)) (pz:t∣L₀*(h*A)):
  let a:=t^4*(h*A)
  let b:=t^2*(h*B)
  let c:=h*F
  let M:=mix a b c l (t*m) (t^3*n)
  let At7:=base a b c
  t^19*h^6∣a*M^2+b*M*At7+c*At7^2:=by
 dsimp only
 rw[FGw,GUA]
 have hn:=ne_zero_of_dvd_ne_zero tn ht
 obtain ⟨v,hv⟩:=ht
 have vt:v∣t:=⟨h,by rw[hv,mul_comm]⟩
 have vn:=ne_zero_of_dvd_ne_zero tn vt
 have cv:=cp.of_isCoprime_of_dvd_left vt
 have MG (Age:K[X]) (p:t^2∣(t*H*(h*Age)).derivative):
   v^2∣(v*H*Age).derivative:=by
  rw[show t*H*(h*Age)=h^2*(v*H*Age) by rw[hv];ring,
   derivative_mul,uc9,zero_mul,zero_add,hv,mul_pow] at p
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hn)).mp p
 have db:=Mpe vn cv (MG A pa) (MG B pb) (MG F pc)
 rw[mul_left_comm L₀ h] at pm pn pz
 obtain ⟨CE5,hm,pm₀⟩:=IDQ (h:=h) tn ⟨v,hv⟩ cp (L₀*F) pm v hv
 obtain ⟨n₀,Cya,pn₀⟩:=IDQ (h:=h) tn ⟨v,hv⟩ cp (L₀*B) pn v hv
 rw[hv] at pz
 have dm:=Jo7 (A:=A) (B:=B) (F:=F) (m:=CE5) (n:=n₀) (L:=L₀) l cv
  pm₀ pn₀ ((mul_dvd_mul_iff_left hn).mp pz)
 have dw:=MrC (A:=A) (B:=B) (F:=F) (m:=CE5) (n:=n₀) (L:=L₀) l cv
  pm₀ pn₀ ((mul_dvd_mul_iff_left hn).mp pz)
 let M:=mix A B F (v*l) CE5 n₀
 let At7:=base A B F
 have div:v^3∣A*M^2+B*M*At7+F*At7^2:=by
  rw[pow_succ v 2,pow_two M,<-mul_assoc A]
  exact dvd_add (dvd_add (mul_dvd_mul dm dw)
   (by rw[mul_comm (B*M)];exact mul_dvd_mul db (dvd_mul_of_dvd_right dw _)))
    (by rw[pow_two At7];exact dvd_mul_of_dvd_right (mul_dvd_mul db ((dvd_pow_self _ (by decide:2≠0)).trans db)) _)
 obtain ⟨W,hw⟩:=div
 refine ⟨W,?_⟩
 rw[hm,Cya,hv,u7n]
 unfold M At7 at hw
 linear_combination h^25*v^16*hw
theorem S1w (s:Ra D) (n:ugW.Normal D t) (oI:Brs D t):
  t^19*n.G^6∣D.APd:=by
 obtain ⟨A,B,m,N,H,L₀,ha,hb,em,en,cH,pa,pb,pc,pm,pn,pz⟩:=oI
 have h1:A=n.G*n.A:=mul_left_cancel₀ (pow_ne_zero _ n.tn) (ha.symm.trans n.a)
 have h2:B=n.G*n.B:=mul_left_cancel₀ (pow_ne_zero _ n.tn) (hb.symm.trans n.b)
 rw[Myf s]
 rw[n.a,n.b,n.c,em,en]
 rw[h1] at pa pz
 rw[h2] at pb pn
 rw[n.c] at pc pm
 exact Sjb _ _ _ _ _ _ _ _ _ _ n.tn n.gt cH pa pb pc pm pn pz
theorem JsB (s:Ra D) (n:ugW.Normal D t) (oI:Brs D t)
  (tp:uh7 D t) (ct:ucD.AYY D)
  (nodes:∀i:I,D.k i=1->t.eval (BinaryIRSProfile.domain i)=0->Nonempty (Brj D t (X-C (BinaryIRSProfile.domain i)))):
  ucD.uc3.u3g D t n.G:=by
 refine ⟨n.IDn,S1w s n oI,?_⟩
 intro i hk hx
 obtain ⟨p⟩:=nodes i hk hx
 have div:n.G∣EuclideanDomain.gcd t (D.gj 0):=EuclideanDomain.dvd_gcd n.gt ⟨_,n.c⟩
 exact (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd div 6)) (dvd_refl _)).trans
  (M1d s tp ct _ rfl i hk hx p).2
end
end
end uhr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace vP.AAA.Reduced.Equiv
variable (u:v.Equiv w)
open ube
theorem uw8 (x:Pin f w g P Az) (hq:q=1\/q=2) (rt:IsCoprime (p.r u.z) v.t) (pa:udK.ueG S 84 f.a)
  (tp:uh7 (x.d u.z u.hz.mem).D v.t):
  ∀i:I,(x.d u.z u.hz.mem).D.k i=1->v.t.eval (BinaryIRSProfile.domain i)=0->
    Nonempty (Brj (x.d u.z u.hz.mem).D v.t (X-C (BinaryIRSProfile.domain i))):=by
 intro i hk ht
 exact u.OjP x hq rt pa tp i (by rwa [<-(x.d u.z u.hz.mem).orders]) ht
end vP.AAA.Reduced.Equiv
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlockFourthTNodeReady50
section UnitBlockDarbouxPushSignal51
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
open ube ubQ ubQ.ub2 ubQ.ub2.Wz
attribute [local irreducible] LY
open ubQ.ub2.ugW (A19 ALf BPA)
variable {U:Finset K} {P S:K->K[X]} {r t u g:K[X]} {ix XC:ℕ}
theorem STm (ct:AYY D) (tp:uh7 D t)
  (DcG:∀n:ugW.Normal D t,u3g D t n.G)
  (b:ugW D U P S r t u ix XC)
  (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i)):
  ∃V⊆U,U.card<=V.card+4*t.natDegree/\
   ∃ (A B:K->K[X]) (g:K[X]),udI D V A B r t u g ix XC/\
     ∀i∈V,∃c:K[X],c≠0/\IsCoprime r c/\P i=c*A i/\S i=c*B i:=by
 obtain ⟨n⟩:=ugW.JpK ct tp
 obtain ⟨V,sub,sz,tm⟩:=n.trim U P S (fun i hi=>(b.base i hi).2.2.2.2.1) pair
 choose! A B d pa sb WU using fun i (hi:i∈V)=>F9n (P i) (S i) (b.base i (sub hi)).1
 have dn (i:K) (hi:i∈V):d i≠0/\B i≠0:=by
  have h:=(b.base i (sub hi)).1
  rw[sb i hi] at h
  exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
 have dd (i:K) (hi:i∈V):(d i).natDegree+(B i).natDegree=r.natDegree:=by
  rw[<-natDegree_mul (dn i hi).1 (dn i hi).2,<-sb i hi,(b.base i (sub hi)).2.1]
 have dl (i:K) (hi:i∈V):d i∣S i:=⟨_,sb i hi⟩
 have hn (i:K) (hi:i∈V):ATn D (P i) (S i*t)=(d i)^4*ATn D (A i) (B i*t):=by
  rw[pa i hi,sb i hi,mul_assoc,LXR]
 have cr (i:K) (hi:i∈V):IsCoprime (d i) r:=
  (b.base i (sub hi)).2.2.2.2.2.of_isCoprime_of_dvd_left (dl i hi)
 refine ⟨V,sub,sz,A,B,n.G,?_,fun i hi=>⟨d i,(dn i hi).1,(cr i hi).symm,pa i hi,sb i hi⟩⟩
 refine ⟨b.rn,b.tn,b.un,n.gn,b.ur,n.gt,b.rt,b.rc,b.clear,b.res,
  DcG n,⟨_,n.c⟩,?_,WU,?_,?_,?_,?_,?_,?_⟩
 .intro i hi
  obtain ⟨_,_,p,q,w,h⟩:=b.base i (sub hi)
  have div:B i∣S i:=⟨d i,(sb i hi).trans (mul_comm _ _)⟩
  exact ⟨(dn i hi).2,by have:=dd i hi;omega,p.of_isCoprime_of_dvd_left div,
   q.of_isCoprime_of_dvd_left div,w.of_isCoprime_of_dvd_left div,h.of_isCoprime_of_dvd_left div⟩
 .intro i hi
  by_cases z:A i=0
  .simp[z]
  have h:=b.deg i (sub hi)
  rw[pa i hi,natDegree_mul (dn i hi).1 z] at h
  have:=dd i hi
  omega
 .intro i hi
  obtain ⟨g,pn,_⟩:=b.graph i (sub hi)
  rw[pa i hi,sb i hi,mul_assoc,G4K] at g
  rw[hn i hi] at pn
  exact ⟨(mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (dn i hi).1),right_ne_zero_of_mul pn⟩
 .intro i hi
  obtain ⟨_,_,M,e,mc⟩:=b.graph i (sub hi)
  exact Ha3 (dn i hi).1 (cr i hi)
   ((cr i hi).pow_right.of_isCoprime_of_dvd_right b.ur) ((hn i hi).symm.trans e) mc
 .intro i hi
  have cp:IsCoprime (d i) t:=(b.base i (sub hi)).2.2.2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  exact Ha3 (dn i hi).1 cp (cp.of_isCoprime_of_dvd_right n.gt)
   ((hn i hi).symm.trans (n.CdD (P i) (S i))) (tm i hi).symm
 .intro i hi
  have h:=(b.base i (sub hi)).2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  apply (b.many i (sub hi)).trans
  apply Nat.add_le_add_right
  apply Finset.card_le_card
  intro k hk
  obtain ⟨mem,w,e⟩:=Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
  rw[pa i hi,sb i hi,mul_assoc,eval_mul,eval_mul] at e
  apply mul_left_cancel₀ (usH h k)
  rw[e]
  ring
 .intro i hi j hj ne
  obtain ⟨nz,v⟩:=b.pair i (sub hi) j (sub hj) ne
  have eq:P i*S j+P j*S i=d i*d j*(A i*B j+A j*B i):=by
   rw[pa i hi,sb i hi,pa j hj,sb j hj]
   ring
  rw[eq] at nz v
  exact ⟨right_ne_zero_of_mul nz,((cr i hi).mul_left (cr j hj)).symm.dvd_of_dvd_mul_left v⟩
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.Wz
open scoped Classical BigOperators
set_option maxHeartbeats 420000
section
set_option maxRecDepth 11000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:Mt}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Yx.AUq.ATM.AeS
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:AEP (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
structure DPb (s:Ra D) (r t u:K[X]) (ix MG ℓ:ℕ) (AB3:ℕ:=0):Prop where
 FGb:ℓ<=D.n0
 du:u.natDegree<=r.natDegree
 AUJ:uol (cost D) r.natDegree t.natDegree ix
 B1G:4600919802+39550*D.n3+5200*(off s).card+202775*ix+277250*r.natDegree+53881*u.natDegree+
     318425*t.natDegree+63481*(EuclideanDomain.gcd t (D.gj 0)).natDegree+215861*ℓ+215861*YX D t<
     19594*cost D+18189*D.n1+391321*MG+21389*D.n0+305600*AB3
 limit:21*(ℓ+YX D t)+8*(u.natDegree+t.natDegree)+2*t.natDegree+4<=129800
 time:21*(ℓ+YX D t)+8*(u.natDegree+t.natDegree)+2*t.natDegree+4+cost D+
     4*D.n0+2*D.n1+2*YX D t+4*r.natDegree+u.natDegree+t.natDegree<=476200/\
    7098840+4*D.n0+2*D.n1+2*YX D t+4*r.natDegree+u.natDegree+t.natDegree<=7147780+cost D/\
    cost D+2*(4*D.n0+2*D.n1+2*YX D t+4*r.natDegree+u.natDegree+t.natDegree)+4*r.natDegree+17*t.natDegree+ix<=663917
 AAS:ix=0 \/Wz.vP.AAA.Reduced.uez.uj3 D ix
def DE7 (D:Mt) (ℓ:ℕ) (t:K[X]):=2401+ℓ+YX D t
def Dax (D:Mt) (ℓ:ℕ) (t u g:K[X]):=
  21*(ℓ+YX D t)+8*(u.natDegree+g.natDegree)+2*t.natDegree+4
def BmP (D:Mt):=cost D-173000
def CC2 (D:Mt) (ℓ:ℕ) (r t u g:K[X]):=
  2*D.n0+2*ℓ+2*D.n1+2*YX D t+4*r.natDegree+u.natDegree+g.natDegree
def u4P (D:Mt) (ℓ:ℕ) (r t u g:K[X]):=
  7320620+BmP D-CC2 D ℓ r t u g
def uxd (D:Mt) (ℓ:ℕ) (t u g:K[X]) (MG width:ℕ):=
  64471600+8*BmP D+6*MG-(Dax D ℓ t u g+width)
variable {U:Finset K} {P S:K->K[X]} {r t u g:K[X]} {ix δ MG ℓ AB3:ℕ} {s:Ra D}
variable (a:udI D U P S r t u g ix (DE7 D ℓ t)) (ok:DPb s r t u ix MG ℓ AB3)
variable {F:Bool->u9q} {R:Bool->_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.BXW L} {T J:K->ℕ} {y:K->FractionRing K[X]} {h' f':Nd L}
variable (q:Ijd D U P S r t u g (DE7 D ℓ t) F dL y T)
variable (p:ItP D U P S t ix δ h' f' R dL y J)
include a ok in
theorem u6j {width:ℕ} (hw:width<=3700):
  BmP D+3*1476660=4*1048575+cost D+62680/\
  uxd D ℓ t u g MG width+(Dax D ℓ t u g+width)=64471600+8*BmP D+6*MG/\
  Dax D ℓ t u g+width<=133500/\7098680<=u4P D ℓ r t u g:=by
  have gd:=natDegree_le_of_dvd a.gt a.tn
  have lim:=ok.limit
  have lo:=ok.AUJ.tlo
  have tm:=And.intro ok.FGb ok.time
  unfold u4P CC2 uxd BmP Dax
  omega
include a ok in
theorem LqU {ABn width:ℕ} (tr:7320620+BmP D+79+4*r.natDegree<=ABn+CC2 D ℓ r t u g+4*MG)
  (hw:width<=3700) (LN:width<=80\/7320620+BmP D+20000+4*r.natDegree<=ABn+CC2 D ℓ r t u g+4*MG)
  (de:δ<=2)
  (f:149*(F false).cost+101*(F true).cost+250*(503*D.n0+439*D.n1)+
      250*64*(20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree)<=
    250*(1755*2097152+791*D.n3+104*(off s).card+64*D.APd.natDegree))
  (l:149*(R false).cost+101*(R true).cost+250*64*(D.APd.natDegree+16*ix+4)<=
    250*64*((20*1048575+9*cost D-4)+9*δ)):
  uol.GAc (cost D) r.natDegree t.natDegree ix δ (uxd D ℓ t u g MG width) ABn (BmP D) MG
   ((F false).cost+(R false).cost) ((F true).cost+(R true).cost) AB3:=by
  apply uol.Skh
  have gd:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
   (ne_zero_of_dvd_ne_zero a.tn (EuclideanDomain.gcd_dvd_left t (D.gj 0)))
  have MO:=ok.B1G
  obtain ⟨ec,eq,_,_⟩:=u6j a ok hw
  have KX:101000*width+18804*(7320620+BmP D+79+4*r.natDegree)<=101000*80+18804*(ABn+CC2 D ℓ r t u g+4*MG):=by
    clear * - tr hw LN
    omega
  unfold CC2 at KX
  unfold Dax at eq
  clear * - KX gd de f l MO ec eq
  have o:4<=20*1048575+9*cost D:=by omega
  zify [o] at KX gd de f l MO ec eq ⊢
  linarith only[KX,gd,de,f,l,MO,ec,eq]
end ugI
end
end
section
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:Mt}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Yx.AUq.ATM.AeS
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:AEP (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
variable {U:Finset K} {P S:K->K[X]} {r t u g:K[X]} {ix δ MG ℓ AB3:ℕ} {s:Ra D}
variable (a:udI D U P S r t u g ix (DE7 D ℓ t)) (ok:DPb s r t u ix MG ℓ AB3)
variable {F:Bool->u9q} {R:Bool->_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.BXW L} {T J:K->ℕ} {y:K->FractionRing K[X]} {h' f':Nd L}
variable (q:Ijd D U P S r t u g (DE7 D ℓ t) F dL y T)
variable (p:ItP D U P S t ix δ h' f' R dL y J)
section
include a ok q p in
theorem EHq (de:δ<=2) {j:K} (hj:j∈U):
  u4P D ℓ r t u g<=T j+J j/\T j+J j<=9135810:=by
  obtain ⟨A,AIv,_,_,h₀,Bs8,AeD,_⟩:=q j hj
  obtain ⟨R₁,ACX,AdM,k₁,_⟩:=p j hj
  have lo:=ok.AUJ.tlo
  have hi:=ok.AUJ.thi
  have il:=ok.AUJ.ilo
  have b:=(a.base j hj).2.1
  rw[natDegree_mul (a.base j hj).1 a.tn] at ACX
  unfold u4P BmP CC2
  unfold DE7 at AeD
  constructor
  .have lm:=ok.FGb
   clear * - h₀ ACX AeD AdM lo lm
   omega
  .clear * - Bs8 k₁ h₀ ACX de hi il b
   omega
include a ok q p in
theorem Se8 (de:δ<=2) (many:59000000000<=U.card):
  ∃ (V:Finset K) (ABn width:ℕ),V⊆U/\73000000<=V.card/\
   7320620+BmP D+79<=ABn+CC2 D ℓ r t u g/\ABn<=12000000/\
   width<=3700/\ (width<=80\/7320620+BmP D+20000<=ABn+CC2 D ℓ r t u g)/\
   ∀j∈V,T j+J j<=ABn/\ABn<=T j+J j+width:=by
  let b:=u4P D ℓ r t u g
  let k (j:K):=if T j+J j<b+20000 then (T j+J j-b)/80 else 250+(T j+J j-b-20000)/3701
  have n:7098680<=b:=(u6j a ok (le_refl 3700)).2.2.2
  have ex (j:K) (hj:j∈U):k j∈Finset.range 808:=by
   have ht:=EHq a ok q p de hj
   rw[Finset.mem_range]
   unfold k
   split<;>omega
  have K5:∃i∈Finset.range 808,73000000<(U.filter (fun j=>k j=i)).card:=by
   by_contra! h
   have c:=Finset.sum_le_sum h
   rw[<-Finset.card_eq_sum_card_fiberwise (s:=U) (t:=Finset.range 808) (f:=k)
    (fun {j} hj=>ex j hj),Finset.sum_const,Finset.card_range,smul_eq_mul] at c
   omega
  obtain ⟨i,hi,c⟩:=K5
  have l:=Finset.mem_range.mp hi
  have low:b<=9135810:=by
   obtain ⟨j,hj⟩:=Finset.card_pos.mp (show 0<U.card by omega)
   exact le_trans (EHq a ok q p de hj).1 (EHq a ok q p de hj).2
  have floor:7320620+BmP D<=b+CC2 D ℓ r t u g:=by unfold b u4P;omega
  by_cases first:i<250
  .refine ⟨U.filter (fun j=>k j=i),b+80*i+79,80,Finset.filter_subset _ U,c.le,
      by omega,by omega,by decide,Or.inl le_rfl,?_⟩
   intro j hj
   obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
   have s:b<=T j+J j:=(EHq a ok q p de hj).1
   unfold k at e
   split at e<;>omega
  refine ⟨U.filter (fun j=>k j=i),b+20000+3701*(i-250)+3700,3700,
    Finset.filter_subset _ U,c.le,by omega,by omega,le_rfl,Or.inr (by omega),?_⟩
  intro j hj
  obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
  have low:b<=T j+J j:=(EHq a ok q p de hj).1
  unfold k at e
  split at e<;>omega
end
section
include a ok q p in
theorem RrB (de:δ<=2) {j:K} (hj:j∈U) (red:(S j).natDegree+MG<=r.natDegree)
  {ABn width:ℕ} (hw:width<=3700) (tr:T j+J j<=ABn/\ABn<=T j+J j+width)
  (AHA:Bool):
  G2H (F AHA) (R AHA) D.f1 D.f0 h' f' r (S j*t) t dL (y j)
   (1048575+ix) (r.natDegree+t.natDegree) t.natDegree
   (if AHA then uxd D ℓ t u g MG width+ABn+8*MG-(7257940+2*BmP D)
    else uxd D ℓ t u g MG width) ABn:=by
  obtain ⟨A,AIv,hm,_,h₀,Bs8,AeD,p₀⟩:=q j hj
  obtain ⟨R₁,ACX,AdM,k₁,AlY⟩:=p j hj
  let c:=r.natDegree-(S j).natDegree
  have b:=(a.base j hj).2.1
  have e:(S j*t).natDegree+c=r.natDegree+t.natDegree:=by
   rw[natDegree_mul (a.base j hj).1 a.tn]
   unfold c
   omega
  refine ⟨c,_,T j,_,J j,e,dvd_mul_left _ _,p₀ AHA,AlY AHA,?_,tr.1⟩
  have l:=u6j a ok hw
  have K2:MG<=c:=by unfold c;omega
  clear * - tr hm h₀ ACX e l K2 de
  unfold DE7 at hm
  unfold Dax at l
  have pos:7257940+2*BmP D<=uxd D ℓ t u g MG width+ABn:=by clear * - l;omega
  cases AHA<;>norm_num<;>omega
include a ok q p in
theorem Se9 (de:δ<=2) (many:59000000000<=U.card):
  ∃ (V ALt:Finset K) (ABn width:ℕ),V⊆U/\73000000<=V.card/\
   U.card<=V.card+1200000/\ ALt⊆V/\ 140<=ALt.card/\
   7320620+BmP D+79<=ABn+CC2 D ℓ r t u g/\ABn<=12000000/\
   79<=width/\ width<=3700/\ (width<=80\/7320620+BmP D+64000<=ABn+CC2 D ℓ r t u g)/\
   ∀j∈V,(j∈ALt->T j+J j<=ABn)/\ABn<=T j+J j+width/\ T j+J j<=12000000:=by
  let b:=u4P D ℓ r t u g
  let k (j:K):=if T j+J j<b+64000 then (T j+J j-b)/80 else 800+(T j+J j-b-64000)/3701
  have n:7098680<=b:=(u6j a ok (le_refl 3700)).2.2.2
  have ex (j:K) (hj:j∈U):k j∈Finset.range 1430:=by
   have ht:=EHq a ok q p de hj
   rw[Finset.mem_range]
   unfold k
   split<;>omega
  let bucket (i:ℕ):=U.filter (fun j=>k j=i)
  let Qm:=(Finset.range 1430).filter fun i=>140<=(bucket i).card
  have UZ:Qm.Nonempty:=by
   by_contra no
   have h:∀i∈Finset.range 1430,(U.filter (fun j=>k j=i)).card<=139:=by
    intro i hi
    by_contra! hh
    exact no ⟨i,Finset.mem_filter.mpr ⟨hi,hh⟩⟩
   have c:=Finset.sum_le_sum h
   rw[<-Finset.card_eq_sum_card_fiberwise (s:=U) (t:=Finset.range 1430) (f:=k)
    (fun {j} hj=>ex j hj),Finset.sum_const,Finset.card_range,smul_eq_mul] at c
   omega
  obtain ⟨i,hi,AVb⟩:=Finset.exists_min_image Qm id UZ
  obtain ⟨hi,c⟩:=Finset.mem_filter.mp hi
  have l:=Finset.mem_range.mp hi
  let V:=U.filter (fun j=>i<=k j)
  have low:U.card<=V.card+1200000:=by
   have h:∀m∈Finset.range i,(U.filter (fun j=>k j=m)).card<=139:=by
    intro m hm
    replace hm:=Finset.mem_range.mp hm
    by_contra! hm'
    exact hm.not_ge (AVb m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hm'⟩))
   have inc:U\V⊆(Finset.range i).biUnion bucket:=by
    intro j hj
    obtain ⟨ju,jv⟩:=Finset.mem_sdiff.mp hj
    have lt:k j< i:=lt_of_not_ge (fun e=>jv (Finset.mem_filter.mpr ⟨ju,e⟩))
    exact Finset.mem_biUnion.mpr ⟨k j,Finset.mem_range.mpr lt,Finset.mem_filter.mpr ⟨ju,rfl⟩⟩
   have sum:=Finset.sum_le_sum h
   rw[Finset.sum_const,Finset.card_range,smul_eq_mul] at sum
   have card:=(Finset.card_le_card inc).trans (Finset.card_biUnion_le.trans sum)
   have:=Finset.card_sdiff_add_card_eq_card (show V⊆U from Finset.filter_subset _ _)
   omega
  have first:bucket i⊆V:=by
   intro j hj
   obtain ⟨ju,e⟩:=Finset.mem_filter.mp hj
   exact Finset.mem_filter.mpr ⟨ju,e.ge⟩
  have bu:b<=9135810:=by
   obtain ⟨j,hj⟩:=Finset.card_pos.mp (show 0<U.card by omega)
   exact le_trans (EHq a ok q p de hj).1 (EHq a ok q p de hj).2
  have floor:7320620+BmP D<=b+CC2 D ℓ r t u g:=by unfold b u4P;omega
  by_cases AWy:i<800
  .refine ⟨V,bucket i,b+80*i+79,80,Finset.filter_subset _ _,by omega,low,first,c,
      by omega,by omega,by decide,by decide,Or.inl le_rfl,?_⟩
   intro j hj
   obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
   obtain ⟨s,h⟩:=EHq a ok q p de hj
   unfold k at e
   refine ⟨?_,by split at e<;>omega,h.trans (by decide)⟩
   intro hj'
   have eq:=(Finset.mem_filter.mp hj').2
   unfold k at eq
   split at eq<;>omega
  refine ⟨V,bucket i,b+64000+3701*(i-800)+3700,3700,Finset.filter_subset _ _,by omega,low,first,c,
      by omega,by omega,by decide,le_rfl,Or.inr (by omega),?_⟩
  intro j hj
  obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
  obtain ⟨s,h⟩:=EHq a ok q p de hj
  unfold k at e
  refine ⟨?_,by split at e<;>omega,h.trans (by decide)⟩
  intro hj'
  have eq:=(Finset.mem_filter.mp hj').2
  unfold k at eq
  split at eq<;>omega
private theorem K4 (h w d c b top78:ℕ)
  (small:b≤10664) (hh:h≤8000000) (tr:h+79≤top78+d) (FXt:top78≤12000000) (low:79≤w)
  (LN:w≤80∨h+64000≤top78+d):
  ∃top78':ℕ,top78≤top78'∧h+79+4*b≤top78'+d+4*c∧top78'≤12000000∧
   (w≤80∨h+20000+4*b≤top78'+d+4*c)∧(top78'≤top78∨top78'+d+4*c≤h+4*b+w):=by
 refine ⟨max top78 (h+79+4*b-(d+4*c)),?_⟩
 omega
include a ok q p in
theorem O5X (de:δ<=2) (many:59000000000<=U.card):
  ∃ (V ALt:Finset K) (top78₀ width:ℕ),V⊆U/\73000000<=V.card/\
   U.card<=V.card+1200000/\ ALt⊆V/\ 140<=ALt.card/\
   7320620+BmP D+79<=top78₀+CC2 D ℓ r t u g/\
   7320620+BmP D+79+4*r.natDegree<=top78₀+CC2 D ℓ r t u g+4*MG/\top78₀<=12000000/\
   width<=3700/\ (width<=80\/7320620+BmP D+20000<=top78₀+CC2 D ℓ r t u g)/\
   (width<=80\/7320620+BmP D+20000+4*r.natDegree<=top78₀+CC2 D ℓ r t u g+4*MG)/\
   ∀j∈V,(j∈ALt->T j+J j<=top78₀)/\
     (top78₀<=T j+J j+width∨top78₀+CC2 D ℓ r t u g+4*MG<=7320620+BmP D+4*r.natDegree+width)/\ T j+J j<=12000000:=by
  obtain ⟨W,W₀,top78,width,sw,nw,almost,ss,small,tr,FXt,wl78,hw,LN,KX⟩:=Se9 a ok q p de many
  have hh:7320620+BmP D≤8000000:=by
   have ht:=ok.AUJ.thi
   unfold BmP
   clear * - ht
   omega
  obtain ⟨top78',low,AA0,Kw,BN9,pair⟩:=K4 _ _ _ MG _ _ ok.AUJ.blo hh tr FXt wl78 LN
  refine ⟨W,W₀,top78',width,sw,nw,almost,ss,small,le_trans tr (Nat.add_le_add_right low _),AA0,Kw,hw,?_,BN9,?_⟩
  .clear * - LN low
   omega
  intro j hj
  obtain ⟨l,r,c⟩:=KX j hj
  exact ⟨fun h=>(l h).trans low,pair.imp_left (fun h=>h.trans r),c⟩
include a ok q p in
theorem upo (de:δ<=2) {j:K} (hj:j∈U) (red:(S j).natDegree+MG<=r.natDegree)
  (APy:5*1479061+8*(MG+AB3)+8*(S j).natDegree<=
    5*((uff D (P j) (S j*t) t).card+DE7 D ℓ t)+8*r.natDegree)
  {ABn width T':ℕ} (hw:width<=3700) (tr:T j+J j<=T'/\(ABn<=T j+J j+width∨
    ABn+CC2 D ℓ r t u g+4*MG<=7320620+BmP D+4*r.natDegree+width))
  (AHA:Bool):
  G2I (MG+AB3) (F AHA) (R AHA) D.f1 D.f0 h' f' r (S j*t) t dL (y j)
   (1048575+ix) (r.natDegree+t.natDegree) t.natDegree
   (if AHA then uxd D ℓ t u g MG width+ABn+8*MG-(7257940+2*BmP D)
    else uxd D ℓ t u g MG width) T':=by
  obtain ⟨A,AIv,hm,hm73,h₀,Bs8,AeD,p₀⟩:=q j hj
  obtain ⟨R₁,ACX,AdM,k₁,AlY⟩:=p j hj
  let c:=r.natDegree-(S j).natDegree
  have b:=(a.base j hj).2.1
  have e:(S j*t).natDegree+c=r.natDegree+t.natDegree:=by
   rw[natDegree_mul (a.base j hj).1 a.tn]
   unfold c
   omega
  refine ⟨c,_,T j,_,J j,e,dvd_mul_left _ _,p₀ AHA,AlY AHA,?_,tr.1,?_⟩
  all_goals
   have l:=u6j a ok hw
   have K2:MG<=c:=by unfold c;omega
   have Bhe:c+(S j).natDegree=r.natDegree:=by unfold c;omega
   clear * - tr hm h₀ ACX e l K2 de APy Bhe hm73 AeD AdM
   unfold DE7 at hm APy AeD
   unfold CC2 at tr
   unfold Dax at l
   have pos:7257940+2*BmP D<=uxd D ℓ t u g MG width+ABn:=by clear * - l;omega
   cases AHA<;>norm_num<;>omega
end
end ugI
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
namespace vP.AAA.Reduced.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
section
include N NL in
theorem Si5 {ℓ AB3:ℕ} (x:Pin f w g P Az) {B:K->K[X]} (ch:A0K u g B) (tp:ube.uh7 (x.d u.z u.hz.mem).D v.t)
  (U:Finset K) (sub:U⊆u.V) (many:59000000000<=U.card)
  (inj:Set.InjOn u.ARB ↑U)
  (A E':K->K[X]) (C9c:∀y∈U,u.u6P y (A y) (E' y*v.t))
  (M G:K[X])
  (ct:AYY (x.d u.z u.hz.mem).D)
  (s:Ra (x.d u.z u.hz.mem).D)
  (k:∀i,(x.d u.z u.hz.mem).D.k i<=3)
  (a:udI (x.d u.z u.hz.mem).D U A E' (p.r u.z) v.t M G
    (uez.AKg v u.z) (DE7 (x.d u.z u.hz.mem).D ℓ v.t))
  (clean:∀y∈U,IsCoprime (E' y) (x.d u.z u.hz.mem).D.APd)
  (MG:ℕ) (red:∀y∈U,(E' y).natDegree+MG<=(p.r u.z).natDegree)
  (APy:let D:=(x.d u.z u.hz.mem).D
       ∀y∈U,5*1479061+8*(MG+AB3)+8*(E' y).natDegree<=
        5*((uff D (A y) (E' y*v.t) v.t).card+DE7 D ℓ v.t)+8*(p.r u.z).natDegree)
  (ok:DPb s (p.r u.z) v.t M (uez.AKg v u.z) MG ℓ AB3):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.ARB/\73000000<=V.card/\ U.card<=V.card+1200000/\
   ∃A g:Nd K,BmL d D.f1 D.f0 A g 1300 V/\g.natDegree<=8/\A.natDegree<=31:=by
  intro D
  have eq (y:K) (hy:y∈U):φ (A y)=φ (E' y*v.t)*u.ARB y:=
   (u.u93 (sub hy) (C9c y hy)).1
  have dy (y:K) (hy:y∈U):E(u.ARB y) D.f0=E(u.ARB y) D.f1*d.d1 (u.ARB y):=
   u.FpU N x (sub hy)
  have ne:U.Nonempty:=Finset.card_pos.mp (lt_of_lt_of_le (by decide) many)
  obtain ⟨F,T,AF5,f⟩:=MyB NL N a ct s k clean u.ARB eq dy
  obtain ⟨δ,h',f',R,J,de,c₁,view,top⟩:=LqR NL N a ok.AAS ct ne u.ARB eq dy
  obtain ⟨W,W₀,ABn,width,sw,nw,almost,ss,small,tr,tr₁,FXt,hw,LN,band₁,KX⟩:=O5X a ok f top de many
  have m:(W.image u.ARB).card=W.card:=Finset.card_image_of_injOn (inj.mono (show (↑W:Set K)⊆↑U from sw))
  have b:=ok.AUJ.blo
  obtain ⟨AeD,AdM,dl,_⟩:=u6j a ok hw
  have tax:=LqU a ok tr₁ hw band₁ de AF5 c₁
  have time:7257940+2*BmP D+(Dax D ℓ v.t M G+width)<=ABn+255000:=by
   have gd:=natDegree_le_of_dvd a.gt a.tn
   have tm:=And.intro ok.FGb ok.time
   dsimp only[D]
   clear * - tm tr AeD gd hw LN
   unfold Dax
   unfold CC2 at tr LN
   omega
  have n₀:140<=(W₀.image u.ARB).card:=by
    rw[Finset.card_image_of_injOn (inj.mono (show (↑W₀:Set K)⊆↑U from ss.trans sw))]
    exact small
  let bill71 (y:K):=max ABn (T y+J y)
  have APg:=fun (y:K) (hy:y∈W)=>upo a ok f top de (sw hy) (red y (sw hy)) (APy y (sw hy)) hw
    (show T y+J y<=bill71 y/\(ABn<=T y+J y+width∨
      ABn+CC2 D ℓ (p.r u.z) v.t M G+4*MG<=7320620+BmP D+4*(p.r u.z).natDegree+width) from
      ⟨le_max_right _ _,(KX y hy).2.1⟩)
  have smallBill71 (y:K) (hy:y∈W) (hy':y∈W₀):bill71 y=ABn:=max_eq_left ((KX y hy).1 hy')
  have topBill71 (y:K) (hy:y∈W):bill71 y<=12000000:=max_le FXt (KX y hy).2.2
  obtain ⟨V,sv,nv,result⟩:=u.S1z N NL (MG:=MG) x ch tp W (sw.trans sub)
   (lt_of_lt_of_le (by decide) (nw.trans_eq m.symm)) W₀ ss n₀ A (fun j=>E' j*v.t) (fun y hy=>C9c y (sw hy))
   (fun y hy=>by
    have small:=red y (sw hy)
    have prod:=natDegree_mul_le (p:=E' y) (q:=v.t)
    omega)
   δ (by omega) h' f' view (b.trans (le_trans (show 10664<=1048575 by decide) (Nat.le_add_right _ _))) (F false) (F true) (R false) (R true)
   (BmP D) (uxd D ℓ v.t M G MG width) ABn (Dax D ℓ v.t M G+width)
   ok.AUJ AeD ((Nat.le_add_right _ (6*MG)).trans_eq AdM.symm) dl time FXt (by
     have gd:=natDegree_le_of_dvd a.gt a.tn
     have tm:=And.intro ok.FGb ok.time
     try dsimp only[D]
     clear * - gd tm tr AeD de
     unfold CC2 at tr
     omega) tax
   (fun y hy=>⟨bill71 y,smallBill71 y hy,topBill71 y hy,by simpa only [Bool.false_eq_true,ite_false] using APg y hy false⟩)
   (fun y hy=>⟨bill71 y,smallBill71 y hy,topBill71 y hy,by simpa only [ite_true] using APg y hy true⟩)
  have sz:73000000<=V.card:=(nw.trans_eq m.symm).trans nv
  exact ⟨V,sv.trans (Finset.image_mono _ sw),sz,by omega,result⟩
end
section
end
end vP.AAA.Reduced.Equiv
section
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
section
def jJ (i:I):L:=ι (BinaryIRSProfile.domain i)
def LJy (D:Mt) (A B:L[X]):=
  Finset.univ.filter (fun i:I=>A.eval (jJ i)=ι (D.y i)*B.eval (jJ i))
def FnI (D:Mt) (T:K[X]) (A B:L[X]) (ℓ:ℕ:=D.n0):Prop:=
  1476660<=(LJy D A B \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+YX D T
theorem Flb:Function.Injective jJ:=fun _ _ h=>
  BinaryIRSProfile.domain.injective ((ι).injective h)
theorem shrink {ℓ:ℕ} {p q A B c T:K[X]} (D:Mt)
  (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q LY)
  (many:1476660<=(uff D p (q*T) T \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+YX D T):
  FnI D T (A.map ι) (B.map ι) ℓ:=by
  have sub:uff D p (q*T) T⊆LJy D (A.map ι) (B.map ι):=by
   intro i hi
   obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hi
   have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
     rw[eval_mul];exact mul_ne_zero (usH unit i) tn
   rw[qb,eval_mul] at n
   rw[pa,qb,eval_mul,eval_mul,<-mul_assoc,mul_comm (D.y i),mul_assoc] at a
   apply Finset.mem_filter.mpr
   refine ⟨m,?_⟩
   rw[jJ,eval_map_apply,eval_map_apply,<-map_mul]
   exact congrArg ι (mul_left_cancel₀ (left_ne_zero_of_mul n) a)
  unfold FnI
  refine le_trans many (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card ?_) _) _)
  intro i hi
  exact Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩
end
section
include N NL in
theorem Iix {h f A g:Nd K} {y:RatK} {p q:K[X]}
  (qn:q≠0) (eq:φ p=φ q*y)
  (dy:E(y) f=E(y) h*d.d1 y)
  (ok:E(y) g≠0/\E(y) A=(E(y) g)^2*(E(y) h)^3*d.d2 y):
  let r:=ψ (μ p)/ψ (μ q)
  r=BU8 K L y/\
  V(r) (g.map μ)≠0/\
  V(r) (f.map μ)=V(r) (h.map μ)*dL.d1 r/\
  V(r) (A.map μ)=(V(r) (g.map μ))^2*(V(r) (h.map μ))^3*dL.d2 r:=by
  intro r
  have n:φ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] RatK)).mpr qn
  have e:r=BU8 K L y:=by
   unfold r
   rw[<-unS,<-unS,<-map_div₀,eq,mul_div_cancel_left₀ _ n]
  obtain ⟨AdM,Af5⟩:=F9N N NL y
  rw[e,<-urU,<-urU,<-urU,<-urU,<-AdM,<-Af5,ok.2,dy]
  simp only[map_mul,map_pow]
  exact ⟨trivial,(_root_.map_ne_zero _).mpr ok.1,trivial,trivial⟩
end
end ugi
end
namespace vP.AAA.Reduced.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open ugi
section
theorem PdA {ℓ:ℕ} {U:Finset K} {M:K[X]}
  (pr:ugW D U u.ASr p.r (p.r u.z) v.t M
     (uez.AKg v u.z) (2401+D.n0+YX D v.t))
  (AA0:∀y∈U,1476660<=(uff D (u.ASr y) (p.r y*v.t) v.t \
      (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+YX D v.t)
  (sub:U⊆u.V) {y:K} (hy:y∈U) (limit:ℕ)
  (MG:limit<=(EuclideanDomain.gcd (p.r y) (u.ASr y)).natDegree):
  ∃A B:K[X],IsCoprime A B/\B≠0/\φ A=φ B*u.ARB y/\
    A.natDegree<=1048575+uez.AKg v u.z+B.natDegree/\
    B.natDegree+limit<=(p.r u.z).natDegree+v.t.natDegree/\
    FnI D v.t (A.map ι) (B.map ι) ℓ/\
    ∃c:K[X],IsCoprime (p.r u.z) c/\u.ASr y=c*A/\p.r y*v.t=c*B:=by
  obtain ⟨A,B,c,pa,qb,cp⟩:=uc3.F9n (u.ASr y) (u.denom y) (u.dn (sub hy))
  have n:=u.dn (sub hy)
  rw[qb] at n
  have r:=pr.base y hy
  have k:IsCoprime (p.r u.z) c:=
   (r.2.2.2.2.2.symm.mul_right pr.rt).of_isCoprime_of_dvd_right ⟨_,qb⟩
  obtain ⟨eq,bn,ad⟩:=u.u93 (sub hy) ⟨c,left_ne_zero_of_mul n,k,pa,qb⟩
  refine ⟨A,B,cp,bn,eq,ad,?_,shrink D pa qb r.2.2.1 (AA0 y hy),c,k,pa,qb⟩
  have b:=u.u2I (sub hy)
  rw[qb,natDegree_mul (left_ne_zero_of_mul n) bn] at b
  let h:=EuclideanDomain.gcd (p.r y) (u.ASr y)
  have ha:h∣c*A:=by rw[<-pa];exact EuclideanDomain.gcd_dvd_right _ _
  have hb:h∣c*B:=by rw[<-qb,denom];exact dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _
  have hc:h∣c:=by
   obtain ⟨a,b,eq⟩:=cp
   have k:=dvd_add (dvd_mul_of_dvd_right ha a) (dvd_mul_of_dvd_right hb b)
   rwa [show a*(c*A)+b*(c*B)=c*(a*A+b*B) by ring,eq,mul_one] at k
  have lim:=MG.trans (natDegree_le_of_dvd hc (left_ne_zero_of_mul n))
  omega
end
end vP.AAA.Reduced.Equiv
section
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
def target (D:Mt):L->L:=Function.extend jJ (fun i=>ι (D.y i)) (fun _=>0)
theorem target_eq (D:Mt) (i:I):target D (jJ i)=ι (D.y i):=Flb.extend_apply _ _ _
end ugi
end
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlockDarbouxPushSignal51
section UnitBlockDarbouxVertFiber51
section
section
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open A6Z
variable {h f A B g p:L[X][X]}
section
theorem SfY (a b c u v z:L[X]) (p:u^2=(a*c).derivative)
  (q:v^2=(a*b).derivative) (r:z^2=(b*c).derivative) (n:u^2+v*z≠0):
  ∃t:L[X],t≠0/\∃m l:L[X][X],C t=Uu a b c*m+ABp (Uu a b c)*l:=by
  have e (x y s:L[X]) (a:s^2=(x*y).derivative):
    (C s:L[X][X])^2=C x*C y.derivative-C x.derivative*C y:=by
   rw[<-map_pow,a,derivative_mul,map_add,map_mul,map_mul,CharTwo.sub_eq_add,add_comm]
  have p':=e a c u p
  have q':=e a b v q
  have r':=e b c z r
  let T:L[X][X]:=C u^2-C v^2*X^2
  refine ⟨(u^2+v*z)*(u^2-v*z),mul_ne_zero n (by rw[CharTwo.sub_eq_add];exact n),
   C b.derivative*C v^2-C a.derivative*T,C a*T-C b*C v^2,?_⟩
  rw[GTC,map_mul,map_add,map_sub,map_pow,map_mul]
  rw[show (C u^2+C v*C z)*(C u^2-C v*C z)=
    (C u^2)^2-(C v:L[X][X])^2*C z^2 by ring]
  unfold T Uu
  rw[p',q',r']
  ring
end
section
theorem SgH (a b c:L[X]):
  hasseDeriv 2 (Uu a b c)=C b:=by
  rw[Uu,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,map_add,map_add,
    hasseDeriv_monomial,hasseDeriv_monomial,hasseDeriv_C _ _ (by decide),
    CharTwo.natCast_eq_mod (Nat.choose 4 2),show Nat.choose 4 2%2=0 by decide,
    Nat.cast_zero,zero_mul,monomial_zero_right,zero_add,add_zero,show Nat.choose 2 2=1 by decide,Nat.cast_one,one_mul]
  rfl
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
section
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'->L[X]}
section
def Bmr:Finset L:=Finset.univ.image jJ
theorem Eq7 {W:Finset L} (inc:Bmr⊆W) (a:Option L->ℝ)
  (an:a none=0) (off:∀x,(¬∃i,jJ i=x)->a (some x)=0):
  ∑x∈AB9 W,a x=∑i,a (some (jJ i)):=by
  rw[AB9,Finset.sum_insert (by simp),an,zero_add,Finset.sum_image (show Function.Injective (some:L->Option L) from fun _ _ h=>Option.some.inj h).injOn]
  have e:∑x∈Bmr,a (some x)=∑x∈W,a (some x):=by
   apply Finset.sum_subset inc
   intro x _ no
   apply off
   rintro ⟨i,rfl⟩
   exact no (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw[<-e,Bmr,Finset.sum_image Flb.injOn]
end
section
def CqW (D:Mt) (i:I):ℕ:=if 2<=D.k i then 1 else 0
def marks (D:Mt):L->ℕ:=Function.extend jJ (CqW D) (fun _=>0)
def C6H (D:Mt) (T:K[X]) (i:I):ℕ:=
 if 2<=D.k i\/D.k i=1/\T.eval (BinaryIRSProfile.domain i)≠0 then 1 else 0
def A7O (D:Mt) (T:K[X]):L->ℕ:=
 Function.extend jJ (C6H D T) (fun _=>0)
theorem u0n (D:Mt) (T:K[X]) (i:I):
  A7O D T (jJ i)=C6H D T i:=Flb.extend_apply _ _ _
theorem u7v (D:Mt) (T:K[X]) {x:L} (no:¬∃i,jJ i=x):
  A7O D T x=0:=Function.extend_apply' _ _ _ no
theorem CxF (D:Mt) (i:I):marks D (jJ i)=CqW D i:=Flb.extend_apply _ _ _
theorem EGn (D:Mt) {x:L} (no:¬∃i,jJ i=x):marks D x=0:=
  Function.extend_apply' _ _ _ no
end
section
def token (D:Mt):Option L->ℕ
 | none=>0
 | some x=>marks D x
theorem FmE (D:Mt) (x:Option L):token D x<=1:=by
  cases x with
  | none=>exact Nat.zero_le _
  | some x=>
   rw[token]
   by_cases c:∃i,jJ i=x
   .obtain ⟨i,rfl⟩:=c
    rw[CxF,CqW]
    split<;>omega
   rw[EGn D c];omega
end
end ugi
end
namespace vP.AAA.Reduced.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open ugi
section
end
end vP.AAA.Reduced.Equiv
section
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
section
variable {s:Ra D}
theorem O8o (t:Yx s):t.p^2+t.q*t.r≠0:=by
  rw[t.ck]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (uiH s) (pow_ne_zero _ (udS _)))
   (pow_ne_zero _ (udS _))) t.cn
theorem O1e (t:Yx s):
  ∃v:K[X],v≠0/\∃m l:Nd K,C v=D.f1*m+ABp D.f1*l:=by
  rw[u7q]
  exact SfY _ _ _ _ _ _ t.p2 t.q2 t.r2 (O8o t)
theorem LXQ (t:Yx s):∃b:K[X],b≠0/\hasseDeriv 2 D.f1=C b:=by
  refine ⟨D.gj 1,?_,by rw[u7q,SgH]⟩
  intro z
  apply pow_ne_zero 2 t.qn
  rw[t.q2,z,mul_zero,derivative_zero]
theorem LXS (t:Yx s) (ct:AYY D)
  {V:Finset RatK} {A a:Nd K} {e:ℕ}
  (j:BmL d D.f1 D.f0 A a 1300 V) (bd:A.natDegree<=e):
  resultant (D.f1.map μ) (A.map μ) 4 e≠0:=by
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have hd:(D.f1.map μ).natDegree=4:=ct.hc
  have fd:(D.f0.map μ).natDegree<=5:=ct.fc
  have rn:resultant (D.f0.map μ) (D.f1.map μ) 5 4≠0:=ct.rn
  rw[natDegree_map_eq_of_injective mi] at hd fd
  rw[resultant_map_map,_root_.map_ne_zero_iff μ mi] at rn ⊢
  exact Oso j.oI j.rel (O1e t) (LXQ t) hd fd rn bd
end
section
variable {T:K[X]} {ι':Type} {R S':ι'->L[X]}
section
structure AmD (D:Mt) (T:K[X]) (ix b:ℕ) (dL:AEP (FractionRing L[X]))
  (a A:Nd L) where
  ABT:Finset K
  n:70000000<=ABT.card
  P:(↥ABT)->L[X]
  Q:(↥ABT)->L[X]
  PI:Ghr (1048575+ix) (cost D) a A
  frame:Push.Frame (1048575+ix) PI.G (4*(1048575+ix)+cost D) PI.J PI.e
   a (D.f1.map μ) A P Q
  qd:∀i,(Q i).natDegree<=b+T.natDegree
  eq:∀i,let y:=ψ (P i)/ψ (Q i)
     V(y) (D.f0.map μ)=V(y) (D.f1.map μ)*dL.d1 y/\
     V(y) A=(V(y) a)^2*(V(y) (D.f1.map μ))^3*dL.d2 y
  AwU:∀i,FnI D T (P i) (Q i)
  clean:∀i,FHZ (D.f1.map μ) a (μ T) (Q i)
  tn:T≠0
  ct:AYY D
  Kw:∀i,D.k i<=3
  LKy:PI.e=14->∃Q:L[X],A.coeff 14=Q^2
end
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
section
def W:Finset L:=Bmr ∪ (μ (D.gj 2)).roots.toFinset ∪ (μ T).roots.toFinset ∪ (a.coeff 0).roots.toFinset ∪
  Finset.univ.biUnion (fun i=>(Push.form h₀ 4 (t.P i) (t.Q i)).roots.toFinset)
theorem inc:Bmr⊆t.W:=by intro x h;simp[W,h]
theorem SN0:(μ (D.gj 2)).roots.toFinset⊆t.W:=by intro x h;simp only[W,Finset.mem_union];tauto
theorem ig:(a.coeff 0).roots.toFinset⊆t.W:=by intro x h;simp only[W,Finset.mem_union];tauto
theorem ih (i:↥t.ABT):(Push.form h₀ 4 (t.P i) (t.Q i)).roots.toFinset⊆t.W:=by
  intro x h
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
include NL in
theorem raw (x:Option L) (i:↥t.ABT):
  X^(3*AhP W₀ H₀ 4 h₀ t.P t.Q x i+2*Ayc W₀ t.PI.G a x)∣
  X^(2*A51 (μ T) x)*Push.form (AHN W₀ t.PI.J A x) t.PI.e
   (up W₀ t.P t.Q x i) (dn t.Q x i):=by
  have c:μ T≠0:=by exact (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr t.tn
  have r:=t.frame.Auc.OY2 NL t.frame.hd.le (fun i=>(t.eq i).2) (μ T) c t.clean
   t.PI.low t.frame.hc t.PI.ge t.frame.fn x i
  rw[t.frame.var_eq] at r
  exact r
end
section
theorem Ogo {ι':Type} [Fintype ι'] (k:ι'->ℕ)
  (n:Fintype.card ι'=2097152):
  let a:ℝ:=(Finset.univ.filter (fun i=>k i=0)).card
  let b:ℝ:=(Finset.univ.filter (fun i=>k i=1)).card
  ∑i:ι',(↑(if 2<=k i then (1:ℕ) else 0):ℝ)=2097152-a-b:=by
  intro a b
  have e (i:ι'):(↑(if 2<=k i then (1:ℕ) else 0):ℝ)=(1:ℝ)-(if k i=0 then (1:ℝ) else 0)-
     (if k i=1 then (1:ℝ) else 0):=by
   split_ifs<;>norm_num<;>omega
  simp_rw[e]
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib,<-Finset.sum_filter,<-Finset.sum_filter]
  simp only[Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul]
  change (↑(2097152:ℕ):ℝ)*1-a*1-b*1=_
  rw[show (↑(2097152:ℕ):ℝ)=2097152 by norm_num]
  ring
theorem HTM:(∑x∈AB9 t.W,(token D x:ℝ))=2097152-(D.n0:ℝ)-D.n1:=by
  rw[Eq7 t.inc _ (by rw[token,Nat.cast_zero]) (fun x n=>by simp[token,EGn D n])]
  simp_rw[token,CxF]
  unfold n0 n1
  exact Ogo D.k BinaryIRSProfile.card_index
theorem GZN:(∑x∈AB9 t.W,(Ayc W₀ t.PI.G a x:ℝ))=(t.PI.G:ℝ):=
  t.frame.GZN t.W t.ig
theorem LYl:(∑x∈AB9 t.W,∑i,(AhP W₀ H₀ 4 h₀ t.P t.Q x i:ℝ))=CHP H₀ 4 t.Q:=
  t.frame.Dnw.Ha4 t.W t.ih
theorem HUx:(∑x∈AB9 t.W,(CW7 W₀ H₀ t.PI.J t.PI.e h₀ A x:ℝ))<=
  (t.PI.e:ℝ)*(H₀:ℕ)+4*t.PI.J-4*t.PI.e*(W₀:ℕ):=
  t.frame.HUx t.W
theorem LYm:(∑i,((t.Q i).natDegree:ℝ))<=
   (Fintype.card (↥t.ABT):ℝ)*((b:ℝ)+T.natDegree):=by
  have e:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>t.qd i
  rw[Finset.sum_const,Finset.card_univ,smul_eq_mul] at e
  exact_mod_cast e
end
end AmD
end
end ugi
end
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucn ucD ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:AEP (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:Nd L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
include N in
theorem Ofj (hd:h.natDegree<=4) (fd:f.natDegree<=5)
  (x:L) (qn:Q.eval x≠0) (hy:h.map (evalRingHom x)=0)
  (eq:V(φ P/φ Q) f=V(φ P/φ Q) h*d.d1 (φ P/φ Q)):
  (f.map (evalRingHom x)).eval (P.eval x/Q.eval x)=0:=by
  have hn:Q≠0:=by intro z;rw[z,eval_zero] at qn;contradiction
  have K6:φ Q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr hn
  have ye:φ Q*(φ P/φ Q)=φ P:=mul_div_cancel₀ _ K6
  have r:form f 5 P Q*Q+form h 4 P Q*hasseDeriv 1 Q*P=
   form h 4 P Q*Q*hasseDeriv 1 P:=by
   apply IsFractionRing.injective L[X] E
   have der:=congrArg d.d1 ye
   rw[d.m1,N.ApW,N.ApW] at der
   simp only[map_add,map_mul,CWz h 4 hd hn ye,CWz f 5 fd hn ye,eq]
   linear_combination (φ Q^5*V(φ P/φ Q) h)*der-(φ Q^4*V(φ P/φ Q) h*φ (hasseDeriv 1 Q))*ye
  have hn':evalRingHom x (form h 4 P Q)=0:=by
   rw[B1A,hy];simp[form]
  have APg:=congrArg (evalRingHom x) r
  rw[map_add,map_mul,map_mul,map_mul,map_mul,map_mul,hn',zero_mul,zero_mul,zero_mul,zero_mul,add_zero] at APg
  rw[B1A,C6B _ _ _ _ (show evalRingHom x Q≠0 from qn)
     (natDegree_map_le.trans fd)] at APg
  exact (mul_eq_zero.mp ((mul_eq_zero.mp APg).resolve_right qn)).resolve_left (pow_ne_zero _ qn)
omit [CharP L 2] in
theorem IDr (x:L) (p:Nd L):
  (p.map (AHX x)).map (evalRingHom 0)=p.map (evalRingHom x):=by
  apply Polynomial.ext
  intro i
  simp only[coeff_map,coe_evalRingHom]
  exact (show (taylor x (p.coeff i)).eval 0=_ by rw[<-coeff_zero_eq_eval_zero,taylor_coeff_zero])
theorem triple (x α:L) (p:Nd L) (a:AE8 (VZ x α p) 3):
  (X-C α)^3∣p.map (evalRingHom x):=by
  have e:taylor α (p.map (evalRingHom x))=(VZ x α p).map (evalRingHom 0):=by
   rw[VZ,Dzs,map_comp,Polynomial.map_add,map_C,map_X,coe_evalRingHom,eval_C,
     IDr,taylor_apply,add_comm]
  rw[<-uqU,e]
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw[coeff_map,coe_evalRingHom,<-coeff_zero_eq_eval_zero]
  exact a 0 i (by omega)
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
end UnitBlockDarbouxVertFiber51
section UnitBlockDarbouxVertEarth51
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open Wz ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:Ra D} {t:K[X]}
open ucD.uc3 Wz.vP.AAA.Reduced.uez
attribute [local irreducible] uhK
open Yx.AUq.ATM.AeS
theorem STY (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D t) (oI:Brs D t) (ct:ucD.AYY D)
  (nodes:∀i:I,D.k i=1->t.eval (BinaryIRSProfile.domain i)=0->Nonempty (Brj D t (X-C (BinaryIRSProfile.domain i))))
  {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
  (rt:IsCoprime r t) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2):
  12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+10*D.n3+(off s).card+
   5*(YX D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=(f.E.natDegree:ℤ)+2*f.C0.natDegree:=by
 obtain ⟨A,at',ae,vd⟩:=IcG f fc tp oI ct nodes
 let h:=EuclideanDomain.gcd t (D.gj 0)
 have ht:h∣t:=EuclideanDomain.gcd_dvd_left _ _
 have p:=HSv r cp
 have q:=HSv t (Fk5 tp)
 have nn:h≠0:=ne_zero_of_dvd_ne_zero tp.tn ht
 have r1:IsCoprime (r^12*U^7) t:=rt.pow_left.mul_left
  (rt.pow_left.of_isCoprime_of_dvd_left ur).pow_left
 have r2:IsCoprime (r^12*U^7) (t^18*h^5*(loc A)^5):=
  (r1.pow_right.mul_right (r1.of_isCoprime_of_dvd_right ht).pow_right).mul_right (r1.of_isCoprime_of_dvd_right at').pow_right
 have r3:IsCoprime (r^12*U^7*(t^18*h^5*(loc A)^5)) (loc (Bj6 D)):=
  (p.pow_left.mul_left (p.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
   ((q.pow_left.mul_left (q.of_isCoprime_of_dvd_left ht).pow_left).mul_left (q.of_isCoprime_of_dvd_left at').pow_left)
 have div:=r3.pow_right.mul_dvd (r2.mul_dvd d vd) (EGh f)
 let o:=off s \ Bj6 D
 have K3:loc o∣loc (ugY D):=
  vP.AAA.site_dvd s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.1⟩)
 have no:loc o∣f.E:=by
  refine dvd_trans ?_ (u1a.Eq6 f)
  rw[<-pow_one (loc o)]
  apply umV
  intro i hi
  rw[pow_one]
  exact BYm i _ (Finset.mem_sdiff.mp hi).1
 have np:IsCoprime (loc (Bj6 D)) (loc o):=by
  apply u1a.Ohz
  intro i hi
  unfold loc
  rw[eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw[eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (fun e=>(Finset.mem_sdiff.mp hi).2
   ((BinaryIRSProfile.domain.injective e).symm ▸ hj))
 have p':=cp.of_isCoprime_of_dvd_right K3
 have q':=(Fk5 tp).of_isCoprime_of_dvd_right K3
 have r4:IsCoprime (r^12*U^7*(t^18*h^5*(loc A)^5)) (loc o):=
  (p'.pow_left.mul_left (p'.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
   ((q'.pow_left.mul_left (q'.of_isCoprime_of_dvd_left ht).pow_left).mul_left (q'.of_isCoprime_of_dvd_left at').pow_left)
 have div2:=(r4.mul_left np.pow_left).mul_dvd div (dvd_mul_of_dvd_left no _)
 have MO:=natDegree_le_of_dvd div2 (mul_ne_zero f.en (pow_ne_zero _ f.cn))
 have a:=mul_ne_zero (pow_ne_zero 12 rn) (pow_ne_zero 7 un)
 have b:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 nn)
 have c:=mul_ne_zero b (pow_ne_zero 5 (udS A))
 rw[natDegree_mul (mul_ne_zero (mul_ne_zero a c) (pow_ne_zero _ (udS _))) (udS _),AXZ,
   natDegree_mul (mul_ne_zero a c) (pow_ne_zero _ (udS _)),natDegree_mul a c,natDegree_mul b (pow_ne_zero _ (udS A)),
  natDegree_mul (pow_ne_zero _ rn) (pow_ne_zero _ un),natDegree_mul (pow_ne_zero _ tp.tn) (pow_ne_zero _ nn),
  natDegree_mul f.en (pow_ne_zero _ f.cn),natDegree_pow,natDegree_pow,natDegree_pow,
  natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,AXZ,AXZ] at MO
 have pe:(Bj6 D).card=D.n3:=by unfold Bj6 n3;congr 1
 rw[pe,ae] at MO
 have many:(off s).card<=o.card+(Bj6 D).card:=Finset.card_le_card_sdiff_add_card
 rw[pe] at many
 unfold h at MO
 omega
theorem Mrh (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D t) (oI:Brs D t) (ct:ucD.AYY D)
  (nodes:∀i:I,D.k i=1->t.eval (BinaryIRSProfile.domain i)=0->Nonempty (Brj D t (X-C (BinaryIRSProfile.domain i))))
  {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
  (rt:IsCoprime r t) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) {ix:ℕ} (H:uj3 D ix) (M:uro D ix):
  12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*ix+2*uhK D ix+10*D.n3+(off s).card+
   5*(YX D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 have a:=STY f fc tp oI ct nodes rn un ur rt cp d
 have b:=M3g f H M
 omega
end
end uhr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucn ucD ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:AEP (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:Nd L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
theorem RjB (p q:Nd L) (hp:AE8 q 5)
  (hu:AE8 (AqW p q) 7):AE8 p 3:=by
  intro i j ij
  have e:=hu (i+1) j (by omega)
  rw[AqW,coeff_add,coeff_C_mul,coeff_add,coeff_X_mul] at e
  rcases j with _|k
  .simpa only [coeff_X_mul_zero,coeff_zero,add_zero] using e
  rw[coeff_X_mul,hp _ _ (by omega),add_zero] at e
  exact e
theorem Ony (x:L) (p q:Nd L) (r:ℕ) (u:Nd L)
  (eq:p.map (AHX x)=C (X^(r+1))*u)
  (odd:∀j:ℕ,p.coeff (2*j+1)=0)
  (d:∀j:ℕ,q.coeff (2*j+1)=(p.coeff (2*j)).derivative):
  (q.map (evalRingHom x)).derivative=(if r=0 then u.map (evalRingHom 0) else 0):=by
  apply Polynomial.ext
  intro j
  rw[coeff_derivative,coeff_map]
  rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
  .rw[<-two_mul] at e
   subst j
   rw[d,coe_evalRingHom,Nat.cast_mul,Nat.cast_two,
    CharTwo.two_eq_zero (R:=L),zero_mul,zero_add,mul_one]
   have h:=congrArg (fun z:Nd L=>z.coeff (2*k)) eq
   simp only[coeff_map,coeff_C_mul] at h
   change taylor x (p.coeff (2*k))=_ at h
   rw[<-taylor_coeff_zero,taylor_derivative,h,coeff_derivative]
   simp only[zero_add,Nat.cast_zero,mul_one]
   split
   .rename_i r0
    rw[r0,pow_one,coeff_X_mul,coeff_map,coe_evalRingHom,coeff_zero_eq_eval_zero]
   rename_i ne
   rw[coeff_zero]
   exact X_pow_dvd_iff.mp (dvd_mul_right (X^(r+1)) (u.coeff (2*k))) 1 (by omega)
  .subst j
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one,CharTwo.two_eq_zero,
    zero_mul,zero_add,show (1:L)+1=0 from CharTwo.add_self_eq_zero _,mul_zero]
   split
   .have h:=congrArg (fun z:Nd L=>z.coeff (2*k+1)) eq
    simp only[coeff_map,coeff_C_mul,odd,map_zero] at h
    have t:u.coeff (2*k+1)=0:=(mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ X_ne_zero)
    rw[coeff_map,t,map_zero]
   rw[coeff_zero]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'->L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
include NL in
theorem CiX (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0)
  (j:I) (kj:2<=D.k j) {r:ℕ} {u:Nd L}
  (C1O:AHN W₀ H₀ h₀ (some (jJ j))=C (X^(r+1))*u):
  ∃BPi:L[X],BPi≠0/\BPi.natDegree<=5/\(X-C (ι (D.y j)))^3∣BPi/\
   (r=0->BPi.derivative=u.map (evalRingHom 0))/\(r≠0->BPi.derivative=0)/\
   ∃y:↥t.ABT->L,∀i,
    (up W₀ t.P t.Q (some (jJ j)) i).eval 0=y i*(dn t.Q (some (jJ j)) i).eval 0/\
    (dn t.Q (some (jJ j)) i).eval 0≠0/\BPi.eval (y i)=0:=by
  let f:=D.f0.map μ
  let x:=jJ j
  let α:=ι (D.y j)
  have hp:(h₀).map (AHX x)=C (X^(r+1))*u:=C1O
  have hy:(h₀).map (evalRingHom x)=0:=by
   rw[<-IDr,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow (Nat.succ_ne_zero r),C_0,zero_mul]
  have flat (p:Nd L):residue (VZ x 0 p)=p.map (evalRingHom x):=by
   rw[VZ,Dzs,C_0,C_0,zero_add,comp_X]
   exact IDr x p
  have e:f.map (evalRingHom x)≠0:=by
   have m:=t.ct.prim x
   rw[flat,flat] at m
   exact m.resolve_right (not_not.mpr hy)
  have b:AE8 (VZ x α f) 3:=by
   by_cases k:D.k j=2
   .exact (t.ct.two j k).2.1
   have l:=t.Kw j
   have z:=t.ct.three j (by omega)
   exact RjB _ _ z.1 z.2.2
  have l:=Ony x h₀ f r u hp (fun z=>(ug1.native D z).2.2)
    (fun z=>(ug1.native D z).1)
  refine ⟨_,e,natDegree_map_le.trans t.ct.fc,triple x α f b,
    fun y=>by rw[l,if_pos y],fun y=>by rw[l,if_neg y],?_⟩
  have tc:(μ T).eval x≠0:=by
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
   rw[eval_map_apply]
   exact (_root_.map_ne_zero_iff ι (ι).injective).mpr (clear j kj)
  have nh:((h₀).coeff 4).eval x=0:=by
   have k:=congrArg (fun q:L[X]=>q.coeff 4) hy
   simpa only [coeff_map,coe_evalRingHom,coeff_zero] using k
  refine ⟨fun i=>(t.P i).eval x/(t.Q i).eval x,fun i=>?_⟩
  have qn:(t.Q i).eval x≠0:=by
   obtain ⟨R,br,_,_,cp⟩:=t.clean i
   have rn:R.eval x≠0:=(EqD cp x).resolve_right (by rw[eval_mul,nh,zero_mul];simp)
   have bz:(R*μ T).eval x≠0:=by rw[eval_mul];exact mul_ne_zero rn tc
   obtain ⟨m,hm⟩:=br
   rw[hm,eval_mul] at bz
   exact left_ne_zero_of_mul bz
  have z (P:L[X]):eval 0 (uni 0 P (some x))=P.eval x:=by
   change eval 0 (taylor x P)=_
   rw[<-coeff_zero_eq_eval_zero,taylor_coeff_zero]
  refine ⟨(z (t.P i)).trans ?_,(z _).symm ▸ qn,Ofj NL t.ct.hc.le t.ct.fc x qn hy (t.eq i).1⟩
  change (t.P i).eval x=_*eval 0 (uni 0 (t.Q i) (some x))
  rw[z,div_mul_cancel₀ _ qn]
end AmD
noncomputable section
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
theorem IED:
  let p:=Axz t.P t.Q (target D) (A7O D T)
  (∑x∈AB9 t.W,∑i,∑j,B9F W₀ t.PI.G H₀ a h₀ t.P t.Q p (token D) x i j)<=
  3*CHP H₀ 4 t.Q+2*(Fintype.card (↥t.ABT):ℝ)*t.PI.G+
    2*ByN t.W p+(Fintype.card (↥t.ABT):ℝ)*(2097152-(D.n0:ℝ)-D.n1)+Dbf W₀ t.Q:=by
  intro p
  have e:=t.frame.IED t.W t.ig t.ih p (token D)
  rwa [t.HTM] at e
end AmD
end
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'->L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
section
def CUK (j:I):K[X]→+*L[X]:=(AHX (jJ j)).comp μ
theorem uxO (j:I) (m:ℕ) (u:K[X]):
  X^m∣CUK j u↔(X-C (BinaryIRSProfile.domain j))^m∣u:=by
 change X^m∣taylor (ι (BinaryIRSProfile.domain j)) (u.map ι)↔_
 rw[uqU,<-Polynomial.map_dvd_map' ι (x:=(X-C (BinaryIRSProfile.domain j))^m)]
 simp only[Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
theorem u5q (j:I):
  AHN W₀ H₀ h₀ (some (jJ j))=
    C (CUK j (D.gj 2))*X^4+C (CUK j (D.gj 1))*X^2+C (CUK j (D.gj 0)):=by
  rw[Push.AHN,ugW.h0]
  simp only[Polynomial.map_add,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,CUK,
   RingHom.comp_apply]
theorem IEo (j:I):
  (Push.AHN W₀ H₀ h₀ (some (jJ j))).eval (C (ι (D.y j)))=
  CUK j (D.gj 2*C (D.y j)^4+D.gj 1*C (D.y j)^2+D.gj 0):=by
  have e:CUK j (C (D.y j))=C (ι (D.y j)):=by
   change taylor _ ((C (D.y j)).map ι)=_
   rw[map_C,taylor_C]
  rw[u5q]
  simp only[eval_add,eval_mul,eval_C,eval_pow,eval_X,_root_.map_add,_root_.map_mul,_root_.map_pow,e]
theorem E13 (j:I) {d:ℕ} {u:Nd L}
  (fac:Push.AHN W₀ H₀ h₀ (some (jJ j))=C (X^d)*u):
  ∀k,(X-C (BinaryIRSProfile.domain j))^d∣D.gj k:=by
  intro k
  rw[<-uxO]
  have div(k:ℕ):X^d∣(Push.AHN W₀ H₀ h₀ (some (jJ j))).coeff k:=by
   rw[fac,coeff_C_mul];exact dvd_mul_right _ _
  have c:=div (2*k.val)
  rw[u5q] at c
  fin_cases k<;>simpa [coeff_C_mul,coeff_X_pow,coeff_C] using c
theorem Jta (j:I) (kj:2<=D.k j):
  X∣CUK j (D.gj 1)/\X∣(Push.AHN W₀ H₀ h₀ (some (jJ j))).eval (C (ι (D.y j))):=by
  rw[IEo,<-pow_one (X:L[X]),uxO,uxO]
  exact ⟨(pow_dvd_pow _ (by omega:1<=2*D.k j-3)).trans
      (ujA.ul2 (D:=D) j),
     (pow_dvd_pow _ (by omega:1<=2*D.k j-1)).trans (DoB D j)⟩
theorem IFG (j:I):
  (X^2∣CUK j (D.gj 1)/\X^4∣(Push.AHN W₀ H₀ h₀ (some (jJ j))).eval
   (C (ι (D.y j))))↔utl D j:=by
  rw[IEo,uxO,uxO]
  rfl
theorem LWm (j:I) (kj:2<=D.k j) (i:↥t.ABT):
  Axz t.P t.Q (target D) (A7O D T) (some (jJ j)) i=
  if (t.P i).eval (jJ j)=ι (D.y j)*(t.Q i).eval (jJ j) then 1 else 0:=by
 rw[Axz,target_eq,u0n,C6H,if_pos (Or.inl kj)]
end
section
include NL in
theorem HC3 (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0)
  (j:I) (kj:2<=D.k j):
  let x:=some (jJ j)
  CC9 (Push.AHN W₀ H₀ h₀ x) (Push.AHN W₀ t.PI.J A x) t.PI.e
   (up W₀ t.P t.Q x) (dn t.Q x)
   (AhP W₀ H₀ 4 h₀ t.P t.Q x)
   (Axz t.P t.Q (target D) (A7O D T) x) (ι (D.y j)) (Ayc W₀ t.PI.G a x):=by
  intro x
  apply t.frame.Mtw _ _ _ t.PI.low (t.LWm j kj)
  intro i
  have b:=t.raw NL x i
  have tp:A51 (μ T) x=0:=by
   apply rootMultiplicity_eq_zero
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
   rw[eval_map_apply]
   exact (_root_.map_ne_zero_iff ι (ι).injective).mpr (clear j kj)
  rw[tp,mul_zero,pow_zero,one_mul] at b
  exact b
include NL in
theorem JtQ (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0)
  (j:I) (kj:2<=D.k j) {d:ℕ} {u:Nd L}
  (fac:Push.AHN W₀ H₀ h₀ (some (jJ j))=C (X^d)*u) (lo:0<d):
  let x:=some (jJ j)
  Nonempty (D2a (up W₀ t.P t.Q x) (dn t.Q x)
   (Axz t.P t.Q (target D) (A7O D T) x) u (ι (D.y j)) d):=by
  intro x
  obtain ⟨r,er⟩:=Nat.exists_eq_succ_of_ne_zero lo.ne'
  subst d
  obtain ⟨BPi,fn,fd,fc,fr,fl,y,yp⟩:=t.CiX NL clear j kj fac
  refine ⟨⟨y,BPi,fn,fd,fc,(fun c=>fr (by omega)),(fun c=>fl (by omega)),yp,?_⟩⟩
  intro i
  simpa only [x,up,dn,uni,taylor_eval,zero_add] using t.LWm j kj i
end
end AmD
end ugi
end
end Wz
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'->L[X]}
noncomputable section
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
end AmD
end
end ugi
end
end Wz
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'->L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
end AmD
section
variable {ix c:ℕ}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
section
theorem LSN (ct:AYY D)
  (div:(C (X^c):Nd L)∣AHN W₀ H₀ h₀ none)
  (i:Fin 3) (z:D.gj i≠0):
  (D.gj i).natDegree+2*i.val*(1048575+ix)+c<=4*(1048575+ix)+cost D:=by
  have n:(h₀).coeff (2*i.val)≠0:=by
   rw[coeff_map,ukh]
   exact (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr z
  have l:=(JjQ ct ix).2.2.1 (2*i.val) n
  change ((h₀).coeff (2*i.val)).natDegree+2*i.val*W₀<=H₀ at l
  have hc:=((C_dvd_iff_dvd_coeff _ _).mp div) (2*i.val)
  rw[DPP] at hc
  let d:ℕ:=H₀-2*i.val*W₀
  have a:((h₀).coeff (2*i.val)).natDegree<=d:=Nat.le_sub_of_add_le l
  have v:c<=rootMultiplicity 0 (uni d ((h₀).coeff (2*i.val)) none):=by
   rw[le_rootMultiplicity_iff (BYy n d none),C_0,sub_zero];exact hc
  rw[uni,uuo _ _ n a] at v
  have r:((h₀).coeff (2*i.val)).natDegree+2*i.val*W₀+c<=H₀:=by unfold d at a v;omega
  rwa [coeff_map,ukh,coe_mapRingHom,natDegree_map] at r
theorem Flg (ct:AYY D)
  (div:(C (X^c):Nd L)∣AHN W₀ H₀ h₀ none)
  (i:Fin 3):
  (D.gj i).natDegree+2*i.val*(1048575+ix)+c<=4*(1048575+ix)+cost D:=by
  by_cases n:D.gj i=0
  .have d:=LSN ct div 2 D.ucc
   rw[n,natDegree_zero]
   fin_cases i<;>norm_num at d ⊢<;>omega
  exact LSN ct div i n
end
section
open ube ugW
local notation "AAz("x","P")" => rootMultiplicity x (μ P)
theorem FEg (x:L) (div:(C (X^c):Nd L)∣AHN W₀ H₀ h₀ (some x))
  (i:Fin 3):(X-C x)^c∣μ (D.gj i):=by
  have b:=(C_dvd_iff_dvd_coeff _ _).mp div (2*i.val)
  rw[DPP,uni,coeff_map,ukh] at b
  exact (uqU _ _ _).mp b
theorem Ha9 {x:L} {p q:K[X]} (a:ALf x p=0) (h:p∣q):ALf x q=0:=by
  obtain ⟨r,rfl⟩:=h
  rw[map_mul,a,zero_mul]
theorem GZG (ct:AYY D) (tp:uh7 D T)
  (x:L) (div:(C (X^c):Nd L)∣AHN W₀ H₀ h₀ (some x))
  (z:ALf x T=0):c<=AAz(x,T):=by
  obtain ⟨m2,m1,a,b,ea,eb,_⟩:=tp.Au5
  have tn:μ T≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr tp.tn
  have pos:0<AAz(x,T):=(rootMultiplicity_pos tn).mpr z
  by_contra! h
  have l:(X-C x)^2∣μ (D.gj 0):=(pow_dvd_pow _ (by omega:2<=c)).trans (FEg x div 0)
  have nz:ALf x (D.gj 0).derivative≠0:=by
   refine G3p ct x ?_ ?_ (dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans l)) ?_ ?_
     (Ha9 z m1) (Ha9 z ((dvd_pow_self _ (by decide:3≠0)).trans m2))
   .rw[ea,map_mul,map_pow,z];simp
   .rw[eb,map_mul,map_pow,z];simp
   .rw[ea,derivative_mul,ufG,zero_mul,zero_add,map_mul,map_pow,z];simp
   .rw[eb,derivative_mul,uc9,zero_mul,zero_add,map_mul,map_pow,z];simp
  apply nz
  change eval x ((D.gj 0).derivative.map ι)=0
  rw[<-derivative_map]
  obtain ⟨v,k⟩:=l
  change (D.gj 0).map ι=_ at k
  rw[k,derivative_mul,uc9,zero_mul,zero_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self]
  simp
theorem GZF {r U:K[X]} (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
  (x:L) (div:(C (X^c):Nd L)∣AHN W₀ H₀ h₀ (some x))
  (z:ALf x r=0):c<=AAz(x,U):=by
  obtain ⟨V,eq,cp⟩:=aux
  have n:μ (D.gj 2)≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr D.ucc
  have e:=(le_rootMultiplicity_iff n).mpr (FEg x div 2)
  have vn:(μ V).eval x≠0:=((A19 _ _).mp cp x).resolve_left (not_not.mpr z)
  rw[eq,map_mul] at n e
  rwa [rootMultiplicity_mul n,rootMultiplicity_eq_zero vn,add_zero] at e
end
end
end ugi
end
end Wz
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlockDarbouxVertEarth51
