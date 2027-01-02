import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbCoeffs47
set_option Elab.async false
set_option linter.all false
section UnitLinFixed60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
section
set_option maxHeartbeats 850000
namespace ubr
variable {S:Finset K} {q:ℕ} (f:ubr S q)
lemma iz7 (j:q=1\/q=2) (k:100000000<=S.card) (g:f.Linear):
  ∃ U⊆S,S.card<=U.card+30000000/\∃ A B0 B1 C0 C1 C2 C3:K[X],
   A≠0/\A.natDegree<=382597/\B0.natDegree<=382597/\B1.natDegree<=382597 /\
   C0.natDegree<=4576897/\C1.natDegree<=4576897/\C2.natDegree<=4576897/\C3.natDegree<=4576897 /\
   ∀ z∈U,(∃ h:K[X],f.a z=h*A/\f.b z=h*(B0+Mt q z*B1) /\
    f.c z=h*ugz (Mt q z) C0 C1 C2 C3) /\
    f.H^3∣ugz (Mt q z) C0 C1 C2 C3+A*(f.Y0+C (z^q)*f.Y1)^4+
    f.H*(B0+Mt q z*B1)*(f.Y0+C (z^q)*f.Y1)^2:=by
 obtain⟨u,v,r,rn,h⟩:=g
 have d:bAn f True r 0 u v 0:=by
  refine⟨?_,?_,fun _=>⟨rfl,rfl⟩,fun n=>(n trivial).elim⟩
  ·intro z e;simpa only[as9,mul_zero,add_zero] using rn
  ·intro z e;simpa only[as9,aEr,mul_zero,add_zero,Mt] using h z e
 obtain⟨p⟩:=d.pack j k
 obtain⟨t,w⟩:=p.low trivial
 have l:=p.card
 obtain⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< p.I₀.card)
 refine⟨p.I₀,p.sub,by omega,p.R,p.U,p.V,p.c₀,p.c₁,p.c₂,p.c₃,?_,p.rd,p.ud,p.vd,
  p.c0d,p.c1d,p.c2d,p.c3d,?_⟩
 ·simpa only[as9,t,mul_zero,add_zero] using p.active i hi
 intro z e
 simpa only[as9,aEr,t,w,mul_zero,add_zero] using And.intro (p.factor z e) (p.aed z)
end ubr
end
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
structure HE where
 A:K[X]
 B₀:K[X]
 B₁:K[X]
 C₀:K[X]
 C₁:K[X]
 P:K[X]
 h:K->K[X]
 an:A≠0
 ad:A.natDegree<=382597
 b0d:B₀.natDegree<=382597
 b1d:B₁.natDegree<=382597
 c0d:C₀.natDegree<=4576897
 c1d:C₁.natDegree<=4576897
 pd:P.natDegree<=2479745
 ea: ∀z∈S,f.a z=h z*A
 eb: ∀z∈S,f.b z=h z*(B₀+Mt q z*B₁)
 ec: ∀z∈S,f.c z=h z*(C₀+Mt q z*f.H*P+Mt q z^2*C₁)
 j0:f.H^3∣C₀+A*f.Y0^4+f.H*B₀*f.Y0^2
 j1:f.H^3∣C₁+A*f.Y1^4+f.H*B₁*f.Y1^2
 j2:f.H^2∣P+(B₀*f.Y1^2+B₁*f.Y0^2)
lemma iGw (l:q=1\/q=2) (x:100000000<=S.card) (m:f.Linear):
  ∃ U:Finset K,∃sub:U⊆S,70000000<=U.card/\S.card<=U.card+30000000/\Nonempty (f.restrict sub).HE:=by
 obtain⟨U,sub,sz,A,B0,B1,C0,C1,C2,C3,an,ad,d0,d1,e0,e1,e2,e3,h⟩:=
  f.iz7 l x m
 let o:=C0+A*f.Y0^4+f.H*B0*f.Y0^2
 let e:=C1+f.H*(B0*f.Y1^2+B1*f.Y0^2)
 let p:=C2+A*f.Y1^4+f.H*B1*f.Y1^2
 have k (z:K) (b:z∈U):f.H^3∣ugz (Mt q z) o e p C3:=by
  convert (h z b).2 using 1
  unfold ugz o e p Mt
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  ring
 obtain⟨j0,j2,j1,h3⟩:=u4A l (by omega:4<=U.card) k
 have C:C3=0:=by
  by_contra n
  have:=natDegree_le_of_dvd h3 n
  rw[natDegree_pow] at this
  have:=f.hd
  omega
 have w:f.H∣C1:=by
  have v:=(dvd_pow_self f.H (by decide:3≠0)).trans j2
  have s:=dvd_sub v (dvd_mul_right f.H (B0*f.Y1^2+B1*f.Y0^2))
  rw[show e-f.H*(B0*f.Y1^2+B1*f.Y0^2)=C1 by unfold e;ring] at s
  exact s
 obtain⟨P,ep⟩:=w
 have B:P.natDegree<=2479745:=by
  by_cases t:P=0
  ·simp[t]
  have a (z:K) (b:z∈U):
    (ugz (Mt q z) C0 C1 C2 C3).natDegree<=2479745+f.H.natDegree:=by
   obtain⟨g,ga,_,gc⟩:=(h z b).1
   have u:g≠0:=by
    intro hn
    exact f.an z (sub b) (by rw[ga,hn,zero_mul])
   by_cases r:ugz (Mt q z) C0 C1 C2 C3=0
   ·rw[r,natDegree_zero];omega
   have j:=f.cf z (sub b)
   rw[gc,natDegree_mul u r] at j
   omega
  have d:=(uwj l (by omega:4<=U.card) a).2.1
  rw[ep,natDegree_mul f.hn t] at d
  omega
 have y:f.H^2∣P+(B0*f.Y1^2+B1*f.Y0^2):=by
  unfold e at j2
  rw[ep,<-mul_add,pow_succ' f.H 2,mul_dvd_mul_iff_left f.hn] at j2
  exact j2
 choose! g ga gb gc using fun z b=>(h z b).1
 refine⟨U,sub,by omega,sz,A,B0,B1,C0,C2,P,g,an,ad,d0,d1,e0,e2,B,ga,gb,?_,j0,j1,y⟩
 intro z b
 change f.c z=g z*(C0+Mt q z*f.H*P+Mt q z^2*C2)
 rw[gc z b,ugz,C,ep]
 ring
end ubr
namespace uhr
def aAh (D:kA):=Finset.univ.filter fun i:I=>3<=D.k i
lemma f2z (S:pX D):
  (loc (off S)*loc (ueL S))^4*(loc (off S))^4 *loc (aAh D)^8∣S.Q2.comp (X^2):=by
 let G:=ueL S
 let O:=off S
 let w (i:I):=(if i∈O then 8 else 0)+(if i∈G then 4 else 0)+(if 3<=D.k i then 8 else 0)
 have l:(∏ i:I,(X-C (BinaryIRSProfile.domain i))^w i) =
   (loc O*loc G)^4*(loc O)^4*loc (aAh D)^8:=by
  have e:Finset.univ.filter (fun i=>i∈O)=O:=by ext;simp
  have c:Finset.univ.filter (fun i=>i∈G)=G:=by ext;simp
  simp only[w,pow_add,Finset.prod_mul_distrib]
  have p (x:K[X]) (h:Prop) [Decidable h] (k:ℕ):
    x^(if h then k else 0)=(if h then x^k else 1):=by split<;>simp
  simp only[p]
  rw[<- Finset.prod_filter,<- Finset.prod_filter,<- Finset.prod_filter,e,c,Finset.prod_pow,Finset.prod_pow,Finset.prod_pow]
  unfold loc aAh;ring
 rw[<-l]
 apply Finset.prod_dvd_of_coprime
 ·intro i _ j _ g
  apply IsCoprime.pow
  let x:=BinaryIRSProfile.domain i
  let y:=BinaryIRSProfile.domain j
  have f:y-x≠0:=sub_ne_zero.mpr (fun h=>g (BinaryIRSProfile.domain.injective h.symm))
  refine⟨C (y-x)⁻¹,-C (y-x)⁻¹, ?_⟩
  change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
  calc
   _=C (y-x)⁻¹*C (y-x):=by rw[map_sub];ring
   _=1:=by rw[<- map_mul,inv_mul_cancel₀ f,map_one]
 intro i _
 by_cases a:i∈O
 ·obtain⟨hi,f⟩:=(Finset.mem_filter.mp a).2
  have n:i∉G:=fun h=>f (Finset.mem_filter.mp h).1
  have o: ¬S.arQ i:=fun h=>f (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have d:=(u03 _ _ _).mpr (S.cNa i o)
  apply(pow_dvd_pow _ _).trans d
  simp[w,a,n]
  split_ifs<;>omega
 by_cases b:i∈G
 ·have hi:=(Finset.mem_filter.mp b).2
  have d:=(u03 _ _ _).mpr (S.dsD i)
  apply(pow_dvd_pow _ _).trans d
  simp[w,a,b]
  split_ifs<;>omega
 have m:D.k i<2:=by
  by_contra! h
  exact a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,fun hi=>b (Finset.mem_filter.mpr ⟨hi,h⟩)⟩)
 simp[w,a,b,show ¬3<=D.k i by omega]
end uhr
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
def abQ:ℕ:=2097152-f.H.natDegree
lemma mni (z:K) (j:z∈S) (N T:K[X]) (v:T≠0)
  (x:N.natDegree<=1431171) (y:T.natDegree<=382597)
  (r:f.H^2∣N^2+T^2*(f.msg z)^2):False:=by
 obtain⟨J,e⟩:=r
 have E:N^2=T^2*(f.msg z)^2+f.H^2*J:=by
  rw[<-e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 have F:N^4=T^4*(f.msg z)^4+f.H^4*J^2:=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul N,E,add_pow_char _ _ 2]
  ring
 obtain⟨m,me⟩:=f.fit67 z j
 change f.c z+f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2=f.H^3*f.roots52^2*m at me
 let W:=f.a z*N^4+f.H*f.b z*T^2*N^2+f.c z*T^4
 have g:=f.rootRows52 z j
 have k:=f.tight70 z j (Nat.zero_le _)
 have t:=f.rootsHigh64 z j
 have u:=ne_zero_of_dvd_ne_zero f.hn t
 have o:f.H^3*f.roots52∣W:=by
  obtain⟨i,ei⟩:=t
  obtain⟨l,el⟩:=(dvd_pow_self f.roots52 (by decide:2≠0)).trans g.2.1
  refine⟨T^4*f.roots52*m+f.a z*i*J^2+l*T^2*J,?_⟩
  unfold W
  rw[F,E]
  linear_combination T^4*me + f.a z*f.H^3*J^2*ei + f.H^3*T^2*J*el
 have n:W≠0:=f.noRoot z j N T v
 have s:=natDegree_le_of_dvd o n
 rw[natDegree_mul (pow_ne_zero 3 f.hn) u,natDegree_pow] at s
 have hd:=f.hd
 have hu:=f.hu
 have a:(f.a z*N^4).natDegree<3*f.H.natDegree+f.roots52.natDegree:=by
  apply lt_of_le_of_lt natDegree_mul_le
  rw[natDegree_pow]
  have:=f.support _ j
  have:=f.support53 _ j
  omega
 have b:(f.H*f.b z*T^2*N^2).natDegree<3*f.H.natDegree+f.roots52.natDegree:=by
  have d:=natDegree_mul_le (p:=f.H*f.b z*T^2) (q:=N^2)
  have h:=natDegree_mul_le (p:=f.H*f.b z) (q:=T^2)
  have e:=natDegree_mul_le (p:=f.H) (q:=f.b z)
  have w:=f.bd _ j
  rw[natDegree_pow] at d h
  have:=g.2.2.2
  omega
 have c:(f.c z*T^4).natDegree<3*f.H.natDegree+f.roots52.natDegree:=by
  apply lt_of_le_of_lt natDegree_mul_le
  rw[natDegree_pow]
  have:=f.cf _ j
  have:=f.cf60 _ j
  omega
 have d:W.natDegree<3*f.H.natDegree+f.roots52.natDegree:=
  lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
   (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt a b)) c)
 have:=f.hd
 omega
namespace HE
variable {f} (j:f.HE)
lemma lPM (a:1<=S.card):(j.B₀*j.B₁).derivative=0:=by
 by_contra n
 obtain⟨z,hz⟩:=Finset.card_pos.mp a
 obtain⟨T,te⟩:=(uiP _).mp (ukK (j.B₀*j.B₁))
 let B:=j.B₀+Mt q z*j.B₁
 obtain⟨N,ne⟩:=(uiP _).mp (ukK (B*j.P))
 have k:T≠0:=by intro h;rw[h,zero_pow (by decide:2≠0)] at te;exact n te
 have d:T.natDegree<=382597:=by
  have m:=((natDegree_derivative_le (j.B₀*j.B₁)).trans (Nat.sub_le _ _)).trans
    (natDegree_mul_le.trans (Nat.add_le_add j.b0d j.b1d))
  rw[te,natDegree_pow] at m
  have:=f.hd
  omega
 have c:N.natDegree<=1431171:=by
  have b:B.natDegree<=382597:=by
   exact(natDegree_add_le _ _).trans (max_le j.b0d
    (natDegree_mul_le.trans (by rw[upZ,zero_add];exact j.b1d)))
  have m:=((natDegree_derivative_le (B*j.P)).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans (Nat.add_le_add b j.pd))
  rw[ne,natDegree_pow] at m
  omega
 apply f.mni z hz N T k c d
 obtain⟨v,e⟩:=j.j2
 have g:B*j.P+(j.B₀^2*f.Y1^2+Mt q z*j.B₁^2*f.Y0^2+j.B₀*j.B₁*(f.msg z)^2)=
   f.H^2*(B*v):=by
  rw[msg,add_pow_char _ _ 2]
  unfold B Mt
  linear_combination (j.B₀+C (z^q)^2*j.B₁)*e
 have r:=congrArg derivative g
 rw[derivative_add,ne,derivative_add,derivative_add,derivative_mul,RA,
   RA,zero_mul,mul_zero,zero_add,derivative_mul,RA,
   derivative_mul,Mt,RA,RA,zero_mul,mul_zero,zero_add,mul_zero,
   add_zero,zero_add,derivative_mul (f:=j.B₀*j.B₁),te,RA,mul_zero,add_zero,
   zero_mul,zero_add,derivative_mul (f:=f.H^2),RA,zero_mul,zero_add] at r
 exact⟨_,r⟩
end HE
end ubr
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace HE
variable {f} (j:f.HE)
section
def x (q:ℕ) (z:K):K[X]:=C (z^q)
def B (z:K):=j.B₀+Mt q z*j.B₁
def Pz (z:K):=j.C₀+Mt q z*f.H*j.P+Mt q z^2*j.C₁
lemma hn (z:K) (a:z∈S):j.h z≠0:=by
 intro e
 apply f.an z a
 rw[j.ea _ a,e,zero_mul]
lemma bGr (z:K):f.H^3∣j.A*(f.msg z)^4+f.H*j.B z*(f.msg z)^2+j.Pz z:=by
 let t:=Mt q z
 have m:=mul_dvd_mul_left f.H j.j2
 rw[<-pow_succ' f.H 2] at m
 have h:=dvd_add (dvd_add j.j0 (dvd_mul_of_dvd_right j.j1 (t^2)))
  (dvd_mul_of_dvd_right m t)
 convert h using 1
 unfold msg Pz B t Mt
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 ring
structure Iu where
 g:K[X]
 r₀:K[X]
 r₁:K[X]
 gn:g≠0
 XA:IsCoprime r₀ r₁
 e0:j.B₀=g*r₀^2
 e1:j.B₁=g*r₁^2
 L:K[X]
 lp:g*j.P=L^2
 hit:f.H∣g*(r₁*f.Y0+r₀*f.Y1)+L
end
section
private lemma f3s {a b:K[X]} (e:IsCoprime a b)
  (c:(a*b).derivative=0): ∃ v:K[X],a=v^2:=by
 apply(uiP _).mp
 rw[derivative_mul] at c
 have d:a∣a.derivative:=
  e.dvd_of_dvd_mul_right (show a∣a.derivative*b by
   rw[(eq_neg_of_add_eq_zero_left c).trans (CharTwo.neg_eq _)]
   exact dvd_mul_right _ _)
 by_cases h:a.natDegree=0
 ·exact derivative_of_natDegree_zero h
 by_contra n
 exact(not_lt_of_ge (natDegree_le_of_dvd d n)) (natDegree_derivative_lt h)
lemma aJ1 (c:f.atD) (l:1<=S.card):Nonempty j.Iu:=by
 have a:j.B₀≠0\/j.B₁≠0:=by
  obtain⟨z,hz⟩:=Finset.card_pos.mp l
  obtain⟨_,_,_,h⟩:=c
  by_contra! k
  exact(h z hz).1 (by rw[j.eb _ hz,k.1,k.2,mul_zero,zero_add,mul_zero])
 obtain⟨g,u,v,gn,XA,e,e'⟩:=TD.bcR a
 have b:=j.lPM l
 rw[e,e',show g*u*(g*v)=g^2*(u*v) by ring,derivative_mul,
    RA,zero_mul,zero_add] at b
 have m:=(mul_eq_zero.mp b).resolve_left (pow_ne_zero _ gn)
 obtain⟨r₀,e0⟩:=f3s XA m
 obtain⟨r₁,e1⟩:=f3s XA.symm (by rw[mul_comm];exact m)
 rw[e0,e1] at XA
 rw[e0] at e
 rw[e1] at e'
 have o:IsCoprime r₀ r₁:=IsCoprime.mono
   (dvd_pow_self _ (by decide:2≠0)) (dvd_pow_self _ (by decide:2≠0)) XA
 have q:g.natDegree<=382597:=by
  rcases a with n|n
  ·exact(natDegree_le_of_dvd ⟨_,e⟩ n).trans j.b0d
  ·exact(natDegree_le_of_dvd ⟨_,e'⟩ n).trans j.b1d
 let W:=g*(r₁*f.Y0+r₀*f.Y1)
 obtain⟨w,ew⟩:=j.j2
 have E:g*j.P+W^2=f.H^2*(g*w):=by
  unfold W
  rw[mul_pow,add_pow_char _ _ 2]
  rw[e,e'] at ew
  linear_combination g*ew
 have p:(g*j.P).derivative=0:=by
  have d:=congrArg derivative E
  rw[derivative_add,RA,add_zero,derivative_mul (f:=f.H^2),
    RA,zero_mul,zero_add] at d
  by_contra n
  have r:=natDegree_le_of_dvd (show f.H^2∣(g*j.P).derivative from ⟨_,d⟩) n
  rw[natDegree_pow] at r
  have:=natDegree_derivative_le (g*j.P)
  have:=natDegree_mul_le.trans (Nat.add_le_add q j.pd)
  have:=f.hd
  omega
 obtain⟨L,hL⟩:=(uiP _).mp p
 refine⟨g,r₀,r₁,gn,o,e,e',L,hL,?_⟩
 apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[add_pow_char _ _ 2,add_comm,<-hL]
 exact⟨_,E⟩
end
section
lemma polar:j.B₁^2*j.C₀+j.B₀^2*j.C₁+j.A*j.P^2+f.H*j.B₀*j.B₁*j.P=0:=by
 obtain⟨u0,e0⟩:=j.j0
 obtain⟨u1,e1⟩:=j.j1
 obtain⟨u2,e2⟩:=j.j2
 have E:j.B₁^2*j.C₀+j.B₀^2*j.C₁+j.A*j.P^2+f.H*j.B₀*j.B₁*j.P=
   f.H^3*(j.B₁^2*u0+j.B₀^2*u1+j.A*f.H*u2^2+j.B₀*j.B₁*u2):=by
  have d:=congrArg (fun x:K[X]=>x^2) e2
  change (j.P+_)^2=(f.H^2*u2)^2 at d
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2] at d
  linear_combination j.B₁^2*e0+j.B₀^2*e1+j.A*d+f.H*j.B₀*j.B₁*e2-
   (j.A*(j.B₁^2*f.Y0^4+j.B₀^2*f.Y1^4)+
    f.H*j.B₀*j.B₁*(j.B₁*f.Y0^2+j.B₀*f.Y1^2))*CharTwo.two_eq_zero (R:=K[X])
 let W:=j.B₁^2*j.C₀+j.B₀^2*j.C₁+j.A*j.P^2+f.H*j.B₀*j.B₁*j.P
 by_contra n
 have e:=natDegree_le_of_dvd (show f.H^3∣W from ⟨_,E⟩) n
 rw[natDegree_pow] at e
 have a:=(natDegree_mul_le (p:=j.B₁^2) (q:=j.C₀))
 have b:=(natDegree_mul_le (p:=j.B₀^2) (q:=j.C₁))
 have c:=(natDegree_mul_le (p:=j.A) (q:=j.P^2))
 rw[natDegree_pow] at a b c
 have h:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add f.hu j.b0d)) j.b1d)) j.pd)
 have:=j.ad
 have:=j.b0d
 have:=j.b1d
 have:=j.c0d
 have:=j.c1d
 have:=j.pd
 have:=f.hd
 have w:W.natDegree<=3*f.H.natDegree-1:=
  (natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))) (by omega))
 omega
namespace Iu
variable {j} (p:j.Iu)
def r (z:K):=p.r₀+x q z*p.r₁
lemma r2 (z:K):j.B z=p.g*(p.r z)^2:=by
 rw[B,p.e0,p.e1,r,add_pow_char _ _ 2,Mt,x];ring
lemma br (z:K) (a:z∈S):f.b z=j.h z*p.g*(p.r z)^2:=by
 rw[j.eb _ a]
 change j.h z*j.B z=_
 rw[p.r2];ring
lemma cr (z:K):
  p.g^2*p.r₁^4*j.Pz z+p.g^2*(p.r z)^4*j.C₁+
   j.A*j.P^2+f.H*p.g^2*(p.r z)^2*p.r₁^2*j.P=0:=by
 have h:=j.polar
 rw[p.e0,p.e1] at h
 unfold Pz r x Mt
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 linear_combination h+(p.g^2*p.r₁^4*(C (z^q)^4*j.C₁+C (z^q)^2*f.H*j.P))*
   CharTwo.two_eq_zero (R:=K[X])
end Iu
end
namespace Iu
variable {j} (p:j.Iu)
section
def discr (a b c:K[X]):=(a*c).derivative^2+(a*b).derivative*(b*c).derivative
lemma kjR (A G g U V P Q C D:K[X])
  (k:g≠0) (o:IsCoprime U V) (l:g*P=Q^2)
  (e:g^2*V^4*C+g^2*U^4*D+A*P^2+G*g^2*U^2*V^2*P=0):
  U^8∣discr A (G*g*U^2) C:=by
 have s:g*(A*G*P).derivative=P*(A*G*g).derivative:=by
  have d:=congrArg derivative l
  rw[RA,derivative_mul] at d
  rw[derivative_mul,derivative_mul (f:=A*G) (g:=g)]
  linear_combination A*G*d-A*G*g.derivative*P*CharTwo.two_eq_zero (R:=K[X])
 have p:g^2*(V^4*(A*C)+U^4*(A*D)+U^2*V^2*(A*G*P))=(A*P)^2:=by
  linear_combination A*e-(A*P)^2*CharTwo.two_eq_zero (R:=K[X])
 have h:=congrArg derivative p
 rw[RA,derivative_mul,RA,zero_mul,zero_add,
  derivative_add,derivative_add,derivative_mul (f:=V^4),ufG,
  zero_mul,zero_add,derivative_mul (f:=U^4),ufG,zero_mul,zero_add,
  derivative_mul (f:=U^2*V^2),derivative_mul (f:=U^2),RA,RA,
  zero_mul,mul_zero,zero_add,zero_mul,zero_add] at h
 have n:=(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ k)
 have q:g^2*(V^4*(G*g*C)+U^4*(G*g*D))+P^2*(A*G*g)=
   (G*g*U*V)^2*Q^2:=by
  rw[<-l]
  linear_combination G*g*e-(G*g*U*V)^2*(g*P)*CharTwo.two_eq_zero (R:=K[X])
 have j:=congrArg derivative q
 simp only[derivative_add,derivative_mul,RA,ufG,
   zero_mul,mul_zero,zero_add,add_zero] at j
 have b:g^2*(V^4*(G*g*C).derivative+U^4*(G*g*D).derivative)+
   P^2*(A*G*g).derivative=0:=by
  simpa only[derivative_mul] using j
 have r:V^4*(A*C).derivative=U^4*(A*D).derivative+U^2*V^2*(A*G*P).derivative:=by
  linear_combination n-(U^4*(A*D).derivative+
   U^2*V^2*(A*G*P).derivative)*CharTwo.two_eq_zero (R:=K[X])
 apply(o.pow_right).pow_left.dvd_of_dvd_mul_left (y:=V^8)
 refine⟨discr A (G*g*V^2) D,?_⟩
 have a (X₁ X₂:K[X]):
   discr A (G*g*X₁^2) X₂=(A*X₂).derivative^2+
    X₁^4*(A*G*g).derivative*(G*g*X₂).derivative:=by
  unfold discr
  rw[show A*(G*g*X₁^2)=A*G*g*X₁^2 by ring,
    show G*g*X₁^2*X₂=G*g*X₂*X₁^2 by ring,
    derivative_mul (f:=A*G*g),RA,mul_zero,add_zero,
    derivative_mul (f:=G*g*X₂),RA,mul_zero,add_zero]
  ring
 rw[a,a]
 have c:=congrArg (fun t:K[X]=>t^2) r
 change (_:K[X])^2=(_+_)^2 at c
 rw[add_pow_char _ _ 2] at c
 have m:=congrArg (fun t:K[X]=>t^2) s
 change (_:K[X])^2=_^2 at m
 apply mul_left_cancel₀ (pow_ne_zero 2 k)
 linear_combination g^2*c+U^4*V^4*m+U^4*V^4*(A*G*g).derivative*b -
  (g^2*U^8*V^4*(A*G*g).derivative*(G*g*D).derivative)*CharTwo.two_eq_zero (R:=K[X])
end
section
def q0:=(j.A*f.H*p.g).derivative
lemma f9a (z:K) (l:z∈S):
  (j.h z*(p.r z)^2)^4∣discr (f.a z) (f.H*f.b z) (f.c z):=by
 have XA:IsCoprime (p.r z) p.r₁:=p.XA.add_mul_right_left _
 have d:=kjR _ _ _ _ _ _ _ _ _ p.gn XA p.lp (p.cr z)
 have e:discr (f.a z) (f.H*f.b z) (f.c z) =
   (j.h z)^4*discr j.A (f.H*p.g*(p.r z)^2) (j.Pz z):=by
  rw[j.ea _ l,p.br z l,show f.c z=j.h z*j.Pz z from j.ec _ l]
  have k (h u v:K[X]):(h*u*(h*v)).derivative=h^2*(u*v).derivative:=by
   rw[show h*u*(h*v)=h^2*(u*v) by ring,derivative_mul,
    RA,zero_mul,zero_add]
  rw[show f.H*(j.h z*p.g*(p.r z)^2)=j.h z*(f.H*p.g*(p.r z)^2) by ring]
  unfold discr
  rw[k,k,k]
  ring
 rw[e,mul_pow,<-pow_mul]
 exact mul_dvd_mul_left _ d
lemma iXY (z:K) (d:z∈S) {D:kA} (s:pX D)
  (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1):
  delta s∣j.h z*(p.r z)^2*p.q0*s.R:=by
 let m:=j.h z*s.R
 have ea:=uk2 s 2
 have c:=uk2 s 1
 rw[<-a,j.ea z d,show j.h z*j.A*s.R=j.A*m by unfold m;ring] at ea
 rw[<-b,p.br z d,show f.H*(j.h z*p.g*(p.r z)^2)*s.R=
  (p.r z)^2*(f.H*p.g*m) by unfold m;ring,
  derivative_mul,RA,zero_mul,zero_add] at c
 refine⟨f.H*p.g*(p.r z)^2*((D.Pj 2).comp (X^2))+j.A*((D.Pj 1).comp (X^2)),?_⟩
 have e:j.h z*(p.r z)^2*p.q0*s.R=
   f.H*p.g*(p.r z)^2*(j.A*m).derivative+j.A*((p.r z)^2*(f.H*p.g*m).derivative):=by
  rw[q0,mul_assoc j.A f.H p.g,derivative_mul,
    derivative_mul (f:=j.A) (g:=m),derivative_mul (f:=f.H*p.g) (g:=m)]
  change _=_+_
  linear_combination -(j.A*f.H*p.g*(p.r z)^2*m.derivative)*CharTwo.two_eq_zero (R:=K[X])
 rw[e,ea,c]
 unfold delta
 ring
lemma iWB {c u Q B D R E:K[X]} (h:c≠0) (n:u≠0)
  (e:(c*u)^2∣D*B) (f:D∣c*u*Q*R)
  (g:IsCoprime u Q):
  u∣(D*E+R)*B:=by
 have a:u∣D*B:=(dvd_mul_left _ _).trans ((dvd_pow_self _ (by decide:2≠0)).trans e)
 have b:u∣R*B:=by
  apply g.dvd_of_dvd_mul_left
  have d:=e.trans (mul_dvd_mul_right f B)
  rw[sq,mul_assoc (c*u) Q R,mul_assoc (c*u)] at d
  rw[mul_assoc Q] at d
  exact(dvd_mul_left _ _).trans ((mul_dvd_mul_iff_left (mul_ne_zero h n)).mp d)
 rw[add_mul,mul_right_comm]
 exact dvd_add (dvd_mul_of_dvd_left a _) b
end
end Iu
end HE
end
end ubr
end
section
set_option maxHeartbeats 1950000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace HE
variable {f} (j:f.HE)
namespace Iu
variable {j} (p:j.Iu)
local notation "L" => AlgebraicClosure K
local notation "ι" => algebraMap K L
lemma mmp (j:f.HE) (w:TD.ueG S 84 f.a) (T:K[X]) (l:T≠0)
 (V:Finset K) (k:V⊆S) (C:84*T.natDegree<V.card):
 ∃W⊆V,V.card<=W.card+84*T.natDegree /\
  ∃B:K[X],∃m:K->K[X],B≠0/\∀z∈W,j.h z=B*m z/\IsCoprime (m z) T:=by
 obtain⟨W,wv,n,all⟩:=w.cMb ι k (Finset.card_pos.mp (by omega))
  (fun z b=>f.an z (k b)) T
 rw[mul_comm _ 84] at n
 have d:=wv.trans k
 obtain⟨y,hy⟩:=Finset.card_pos.mp (show 0<W.card by omega)
 have p:=j.hn y (d hy)
 let B:=EuclideanDomain.gcd (j.h y) (T^382597)
 have o:B≠0:=ne_zero_of_dvd_ne_zero p (EuclideanDomain.gcd_dvd_left _ _)
 have c (z:K) (b:z∈W) (x:L) (a:0<v4 ι x T):v4 ι x (j.h z)=v4 ι x (j.h y):=by
  have r:=all z b y hy x (Multiset.mem_toFinset.mpr ((mem_roots (aMI ι l)).mpr ((aol ι x l).mp a)))
  have h:v4 ι x (f.a z)=v4 ι x (f.a y):=congrArg Nat.cast r
  rw[j.ea z (d b),j.ea y (d hy),Kh _ _ (j.hn z (d b)) j.an,Kh _ _ p j.an] at h
  exact add_right_cancel h
 have t (z:K) (b:z∈W):B∣j.h z:=by
  apply utX ι o
  intro x _
  by_cases a:0<v4 ι x T
  ·rw[c z b x a];exact agM ι x p (EuclideanDomain.gcd_dvd_left _ _)
  have h:=agM ι x (pow_ne_zero 382597 l) (show B∣T^382597 from EuclideanDomain.gcd_dvd_right _ _)
  rw[Qg ι x l] at h
  have:=FM ι x (j.h z)
  omega
 choose! m hm using fun z b=>show ∃a,j.h z=B*a from t z b
 refine⟨W,wv,n,B,m,o,fun z b=>⟨hm z b,?_⟩⟩
 rw[Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L]
 simp only[aeval_def,eval₂_eq_eval_map]
 intro x
 by_cases a:(T.map ι).eval x=0
 ·have v:=(aol ι x l).mpr a
  have u:=(natDegree_le_of_dvd (show j.h y∣f.a y from ⟨_,j.ea y (d hy)⟩) (f.an y (d hy))).trans (f.ad y (d hy))
  have A:=(TD.adR.gcj ι x _ p).trans (Int.ofNat_le.mpr u)
  have g:GF ι x B (v4 ι x (j.h y)):=by
   rw[show B=_ from EuclideanDomain.gcd_eq_gcd_ab (j.h y) (T^382597)]
   exact(((a4 ι x _).mul (PY ι x _)).weaken (by omega)).add
    ((((a4 ι x T).pow 382597).mul (PY ι x _)).weaken (by omega))
  have h:=c z b x v
  have s:=j.hn z (d b)
  rw[hm z b] at s
  have q:=right_ne_zero_of_mul s
  rw[hm z b,Kh ι x o q] at h
  left;intro e
  have:=g o
  have:=(aol ι x q).mpr e
  omega
 exact Or.inr a
