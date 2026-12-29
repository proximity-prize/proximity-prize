import ProximityPrize.SubmissionBinaryLower.BlockDarbouxTiltPeak51
set_option Elab.async false
set_option linter.all false
noncomputable section
section UnitQuarticDrop60
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.uco
open Polynomial ubi FifthJet Jet51 Module Block
open scoped Classical
variable {K:Type} [Field K] [CharP K 2]
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
local notation "V("p")" =>eval₂RingHom φ p
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
variable {h f A B g Γ R:BiPoly K}
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
theorem uAvq {n:ℕ} (u:E->E) (an:A≠0)
 (ac:A.natDegree<=n) (bc:B.natDegree<=n)
 (root:∀ a:K[X],a.derivative=0->∃ z,a=z^2)
 (ay:skewY A B=0) (ax:skewX A B=0) (s:Finset E)
 (byZ:∀y∈s,V(y) B=V(y) A*(u y)^2):
 ∃ C F:BiPoly K,C≠0/\C.natDegree<=n/\F.natDegree<=n/\
  ∀y∈s,V(y) F=V(y) C*(u y):=by
 obtain ⟨B',A',c,rel,rfl,rfl⟩:=UniqueFactorizationMonoid.exists_reduced_factors' B A an
 have ca:=mul_ne_zero_iff.mp an
 obtain ⟨u₀,v₀⟩:=remove c A' B' ca.1 ay ax
 obtain ⟨ya,xa,yb,xb⟩:=flatPair ca.2 rel.symm u₀ v₀
 obtain ⟨a,rfl⟩:=uux root A' ya xa
 obtain ⟨b,rfl⟩:=uux root B' yb xb
 have aa:a≠0:=fun e=>ca.2 (by rw[e,zero_pow (by decide:(2:ℕ)≠0)])
 refine ⟨c*a,c*b,mul_ne_zero ca.1 aa,?_,?_,?_⟩
 ·rw[natDegree_mul ca.1 ca.2,natDegree_pow] at ac
  exact natDegree_mul_le.trans (by omega)
 ·by_cases bn:b=0
  ·simp[bn]
  rw[natDegree_mul ca.1 (pow_ne_zero 2 bn),natDegree_pow] at bc
  exact natDegree_mul_le.trans (by omega)
 ·intro y hy
  have e:=byZ y hy
  simp only[map_mul,map_pow] at e ⊢
  apply CharTwo.add_eq_zero.mp
  apply (pow_eq_zero_iff (by decide:(2:ℕ)≠0)).mp
  rw[CharTwo.add_sq,mul_pow,mul_pow,mul_pow]
  linear_combination V(y) c*e +
   (V(y) c^2*V(y) a^2*(u y)^2)*CharTwo.two_eq_zero (R:=E)
include N in
theorem uCGV (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
 (byZ:V(y) B=V(y) A*Z h d y^4):
 V(y) (h*skewX A B+f*skewY A B)=0/\
 V(y) (h*(B*J51 h f A-A*J51 h f B))=V(y) (skewY A B)*Z h d y:=by
 constructor
 ·have eq:h*skewX A B+f*skewY A B=A*D51 h f B-B*D51 h f A:=by
   unfold skewX skewY D51;ring
  rw[eq,map_sub,map_mul,map_mul,evD N y dy,evD N y dy,byZ,d.m1,(d.pow4 _).1,mul_zero,zero_add]
  ring
 have b:=evJ N y dy B
 have a:=evJ N y dy A
 rw[byZ,d.m2,(d.pow4 _).1,(d.pow4 _).2.1,mul_zero,mul_zero,add_zero,zero_add] at b
 unfold Z at b
 unfold skewY
 simp only[map_mul,map_sub,byZ,Z]
 linear_combination -V(y) A*V(y) h*b+V(y) A*V(y) h*(V(y) h^3*d.d2 y)^4*a
include N in
theorem uAvr (p:Plane51 h f) (hn:h≠0)
 (root:∀ a:K[X],a.derivative=0->∃ z,a=z^2)
 (hm:h.natDegree<=5) (fm:f.natDegree<=5)
 (an:A≠0) (ac:A.natDegree<=248) (bc:B.natDegree<=248)
 (many:12000< s.card)
 (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
 (byZ:∀y∈s,V(y) B=V(y) A*Z h d y^4):
 ∃ F g:BiPoly K,Recovered d h f F g 1300 s:=by
 have cmp (y:E) (ys:y∈s):=uCGV N p y (dy y ys) (byZ y ys)
 by_cases sy:skewY A B=0
 ·have sx:skewX A B=0:=by
   apply (mul_eq_zero.mp _).resolve_left hn
   have bd:(skewX A B).natDegree<=496:=
    ds ((dm ac ((degdx B).trans bc)).trans (by decide))
     ((dm bc ((degdx A).trans ac)).trans (by decide))
   apply sep ((dm hm bd).trans_lt (by omega:501<s.card))
   intro y ys
   have eq:=(cmp y ys).1
   rw[sy,mul_zero,add_zero] at eq
   exact eq
  obtain ⟨C,F,cn,cc,fc,y⟩:=uAvq (fun y=>Z h d y^2) an ac bc root sy sx s
   (fun y hy=>by rw[<-pow_mul];exact byZ y hy)
  obtain ⟨T,U,tn,td,ud,q⟩:=squareDrop N p hn root hm fm cn cc fc s (by omega) dy y
  exact recover N p hn root hm fm T U tn (td.trans (by decide:_<=1285)) (ud.trans (by decide)) s (by omega) dy q
 have da:=(natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans ac)
 have db:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bc)
 have bd:(skewY A B).natDegree<=1285:=ds ((dm ac db).trans (by decide)) ((dm bc da).trans (by decide))
 have ja:=degJ hm fm A
 have jb:=degJ hm fm B
 have sj:=(natDegree_sub_le (B*J51 h f A) (A*J51 h f B)).trans
  (max_le_max (dm bc ja) (dm ac jb))
 exact recover N p hn root hm fm _ _ sy bd ((dm hm sj).trans (by omega))
  s (by omega) dy (fun y hy=>(cmp y hy).2)
include N in
theorem uCAQ (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
 (byZ:V(y) B=V(y) A*Z h d y^8):
 V(y) (h*skewX A B+f*skewY A B)=0/\
 V(y) (h*(B*J51 h f A-A*J51 h f B))=V(y) (skewY A B)*Z h d y:=by
 have p8:Z h d y^8=(Z h d y^2)^4:=by ring
 constructor
 ·have eq:h*skewX A B+f*skewY A B=A*D51 h f B-B*D51 h f A:=by
   unfold skewX skewY D51;ring
  rw[eq,map_sub,map_mul,map_mul,evD N y dy,evD N y dy,byZ,p8,d.m1,(d.pow4 _).1,mul_zero,zero_add]
  ring
 have b:=evJ N y dy B
 have a:=evJ N y dy A
 rw[byZ,p8,d.m2,(d.pow4 _).1,(d.pow4 _).2.1,mul_zero,mul_zero,add_zero,zero_add,<-p8] at b
 unfold Z at b
 unfold skewY
 simp only[map_mul,map_sub,byZ,Z]
 linear_combination -V(y) A*V(y) h*b+V(y) A*V(y) h*(V(y) h^3*d.d2 y)^8*a
include N in
theorem uCAR (p:Plane51 h f) (hn:h≠0)
 (root:∀ a:K[X],a.derivative=0->∃ z,a=z^2)
 (hm:h.natDegree<=5) (fm:f.natDegree<=5)
 (an:A≠0) (ac:A.natDegree<=124) (bc:B.natDegree<=124)
 (many:12000< s.card)
 (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
 (byZ:∀y∈s,V(y) B=V(y) A*Z h d y^8):
 ∃ F g:BiPoly K,Recovered d h f F g 1300 s:=by
 have cmp (y:E) (ys:y∈s):=uCAQ N p y (dy y ys) (byZ y ys)
 by_cases sy:skewY A B=0
 ·have sx:skewX A B=0:=by
   apply (mul_eq_zero.mp _).resolve_left hn
   have bd:(skewX A B).natDegree<=248:=
    ds ((dm ac ((degdx B).trans bc)).trans (by decide))
     ((dm bc ((degdx A).trans ac)).trans (by decide))
   apply sep ((dm hm bd).trans_lt (by omega:253<s.card))
   intro y ys
   have eq:=(cmp y ys).1
   rw[sy,mul_zero,add_zero] at eq
   exact eq
  obtain ⟨C,F,cn,cc,fc,y⟩:=uAvq (fun y=>Z h d y^4) an ac bc root sy sx s
   (fun y hy=>by rw[<-pow_mul];exact byZ y hy)
  exact uAvr N p hn root hm fm cn (cc.trans (by decide)) (fc.trans (by decide)) many dy y
 have da:=(natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans ac)
 have db:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bc)
 have bd:(skewY A B).natDegree<=1285:=ds ((dm ac db).trans (by decide)) ((dm bc da).trans (by decide))
 have ja:=degJ hm fm A
 have jb:=degJ hm fm B
 have sj:=(natDegree_sub_le (B*J51 h f A) (A*J51 h f B)).trans
  (max_le_max (dm bc ja) (dm ac jb))
 exact recover N p hn root hm fm _ _ sy bd ((dm hm sj).trans (by omega))
  s (by omega) dy (fun y hy=>(cmp y hy).2)
end ProximityPrize.SubmissionBinaryLower.ucH.uco
end
end UnitQuarticDrop60
section UnitQuarticRank60
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.uco
open Polynomial ubi FifthJet Jet51 Module Block
open scoped Classical
variable {K:Type} [Field K] [CharP K 2]
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
local notation "V("p")" =>eval₂RingHom φ p
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
variable {h f A B g Γ R:BiPoly K}
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
include N in
theorem uCGU (p:Plane51 h f) (hn:h≠0)
 (root:∀ a:K[X],a.derivative=0->∃ z,a=z^2)
 (hm:h.natDegree<=5) (fm:f.natDegree<=5)
 (many:12000<s.card) (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
 (no:¬∃F g:BiPoly K,Recovered d h f F g 1300 s)
 (ac:A.natDegree<=248) (bc:B.natDegree<=248)
 (eq:∀y∈s,V(y) B=V(y) A*Z h d y^4):A=0/\B=0:=by
 by_cases an:A=0
 ·refine ⟨an,sep (bc.trans_lt (by omega:248<s.card)) ?_⟩
  intro y hy
  rw[eq _ hy,an,map_zero,zero_mul]
 exact (no (uAvr N p hn root hm fm an ac bc many dy eq)).elim
include N in
theorem uDA6 (p:Plane51 h f) (hn:h≠0)
 (root:∀a:K[X],a.derivative=0->∃z,a=z^2)
 (hm:h.natDegree<=5) (fm:f.natDegree<=5)
 (many:12000<s.card) (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
 (P:M->Block K) (q:∀u,(P u).holds h d s)
 (inj:∀u,(P u).mid=0->(P u).e=0->(P u).top=0->u=0)
 (tc:∀u,(P u).cap 124) (pc:∀u,(P u).top.natDegree<=14)
 (topRows:∀w:Finset E,∃t⊆w,t.card<=11/\∀u,(∀y∈t,V(y) (P u).top=0)->
  ∀y∈w,V(y) (P u).top=0)
 (Z:Finset E) (cheap71:Z⊆s) (nd71:140<=Z.card)
 (find:∀r:Finset E,r⊆Z->r.card<=11->
  ∃u:M,u≠0/\∀y∈r,V(y) (P u).mid=0):
 ∃ F g:BiPoly K,Recovered d h f F g 1300 s:=by
 by_contra no
 have fr:=fun {A B:BiPoly K}=>uCGU (A:=A) (B:=B) N p hn root hm fm many dy no
 have base (u:M) (un:u≠0):(P u).top≠0:=by
  intro z
  have jj:(P u).mid=0/\(P u).e=0:=by
   refine fr ((tc u).1.trans (by decide)) ((tc u).2.1.trans (by decide)) ?_
   intro y hy
   rw[q u y hy,z,map_zero,zero_mul,add_zero]
  exact un (inj u jj.1 jj.2 z)
 obtain ⟨u,hu,_⟩:=find ∅ (Finset.empty_subset _) (by simp)
 have mn:(P u).mid≠0:=by
  intro z
  apply no
  refine uCAR N p hn root hm fm (base u hu) (tc u).2.2 (tc u).2.1 many dy ?_
  intro y hy
  rw[q u y hy,z,map_zero,zero_mul,zero_add]
 let W:=Z.filter (fun y=>V(y) (P u).mid≠0)
 have sz:15<=W.card:=by
  have bound:(Z\W).card<=124:=by
   by_contra! z
   apply mn
   refine sep ((tc u).1.trans_lt z) ?_
   intro y hy
   obtain ⟨ys,n⟩:=Finset.mem_sdiff.mp hy
   exact Classical.byContradiction fun h=>n (Finset.mem_filter.mpr ⟨ys,h⟩)
  have:=Finset.card_sdiff_add_card_eq_card (show W⊆Z from Finset.filter_subset _ _)
  omega
 obtain ⟨r,rw,rc,rt⟩:=topRows W
 obtain ⟨v,hv,dv⟩:=find r (rw.trans (Finset.filter_subset _ _)) rc
 have cross:(P u).top*(P v).mid-(P v).top*(P u).mid=0:=by
  apply (fr (A:=(P u).top*(P v).mid-(P v).top*(P u).mid)
   (B:=(P u).top*(P v).e-(P v).top*(P u).e)
   (ds (dm (tc u).2.2 (tc v).1) (dm (tc v).2.2 (tc u).1))
   (ds (dm (tc u).2.2 (tc v).2.1) (dm (tc v).2.2 (tc u).2.1)) ?_).1
  intro y hy
  simp only[map_sub,map_mul,q u y hy,q v y hy]
  ring
 apply base v hv
 apply sep (c:=W) ((pc v).trans_lt (by omega))
 apply rt v
 intro y hy
 have a:=congrArg (V(y)) (sub_eq_zero.mp cross)
 rw[map_mul,map_mul,dv y hy,mul_zero] at a
 exact (mul_eq_zero.mp a.symm).resolve_right (Finset.mem_filter.mp (rw hy)).2
end ProximityPrize.SubmissionBinaryLower.ucH.uco
end
end UnitQuarticRank60
section UnitQuarticExtract60
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.uco
open Polynomial ubi FifthJet Jet51 Module Block
open scoped Classical
variable {K:Type} [Field K] [CharP K 2]
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
local notation "V("p")" =>eval₂RingHom φ p
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
variable {h f A B g Γ R:BiPoly K}
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
include N in
theorem uAuo (p:Plane51 h f) (hn:h≠0)
 (root:∀a:K[X],a.derivative=0->∃z,a=z^2)
 (hm:h.natDegree<=5) (fm:f.natDegree<=5) (many:12000<s.card)
 (dy:∀y∈s,V(y) f=V(y) h*d.d1 y) (ny:∀y∈s,V(y) h≠0)
 (F:uoK K M) (inj:F.faithful) (flat:F.flat h f)
 (q:∀u,∀y∈s,F.out y (uiC h f d y) u=0)
 (tc:∀u,(F.shift (S51 h f) u).cap 124)
 (pc:∀u,(F.top u).natDegree<=14)
 (kp:0< k)
 (Z:Finset E) (ss:Z⊆s) (sz:140<=Z.card)
 (d4:∀y∈Z,paid k (F.four y))
 (topRows:∀w:Finset E,∃t⊆w,t.card<=11/\∀u,(∀y∈t,V(y) (F.top u)=0)->
  ∀y∈w,V(y) (F.top u)=0)
 (room:11*k<finrank K M):
 ∃ A g:BiPoly K,Recovered d h f A g 1300 s:=by
 refine uDA6 N p hn root hm fm many dy (F.shift (S51 h f))
  (fun u=>F.ok u (q u)) (F.shiftInj _ inj) tc pc topRows Z ss sz ?_
 intro r rs sz
 have h1 (y:E) (hy:y∈r):∃v:Packet K M k,∀u,v.pull u=0->F.four y u=0:=
  packetSingle N kp y (dy y (ss (rs hy))) (ny y (ss (rs hy))) F.mid flat (d4 y (rs hy))
 choose a ha using h1
 obtain ⟨u,nn,f₁⟩:=uCcX r a
  (lt_of_le_of_lt (Nat.mul_le_mul_right k sz) room)
 exact ⟨u,nn,fun y hy=>ha y hy u (f₁ y hy)⟩
end ProximityPrize.SubmissionBinaryLower.ucH.uco
end
end UnitQuarticExtract60
section UnitBlockDarbouxSharpCC51
local notation (priority:=high) "X" =>Polynomial.X
section
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" =>eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
variable {P Q:K[X]} {i k m r:ℕ}
namespace Stamp
variable (p q:Stamp K)
noncomputable def bend (c:K[X]) (t:ℕ):Stamp K where
 P:=p.P
 depth:=p.depth
 mass:=p.mass
 t:=t
 r:=p.r
 G:=p.G+(C c)^2*p.W
 W:=p.W
omit [CharP K 2] in
theorem qEm (t:ℕ) (e:t=p.t):p.bend 0 t=p:=by
 simp[bend,e]
theorem qFb {c:K[X]} (sz:X^3∣c)
 (a:p.link q) (le:p.t<=3+p.r) (t:ℕ):(p.bend c p.t).link (q.bend c t):=by
 refine ⟨a.step,a.share,?_,a.dw,?_,a.sw⟩
 ·have h:sees q.P p.depth 3 ((C c)^2):=by
   have u:order q.P p.depth 3 (C c):=by
    obtain ⟨z,e⟩:=sz
    rw[order,chartApply,C_comp,e,map_mul]
    exact dvd_mul_right _ _
   simpa only [sees,Nat.mul_comm 2] using u.pow 2
  have q0:=a.dg.add ((h.mul a.dw).weaken le)
  simp only[bend]
  rw[add_add_add_comm,<-mul_add]
  exact q0
 obtain ⟨U,hu⟩:=a.sg
 obtain ⟨V,hv⟩:=a.sw
 refine ⟨U+C c*V,?_⟩
 simp only[bend,hu,hv,CharTwo.add_sq,mul_pow]
theorem xAq {c:K[X]} (sz:X^3∣c)
 (a:(empty K).link p) (t:ℕ):(empty K).link (p.bend c t):=by
 have v:=(empty K).qFb p sz a (by simp[empty]) t
 simpa only [empty,bend,mul_zero,add_zero] using v
end Stamp
section
def Stamp.hit (s:Stamp K) (h f H:BiPoly K) (d:Hasse E) (y:E):=
 high s.depth (y-φ s.P)/\high (2*s.r) (V(y) (R51 h f)+V(y) s.W)/\
 high (2*s.t) (uiC h f d y+V(y) (H*R51 h f)+V(y) s.G)
def altered (mode:Bool) (h:BiPoly K) (c:K[X]):=tiltAt mode h+(C c)^2
namespace Patch
variable (p:Patch h f) (y:FractionRing K[X])
theorem xnp (s:Stamp K) (c:K[X]) (mode:Bool) (t:ℕ):
 V(y) (altered mode h c*R51 h f)+V(y) (s.bend c t).G=
  V(y) (tiltAt mode h*R51 h f)+V(y) s.G+(φ c)^2*(V(y) (R51 h f)+V(y) s.W):=by
 simp only[altered,Stamp.bend,map_add,map_mul,map_pow]
 rw[show V(y) (C c)=φ c from eval₂_C φ y]
 ring
include N in
theorem hit (p₀:Plane51 h f) (mode:Bool) (mass:ℕ)
 (dy:V(y) f=V(y) h*d.d1 y) (hy:high p.depth (y-φ p.P)):
 (p.stamp mode mass).hit h f (tiltAt mode h) d y:=
 ⟨hy,p.marks N p₀ mode y dy hy⟩
include N in
theorem qHk (p₀:Plane51 h f) (mode:Bool) (mass:ℕ)
 (dy:V(y) f=V(y) h*d.d1 y) (hy:high p.depth (y-φ p.P))
 {c:K[X]} (sz:high 3 (φ c))
 (le:tStep mode p.depth p.height<=3+rRate p.depth p.height):
 let s:=p.stamp mode mass
 (s.bend c s.t).hit h f (altered mode h c) d y:=by
 let s:=p.stamp mode mass
 have v:s.hit h f (tiltAt mode h) d y:=p.hit N y p₀ mode mass dy hy
 refine ⟨hy,v.2.1,?_⟩
 rw[add_assoc,xnp,<-add_assoc,<-add_assoc]
 exact v.2.2.add (((sz.pow 2).mul v.2.1).down (show 2*s.t<=3*2+2*s.r from by
  change 2*tStep mode p.depth p.height<=3*2+2*rRate p.depth p.height;omega))
include N in
theorem jre (p₀:Plane51 h f) (mass:ℕ)
 (dy:V(y) f=V(y) h*d.d1 y) (hy:high p.depth (y-φ p.P))
 {c:K[X]} (sz:high 3 (φ c))
 (le:3=rRate p.depth p.height)
 (good:high 5 (V(y) h+φ (X:K[X])*φ c)):
 ((p.stamp true mass).bend c 7).hit h f (altered true h c) d y:=by
 let s:=p.stamp true mass
 have v:s.hit h f (tiltAt true h) d y:=p.hit N y p₀ true mass dy hy
 refine ⟨hy,v.2.1,?_⟩
 rw[add_assoc,xnp,<-add_assoc,<-add_assoc]
 have rv:high 6 (V(y) (R51 h f)+V(y) (p.W^2)):=by
  have e:=v.2.1
  change high (2*rRate p.depth p.height) _ at e
  rw[<-le] at e
  exact e
 rw[show (p.stamp true mass).G=shiftAt true h f p.W from rfl,alignEq N p₀ dy]
 exact high.seven N good rv sz
end Patch
end
end Grove
end uco
end
end ProximityPrize.SubmissionBinaryLower.ucH
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
namespace ufD
open Module
variable {L:Type} [Field L] [Algebra K L]
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
local notation "EL" =>FractionRing L[X]
noncomputable def Tall (r b T:K[X]) (mr mb D s:ℕ) (v:E):Prop:=
 ∃G:K[X],(G≠0->G.natDegree+s<=D)/\T^2∣G/\φ G*φ r^(2*mr)=φ b^(2*mb)*v
variable {r b T:K[X]} {mr mb D s:ℕ} {v v':FractionRing K[X]}
omit [CharP K 2] in
theorem Tall.zero:Tall r b T mr mb D s 0:=
 ⟨0,by simp,dvd_zero _,by rw[map_zero,zero_mul,mul_zero]⟩
omit [CharP K 2] in
theorem Tall.add (u:Tall r b T mr mb D s v) (w:Tall r b T mr mb D s v'):
 Tall r b T mr mb D s (v+v'):=by
 obtain ⟨g,gs,gd,ge⟩:=u
 obtain ⟨h,hs,hd,he⟩:=w
 refine ⟨g+h,?_,dvd_add gd hd,by rw[map_add,add_mul,ge,he,mul_add]⟩
 by_cases n:g=0
 ·rw[n,zero_add];exact hs
 by_cases m:h=0
 ·rw[m,add_zero];exact gs
 intro _
 have t:=natDegree_add_le g h
 have:=gs n;have:=hs m;omega
omit [CharP K 2] in
theorem Tall.mul (u:Tall r b T mr mb D s v) (a:K):
 Tall r b T mr mb D s (φ (C a)*v):=by
 obtain ⟨g,gs,gd,ge⟩:=u
 refine ⟨C a*g,?_,dvd_mul_of_dvd_right gd _,by rw[map_mul,mul_assoc,ge,mul_left_comm]⟩
 intro ng
 have t:=natDegree_mul_le (p:=C a) (q:=g)
 rw[natDegree_C] at t
 have:=gs (right_ne_zero_of_mul ng)
 omega
omit [CharP K 2] in
theorem Across.zLr {p:L→ₗ[K]K} {x:FractionRing L[X]} (a:Across p x v)
 (rn:r≠0) (t:Tall (μ r) (μ b) (μ T) mr mb D s x):Tall r b T mr mb D s v:=by
 obtain ⟨g,gs,gd,ge⟩:=t
 have n:φ r≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr rn
 have nz:ψ (μ r) ≠0:=by rw[<-unS];exact (_root_.map_ne_zero _).mpr n
 have s:=a.scale (φ b^(2*mb)/φ r^(2*mr))
 rw[map_div₀,map_pow,map_pow,unS,unS,div_mul_eq_mul_div,<-ge,
  mul_div_cancel_right₀ _ (pow_ne_zero _ nz)] at s
 refine ⟨shadow p g,?_,shadow_dvd p (by rw[map_pow];exact gd),?_⟩
 ·intro ng
  have t:(shadow p g).natDegree<=g.natDegree:=by
   rw[natDegree_le_iff_coeff_eq_zero]
   intro i hi
   rw[u8n,coeff_eq_zero_of_natDegree_lt hi,map_zero]
  have:=gs (by rintro rfl;rw[uBFu] at ng;contradiction)
  omega
 rw[s.recover,div_mul_eq_mul_div,div_mul_cancel₀ _ (pow_ne_zero _ n)]
omit [CharP K 2] in
theorem Tall.vanish (bn:b≠0)
 (room:D<2*T.natDegree+s) (c:Tall r b T mr mb D s v):v=0:=by
 obtain ⟨G,gd,hd,ge⟩:=c
 have gn:G=0:=by
  by_contra ng
  have:=gd ng
  have e:=natDegree_le_of_dvd hd ng
  rw[natDegree_pow] at e
  omega
 have n:φ b≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr bn
 rw[gn,map_zero,zero_mul] at ge
 exact (mul_eq_zero.mp ge.symm).resolve_left (pow_ne_zero _ n)
omit [CharP K 2] in
theorem Tall.pay {A:Type} {f:A->E} (rn:r≠0) (bn:b≠0)
 (tn:T≠0) {k:ℕ} (kp:0< k) (room:D<2*(k+T.natDegree)+s)
 (c:∀a,Tall r b T mr mb D s (f a)):paid k f:=by
 let R:=r^mr
 have nz:R≠0:=pow_ne_zero _ rn
 refine ⟨b^mb,T*R,pow_ne_zero _ bn,mul_ne_zero tn nz,fun a=>?_⟩
 obtain ⟨G,gd,hd,ge⟩:=c a
 refine ⟨G*R^2,?_,?_,?_⟩
 ·by_cases gn:G=0
  ·rw[gn,zero_mul,natDegree_zero];omega
  have:=gd gn
  have h:=natDegree_mul_le (p:=G) (q:=R^2)
  rw[natDegree_pow] at h
  rw[natDegree_mul tn nz]
  omega
 ·rw[mul_pow];exact mul_dvd_mul hd dvd_rfl
 ·unfold R
  rw[map_mul,map_pow,map_pow,map_pow,<-pow_mul,<-pow_mul,
   mul_comm mr,mul_comm mb]
  exact ge
end ufD
end uco
end
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
namespace ufD
open Module
variable {L:Type} [Field L] [Algebra K L]
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
local notation "EL" =>FractionRing L[X]
local notation "φ("y")" =>eval₂RingHom (algebraMap K[X] E) y
local notation "ψ("y")" =>eval₂RingHom (algebraMap L[X] EL) y
local notation "σ" =>liftRat K L
variable [CharP L 2]
namespace Layout
variable (q:Layout) (p:L→ₗ[K]K) (r m:K[X]) (a:q.space L)
variable (y z:FractionRing K[X]) (h f:BiPoly K)
def wjK (q:Layout) (D:ℕ) (s:Fin 2->ℕ) (h f:BiPoly K) (r m b T₀ T₁:K[X]) (y z:E) (a:q.space K):=
 let F:=q.family h f r m
 Tall r b T₀ q.M q.M D (s 0) (F.out y z a)/\
 Tall r b T₁ (q.M-24) (q.M-32) D (s 1) (F.four y a)
variable (b T₀ T₁:K[X]) (D:ℕ) (s:Fin 2->ℕ)
theorem qqi (rn:r≠0)
 (ht:q.wjK D s (h.map μ) (f.map μ) (μ r) (μ m) (μ b) (μ T₀) (μ T₁)
  (σ y) (σ z) a):
 q.wjK D s h f r m b T₀ T₁ y z (q.projSpace p a):=by
 have e:=q.uAZV p r m a y h f 0
 have c:=q.uAZV p r m a y h f 1
 have t:=q.uAZV p r m a y h f 2
 have c4:=c.times (z^4)
 have t8:=t.times (z^8)
 rw[map_pow] at c4 t8
 exact ⟨((c4.add e).add t8).zLr rn ht.1,c.zLr rn ht.2⟩
theorem uDAN (rn:r≠0) (U:Submodule L (q.space L))
 (ok:∀a∈U,q.wjK D s (h.map μ) (f.map μ) (μ r) (μ m) (μ b) (μ T₀) (μ T₁)
  (σ y) (σ z) a):
 ∀u∈q.projSub U,q.wjK D s h f r m b T₀ T₁ y z u:=by
 intro u hu
 induction hu using Submodule.span_induction with
 | mem x hx=>
  obtain ⟨a,ha,p,rfl⟩:=hx
  exact q.qqi p r m a y z h f b T₀ T₁ D s rn (ok a ha)
 | zero=>
  simp only[wjK,uoK.out,uoK.four,map_zero,zero_mul,add_zero]
  exact ⟨Tall.zero,Tall.zero⟩
 | add x w _ _ hx hw=>
  unfold wjK at *
  simp only[uoK.out,uoK.four,map_add,add_mul] at *
  refine ⟨?_,?_⟩
  ·convert hx.1.add hw.1 using 1;ring
  ·exact hx.2.add hw.2
 | smul a x _ hx=>
  unfold wjK at *
  simp only[uoK.out,uoK.four,map_smul,ufD.mulScalar,map_mul,evC,mul_assoc,<-mul_add] at *
  exact ⟨hx.1.mul _,hx.2.mul _⟩
end Layout
end ufD
end uco
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
namespace ufD
variable {h f:BiPoly K}
section
omit [CharP K 2] in
theorem jzv (A:BiPoly K):(dXBi A).natDegree<=A.natDegree:=by
 rw[natDegree_le_iff_coeff_eq_zero]
 intro j hj
 rw[coeff_dXBi,coeff_eq_zero_of_natDegree_lt hj,map_zero]
theorem Fi1 (A:BiPoly K):(Hxx51 A).natDegree<=A.natDegree:=by
 rw[natDegree_le_iff_coeff_eq_zero]
 intro j hj
 rw[upm,coeff_eq_zero_of_natDegree_lt hj,map_zero]
theorem R_le (hd:h.natDegree<=4) (fd:f.natDegree<=5):
 (R51 h f).natDegree<=5:=by
 have xs:(X:BiPoly K).natDegree<=1:=natDegree_X.le
 have f1:(X*dXBi h).natDegree<=5:=
  natDegree_mul_le.trans (Nat.add_le_add xs ((jzv h).trans hd))
 have f2:(X*h).natDegree<=5:=natDegree_mul_le.trans (Nat.add_le_add xs hd)
 exact (natDegree_add_le _ _).trans (max_le
  ((natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le fd f1))) f2)
theorem S_le (hd:h.natDegree<=4) (fd:f.natDegree<=5):
 (S51 h f).natDegree<=13:=by
 let A:=R51 h f
 have a:A.natDegree<=5:=R_le hd fd
 have s1:(h^2*Hxx51 A).natDegree<=13:=
  natDegree_mul_le.trans (Nat.add_le_add (by rw[natDegree_pow];omega:(h^2).natDegree<=8)
  ((Fi1 A).trans a))
 have s2:(h*f*dXBi A.derivative).natDegree<=13:=by
  have d:=(jzv A.derivative).trans (natDegree_derivative_le A)
  have m:=natDegree_mul_le (p:=h) (q:=f)
  exact natDegree_mul_le.trans (by omega)
 have s3:(f^2*hasseDeriv 2 A).natDegree<=13:=by
  have d:=natDegree_hasseDeriv_le A 2
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have s4:((dXBi h)^2*A).natDegree<=13:=by
  have d:=jzv h
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 exact (natDegree_add_le _ _).trans (max_le
  ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le s1 s2)) s3)) s4)
namespace Layout
variable (b:Layout)
variable (r μ:K[X]) (u:b.space K)
private theorem unique (p:Plane51 h f) (hn:h≠0) (rn:r≠0) (j:Fin 3)
 (e:b.combined h f r μ j u=0): ∀k,u j k=0:=by
 change b.pol r μ j 0 u+R51 h f*b.pol r μ j 1 u=0 at e
 have y:=congrArg derivative e
 rw[derivative_add,derivative_mul,(b.clean _ _ _ _ _).2,(b.clean _ _ _ _ _).2,
  (grad p).2,mul_zero,add_zero,zero_add,map_zero] at y
 have v:=(mul_eq_zero.mp y).resolve_left hn
 rw[v,mul_zero,add_zero] at e
 intro k
 fin_cases k
 ·exact b.inject _ _ rn _ _ u e
 ·exact b.inject _ _ rn _ _ u v
theorem faithful (p:Plane51 h f) (hn:h≠0) (rn:r≠0):(b.family h f r μ).faithful:=by
 intro u e1 e0 e2
 funext j k
 fin_cases j
 ·exact b.unique r μ u p hn rn _ e0 k
 ·exact b.unique r μ u p hn rn _ e1 k
 ·exact b.unique r μ u p hn rn _ e2 k
private theorem combD (p:Plane51 h f) (j:Fin 3):
 D51 h f (b.combined h f r μ j u)=0:=by
 change D51 h f (b.pol r μ j 0 u+R51 h f*b.pol r μ j 1 u)=0
 simp only[D51,dXBi_add,dXBi_mul,derivative_add,derivative_mul,(grad p).1,(grad p).2,
  (b.clean _ _ _ _ _).1,(b.clean _ _ _ _ _).2,mul_zero,add_zero,zero_add]
 rw[mul_left_comm h f,CharTwo.add_self_eq_zero]
theorem flat (p:Plane51 h f):(b.family h f r μ).flat h f:=
 fun u=>b.combD r μ u p 1
def col (j:Fin 3):=max (2*b.n j 0) (5+2*b.n j 1)
def ceiling:=max (b.col 2+104) (max (b.col 0) (b.col 1+52))
variable (hd:h.natDegree<=4) (fd:f.natDegree<=5)
include hd fd
theorem zKk (j:Fin 3):(b.combined h f r μ j u).natDegree<=b.col j:=
 (natDegree_add_le _ _).trans (max_le_max (b.deg r μ j 0 u)
  (natDegree_mul_le.trans (Nat.add_le_add (R_le hd fd) (b.deg r μ j 1 u))))
theorem tc:((b.family h f r μ).shift (S51 h f) u).cap b.ceiling:=by
 have d0:=b.zKk r μ u hd fd 0
 have d1:=b.zKk r μ u hd fd 1
 have d2:=b.zKk r μ u hd fd 2
 have s:=S_le hd fd
 have s4:(S51 h f^4).natDegree<=52:=by rw[natDegree_pow];omega
 have s8:(S51 h f^8).natDegree<=104:=by rw[natDegree_pow];omega
 unfold ceiling
 refine ⟨d1.trans (by omega),?_,d2.trans (by omega)⟩
 have H0:=(natDegree_add_le _ _).trans (max_le_max d0
  (natDegree_mul_le.trans (Nat.add_le_add d1 s4)))
 exact (natDegree_add_le _ _).trans (max_le (H0.trans (by omega))
  ((natDegree_mul_le.trans (Nat.add_le_add d2 s8)).trans (by omega)))
end Layout
end
end ufD
end uco
end
end
end ProximityPrize.SubmissionBinaryLower.ucH
end
end UnitBlockDarbouxSharpCC51
section UnitBlockDarbouxMotionPrice44
local notation (priority:=high) "X" =>Polynomial.X
section
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
namespace ufD
local notation "V("y")" =>eval₂RingHom φ y
theorem xDX (r s U:K[X]) (rn:r≠0) (rs:IsCoprime r s):
 ∃μ:K[X],μ.natDegree<=r.natDegree/\r∣U+μ*s:=by
 obtain ⟨a,b,e⟩:=rs
 refine ⟨(b*U)%r,?_,?_⟩
 ·exact natDegree_le_natDegree (degree_mod_lt _ rn).le
 ·refine ⟨a*U+s*((b*U)/r),?_⟩
  linear_combination -U*e+s*(EuclideanDomain.mod_add_div (b*U) r) -
   (r*s*((b*U)/r))*CharTwo.two_eq_zero (R:=K[X])+(b*U*s)*CharTwo.two_eq_zero (R:=K[X])
theorem e_deg (a b H:K[X]):
 (rP a b H).natDegree<=H.natDegree+b.natDegree+a.natDegree:=by
 have v:=natDegree_mul_le (p:=X) (q:=H)
 rw[natDegree_X] at v
 have m:=natDegree_mul_le (p:=X*H) (q:=b)
 have w:=natDegree_mul_le (p:=X*H*b) (q:=a)
 exact (natDegree_derivative_le _).trans (by omega)
theorem g_deg (a b H:K[X]):
 (wP a b H).natDegree<=2*b.natDegree+2*H.natDegree+(rP a b H).natDegree-2:=by
 have v:=natDegree_mul_le (p:=b^2) (q:=H^2)
 rw[natDegree_pow,natDegree_pow] at v
 have m:=natDegree_mul_le (p:=b^2*H^2) (q:=rP a b H)
 exact (natDegree_hasseDeriv_le _ 2).trans (by omega)
variable {h f:BiPoly K} (p:Plane51 h f)
include N p in
theorem travel (a b r μ H:K[X]) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
 (yn:φ a=φ b*y) (hh:φ r^4*φ H=φ b^4*V(y) h)
 (rn:r≠0) (dvd:r∣a+μ*b) (D ws H₀:ℕ) (bd:b.natDegree<=D)
 (ad:a.natDegree<=ws) (cost:a.natDegree+D<=ws+r.natDegree)
 (md:μ.natDegree+2*D<=ws+r.natDegree) (hd:H.natDegree<=H₀):
 Nonempty (Travel51 d h f r μ b y D ws (ws+H₀) (ws+3*H₀-2)):=by
 obtain ⟨c,eq⟩:=dvd
 have er:=e_deg a b H
 have wg:=g_deg a b H
 refine ⟨⟨c,rP a b H,wP a b H,bd,?_,by omega,by omega,?_,
  clear_r N p a b r H y dy yn hh,clear_w N p a b r H y dy yn hh⟩⟩
 ·by_cases cn:c=0
  ·simp[cn]
  have k:=natDegree_add_le a (μ*b)
  have m:=natDegree_mul_le (p:=μ) (q:=b)
  rw[eq,natDegree_mul rn cn] at k
  omega
 ·rw[<-map_mul,<-eq,map_add,map_mul,yn];ring
end ufD
end uco
end
end ProximityPrize.SubmissionBinaryLower.ucH
namespace ProximityPrize.SubmissionBinaryLower.ucH.uco.ufD
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
structure uol (t b z ix:ℕ):Prop where
 tlo:170000<=t
 thi:t<=372000
 blo:b<=10400
 zlo:z<=4900
 ilo:ix<=4800
 mix:b+z<=10400
 joint:4194300+t+4*ix<=4582500
 room65:4*b+17*z+13*ix+167000<=t
def FB5 (t b z ix δ S T c cut:ℕ):Prop:=
 ∃ (q:Layout) (k:ℕ),
  q.ws=1048575+b+2*z+ix/\q.D=b+z/\
  q.R=q.ws+(4*1048575+t+δ+4*z)/\q.W=q.ws+3*(4*1048575+t+δ+4*z)-2/\
  q.M=70/\q.ceiling<=124/\q.col 1<=69/\q.col 2<=12/\
  0< k/\2*q.L+12*q.D<2*S+136*z+64*cut/\
  2*q.L+12*q.D<2*(k+(S-4*T))+4*(q.W+3*q.D)+136*z/\
  11*k+c+7643*z<q.count
namespace uol
variable {t b z ix δ S T c₀ c₁ E:ℕ}
private noncomputable def nn (j:Fin 3) (k:Fin 2):ℕ:=
 match j.val,k.val with
 | 0,0 =>62
 | 0,_ =>59
 | 1,0 =>34
 | 1,_ =>32
 | _,0 =>6
 | _,_ =>3
private def ws (b z ix:ℕ):=1048575+b+2*z+ix
private def W (t b z ix δ:ℕ):=13631473+b+14*z+ix+3*t+3*δ
private def R (t b z ix δ:ℕ):=ws b z ix+(4*1048575+t+δ+4*z)
private noncomputable def pp (t b z ix δ S:ℕ) (j:Fin 3) (k:Fin 2):ℕ:=
 (2*(S+68*z)-2+(52*j.val+5*k.val)*(b+z)-
  (2*70*(b+z)+4*j.val*W t b z ix δ+k.val*R t b z ix δ))/2
private def trim (n a p:ℕ):=if n*a<=p then n else n-1
private theorem xon (n a p:ℕ):trim n a p<=n:=by unfold trim;split<;>omega
private theorem xLn (n a p:ℕ):
 (n+1)*(p+1)-((n+1)*n/2)*a<=
  (trim n a p+1)*(p+1)-((trim n a p+1)*trim n a p/2)*a:=by
 unfold trim
 split
 ·exact le_rfl
 next h=>
  cases n with
  | zero=>simp at h
  | succ n=>
   rw[Nat.succ_sub_one]
   have v:(n+1+1)*(n+1)/2=(n+1)*n/2+(n+1):=by
    rw[show (n+1+1)*(n+1)=(n+1)*n+2*(n+1) by ring]
    omega
   rw[v,add_mul (n+1) 1 (p+1),one_mul,add_mul _ (n+1) a]
   omega
private theorem fit (f:uol t b z ix) (de:δ<=4*ix+2) (s:63089200+8*t<=S+237000)
 (j:Fin 3) (k:Fin 2):trim (nn j k) (ws b z ix-2*(b+z)) (pp t b z ix δ S j k)*(ws b z ix-2*(b+z))<=pp t b z ix δ S j k:=by
 unfold trim
 split
 ·assumption
 rcases f with ⟨ta,tb,bb,zz,ii,bz,ht,cost65⟩
 fin_cases j<;>fin_cases k<;>norm_num[nn,pp,W,R,ws]<;>ring_nf<;>omega
private theorem pay (f:uol t b z ix) (de:δ<=4*ix+2) (s:63089200+8*t<=S+237000)
 (j:Fin 3) (k:Fin 2):
 2*pp t b z ix δ S j k+2*70*(b+z)+4*j.val*W t b z ix δ+k.val*R t b z ix δ<=
 2*(S+68*z-1-6*(b+z))+12*(b+z)+(52*j.val+5*k.val)*(b+z):=by
 rcases f with ⟨ta,tb,bb,zz,ii,bz,ht,cost65⟩
 fin_cases j<;>fin_cases k<;>norm_num[pp,W,R,ws]<;>ring_nf<;>omega
private def lay (f:uol t b z ix) (de:δ<=4*ix+2) (s:63089200+8*t<=S+237000):Layout where
 D:=b+z
 ws:=ws b z ix
 R:=R t b z ix δ
 W:=W t b z ix δ
 M:=70
 L:=S+68*z-1-6*(b+z)
 n:=fun j k=>trim (nn j k) (ws b z ix-2*(b+z)) (pp t b z ix δ S j k)
 P:=pp t b z ix δ S
 wide:=by have:=f.blo;unfold ws;omega
 room:=by rcases f with ⟨ta,tb,bb,zz,ii,bz,ht,cost65⟩;unfold W;omega
 den:=by
  intro j k
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (xon _ _ _) _) _)
   (by fin_cases j<;>fin_cases k<;>decide)
 fit:=fit f de s
 pay:=pay f de s
private theorem dim (f:uol t b z ix) (de:δ<=4*ix+2) (s:63089200+8*t<=S+237000):
 (lay f de s).ceiling<=124/\(lay f de s).col 1<=69/\(lay f de s).col 2<=12:=by
 have col (j:Fin 3):(lay f de s).col j<=max (2*nn j 0) (5+2*nn j 1):=
  max_le_max (Nat.mul_le_mul_left _ (xon _ _ _)) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (xon _ _ _)) _)
 have c0:(lay f de s).col 0<=124:=col 0
 have c1:(lay f de s).col 1<=69:=col 1
 have c2:(lay f de s).col 2<=12:=col 2
 unfold Layout.ceiling
 omega
private def fee (t b z ix δ:ℕ):=15635301307+13826*b+16551*z+1177*t+1177*δ+10203*ix
private noncomputable def cell (q:Layout) (j:Fin 3) (k:Fin 2):ℕ:=
 (q.n j k+1)*(q.P j k+1)-((q.n j k+1)*q.n j k/2)*(q.ws-2*q.D)
private theorem xaA (q:Layout):
 q.count=cell q 0 0+cell q 0 1+cell q 1 0+cell q 1 1+cell q 2 0+cell q 2 1:=by
 simp[Layout.count,cell,Fin.sum_univ_succ,add_assoc]
private theorem cents (N U S V C:ℕ):
 2*(N+1)*S+(N+1)*V<=2*((N+1)*((2*S-2+V-C)/2+1)-((N+1)*N/2)*U)
  + (N+1)*(1+C)+2*((N+1)*N/2)*U:=by
 have p:2*S+V<=2*((2*S-2+V-C)/2)+C+3:=by omega
 have y:=Nat.mul_le_mul_left (N+1) p
 have z:=(show ∀ x y:ℕ,x<=x-y+y from by omega) ((N+1)*((2*S-2+V-C)/2+1)) (((N+1)*N/2)*U)
 linarith only[y,z]
private theorem cells (f:uol t b z ix) (de:δ<=4*ix+2) (s:63089200+8*t<=S+237000):
 404*S+15286*z<=2*(lay f de s).count+fee t b z ix δ:=by
 have each (j:Fin 3) (k:Fin 2):2*(nn j k+1)*(S+68*z)+(nn j k+1)*((52*j.val+5*k.val)*(b+z))
  <=2*cell (lay f de s) j k+(nn j k+1)*(1+(2*70*(b+z)+4*j.val*W t b z ix δ+k.val*R t b z ix δ))
   +2*((nn j k+1)*nn j k/2)*(ws b z ix-2*(b+z)):=by
  apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2
   (xLn (nn j k) (ws b z ix-2*(b+z)) (pp t b z ix δ S j k))) _) _)
  exact cents (nn j k) (ws b z ix-2*(b+z)) (S+68*z) ((52*j.val+5*k.val)*(b+z))
   (2*70*(b+z)+4*j.val*W t b z ix δ+k.val*R t b z ix δ)
 have bu:(ws b z ix-2*(b+z))+b=1048575+ix:=by have:=f.blo;unfold ws;omega
 have a00:=each 0 0
 have a01:=each 0 1
 have a10:=each 1 0
 have a11:=each 1 1
 have a20:=each 2 0
 have a21:=each 2 1
 norm_num[nn,W,R,ws] at bu a00 a01 a10 a11 a20 a21
 rw[xaA]
 unfold fee
 linarith only[bu,a00,a01,a10,a11,a20,a21]
private def amt (t b z ix δ T:ℕ):=2*T-(W t b z ix δ+3*(b+z))
private theorem positive (f:uol t b z ix) (de:δ<=4*ix+2) (tr:6911860+2*t<=T+237000) (tight:13631475+4*b+17*z+ix+3*t+3*δ<=2*T):
 2<=amt t b z ix δ T:=by
 rcases f with ⟨ta,tb,bb,zz,ii,bz,ht,cost65⟩
 unfold amt W
 omega
private theorem offer {c cut:ℕ} (f:uol t b z ix) (de:δ<=4*ix+2)
 (s:63089200+8*t<=S+237000)
 (tr:6911860+2*t<=T+237000)
 (tight:13631475+4*b+17*z+ix+3*t+3*δ<=2*T)
 (room:2*c+44*amt t b z ix δ T+fee t b z ix δ<404*S+12224*cut):FB5 t b z ix δ S T c cut:=by
 have s₁:63089200+8*t<=(S+32*cut)+237000:=by omega
 obtain ⟨ht,hc,hd⟩:=dim f de s₁
 have hk:=positive f de tr tight
 refine ⟨lay f de s₁,2*amt t b z ix δ T+32*cut,rfl,rfl,rfl,?_,rfl,ht,hc,hd,
  by omega,?_,?_,?_⟩
 ·change W t b z ix δ=ws b z ix+3*(4*1048575+t+δ+4*z)-2
  unfold W ws
  omega
 ·change 2*((S+32*cut)+68*z-1-6*(b+z))+12*(b+z)<2*S+136*z+64*cut
  have:=f.blo
  have:=f.zlo
  have:=f.tlo
  omega
 ·dsimp only[lay,amt]
  have:=f.blo
  have:=f.zlo
  have:=f.tlo
  omega
 ·have:=cells f de s₁
  omega
def jPx (t b z ix δ S T E cut c₀ c₁:ℕ) (bonus:ℕ:=0):Prop:=
 2*(29*c₀+21*c₁)+50*fee t b z ix δ+8484*(7251860+2*E) <
  50*(404*S+44*(W t b z ix δ+3*(b+z)))+4084*T+679072*cut+611200*bonus
theorem uDKV {t b z ix δ S T E cut c₀ c₁ bonus:ℕ}
 (cost:2*(29*c₀+21*c₁)+50*(15635301307+13826*b+16551*z+1177*t+1177*δ+10203*ix)+8484*(7251860+2*E) <
  50*(404*S+44*(13631473+b+14*z+ix+3*t+3*δ+3*(b+z)))+4084*T+679072*cut+611200*bonus):
 jPx t b z ix δ S T E cut c₀ c₁ bonus:=cost
theorem window {s₀ s₁ debt drag width:ℕ} (f:uol t b z ix)
 (lim:s₀<=127000) (total:t+s₀+s₁<=472000)
 (lo:7093000+s₁<=7147780+t) (hi:t+2*s₁+4*b+17*z+ix<=664200)
 (dd:debt<=s₀) (dr:drag<=s₁) (hw:width<=3700) (de:δ<=2)
 (tr:7317780+(t-170000)+79<=T+drag)
 (band:width<=80\/7317780+(t-170000)+18000<=T+drag):
 let E:=t-170000
 E+3*1476740=4*1048575+t+65920/\debt+width<=130700/\
 7093000<=7317780+E-drag/\7251860+2*E+(debt+width)<=T+237000/\
 13631475+4*b+17*z+ix+3*t+3*δ<=2*T:=by
 have:=f.tlo
 dsimp only
 omega
theorem reserve {n m v o u g hG ℓ J width cut bonus Y F₀ F₁ R₀ R₁:ℕ}
 (fund:4545995067+39400*v+5050*o+202775*ix+285418*b+54042*u+
  354475*z+63642*hG+216184*ℓ+216184*J<19433*t+17866*m+400136*cut+21066*n+305600*bonus)
 (ec:E+3*1476740=4*1048575+t+65920)
 (eq:S+(21*(ℓ+J)+8*(u+g)+2*z+4+width)=64449200+8*E+6*cut)
 (gd:g<=hG) (de:δ<=2) (hw:width<=3700)
 (tr:7317780+E+79<=T+(2*n+2*ℓ+2*m+2*J+4*b+u+g))
 (band:width<=80\/7317780+E+18000<=T+(2*n+2*ℓ+2*m+2*J+4*b+u+g))
 (f:29*F₀+21*F₁+50*(503*n+439*m)+50*64*(20*b+9*u+19*z+6*g)<=
  50*(1755*2097152+788*v+101*o+64*Y))
 (l:29*R₀+21*R₁+50*64*(Y+16*ix+4)<=50*64*((20*1048575+9*t-4)+9*δ)):
 jPx t b z ix δ S T E cut (F₀+R₀) (F₁+R₁) bonus:=by
 apply uDKV
 have pay:20200*width+4084*(7317780+E+79)<=
  20200*80+4084*(T+(2*n+2*ℓ+2*m+2*J+4*b+u+g)):=by clear*-tr hw band;omega
 have h:4<=20*1048575+9*t:=by clear * - t;omega
 zify [h] at pay gd de f l fund ec eq ⊢
 linarith only[pay,gd,de,f,l,fund,ec,eq]
theorem offers {cut bonus:ℕ} (f:uol t b z ix) (de:δ<=4*ix+2) (e:E+3*1476740=4*1048575+t+65920)
 {Debt:ℕ} (s:64449200+8*E<=S+Debt) (sd:Debt<=130700) (tr:7251860+2*E+Debt<=T+237000)
 (tight:13631475+4*b+17*z+ix+3*t+3*δ<=2*T)
 (cost:jPx t b z ix δ S T E cut c₀ c₁ bonus):
 FB5 t b z ix δ S T c₀ (cut+bonus)\/FB5 t b z ix δ (S+T+8*cut-(7251860+2*E)) T c₁ (cut+bonus):=by
 have ht:6911860+2*t<=T+237000:=by omega
 by_cases a:2*c₀+44*amt t b z ix δ T+fee t b z ix δ<404*S+12224*(cut+bonus)
 ·exact Or.inl (offer f de (by omega) ht tight a)
 refine Or.inr (offer f de (by omega) ht tight ?_)
 have:=positive f de ht tight
 unfold jPx at cost
 unfold amt at this a ⊢
 omega
end uol
end
end ProximityPrize.SubmissionBinaryLower.ucH.uco.ufD
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" =>eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
open Block
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
theorem Recovered.clean (z:Recovered d h f B g n s):
 ∃T:Finset E,T⊆s/\s.card<=T.card+n+g.natDegree/\
  ∀y∈T,V(y) g≠0/\V(y) B=(V(y) g)^2*(V(y) h)^3*d.d2 y:=by
 obtain ⟨c,cn,cd,e⟩:=z.track
 let T:=s.filter (fun y=>V(y) (c*g)≠0)
 have b:(s\T).card<=(c*g).natDegree:=by
  by_contra! n
  apply mul_ne_zero cn z.jet.gn
  apply sep n
  intro y hy
  obtain ⟨hy,ne⟩:=Finset.mem_sdiff.mp hy
  exact Classical.byContradiction fun k=>ne (Finset.mem_filter.mpr ⟨hy,k⟩)
 have ts:T⊆s:=Finset.filter_subset _ _
 refine ⟨T,ts,?_,?_⟩
 ·have a:=natDegree_mul_le (p:=c) (q:=g)
  have m:=Finset.card_sdiff_add_card_eq_card ts
  omega
 intro y hy
 obtain ⟨hy,p⟩:=Finset.mem_filter.mp hy
 rw[map_mul] at p
 refine ⟨right_ne_zero_of_mul p,?_⟩
 apply mul_left_cancel₀ (left_ne_zero_of_mul p)
 rw[e y hy,Z]
 ring
theorem labels {α β:Type} [DecidableEq α] [DecidableEq β] {U:Finset α} {T:Finset β} {v:α->β}
 (i:Set.InjOn v ↑U) (s:T⊆U.image v):
 ∃Y:Finset α,Y⊆U/\T.card=Y.card/\(∀y∈Y,v y∈T):=by
 let Y:=U.filter (fun y=>v y∈T)
 have y:Y⊆U:=Finset.filter_subset _ _
 have e:T=Y.image v:=by
  ext t
  constructor
  ·intro ht
   obtain ⟨a,ha,e⟩:=Finset.mem_image.mp (s ht)
   exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,e.symm ▸ ht⟩,e⟩
  intro ht
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
  exact (Finset.mem_filter.mp ha).2
 exact ⟨Y,y,(congrArg Finset.card e).trans (Finset.card_image_of_injOn (i.mono (show (↑Y:Set α)⊆↑U from y))),
  fun a ha=>(Finset.mem_filter.mp ha).2⟩
end uco
end
end ProximityPrize.SubmissionBinaryLower.ucH
end
end UnitBlockDarbouxMotionPrice44
