import ProximityPrize.SubmissionBinaryLower.BlockDarbouxTiltPeak51
set_option Elab.async false
set_option linter.all false
section UnitQuarticDrop60
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Od
open Polynomial ubi Gj anM Module Block
open scoped Classical
variable {K:Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("p")" => eval₂RingHom φ p
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
variable {h f A B g Γ R:BiPoly K}
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
lemma hKJ {n:ℕ} (u:E-> E) (o:A≠0)
  (t:A.natDegree<=n) (x:B.natDegree<=n)
  (d:∀ a:K[X],a.derivative=0 -> ∃ z,a=z^2)
  (w:aIZ A B=0) (v:aPB A B=0) (s:Finset E)
  (j:∀y∈s,V(y) B=V(y) A*(u y)^2):
  ∃ C F:BiPoly K,C≠0/\C.natDegree<=n/\F.natDegree<=n /\
    ∀y∈s,V(y) F=V(y) C*(u y):=by
 obtain⟨m,l,c,k,rfl,rfl⟩:=UniqueFactorizationMonoid.exists_reduced_factors' B A o
 have f:=mul_ne_zero_iff.mp o
 obtain⟨g,h⟩:=remove c l m f.1 w v
 obtain⟨I,G,J,H⟩:=fS7 f.2 k.symm g h
 obtain⟨a,rfl⟩:=uux d l I G
 obtain⟨b,rfl⟩:=uux d m J H
 have r:a≠0:=fun e=>f.2 (by rw[e,zero_pow (by decide:(2:ℕ)≠0)])
 refine⟨c*a,c*b,mul_ne_zero f.1 r,?_,?_,?_⟩
 ·rw[natDegree_mul f.1 f.2,natDegree_pow] at t
  exact natDegree_mul_le.trans (by omega)
 ·by_cases q:b=0
  ·simp[q]
  rw[natDegree_mul f.1 (pow_ne_zero 2 q),natDegree_pow] at x
  exact natDegree_mul_le.trans (by omega)
 ·intro y D
  have e:=j y D
  simp only[map_mul,map_pow] at e ⊢
  apply CharTwo.add_eq_zero.mp
  apply(pow_eq_zero_iff (by decide:(2:ℕ)≠0)).mp
  rw[CharTwo.add_sq,mul_pow,mul_pow,mul_pow]
  linear_combination V(y) c*e +
   (V(y) c^2*V(y) a^2*(u y)^2)*CharTwo.two_eq_zero (R:=E)
include N in
lemma lRg (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (c:V(y) B=V(y) A*Z h d y^4):
  V(y) (h*aPB A B+f*aIZ A B)=0 /\
  V(y) (h*(B*J51 h f A-A*J51 h f B))=V(y) (aIZ A B)*Z h d y:=by
 constructor
 ·have e:h*aPB A B+f*aIZ A B=A*D51 h f B-B*D51 h f A:=by
   unfold aPB aIZ D51;ring
  rw[e,map_sub,map_mul,map_mul,evD N y dy,evD N y dy,c,d.m1,(d.awO _).1,mul_zero,zero_add]
  ring
 have b:=evJ N y dy B
 have a:=evJ N y dy A
 rw[c,d.m2,(d.awO _).1,(d.awO _).2.1,mul_zero,mul_zero,add_zero,zero_add] at b
 unfold Z at b
 unfold aIZ
 simp only[map_mul,map_sub,c,Z]
 linear_combination -V(y) A*V(y) h*b+V(y) A*V(y) h*(V(y) h^3*d.d2 y)^4*a
include N in
lemma hKK (p:Plane51 h f) (n:h≠0)
  (b:∀ a:K[X],a.derivative=0 -> ∃ z,a=z^2)
  (c:h.natDegree<=5) (m:f.natDegree<=5)
  (x:A≠0) (e:A.natDegree<=248) (j:B.natDegree<=248)
  (w:12000< s.card)
  (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (k:∀y∈s,V(y) B=V(y) A*Z h d y^4):
  ∃ F g:BiPoly K,aCE d h f F g 1300 s:=by
 have l (y:E) (o:y∈s):=lRg N p y (dy y o) (k y o)
 by_cases u:aIZ A B=0
 ·have P:aPB A B=0:=by
   apply(mul_eq_zero.mp _).resolve_left n
   have r:(aPB A B).natDegree<=496:=
    ds ((dm e ((bBz B).trans j)).trans (by decide))
      ((dm j ((bBz A).trans e)).trans (by decide))
   apply sep ((dm c r).trans_lt (by omega:501<s.card))
   intro y o
   have v:=(l y o).1
   rw[u,mul_zero,add_zero] at v
   exact v
  obtain⟨C,F,G,D,J,y⟩:=hKJ (fun y=>Z h d y^2) x e j b u P s
    (fun y t=>by rw[<-pow_mul];exact k y t)
  obtain⟨T,U,R,Q,S,q⟩:=iBM N p n b c m G D J s (by omega) dy y
  exact recover N p n b c m T U R (Q.trans (by decide:_<=1285)) (S.trans (by decide)) s (by omega) dy q
 have H:=(natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans e)
 have I:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans j)
 have r:(aIZ A B).natDegree<=1285:=ds ((dm e I).trans (by decide)) ((dm j H).trans (by decide))
 have L:=bDc c m A
 have M:=bDc c m B
 have O:=(natDegree_sub_le (B*J51 h f A) (A*J51 h f B)).trans
   (max_le_max (dm j L) (dm e M))
 exact recover N p n b c m _ _ u r ((dm c O).trans (by omega))
   s (by omega) dy (fun y t=>(l y t).2)
include N in
lemma lMi (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (c:V(y) B=V(y) A*Z h d y^8):
  V(y) (h*aPB A B+f*aIZ A B)=0 /\
  V(y) (h*(B*J51 h f A-A*J51 h f B))=V(y) (aIZ A B)*Z h d y:=by
 have e:Z h d y^8=(Z h d y^2)^4:=by ring
 constructor
 ·have g:h*aPB A B+f*aIZ A B=A*D51 h f B-B*D51 h f A:=by
   unfold aPB aIZ D51;ring
  rw[g,map_sub,map_mul,map_mul,evD N y dy,evD N y dy,c,e,d.m1,(d.awO _).1,mul_zero,zero_add]
  ring
 have b:=evJ N y dy B
 have a:=evJ N y dy A
 rw[c,e,d.m2,(d.awO _).1,(d.awO _).2.1,mul_zero,mul_zero,add_zero,zero_add,<-e] at b
 unfold Z at b
 unfold aIZ
 simp only[map_mul,map_sub,c,Z]
 linear_combination -V(y) A*V(y) h*b+V(y) A*V(y) h*(V(y) h^3*d.d2 y)^8*a
include N in
lemma lMj (p:Plane51 h f) (r:h≠0)
  (b:∀ a:K[X],a.derivative=0 -> ∃ z,a=z^2)
  (j:h.natDegree<=5) (n:f.natDegree<=5)
  (w:A≠0) (c:A.natDegree<=124) (e:B.natDegree<=124)
  (m:12000< s.card)
  (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (k:∀y∈s,V(y) B=V(y) A*Z h d y^8):
  ∃ F g:BiPoly K,aCE d h f F g 1300 s:=by
 have l (y:E) (o:y∈s):=lMi N p y (dy y o) (k y o)
 by_cases u:aIZ A B=0
 ·have O:aPB A B=0:=by
   apply(mul_eq_zero.mp _).resolve_left r
   have q:(aPB A B).natDegree<=248:=
    ds ((dm c ((bBz B).trans e)).trans (by decide))
      ((dm e ((bBz A).trans c)).trans (by decide))
   apply sep ((dm j q).trans_lt (by omega:253<s.card))
   intro y o
   have v:=(l y o).1
   rw[u,mul_zero,add_zero] at v
   exact v
  obtain⟨C,F,D,x,I,y⟩:=hKJ (fun y=>Z h d y^4) w c e b u O s
    (fun y t=>by rw[<-pow_mul];exact k y t)
  exact hKK N p r b j n D (x.trans (by decide)) (I.trans (by decide)) m dy y
 have G:=(natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans c)
 have H:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans e)
 have q:(aIZ A B).natDegree<=1285:=ds ((dm c H).trans (by decide)) ((dm e G).trans (by decide))
 have J:=bDc j n A
 have L:=bDc j n B
 have M:=(natDegree_sub_le (B*J51 h f A) (A*J51 h f B)).trans
   (max_le_max (dm e J) (dm c L))
 exact recover N p r b j n _ _ u q ((dm j M).trans (by omega))
   s (by omega) dy (fun y t=>(l y t).2)
end ProximityPrize.SubmissionBinaryLower.Gy.Od
end
end UnitQuarticDrop60
section UnitQuarticRank60
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Od
open Polynomial ubi Gj anM Module Block
open scoped Classical
variable {K:Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("p")" => eval₂RingHom φ p
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
variable {h f A B g Γ R:BiPoly K}
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
include N in
lemma lRf (p:Plane51 h f) (o:h≠0)
  (c:∀ a:K[X],a.derivative=0->∃ z,a=z^2)
  (n:h.natDegree<=5) (m:f.natDegree<=5)
  (b:12000<s.card) (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (r:¬∃F g:BiPoly K,aCE d h f F g 1300 s)
  (l:A.natDegree<=248) (j:B.natDegree<=248)
  (k:∀y∈s,V(y) B=V(y) A*Z h d y^4):A=0/\B=0:=by
 by_cases e:A=0
 ·refine⟨e,sep (j.trans_lt (by omega:248<s.card)) ?_⟩
  intro y q
  rw[k _ q,e,map_zero,zero_mul]
 exact(r (hKK N p o c n m e l j b dy k)).elim
include N in
lemma mgt (p:Plane51 h f) (O:h≠0)
  (x:∀a:K[X],a.derivative=0->∃z,a=z^2)
  (L:h.natDegree<=5) (I:f.natDegree<=5)
  (o:12000<s.card) (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (P:M->Block K) (q:∀u,(P u).iV h d s)
  (H:∀u,(P u).mid=0->(P u).e=0->(P u).top=0->u=0)
  (b:∀u,(P u).cap 124) (pc:∀u,(P u).top.natDegree<=14)
  (k:∀w:Finset E,∃t⊆w,t.card<=11/\∀u,(∀y∈t,V(y) (P u).top=0)->
   ∀y∈w,V(y) (P u).top=0)
  (Z:Finset E) (D:Z⊆s) (R:140<=Z.card)
  (m:∀r:Finset E,r⊆Z-> r.card<=11->
    ∃u:M,u≠0/\∀y∈r,V(y) (P u).mid=0):
  ∃ F g:BiPoly K,aCE d h f F g 1300 s:=by
 by_contra S
 have J:=fun{A B:BiPoly K}=>lRf (A:=A) (B:=B) N p O x L I o dy S
 have l (u:M) (un:u≠0):(P u).top≠0:=by
  intro z
  have Q:(P u).mid=0/\(P u).e=0:=by
   refine J ((b u).1.trans (by decide)) ((b u).2.1.trans (by decide)) ?_
   intro y j
   rw[q u y j,z,map_zero,zero_mul,add_zero]
  exact un (H u Q.1 Q.2 z)
 obtain⟨u,U,_⟩:=m ∅ (Finset.empty_subset _) (by simp)
 have mn:(P u).mid≠0:=by
  intro z
  apply S
  refine lMj N p O x L I (l u U) (b u).2.2 (b u).2.1 o dy ?_
  intro y j
  rw[q u y j,z,map_zero,zero_mul,zero_add]
 let W:=Z.filter (fun y=>V(y) (P u).mid≠0)
 have sz:15<=W.card:=by
  have G:(Z\W).card<=124:=by
   by_contra! z
   apply mn
   refine sep ((b u).1.trans_lt z) ?_
   intro y j
   obtain⟨ys,n⟩:=Finset.mem_sdiff.mp j
   exact Classical.byContradiction fun h=>n (Finset.mem_filter.mpr ⟨ys,h⟩)
  have:=Finset.card_sdiff_add_card_eq_card (show W⊆Z from Finset.filter_subset _ _)
  omega
 obtain⟨r,rw,rc,rt⟩:=k W
 obtain⟨v,i,T⟩:=m r (rw.trans (Finset.filter_subset _ _)) rc
 have C:(P u).top*(P v).mid-(P v).top*(P u).mid=0:=by
  apply(J (A:=(P u).top*(P v).mid-(P v).top*(P u).mid)
    (B:=(P u).top*(P v).e-(P v).top*(P u).e)
    (ds (dm (b u).2.2 (b v).1) (dm (b v).2.2 (b u).1))
    (ds (dm (b u).2.2 (b v).2.1) (dm (b v).2.2 (b u).2.1)) ?_).1
  intro y j
  simp only[map_sub,map_mul,q u y j,q v y j]
  ring
 apply l v i
 apply sep (c:=W) ((pc v).trans_lt (by omega))
 apply rt v
 intro y j
 have a:=congrArg (V(y)) (sub_eq_zero.mp C)
 rw[map_mul,map_mul,T y j,mul_zero] at a
 exact(mul_eq_zero.mp a.symm).resolve_right (Finset.mem_filter.mp (rw j)).2
end ProximityPrize.SubmissionBinaryLower.Gy.Od
end
end UnitQuarticRank60
section UnitQuarticExtract60
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Od
open Polynomial ubi Gj anM Module Block
open scoped Classical
variable {K:Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("p")" => eval₂RingHom φ p
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
variable {h f A B g Γ R:BiPoly K}
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
include N in
lemma hJZ (p:Plane51 h f) (I:h≠0)
  (m:∀a:K[X],a.derivative=0->∃z,a=z^2)
  (H:h.natDegree<=5) (D:f.natDegree<=5) (j:12000<s.card)
  (dy:∀y∈s,V(y) f=V(y) h*d.d1 y) (O:∀y∈s,V(y) h≠0)
  (F:uoK K M) (n:F.faithful) (flat:F.flat h f)
  (q:∀u,∀y∈s,F.out y (uiC h f d y) u=0)
  (Q:∀u,(F.shift (S51 h f) u).cap 124)
  (P:∀u,(F.top u).natDegree<=14)
  (J:0< k)
  (Z:Finset E) (x:Z⊆s) (B:140<=Z.card)
  (C:∀y∈Z,paid k (F.four y))
  (b:∀w:Finset E,∃t⊆w,t.card<=11/\∀u,(∀y∈t,V(y) (F.top u)=0)->
   ∀y∈w,V(y) (F.top u)=0)
  (l:11*k<finrank K M):
  ∃ A g:BiPoly K,aCE d h f A g 1300 s:=by
 refine mgt N p I m H D j dy (F.shift (S51 h f))
   (fun u=>F.ok u (q u)) (F.esJ _ n) Q P b Z x B ?_
 intro r o B
 have G (y:E) (c:y∈r):∃v:bQf K M k,∀u,v.pull u=0->F.four y u=0:=
   ip7 N J y (dy y (x (o c))) (O y (x (o c))) F.mid flat (C y (o c))
 choose a ha using G
 obtain⟨u,L,e⟩:=l7z r a
   (lt_of_le_of_lt (Nat.mul_le_mul_right k B) l)
 exact⟨u,L,fun y c=>ha y c u (e y c)⟩
end ProximityPrize.SubmissionBinaryLower.Gy.Od
end
end UnitQuarticExtract60
section UnitBlockDarbouxSharpCC51
local notation (priority:=high) "X" => Polynomial.X
section
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
variable {P Q:K[X]} {i k m r:ℕ}
namespace aJ8
variable (p q:aJ8 K)
def aYe (c:K[X]) (t:ℕ):aJ8 K where
 P:=p.P
 depth:=p.depth
 mass:=p.mass
 t:=t
 r:=p.r
 G:=p.G+(C c)^2*p.W
 W:=p.W
omit [CharP K 2] in
lemma fSz (t:ℕ) (e:t=p.t):p.aYe 0 t=p:=by
 simp[aYe,e]
lemma fSy {c:K[X]} (j:X^3∣c)
  (a:p.link q) (f:p.t<=3+p.r) (t:ℕ):(p.aYe c p.t).link (q.aYe c t):=by
 refine⟨a.step,a.share,?_,a.dw,?_,a.sw⟩
 ·have h:aAJ q.P p.depth 3 ((C c)^2):=by
   have u:order q.P p.depth 3 (C c):=by
    obtain⟨z,e⟩:=j
    rw[order,aQ0,C_comp,e,map_mul]
    exact dvd_mul_right _ _
   simpa only[aAJ,Nat.mul_comm 2] using u.pow 2
  have g:=a.dg.add ((h.mul a.dw).weaken f)
  simp only[aYe]
  rw[add_add_add_comm,<-mul_add]
  exact g
 obtain⟨U,b⟩:=a.sg
 obtain⟨V,d⟩:=a.sw
 refine⟨U+C c*V,?_⟩
 simp only[aYe,b,d,CharTwo.add_sq,mul_pow]
lemma iKJ {c:K[X]} (b:X^3∣c)
  (a:(empty K).link p) (t:ℕ):(empty K).link (p.aYe c t):=by
 have v:=(empty K).fSy p b a (by simp[empty]) t
 simpa only[empty,aYe,mul_zero,add_zero] using v
end aJ8
section
def aJ8.hit (s:aJ8 K) (h f H:BiPoly K) (d:Om E) (y:E):=
 high s.depth (y-φ s.P)/\high (2*s.r) (V(y) (R51 h f)+V(y) s.W) /\
 high (2*s.t) (uiC h f d y+V(y) (H*R51 h f)+V(y) s.G)
def bPs (mode:Bool) (h:BiPoly K) (c:K[X]):=bnz mode h+(C c)^2
namespace beg
variable (p:beg h f) (y:FractionRing K[X])
lemma f0k (s:aJ8 K) (c:K[X]) (mode:Bool) (t:ℕ):
  V(y) (bPs mode h c*R51 h f)+V(y) (s.aYe c t).G =
   V(y) (bnz mode h*R51 h f)+V(y) s.G+(φ c)^2*(V(y) (R51 h f)+V(y) s.W):=by
 simp only[bPs,aJ8.aYe,map_add,map_mul,map_pow]
 rw[show V(y) (C c)=φ c from eval₂_C φ y]
 ring
include N in
lemma hit (b:Plane51 h f) (mode:Bool) (a:ℕ)
  (dy:V(y) f=V(y) h*d.d1 y) (c:high p.depth (y-φ p.P)):
  (p.aXJ mode a).hit h f (bnz mode h) d y:=
 ⟨c,p.marks N b mode y dy c⟩
include N in
lemma iBw (b:Plane51 h f) (mode:Bool) (a:ℕ)
  (dy:V(y) f=V(y) h*d.d1 y) (e:high p.depth (y-φ p.P))
  {c:K[X]} (g:high 3 (φ c))
  (j:aFk mode p.depth p.height<=3+aGF p.depth p.height):
  let s:=p.aXJ mode a
  (s.aYe c s.t).hit h f (bPs mode h c) d y:=by
 let s:=p.aXJ mode a
 have v:s.hit h f (bnz mode h) d y:=p.hit N y b mode a dy e
 refine⟨e,v.2.1,?_⟩
 rw[add_assoc,f0k,<-add_assoc,<-add_assoc]
 exact v.2.2.add (((g.pow 2).mul v.2.1).down (show 2*s.t<=3*2+2*s.r from by
  change 2*aFk mode p.depth p.height<=3*2+2*aGF p.depth p.height;omega))
include N in
lemma iXO (b:Plane51 h f) (a:ℕ)
  (dy:V(y) f=V(y) h*d.d1 y) (j:high p.depth (y-φ p.P))
  {c:K[X]} (m:high 3 (φ c))
  (k:3=aGF p.depth p.height)
  (g:high 5 (V(y) h+φ (X:K[X])*φ c)):
  ((p.aXJ true a).aYe c 7).hit h f (bPs true h c) d y:=by
 let s:=p.aXJ true a
 have v:s.hit h f (bnz true h) d y:=p.hit N y b true a dy j
 refine⟨j,v.2.1,?_⟩
 rw[add_assoc,f0k,<-add_assoc,<-add_assoc]
 have l:high 6 (V(y) (R51 h f)+V(y) (p.W^2)):=by
  have e:=v.2.1
  change high (2*aGF p.depth p.height) _ at e
  rw[<-k] at e
  exact e
 rw[show (p.aXJ true a).G=bth true h f p.W from rfl,f0j N b dy]
 exact high.b4Z N g l m
end beg
end
end SV
end Od
end
end ProximityPrize.SubmissionBinaryLower.Gy
end
section
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
namespace ufD
open Module
variable {L:Type} [Field L] [Algebra K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
def awv (r b T:K[X]) (c a D s:ℕ) (v:E):Prop:=
 ∃G:K[X],(G≠0-> G.natDegree+s<=D)/\T^2∣G/\φ G*φ r^(2*c)=φ b^(2*a)*v
variable {r b T:K[X]} {mr mb D s:ℕ} {v v':FractionRing K[X]}
omit [CharP K 2] in
lemma awv.zero:awv r b T mr mb D s 0:=
 ⟨0,by simp,dvd_zero _,by rw[map_zero,zero_mul,mul_zero]⟩
omit [CharP K 2] in
lemma awv.add (u:awv r b T mr mb D s v) (w:awv r b T mr mb D s v'):
 awv r b T mr mb D s (v+v'):=by
 obtain⟨g,a,d,e⟩:=u
 obtain⟨h,c,f,j⟩:=w
 refine⟨g+h,?_,dvd_add d f,by rw[map_add,add_mul,e,j,mul_add]⟩
 by_cases n:g=0
 ·rw[n,zero_add];exact c
 by_cases m:h=0
 ·rw[m,add_zero];exact a
 intro _
 have t:=natDegree_add_le g h
 have:=a n;have:=c m;omega
omit [CharP K 2] in
lemma awv.mul (u:awv r b T mr mb D s v) (a:K):
 awv r b T mr mb D s (φ (C a)*v):=by
 obtain⟨g,e,c,d⟩:=u
 refine⟨C a*g,?_,dvd_mul_of_dvd_right c _,by rw[map_mul,mul_assoc,d,mul_left_comm]⟩
 intro f
 have t:=natDegree_mul_le (p:=C a) (q:=g)
 rw[natDegree_C] at t
 have:=e (right_ne_zero_of_mul f)
 omega
omit [CharP K 2] in
lemma aO9.fJA {p:L→ₗ[K]K} {x:FractionRing L[X]} (a:aO9 p x v)
  (k:r≠0) (t:awv (μ r) (μ b) (μ T) mr mb D s x):awv r b T mr mb D s v:=by
  obtain⟨g,e,c,d⟩:=t
  have n:φ r≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr k
  have j:ψ (μ r) ≠0:=by rw[<-unS];exact(_root_.map_ne_zero _).mpr n
  have s:=a.scale (φ b^(2*mb)/φ r^(2*mr))
  rw[map_div₀,map_pow,map_pow,unS,unS,div_mul_eq_mul_div,<-d,
   mul_div_cancel_right₀ _ (pow_ne_zero _ j)] at s
  refine⟨a9B p g,?_,iBs p (by rw[map_pow];exact c),?_⟩
  ·intro h
   have t:(a9B p g).natDegree<=g.natDegree:=by
    rw[natDegree_le_iff_coeff_eq_zero]
    intro i f
    rw[u8n,coeff_eq_zero_of_natDegree_lt f,map_zero]
   have:=e (by rintro rfl;rw[uBFu] at h;contradiction)
   omega
  rw[s.recover,div_mul_eq_mul_div,div_mul_cancel₀ _ (pow_ne_zero _ n)]
omit [CharP K 2] in
lemma awv.vanish (g:b≠0)
 (f:D<2*T.natDegree+s) (c:awv r b T mr mb D s v):v=0:=by
 obtain⟨G,h,k,a⟩:=c
 have j:G=0:=by
  by_contra d
  have:=h d
  have e:=natDegree_le_of_dvd k d
  rw[natDegree_pow] at e
  omega
 have n:φ b≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr g
 rw[j,map_zero,zero_mul] at a
 exact(mul_eq_zero.mp a.symm).resolve_left (pow_ne_zero _ n)
omit [CharP K 2] in
lemma awv.pay {A:Type} {f:A-> E} (t:r≠0) (l:b≠0)
  (j:T≠0) {k:ℕ} (u:0< k) (g:D<2*(k+T.natDegree)+s)
  (c:∀a,awv r b T mr mb D s (f a)):paid k f:=by
  let R:=r^mr
  have e:R≠0:=pow_ne_zero _ t
  refine⟨b^mb,T*R,pow_ne_zero _ l,mul_ne_zero j e,fun a=>?_⟩
  obtain⟨G,m,o,n⟩:=c a
  refine⟨G*R^2,?_,?_,?_⟩
  ·by_cases d:G=0
   ·rw[d,zero_mul,natDegree_zero];omega
   have:=m d
   have h:=natDegree_mul_le (p:=G) (q:=R^2)
   rw[natDegree_pow] at h
   rw[natDegree_mul j e]
   omega
  ·rw[mul_pow];exact mul_dvd_mul o dvd_rfl
  ·unfold R
   rw[map_mul,map_pow,map_pow,map_pow,<-pow_mul,<-pow_mul,
     mul_comm mr,mul_comm mb]
   exact n
end ufD
end Od
end
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
namespace ufD
open Module
variable {L:Type} [Field L] [Algebra K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "φ("y")" => eval₂RingHom (algebraMap K[X] E) y
local notation "ψ("y")" => eval₂RingHom (algebraMap L[X] EL) y
local notation "σ" => awl K L
variable [CharP L 2]
namespace agW
variable (q:agW) (p:L→ₗ[K]K) (r m:K[X]) (a:q.space L)
variable (y z:FractionRing K[X]) (h f:BiPoly K)
def bNT (q:agW) (D:ℕ) (s:Fin 2->ℕ) (h f:BiPoly K) (r m b T₀ c:K[X]) (y z:E) (a:q.space K):=
 let F:=q.family h f r m
 awv r b T₀ q.M q.M D (s 0) (F.out y z a) /\
 awv r b c (q.M-24) (q.M-32) D (s 1) (F.four y a)
variable (b T₀ T₁:K[X]) (D:ℕ) (s:Fin 2->ℕ)
lemma itH (j:r≠0)
  (g:q.bNT D s (h.map μ) (f.map μ) (μ r) (μ m) (μ b) (μ T₀) (μ T₁)
    (σ y) (σ z) a):
  q.bNT D s h f r m b T₀ T₁ y z (q.cce p a):=by
  have e:=q.fmV p r m a y h f 0
  have c:=q.fmV p r m a y h f 1
  have t:=q.fmV p r m a y h f 2
  have d:=c.times (z^4)
  have k:=t.times (z^8)
  rw[map_pow] at d k
  exact⟨((d.add e).add k).fJA j g.1,c.fJA j g.2⟩
lemma mgJ (g:r≠0) (U:Submodule L (q.space L))
  (e:∀a∈U,q.bNT D s (h.map μ) (f.map μ) (μ r) (μ m) (μ b) (μ T₀) (μ T₁)
    (σ y) (σ z) a):
  ∀u∈q.bPR U,q.bNT D s h f r m b T₀ T₁ y z u:=by
  intro u d
  induction d using Submodule.span_induction with
  | mem x hx=>
   obtain⟨a,c,p,rfl⟩:=hx
   exact q.itH p r m a y z h f b T₀ T₁ D s g (e a c)
  | zero=>
   simp only[bNT,uoK.out,uoK.four,map_zero,zero_mul,add_zero]
   exact⟨awv.zero,awv.zero⟩
  | add x w _ _ hx hw=>
   unfold bNT at *
   simp only[uoK.out,uoK.four,map_add,add_mul] at *
   refine⟨?_,?_⟩
   ·convert hx.1.add hw.1 using 1;ring
   ·exact hx.2.add hw.2
  | smul a x _ hx=>
   unfold bNT at *
   simp only[uoK.out,uoK.four,map_smul,ufD.a8T,map_mul,evC,mul_assoc,<-mul_add] at *
   exact⟨hx.1.mul _,hx.2.mul _⟩
end agW
end ufD
end Od
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
namespace ufD
variable {h f:BiPoly K}
section
omit [CharP K 2] in
lemma eKB (A:BiPoly K):(KN A).natDegree<=A.natDegree:=by
 rw[natDegree_le_iff_coeff_eq_zero]
 intro j a
 rw[coeff_dXBi,coeff_eq_zero_of_natDegree_lt a,map_zero]
lemma i7W (A:BiPoly K):(ayn A).natDegree<=A.natDegree:=by
 rw[natDegree_le_iff_coeff_eq_zero]
 intro j a
 rw[upm,coeff_eq_zero_of_natDegree_lt a,map_zero]
lemma gHH (a:h.natDegree<=4) (e:f.natDegree<=5):
  (R51 h f).natDegree<=5:=by
 have b:(X:BiPoly K).natDegree<=1:=natDegree_X.le
 have c:(X*KN h).natDegree<=5:=
  natDegree_mul_le.trans (Nat.add_le_add b ((eKB h).trans a))
 have d:(X*h).natDegree<=5:=natDegree_mul_le.trans (Nat.add_le_add b a)
 exact(natDegree_add_le _ _).trans (max_le
  ((natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le e c))) d)
lemma keU (c:h.natDegree<=4) (b:f.natDegree<=5):
  (S51 h f).natDegree<=13:=by
 let A:=R51 h f
 have a:A.natDegree<=5:=gHH c b
 have e:(h^2*ayn A).natDegree<=13:=
   natDegree_mul_le.trans (Nat.add_le_add (by rw[natDegree_pow];omega:(h^2).natDegree<=8)
   ((i7W A).trans a))
 have g:(h*f*KN A.derivative).natDegree<=13:=by
  have d:=(eKB A.derivative).trans (natDegree_derivative_le A)
  have m:=natDegree_mul_le (p:=h) (q:=f)
  exact natDegree_mul_le.trans (by omega)
 have j:(f^2*hasseDeriv 2 A).natDegree<=13:=by
  have d:=natDegree_hasseDeriv_le A 2
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have k:((KN h)^2*A).natDegree<=13:=by
  have d:=eKB h
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 exact(natDegree_add_le _ _).trans (max_le
  ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le e g)) j)) k)
namespace agW
variable (b:agW)
variable (r μ:K[X]) (u:b.space K)
private lemma unique (p:Plane51 h f) (c:h≠0) (a:r≠0) (j:Fin 3)
  (e:b.bcb h f r μ j u=0): ∀k,u j k=0:=by
 change b.Bk r μ j 0 u+R51 h f*b.Bk r μ j 1 u=0 at e
 have y:=congrArg derivative e
 rw[derivative_add,derivative_mul,(b.clean _ _ _ _ _).2,(b.clean _ _ _ _ _).2,
  (aRY p).2,mul_zero,add_zero,zero_add,map_zero] at y
 have v:=(mul_eq_zero.mp y).resolve_left c
 rw[v,mul_zero,add_zero] at e
 intro k
 fin_cases k
 ·exact b.b1Y _ _ a _ _ u e
 ·exact b.b1Y _ _ a _ _ u v
lemma faithful (p:Plane51 h f) (a:h≠0) (c:r≠0):(b.family h f r μ).faithful:=by
 intro u e d g
 funext j k
 fin_cases j
 ·exact b.unique r μ u p a c _ d k
 ·exact b.unique r μ u p a c _ e k
 ·exact b.unique r μ u p a c _ g k
private lemma jlF (p:Plane51 h f) (j:Fin 3):
  D51 h f (b.bcb h f r μ j u)=0:=by
 change D51 h f (b.Bk r μ j 0 u+R51 h f*b.Bk r μ j 1 u)=0
 simp only[D51,aEX,ar0,derivative_add,derivative_mul,(aRY p).1,(aRY p).2,
   (b.clean _ _ _ _ _).1,(b.clean _ _ _ _ _).2,mul_zero,add_zero,zero_add]
 rw[mul_left_comm h f,CharTwo.add_self_eq_zero]
lemma flat (p:Plane51 h f):(b.family h f r μ).flat h f:=
 fun u=>b.jlF r μ u p 1
def col (j:Fin 3):=max (2*b.n j 0) (5+2*b.n j 1)
def bdw:=max (b.col 2+104) (max (b.col 0) (b.col 1+52))
variable (hd:h.natDegree<=4) (fd:f.natDegree<=5)
include hd fd
lemma ceu (j:Fin 3):(b.bcb h f r μ j u).natDegree<=b.col j:=
 (natDegree_add_le _ _).trans (max_le_max (b.deg r μ j 0 u)
  (natDegree_mul_le.trans (Nat.add_le_add (gHH hd fd) (b.deg r μ j 1 u))))
lemma tc:((b.family h f r μ).shift (S51 h f) u).cap b.bdw:=by
 have e:=b.ceu r μ u hd fd 0
 have a:=b.ceu r μ u hd fd 1
 have c:=b.ceu r μ u hd fd 2
 have s:=keU hd fd
 have g:(S51 h f^4).natDegree<=52:=by rw[natDegree_pow];omega
 have j:(S51 h f^8).natDegree<=104:=by rw[natDegree_pow];omega
 unfold bdw
 refine⟨a.trans (by omega),?_,c.trans (by omega)⟩
 have d:=(natDegree_add_le _ _).trans (max_le_max e
   (natDegree_mul_le.trans (Nat.add_le_add a g)))
 exact(natDegree_add_le _ _).trans (max_le (d.trans (by omega))
   ((natDegree_mul_le.trans (Nat.add_le_add c j)).trans (by omega)))
end agW
end
end ufD
end Od
end
end
end ProximityPrize.SubmissionBinaryLower.Gy
end
end UnitBlockDarbouxSharpCC51
section UnitBlockDarbouxMotionPrice44
local notation (priority:=high) "X" => Polynomial.X
section
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
namespace ufD
local notation "V("y")" => eval₂RingHom φ y
lemma iOH (r s U:K[X]) (c:r≠0) (d:IsCoprime r s):
  ∃μ:K[X],μ.natDegree<=r.natDegree/\r∣U+μ*s:=by
 obtain⟨a,b,e⟩:=d
 refine⟨(b*U)%r,?_,?_⟩
 ·exact natDegree_le_natDegree (degree_mod_lt _ c).le
 ·refine⟨a*U+s*((b*U)/r),?_⟩
  linear_combination -U*e+s*(EuclideanDomain.mod_add_div (b*U) r) -
   (r*s*((b*U)/r))*CharTwo.two_eq_zero (R:=K[X])+(b*U*s)*CharTwo.two_eq_zero (R:=K[X])
lemma jmc (a b H:K[X]):
  (rP a b H).natDegree<=H.natDegree+b.natDegree+a.natDegree:=by
 have v:=natDegree_mul_le (p:=X) (q:=H)
 rw[natDegree_X] at v
 have m:=natDegree_mul_le (p:=X*H) (q:=b)
 have w:=natDegree_mul_le (p:=X*H*b) (q:=a)
 exact(natDegree_derivative_le _).trans (by omega)
lemma jmw (a b H:K[X]):
  (wP a b H).natDegree<=2*b.natDegree+2*H.natDegree+(rP a b H).natDegree-2:=by
 have v:=natDegree_mul_le (p:=b^2) (q:=H^2)
 rw[natDegree_pow,natDegree_pow] at v
 have m:=natDegree_mul_le (p:=b^2*H^2) (q:=rP a b H)
 exact(natDegree_hasseDeriv_le _ 2).trans (by omega)
variable {h f:BiPoly K} (p:Plane51 h f)
include N p in
lemma bH2 (a b r μ H:K[X]) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (yn:φ a=φ b*y) (s:φ r^4*φ H=φ b^4*V(y) h)
  (t:r≠0) (j:r∣a+μ*b) (D g e:ℕ) (bd:b.natDegree<=D)
  (u:a.natDegree<=g) (n:a.natDegree+D<=g+r.natDegree)
  (x:μ.natDegree+2*D<=g+r.natDegree) (w:H.natDegree<=e):
  Nonempty (aQ6 d h f r μ b y D g (g+e) (g+3*e-2)):=by
 obtain⟨c,o⟩:=j
 have v:=jmc a b H
 have z:=jmw a b H
 refine⟨⟨c,rP a b H,wP a b H,bd,?_,by omega,by omega,?_,
  f1F N p a b r H y dy yn s,iVG N p a b r H y dy yn s⟩⟩
 ·by_cases l:c=0
  ·simp[l]
  have k:=natDegree_add_le a (μ*b)
  have m:=natDegree_mul_le (p:=μ) (q:=b)
  rw[o,natDegree_mul t l] at k
  omega
 ·rw[<-map_mul,<-o,map_add,map_mul,yn];ring
end ufD
end Od
end
end ProximityPrize.SubmissionBinaryLower.Gy
namespace ProximityPrize.SubmissionBinaryLower.Gy.Od.ufD
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
structure uol (t b z ix:ℕ):Prop where
 tlo:160000<=t
 thi:t<=380800
 blo:b<=11650
 zlo:z<=5410
 ilo:ix<=5300
 mix:b+z<=11650
 room65:4*b+17*z+13*ix+159000<=t
def dhf (t b z ix δ S T c jS:ℕ):Prop:=
 ∃ (q:agW) (k:ℕ),
  q.ws=1048575+b+2*z+ix/\q.D=b+z /\
  q.R=q.ws+(4*1048575+t+δ+4*z)/\q.W=q.ws+3*(4*1048575+t+δ+4*z)-2 /\
  q.M=70/\q.bdw<=124/\q.col 1<=69/\q.col 2<=12 /\
  0< k/\2*q.L+12*q.D<2*S+136*z+64*jS /\
  2*q.L+12*q.D<2*(k+(S-4*T))+4*(q.W+3*q.D)+136*z /\
  11*k+c+7643*z<q.count
namespace uol
variable {t b z ix δ S T c₀ c₁ E:ℕ}
private def nn (j:Fin 3) (k:Fin 2):ℕ:=
 match j.val,k.val with
 | 0,0=>62
 | 0,_=>59
 | 1,0=>34
 | 1,_=>32
 | _,0=>6
 | _,_=>3
private def ws (b z ix:ℕ):=1048575+b+2*z+ix
private def W (t b z ix δ:ℕ):=13631473+b+14*z+ix+3*t+3*δ
private def R (t b z ix δ:ℕ):=ws b z ix+(4*1048575+t+δ+4*z)
private def pp (t b z ix δ S:ℕ) (j:Fin 3) (k:Fin 2):ℕ:=
 (2*(S+68*z)-2+(52*j.val+5*k.val)*(b+z)-
  (2*70*(b+z)+4*j.val*W t b z ix δ+k.val*R t b z ix δ))/2
private def trim (n a p:ℕ):=if n*a<=p then n else n-1
private lemma eDh (n a p:ℕ):trim n a p<=n:=by unfold trim;split<;>omega
private lemma iPy (n a p:ℕ):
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
private lemma fit (f:uol t b z ix) (e:δ<=4*ix+2) (s:63082820+8*t<=S+257600)
  (j:Fin 3) (k:Fin 2):trim (nn j k) (ws b z ix-2*(b+z)) (pp t b z ix δ S j k)*(ws b z ix-2*(b+z))<=pp t b z ix δ S j k:=by
 unfold trim
 split
 ·assumption
 rcases f with ⟨h,l,c,m,g,d,a⟩
 fin_cases j<;>fin_cases k<;>norm_num[nn,pp,W,R,ws]<;>ring_nf<;>omega
private lemma pay (f:uol t b z ix) (e:δ<=4*ix+2) (s:63082820+8*t<=S+257600)
  (j:Fin 3) (k:Fin 2):
  2*pp t b z ix δ S j k+2*70*(b+z)+4*j.val*W t b z ix δ+k.val*R t b z ix δ <=
  2*(S+68*z-1-6*(b+z))+12*(b+z)+(52*j.val+5*k.val)*(b+z):=by
 rcases f with ⟨h,l,c,m,g,d,a⟩
 fin_cases j<;>fin_cases k<;>norm_num[pp,W,R,ws]<;>ring_nf<;>omega
private def lay (f:uol t b z ix) (de:δ<=4*ix+2) (s:63082820+8*t<=S+257600):agW where
 D:=b+z
 ws:=ws b z ix
 R:=R t b z ix δ
 W:=W t b z ix δ
 M:=70
 L:=S+68*z-1-6*(b+z)
 n:=fun j k=>trim (nn j k) (ws b z ix-2*(b+z)) (pp t b z ix δ S j k)
 P:=pp t b z ix δ S
 aIp:=by have:=f.blo;unfold ws;omega
 room:=by rcases f with ⟨ta,tb,bb,zz,ii,bz,cost65⟩;unfold W;omega
 den:=by
  intro j k
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (eDh _ _ _) _) _)
   (by fin_cases j<;>fin_cases k<;>decide)
 fit:=fit f de s
 pay:=pay f de s
private lemma dim (f:uol t b z ix) (a:δ<=4*ix+2) (s:63082820+8*t<=S+257600):
  (lay f a s).bdw<=124/\(lay f a s).col 1<=69/\(lay f a s).col 2<=12:=by
 have col (j:Fin 3):(lay f a s).col j<=max (2*nn j 0) (5+2*nn j 1):=
  max_le_max (Nat.mul_le_mul_left _ (eDh _ _ _)) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (eDh _ _ _)) _)
 have c:(lay f a s).col 0<=124:=col 0
 have d:(lay f a s).col 1<=69:=col 1
 have e:(lay f a s).col 2<=12:=col 2
 unfold agW.bdw
 omega
private def kO (t b z ix δ:ℕ):=15635301307+13826*b+16551*z+1177*t+1177*δ+10203*ix
private def tF (q:agW) (j:Fin 3) (k:Fin 2):ℕ:=
 (q.n j k+1)*(q.P j k+1)-((q.n j k+1)*q.n j k/2)*(q.ws-2*q.D)
private lemma iFW (q:agW):
  q.count=tF q 0 0+tF q 0 1+tF q 1 0+tF q 1 1+tF q 2 0+tF q 2 1:=by
 simp[agW.count,tF,Fin.sum_univ_succ,add_assoc]
private lemma jly (N U S V C:ℕ):
  2*(N+1)*S+(N+1)*V<=2*((N+1)*((2*S-2+V-C)/2+1)-((N+1)*N/2)*U)
   + (N+1)*(1+C)+2*((N+1)*N/2)*U:=by
 have p:2*S+V<=2*((2*S-2+V-C)/2)+C+3:=by omega
 have y:=Nat.mul_le_mul_left (N+1) p
 have z:=(show ∀ x y:ℕ,x<=x-y+y from by omega) ((N+1)*((2*S-2+V-C)/2+1)) (((N+1)*N/2)*U)
 linarith only[y,z]
private lemma jlx (f:uol t b z ix) (n:δ<=4*ix+2) (s:63082820+8*t<=S+257600):
  404*S+15286*z<=2*(lay f n s).count+kO t b z ix δ:=by
 have a (j:Fin 3) (k:Fin 2):2*(nn j k+1)*(S+68*z)+(nn j k+1)*((52*j.val+5*k.val)*(b+z))
   <=2*tF (lay f n s) j k+(nn j k+1)*(1+(2*70*(b+z)+4*j.val*W t b z ix δ+k.val*R t b z ix δ))
    +2*((nn j k+1)*nn j k/2)*(ws b z ix-2*(b+z)):=by
  apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2
   (iPy (nn j k) (ws b z ix-2*(b+z)) (pp t b z ix δ S j k))) _) _)
  exact jly (nn j k) (ws b z ix-2*(b+z)) (S+68*z) ((52*j.val+5*k.val)*(b+z))
   (2*70*(b+z)+4*j.val*W t b z ix δ+k.val*R t b z ix δ)
 have m:(ws b z ix-2*(b+z))+b=1048575+ix:=by have:=f.blo;unfold ws;omega
 have c:=a 0 0
 have d:=a 0 1
 have e:=a 1 0
 have g:=a 1 1
 have h:=a 2 0
 have l:=a 2 1
 norm_num[nn,W,R,ws] at m c d e g h l
 rw[iFW]
 unfold kO
 linarith only[m,c,d,e,g,h,l]
private def amt (t b z ix δ T:ℕ):=2*T-(W t b z ix δ+3*(b+z))
private lemma positive (f:uol t b z ix) (g:δ<=4*ix+2) (l:6912179+2*t<=T+257600) (c:13631475+4*b+17*z+ix+3*t+3*δ<=2*T):
  2<=amt t b z ix δ T:=by
 rcases f with ⟨j,k,d,m,h,e,a⟩
 unfold amt W
 omega
private lemma bWO {c jS:ℕ} (f:uol t b z ix) (e:δ<=4*ix+2)
  (s:63082820+8*t<=S+257600)
  (l:6912179+2*t<=T+257600)
  (d:13631475+4*b+17*z+ix+3*t+3*δ<=2*T)
  (g:2*c+44*amt t b z ix δ T+kO t b z ix δ<404*S+12224*jS):dhf t b z ix δ S T c jS:=by
 have a:63082820+8*t<=(S+32*jS)+257600:=by omega
 obtain⟨k,h,j⟩:=dim f e a
 have m:=positive f e l d
 refine⟨lay f e a,2*amt t b z ix δ T+32*jS,rfl,rfl,rfl,?_,rfl,k,h,j,
  by omega, ?_, ?_, ?_⟩
 ·change W t b z ix δ=ws b z ix+3*(4*1048575+t+δ+4*z)-2
  unfold W ws
  omega
 ·change 2*((S+32*jS)+68*z-1-6*(b+z))+12*(b+z)<2*S+136*z+64*jS
  have:=f.blo
  have:=f.zlo
  have:=f.tlo
  omega
 ·dsimp only[lay,amt]
  have:=f.blo
  have:=f.zlo
  have:=f.tlo
  omega
 ·have:=jlx f e a
  omega
def cL8 (t b z ix δ S T E jS a c:ℕ) (bonus:ℕ:=0):Prop:=
 2*(39*a+11*c)+50*kO t b z ix δ+4444*(7232179+2*E) <
  50*(404*S+44*(W t b z ix δ+3*(b+z)))+44*T+646752*jS+611200*bonus
lemma ml6 {t b z ix δ S T E jS a c bonus:ℕ}
  (d:2*(39*a+11*c)+50*(15635301307+13826*b+16551*z+1177*t+1177*δ+10203*ix)+4444*(7232179+2*E) <
   50*(404*S+44*(13631473+b+14*z+ix+3*t+3*δ+3*(b+z)))+44*T+646752*jS+611200*bonus):
  cL8 t b z ix δ S T E jS a c bonus:=d
lemma gav {jS bonus:ℕ} (f:uol t b z ix) (h:δ<=4*ix+2) (e:E+3*1476421=4*1048575+t+74963)
  {d:ℕ} (s:64362820+8*E<=S+d) (k:d<=145100) (l:7232179+2*E+d<=T+257600)
  (c:13631475+4*b+17*z+ix+3*t+3*δ<=2*T)
  (g:cL8 t b z ix δ S T E jS c₀ c₁ bonus):
  dhf t b z ix δ S T c₀ (jS+bonus)\/dhf t b z ix δ (S+T+8*jS-(7232179+2*E)) T c₁ (jS+bonus):=by
 have j:6912179+2*t<=T+257600:=by omega
 by_cases a:2*c₀+44*amt t b z ix δ T+kO t b z ix δ<404*S+12224*(jS+bonus)
 ·exact Or.inl (bWO f h (by omega) j c a)
 refine Or.inr (bWO f h (by omega) j c ?_)
 have:=positive f h j c
 unfold cL8 at g
 unfold amt at this a ⊢
 omega
end uol
end
end ProximityPrize.SubmissionBinaryLower.Gy.Od.ufD
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
open Block
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
lemma aCE.clean (z:aCE d h f B g n s):
  ∃T:Finset E,T⊆s/\s.card<=T.card+n+g.natDegree /\
   ∀y∈T,V(y) g≠0/\V(y) B=(V(y) g)^2*(V(y) h)^3*d.d2 y:=by
  obtain⟨c,o,t,e⟩:=z.track
  let T:=s.filter (fun y=>V(y) (c*g)≠0)
  have b:(s\T).card<=(c*g).natDegree:=by
   by_contra! n
   apply mul_ne_zero o z.LS.gn
   apply sep n
   intro y j
   obtain⟨j,r⟩:=Finset.mem_sdiff.mp j
   exact Classical.byContradiction fun k=>r (Finset.mem_filter.mpr ⟨j,k⟩)
  have l:T⊆s:=Finset.filter_subset _ _
  refine⟨T,l,?_,?_⟩
  ·have a:=natDegree_mul_le (p:=c) (q:=g)
   have m:=Finset.card_sdiff_add_card_eq_card l
   omega
  intro y j
  obtain⟨j,p⟩:=Finset.mem_filter.mp j
  rw[map_mul] at p
  refine⟨right_ne_zero_of_mul p,?_⟩
  apply mul_left_cancel₀ (left_ne_zero_of_mul p)
  rw[e y j,Z]
  ring
lemma KT {α β:Type} [DecidableEq α] [DecidableEq β] {U:Finset α} {T:Finset β} {v:α→β}
  (i:Set.InjOn v ↑U) (s:T⊆U.image v):
  ∃Y:Finset α,Y⊆U/\T.card=Y.card/\(∀y∈Y,v y∈T):=by
  let Y:=U.filter (fun y=>v y∈T)
  have y:Y⊆U:=Finset.filter_subset _ _
  have e:T=Y.image v:=by
   ext t
   constructor
   ·intro c
    obtain⟨a,b,e⟩:=Finset.mem_image.mp (s c)
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨b,e.symm ▸ c⟩,e⟩
   intro c
   obtain⟨a,b,rfl⟩:=Finset.mem_image.mp c
   exact(Finset.mem_filter.mp b).2
  exact⟨Y,y,(congrArg Finset.card e).trans (Finset.card_image_of_injOn (i.mono (show (↑Y:Set α)⊆↑U from y))),
   fun a b=>(Finset.mem_filter.mp b).2⟩
