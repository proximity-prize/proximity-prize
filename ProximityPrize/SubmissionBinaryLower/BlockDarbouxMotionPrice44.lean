import ProximityPrize.SubmissionBinaryLower.BlockDarbouxTiltPeak51
set_option Elab.async false
set_option linter.all false
section UnitQuarticDrop60
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.uco
open Polynomial ubi FifthJet A6Z Module Block
open scoped Classical
variable {K:Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("p")" => eval₂RingHom φ p
variable {d:AEP (FractionRing K[X])} (N:Native (F:=K) d)
variable {h f A B g Γ R:Nd K}
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
theorem Myg {n:ℕ} (u:E→E) (an:A≠0)
  (ac:A.natDegree≤n) (bc:B.natDegree≤n)
  (root:∀ a:K[X],a.derivative=0→∃ z,a=z^2)
  (ay:B1i A B=0) (ax:CHZ A B=0) (s:Finset E)
  (byZ:∀y∈s,V(y) B=V(y) A*(u y)^2):
  ∃ C F:Nd K,C≠0∧C.natDegree≤n∧F.natDegree≤n∧
    ∀y∈s,V(y) F=V(y) C*(u y):=by
 obtain ⟨B',A',c,rel,rfl,rfl⟩:=UniqueFactorizationMonoid.exists_reduced_factors' B A an
 have ca:=mul_ne_zero_iff.mp an
 obtain ⟨Kc,AUl⟩:=remove c A' B' ca.1 ay ax
 obtain ⟨ya,xa,yb,xb⟩:=LJ6 ca.2 rel.symm Kc AUl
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
  linear_combination V(y) c*e+
   (V(y) c^2*V(y) a^2*(u y)^2)*CharTwo.two_eq_zero (R:=E)
include N in
theorem SF0 (p:A9x h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (byZ:V(y) B=V(y) A*Z h d y^4):
  V(y) (h*CHZ A B+f*B1i A B)=0∧
  V(y) (h*(B*J51 h f A-A*J51 h f B))=V(y) (B1i A B)*Z h d y:=by
 constructor
 ·have eq:h*CHZ A B+f*B1i A B=A*D51 h f B-B*D51 h f A:=by
   unfold CHZ B1i D51;ring
  rw[eq,map_sub,map_mul,map_mul,evD N y dy,evD N y dy,byZ,d.m1,(d.BSv _).1,mul_zero,zero_add]
  ring
 have b:=evJ N y dy B
 have a:=evJ N y dy A
 rw[byZ,d.m2,(d.BSv _).1,(d.BSv _).2.1,mul_zero,mul_zero,add_zero,zero_add] at b
 unfold Z at b
 unfold B1i
 simp only[map_mul,map_sub,byZ,Z]
 linear_combination -V(y) A*V(y) h*b+V(y) A*V(y) h*(V(y) h^3*d.d2 y)^4*a
include N in
theorem Myh (p:A9x h f) (hn:h≠0)
  (root:∀ a:K[X],a.derivative=0→∃ z,a=z^2)
  (hm:h.natDegree≤5) (fm:f.natDegree≤5)
  (an:A≠0) (ac:A.natDegree≤248) (bc:B.natDegree≤248)
  (many:12000<s.card)
  (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (byZ:∀y∈s,V(y) B=V(y) A*Z h d y^4):
  ∃ F g:Nd K,BmL d h f F g 1300 s:=by
 have cmp (y:E) (ys:y∈s):=SF0 N p y (dy y ys) (byZ y ys)
 by_cases sy:B1i A B=0
 ·have sx:CHZ A B=0:=by
   apply (mul_eq_zero.mp _).resolve_left hn
   have bd:(CHZ A B).natDegree≤496:=
    ds ((dm ac ((D2r B).trans bc)).trans (by decide))
      ((dm bc ((D2r A).trans ac)).trans (by decide))
   apply sep ((dm hm bd).trans_lt (by omega:501<s.card))
   intro y ys
   have eq:=(cmp y ys).1
   rw[sy,mul_zero,add_zero] at eq
   exact eq
  obtain ⟨C,F,cn,cc,fc,y⟩:=Myg (fun y=>Z h d y^2) an ac bc root sy sx s
    (fun y hy=>by rw[←pow_mul];exact byZ y hy)
  obtain ⟨T,U,tn,td,ud,q⟩:=Ofr N p hn root hm fm cn cc fc s (by omega) dy y
  exact recover N p hn root hm fm T U tn (td.trans (by decide:_≤1285)) (ud.trans (by decide)) s (by omega) dy q
 have da:=(natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans ac)
 have db:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bc)
 have bd:(B1i A B).natDegree≤1285:=ds ((dm ac db).trans (by decide)) ((dm bc da).trans (by decide))
 have ja:=DeC hm fm A
 have jb:=DeC hm fm B
 have sj:=(natDegree_sub_le (B*J51 h f A) (A*J51 h f B)).trans
   (max_le_max (dm bc ja) (dm ac jb))
 exact recover N p hn root hm fm _ _ sy bd ((dm hm sj).trans (by omega))
   s (by omega) dy (fun y hy=>(cmp y hy).2)
include N in
theorem SBV (p:A9x h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (byZ:V(y) B=V(y) A*Z h d y^8):
  V(y) (h*CHZ A B+f*B1i A B)=0∧
  V(y) (h*(B*J51 h f A-A*J51 h f B))=V(y) (B1i A B)*Z h d y:=by
 have p8:Z h d y^8=(Z h d y^2)^4:=by ring
 constructor
 ·have eq:h*CHZ A B+f*B1i A B=A*D51 h f B-B*D51 h f A:=by
   unfold CHZ B1i D51;ring
  rw[eq,map_sub,map_mul,map_mul,evD N y dy,evD N y dy,byZ,p8,d.m1,(d.BSv _).1,mul_zero,zero_add]
  ring
 have b:=evJ N y dy B
 have a:=evJ N y dy A
 rw[byZ,p8,d.m2,(d.BSv _).1,(d.BSv _).2.1,mul_zero,mul_zero,add_zero,zero_add,←p8] at b
 unfold Z at b
 unfold B1i
 simp only[map_mul,map_sub,byZ,Z]
 linear_combination -V(y) A*V(y) h*b+V(y) A*V(y) h*(V(y) h^3*d.d2 y)^8*a
include N in
theorem SBW (p:A9x h f) (hn:h≠0)
  (root:∀ a:K[X],a.derivative=0→∃ z,a=z^2)
  (hm:h.natDegree≤5) (fm:f.natDegree≤5)
  (an:A≠0) (ac:A.natDegree≤124) (bc:B.natDegree≤124)
  (many:12000<s.card)
  (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (byZ:∀y∈s,V(y) B=V(y) A*Z h d y^8):
  ∃ F g:Nd K,BmL d h f F g 1300 s:=by
 have cmp (y:E) (ys:y∈s):=SBV N p y (dy y ys) (byZ y ys)
 by_cases sy:B1i A B=0
 ·have sx:CHZ A B=0:=by
   apply (mul_eq_zero.mp _).resolve_left hn
   have bd:(CHZ A B).natDegree≤248:=
    ds ((dm ac ((D2r B).trans bc)).trans (by decide))
      ((dm bc ((D2r A).trans ac)).trans (by decide))
   apply sep ((dm hm bd).trans_lt (by omega:253<s.card))
   intro y ys
   have eq:=(cmp y ys).1
   rw[sy,mul_zero,add_zero] at eq
   exact eq
  obtain ⟨C,F,cn,cc,fc,y⟩:=Myg (fun y=>Z h d y^4) an ac bc root sy sx s
    (fun y hy=>by rw[←pow_mul];exact byZ y hy)
  exact Myh N p hn root hm fm cn (cc.trans (by decide)) (fc.trans (by decide)) many dy y
 have da:=(natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans ac)
 have db:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bc)
 have bd:(B1i A B).natDegree≤1285:=ds ((dm ac db).trans (by decide)) ((dm bc da).trans (by decide))
 have ja:=DeC hm fm A
 have jb:=DeC hm fm B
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
open Polynomial ubi FifthJet A6Z Module Block
open scoped Classical
variable {K:Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("p")" => eval₂RingHom φ p
variable {d:AEP (FractionRing K[X])} (N:Native (F:=K) d)
variable {h f A B g Γ R:Nd K}
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
include N in
theorem SFz (p:A9x h f) (hn:h≠0)
  (root:∀ a:K[X],a.derivative=0→∃ z,a=z^2)
  (hm:h.natDegree≤5) (fm:f.natDegree≤5)
  (many:12000<s.card) (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (no:¬∃F g:Nd K,BmL d h f F g 1300 s)
  (ac:A.natDegree≤248) (bc:B.natDegree≤248)
  (eq:∀y∈s,V(y) B=V(y) A*Z h d y^4):A=0∧B=0:=by
 by_cases an:A=0
 ·refine ⟨an,sep (bc.trans_lt (by omega:248<s.card)) ?_⟩
  intro y hy
  rw[eq _ hy,an,map_zero,zero_mul]
 exact (no (Myh N p hn root hm fm an ac bc many dy eq)).elim
include N in
theorem SfW (p:A9x h f) (hn:h≠0)
  (root:∀a:K[X],a.derivative=0→∃z,a=z^2)
  (hm:h.natDegree≤5) (fm:f.natDegree≤5)
  (many:12000<s.card) (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (P:M→Block K) (q:∀u,(P u).LW h d s)
  (inj:∀u,(P u).mid=0→(P u).e=0→(P u).top=0→u=0)
  (tc:∀u,(P u).Kw 124) (pc:∀u,(P u).top.natDegree≤14)
  (FG6:∀w:Finset E,∃t⊆w,t.card≤11∧∀u,(∀y∈t,V(y) (P u).top=0)→
   ∀y∈w,V(y) (P u).top=0)
  (Z:Finset E) (L5:Z⊆s) (L6:140≤Z.card)
  (find:∀r:Finset E,r⊆Z→ r.card≤11→
    ∃u:M,u≠0∧∀y∈r,V(y) (P u).mid=0):
  ∃ F g:Nd K,BmL d h f F g 1300 s:=by
 by_contra no
 have fr:=fun {A B:Nd K}=>SFz (A:=A) (B:=B) N p hn root hm fm many dy no
 have base (u:M) (un:u≠0):(P u).top≠0:=by
  intro z
  have jj:(P u).mid=0∧(P u).e=0:=by
   refine fr ((tc u).1.trans (by decide)) ((tc u).2.1.trans (by decide)) ?_
   intro y hy
   rw[q u y hy,z,map_zero,zero_mul,add_zero]
  exact un (inj u jj.1 jj.2 z)
 obtain ⟨u,hu,_⟩:=find ∅ (Finset.empty_subset _) (by simp)
 have mn:(P u).mid≠0:=by
  intro z
  apply no
  refine SBW N p hn root hm fm (base u hu) (tc u).2.2 (tc u).2.1 many dy ?_
  intro y hy
  rw[q u y hy,z,map_zero,zero_mul,zero_add]
 let W:=Z.filter (fun y=>V(y) (P u).mid≠0)
 have sz:15≤W.card:=by
  have bound:(Z\W).card≤124:=by
   by_contra! z
   apply mn
   refine sep ((tc u).1.trans_lt z) ?_
   intro y hy
   obtain ⟨ys,n⟩:=Finset.mem_sdiff.mp hy
   exact Classical.byContradiction fun h=>n (Finset.mem_filter.mpr ⟨ys,h⟩)
  have:=Finset.card_sdiff_add_card_eq_card (show W⊆Z from Finset.filter_subset _ _)
  omega
 obtain ⟨r,rw,rc,rt⟩:=FG6 W
 obtain ⟨v,hv,dv⟩:=find r (rw.trans (Finset.filter_subset _ _)) rc
 have AFX:(P u).top*(P v).mid-(P v).top*(P u).mid=0:=by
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
 have a:=congrArg (V(y)) (sub_eq_zero.mp AFX)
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
open Polynomial ubi FifthJet A6Z Module Block
open scoped Classical
variable {K:Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("p")" => eval₂RingHom φ p
variable {d:AEP (FractionRing K[X])} (N:Native (F:=K) d)
variable {h f A B g Γ R:Nd K}
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
include N in
theorem Mx6 (p:A9x h f) (hn:h≠0)
  (root:∀a:K[X],a.derivative=0→∃z,a=z^2)
  (hm:h.natDegree≤5) (fm:f.natDegree≤5) (many:12000<s.card)
  (dy:∀y∈s,V(y) f=V(y) h*d.d1 y) (ny:∀y∈s,V(y) h≠0)
  (F:uoK K M) (inj:F.faithful) (flat:F.flat h f)
  (q:∀u,∀y∈s,F.out y (uiC h f d y) u=0)
  (tc:∀u,(F.shift (S51 h f) u).Kw 124)
  (pc:∀u,(F.top u).natDegree≤14)
  (kp:0<k)
  (Z:Finset E) (ss:Z⊆s) (sz:140≤Z.card)
  (d4:∀y∈Z,RA k (F.four y))
  (FG6:∀w:Finset E,∃t⊆w,t.card≤11∧∀u,(∀y∈t,V(y) (F.top u)=0)→
   ∀y∈w,V(y) (F.top u)=0)
  (vK:11*k<finrank K M):
  ∃ A g:Nd K,BmL d h f A g 1300 s:=by
 refine SfW N p hn root hm fm many dy (F.shift (S51 h f))
   (fun u=>F.ok u (q u)) (F.Ifb _ inj) tc pc FG6 Z ss sz ?_
 intro r rs sz
 have h1 (y:E) (hy:y∈r):∃v:EX6 K M k,∀u,v.pull u=0→F.four y u=0:=
   OUH N kp y (dy y (ss (rs hy))) (ny y (ss (rs hy))) F.mid flat (d4 y (rs hy))
 choose a ha using h1
 obtain ⟨u,nn,f₁⟩:=ST6 r a
   (lt_of_le_of_lt (Nat.mul_le_mul_right k sz) vK)
 exact ⟨u,nn,fun y hy=>ha y hy u (f₁ y hy)⟩
end ProximityPrize.SubmissionBinaryLower.ucH.uco
end
end UnitQuarticExtract60

section UnitBlockDarbouxSharpCC51
local notation (priority := high) "X" => Polynomial.X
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
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
variable {h f A B g Γ R:Nd K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
variable {P Q:K[X]} {i k m r:ℕ}
namespace B5N
variable (p q:B5N K)
def CeL (c:K[X]) (t:ℕ):B5N K where
 P:=p.P
 depth:=p.depth
 mass:=p.mass
 t:=t
 r:=p.r
 G:=p.G+(C c)^2*p.W
 W:=p.W
omit [CharP K 2] in
theorem LJn (t:ℕ) (e:t=p.t):p.CeL 0 t=p:=by
 simp[CeL,e]
theorem LJm {c:K[X]} (sz:X^3∣c)
  (a:p.link q) (le:p.t≤3+p.r) (t:ℕ):(p.CeL c p.t).link (q.CeL c t):=by
 refine ⟨a.step,a.share,?_,a.dw,?_,a.sw⟩
 ·have h:Bgb q.P p.depth 3 ((C c)^2):=by
   have u:order q.P p.depth 3 (C c):=by
    obtain ⟨z,e⟩:=sz
    rw[order,CLo,C_comp,e,map_mul]
    exact dvd_mul_right _ _
   simpa only [Bgb,Nat.mul_comm 2] using u.pow 2
  have q0:=a.dg.add ((h.mul a.dw).weaken le)
  simp only[CeL]
  rw[add_add_add_comm,←mul_add]
  exact q0
 obtain ⟨U,hu⟩:=a.sg
 obtain ⟨V,hv⟩:=a.sw
 refine ⟨U+C c*V,?_⟩
 simp only[CeL,hu,hv,CharTwo.add_sq,mul_pow]
theorem OlI {c:K[X]} (sz:X^3∣c)
  (a:(empty K).link p) (t:ℕ):(empty K).link (p.CeL c t):=by
 have v:=(empty K).LJm p sz a (by simp[empty]) t
 simpa only [empty,CeL,mul_zero,add_zero] using v
end B5N
section
def B5N.UZ (s:B5N K) (h f H:Nd K) (d:AEP E) (y:E):=
 high s.depth (y-φ s.P)∧high (2*s.r) (V(y) (R51 h f)+V(y) s.W)∧
 high (2*s.t) (uiC h f d y+V(y) (H*R51 h f)+V(y) s.G)
def EXX (mode:Bool) (h:Nd K) (c:K[X]):=DbB mode h+(C c)^2
namespace DFS
variable (p:DFS h f) (y:FractionRing K[X])
theorem LPu (s:B5N K) (c:K[X]) (mode:Bool) (t:ℕ):
  V(y) (EXX mode h c*R51 h f)+V(y) (s.CeL c t).G=
   V(y) (DbB mode h*R51 h f)+V(y) s.G+(φ c)^2*(V(y) (R51 h f)+V(y) s.W):=by
 simp only[EXX,B5N.CeL,map_add,map_mul,map_pow]
 rw[show V(y) (C c)=φ c from eval₂_C φ y]
 ring
include N in
theorem UZ (p₀:A9x h f) (mode:Bool) (mass:ℕ)
  (dy:V(y) f=V(y) h*d.d1 y) (hy:high p.depth (y-φ p.P)):
  (p.CR4 mode mass).UZ h f (DbB mode h) d y:=
 ⟨hy,p.marks N p₀ mode y dy hy⟩
include N in
theorem Ofd (p₀:A9x h f) (mode:Bool) (mass:ℕ)
  (dy:V(y) f=V(y) h*d.d1 y) (hy:high p.depth (y-φ p.P))
  {c:K[X]} (sz:high 3 (φ c))
  (le:BvG mode p.depth p.height≤3+ByR p.depth p.height):
  let s:=p.CR4 mode mass
  (s.CeL c s.t).UZ h f (EXX mode h c) d y:=by
 let s:=p.CR4 mode mass
 have v:s.UZ h f (DbB mode h) d y:=p.UZ N y p₀ mode mass dy hy
 refine ⟨hy,v.2.1,?_⟩
 rw[add_assoc,LPu,←add_assoc,←add_assoc]
 exact v.2.2.add (((sz.pow 2).mul v.2.1).down (show 2*s.t≤3*2+2*s.r from by
  change 2*BvG mode p.depth p.height≤3*2+2*ByR p.depth p.height;omega))
include N in
theorem Otf (p₀:A9x h f) (mass:ℕ)
  (dy:V(y) f=V(y) h*d.d1 y) (hy:high p.depth (y-φ p.P))
  {c:K[X]} (sz:high 3 (φ c))
  (le:3=ByR p.depth p.height)
  (good:high 5 (V(y) h+φ (X:K[X])*φ c)):
  ((p.CR4 true mass).CeL c 7).UZ h f (EXX true h c) d y:=by
 let s:=p.CR4 true mass
 have v:s.UZ h f (DbB true h) d y:=p.UZ N y p₀ true mass dy hy
 refine ⟨hy,v.2.1,?_⟩
 rw[add_assoc,LPu,←add_assoc,←add_assoc]
 have rv:high 6 (V(y) (R51 h f)+V(y) (p.W^2)):=by
  have e:=v.2.1
  change high (2*ByR p.depth p.height) _ at e
  rw[←le] at e
  exact e
 rw[show (p.CR4 true mass).G=Dnd true h f p.W from rfl,LPt N p₀ dy]
 exact high.Bhp N good rv sz
end DFS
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
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
namespace ufD
open Module
variable {L:Type} [Field L] [Algebra K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
def BVJ (r b T:K[X]) (mr mb D s:ℕ) (v:E):Prop:=
 ∃G:K[X],(G≠0→G.natDegree+s≤D)∧T^2∣G∧φ G*φ r^(2*mr)=φ b^(2*mb)*v
variable {r b T:K[X]} {mr mb D s:ℕ} {v v':FractionRing K[X]}
omit [CharP K 2] in
theorem BVJ.zero:BVJ r b T mr mb D s 0:=
 ⟨0,by simp,dvd_zero _,by rw[map_zero,zero_mul,mul_zero]⟩
omit [CharP K 2] in
theorem BVJ.add (u:BVJ r b T mr mb D s v) (w:BVJ r b T mr mb D s v'):
  BVJ r b T mr mb D s (v+v'):=by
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
theorem BVJ.mul (u:BVJ r b T mr mb D s v) (a:K):
  BVJ r b T mr mb D s (φ (C a)*v):=by
  obtain ⟨g,gs,gd,ge⟩:=u
  refine ⟨C a*g,?_,dvd_mul_of_dvd_right gd _,by rw[map_mul,mul_assoc,ge,mul_left_comm]⟩
  intro ng
  have t:=natDegree_mul_le (p:=C a) (q:=g)
  rw[natDegree_C] at t
  have:=gs (right_ne_zero_of_mul ng)
  omega
omit [CharP K 2] in
theorem CHD.projectTall {p:L→ₗ[K]K} {x:FractionRing L[X]} (a:CHD p x v)
  (rn:r≠0) (t:BVJ (μ r) (μ b) (μ T) mr mb D s x):BVJ r b T mr mb D s v:=by
  obtain ⟨g,gs,gd,ge⟩:=t
  have n:φ r≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr rn
  have nz:ψ (μ r) ≠0:=by rw[←unS];exact (_root_.map_ne_zero _).mpr n
  have s:=a.scale (φ b^(2*mb)/φ r^(2*mr))
  rw[map_div₀,map_pow,map_pow,unS,unS,div_mul_eq_mul_div,←ge,
   mul_div_cancel_right₀ _ (pow_ne_zero _ nz)] at s
  refine ⟨C6v p g,?_,Ofb p (by rw[map_pow];exact gd),?_⟩
  ·intro ng
   have t:(C6v p g).natDegree≤g.natDegree:=by
    rw[natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw[u8n,coeff_eq_zero_of_natDegree_lt hi,map_zero]
   have:=gs (by rintro rfl;rw[M49] at ng;contradiction)
   omega
  rw[s.recover,div_mul_eq_mul_div,div_mul_cancel₀ _ (pow_ne_zero _ n)]
omit [CharP K 2] in
theorem BVJ.Adi (bn:b≠0)
  (vK:D<2*T.natDegree+s) (c:BVJ r b T mr mb D s v):v=0:=by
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
theorem BVJ.KX {A:Type} {f:A→E} (rn:r≠0) (bn:b≠0)
  (tn:T≠0) {k:ℕ} (kp:0<k) (vK:D<2*(k+T.natDegree)+s)
  (c:∀a,BVJ r b T mr mb D s (f a)):RA k f:=by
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
   rw[map_mul,map_pow,map_pow,map_pow,←pow_mul,←pow_mul,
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
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
namespace ufD
open Module
variable {L:Type} [Field L] [Algebra K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "φ("y")" => eval₂RingHom (algebraMap K[X] E) y
local notation "ψ("y")" => eval₂RingHom (algebraMap L[X] EL) y
local notation "σ" => BU8 K L
variable [CharP L 2]
namespace AkP
variable (q:AkP) (p:L→ₗ[K]K) (r m:K[X]) (a:q.space L)
variable (y z:FractionRing K[X]) (h f:Nd K)
def EVl (q:AkP) (D:ℕ) (s:Fin 2→ℕ) (h f:Nd K) (r m b tP At8:K[X]) (y z:E) (a:q.space K):=
 let F:=q.family h f r m
 BVJ r b tP q.M q.M D (s 0) (F.out y z a)∧
 BVJ r b At8 (q.M-24) (q.M-32) D (s 1) (F.four y a)
variable (b tP At8:K[X]) (D:ℕ) (s:Fin 2→ℕ)
theorem OZA (rn:r≠0)
  (ht:q.EVl D s (h.map μ) (f.map μ) (μ r) (μ m) (μ b) (μ tP) (μ At8)
    (σ y) (σ z) a):
  q.EVl D s h f r m b tP At8 y z (q.FEt p a):=by
  have e:=q.Jip p r m a y h f 0
  have c:=q.Jip p r m a y h f 1
  have t:=q.Jip p r m a y h f 2
  have c4:=c.times (z^4)
  have t8:=t.times (z^8)
  rw[map_pow] at c4 t8
  exact ⟨((c4.add e).add t8).projectTall rn ht.1,c.projectTall rn ht.2⟩
theorem Sfi (rn:r≠0) (U:Submodule L (q.space L))
  (ok:∀a∈U,q.EVl D s (h.map μ) (f.map μ) (μ r) (μ m) (μ b) (μ tP) (μ At8)
    (σ y) (σ z) a):
  ∀u∈q.EXm U,q.EVl D s h f r m b tP At8 y z u:=by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx=>
   obtain ⟨a,ha,p,rfl⟩:=hx
   exact q.OZA p r m a y z h f b tP At8 D s rn (ok a ha)
  | zero=>
   simp only[EVl,uoK.out,uoK.four,map_zero,zero_mul,add_zero]
   exact ⟨BVJ.zero,BVJ.zero⟩
  | add x w _ _ hx hw=>
   unfold EVl at*
   simp only[uoK.out,uoK.four,map_add,add_mul] at*
   refine ⟨?_,?_⟩
   ·convert hx.1.add hw.1 using 1;ring
   ·exact hx.2.add hw.2
  | smul a x _ hx=>
   unfold EVl at*
   simp only[uoK.out,uoK.four,map_smul,ufD.C6D,map_mul,evC,mul_assoc,←mul_add] at*
   exact ⟨hx.1.mul _,hx.2.mul _⟩
end AkP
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
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
namespace ufD
variable {h f:Nd K}
section
omit [CharP K 2] in
theorem Itl (A:Nd K):(ABp A).natDegree≤A.natDegree:=by
 rw[natDegree_le_iff_coeff_eq_zero]
 intro j hj
 rw[ATa,coeff_eq_zero_of_natDegree_lt hj,map_zero]
theorem O0g (A:Nd K):(BbA A).natDegree≤A.natDegree:=by
 rw[natDegree_le_iff_coeff_eq_zero]
 intro j hj
 rw[upm,coeff_eq_zero_of_natDegree_lt hj,map_zero]
theorem MC2 (hd:h.natDegree≤4) (fd:f.natDegree≤5):
  (R51 h f).natDegree≤5:=by
 have xs:(X:Nd K).natDegree≤1:=natDegree_X.le
 have f1:(X*ABp h).natDegree≤5:=
  natDegree_mul_le.trans (Nat.add_le_add xs ((Itl h).trans hd))
 have f2:(X*h).natDegree≤5:=natDegree_mul_le.trans (Nat.add_le_add xs hd)
 exact (natDegree_add_le _ _).trans (max_le
  ((natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le fd f1))) f2)
theorem PiW (hd:h.natDegree≤4) (fd:f.natDegree≤5):
  (S51 h f).natDegree≤13:=by
 let A:=R51 h f
 have a:A.natDegree≤5:=MC2 hd fd
 have s1:(h^2*BbA A).natDegree≤13:=
   natDegree_mul_le.trans (Nat.add_le_add (by rw[natDegree_pow];omega:(h^2).natDegree≤8)
   ((O0g A).trans a))
 have s2:(h*f*ABp A.derivative).natDegree≤13:=by
  have d:=(Itl A.derivative).trans (natDegree_derivative_le A)
  have m:=natDegree_mul_le (p:=h) (q:=f)
  exact natDegree_mul_le.trans (by omega)
 have s3:(f^2*hasseDeriv 2 A).natDegree≤13:=by
  have d:=natDegree_hasseDeriv_le A 2
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have s4:((ABp h)^2*A).natDegree≤13:=by
  have d:=Itl h
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 exact (natDegree_add_le _ _).trans (max_le
  ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le s1 s2)) s3)) s4)
namespace AkP
variable (b:AkP)
variable (r μ:K[X]) (u:b.space K)
private theorem unique (p:A9x h f) (hn:h≠0) (rn:r≠0) (j:Fin 3)
  (e:b.DEF h f r μ j u=0):∀k,u j k=0:=by
 change b.OJ r μ j 0 u+R51 h f*b.OJ r μ j 1 u=0 at e
 have y:=congrArg derivative e
 rw[derivative_add,derivative_mul,(b.clean _ _ _ _ _).2,(b.clean _ _ _ _ _).2,
  (A2Y p).2,mul_zero,add_zero,zero_add,map_zero] at y
 have v:=(mul_eq_zero.mp y).resolve_left hn
 rw[v,mul_zero,add_zero] at e
 intro k
 fin_cases k
 ·exact b.EH5 _ _ rn _ _ u e
 ·exact b.EH5 _ _ rn _ _ u v
theorem faithful (p:A9x h f) (hn:h≠0) (rn:r≠0):(b.family h f r μ).faithful:=by
 intro u e1 e0 e2
 funext j k
 fin_cases j
 ·exact b.unique r μ u p hn rn _ e0 k
 ·exact b.unique r μ u p hn rn _ e1 k
 ·exact b.unique r μ u p hn rn _ e2 k
private theorem Kj (p:A9x h f) (j:Fin 3):
  D51 h f (b.DEF h f r μ j u)=0:=by
 change D51 h f (b.OJ r μ j 0 u+R51 h f*b.OJ r μ j 1 u)=0
 simp only[D51,Bug,BK1,derivative_add,derivative_mul,(A2Y p).1,(A2Y p).2,
   (b.clean _ _ _ _ _).1,(b.clean _ _ _ _ _).2,mul_zero,add_zero,zero_add]
 rw[mul_left_comm h f,CharTwo.add_self_eq_zero]
theorem flat (p:A9x h f):(b.family h f r μ).flat h f:=
 fun u=>b.Kj r μ u p 1
def col (j:Fin 3):=max (2*b.n j 0) (5+2*b.n j 1)
def B43:=max (b.col 2+104) (max (b.col 0) (b.col 1+52))
variable (hd:h.natDegree≤4) (fd:f.natDegree≤5)
include hd fd
theorem FHc (j:Fin 3):(b.DEF h f r μ j u).natDegree≤b.col j:=
 (natDegree_add_le _ _).trans (max_le_max (b.deg r μ j 0 u)
  (natDegree_mul_le.trans (Nat.add_le_add (MC2 hd fd) (b.deg r μ j 1 u))))
theorem tc:((b.family h f r μ).shift (S51 h f) u).Kw b.B43:=by
 have d0:=b.FHc r μ u hd fd 0
 have d1:=b.FHc r μ u hd fd 1
 have d2:=b.FHc r μ u hd fd 2
 have s:=PiW hd fd
 have s4:(S51 h f^4).natDegree≤52:=by rw[natDegree_pow];omega
 have s8:(S51 h f^8).natDegree≤104:=by rw[natDegree_pow];omega
 unfold B43
 refine ⟨d1.trans (by omega),?_,d2.trans (by omega)⟩
 have H0:=(natDegree_add_le _ _).trans (max_le_max d0
   (natDegree_mul_le.trans (Nat.add_le_add d1 s4)))
 exact (natDegree_add_le _ _).trans (max_le (H0.trans (by omega))
   ((natDegree_mul_le.trans (Nat.add_le_add d2 s8)).trans (by omega)))
end AkP
end
end ufD
end uco
end
end
end ProximityPrize.SubmissionBinaryLower.ucH
end
end UnitBlockDarbouxSharpCC51

section UnitBlockDarbouxMotionPrice44
local notation (priority := high) "X" => Polynomial.X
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
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
namespace ufD
local notation "V("y")" => eval₂RingHom φ y
theorem Oot (r s U:K[X]) (rn:r≠0) (rs:IsCoprime r s):
  ∃μ:K[X],μ.natDegree≤r.natDegree∧r∣U+μ*s:=by
 obtain ⟨a,b,e⟩:=rs
 refine ⟨(b*U)%r,?_,?_⟩
 ·exact natDegree_le_natDegree (degree_mod_lt _ rn).le
 ·refine ⟨a*U+s*((b*U)/r),?_⟩
  linear_combination -U*e+s*(EuclideanDomain.mod_add_div (b*U) r) -
   (r*s*((b*U)/r))*CharTwo.two_eq_zero (R:=K[X])+(b*U*s)*CharTwo.two_eq_zero (R:=K[X])
theorem LdG (a b H:K[X]):
  (rP a b H).natDegree≤H.natDegree+b.natDegree+a.natDegree:=by
 have v:=natDegree_mul_le (p:=X) (q:=H)
 rw[natDegree_X] at v
 have m:=natDegree_mul_le (p:=X*H) (q:=b)
 have w:=natDegree_mul_le (p:=X*H*b) (q:=a)
 exact (natDegree_derivative_le _).trans (by omega)
theorem LdY (a b H:K[X]):
  (wP a b H).natDegree≤2*b.natDegree+2*H.natDegree+(rP a b H).natDegree-2:=by
 have v:=natDegree_mul_le (p:=b^2) (q:=H^2)
 rw[natDegree_pow,natDegree_pow] at v
 have m:=natDegree_mul_le (p:=b^2*H^2) (q:=rP a b H)
 exact (natDegree_hasseDeriv_le _ 2).trans (by omega)
variable {h f:Nd K} (p:A9x h f)
include N p in
theorem FIJ (a b r μ H:K[X]) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (yn:φ a=φ b*y) (hh:φ r^4*φ H=φ b^4*V(y) h)
  (rn:r≠0) (dvd:r∣a+μ*b) (D ws H₀:ℕ) (bd:b.natDegree≤D)
  (ad:a.natDegree≤ws) (cost:a.natDegree+D≤ws+r.natDegree)
  (md:μ.natDegree+2*D≤ws+r.natDegree) (hd:H.natDegree≤H₀):
  Nonempty (B4x d h f r μ b y D ws (ws+H₀) (ws+3*H₀-2)):=by
 obtain ⟨c,eq⟩:=dvd
 have er:=LdG a b H
 have wg:=LdY a b H
 refine ⟨⟨c,rP a b H,wP a b H,bd,?_,by omega,by omega,?_,
  Ih2 N p a b r H y dy yn hh,LRM N p a b r H y dy yn hh⟩⟩
 ·by_cases cn:c=0
  ·simp[cn]
  have k:=natDegree_add_le a (μ*b)
  have m:=natDegree_mul_le (p:=μ) (q:=b)
  rw[eq,natDegree_mul rn cn] at k
  omega
 ·rw[←map_mul,←eq,map_add,map_mul,yn];ring
include N p in
theorem OpQ (a b r μ H:K[X]) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (yn:φ a=φ b*y) (hh:φ r^4*φ H=φ b^4*V(y) h)
  (rn:r≠0) (dvd:r∣a+μ*b) (D ws H₀:ℕ) (bd:b.natDegree≤D)
  (ad:a.natDegree≤ws) (cost:a.natDegree+D≤ws+r.natDegree)
  (md:μ.natDegree+2*D≤ws+r.natDegree) (hd:H.natDegree≤H₀)
  (t:K[X]) (ht:t^4∣H) (tb:t∣b):
  ∃v:B4x d h f r μ b y D ws (ws+H₀) (ws+3*H₀-2),t^4∣v.e∧t^12∣v.g:=by
 obtain ⟨c,eq⟩:=dvd
 have er:=LdG a b H
 have wg:=LdY a b H
 refine ⟨⟨c,rP a b H,wP a b H,bd,?_,by omega,by omega,?_,
  Ih2 N p a b r H y dy yn hh,LRM N p a b r H y dy yn hh⟩,?_⟩
 ·by_cases cn:c=0
  ·simp[cn]
  have k:=natDegree_add_le a (μ*b)
  have m:=natDegree_mul_le (p:=μ) (q:=b)
  rw[eq,natDegree_mul rn cn] at k
  omega
 ·rw[←map_mul,←eq,map_add,map_mul,yn];ring
 ·change t^4∣rP a b H∧t^12∣wP a b H
  obtain ⟨h0,h0e⟩:=ht
  obtain ⟨b0,b0e⟩:=tb
  have ep:t^4∣rP a b H:=by
   unfold rP
   rw[show X*H*b*a=t^4*(X*h0*b*a) by rw[h0e];ring,derivative_mul,
    show (t^4).derivative=0 by rw[show t^4=(t^2)^2 by ring,derivative_pow,Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),map_zero,zero_mul,zero_mul],
    zero_mul,zero_add]
   exact dvd_mul_right _ _
  refine ⟨ep,?_⟩
  obtain ⟨e0,e0e⟩:=ep
  let ALt:=t^2*b0^2*h0^2*e0
  have eq:b^2*H^2*rP a b H=(t^3)^4*ALt:=by rw[e0e,h0e,b0e];unfold ALt;ring
  refine ⟨hasseDeriv 2 ALt,?_⟩
  apply IsFractionRing.injective K[X] E
  unfold wP
  rw[eq,← N.map2,map_mul φ,map_pow φ,d.m2,(d.BSv _).1,(d.BSv _).2.1,zero_mul,zero_mul,
    add_zero,add_zero,N.map2,map_mul φ,show t^12=(t^3)^4 by ring,map_pow φ,map_pow φ,map_pow φ]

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
 tlo:173000≤t
 thi:t≤373600
 blo:b≤10664
 zlo:z≤5071
 ilo:ix≤4949
 mix:b+z≤10664
 FpO:4*b+17*z+13*ix+172000≤t
def G1N (t b z ix δ S T c MG:ℕ):Prop:=
 ∃ (q:AkP) (k:ℕ),
  q.ws=1048575+b+2*z+ix∧q.D=b+z∧
  q.R=q.ws+(4*1048575+t+δ+4*z)∧q.W=q.ws+3*(4*1048575+t+δ+4*z)-2∧
  q.M=70∧q.B43≤124∧q.col 1≤69∧q.col 2≤12∧
  0<k∧2*q.L+12*q.D<2*S+136*z+64*MG∧
  2*q.L+12*q.D<2*(k+(S-4*T))+4*(q.W+3*q.D)+136*z∧
  11*k+c+6922*z<q.count
namespace uol
variable {t b z ix δ S T AF5 c₁ E:ℕ}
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
private def trim (n a p:ℕ):=if n*a≤p then n else n-1
private theorem K3 (n a p:ℕ):trim n a p≤n:=by unfold trim;split<;>omega
private theorem K7 (n a p:ℕ):
   (n+1)*(p+1)-((n+1)*n/2)*a≤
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
private theorem SP (f:uol t b z ix) (de:δ≤4*ix+2) (s:63069600+8*t≤S+240000)
  (j:Fin 3) (k:Fin 2):trim (nn j k) (ws b z ix-2*(b+z)) (pp t b z ix δ S j k)*(ws b z ix-2*(b+z))≤pp t b z ix δ S j k:=by
 unfold trim
 split
 ·assumption
 rcases f with ⟨ta,tb,bb,zz,ii,bz,cost65⟩
 fin_cases j<;>fin_cases k<;>norm_num[nn,pp,W,R,ws]<;>ring_nf<;>omega
private theorem KX (f:uol t b z ix) (de:δ≤4*ix+2) (s:63069600+8*t≤S+240000)
  (j:Fin 3) (k:Fin 2):
  2*pp t b z ix δ S j k+2*70*(b+z)+4*j.val*W t b z ix δ+k.val*R t b z ix δ≤
  2*(S+68*z-1-6*(b+z))+12*(b+z)+(52*j.val+5*k.val)*(b+z):=by
 rcases f with ⟨ta,tb,bb,zz,ii,bz,cost65⟩
 fin_cases j<;>fin_cases k<;>norm_num[pp,W,R,ws]<;>ring_nf<;>omega
private def K2 (f:uol t b z ix) (de:δ≤4*ix+2) (s:63069600+8*t≤S+240000):AkP where
 D:=b+z
 ws:=ws b z ix
 R:=R t b z ix δ
 W:=W t b z ix δ
 M:=70
 L:=S+68*z-1-6*(b+z)
 n:=fun j k=>trim (nn j k) (ws b z ix-2*(b+z)) (pp t b z ix δ S j k)
 P:=pp t b z ix δ S
 Yw:=by have:=f.blo;unfold ws;omega
 vK:=by rcases f with ⟨ta,tb,bb,zz,ii,bz,cost65⟩;unfold W;omega
 den:=by
  intro j k
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (K3 _ _ _) _) _)
    (by fin_cases j<;>fin_cases k<;>decide)
 SP:=SP f de s
 KX:=KX f de s
private theorem dim (f:uol t b z ix) (de:δ≤4*ix+2) (s:63069600+8*t≤S+240000):
  (K2 f de s).B43≤124∧(K2 f de s).col 1≤69∧(K2 f de s).col 2≤12:=by
 have col (j:Fin 3):(K2 f de s).col j≤max (2*nn j 0) (5+2*nn j 1):=
  max_le_max (Nat.mul_le_mul_left _ (K3 _ _ _)) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (K3 _ _ _)) _)
 have c0:(K2 f de s).col 0≤124:=col 0
 have c1:(K2 f de s).col 1≤69:=col 1
 have c2:(K2 f de s).col 2≤12:=col 2
 unfold AkP.B43
 omega
private def MO (t b z ix δ:ℕ):=15635301307+13826*b+15109*z+1177*t+1177*δ+10203*ix
private def KY (q:AkP) (j:Fin 3) (k:Fin 2):ℕ:=
 (q.n j k+1)*(q.P j k+1)-((q.n j k+1)*q.n j k/2)*(q.ws-2*q.D)
private theorem K6 (q:AkP):
  q.count=KY q 0 0+KY q 0 1+KY q 1 0+KY q 1 1+KY q 2 0+KY q 2 1:=by
 simp[AkP.count,KY,Fin.sum_univ_succ,add_assoc]
private theorem K9 (N U S V C:ℕ):
  2*(N+1)*S+(N+1)*V≤2*((N+1)*((2*S-2+V-C)/2+1)-((N+1)*N/2)*U)
    +(N+1)*(1+C)+2*((N+1)*N/2)*U:=by
 have p:2*S+V≤2*((2*S-2+V-C)/2)+C+3:=by omega
 have y:=Nat.mul_le_mul_left (N+1) p
 have z:=(show ∀ x y:ℕ,x≤x-y+y from by omega) ((N+1)*((2*S-2+V-C)/2+1)) (((N+1)*N/2)*U)
 linarith only[y,z]
private theorem K8 (f:uol t b z ix) (de:δ≤4*ix+2) (s:63069600+8*t≤S+240000):
  404*S+13844*z≤2*(K2 f de s).count+MO t b z ix δ:=by
 have AwS (j:Fin 3) (k:Fin 2):2*(nn j k+1)*(S+68*z)+(nn j k+1)*((52*j.val+5*k.val)*(b+z))
   ≤2*KY (K2 f de s) j k+(nn j k+1)*(1+(2*70*(b+z)+4*j.val*W t b z ix δ+k.val*R t b z ix δ))
    +2*((nn j k+1)*nn j k/2)*(ws b z ix-2*(b+z)):=by
  apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2
   (K7 (nn j k) (ws b z ix-2*(b+z)) (pp t b z ix δ S j k))) _) _)
  exact K9 (nn j k) (ws b z ix-2*(b+z)) (S+68*z) ((52*j.val+5*k.val)*(b+z))
   (2*70*(b+z)+4*j.val*W t b z ix δ+k.val*R t b z ix δ)
 have bu:(ws b z ix-2*(b+z))+b=1048575+ix:=by have:=f.blo;unfold ws;omega
 have K4:=AwS 0 0
 have K5:=AwS 0 1
 have a10:=AwS 1 0
 have a11:=AwS 1 1
 have a20:=AwS 2 0
 have a21:=AwS 2 1
 norm_num[nn,W,R,ws] at bu K4 K5 a10 a11 a20 a21
 rw[K6]
 unfold MO
 linarith only[bu,K4,K5,a10,a11,a20,a21]
private def amt (t b z ix δ T:ℕ):=2*T-(W t b z ix δ+3*(b+z))
private theorem positive (f:uol t b z ix) (de:δ≤4*ix+2) (tr:6911860+2*t≤T+255000) (AD1:13631475+4*b+17*z+ix+3*t+3*δ≤2*T):
  2≤amt t b z ix δ T:=by
 rcases f with ⟨ta,tb,bb,zz,ii,bz,cost65⟩
 unfold amt W
 omega
--Spend the extra 32 orders once on the length. Raising k by the oY
--Ba7 keeps the second inequality valid even without any new AFp there.
private theorem CdF {c MG:ℕ} (f:uol t b z ix) (de:δ≤4*ix+2)
  (s:63069600+8*t≤S+240000)
  (tr:6911860+2*t≤T+255000)
  (AD1:13631475+4*b+17*z+ix+3*t+3*δ≤2*T)
  (vK:2*c+44*amt t b z ix δ T+MO t b z ix δ<404*S+12224*MG):G1N t b z ix δ S T c MG:=by
 have BDH:63069600+8*t≤(S+32*MG)+240000:=by omega
 obtain ⟨ht,hc,hd⟩:=dim f de BDH
 have hk:=positive f de tr AD1
 refine ⟨K2 f de BDH,2*amt t b z ix δ T+32*MG,rfl,rfl,rfl,?_,rfl,ht,hc,hd,
  by omega,?_,?_,?_⟩
 ·change W t b z ix δ=ws b z ix+3*(4*1048575+t+δ+4*z)-2
  unfold W ws
  omega
 ·change 2*((S+32*MG)+68*z-1-6*(b+z))+12*(b+z)<2*S+136*z+64*MG
  have:=f.blo
  have:=f.zlo
  have:=f.tlo
  omega
 ·dsimp only[K2,amt]
  have:=f.blo
  have:=f.zlo
  have:=f.tlo
  omega
 ·have:=K8 f de BDH
  omega
def GAc (t b z ix δ S T E MG AF5 c₁:ℕ) (AB3:ℕ:=0):Prop:=
 2*(149*AF5+101*c₁)+250*MO t b z ix δ+40804*(7257940+2*E)<
   250*(404*S+44*(W t b z ix δ+3*(b+z)))+18804*T+3382432*MG+3056000*AB3
theorem Skh {t b z ix δ S T E MG AF5 c₁ AB3:ℕ}
  (cost:2*(149*AF5+101*c₁)+250*(15635301307+13826*b+15109*z+1177*t+1177*δ+10203*ix)+40804*(7257940+2*E)<
   250*(404*S+44*(13631473+b+14*z+ix+3*t+3*δ+3*(b+z)))+18804*T+3382432*MG+3056000*AB3):
  GAc t b z ix δ S T E MG AF5 c₁ AB3:=cost
/--With six copies of the residual degree in the second AHA,AwS
    cancelled degree supplies eight Ibh units to the second CdF. -/
theorem LXq {MG AB3:ℕ} (f:uol t b z ix) (de:δ≤4*ix+2) (e:E+3*1476660=4*1048575+t+62680)
  {D3i:ℕ} (s:64471600+8*E≤S+D3i) (sd:D3i≤133500) (tr:7257940+2*E+D3i≤T+255000)
  (AD1:13631475+4*b+17*z+ix+3*t+3*δ≤2*T)
  (cost:GAc t b z ix δ S T E MG AF5 c₁ AB3):
  G1N t b z ix δ S T AF5 (MG+AB3)∨G1N t b z ix δ (S+T+8*MG-(7257940+2*E)) T c₁ (MG+AB3):=by
 have ht:6911860+2*t≤T+255000:=by omega
 by_cases a:2*AF5+44*amt t b z ix δ T+MO t b z ix δ<404*S+12224*(MG+AB3)
 ·exact Or.inl (CdF f de (by omega) ht AD1 a)
 refine Or.inr (CdF f de (by omega) ht AD1 ?_)
 have:=positive f de ht AD1
 unfold GAc at cost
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
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
variable {h f A B g Γ R:Nd K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
open Block
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
theorem BmL.clean (z:BmL d h f B g n s):
  ∃T:Finset E,T⊆s∧s.card≤T.card+n+g.natDegree∧
   ∀y∈T,V(y) g≠0∧V(y) B=(V(y) g)^2*(V(y) h)^3*d.d2 y:=by
  obtain ⟨c,cn,cd,e⟩:=z.LqW
  let T:=s.filter (fun y=>V(y) (c*g)≠0)
  have b:(s\T).card≤(c*g).natDegree:=by
   by_contra! n
   apply mul_ne_zero cn z.oI.gn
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
theorem ABT {α β:Type} [DecidableEq α] [DecidableEq β] {U:Finset α} {T:Finset β} {v:α→β}
  (i:Set.InjOn v ↑U) (s:T⊆U.image v):
  ∃Y:Finset α,Y⊆U∧T.card=Y.card∧(∀y∈Y,v y∈T):=by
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
