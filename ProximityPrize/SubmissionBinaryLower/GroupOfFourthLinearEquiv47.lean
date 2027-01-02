import ProximityPrize.SubmissionBinaryLower.LinScale60
set_option Elab.async false
set_option linter.all false
section UnitGroupOfFourthLinearEquiv47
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
set_option maxHeartbeats 900000
set_option maxHeartbeats 5000000
private lemma nwu (l p q b c k u r h v x y z:ℕ)
 (C:p+l<=122083)(top:p+q+l<=382597)(V:160072<=q)
 (f:4*(p+q+l)+l<=1048577+q\/16*(p+q+l)+l<=3555731+7*q)
 (g:4*b+l<=1048577+q\/16*b+l<=3555731+7*q)
 (U:b<=382597)(L:b<=122083+q)(P:c<=4316383+q)(E:c+p+l<=4625216)
 (M:p+l<=94000->c+p+l<=4610271)
 (n:k+2*r<=211259)(o:100*k<=8470000+72*l)
 (H:u<=k)(s:u<=h)(D:u+2*r<=q+5880)(A:1000000*(u+2*r)<=167105000000+149484*q)
 (zk:z<=k)(W:z+2*r<=q+5880)(zd:1000000*(z+2*r)<=167105000000+149484*q)
 (w:2*v+q<=c+p+l\/v+q<=2097152+b)
 (G:∀m:ℕ,1431171<=m\/(94000<p+l/\1390645<=m)->
   x<=m+4194300+2*(p+l)+k+u\/x<=m+2*v+2*u\/2*x<=2*c+v+3*(p+l)+2*(k+u))
 (S:∀m:ℕ,1431171<=m\/(94000<p+l/\1390645<=m)->
   y+l<=m+2*(p+l)+k+u\/2*(y+l)<=2*(p+q+l)+v+3*(p+l)+2*(k+u)):
 y<=1525171+p+k+u /\
 x+k+z+10*r<=6863400+l/\x+k+u+8*r+p<=6863400+l /\
 x+p+q+r<=6291455+h /\
 x+y+2*b+2*r<=8388606+2*h+l /\
 y+c+r<=6291455+h:=by
 have B:v<=2219235:=by clear*-w P L C;omega
 have Q:2*(p+q+l)+v+(p+l)<=3025456:=by clear*-B C f top;omega
 have J:y<=1525171+p+k+u:=by
  have j:=S 1431171 (.inl le_rfl)
  by_cases t:94000<p+l
  ·have R:=S 1390645 (.inr ⟨t,le_rfl⟩)
   clear*-R t Q C;omega
  clear*-j t Q;omega
 have O:94000<p+l->y<=1512728+p+k+u:=by
  intro t
  have R:=S 1390645 (.inr ⟨t,le_rfl⟩)
  clear*-R t Q C;omega
 have N:100*(k+r)<=14798000+36*l:=by clear*-o n;omega
 have T:y+c+r<=6291455+h:=by clear*-J O N E M s;omega
 refine⟨J,?_,?_,?_,?_,T⟩
 ·rcases le_or_gt (p+l) 94000 with t|t
  ·have a:=G 1431171 (.inl le_rfl)
   have d:=J
   have e:=M t
   rcases a with a|a|a
   ·rcases f with f|f
    ·linarith only[n,A,zd,Nat.zero_le l,Nat.zero_le u,t,a,f]
    ·linarith only[n,A,zd,Nat.zero_le l,Nat.zero_le u,t,a,f]
   ·rcases w with w|w
    ·linarith only[P,n,A,zd,Nat.zero_le l,Nat.zero_le z,t,e,a,w]
    ·rcases g with g|g
     ·linarith only[n,D,A,zd,Nat.zero_le l,Nat.zero_le z,a,w,g]
     ·linarith only[n,D,A,zd,Nat.zero_le l,Nat.zero_le z,a,w,g]
   ·linarith only[top,n,A,zd,B,Nat.zero_le l,Nat.zero_le z,t,e,a]
  ·have a:=G 1390645 (.inr ⟨t,le_rfl⟩)
   have d:=O t
   rcases a with a|a|a
   ·rcases f with f|f
    ·linarith only[n,D,A,zd,Nat.zero_le l,Nat.zero_le u,a,f]
    ·linarith only[n,D,A,zd,Nat.zero_le l,Nat.zero_le u,a,f]
   ·rcases f with f|f
    ·linarith only[n,A,zd,B,Nat.zero_le l,Nat.zero_le u,t,a,f]
    ·linarith only[n,A,zd,B,Nat.zero_le l,Nat.zero_le z,t,a,f]
   ·linarith only[C,top,E,n,A,zd,B,Nat.zero_le l,Nat.zero_le z,a]
 ·rcases le_or_gt (p+l) 94000 with t|t
  ·have a:=G 1431171 (.inl le_rfl)
   have d:=J
   have e:=M t
   rcases a with a|a|a
   ·linarith only[top,n,A,Nat.zero_le l,t,a]
   ·linarith only[top,n,A,B,Nat.zero_le l,t,a]
   ·linarith only[top,n,A,B,Nat.zero_le l,t,e,a]
  ·have a:=G 1390645 (.inr ⟨t,le_rfl⟩)
   have d:=O t
   rcases a with a|a|a
   ·linarith only[C,top,n,A,Nat.zero_le l,a]
   ·linarith only[C,top,n,A,B,Nat.zero_le l,a]
   ·linarith only[C,top,E,n,A,B,Nat.zero_le l,a]
 ·rcases le_or_gt (p+l) 94000 with t|t
  ·have a:=G 1431171 (.inl le_rfl)
   have d:=J
   have e:=M t
   rcases a with a|a|a
   ·rcases f with f|f
    ·linarith only[n,o,s,Nat.zero_le l,t,a,f]
    ·linarith only[n,o,s,Nat.zero_le l,t,a,f]
   ·rcases w with w|w
    ·linarith only[top,o,H,s,A,Nat.zero_le l,t,e,a,w]
    ·rcases g with g|g
     ·linarith only[o,H,s,D,Nat.zero_le l,t,a,w,g]
     ·linarith only[o,H,s,D,A,Nat.zero_le l,t,a,w,g]
   ·rcases f with f|f
    ·linarith only[n,o,s,B,Nat.zero_le l,t,e,a,f]
    ·linarith only[top,n,o,s,B,Nat.zero_le l,e,a,f]
  ·have a:=G 1390645 (.inr ⟨t,le_rfl⟩)
   have d:=O t
   rcases a with a|a|a
   ·rcases f with f|f
    ·linarith only[C,n,o,s,Nat.zero_le l,a,f]
    ·linarith only[C,n,o,s,Nat.zero_le l,a,f]
   ·rcases w with w|w
    ·linarith only[C,top,E,o,H,s,A,Nat.zero_le l,a,w]
    ·rcases g with g|g
     ·linarith only[C,o,H,s,D,Nat.zero_le l,a,w,g]
     ·linarith only[C,o,H,s,D,A,Nat.zero_le l,a,w,g]
   ·rcases f with f|f
    ·linarith only[P,E,n,o,s,B,Nat.zero_le l,a,f]
    ·linarith only[E,n,o,s,B,Nat.zero_le l,t,a,f]
 ·rcases le_or_gt (p+l) 94000 with t|t
  ·have a:=G 1431171 (.inl le_rfl)
   have d:=J
   have e:=M t
   rcases a with a|a|a
   ·rcases f with f|f
    ·rcases g with g|g
     ·linarith only[n,o,s,Nat.zero_le l,t,d,a,f,g]
     ·linarith only[n,o,s,Nat.zero_le l,t,d,a,f,g]
    ·rcases g with g|g
     ·linarith only[n,o,s,Nat.zero_le l,t,d,a,f,g]
     ·linarith only[n,o,s,Nat.zero_le l,t,d,a,f,g]
   ·rcases g with g|g
    ·rcases w with w|w
     ·linarith only[P,o,s,A,Nat.zero_le l,t,d,e,a,g,w]
     ·linarith only[o,s,D,Nat.zero_le l,t,d,a,g,w]
    ·rcases w with w|w
     ·linarith only[top,o,s,A,Nat.zero_le l,t,d,e,a,g,w]
     ·linarith only[o,s,D,A,Nat.zero_le l,t,d,a,g,w]
   ·rcases g with g|g
    ·linarith only[top,n,o,s,B,Nat.zero_le l,t,d,e,a,g]
    ·linarith only[top,n,o,s,B,Nat.zero_le l,t,d,e,a,g]
  ·have a:=G 1390645 (.inr ⟨t,le_rfl⟩)
   have d:=O t
   rcases a with a|a|a
   ·rcases f with f|f
    ·linarith only[C,L,n,o,s,Nat.zero_le l,d,a,f]
    ·linarith only[L,n,o,s,Nat.zero_le l,t,d,a,f]
   ·rcases f with f|f
    ·rcases g with g|g
     ·linarith only[o,s,D,A,B,Nat.zero_le l,d,a,f,g]
     ·linarith only[o,s,A,B,Nat.zero_le l,t,d,a,f,g]
    ·rcases g with g|g
     ·linarith only[o,s,A,B,Nat.zero_le l,t,d,a,f,g]
     ·linarith only[o,s,A,B,Nat.zero_le l,t,d,a,f,g]
   ·rcases f with f|f
    ·linarith only[L,E,n,o,s,B,Nat.zero_le l,t,d,a,f]
    ·linarith only[L,E,n,o,s,B,Nat.zero_le l,t,d,a,f]
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace HE
variable {f}(j:f.HE)
def uxH(z:K):=(j.A.natDegree+(j.h z).natDegree+f.abQ+1-290000)/2
lemma u5R(z:K)(h:j.A.natDegree+(j.h z).natDegree+f.abQ<=382597):
 j.uxH z<=46299/\j.A.natDegree+(j.h z).natDegree+f.abQ<=290000+2*j.uxH z /\
 (j.uxH z=0\/2*j.uxH z+289999<=j.A.natDegree+(j.h z).natDegree+f.abQ):=by
 unfold uxH
 omega
namespace Iu
variable {j}(p:j.Iu)
section
def auZ(z:K):=min (min 292184 (211259-2*(p.r z).natDegree)) ((8470000+72*f.abQ)/100)
lemma eVp(z:K):p.auZ z<=292184:=(min_le_left _ _).trans (min_le_left _ _)
lemma c5T{z:K}(a:p.Tt z):p.auZ z+2*(p.r z).natDegree<=211259:=by
 have:=a.rg
 unfold auZ
 omega
lemma kjC(z:K):100*p.auZ z<=8470000+72*f.abQ:=by unfold auZ;omega
lemma cap{z y:K}(s:p.aG6 z y)(b:p.Tt z):
  (s.u z).natDegree<=p.auZ z/\(j.h z).natDegree=s.B.natDegree+(s.u z).natDegree:=by
 have n:=j.hn z b.mem
 rw[s.ez] at n
 have a:(j.h z).natDegree=s.B.natDegree+(s.u z).natDegree:=by
  rw[s.ez,natDegree_mul s.bn (right_ne_zero_of_mul n)]
 have:=b.hw
 have:=b.usJ
 have:=uvx (f:=f)
 have:=s.rz
 have:=s.nz
 unfold auZ
 omega
lemma fzy{z y:K}(s:p.aG6 z y)(b:p.Tt y)(c:(p.r z).natDegree=(p.r y).natDegree):
  (s.u y).natDegree<=p.auZ z/\(j.h y).natDegree=s.B.natDegree+(s.u y).natDegree:=by
 have n:=j.hn y b.mem
 rw[s.ey] at n
 have a:(j.h y).natDegree=s.B.natDegree+(s.u y).natDegree:=by
  rw[s.ey,natDegree_mul s.bn (right_ne_zero_of_mul n)]
 have:=b.hw
 have:=b.usJ
 have:=uvx (f:=f)
 have:=s.ry
 have:=s.ny
 unfold auZ
 omega
lemma caq{z:K}(a:p.Tt z):
  j.A.natDegree+(j.h z).natDegree+f.abQ<=382597:=by
 have e:=a.aa51
 rw[j.ea _ a.mem,natDegree_mul (j.hn z a.mem) j.an,add_comm] at e
 omega
lemma nXl(b:f.axo){z:K}(a:p.Tt z):
  160072<=j.A.natDegree+(j.h z).natDegree:=by
 have d:=DF.unP _ (f.an z a.mem)
 rw[j.ea _ a.mem,natDegree_mul (j.hn z a.mem) j.an] at d
 have e:=b z a.mem
 rw[j.ea _ a.mem] at e
 omega
lemma nXm{z:K}(a:p.Tt z):
  (j.Pz z).natDegree+(j.h z).natDegree+f.abQ<=4576897:=by
 by_cases n:j.Pz z=0
 ·rw[n,natDegree_zero]
  have:=a.hw
  have:=uvx (f:=f)
  omega
 have e:=a.cc51
 rw[show f.c z=j.h z*j.Pz z from j.ec _ a.mem,
   natDegree_mul (j.hn z a.mem) n,add_comm] at e
 omega
lemma fzS{z y:K}(a:p.Tt z)(b:p.Tt y):
  (j.Pz z).natDegree+(j.h z).natDegree+2*f.abQ+(pi (f:=f) y).natDegree<=4625216 /\
   ((pi (f:=f) y).natDegree+f.abQ<=94000->(j.Pz z).natDegree+(j.h z).natDegree+2*f.abQ+(pi (f:=f) y).natDegree<=4610271):=by
 by_cases n:j.Pz z=0
 ·rw[n,natDegree_zero]
  have g:=a.hw
  have k:=uvx (f:=f)
  have l:=DF.unP _ (f.an y b.mem)
  have d:=b.aa51
  unfold pi
  omega
 have e:=b.cc70 z a.mem
 rw[show f.c z=j.h z*j.Pz z from j.ec _ a.mem,
   natDegree_mul (j.hn z a.mem) n,add_comm] at e
 unfold pi;constructor<;>omega
open DF
namespace NO
variable {p}(v:p.NO)
end NO
end
section
open DF
namespace NO
variable {p}(v:p.NO)
lemma pcd(z y:K):(v.pc z y).natDegree<=(j.h y).natDegree+(p.r z).natDegree+
   v.t.natDegree+(v.u z y).natDegree:=
 natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add natDegree_mul_le (le_refl _))) (le_refl _))
set_option maxHeartbeats 3800000
lemma fy7(w:f.abH)(G:f.axo){z y a:K}(k:p.Tt z)(D:p.Tt y)
  (o:(p.r z).natDegree=(p.r y).natDegree)(wa:(j.h z).natDegree<=(j.h y).natDegree)
  (s:p.aG6 z y)(d:p.aG6 z a):
 let l:=f.abQ;let i:=(pi (f:=f) z).natDegree;let r:=(p.r z).natDegree;let t:=v.t.natDegree
 let J:=(v.nA w z y s).natDegree+2*i+3*l
 let N:=(v.nD w z y s).natDegree+2*i+2*l
 N<=1525171+i+p.auZ z+(s.u z).natDegree+6*(r+t) /\
 J+p.auZ z+(d.u z).natDegree+10*r<=6863400+l+6*(r+t) /\
 J+p.auZ z+(s.u z).natDegree+8*r+i<=6863400+l+6*(r+t) /\
 J+j.A.natDegree+r<=6291455+6*(r+t) /\
 J+N+2*(j.B z).natDegree+2*r<=8388606+l+12*(r+t) /\
 N+(j.Pz z).natDegree+l+r<=6291455+6*(r+t):=by
 intro l i r t J N
 let Q:=(denominator (f.a z)).natDegree
 let S:=(j.h z).natDegree+p.g.natDegree+2*r
 let C:=max ((j.Pz z).natDegree+(j.h z).natDegree+f.abQ) ((j.Pz y).natDegree+(j.h y).natDegree+f.abQ)
 let V:=2*(v.u z y).natDegree+i+l-2*(r+t)
 let x:=J-6*(r+t)
 let O:=(v.nE w z y s).natDegree+2*i+2*l-2*(r+t)
 have hq:i+Q=(f.a z).natDegree:=(add_comm _ _).trans (unP _ (f.an z k.mem))
 have ea:i+Q=(j.h z).natDegree+j.A.natDegree:=by
  rw[hq,j.ea z k.mem,natDegree_mul (j.hn z k.mem) j.an]
 have ps:i+l<=122083:=p.b0s G k
 have M:i+Q+l<=382597:=by rw[hq];exact k.aa51
 have aa:4*(i+Q+l)+l<=1048577+Q\/16*(i+Q+l)+l<=3555731+7*Q:=by rw[hq];exact k.aa71
 have cl (y:K)(D:p.Tt y):(j.Pz y).natDegree+(j.h y).natDegree+f.abQ<=4316383+(denominator (f.a z)).natDegree:=by
  by_cases n:j.Pz y=0
  ·rw[n,natDegree_zero]
   have:=D.hw
   have:=uvx (f:=f)
   omega
  have e:=k.cc75 y D.mem
  rw[show f.c y=j.h y*j.Pz y from j.ec _ D.mem,natDegree_mul (j.hn y D.mem) n] at e
  omega
 have cg:C<=4316383+Q:=max_le (cl z k) (cl y D)
 have cz:=(p.fzS k k)
 have cy:=(p.fzS D k)
 have cf:C+i+l<=4625216:=by unfold C i l;clear*-cz cy;omega
 have cs:i+l<=94000->C+i+l<=4610271:=by unfold C i l;clear*-cz cy;omega
 have vv:2*V+Q<=C+i+l\/V+Q<=2097152+S:=by
  by_cases n:v.u z y=0
  ·right;unfold V;rw[n,natDegree_zero];clear*-M;omega
  have d:j.A*(v.u z y)^4 =
    p.r y^4*v.t^4*j.Pz z+p.r z^4*v.t^4*j.Pz y+
    f.H*p.g*p.r z^2*p.r y^2*v.t^2*(v.u z y)^2:=by
   have e:=v.Bk z y
   rw[add_right_comm] at e
   exact(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
  have a:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le
    (p:=p.r y^4) (q:=v.t^4)) (le_refl (j.Pz z).natDegree))
  have b:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le
    (p:=p.r z^4) (q:=v.t^4)) (le_refl (j.Pz y).natDegree))
  have c:=natDegree_mul_le.trans (Nat.add_le_add
   (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add
     (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=f.H) (q:=p.g))
      (le_refl (p.r z^2).natDegree))) (le_refl (p.r y^2).natDegree)))
      (le_refl (v.t^2).natDegree))) (le_refl (v.u z y^2).natDegree))
  have g:=(natDegree_add_le _ _).trans
   (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c)
  rw[<-d,natDegree_mul j.an (pow_ne_zero _ n)] at g
  simp only[natDegree_pow] at g
  have tt:=uvx (f:=f)
  have fz:(j.Pz z).natDegree+(j.h z).natDegree+f.abQ<=C:=le_max_left _ _
  have fy:(j.Pz y).natDegree+(j.h y).natDegree+f.abQ<=C:=le_max_right _ _
  unfold V S r l t
  clear*-ea g o wa tt fz fy M
  rcases le_max_iff.mp g with g|g
  ·rcases le_max_iff.mp g with g|g<;>omega
  omega
 have cap:=p.cap s k
 have E:=p.fzy s D o
 have sz:(p.aqE s.u z).natDegree<=(s.u z).natDegree+(p.r z).natDegree:=natDegree_mul_le
 have sy:(p.aqE s.u y).natDegree<=(s.u y).natDegree+(p.r y).natDegree:=natDegree_mul_le
 have pc:=v.pcd z y
 have U(m:ℕ)(hm:1431171<=m\/(94000< i+l/\1390645<=m))(a:K)(ha:p.Tt a):
   (w.M0 a).natDegree+l<=m+4194300/\(w.M1 a).natDegree+l<=m+2097150/\(w.M2 a).natDegree+l<=m:=by
  rcases hm with h|⟨g,h⟩
  ·have T:=w.tight54 a ha.mem
   change (w.M0 a).natDegree+l<=5625471/\(w.M1 a).natDegree+l<=3528321/\(w.M2 a).natDegree+l<=1431171 at T
   clear*-h T;omega
  unfold i l pi abQ at g
  have ee:=unP _ (f.an z k.mem)
  have T:=w.lowCore72 z k.mem (by clear*-g ee;omega) a ha.mem
  unfold l abQ
  clear*-T h;omega
 have xm(m:ℕ)(hm:1431171<=m\/(94000< i+l/\1390645<=m)):
   x<=m+4194300+2*(i+l)+p.auZ z+(s.u z).natDegree\/x<=m+2*V+2*(s.u z).natDegree \/
   2*x<=2*C+V+3*(i+l)+2*(p.auZ z+(s.u z).natDegree):=by
  have a:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r z^6)) (le_refl (v.t^6).natDegree))) (le_refl (w.M0 y).natDegree)))
  have b:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.aqE s.u z) (q:=p.aqE s.u y)) (le_refl (p.r y^4).natDegree))) (le_refl (v.t^6).natDegree))) (le_refl (w.M0 z).natDegree)))
  have c:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r z^4)) (le_refl (v.t^4).natDegree))) (le_refl (v.u z y^2).natDegree))) (le_refl (w.M1 y).natDegree)))
  have d:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r z^2)) (le_refl (v.t^2).natDegree))) (le_refl (v.u z y^4).natDegree))) (le_refl (w.M2 y).natDegree)))
  have e:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r y^4)) (le_refl (v.t^4).natDegree))) (natDegree_derivative_le (v.pc z y*j.Pz z))))
  have R:=((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c)) d)) e))
  have L:=(natDegree_mul_le (p:=v.pc z y) (q:=j.Pz z))
  have F:=(U m hm z k).1
  have W:=U m hm y D
  simp only[natDegree_pow] at R
  have c1:C>=(j.Pz z).natDegree+(j.h z).natDegree+l:=le_max_left _ _
  unfold x J V t r nA
  clear*-R pc L cap E c1 sz sy o F W
  omega
 have ym(m:ℕ)(hm:1431171<=m\/(94000< i+l/\1390645<=m)):
   O+l<=m+2*(i+l)+p.auZ z+(s.u z).natDegree \/
   2*(O+l)<=2*(i+Q+l)+V+3*(i+l)+2*(p.auZ z+(s.u z).natDegree):=by
  have a:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.aqE s.u z^2) (q:=v.t^2)) (le_refl (w.M2 y).natDegree)))
  have b:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.aqE s.u z) (q:=p.aqE s.u y)) (le_refl (v.t^2).natDegree))) (le_refl (w.M2 z).natDegree)))
  have c:=(natDegree_mul_le.trans (Nat.add_le_add (le_refl (s.u z^2).natDegree) (natDegree_derivative_le (v.pc z y*j.A))))
  have R:=((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c))
  have L:=(natDegree_mul_le (p:=v.pc z y) (q:=j.A))
  have F:=(U m hm z k).2.2
  have W:=(U m hm y D).2.2
  simp only[natDegree_pow] at R
  unfold O V t r nE
  clear*-R pc L cap E ea sz sy o F W
  omega
 have P:=nwu l i Q S C _ _ r _ V x O _ ps M (G z k.mem) aa k.bg72 k.bg k.bg75
  cg cf cs (p.c5T k) (p.kjC z) cap.1 (show (s.u z).natDegree<=(j.h z).natDegree by rw[cap.2];exact Nat.le_add_left _ _)
  s.dz.1 s.dz.2 (p.cap d k).1 d.dz.1 d.dz.2 vv xm ym
 have yc:N<=O+6*(r+t):=by
  have n:=(natDegree_mul_le (p:=v.t^4*p.r y^4) (q:=v.nE w z y s)).trans
   (Nat.add_le_add (natDegree_mul_le) le_rfl)
  simp only[natDegree_pow] at n
  unfold N nD O t r
  clear*-n o;omega
 have xb:J<=x+6*(r+t):=by unfold x;omega
 have cc:(j.Pz z).natDegree+(j.h z).natDegree+l<=C:=le_max_left _ _
 have bb:(j.B z).natDegree+(j.h z).natDegree<=S:=by
  rw[p.r2];unfold S r
  have n:=natDegree_mul_le (p:=p.g) (q:=(p.r z)^2)
  rw[natDegree_pow] at n
  clear*-n;omega
 clear*-P ea yc xb cc bb
 omega
end NO
end
section
def regular(z:K):=p.r z∣j.h z*(p.r z).derivative
lemma iBc(z y:K)(a:p.d z y=0)(b:IsCoprime (p.r z) (p.xh y)):
  p.regular z:=by
 have e:p.r z∣p.xh z:=dvd_mul_left _ _
 have g:p.r z∣(p.xh z).derivative:=by
  apply b.dvd_of_dvd_mul_right
  rw[d,derivative_mul] at a
  rw[(eq_neg_of_add_eq_zero_left a).trans (CharTwo.neg_eq _)]
  exact dvd_mul_of_dvd_left e _
 rw[xh,derivative_mul] at g
 exact(dvd_add_right (dvd_mul_left _ _)).mp g
namespace NO
variable {p}(v:p.NO)
lemma gaD{z:K}(reg:p.regular z)(y:K)(s:p.aG6 z y)(U:K[X]):
  p.r z∣s.u z^2*(v.pc z y*U).derivative:=by
 have reg:p.r z∣s.u z*(p.r z).derivative:=by
  unfold regular at reg
  rw[s.ez,mul_assoc] at reg
  exact s.XA.dvd_of_dvd_mul_left reg
 let V:=j.h y*v.t*v.u z y*U
 have e:v.pc z y*U=p.r z*V:=by unfold pc V;ring
 rw[e,derivative_mul,mul_add,sq,mul_assoc (s.u z),<-mul_assoc (s.u z) (p.r z).derivative]
 exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left reg _) _)
   (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
lemma eKC(w:f.abH){z:K}(a:p.regular z)(y:K)(s:p.aG6 z y):
  p.r z∣v.nE w z y s:=by
 have e:p.r z∣p.aqE s.u z:=dvd_mul_left _ _
 exact dvd_add
  (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
   (e.trans (dvd_pow_self _ (by decide:2≠0))) _) _)
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _) _))
  (v.gaD a y s _)
end NO
end
section
open DF
namespace NO
variable {p}(v:p.NO)
section
structure bnS (w:f.abH)(z y:K) where
 hz:p.Tt z
 hy:p.Tt y
 abl:(p.r z).natDegree=(p.r y).natDegree
 ord:(j.h z).natDegree<=(j.h y).natDegree
 s:p.aG6 z y
 c:K[X]
 d:K[X]
 c2:v.nA w z y s=c^2
 d2:v.nD w z y s=d^2
 hit:f.H^2∣pi (f:=f) z^2*(c+d*(f.msg z)^2)
 sd:(p.r y)^2∣d
lemma ratio(w:f.abH){z y:K}(m:p.Tt z)(l:p.Tt y)
  (k:(p.r z).natDegree=(p.r y).natDegree)(g:p.d z y=0)(n:(j.h z).natDegree<=(j.h y).natDegree)(s:p.aG6 z y):
  Nonempty (v.bnS w z y):=by
 have a:=v.jmr w z y m l g
 have b:=v.jms w z y m l g
 rw[v.eC5 w _ _ s,derivative_mul,RA,zero_mul,zero_add] at a
 rw[v.dH1 w _ _ s,derivative_mul,RA,zero_mul,zero_add] at b
 obtain⟨c,ce⟩:=(uiP _).mp ((mul_eq_zero.mp a).resolve_left (pow_ne_zero _ s.bn))
 obtain⟨e,ee⟩:=(uiP _).mp ((mul_eq_zero.mp b).resolve_left (pow_ne_zero _ s.bn))
 let d:=p.r y^2*(v.t^2*e)
 have o:v.nD w z y s=d^2:=by rw[nD,ee];unfold d;ring
 refine⟨m,l,k,n,s,c,d,ce,o,?_,dvd_mul_right _ _⟩
 apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 have h:=v.fTI w z y s m l k g
 rw[ce,o,show (f.msg z)^4=((f.msg z)^2)^2 by ring,
   <-mul_pow,<-add_pow_char c (d*(f.msg z)^2) 2] at h
 rw[<-pow_mul,mul_pow,<-pow_mul]
 exact h
namespace bnS
variable {v}{w:f.abH}{z y:K}(a:v.bnS w z y)
lemma f9f(b:f.axo):a.d.natDegree<=1170000:=by
 have h:=(v.fy7 w b a.hz a.hy a.abl a.ord a.s a.s).1
 rw[a.d2,natDegree_pow] at h
 have u:=(p.cap a.s a.hz).1
 have k:=p.c5T a.hz
 have t:=v.td4 a.hz
 have s:=p.b0s b a.hz
 omega
lemma dn(en:v.cE w z y≠0):a.d≠0:=by
 have en:v.nE w z y a.s≠0:=by
  intro h
  apply en
  rw[v.dH1 w _ _ a.s,h,mul_zero]
 intro n
 exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 v.tn) (pow_ne_zero 4 a.hy.rn)) en
  (by rw[show v.t^4*p.r y^4*v.nE w z y a.s=v.nD w z y a.s from rfl,a.d2,n,zero_pow (by decide:2≠0)])
lemma iFu{x:K}(b:v.bnS w z x):
  f.H^2∣pi (f:=f) z^2*(a.c*b.d+b.c*a.d):=by
 convert dvd_sub (dvd_mul_of_dvd_left a.hit b.d) (dvd_mul_of_dvd_left b.hit a.d) using 1
 linear_combination pi (f:=f) z^2*b.c*a.d*CharTwo.two_eq_zero (R:=K[X])
end bnS
end
namespace bnS
variable {v}{w:f.abH}{z y:K}(a:v.bnS w z y)
section
private lemma u99{s u:K[X]}(b:f.H^2∣s^11*u):
  f.H^2∣s^2*u:=by
 obtain⟨g,d,t,_,cp,eH,es⟩:=TD.bcR (B:=s) (Or.inl f.hn)
 have j:g∣s:=⟨t,es⟩
 have a:IsCoprime d g:=
  isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul (eH ▸ f.hs)).symm
 have c:IsCoprime d s:=by rw[es];exact a.mul_right cp
 have e:d^2∣s^11*u:=
  (pow_dvd_pow_of_dvd (show d∣f.H by rw[eH];exact dvd_mul_left _ _) 2).trans b
 have h:d^2∣u:=(show IsCoprime (d^2) (s^11) from c.pow_left.pow_right).dvd_of_dvd_mul_left e
 rw[eH,mul_pow]
 exact mul_dvd_mul (pow_dvd_pow_of_dvd j 2) h
private lemma jaK{P t R V:K[X]}(a: ∃s:K[X],P=s^2)
  (jS:t^4∣P)(c:IsCoprime R f.H)(b:f.H^2∣P^2*V)(paid:R*t^3∣V):
  f.H^2*R*t^5∣P*V:=by
 obtain⟨s,e⟩:=a
 obtain⟨m,hm⟩:t^2∣s:=by
  apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,<-e];exact jS
 obtain⟨Q,hQ⟩:=paid
 rw[hm] at e
 have h:f.H^2∣(t*m)^11*Q:=by
  apply(show IsCoprime (f.H^2) R from c.symm.pow_left).dvd_of_dvd_mul_left
  rw[e,hQ] at b
  convert dvd_mul_of_dvd_left b (m^7) using 1
  ring
 obtain⟨u,hu⟩:=u99 h
 refine⟨u,?_⟩
 rw[e,hQ]
 calc
  _=R*t^5*((t*m)^2*Q):=by ring
  _=_:=by rw[hu];ring
private lemma gNU{x:K}(b:v.bnS w z x)(a:p.regular z):
  p.r z*v.t^2∣b.c^2:=by
 rw[<-b.c2,nA]
 have e:p.r z∣p.aqE b.s.u z:=dvd_mul_left _ _
 have d (k:ℕ)(h:k≠0):p.r z∣b.s.u z^2*p.r z^k:=
  dvd_mul_of_dvd_right (dvd_pow_self _ h) _
 apply dvd_add
 ·apply dvd_add
  ·apply dvd_add
   ·apply dvd_add
    ·exact dvd_mul_of_dvd_left (mul_dvd_mul (d 6 (by decide)) (pow_dvd_pow _ (by decide:2<=6))) _
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _)
     (pow_dvd_pow _ (by decide:2<=6))) _
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (d 4 (by decide))
    (pow_dvd_pow _ (by decide:2<=4))) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (d 2 (by decide)) dvd_rfl) _) _
 rw[show b.s.u z^2*p.r x^4*v.t^4*(v.pc z x*j.Pz z).derivative=
  (b.s.u z^2*(v.pc z x*j.Pz z).derivative*p.r x^4)*v.t^4 by ring]
 exact mul_dvd_mul (dvd_mul_of_dvd_left (v.gaD a x b.s _) _) (pow_dvd_pow _ (by decide:2<=4))
private lemma fvH{x:K}(b:v.bnS w z x)(e:p.regular z):
  p.r z*v.t^3∣a.c*b.d:=by
 apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 have h:p.r z*v.t^4∣b.d^2:=by
  rw[<-b.d2,nD,mul_comm (v.t^4*p.r x^4)]
  exact mul_dvd_mul (v.eKC w e x b.s) (dvd_mul_right _ _)
 rw[mul_pow a.c,show (p.r z*v.t^3)^2=(p.r z*v.t^2)*(p.r z*v.t^4) by ring]
 exact mul_dvd_mul (gNU a e) h
lemma ab7{x:K}(b:v.bnS w z x)(e:f.axo)(g:p.regular z):
  a.c*b.d=b.c*a.d:=by
 let V:=a.c*b.d+b.c*a.d
 have h:v.t^4∣pi (f:=f) z:=by
  have d:v.t^4∣f.a z:=by rw[j.ea _ a.hz.mem];exact dvd_mul_of_dvd_right v.at4 _
  apply cNZ d
  obtain⟨q0,eq⟩:=d
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have A:f.H^2*p.r z*v.t^5∣pi (f:=f) z*V:=
  jaK ((uiP _).mp (cpm (f.a z))) h a.hz.XA (a.iFu b)
   (dvd_add (a.fvH b g) (b.fvH a g))
 have D:V=0:=by
  by_contra n
  have d:=natDegree_le_of_dvd A (mul_ne_zero
    (cM2 (f.an _ a.hz.mem)) n)
  rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ f.hn) a.hz.rn) (pow_ne_zero _ v.tn),
   natDegree_mul (pow_ne_zero _ f.hn) a.hz.rn,natDegree_pow,natDegree_pow] at d
  have q:=d.trans (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) ((natDegree_add_le _ _).trans
   (max_le_max natDegree_mul_le natDegree_mul_le))))
  have k:=(v.fy7 w e a.hz a.hy a.abl a.ord a.s b.s)
  have l:=(v.fy7 w e b.hz b.hy b.abl b.ord b.s a.s)
  simp only[a.c2,a.d2,b.c2,b.d2,natDegree_pow] at k l
  have m:=k.1
  have u:=l.1
  have o:=k.2.1
  have y:=l.2.1
  have B:=v.td4 a.hz
  have C:=uvx (f:=f)
  clear*-m o u y q B C
  omega
 exact(eq_neg_of_add_eq_zero_left D).trans (CharTwo.neg_eq _)
lemma jls{x:K}(b:v.bnS w z x)(e:f.axo)(h:p.regular z)
  (g:IsCoprime (p.r y) b.d):(p.r y)^2∣a.c:=by
 apply g.pow_left.dvd_of_dvd_mul_right
 rw[a.ab7 b e h]
 exact dvd_mul_of_dvd_right a.sd _
set_option maxHeartbeats 4800000 in
lemma iVh(l:f.axo):
  (a.c*a.d).derivative=0:=by
 have k {A:K[X]}(d:f.H^2∣A):f.H^2∣A.derivative:=by
  obtain⟨B,h⟩:=d
  rw[h,derivative_mul,RA,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have h:=k
   (dvd_mul_of_dvd_left a.hit a.d)
 rw[show pi (f:=f) z^2*(a.c+a.d*f.msg z^2)*a.d=
   pi (f:=f) z^2*(a.c*a.d+(a.d*f.msg z)^2) by ring,
   derivative_mul,RA,derivative_add,RA,
   zero_mul,zero_add,add_zero] at h
 have g:v.t^4∣pi (f:=f) z:=by
  have d:v.t^4∣f.a z:=by rw[j.ea _ a.hz.mem];exact dvd_mul_of_dvd_right v.at4 _
  apply cNZ d
  obtain⟨q0,eq⟩:=d
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have u:(p.r y*v.t)^2∣a.d:=by
  apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,<-a.d2,nD,mul_pow,mul_comm (p.r y^_)];exact dvd_mul_right _ _
 obtain⟨e,eq⟩:=u
 have x:a.c*a.d=p.r y^2*(v.t^2*(a.c*e)):=by rw[eq];ring
 rw[x,derivative_mul,RA,zero_mul,zero_add,derivative_mul,RA,zero_mul,zero_add,mul_left_comm] at h
 rw[x,derivative_mul,RA,zero_mul,zero_add,derivative_mul,RA,zero_mul,zero_add]
 have o:=(a.hy.XA.symm.pow).dvd_of_dvd_mul_left h
 have J:f.H^2∣pi (f:=f) z*(a.c*e).derivative:=by
  obtain⟨s,hs⟩:=(uiP _).mp (cpm (f.a z))
  unfold pi at o g ⊢
  rw[hs] at o g ⊢
  have G:v.t^2∣s:=(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp (by rw[<-pow_mul];exact g)
  obtain⟨m,hm⟩:=G
  apply u99
  rw[hm] at o ⊢
  convert dvd_mul_of_dvd_left o (v.t^12*m^7) using 1
  ring
 by_cases n:e=0
 ·rw[n,mul_zero,map_zero,mul_zero,mul_zero]
 have C:=congrArg natDegree eq
 rw[natDegree_mul (pow_ne_zero _ (mul_ne_zero a.hy.rn v.tn)) n,natDegree_pow,
    natDegree_mul a.hy.rn v.tn,<-a.abl] at C
 suffices (a.c*e).derivative=0 by rw[this,mul_zero,mul_zero]
 by_contra q
 have d:=natDegree_le_of_dvd J (mul_ne_zero (cM2 (f.an _ a.hz.mem)) q)
 rw[natDegree_pow] at d
 have L:=d.trans (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) ((natDegree_derivative_le _).trans
  ((Nat.sub_le _ _).trans natDegree_mul_le))))
 have b:=v.fy7 w l a.hz a.hy a.abl a.ord a.s a.s
 simp only[a.c2,a.d2,natDegree_pow] at b
 have D:=b.1
 have E:=b.2.2.1
 have M:=v.td4 a.hz
 have N:=uvx (f:=f)
 clear*-L D E M N C
 omega
end
section
def norm:=j.A*a.c^2+f.H*j.B z*(a.c*a.d)+j.Pz z*a.d^2
lemma iXk(g:f.axo)(n:a.d≠0):a.norm≠0:=by
 intro h
 obtain⟨B,e⟩:=(uiP _).mp (a.iVh g)
 apply f.noRoot z a.hz.mem B a.d n
 rw[j.ea _ a.hz.mem,show f.b z=j.h z*j.B z from j.eb z a.hz.mem,
  show f.c z=j.h z*j.Pz z from j.ec z a.hz.mem,
  show B^4=(B^2)^2 by ring,<-e]
 unfold norm at h
 linear_combination j.h z*a.d^2*h
lemma i95:f.H^3∣pi (f:=f) z^3*a.norm:=by
 have g:f.H^4∣pi (f:=f) z^4*(a.c^2+a.d^2*f.msg z^4):=by
  have d:=pow_dvd_pow_of_dvd a.hit 2
  rw[<-pow_mul,mul_pow,<-pow_mul,add_pow_char _ _ 2,mul_pow,<-pow_mul] at d
  exact d
 have b:f.H^3∣pi (f:=f) z^3*(a.c^2+a.d^2*f.msg z^4):=by
  apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  rw[<-pow_mul,mul_pow,<-pow_mul,show (3:ℕ)*4=4*3 from rfl,pow_mul,pow_mul]
  exact(pow_dvd_pow_of_dvd g 3).trans
   (by rw[mul_pow];exact mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by decide:3<=4)))
 have h:=mul_dvd_mul_left f.H a.hit
 rw[<-pow_succ' _ 2] at h
 have e:=j.bGr z
 convert dvd_sub (dvd_add (dvd_mul_of_dvd_left b j.A)
   (dvd_mul_of_dvd_left h (pi (f:=f) z*j.B z*a.d)))
    (dvd_mul_of_dvd_left e (pi (f:=f) z^3*a.d^2)) using 1
 unfold norm
 linear_combination pi (f:=f) z^3*j.Pz z*a.d^2*CharTwo.two_eq_zero (R:=K[X])
lemma i96(c:(p.r y)^2∣a.c):(p.r y)^4∣a.norm:=by
 have d:=a.sd
 have e:=mul_dvd_mul c d
 have b:=mul_dvd_mul c c
 have f:=mul_dvd_mul d d
 rw[<-pow_add] at e b f
 unfold norm
 rw[sq a.c,sq a.d]
 exact dvd_add (dvd_add (dvd_mul_of_dvd_right b _) (dvd_mul_of_dvd_right e _))
  (dvd_mul_of_dvd_right f _)
end
section
lemma l6R(e:f.axo):
  a.norm.natDegree+2*(pi (f:=f) z).natDegree+3*f.abQ<=6291455+5*(p.r z).natDegree+6*v.t.natDegree:=by
 have b:=v.fy7 w e a.hz a.hy a.abl a.ord a.s a.s
 simp only[a.c2,a.d2,natDegree_pow] at b
 obtain⟨u1,u2,u3⟩:=b.2.2.2
 have h:=uvx (f:=f)
 have l:=natDegree_mul_le (p:=j.A) (q:=a.c^2)
 have m:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=f.H) (q:=j.B z))
   (natDegree_mul_le (p:=a.c) (q:=a.d)))
 have u:=natDegree_mul_le (p:=j.Pz z) (q:=a.d^2)
 rw[natDegree_pow] at l u
 unfold norm
 have g:=(natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max l m)) u)
 apply(Nat.add_le_add_right (Nat.add_le_add_right g _) _).trans
 simp only[<- max_add_add_right]
 clear*-u1 u2 u3 h
 omega
private lemma l6Q{s u:K[X]}(b:f.H^3∣s^14*u):
  f.H^3∣s^4*u:=by
 obtain⟨g,d,t,_,cp,eH,es⟩:=TD.bcR (B:=s) (Or.inl f.hn)
 have j:g∣s:=⟨t,es⟩
 have a:IsCoprime d g:=
  isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul (eH ▸ f.hs)).symm
 have c:IsCoprime d s:=by rw[es];exact a.mul_right cp
 have e:d^3∣s^14*u:=
  (pow_dvd_pow_of_dvd (show d∣f.H by rw[eH];exact dvd_mul_left _ _) 3).trans b
 have h:d^3∣u:=(show IsCoprime (d^3) (s^14) from c.pow_left.pow_right).dvd_of_dvd_mul_left e
 rw[eH,mul_pow]
 exact mul_dvd_mul ((pow_dvd_pow_of_dvd j 3).trans (pow_dvd_pow _ (by decide:3<=4))) h
private lemma l6T{P t R V:K[X]}(a: ∃s:K[X],P=s^2)
  (jS:t^4∣P)(c:IsCoprime R f.H)(b:f.H^3∣P^3*V)(paid:R*t^2∣V):
  f.H^3*R*t^6∣P^2*V:=by
 obtain⟨s,e⟩:=a
 obtain⟨m,hm⟩:t^2∣s:=by
  apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,<-e];exact jS
 obtain⟨Q,hQ⟩:=paid
 rw[hm] at e
 have h:f.H^3∣(t*m)^14*Q:=by
  apply(show IsCoprime (f.H^3) (R) from c.symm.pow_left).dvd_of_dvd_mul_left
  rw[e,hQ] at b
  convert dvd_mul_of_dvd_left b (m^8) using 1
  ring
 obtain⟨u,hu⟩:=l6Q h
 refine⟨u,?_⟩
 rw[e,hQ]
 calc
  _=R*t^6*((t*m)^4*Q):=by ring
  _=_:=by rw[hu];ring
private lemma lKq:v.t^2∣a.d:=by
 apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[<-pow_mul,<-a.d2,nD]
 exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
private lemma lKu(b:p.regular z):p.r z*v.t^2∣a.norm:=by
 have e:p.r z*v.t^2∣a.c*a.d:=
  (mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by decide:2<=3))).trans (a.fvH a b)
 have f:p.r z*v.t^4∣a.d^2:=by
  rw[<-a.d2,nD,mul_comm (v.t^4*p.r y^4)]
  exact mul_dvd_mul (v.eKC w b y a.s) (dvd_mul_right _ _)
 unfold norm
 exact dvd_add (dvd_add (dvd_mul_of_dvd_right (gNU a b) _) (dvd_mul_of_dvd_right e _))
  (dvd_mul_of_dvd_right ((mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by decide:2<=4))).trans f) _)
include a in
lemma iXl{x:K}(b:v.bnS w z x)(c:f.axo)(e:p.regular z)
  (XA:IsCoprime (p.r y) b.d)(u:v.cE w z y≠0):False:=by
 have g:v.t^4∣pi (f:=f) z:=by
  have d:v.t^4∣f.a z:=by rw[j.ea _ a.hz.mem];exact dvd_mul_of_dvd_right v.at4 _
  apply cNZ d
  obtain⟨q0,eq⟩:=d
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have o:IsCoprime (p.r y) (v.t^2):=XA.of_isCoprime_of_dvd_right b.lKq
 have A:p.r z∣b.d^2:=by
  rw[<-b.d2,nD]
  exact dvd_mul_of_dvd_right (v.eKC w e x b.s) _
 have q:IsCoprime (p.r y) (p.r z):=
  (show IsCoprime (p.r y) (b.d^2) from XA.pow_right).of_isCoprime_of_dvd_right A
 have h:f.H^3*((p.r y)^4*p.r z)*v.t^6∣pi (f:=f) z^2*a.norm:=by
  apply l6T ((uiP _).mp (cpm (f.a z))) g
   (a.hy.XA.pow_left.mul_left a.hz.XA) a.i95
  rw[mul_assoc]
  exact(q.mul_right o).pow_left.mul_dvd (a.i96 (a.jls b c e XA)) (a.lKu e)
 have n:=mul_ne_zero (pow_ne_zero 2 (cM2 (f.an z a.hz.mem)))
  (a.iXk c (a.dn u))
 have k:=natDegree_le_of_dvd h n
 have l:=mul_ne_zero (pow_ne_zero 4 a.hy.rn) a.hz.rn
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ f.hn) l) (pow_ne_zero _ v.tn),
  natDegree_pow (p:=v.t),natDegree_mul (pow_ne_zero _ f.hn) l,
  natDegree_mul (pow_ne_zero _ a.hy.rn) a.hz.rn,natDegree_pow,natDegree_pow,<-a.abl] at k
 have m:=k.trans natDegree_mul_le
 have:=v.td4 a.hz
 have:=a.l6R c
 rw[natDegree_pow] at m
 have:=uvx (f:=f)
 have:=a.hz.rg
 have:=p.b0s c a.hz
 have:=v.td c a.hz
 have:=p.c5T a.hz
 have:=f.hd
 omega
end
end bnS
section
lemma jjw(w:f.abH)(a:f.axo){z y:K}(b:p.Tt z)(m:p.Tt y)
  (c:(p.r z).natDegree=(p.r y).natDegree)(k:p.d z y=0)
  (l:(j.h z).natDegree<=(j.h y).natDegree)(s:p.aG6 z y)(e:v.cE w z y=0):v.cA w z y=0:=by
 have g:=v.fTI w z y s b m c k
 rw[v.dH1 w _ _ s] at e
 have o:=(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ s.bn)
 rw[v.eC5 w _ _ s]
 apply mul_eq_zero_of_right
 rw[nD,o,mul_zero,zero_mul,add_zero] at g
 by_contra n
 have q:=mul_ne_zero (pow_ne_zero 4 (cM2 (f.an z b.mem))) n
 have d:=(natDegree_le_of_dvd g q).trans natDegree_mul_le
 have:=(v.fy7 w a b m c l s s).2.1
 have:=p.cap s b
 rw[natDegree_pow,natDegree_pow] at d
 have:=p.eVp z
 have:=b.hw
 have:=b.rg
 have:=v.td a b
 have:=p.b0s a b
 have:=uvx (f:=f)
 have:=f.hd
 omega
structure Equiv (w:f.abH) where
 z:K
 V:Finset K
 size:48000000<=V.card
 Di:S.card<=V.card+510000000
 hz:p.Tt z
 reg:p.regular z
 good: ∀y∈V,p.Tt y
 abl: ∀y∈V,(p.r z).natDegree=(p.r y).natDegree
 flat: ∀y∈V,p.d z y=0
 strip:∀y∈V,Nonempty (p.aG6 z y)
 ce: ∀y∈V,v.cE w z y=0
 ca: ∀y∈V,v.cA w z y=0
namespace Equiv
variable {v}{w:f.abH}(u:v.Equiv w)
lemma pull(y:K)(a:y∈u.V)(P Q:K[X]):
 j.h u.z^2*p.con w y (p.r y*v.t*P+v.u u.z y*Q) (p.r u.z*v.t*Q)=
  p.xh u.z*p.xh y*p.r y^4*v.t^6*p.con w u.z P Q:=by
 obtain⟨s⟩:=u.strip y a
 have e:=v.pull w u.z y s u.hz (u.good y a) (u.abl y a) (u.flat y a) P Q
 rw[u.ca y a,cD,u.ce y a,mul_zero,zero_mul,zero_mul,zero_mul,add_zero] at e
 exact(eq_neg_of_add_eq_zero_left e).trans (CharTwo.neg_eq _)
