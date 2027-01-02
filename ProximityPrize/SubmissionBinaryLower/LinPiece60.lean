import ProximityPrize.SubmissionBinaryLower.LinFixed60
set_option Elab.async false
set_option linter.all false
section UnitLinPiece60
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
set_option maxHeartbeats 1950000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
def aCO(f:ubr S q):ℕ:=
 min (min (min 405064 ((3555731+f.abQ)/9)) ((100600818+7*f.abQ)/250))
  (2*f.abQ+(298224000000+1146553*f.roots52.natDegree-1230349*f.abQ)/924707)
lemma cao(f:ubr S q):319383<=f.aCO/\f.aCO<=405064/\250*f.aCO<=100600818+7*f.abQ:=by
 unfold aCO
 omega
lemma iBG(f:ubr S q):9*f.aCO<=3555731+f.abQ:=by
 unfold aCO
 omega
lemma iqu(f:ubr S q):
 924707*f.aCO<=298224000000+619065*f.abQ+1146553*f.roots52.natDegree:=by
 have hd:=f.hd
 have a:f.abQ<=122083:=by unfold abQ;omega
 unfold aCO
 omega
lemma dxk(f:ubr S q){D:kA}
 (g:D.n0+D.n1=f.abQ)(j:f.roots52.natDegree=D.n3)
 (b:100*cost D+200*(D.n0+D.n1)<=40506382 /\
   250*cost D+493*(D.n0+D.n1)<=100600818)
 (c:924707*cost D+2460846*D.n0+1230349*D.n1<=298224000000+1146553*D.n3)
 (e:4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1048577+(denominator (D.gj 2)).natDegree \/
       16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=3555731+7*(denominator (D.gj 2)).natDegree):
 cost D+2*(D.n0+D.n1)<=f.aCO:=by
 unfold aCO
 rw[<-g,j]
 have a:=(afM D).1
 have d:=DF.unP _ D.GV
 have k:D.n0+D.n1<=122083:=by rw[g];unfold abQ;have:=f.hd;omega
 refine le_min (le_min (le_min ?_ ?_) ?_) ?_
 ·clear*-b;omega
 ·rw[Nat.le_div_iff_mul_le (by decide)];rcases e with h|h<;>omega
 ·rw[Nat.le_div_iff_mul_le (by decide)];clear*-b;omega
 ·rw[Nat.add_comm (cost D)]
  apply Nat.add_le_add_left
  rw[Nat.le_div_iff_mul_le (by decide)]
  clear*-c
  omega
namespace HE
variable {f}(j:f.HE)
lemma dLV(r:f.abH)(z:K)(e:z∈S)(D:kA)
  (g:f.a z=D.gj 2)(k:f.H*f.b z=D.gj 1)(l:f.c z=D.gj 0):
  (j.h z).natDegree+3*f.H.natDegree<=cost D+6056493:=by
 let p:=r.P z
 let v:=j.A*p^4+f.H*j.B z*p^2+j.Pz z
 have s:r.J z^3∣v:=by
  have jh:=r.jh z e
  have y:=r.jy z e
  let u:=p+f.msg z
  have h:p=f.msg z+u:=by
   unfold u
   rw[add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have o:r.J z^3∣j.A*u^4:=dvd_mul_of_dvd_right
   ((pow_dvd_pow _ (by decide:3<=4)).trans (pow_dvd_pow_of_dvd y _)) _
  have C:r.J z^3∣f.H*j.B z*u^2:=by
   rw[pow_succ' _ 2]
   exact mul_dvd_mul (dvd_mul_of_dvd_left jh _) (pow_dvd_pow_of_dvd y 2)
  have m:=dvd_add (dvd_add ((pow_dvd_pow_of_dvd jh 3).trans (j.bGr z)) o) C
  convert m using 1
  unfold v
  rw[h,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  ring
 have x:f.a z*p^4+f.H*f.b z*p^2+f.c z=j.h z*v:=by
  rw[j.ea z e,j.eb z e,j.ec z e]
  unfold v B Pz
  ring
 have n:j.h z*v≠0:=by rw[<-x];exact r.fn z e
 have d:=natDegree_le_of_dvd s (right_ne_zero_of_mul n)
 rw[natDegree_pow] at d
 obtain⟨ax,bx,cx⟩:=afM D
 rw[<-g] at ax
 rw[<-k] at bx
 rw[<-l] at cx
 have t:=natDegree_mul_le (p:=f.a z) (q:=p^4)
 have w:=natDegree_mul_le (p:=f.H*f.b z) (q:=p^2)
 rw[natDegree_pow] at t w
 have c:=(natDegree_add_le _ _).trans
  (max_le_max ((natDegree_add_le _ _).trans (max_le_max t w)) cx)
 rw[x,natDegree_mul (j.hn z e) (right_ne_zero_of_mul n)] at c
 have:p.natDegree<=1048575:=r.pd z e
 have:=r.jd z e
 norm_num[wY] at c ax bx
 omega
namespace Iu
variable {j}(p:j.Iu)
lemma bEL(A:Finset I):loc A∣jF:=by
 rw[show jF=loc Finset.univ by unfold jF;rfl,<-pow_one (loc A)]
 apply umV
 intro i a
 rw[pow_one]
 exact atn i _ (Finset.mem_univ _)
open uhr
lemma lOl(s:pX D)(C₀:K[X])
  (p:s.Q2.comp (X^2)=(loc (off s)*loc (ueL s))^4*(loc (off s))^4*
   (loc (aAh D)^4*C₀)^2):
  ∃A:Finset I,1476421<=A.card+D.n0+(loc (off s)).natDegree/\loc A∣s.UP*C₀:=by
 let A:=D.Az.filter fun i=>D.k i≠0/\i∉off s
 refine⟨A,?_,?_⟩
 ·let a:=Finset.univ.filter fun i=>D.k i=0
  have g:D.Az⊆A∪a∪off s:=by
   intro i f
   by_cases c:i∈off s
   ·exact Finset.mem_union_right _ c
   apply Finset.mem_union_left
   by_cases z:D.k i=0
   ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
   exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨f,z,c⟩)
  have j:1476421<=D.Az.card:=D.hAz_card
  have r:=(Finset.card_le_card g).trans (Finset.card_union_le _ _)
  have t:=Finset.card_union_le A a
  have q:a.card=D.n0:=by unfold a n0;congr 1
  rw[ada,<-q]
  omega
 rw[<-pow_one (loc A)]
 apply umV
 intro i f
 rw[pow_one]
 obtain⟨ia,kn,out⟩:=Finset.mem_filter.mp f
 by_cases e:s.arQ i
 ·exact dvd_mul_of_dvd_left (s.hIq i ia e) _
 have k:D.k i=1:=by
  by_contra! h
  exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,
   fun w=>e (Finset.mem_filter.mp w).2⟩)
 have b (B:Finset I)(n:i∉B):(loc B).eval (BinaryIRSProfile.domain i)≠0:=by
  rw[loc,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro l m
  rw[eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr fun h=>n ((BinaryIRSProfile.domain.injective h).symm ▸ m)
 have d:=s.cNa i e
 simp only[k,one_ne_zero,ite_false,ite_true,pow_one] at d
 have z:(s.Q2.comp (X^2)).eval (BinaryIRSProfile.domain i)=0:=by
  rw[eval_comp,eval_pow,eval_X]
  exact dvd_iff_isRoot.mp d
 have o:=b (ueL s) (fun h=>by have:=(Finset.mem_filter.mp h).2;omega)
 have mp:=b (aAh D) (fun h=>by have:=(Finset.mem_filter.mp h).2;omega)
 apply dvd_mul_of_dvd_right
 rw[dvd_iff_isRoot,IsRoot]
 rw[p] at z
 simpa [eval_mul,eval_pow,b _ out,o,mp] using z
private lemma m6t(z:K)(C:z∈S)
  (R:IsCoprime (p.r z) (jF*p.q0)) (D:kA) (s:pX D)
  (i:f.b z≠0)(a:f.a z=D.gj 2)(b:f.H*f.b z=D.gj 1)(c:f.c z=D.gj 0)
  (h:f.H=loc (ugY D))(o E:K[X])(Q:j.h z=E*o)(g:IsCoprime o (jF*p.q0)):
  o.natDegree+2*(p.r z).natDegree+4*D.n3+427851<=2*cost D+2*(D.n0+D.n1)+D.n0:=by
 have rn:p.r z≠0:=by intro n;apply i;rw[p.br z C,n,zero_pow (by decide:2≠0),mul_zero]
 have cn:=(g.of_mul_right_right.mul_left (R.of_mul_right_right.pow_left (m:=2)))
 have B:=(g.of_mul_right_left.mul_left (R.of_mul_right_left.pow_left (m:=2)))
 have U:E*o≠0:=Q ▸ j.hn z C
 have O:=right_ne_zero_of_mul U
 have M:=pow_ne_zero 2 rn
 obtain⟨u,eu⟩:=(uiP _).mp (ukK (D.gj 2*D.gj 0))
 obtain⟨v,ev⟩:=(uiP _).mp (ukK (D.gj 2*D.gj 1))
 obtain⟨w,ew⟩:=(uiP _).mp (ukK (D.gj 1*D.gj 0))
 obtain⟨C0,nc,ic,deg⟩:=hSW s u v w eu.symm ev.symm ew.symm
 obtain⟨t⟩:=umv s
 have eq:discr (f.a z) (f.H*f.b z) (f.c z)=(u^2+v*w)^2:=by
  rw[discr,a,b,c,eu,ev,ew,add_pow_char _ _ 2,mul_pow]
 let m:=loc (ueL s)^2*loc (off s)^4*C0
 have P:(j.h z*p.r z^2)^2∣delta s*m:=by
  apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,show delta s*m=u^2+v*w by unfold m;rw[ic];ring,<-eq]
  exact p.f9a z C
 have V:=p.iXY z C s a b
 rw[Q,mul_assoc E] at P V
 have q:o*p.r z^2∣s.UP*m:=iWB (left_ne_zero_of_mul U) (mul_ne_zero O M) P V cn
 have cg:=B.of_isCoprime_of_dvd_right (bEL (ueL s))
 have co:=B.of_isCoprime_of_dvd_right (bEL (off s))
 have l:o*p.r z^2∣s.UP*C0:=by
  apply(cg.pow_right.mul_right co.pow_right).dvd_of_dvd_mul_left
   (y:=loc (ueL s)^2*loc (off s)^4)
  convert q using 1
  unfold m
  ring
 have L:s.Q2.comp (X^2)=(loc (off s)*loc (ueL s))^4*(loc (off s))^4*C0^2:=by
  obtain⟨ab,ac,bc⟩:=uuj s
  have T:(u^2+v*w)^2=(delta s)^2*s.Q2.comp (X^2):=by
   rw[add_pow_char _ _ 2,mul_pow,<-eu,<-ev,<-ew,ab,ac,bc]
   unfold delta pX.Q2
   rw[add_comp,mul_comp,pow_comp]
   ring
  apply mul_left_cancel₀ (pow_ne_zero 2 (uiH s))
  rw[<-T,ic]
  ring
 have pk:loc (aAh D)^8∣C0^2:=by
  have e:=f2z s
  rw[L] at e
  exact(mul_dvd_mul_iff_left (mul_ne_zero
   (pow_ne_zero _ (mul_ne_zero (Ox _) (Ox _)))
   (pow_ne_zero _ (Ox _)))).mp e
 have J:loc (aAh D)^4∣C0:=by
  apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul]
  exact pk
 obtain⟨C',e⟩:=J
 have k:C'≠0:=right_ne_zero_of_mul (show loc (aAh D)^4*C'≠0 by rw[<-e];exact nc)
 rw[e] at L deg l
 obtain⟨A,load,fa⟩:=lOl s C' L
 have F:=B.of_isCoprime_of_dvd_right (bEL A)
 have G:=B.of_isCoprime_of_dvd_right (bEL (aAh D))
 have x:o*p.r z^2∣s.UP*C':=by
  rw[mul_left_comm] at l
  exact G.pow_right.dvd_of_dvd_mul_left l
 have d:=natDegree_le_of_dvd (F.mul_dvd x fa) (mul_ne_zero s.dxw k)
 rw[natDegree_mul (mul_ne_zero O M) (Ox _),natDegree_mul O M,natDegree_pow,
  ada,natDegree_mul s.dxw k] at d
 have W:=t.ld
 rw[<-natDegree_mul (Ox _) t.ln,<-t.lu] at W
 rw[natDegree_mul (pow_ne_zero _ (Ox _)) k,natDegree_pow,ada,
  show (aAh D).card=D.n3 by unfold aAh n3;congr 1,ada (low D),awS] at deg
 unfold wY at W
 have T:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,ada,uk0]
  have:=D.asJ
  unfold N at *
  omega
 omega
lemma iYe(g:f.atD)(z:K)(w:z∈S)
  (B:IsCoprime (p.r z) (jF*p.q0)):
  ∀m x:K[X],j.h z=x*m->IsCoprime m (jF*p.q0)->
  (m.natDegree+2*(p.r z).natDegree<=211259 /\
   (m.natDegree+2*(p.r z).natDegree<=(denominator (f.a z)).natDegree+5880/\1000000*(m.natDegree+2*(p.r z).natDegree)<=167105000000+149484*(denominator (f.a z)).natDegree) /\
   924707*m.natDegree+611284*f.abQ+1405722*f.roots52.natDegree<=200811185363)/\3*(p.r z).natDegree+(j.h z).natDegree<=496045/\(j.h z).natDegree<=292184/\
  (∀K0:ℕ,K0+160072<=(f.a z).natDegree->
   K0+(denominator (f.a z)).natDegree=(f.a z).natDegree->
   K0+f.abQ<=122083/\2*(j.h z).natDegree+2*(p.r z).natDegree+3*K0<=723847)/\
  2*(j.h z).natDegree+4*(p.r z).natDegree+2*(f.a z).natDegree+f.abQ<=1332573/\
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(f.a z).natDegree<=1569920:=by
 intro m x A q
 have o:=g.1 z w
 obtain⟨_,_,rich,rt⟩:=g
 obtain⟨bn,D,s,a,b,c,h,cap,lowd,_⟩:=rt z w
 have l:=p.m6t z w B D s bn a b c h m x A q
 have E:=j.dLV rich z w D a b c
 have C:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,ada,uk0]
  have:=D.asJ
  unfold N at *
  omega
 obtain⟨overall,⟨avK,strong₂⟩,fund,short,gap,simul,root,extra⟩:=cap
 have d:=simul.1
 have e:=simul.2.1
 rw[<-a] at fund gap d
 have y:=(afM D).1
 rw[<-a] at y
 have t:=DF.unP _ D.GV
 rw[<-a] at t
 have n:(denominator (f.a z)).natDegree<=cost D:=by omega
 unfold abQ
 clear*-lowd l y avK strong₂ short C E overall fund gap extra o n root d e
 have u:2097152-f.H.natDegree=D.n0+D.n1:=by omega
 refine⟨⟨by linarith,by constructor<;>linarith only[l,gap,d,Nat.zero_le D.n0,Nat.zero_le D.n1,Nat.zero_le D.n3],by linarith⟩,by linarith,by linarith,?_,by rw[u];linarith,by linarith⟩
 intro k G J
 rcases fund.2 with v|v<;>constructor<;>linarith
end Iu
end HE
end
end ubr
end
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace HE
variable {f}(j:f.HE)
namespace Iu
variable {j}(p:j.Iu)
section
structure Tt (z:K):Prop where
 mem:z∈S
 cop81:IsCoprime (p.r z) (jF*p.q0)
 XA:IsCoprime (p.r z) f.H
 rn:p.r z≠0
 rem60:∀u0 a0:K[X],j.h z=a0*u0->IsCoprime u0 (jF*p.q0)->
   u0.natDegree+2*(p.r z).natDegree<=211259
 rg:2*(p.r z).natDegree<=211259
 hr:3*(p.r z).natDegree+(j.h z).natDegree<=496045
 hw:(j.h z).natDegree<=292184
 usJ:(j.h z).natDegree+f.H.natDegree<=2267253
 fund53:∀K0:ℕ,K0+160072<=(f.a z).natDegree->
   K0+(denominator (f.a z)).natDegree=(f.a z).natDegree->
   K0+f.abQ<=122083/\2*(j.h z).natDegree+2*(p.r z).natDegree+3*K0<=723847
 bg53:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.abQ<=
   1150145+(denominator (f.a z)).natDegree
 bg72:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.abQ<=
   1048577+(denominator (f.a z)).natDegree \/
  16*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.abQ<=
   3555731+7*(denominator (f.a z)).natDegree
 alA:2*(j.h z).natDegree+4*(p.r z).natDegree+2*(f.a z).natDegree+f.abQ<=1332573/\
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(f.a z).natDegree<=1569920
 aa51:(f.a z).natDegree+f.abQ<=382597
 cc51:(f.c z).natDegree+f.abQ<=4576897
 bg2:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3667157<=2*f.H.natDegree
 pp:2*(f.a z).natDegree+5525083<=3*f.H.natDegree
 bg:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree<=382597
 py:j.P.natDegree+(j.h z).natDegree+f.abQ<=(2097148+f.aCO)
 pw:j.P.natDegree+(j.h z).natDegree<=2479745
 aa71:4*((f.a z).natDegree+f.abQ)+f.abQ<=1048577+(denominator (f.a z)).natDegree \/
  16*((f.a z).natDegree+f.abQ)+f.abQ<=3555731+7*(denominator (f.a z)).natDegree
 cc70:∀y∈S,(f.c y).natDegree+2*f.abQ+(DF.akY (f.a z)).natDegree<=4625216 /\
   ((DF.akY (f.a z)).natDegree+f.abQ<=94000->(f.c y).natDegree+2*f.abQ+(DF.akY (f.a z)).natDegree<=4610271)
 bg75:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree<=122083+(denominator (f.a z)).natDegree
 cc75:∀y∈S,(f.c y).natDegree+f.abQ<=4316383+(denominator (f.a z)).natDegree
 remDen:∀u0 a0:K[X],j.h z=a0*u0->IsCoprime u0 (jF*p.q0)->
   (u0.natDegree+2*(p.r z).natDegree<=(denominator (f.a z)).natDegree+5880/\1000000*(u0.natDegree+2*(p.r z).natDegree)<=167105000000+149484*(denominator (f.a z)).natDegree)
 rem77:∀u0 a0:K[X],j.h z=a0*u0->IsCoprime u0 (jF*p.q0)->
  924707*u0.natDegree+611284*f.abQ+1405722*f.roots52.natDegree<=200811185363
 spanB:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+f.abQ<=f.aCO
lemma gd:p.g.natDegree<=382597:=by
 by_cases n:j.B₀=0
 ·have u:p.r₀=0:=sq_eq_zero_iff.mp
     ((mul_eq_zero.mp (p.e0.symm.trans n)).resolve_left p.gn)
  have v:j.B₁≠0:=by
   intro h
   have m:=sq_eq_zero_iff.mp ((mul_eq_zero.mp (p.e1.symm.trans h)).resolve_left p.gn)
   have:=p.XA
   rw[u,m] at this
   exact this.isUnit_of_dvd (dvd_zero _)|>.ne_zero rfl
  exact(natDegree_le_of_dvd ⟨_,p.e1⟩ v).trans j.b1d
 exact(natDegree_le_of_dvd ⟨_,p.e0⟩ n).trans j.b0d
lemma qn:p.q0≠0:=by
 intro e
 obtain⟨T,te⟩:=(uiP _).mp e
 have d:f.H∣T^2:=by rw[<-te];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
 have a:f.H∣j.A*p.g:=by
  apply(mul_dvd_mul_iff_left f.hn).mp
  rw[show f.H*(j.A*p.g)=j.A*f.H*p.g by ring,te,<-sq]
  exact pow_dvd_pow_of_dvd ((f.hs.dvd_pow_iff_dvd (by decide:2≠0)).mp d) 2
 have b:=(natDegree_le_of_dvd a (mul_ne_zero j.an p.gn)).trans
  (natDegree_mul_le.trans (Nat.add_le_add j.ad p.gd))
 have:=f.hd
 omega
lemma cxJ(c:q=1\/q=2){y z:K}(h:y≠z):IsCoprime (p.r y) (p.r z):=by
 have a:=uoh c h
 have b:IsUnit (x q y-x q z):=by
  have e:(x q y-x q z)^2=Mt q y-Mt q z:=by
   rw[sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
   rfl
  rw[<-e,sq] at a
  exact isUnit_of_mul_isUnit_left a
 exact TD.fpG p.XA b
lemma clean(b:q=1\/q=2)(T:Finset K)(u:K[X])(d:u≠0):
  ∃ U⊆T,T.card<=U.card+u.natDegree/\∀ z∈U,IsCoprime (p.r z) u:=by
 have a {z y:K}(h:z≠y){X₀:K[X]}(_d:X₀∣u)
   (z0:X₀∣p.r z)(y0:X₀∣p.r y):=(p.cxJ b h).isUnit_of_dvd' z0 y0
 obtain⟨U,sub,sz,e⟩:=TD.hLb d p.r T a
 exact⟨U,sub,sz,fun z c=>(e z c).symm⟩
lemma iXw(g:f.atD)(l:q=1\/q=2):
  (S.filter fun z=>(min 2479745 ((2097148+f.aCO)-f.abQ))< j.P.natDegree+(j.h z).natDegree).card<=3:=by
 let T:=S.filter fun z=>(min 2479745 ((2097148+f.aCO)-f.abQ))< j.P.natDegree+(j.h z).natDegree
 by_contra! h
 change 3< T.card at h
 obtain⟨z,hz,maxh⟩:=Finset.exists_min_image T (fun x=>(j.h x).natDegree)
  (Finset.card_pos.mp (by omega:0< T.card))
 have n:j.P≠0:=by
  intro e
  obtain⟨u,v⟩:=Finset.mem_filter.mp hz
  rw[e,natDegree_zero] at v
  have w:=f.ad z u
  rw[j.ea _ u,natDegree_mul (j.hn z u) j.an] at w
  have:=f.hd
  have:=f.cao
  unfold abQ at v
  omega
 have a (y:K)(hy:y∈T):
   (ugz (Mt q y) j.C₀ (f.H*j.P) j.C₁ 0).natDegree<=f.H.natDegree+(min 2479745 ((2097148+f.aCO)-f.abQ))-(j.h z).natDegree:=by
  have u:=(Finset.mem_filter.mp hy).1
  obtain⟨_,_,rich,rt⟩:=g
  obtain⟨_,D,s,_,_,cy,h,a,_,_⟩:=rt y u
  have m:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,ada,uk0]
   have:=D.asJ
   unfold N at *
   omega
  have c:=(afM D).2.2
  rw[<-cy] at c
  norm_num[wY] at c
  have:=a.1
  have b:=f.dxk (D:=D) (by unfold abQ;omega)
    a.2.2.2.2.2.2.1 a.2.1 a.2.2.2.2.2.2.2 a.2.2.1.2
  unfold abQ at b ⊢
  have k:ugz (Mt q y) j.C₀ (f.H*j.P) j.C₁ 0=j.Pz y:=by unfold ugz Pz;ring
  rw[k]
  by_cases v:j.Pz y=0
  ·simp[v]
  rw[show f.c y=j.h y*j.Pz y from j.ec y u,natDegree_mul (j.hn y u) v] at c
  have:=maxh y hy
  omega
 have d:=(uwj l (by omega:4<=T.card) a).2.1
 rw[natDegree_mul f.hn n] at d
 have:=f.hd
 have:=(Finset.mem_filter.mp hz).2
 omega
end
section
lemma iGa(m:f.atD)(hq:q=1\/q=2)(hs:70000000<=S.card):
  ∃ U:Finset K,S.card<=U.card+10000000/\∀z∈U,p.Tt z:=by
 obtain⟨U,sub,sz,gr⟩:=p.clean hq S _ (mul_ne_zero aat p.qn)
 let B:=S.filter fun z=>(min 2479745 ((2097148+f.aCO)-f.abQ))< j.P.natDegree+(j.h z).natDegree
 refine⟨U \ B,?_,?_⟩
 ·have bc:B.card<=3:=iXw (j:=j) m hq
  have gh:U.card<=(U \ B).card+B.card:=Finset.card_le_card_sdiff_add_card
  have qd:p.q0.natDegree<=_:=((natDegree_derivative_le (j.A*f.H*p.g)).trans (Nat.sub_le _ _)).trans
   (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add j.ad f.hu)) p.gd))
  have e:=(natDegree_mul_le (p:=jF) (q:=p.q0)).trans (Nat.add_le_add UZ.le qd)
  omega
 intro z hz
 obtain⟨u,v⟩:=Finset.mem_sdiff.mp hz
 have t:=sub u
 have o:=p.iYe m z t (gr z u)
 obtain⟨⟨rg,_⟩,hr,hw,fund,pay⟩:=o 1 (j.h z) (mul_one _).symm isCoprime_one_left
 rw[natDegree_one,zero_add] at rg
 obtain⟨_,_,rich,rt⟩:=m
 obtain⟨bn,D,s,a,b,c,h,e,lowd,_,_,_,_,other71⟩:=rt z t
 have cp:IsCoprime (p.r z) f.H:=(gr z u).of_mul_right_left.of_isCoprime_of_dvd_right ⟨rich.l,rich.hl.symm⟩
 have x:p.r z≠0:=by intro n;apply bn;rw[p.br z t,n,zero_pow (by decide:2≠0),mul_zero]
 have bd:=f.bd z t
 rw[p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ x),
  natDegree_mul (j.hn z t) p.gn,natDegree_pow] at bd
 have pp:2*(f.a z).natDegree+5525083<=3*f.H.natDegree:=by
  have T:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,ada,uk0]
   have:=D.asJ
   unfold N at *
   omega
  rw[a]
  have:=e.2.1
  have:=e.1
  have:=e.2.2.1.1
  have aD:=(afM D).1
  have dD:=DF.unP _ D.GV
  omega
 have F:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3667157<=2*f.H.natDegree:=by
  have:=f.hd
  have T:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,ada,uk0]
   have:=D.asJ
   unfold N at *
   omega
  have d:=(afM D).2.1
  rw[<-b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ x),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have:=e.2.1
  omega
 have T:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,ada,uk0]
  have:=D.asJ
  unfold N at *
  omega
 have E:=(afM D).1
 have M:=(afM D).2.2
 rw[<-a] at E
 rw[<-c] at M
 unfold wY at M
 have wc:=e.1
 have wb:(j.h z).natDegree+f.H.natDegree<=2267253:=by
  have hj:=j.dLV rich z t D a b c
  have:=e.2.1
  have:=e.1
  omega
 have G:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.abQ<=
   1150145+(denominator (f.a z)).natDegree:=by
  have d:=(afM D).2.1
  rw[<-b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ x),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have i:=e.2.2.1.1
  rw[<-a] at i
  unfold abQ
  omega
 have J:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.abQ<=
   1048577+(denominator (f.a z)).natDegree \/
  16*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.abQ<=
   3555731+7*(denominator (f.a z)).natDegree:=by
  have d:=(afM D).2.1
  rw[<-b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ x),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have i:=e.2.2.1.2
  rw[<-a] at i
  unfold abQ
  clear*-T d i
  omega
 have k:=e.2.2.2.2.1
 rw[<-a] at k
 have L:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree<=122083+(denominator (f.a z)).natDegree:=by
  have d:=(afM D).2.1
  rw[<-b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ x),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  clear*-T d k
  omega
 have Q:∀y∈S,(f.c y).natDegree+f.abQ<=4316383+(denominator (f.a z)).natDegree:=by
  intro y hy
  have:=other71 y hy
  unfold abQ
  omega
 have wa:j.P.natDegree+(j.h z).natDegree<=min 2479745 ((2097148+f.aCO)-f.abQ):=by
  by_contra! h
  apply v
  exact Finset.mem_filter.mpr ⟨t,lt_of_not_ge (by omega)⟩
 have C:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+f.abQ<=f.aCO:=by
  have d:=(afM D).2.1
  rw[<-b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ x),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have V:=f.dxk (D:=D) (by unfold abQ;omega)
   e.2.2.2.2.2.2.1 e.2.1 e.2.2.2.2.2.2.2 e.2.2.1.2
  unfold abQ at V ⊢
  omega
 have:=f.hd
 have:=f.cao
 unfold abQ at wa
 refine⟨t,gr z u,cp,x,fun _ _ a b=>(o _ _ a b).1.1,rg,hr,hw,wb,fund,G,J,pay,by unfold abQ;omega,by unfold abQ;omega,F,pp,bd,by unfold abQ;omega,by omega,?_,?_,L,Q,fun _ _ a b=>(o _ _ a b).1.2.1,fun _ _ a b=>(o _ _ a b).1.2.2,C⟩
 ·have O:=e.2.2.1.2
  rw[<-a] at O
  unfold abQ
  omega
 intro y hy
 have W:=other71 y hy
 have w:=e.2.2.1.2
 have R:=e.2.2.2.2
 rw[<-a] at w R
 have eq:=DF.unP _ (f.an z t)
 unfold abQ
 clear*-w R eq W E T
 rcases w with u|u<;>constructor<;>omega
def xh(z:K):=j.h z*p.r z
def d(z y:K):=(p.xh z*p.xh y).derivative
def wt(z y:K):=(p.r z)^2*(p.r y)^2*p.d z y
lemma dd(z y:K):(p.d z y).natDegree<=(j.h z).natDegree+(p.r z).natDegree+
  ((j.h y).natDegree+(p.r y).natDegree):=
 ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans
  (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
lemma xhd{z:K}(a:p.Tt z):(p.xh z).natDegree<=337391:=by
 have:=a.bg
 have:=a.hw
 have:=a.rg
 have:=a.hr
 apply natDegree_mul_le.trans
 omega
lemma Ld{z:K}(a:p.Tt z):p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree<=1431171:=by
 have d:=(natDegree_mul_le (p:=p.g) (q:=j.P))
 rw[p.lp,natDegree_pow] at d
 have:=a.pw
 have:=a.bg
 omega
lemma keT{z:K}(c:p.Tt z):
 p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree+643514<=f.H.natDegree:=by
 have d:=(natDegree_mul_le (p:=p.g) (q:=j.P))
 rw[p.lp,natDegree_pow] at d
 have a:=c.py
 have b:=c.spanB
 have e:=f.cao.2.1
 have h:=f.hu
 unfold abQ at a b
 omega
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
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace HE
variable {f}(j:f.HE)
namespace Iu
variable {j}(p:j.Iu)
lemma u7Z(e:f.atD){z:K}(k:p.Tt z):
 (f.a z).natDegree+2*f.abQ<=405064 /\
 (f.c z).natDegree+2*f.abQ<=4599364 /\
 (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+f.abQ<=f.aCO:=by
 obtain⟨_,_,_,rt⟩:=e
 obtain⟨bn,D,s,a,b,c,h,cap,_⟩:=rt z k.mem
 have l:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,ada,uk0]
  have:=D.asJ
  unfold N at *
  omega
 obtain⟨a1,b1,c1⟩:=afM D
 rw[<-a] at a1
 rw[<-c] at c1
 rw[<-b,natDegree_mul f.hn bn,p.br z k.mem,natDegree_mul (mul_ne_zero (j.hn z k.mem) p.gn) (pow_ne_zero _ k.rn),
  natDegree_mul (j.hn z k.mem) p.gn,natDegree_pow] at b1
 have:=cap.2.1
 have:=cap.1
 unfold wY at b1 c1
 have d:=f.dxk (D:=D) (by unfold abQ;omega)
   cap.2.2.2.2.2.2.1 cap.2.1 cap.2.2.2.2.2.2.2 cap.2.2.1.2
 unfold abQ at d ⊢
 omega
lemma k2l(a:f.atD){z:K}(b:p.Tt z):
 p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree+f.abQ<=(1048574+f.aCO):=by
 have d:=natDegree_mul_le (p:=p.g) (q:=j.P)
 rw[p.lp,natDegree_pow] at d
 have:=b.py
 have:=(p.u7Z a b).2.2
 omega
lemma gyI(V:f.atD){z:K}(m:p.Tt z)(B u:K[X])
 (y:j.h z=B*u)(t:IsCoprime u (jF*p.q0)):
  3*(j.h z).natDegree<=372497+3*f.abQ+B.natDegree/\
  100*u.natDegree<=8470000+72*f.abQ /\
  (f.a z).natDegree+3*u.natDegree+4*f.aCO<=2097100+f.abQ+f.roots52.natDegree /\
  (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3*u.natDegree+4*f.aCO<=2097098+2*f.abQ+f.roots52.natDegree /\
  (f.c z).natDegree+3*u.natDegree+4*f.aCO<=6291400+f.abQ+f.roots52.natDegree:=by
 obtain⟨_,_,rich,rt⟩:=V
 obtain⟨bn,D,s,a,b,c,h,cap,lowd,_,_,_,forced,_⟩:=rt z m.mem
 have nn:B*u≠0:=y ▸ j.hn z m.mem
 have J:=congrArg natDegree y
 rw[natDegree_mul (left_ne_zero_of_mul nn) (right_ne_zero_of_mul nn)] at J
 have du:u∣D.f1.eval D.P:=by
  rw[cY0,<-a,<-b,<-c,j.ea z m.mem,j.eb z m.mem,j.ec z m.mem,y]
  refine⟨B*(j.A*D.P^4+f.H*(j.B₀+Mt q z*j.B₁)*D.P^2+
    (j.C₀+Mt q z*f.H*j.P+Mt q z^2*j.C₁)),by ring⟩
 obtain⟨R,er⟩:=du
 have nr:u*R≠0:=by rw[<-er];exact D.u0K
 have wb (i:I)(hi:i∈D.Az):(X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣R:=by
  have g:=D.cpb i hi
  rw[er] at g
  have co:IsCoprime (X-C (BinaryIRSProfile.domain i)) u:=
   t.of_mul_right_left.symm.of_isCoprime_of_dvd_left
    (show X-C (BinaryIRSProfile.domain i)∣jF by rw[show jF=loc Finset.univ by unfold jF;rfl];exact atn i _ (Finset.mem_univ _))
  exact co.pow_left.dvd_of_dvd_mul_left g
 have ld:=utE D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
   R (right_ne_zero_of_mul nr) _ wb
 have sa:D.a1+3*D.a2+5*D.a3<=R.natDegree:=by
  have e:D.a1+3*D.a2+5*D.a3 =
    ∑ i∈D.Az,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 3 else 0)+(if 3<=D.k i then 5 else 0)):=by
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
   simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
   unfold a1 a2 a3;ring
  rw[e];apply le_trans _ ld;apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 have d:u.natDegree+234963+2*D.n3<=cost D+3*D.n0+2*D.n1:=by
  have W:=D.cMR
  rw[er,natDegree_mul (left_ne_zero_of_mul nr) (right_ne_zero_of_mul nr)] at W
  have sz:1476421<=D.Az.card:=D.hAz_card
  have F:=D.u9z
  have wa:=D.cxh
  clear*-sa W sz F wa forced
  unfold cost wY at *
  omega
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,ada,uk0]
  have:=D.asJ
  unfold N at *
  omega
 have hj:=j.dLV rich z m.mem D a b c
 have we:u.natDegree+2*(p.r z).natDegree<=211259:=m.rem60 _ _ y t
 obtain⟨overall,⟨avK,strong₂⟩,fund,short,gap,simul,root,extra⟩:=cap
 have l:f.abQ=D.n0+D.n1:=by unfold abQ;omega
 rw[l]
 have wd:=f.cao.2.1
 have E:=m.rem77 _ _ y t
 have o:=f.iqu
 rw[l,root] at o E
 have n:cost D+3*u.natDegree+4*f.aCO<=2097100+(D.n0+D.n1)+D.n3:=by
  have ua:u∣D.gj 2:=by
   rw[<-a,j.ea z m.mem,y]
   exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ub:u∣f.b z:=by
   rw[j.eb z m.mem,y]
   exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have M:u∣D.gj 1:=by rw[<-b];exact dvd_mul_of_dvd_right ub _
  have T:=f.cao.2.2
  rw[l] at T
  have S:=simul.1
  have G:=f.iBG
  rw[l] at G
  have wc:(denominator (D.gj 2)).natDegree<=cost D:=by
   have Q:=(afM D).1
   have U:=DF.unP _ D.GV
   clear*-Q U
   omega
  have L:=p.m6t z m.mem m.cop81 D s bn a b c h u B y t
  rcases simul.2.2 with step|⟨w,x,_⟩
  ·linarith only[d,L,o,extra,wc,step,Nat.zero_le D.n3,Nat.zero_le (p.r z).natDegree]
  ·have step:=w u ua M t.of_mul_right_left
   rcases fund.2 with h|h
   ·linarith only[d,o,extra,h,step,Nat.zero_le D.n0,Nat.zero_le D.n3]
   ·linarith only[d,o,G,h,step,x,Nat.zero_le D.n0]
 obtain⟨a1,b1,c1⟩:=afM D
 rw[<-a] at a1
 rw[<-c] at c1
 rw[<-b,natDegree_mul f.hn bn,p.br z m.mem,natDegree_mul (mul_ne_zero (j.hn z m.mem) p.gn) (pow_ne_zero _ m.rn),
  natDegree_mul (j.hn z m.mem) p.gn,natDegree_pow] at b1
 unfold wY at b1 c1
 have O:(denominator (D.gj 2)).natDegree<=cost D:=by
  have Q:=(afM D).1
  have U:=DF.unP _ D.GV
  omega
 have v:=simul.1
 have M:u∣D.gj 1:=by
  rw[<-b,j.eb z m.mem,y]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
 have ua:u∣D.gj 2:=by
  rw[<-a,j.ea z m.mem,y]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
 refine⟨?_,?_,?_,?_,?_⟩
 ·rcases simul.2.2 with step|⟨w,x,_⟩
  ·linarith only[hh,hj,J,d,extra,E,root,O,step,Nat.zero_le D.n1,Nat.zero_le D.n3]
  ·have step:=w u ua M t.of_mul_right_left
   linarith only[hh,hj,J,d,O,x,fund.1,step,Nat.zero_le D.n0]
 ·linarith only[d,short,v,O,Nat.zero_le D.n0,Nat.zero_le D.n3]
 ·clear*-a1 n root;omega
 ·clear*-b1 n root hh;omega
 ·clear*-c1 n root;omega
lemma gyH(a:f.atD){z:K}(d:p.Tt z)(B u:K[X])
 (c:j.h z=B*u)(b:IsCoprime u (jF*p.q0)):
  3*(j.h z).natDegree<=372497+3*f.abQ+B.natDegree/\
  100*u.natDegree<=8470000+72*f.abQ:=by
 have q:=p.gyI a d B u c b
 exact⟨q.1,q.2.1⟩
private lemma mkH{H B N T J:K[X]}(p:Squarefree H)(j:B≠0)
 (l:B^2∣T)(k:∀D:K[X],D∣H->D∣B->B*D^2∣H*N)
 (m:K[X])(e:N^2+T^2*m^2=H^2*J):B^2∣J:=by
 letI:NormalizedGCDMonoid K[X]:=Classical.choice inferInstance
 let D:=GCDMonoid.gcd H B
 let A:=H/D
 let a:=B/D
 have h:D∣H:=GCDMonoid.gcd_dvd_left _ _
 have b:D∣B:=GCDMonoid.gcd_dvd_right _ _
 have c:D≠0:=ne_zero_of_dvd_ne_zero j b
 have d:H=D*A:=(EuclideanDomain.mul_div_cancel' c h).symm
 have o:B=D*a:=(EuclideanDomain.mul_div_cancel' c b).symm
 have n:IsCoprime A a:=isCoprime_div_gcd_div_gcd j
 have s:Squarefree (D*A):=d ▸ p
 have g:IsCoprime A D:=(squarefree_mul_iff.mp s).1.symm.isCoprime
 have f:IsCoprime A B:=by rw[o];exact g.mul_right n
 have t:B*D∣N:=by
  have v:=k D h b
  rw[d,show B*D^2=D*(B*D) by ring,mul_assoc D A N] at v
  exact(f.mul_right g).symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left c).mp v)
 have u:B*D∣T:=(show B*D∣B^2 by rw[sq];exact mul_dvd_mul_left _ b).trans l
 have q:(B*D)^2∣H^2*J:=by
  rw[<-e]
  exact dvd_add (pow_dvd_pow_of_dvd t _) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd u _) _)
 rw[d,mul_comm B D,mul_pow,mul_pow,mul_assoc (D^2) (A^2) J] at q
 have r:B^2∣A^2*J:=(mul_dvd_mul_iff_left (pow_ne_zero 2 c)).mp q
 exact f.symm.pow_left.pow_right.dvd_of_dvd_mul_left r
private lemma itu(g:f.atD){z:K}(e:p.Tt z)
 {B u T J m:K[X]}(v:j.h z=B*u)(k:IsCoprime u (jF*p.q0))
 (o:B^2∣T)(n:B^2∣J)
 (w:j.A*(f.msg z)^4+f.H*j.B z*(f.msg z)^2+j.Pz z=f.H^3*m):
 B^4*f.roots52∣T^4*m+j.A*f.H*J^2+j.B z*T^2*J:=by
 have r:=f.rootsHigh64 z e.mem
 obtain⟨_,_,rich,_⟩:=g
 have q:IsCoprime f.roots52 u:=by
  apply k.of_mul_right_left.symm.of_isCoprime_of_dvd_left
  rw[<-rich.hl]
  exact dvd_mul_of_dvd_left r _
 have d (P:K[X])(hp:f.roots52∣j.h z*P):f.roots52∣B*P:=by
  rw[v,mul_comm B u,mul_assoc] at hp
  exact q.dvd_of_dvd_mul_left hp
 have x:f.roots52∣B*j.B z:=by
  apply d
  rw[<-show f.b z=j.h z*j.B z from j.eb z e.mem]
  exact(dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans (f.rootRows52 z e.mem).2.1
 have y:f.roots52∣B*m:=by
  apply d
  have h:=f.fit67 z e.mem
  change f.H^3*f.roots52^2∣f.c z+f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2 at h
  rw[j.ea z e.mem,show f.b z=j.h z*j.B z from j.eb z e.mem,
   show f.c z=j.h z*j.Pz z from j.ec z e.mem] at h
  have s:j.h z*j.Pz z+j.h z*j.A*(f.msg z)^4+f.H*(j.h z*j.B z)*(f.msg z)^2=
      f.H^3*(j.h z*m):=by linear_combination j.h z*w
  rw[s] at h
  exact(dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans
    ((mul_dvd_mul_iff_left (pow_ne_zero 3 f.hn)).mp h)
 obtain⟨t,et⟩:=o
 obtain⟨l,el⟩:=n
 refine dvd_add (dvd_add ?_ ?_) ?_
 ·apply dvd_trans (mul_dvd_mul_left (B^4) y)
  exact⟨B^3*t^4,by rw[et];ring⟩
 ·apply dvd_trans (mul_dvd_mul_left (B^4) r)
  exact⟨j.A*l^2,by rw[el];ring⟩
 ·apply dvd_trans (mul_dvd_mul_left (B^4) x)
  exact⟨B*t^2*l,by rw[et,el];ring⟩
lemma mnj(l:f.atD){z:K}(k:p.Tt z)(N T:K[X])(V:T≠0)
 (nd:N.natDegree+f.abQ<=(1048580+f.aCO)+(j.h z).natDegree)
 (td:T.natDegree+f.abQ<=f.aCO+(j.h z).natDegree)
 (B u:K[X])(s:j.h z=B*u)(o:IsCoprime u (jF*p.q0))
 (L:B^2∣T)(P:∀D:K[X],D∣f.H->D∣B->B*D^2∣f.H*N)(C:f.H^2∣N^2+T^2*(f.msg z)^2):False:=by
 obtain⟨J,e⟩:=C
 have E:N^2=T^2*(f.msg z)^2+f.H^2*J:=by
  rw[<-e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 have F:N^4=T^4*(f.msg z)^4+f.H^4*J^2:=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul N,E,add_pow_char _ _ 2];ring
 obtain⟨m,me⟩:=j.bGr z
 let W:=j.A*N^4+f.H*j.B z*T^2*N^2+j.Pz z*T^4
 let R:=T^4*m+j.A*f.H*J^2+j.B z*T^2*J
 have y:W=f.H^3*R:=by
  unfold W R
  rw[F,E]
  linear_combination T^4*me
 have x:B≠0:=left_ne_zero_of_mul (s ▸ j.hn z k.mem:B*u≠0)
 have O:B^2∣J:=mkH f.hs x L P (f.msg z) e
 have Q:B^4*f.roots52∣R:=p.itu l k s o L O me
 have n:W≠0:=by
  intro w
  apply f.noRoot z k.mem N T V
  rw[j.ea z k.mem,show f.b z=j.h z*j.B z from j.eb z k.mem,show f.c z=j.h z*j.Pz z from j.ec z k.mem]
  unfold W at w
  linear_combination j.h z*w
 have d:f.H^3*(B^4*f.roots52)∣W:=by rw[y];exact mul_dvd_mul_left _ Q
 have t:=natDegree_le_of_dvd d n
 have M:=ne_zero_of_dvd_ne_zero f.hn (f.rootsHigh64 z k.mem)
 rw[natDegree_mul (pow_ne_zero _ f.hn) (mul_ne_zero (pow_ne_zero _ x) M),
   natDegree_mul (pow_ne_zero _ x) M,natDegree_pow,natDegree_pow] at t
 obtain⟨_,_,jointA,jointB,jointC⟩:=p.gyI l k B u s o
 have S:(j.h z).natDegree=B.natDegree+u.natDegree:=by
  have U:B*u≠0:=s ▸ j.hn z k.mem
  rw[s,natDegree_mul x (right_ne_zero_of_mul U)]
 have hd:=f.hd
 have hu:=f.hu
 have lo:f.H.natDegree+f.abQ=2097152:=by unfold abQ;omega
 rw[j.ea z k.mem,natDegree_mul (j.hn z k.mem) j.an] at jointA
 have a:2*(j.A*N^4).natDegree<6*f.H.natDegree+8*B.natDegree+2*f.roots52.natDegree:=by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 natDegree_mul_le)
  rw[natDegree_pow]
  omega
 have b:2*(f.H*j.B z*T^2*N^2).natDegree<6*f.H.natDegree+8*B.natDegree+2*f.roots52.natDegree:=by
  have d:=natDegree_mul_le (p:=f.H*j.B z*T^2) (q:=N^2)
  have h:=natDegree_mul_le (p:=f.H*j.B z) (q:=T^2)
  have e:=natDegree_mul_le (p:=f.H) (q:=j.B z)
  have G:=(natDegree_mul_le (p:=p.g) (q:=p.r z^2))
  rw[natDegree_pow] at G
  rw[<-p.r2] at G
  rw[natDegree_pow] at d h
  omega
 have c:2*(j.Pz z*T^4).natDegree<6*f.H.natDegree+8*B.natDegree+2*f.roots52.natDegree:=by
  by_cases v:j.Pz z=0
  ·simp only[v,zero_mul,natDegree_zero];omega
  rw[show f.c z=j.h z*j.Pz z from j.ec z k.mem,natDegree_mul (j.hn z k.mem) v] at jointC
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 natDegree_mul_le)
  rw[natDegree_pow]
  omega
 have i:=natDegree_add_le (j.A*N^4) (f.H*j.B z*T^2*N^2)
 have d2:=natDegree_add_le (j.A*N^4+f.H*j.B z*T^2*N^2) (j.Pz z*T^4)
 unfold W at t
 omega
