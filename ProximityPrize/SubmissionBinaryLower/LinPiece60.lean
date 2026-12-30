import ProximityPrize.SubmissionBinaryLower.LinFixed60
set_option Elab.async false
set_option linter.all false
section UnitLinPiece60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
section
set_option maxHeartbeats 1950000
namespace Wz
open Matrix
variable {S:Finset K} {q:ℕ} (f:Wz S q)
noncomputable section
def Bro (f:Wz S q):ℕ:=
 min (min 396406 ((98485699+7*f.AUU)/250))
  (2*f.AUU+(296483000000+1146553*f.AGt.natDegree-1230349*f.AUU)/924707)
theorem EqW (f:Wz S q):319383<=f.Bro/\ f.Bro<=396406/\ 250*f.Bro<=98485699+7*f.AUU:=by
 unfold Bro
 omega
theorem OUS (f:Wz S q):
 924707*f.Bro<=296483000000+619065*f.AUU+1146553*f.AGt.natDegree:=by
 have hd:=f.hd
 have lo:f.AUU<=112051:=by unfold AUU;omega
 unfold Bro
 omega
theorem HSq (f:Wz S q) {D:Mt}
 (low:D.n0+D.n1=f.AUU) (root:f.AGt.natDegree=D.n3)
 (span:100*cost D+200*(D.n0+D.n1)<=39640648/\
   250*cost D+493*(D.n0+D.n1)<=98485699)
 (X7:924707*cost D+2460846*D.n0+1230349*D.n1<=296483000000+1146553*D.n3):
 cost D+2*(D.n0+D.n1)<=f.Bro:=by
 unfold Bro
 rw[<-low,root]
 omega
namespace vP
variable {f} (j:f.vP)
theorem B1W (r:f.ARE) (z:K) (hz:z∈S) (D:Mt)
  (XY:f.a z=D.gj 2) (AVr:f.H*f.b z=D.gj 1) (AF5:f.c z=D.gj 0):
  (j.h z).natDegree+3*f.H.natDegree<=cost D+6055776:=by
 let p:=r.P z
 let v:=j.A*p^4+f.H*j.B z*p^2+j.Pz z
 have SP:r.J z^3∣v:=by
  have jh:=r.jh z hz
  have jp:=r.jy z hz
  let u:=p+f.msg z
  have h:p=f.msg z+u:=by
   unfold u
   rw[add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have dsp:r.J z^3∣j.A*u^4:=dvd_mul_of_dvd_right
   ((pow_dvd_pow _ (by decide:3<=4)).trans (pow_dvd_pow_of_dvd jp _)) _
  have dp:r.J z^3∣f.H*j.B z*u^2:=by
   rw[pow_succ' _ 2]
   exact mul_dvd_mul (dvd_mul_of_dvd_left jh _) (pow_dvd_pow_of_dvd jp 2)
  have m:=dvd_add (dvd_add ((pow_dvd_pow_of_dvd jh 3).trans (j.BXD z)) dsp) dp
  convert m using 1
  unfold v
  rw[h,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  ring
 have eq:f.a z*p^4+f.H*f.b z*p^2+f.c z=j.h z*v:=by
  rw[j.ea z hz,j.eb z hz,j.ec z hz]
  unfold v B Pz
  ring
 have n:j.h z*v≠0:=by rw[<-eq];exact r.fn z hz
 have d:=natDegree_le_of_dvd SP (right_ne_zero_of_mul n)
 rw[natDegree_pow] at d
 obtain ⟨ax,bx,cx⟩:=Aiy D
 rw[<-XY] at ax
 rw[<-AVr] at bx
 rw[<-AF5] at cx
 have b1:=natDegree_mul_le (p:=f.a z) (q:=p^4)
 have b2:=natDegree_mul_le (p:=f.H*f.b z) (q:=p^2)
 rw[natDegree_pow] at b1 b2
 have c:=(natDegree_add_le _ _).trans
  (max_le_max ((natDegree_add_le _ _).trans (max_le_max b1 b2)) cx)
 rw[eq,natDegree_mul (j.hn z hz) (right_ne_zero_of_mul n)] at c
 have:p.natDegree<=1048575:=r.pd z hz
 have:=r.jd z hz
 norm_num[wY] at c ax bx
 omega
namespace AAA
variable {j} (p:j.AAA)
theorem D9E (A:Finset I):loc A∣LY:=by
 rw[show LY=loc Finset.univ by unfold LY;rfl,<-pow_one (loc A)]
 apply umV
 intro i hi
 rw[pow_one]
 exact BYm i _ (Finset.mem_univ _)
open uhr
theorem SDH (s:Ra D) (XP:K[X])
  (qe:s.Q2.comp (X^2)=(loc (off s)*loc (ueL s))^4*(loc (off s))^4*
   (loc (Bj6 D)^4*XP)^2):
  ∃A:Finset I,1476660<=A.card+D.n0+(loc (off s)).natDegree/\loc A∣s.UP*XP:=by
 let A:=D.Az.filter fun i=>D.k i≠0/\i∉off s
 refine ⟨A,?_,?_⟩
 .let K3:=Finset.univ.filter fun i=>D.k i=0
  have sub:D.Az⊆A ∪ K3 ∪ off s:=by
   intro i hi
   by_cases mem:i∈off s
   .exact Finset.mem_union_right _ mem
   apply Finset.mem_union_left
   by_cases z:D.k i=0
   .exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
   exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,z,mem⟩)
  have size:1476660<=D.Az.card:=D.A5a
  have h1:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have h2:=Finset.card_union_le A K3
  have zd:K3.card=D.n0:=by unfold K3 n0;congr 1
  rw[AXZ,<-zd]
  omega
 rw[<-pow_one (loc A)]
 apply umV
 intro i hi
 rw[pow_one]
 obtain ⟨ia,kn,out⟩:=Finset.mem_filter.mp hi
 by_cases e:s.BLZ i
 .exact dvd_mul_of_dvd_left (s.Mwk i ia e) _
 have k:D.k i=1:=by
  by_contra! h
  exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,
   fun w=>e (Finset.mem_filter.mp w).2⟩)
 have AUr (B:Finset I) (n:i∉B):(loc B).eval (BinaryIRSProfile.domain i)≠0:=by
  rw[loc,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro l hl
  rw[eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr fun h=>n ((BinaryIRSProfile.domain.injective h).symm ▸ hl)
 have d:=s.IDC i e
 simp only[k,one_ne_zero,ite_false,ite_true,pow_one] at d
 have z:(s.Q2.comp (X^2)).eval (BinaryIRSProfile.domain i)=0:=by
  rw[eval_comp,eval_pow,eval_X]
  exact dvd_iff_isRoot.mp d
 have mg:=AUr (ueL s) (fun h=>by have:=(Finset.mem_filter.mp h).2;omega)
 have mp:=AUr (Bj6 D) (fun h=>by have:=(Finset.mem_filter.mp h).2;omega)
 apply dvd_mul_of_dvd_right
 rw[dvd_iff_isRoot,IsRoot]
 rw[qe] at z
 simpa [eval_mul,eval_pow,AUr _ out,mg,mp] using z
theorem Otx (AJO:f.BNf) (z:K) (hz:z∈S)
  (gr:IsCoprime (p.r z) (LY*p.q0)):
  ∀u0 a0:K[X],j.h z=a0*u0->IsCoprime u0 (LY*p.q0)->
  (u0.natDegree+2*(p.r z).natDegree<=207662/\
   u0.natDegree+2*(p.r z).natDegree<=(Px (f.a z)).natDegree/\
   924707*u0.natDegree+611284*f.AUU+1405722*f.AGt.natDegree<=197108180370)/\3*(p.r z).natDegree+(j.h z).natDegree<=480638/\(j.h z).natDegree<=272778/\
  (∀K0:ℕ,K0+171537<=(f.a z).natDegree->
   K0+(Px (f.a z)).natDegree=(f.a z).natDegree->
   K0+f.AUU<=112051/\2*(j.h z).natDegree+2*(p.r z).natDegree+3*K0<=688871)/\
  2*(j.h z).natDegree+4*(p.r z).natDegree+2*(f.a z).natDegree+f.AUU<=1308182/\
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(f.a z).natDegree<=1539511:=by
 intro u0 a0 e0 cop0
 have Kj:=AJO.1 z hz
 obtain ⟨_,_,CJi,rt⟩:=AJO
 obtain ⟨bn,D,s,a,b,c,h,Kw,lowd,_⟩:=rt z hz
 have rn:p.r z≠0:=by intro n;apply bn;rw[p.br z hz,n,zero_pow (by decide:2≠0),mul_zero]
 have cn:=(cop0.of_mul_right_right.mul_left (gr.of_mul_right_right.pow_left (m:=2)))
 have cp:=(cop0.of_mul_right_left.mul_left (gr.of_mul_right_left.pow_left (m:=2)))
 have nn:a0*u0≠0:=e0 ▸ j.hn z hz
 have un:=right_ne_zero_of_mul nn
 have sr:=pow_ne_zero 2 rn
 obtain ⟨u,eu⟩:=(uiP _).mp (ukK (D.gj 2*D.gj 0))
 obtain ⟨v,ev⟩:=(uiP _).mp (ukK (D.gj 2*D.gj 1))
 obtain ⟨w,ew⟩:=(uiP _).mp (ukK (D.gj 1*D.gj 0))
 obtain ⟨C0,nc,ic,deg⟩:=M5l s u v w eu.symm ev.symm ew.symm
 obtain ⟨t⟩:=umv s
 have eq:discr (f.a z) (f.H*f.b z) (f.c z)=(u^2+v*w)^2:=by
  rw[discr,a,b,c,eu,ev,ew,add_pow_char _ _ 2,mul_pow]
 let m:=loc (ueL s)^2*loc (off s)^4*C0
 have dm:(j.h z*p.r z^2)^2∣delta s*m:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,show delta s*m=u^2+v*w by unfold m;rw[ic];ring,<-eq]
  exact p.LWd z hz
 have pl:=p.Otk z hz s a b
 rw[e0,mul_assoc a0] at dm pl
 have L5:u0*p.r z^2∣s.UP*m:=Osq (left_ne_zero_of_mul nn) (mul_ne_zero un sr) dm pl cn
 have cg:=cp.of_isCoprime_of_dvd_right (D9E (ueL s))
 have co:=cp.of_isCoprime_of_dvd_right (D9E (off s))
 have UZ:u0*p.r z^2∣s.UP*C0:=by
  apply (cg.pow_right.mul_right co.pow_right).dvd_of_dvd_mul_left
   (y:=loc (ueL s)^2*loc (off s)^4)
  convert L5 using 1
  unfold m
  ring
 have qe:s.Q2.comp (X^2)=(loc (off s)*loc (ueL s))^4*(loc (off s))^4*C0^2:=by
  obtain ⟨ab,ac,bc⟩:=uuj s
  have hh:(u^2+v*w)^2=(delta s)^2*s.Q2.comp (X^2):=by
   rw[add_pow_char _ _ 2,mul_pow,<-eu,<-ev,<-ew,ab,ac,bc]
   unfold delta Ra.Q2
   rw[add_comp,mul_comp,pow_comp]
   ring
  apply mul_left_cancel₀ (pow_ne_zero 2 (uiH s))
  rw[<-hh,ic]
  ring
 have pk:loc (Bj6 D)^8∣C0^2:=by
  have e:=LR3 s
  rw[qe] at e
  exact (mul_dvd_mul_iff_left (mul_ne_zero
   (pow_ne_zero _ (mul_ne_zero (udS _) (udS _)))
   (pow_ne_zero _ (udS _)))).mp e
 have L8:loc (Bj6 D)^4∣C0:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul]
  exact pk
 obtain ⟨C',e⟩:=L8
 have cn':C'≠0:=right_ne_zero_of_mul (show loc (Bj6 D)^4*C'≠0 by rw[<-e];exact nc)
 rw[e] at qe deg UZ
 obtain ⟨A,load,fa⟩:=SDH s C' qe
 have ca:=cp.of_isCoprime_of_dvd_right (D9E A)
 have L7:=cp.of_isCoprime_of_dvd_right (D9E (Bj6 D))
 have kept:u0*p.r z^2∣s.UP*C':=by
  rw[mul_left_comm] at UZ
  exact L7.pow_right.dvd_of_dvd_mul_left UZ
 have d:=natDegree_le_of_dvd (ca.mul_dvd kept fa) (mul_ne_zero s.HSu cn')
 rw[natDegree_mul (mul_ne_zero un sr) (udS _),natDegree_mul un sr,natDegree_pow,
  AXZ,natDegree_mul s.HSu cn'] at d
 have tc:=t.ld
 rw[<-natDegree_mul (udS _) t.ln,<-t.lu] at tc
 rw[natDegree_mul (pow_ne_zero _ (udS _)) cn',natDegree_pow,AXZ,
  show (Bj6 D).card=D.n3 by unfold Bj6 n3;congr 1,AXZ (low D),Bjm] at deg
 have hj:=j.B1W CJi z hz D a b c
 unfold wY at tc
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,AXZ,uk0]
  have:=D.BMA
  unfold N at*
  omega
 obtain ⟨overall,⟨AA0,strong₂⟩,NB,short,O1,simul,root,extra⟩:=Kw
 rw[<-a] at NB O1
 have RA:u0.natDegree+2*(p.r z).natDegree+4*D.n3+428090<=2*cost D+2*(D.n0+D.n1)+D.n0:=by omega
 have dc:=(Aiy D).1
 rw[<-a] at dc
 have C8x:=Yx.unP _ D.ucc
 rw[<-a] at C8x
 have K9:(Px (f.a z)).natDegree<=cost D:=by omega
 unfold AUU
 clear * - lowd RA dc AA0 strong₂ short hh hj overall NB O1 extra Kj K9 root
 have AQ2:2097152-f.H.natDegree=D.n0+D.n1:=by omega
 rcases NB.2 with step|step<;>refine ⟨⟨by linarith,by linarith,by linarith⟩,by linarith,by linarith,?_,by rw[AQ2];linarith,by linarith⟩
 all_goals intro k ka kd;constructor<;>linarith
end AAA
end vP
end
end Wz
end
section
set_option maxHeartbeats 900000
namespace Wz
open Matrix
variable {S:Finset K} {q:ℕ} (f:Wz S q)
noncomputable section
namespace vP
variable {f} (j:f.vP)
namespace AAA
variable {j} (p:j.AAA)
section
structure AJK (z:K):Prop where
 mem:z∈S
 WU:IsCoprime (p.r z) f.H
 rn:p.r z≠0
 FtZ:∀u0 a0:K[X],j.h z=a0*u0->IsCoprime u0 (LY*p.q0)->
   u0.natDegree+2*(p.r z).natDegree<=207662
 rg:2*(p.r z).natDegree<=207662
 hr:3*(p.r z).natDegree+(j.h z).natDegree<=480638
 hw:(j.h z).natDegree<=272778
 usJ:(j.h z).natDegree+f.H.natDegree<=2257879
 O08:∀K0:ℕ,K0+171537<=(f.a z).natDegree->
   K0+(Px (f.a z)).natDegree=(f.a z).natDegree->
   K0+f.AUU<=112051/\2*(j.h z).natDegree+2*(p.r z).natDegree+3*K0<=688871
 HpZ:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.AUU<=
   1129744+(Px (f.a z)).natDegree
 Hpa:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.AUU<=
   1048577+(Px (f.a z)).natDegree \/
  16*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.AUU<=
   3484043+7*(Px (f.a z)).natDegree
 Azh:2*(j.h z).natDegree+4*(p.r z).natDegree+2*(f.a z).natDegree+f.AUU<=1308182/\
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(f.a z).natDegree<=1539511
 MC7:(f.a z).natDegree+f.AUU<=375730
 Pik:(f.c z).natDegree+f.AUU<=4570030
 bg2:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3685847<=2*f.H.natDegree
 pp:2*(f.a z).natDegree+5535021<=3*f.H.natDegree
 bg:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree<=375730
 py:j.P.natDegree+(j.h z).natDegree+f.AUU<=(2097148+f.Bro)
 pw:j.P.natDegree+(j.h z).natDegree<=2472882
 FyB:4*((f.a z).natDegree+f.AUU)+f.AUU<=1048577+(Px (f.a z)).natDegree \/
  16*((f.a z).natDegree+f.AUU)+f.AUU<=3484043+7*(Px (f.a z)).natDegree
 Pil:∀y∈S,(f.c y).natDegree+2*f.AUU+(Yx.A2k (f.a z)).natDegree<=4618527
 Hpb:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree<=112051+(Px (f.a z)).natDegree
 I6p:∀y∈S,(f.c y).natDegree+f.AUU<=4306351+(Px (f.a z)).natDegree
 O3u:∀u0 a0:K[X],j.h z=a0*u0->IsCoprime u0 (LY*p.q0)->
   u0.natDegree+2*(p.r z).natDegree<=(Px (f.a z)).natDegree
 PeF:∀u0 a0:K[X],j.h z=a0*u0->IsCoprime u0 (LY*p.q0)->
  924707*u0.natDegree+611284*f.AUU+1405722*f.AGt.natDegree<=197108180370
 Hg5:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+f.AUU<=f.Bro
theorem gd:p.g.natDegree<=375730:=by
 by_cases n:j.APc=0
 .have u:p.AE9=0:=sq_eq_zero_iff.mp
     ((mul_eq_zero.mp (p.e0.symm.trans n)).resolve_left p.gn)
  have v:j.A1p≠0:=by
   intro h
   have m:=sq_eq_zero_iff.mp ((mul_eq_zero.mp (p.e1.symm.trans h)).resolve_left p.gn)
   have:=p.WU
   rw[u,m] at this
   exact this.isUnit_of_dvd (dvd_zero _)|>.ne_zero rfl
  exact (natDegree_le_of_dvd ⟨_,p.e1⟩ v).trans j.b1d
 exact (natDegree_le_of_dvd ⟨_,p.e0⟩ n).trans j.b0d
theorem qn:p.q0≠0:=by
 intro e
 obtain ⟨T,te⟩:=(uiP _).mp e
 have d:f.H∣T^2:=by rw[<-te];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
 have div:f.H∣j.A*p.g:=by
  apply (mul_dvd_mul_iff_left f.hn).mp
  rw[show f.H*(j.A*p.g)=j.A*f.H*p.g by ring,te,<-sq]
  exact pow_dvd_pow_of_dvd ((f.hs.dvd_pow_iff_dvd (by decide:2≠0)).mp d) 2
 have Kw:=(natDegree_le_of_dvd div (mul_ne_zero j.an p.gn)).trans
  (natDegree_mul_le.trans (Nat.add_le_add j.ad p.gd))
 have:=f.hd
 omega
theorem FpH (hq:q=1\/q=2) {y z:K} (h:y≠z):IsCoprime (p.r y) (p.r z):=by
 have unit:=uoh hq h
 have en:IsUnit (x q y-x q z):=by
  have e:(x q y-x q z)^2=ABF q y-ABF q z:=by
   rw[sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
   rfl
  rw[<-e,sq] at unit
  exact isUnit_of_mul_isUnit_left unit
 exact udK.Jlc p.WU en
theorem clean (hq:q=1\/q=2) (T:Finset K) (u:K[X]) (un:u≠0):
  ∃ U⊆T,T.card<=U.card+u.natDegree/\∀ z∈U,IsCoprime (p.r z) u:=by
 have good {z y:K} (h:z≠y) {Age:K[X]} (_d:Age∣u)
   (z0:Age∣p.r z) (y0:Age∣p.r y):=(p.FpH hq h).isUnit_of_dvd' z0 y0
 obtain ⟨U,sub,sz,e⟩:=udK.My5 un p.r T good
 exact ⟨U,sub,sz,fun z hz=>(e z hz).symm⟩
theorem OtU (AJO:f.BNf) (hq:q=1\/q=2):
  (S.filter fun z=>(min 2472882 ((2097148+f.Bro)-f.AUU))<j.P.natDegree+(j.h z).natDegree).card<=3:=by
 let T:=S.filter fun z=>(min 2472882 ((2097148+f.Bro)-f.AUU))<j.P.natDegree+(j.h z).natDegree
 by_contra! h
 change 3<T.card at h
 obtain ⟨z,hz,maxh⟩:=Finset.exists_min_image T (fun x=>(j.h x).natDegree)
  (Finset.card_pos.mp (by omega:0<T.card))
 have n:j.P≠0:=by
  intro e
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hz
  rw[e,natDegree_zero] at v
  have w:=f.ad z u
  rw[j.ea _ u,natDegree_mul (j.hn z u) j.an] at w
  have:=f.hd
  have:=f.EqW
  unfold AUU at v
  omega
 have Kw (y:K) (hy:y∈T):
   (ugz (ABF q y) j.XP (f.H*j.P) j.BBy 0).natDegree<=f.H.natDegree+(min 2472882 ((2097148+f.Bro)-f.AUU))-(j.h z).natDegree:=by
  have u:=(Finset.mem_filter.mp hy).1
  obtain ⟨_,_,CJi,rt⟩:=AJO
  obtain ⟨_,D,s,_,_,cy,h,Kw,_,_⟩:=rt y u
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,AXZ,uk0]
   have:=D.BMA
   unfold N at*
   omega
  have c:=(Aiy D).2.2
  rw[<-cy] at c
  norm_num[wY] at c
  have:=Kw.1
  have K2:=f.HSq (D:=D) (by unfold AUU;omega)
    Kw.2.2.2.2.2.2.1 Kw.2.1 Kw.2.2.2.2.2.2.2
  unfold AUU at K2 ⊢
  have eq:ugz (ABF q y) j.XP (f.H*j.P) j.BBy 0=j.Pz y:=by unfold ugz Pz;ring
  rw[eq]
  by_cases v:j.Pz y=0
  .simp[v]
  rw[show f.c y=j.h y*j.Pz y from j.ec y u,natDegree_mul (j.hn y u) v] at c
  have:=maxh y hy
  omega
 have d:=(uwj hq (by omega:4<=T.card) Kw).2.1
 rw[natDegree_mul f.hn n] at d
 have:=f.hd
 have:=(Finset.mem_filter.mp hz).2
 omega
end
section
theorem Oit (AJO:f.BNf) (hq:q=1\/q=2) (hs:70000000<=S.card):
  ∃ U:Finset K,S.card<=U.card+10000000/\∀z∈U,p.AJK z:=by
 obtain ⟨U,sub,sz,gr⟩:=p.clean hq S _ (mul_ne_zero ARA p.qn)
 let B:=S.filter fun z=>(min 2472882 ((2097148+f.Bro)-f.AUU))<j.P.natDegree+(j.h z).natDegree
 refine ⟨U \ B,?_,?_⟩
 .have bc:B.card<=3:=OtU (j:=j) AJO hq
  have gh:U.card<=(U \ B).card+B.card:=Finset.card_le_card_sdiff_add_card
  have qd:p.q0.natDegree<=_:=((natDegree_derivative_le (j.A*f.H*p.g)).trans (Nat.sub_le _ _)).trans
   (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add j.ad f.hu)) p.gd))
  have Kw:=(natDegree_mul_le (p:=LY) (q:=p.q0)).trans (Nat.add_le_add udu.le qd)
  omega
 intro z hz
 obtain ⟨u,v⟩:=Finset.mem_sdiff.mp hz
 have t:=sub u
 have all:=p.Otx AJO z t (gr z u)
 obtain ⟨⟨rg,_⟩,hr,hw,NB,KX⟩:=all 1 (j.h z) (mul_one _).symm isCoprime_one_left
 rw[natDegree_one,zero_add] at rg
 obtain ⟨_,_,CJi,rt⟩:=AJO
 obtain ⟨bn,D,s,a,b,c,h,Kw,lowd,_,_,_,_,other71⟩:=rt z t
 have cp:IsCoprime (p.r z) f.H:=(gr z u).of_mul_right_left.of_isCoprime_of_dvd_right ⟨CJi.l,CJi.hl.symm⟩
 have rn:p.r z≠0:=by intro n;apply bn;rw[p.br z t,n,zero_pow (by decide:2≠0),mul_zero]
 have bd:=f.bd z t
 rw[p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
  natDegree_mul (j.hn z t) p.gn,natDegree_pow] at bd
 have pp:2*(f.a z).natDegree+5535021<=3*f.H.natDegree:=by
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,AXZ,uk0]
   have:=D.BMA
   unfold N at*
   omega
  rw[a]
  have:=Kw.2.1
  have:=Kw.1
  have:=Kw.2.2.1.1
  have aD:=(Aiy D).1
  have dD:=Yx.unP _ D.ucc
  omega
 have bg2:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3685847<=2*f.H.natDegree:=by
  have:=f.hd
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,AXZ,uk0]
   have:=D.BMA
   unfold N at*
   omega
  have d:=(Aiy D).2.1
  rw[<-b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have:=Kw.2.1
  omega
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,AXZ,uk0]
  have:=D.BMA
  unfold N at*
  omega
 have a51:=(Aiy D).1
 have K5:=(Aiy D).2.2
 rw[<-a] at a51
 rw[<-c] at K5
 unfold wY at K5
 have L9:=Kw.1
 have usJ:(j.h z).natDegree+f.H.natDegree<=2257879:=by
  have hj:=j.B1W CJi z t D a b c
  have:=Kw.2.1
  have:=Kw.1
  omega
 have HpZ:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.AUU<=
   1129744+(Px (f.a z)).natDegree:=by
  have d:=(Aiy D).2.1
  rw[<-b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have cc:=Kw.2.2.1.1
  rw[<-a] at cc
  unfold AUU
  omega
 have Hpa:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.AUU<=
   1048577+(Px (f.a z)).natDegree \/
  16*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.AUU<=
   3484043+7*(Px (f.a z)).natDegree:=by
  have d:=(Aiy D).2.1
  rw[<-b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have cc:=Kw.2.2.1.2
  rw[<-a] at cc
  unfold AUU
  clear * - hh d cc
  omega
 have Etp:=Kw.2.2.2.2.1
 rw[<-a] at Etp
 have Hpb:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree<=112051+(Px (f.a z)).natDegree:=by
  have d:=(Aiy D).2.1
  rw[<-b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  clear * - hh d Etp
  omega
 have I6p:∀y∈S,(f.c y).natDegree+f.AUU<=4306351+(Px (f.a z)).natDegree:=by
  intro y hy
  have:=other71 y hy
  unfold AUU
  omega
 have lim:j.P.natDegree+(j.h z).natDegree<=min 2472882 ((2097148+f.Bro)-f.AUU):=by
  by_contra! h
  apply v
  exact Finset.mem_filter.mpr ⟨t,lt_of_not_ge (by omega)⟩
 have Hg5:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+f.AUU<=f.Bro:=by
  have d:=(Aiy D).2.1
  rw[<-b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have span:=f.HSq (D:=D) (by unfold AUU;omega)
   Kw.2.2.2.2.2.2.1 Kw.2.1 Kw.2.2.2.2.2.2.2
  unfold AUU at span ⊢
  omega
 have:=f.hd
 have:=f.EqW
 unfold AUU at lim
 refine ⟨t,cp,rn,fun _ _ a b=>(all _ _ a b).1.1,rg,hr,hw,usJ,NB,HpZ,Hpa,KX,by unfold AUU;omega,by unfold AUU;omega,bg2,pp,bd,by unfold AUU;omega,by omega,?_,?_,Hpb,I6p,fun _ _ a b=>(all _ _ a b).1.2.1,fun _ _ a b=>(all _ _ a b).1.2.2,Hg5⟩
 .have I6o:=Kw.2.2.1.2
  rw[<-a] at I6o
  unfold AUU
  omega
 intro y hy
 have Jle:=other71 y hy
 have MO:=Kw.2.2.1.2
 have O1:=Kw.2.2.2.2
 rw[<-a] at MO O1
 have eq:=Yx.unP _ (f.an z t)
 unfold AUU
 clear * - MO O1 eq Jle a51 hh
 rcases MO with u|u<;>omega
def xh (z:K):=j.h z*p.r z
def d (z y:K):=(p.xh z*p.xh y).derivative
def wt (z y:K):=(p.r z)^2*(p.r y)^2*p.d z y
theorem dd (z y:K):(p.d z y).natDegree<=(j.h z).natDegree+(p.r z).natDegree+
  ((j.h y).natDegree+(p.r y).natDegree):=
 ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans
  (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
theorem xhd {z:K} (hz:p.AJK z):(p.xh z).natDegree<=324254:=by
 have:=hz.bg
 have:=hz.hw
 have:=hz.rg
 have:=hz.hr
 apply natDegree_mul_le.trans
 omega
theorem Ld {z:K} (hz:p.AJK z):p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree<=1424306:=by
 have d:=(natDegree_mul_le (p:=p.g) (q:=j.P))
 rw[p.lp,natDegree_pow] at d
 have:=hz.pw
 have:=hz.bg
 omega
theorem PiV {z:K} (hz:p.AJK z):
 p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree+652168<=f.H.natDegree:=by
 have d:=(natDegree_mul_le (p:=p.g) (q:=j.P))
 rw[p.lp,natDegree_pow] at d
 have a:=hz.py
 have b:=hz.Hg5
 have span:=f.EqW.2.1
 have h:=f.hu
 unfold AUU at a b
 omega
end
end AAA
end vP
end
end Wz
end
section
set_option maxHeartbeats 1950000
namespace Wz
open Matrix
variable {S:Finset K} {q:ℕ} (f:Wz S q)
noncomputable section
namespace vP
variable {f} (j:f.vP)
namespace AAA
variable {j} (p:j.AAA)
theorem u7Z (AJO:f.BNf) {z:K} (hz:p.AJK z):
 (f.a z).natDegree+2*f.AUU<=396406/\
 (f.c z).natDegree+2*f.AUU<=4590706/\
 (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+f.AUU<=f.Bro:=by
 obtain ⟨_,_,_,rt⟩:=AJO
 obtain ⟨bn,D,s,a,b,c,h,Kw,_⟩:=rt z hz.mem
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,AXZ,uk0]
  have:=D.BMA
  unfold N at*
  omega
 obtain ⟨a1,b1,c1⟩:=Aiy D
 rw[<-a] at a1
 rw[<-c] at c1
 rw[<-b,natDegree_mul f.hn bn,p.br z hz.mem,natDegree_mul (mul_ne_zero (j.hn z hz.mem) p.gn) (pow_ne_zero _ hz.rn),
  natDegree_mul (j.hn z hz.mem) p.gn,natDegree_pow] at b1
 have:=Kw.2.1
 have:=Kw.1
 unfold wY at b1 c1
 have K2:=f.HSq (D:=D) (by unfold AUU;omega)
   Kw.2.2.2.2.2.2.1 Kw.2.1 Kw.2.2.2.2.2.2.2
 unfold AUU at K2 ⊢
 omega
theorem RS8 (AJO:f.BNf) {z:K} (hz:p.AJK z):
 p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree+f.AUU<=(1048574+f.Bro):=by
 have d:=natDegree_mul_le (p:=p.g) (q:=j.P)
 rw[p.lp,natDegree_pow] at d
 have:=hz.py
 have:=(p.u7Z AJO hz).2.2
 omega
private theorem K7 {F:Type*} [Field F] {h:F[X]} (hn:h≠0):Yx.A2k h≠0:=
 ne_zero_of_dvd_ne_zero hn (EuclideanDomain.gcd_dvd_left _ _)
private theorem K8 {F:Type*} [Field F] {u h A E:F[X]} (d:u∣h) (da:u∣(h*A).derivative*E):
 u∣Yx.A2k (h*A)*E:=by
 rw[Yx.A2k,EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm (h*A).derivative _ E]
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _) _)
  (dvd_mul_of_dvd_left da _)
private theorem CjR {u h F g E T n A:K[X]} (d:u∣h) (WU:IsCoprime u (LY*(F*g)))
 (ht:T≠0) (e:LY*n^2=h*(F*g)*E*T^2):
 u∣Yx.A2k (h*A)*E:=by
 have x:=congrArg derivative e
 rw[derivative_mul,uc9,mul_zero,add_zero,derivative_mul,uc9,mul_zero,add_zero] at x
 have y:LY*(h*(F*g)*E).derivative=LY.derivative*(h*(F*g)*E):=by
  apply mul_right_cancel₀ (pow_ne_zero 2 ht)
  rw[mul_assoc,<-x,mul_left_comm,e,mul_assoc LY.derivative]
 have dd:u∣LY*(F*g)*(h.derivative*E):=by
  rw[derivative_mul,derivative_mul,add_mul,mul_add,mul_add] at y
  have v:u∣LY.derivative*(h*(F*g)*E):=
   dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _) _
  rw[<-y] at v
  have v1:=(dvd_add_left (show u∣LY*(h*(F*g)*E.derivative) from
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _) _)).mp v
  have v2:=(dvd_add_left (show u∣LY*(h*(F*g).derivative*E) from
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _) _)).mp v1
  convert v2 using 1
  ring
 have dh:=WU.dvd_of_dvd_mul_left dd
 have da:u∣(h*A).derivative*E:=by
  rw[derivative_mul,add_mul,mul_right_comm h.derivative A E]
  exact dvd_add (dvd_mul_of_dvd_left dh _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _)
 exact K8 d da

theorem Lp3 (AJO:f.BNf) {z:K} (hz:p.AJK z) (B u:K[X])
 (eu:j.h z=B*u) (WU:IsCoprime u (LY*p.q0*p.g)):
  3*(j.h z).natDegree<=359976+3*f.AUU+B.natDegree/\
  100*u.natDegree<=8230062+72*f.AUU/\
  (f.a z).natDegree+3*u.natDegree+4*f.Bro<=2097100+f.AUU+f.AGt.natDegree/\
  (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3*u.natDegree+4*f.Bro<=2097098+2*f.AUU+f.AGt.natDegree/\
  (f.c z).natDegree+3*u.natDegree+4*f.Bro<=6291400+f.AUU+f.AGt.natDegree:=by
 obtain ⟨_,_,CJi,rt⟩:=AJO
 obtain ⟨bn,D,s,a,b,c,h,Kw,lowd,_,_,_,ACC,_⟩:=rt z hz.mem
 have nn:B*u≠0:=eu ▸ j.hn z hz.mem
 have eqh:=congrArg natDegree eu
 rw[natDegree_mul (left_ne_zero_of_mul nn) (right_ne_zero_of_mul nn)] at eqh
 have du:u∣D.f1.eval D.P:=by
  rw[Gbx,<-a,<-b,<-c,j.ea z hz.mem,j.eb z hz.mem,j.ec z hz.mem,eu]
  refine ⟨B*(j.A*D.P^4+f.H*(j.APc+ABF q z*j.A1p)*D.P^2+
    (j.XP+ABF q z*f.H*j.P+ABF q z^2*j.BBy)),by ring⟩
 obtain ⟨R,er⟩:=du
 have nr:u*R≠0:=by rw[<-er];exact D.u0K
 have val (i:I) (hi:i∈D.Az):(X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣R:=by
  have g:=D.GAP i hi
  rw[er] at g
  have co:IsCoprime (X-C (BinaryIRSProfile.domain i)) u:=
   WU.of_mul_right_left.of_mul_right_left.symm.of_isCoprime_of_dvd_left
    (show X-C (BinaryIRSProfile.domain i)∣LY by rw[show LY=loc Finset.univ by unfold LY;rfl];exact BYm i _ (Finset.mem_univ _))
  exact co.pow_left.dvd_of_dvd_mul_left g
 have ld:=utE D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
   R (right_ne_zero_of_mul nr) _ val
 have sa:D.a1+3*D.a2+5*D.a3<=R.natDegree:=by
  have e:D.a1+3*D.a2+5*D.a3=
    ∑ i∈D.Az,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 3 else 0)+(if 3<=D.k i then 5 else 0)):=by
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
   simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
   unfold a1 a2 a3;ring
  rw[e];apply le_trans _ ld;apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 have charge:u.natDegree+235680+2*D.n3<=cost D+3*D.n0+2*D.n1:=by
  have top:=D.G3H
  rw[er,natDegree_mul (left_ne_zero_of_mul nr) (right_ne_zero_of_mul nr)] at top
  have sz:1476660<=D.Az.card:=D.A5a
  have cnt:=D.u9z
  have lim:=D.Foi
  clear * - sa top sz cnt lim ACC
  unfold cost wY at*
  omega
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,AXZ,uk0]
  have:=D.BMA
  unfold N at*
  omega
 have hj:=j.B1W CJi z hz.mem D a b c
 have RA:u.natDegree+2*(p.r z).natDegree<=207662:=hz.FtZ _ _ eu WU.of_mul_right_left
 obtain ⟨overall,⟨AA0,strong₂⟩,NB,short,O1,simul,root,extra⟩:=Kw
 have l:f.AUU=D.n0+D.n1:=by unfold AUU;omega
 rw[l]
 have K2:=f.EqW.2.1
 have O7:=hz.PeF _ _ eu WU.of_mul_right_left
 have AzB:=f.OUS
 rw[l,root] at AzB O7
 have two:6*cost D+10*(D.n0+D.n1)<=2097154+5*D.n3 \/
     6*cost D+9*(D.n0+D.n1)+u.natDegree<=2097154+5*D.n3:=by
  have va:=(Aiy D).1
  have va2:=Yx.unP _ D.ucc
  rcases simul with step|⟨E,n,en,_,eq,step⟩
  .left;omega
  right
  have co:IsCoprime u (LY*(f.H*p.g)):=by
   have h0:=WU.of_mul_right_left.of_mul_right_left
   exact h0.mul_right ((h0.of_isCoprime_of_dvd_right ⟨CJi.l,CJi.hl.symm⟩).mul_right WU.of_mul_right_right)
  have he:LY*n^2=j.h z*(f.H*p.g)*E*(p.r z*loc (low D))^2:=by
   rw[eq,<-b,p.br z hz.mem]
   ring
  have d0:=CjR (A:=j.A) (show u∣j.h z from ⟨B,eu.trans (mul_comm _ _)⟩) co
    (mul_ne_zero hz.rn (udS _)) he
  rw[<-j.ea z hz.mem,a] at d0
  have gne:Yx.A2k (D.gj 2)≠0:=K7 D.ucc
  have MO:=natDegree_le_of_dvd d0 (mul_ne_zero gne en)
  rw[natDegree_mul gne en] at MO
  omega

 have joint:cost D+3*u.natDegree+4*f.Bro<=2097100+(D.n0+D.n1)+D.n3:=by
  have K4:=f.EqW.2.2
  rw[l] at K4
  rcases two with ch|ch<;>linarith only[ch,AA0,strong₂,charge,K2,K4,AzB,O7,extra,short,overall,lowd,Nat.zero_le D.n0,Nat.zero_le D.n1,Nat.zero_le D.n3]
 obtain ⟨a1,b1,c1⟩:=Aiy D
 rw[<-a] at a1
 rw[<-c] at c1
 rw[<-b,natDegree_mul f.hn bn,p.br z hz.mem,natDegree_mul (mul_ne_zero (j.hn z hz.mem) p.gn) (pow_ne_zero _ hz.rn),
  natDegree_mul (j.hn z hz.mem) p.gn,natDegree_pow] at b1
 unfold wY at b1 c1
 clear * - hh hj eqh charge AA0 short overall lowd a1 b1 c1 joint extra root O7 two strong₂
 refine ⟨?_,by linarith,by omega,by omega,by omega⟩
 rcases two with ch|ch<;>linarith
theorem Lp2 (AJO:f.BNf) {z:K} (hz:p.AJK z) (B u:K[X])
 (eu:j.h z=B*u) (WU:IsCoprime u (LY*p.q0*p.g)):
  3*(j.h z).natDegree<=359976+3*f.AUU+B.natDegree/\
  100*u.natDegree<=8230062+72*f.AUU:=by
 have q:=p.Lp3 AJO hz B u eu WU
 exact ⟨q.1,q.2.1⟩
private theorem L6 {H B N T J:K[X]} (hs:Squarefree H) (nb:B≠0)
 (bt:B^2∣T) (bn:∀D:K[X],D∣H ->D∣B ->B*D^2∣H*N)
 (m:K[X]) (UZ:N^2+T^2*m^2=H^2*J):B^2∣J:=by
 letI:NormalizedGCDMonoid K[X]:=Classical.choice inferInstance
 let D:=GCDMonoid.gcd H B
 let A:=H/D
 let XP:=B/D
 have dh:D∣H:=GCDMonoid.gcd_dvd_left _ _
 have db:D∣B:=GCDMonoid.gcd_dvd_right _ _
 have dn:D≠0:=ne_zero_of_dvd_ne_zero nb db
 have eh:H=D*A:=(EuclideanDomain.mul_div_cancel' dn dh).symm
 have eb:B=D*XP:=(EuclideanDomain.mul_div_cancel' dn db).symm
 have cp:IsCoprime A XP:=isCoprime_div_gcd_div_gcd nb
 have sd:Squarefree (D*A):=eh ▸ hs
 have ad:IsCoprime A D:=(squarefree_mul_iff.mp sd).1.symm.isCoprime
 have ab:IsCoprime A B:=by rw[eb];exact ad.mul_right cp
 have vn:B*D∣N:=by
  have v:=bn D dh db
  rw[eh,show B*D^2=D*(B*D) by ring,mul_assoc D A N] at v
  exact (ab.mul_right ad).symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left dn).mp v)
 have vt:B*D∣T:=(show B*D∣B^2 by rw[sq];exact mul_dvd_mul_left _ db).trans bt
 have q:(B*D)^2∣H^2*J:=by
  rw[<-UZ]
  exact dvd_add (pow_dvd_pow_of_dvd vn _) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd vt _) _)
 rw[eh,mul_comm B D,mul_pow,mul_pow,mul_assoc (D^2) (A^2) J] at q
 have qa:B^2∣A^2*J:=(mul_dvd_mul_iff_left (pow_ne_zero 2 dn)).mp q
 exact ab.symm.pow_left.pow_right.dvd_of_dvd_mul_left qa
private theorem K6 (AJO:f.BNf) {z:K} (hz:p.AJK z)
 {B u T J m:K[X]} (eu:j.h z=B*u) (WU:IsCoprime u (LY*p.q0*p.g))
 (bt:B^2∣T) (bj:B^2∣J)
 (me:j.A*(f.msg z)^4+f.H*j.B z*(f.msg z)^2+j.Pz z=f.H^3*m):
 B^4*f.AGt∣T^4*m+j.A*f.H*J^2+j.B z*T^2*J:=by
 have r:=f.Fkt z hz.mem
 obtain ⟨_,_,CJi,_⟩:=AJO
 have co:IsCoprime f.AGt u:=by
  apply WU.of_mul_right_left.of_mul_right_left.symm.of_isCoprime_of_dvd_left
  rw[<-CJi.hl]
  exact dvd_mul_of_dvd_left r _
 have pull (P:K[X]) (hp:f.AGt∣j.h z*P):f.AGt∣B*P:=by
  rw[eu,mul_comm B u,mul_assoc] at hp
  exact co.dvd_of_dvd_mul_left hp
 have rb:f.AGt∣B*j.B z:=by
  apply pull
  rw[<-show f.b z=j.h z*j.B z from j.eb z hz.mem]
  exact (dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans (f.BW9 z hz.mem).2.1
 have rm:f.AGt∣B*m:=by
  apply pull
  have h:=f.Gbv z hz.mem
  change f.H^3*f.AGt^2∣f.c z+f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2 at h
  rw[j.ea z hz.mem,show f.b z=j.h z*j.B z from j.eb z hz.mem,
   show f.c z=j.h z*j.Pz z from j.ec z hz.mem] at h
  have eq:j.h z*j.Pz z+j.h z*j.A*(f.msg z)^4+f.H*(j.h z*j.B z)*(f.msg z)^2=
      f.H^3*(j.h z*m):=by linear_combination j.h z*me
  rw[eq] at h
  exact (dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans
    ((mul_dvd_mul_iff_left (pow_ne_zero 3 f.hn)).mp h)
 obtain ⟨t,et⟩:=bt
 obtain ⟨l,el⟩:=bj
 refine dvd_add (dvd_add ?_ ?_) ?_
 .apply dvd_trans (mul_dvd_mul_left (B^4) rm)
  exact ⟨B^3*t^4,by rw[et];ring⟩
 .apply dvd_trans (mul_dvd_mul_left (B^4) r)
  exact ⟨j.A*l^2,by rw[el];ring⟩
 .apply dvd_trans (mul_dvd_mul_left (B^4) rb)
  exact ⟨B*t^2*l,by rw[et,el];ring⟩
theorem SlZ (AJO:f.BNf) {z:K} (hz:p.AJK z) (N T:K[X]) (tn:T≠0)
 (nd:N.natDegree+f.AUU<=(1048580+f.Bro)+(j.h z).natDegree)
 (td:T.natDegree+f.AUU<=f.Bro+(j.h z).natDegree)
 (B u:K[X]) (eu:j.h z=B*u) (WU:IsCoprime u (LY*p.q0*p.g))
 (bt:B^2∣T) (bn:∀D:K[X],D∣f.H ->D∣B ->B*D^2∣f.H*N) (UZ:f.H^2∣N^2+T^2*(f.msg z)^2):False:=by
 obtain ⟨J,e⟩:=UZ
 have E:N^2=T^2*(f.msg z)^2+f.H^2*J:=by
  rw[<-e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 have F:N^4=T^4*(f.msg z)^4+f.H^4*J^2:=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul N,E,add_pow_char _ _ 2];ring
 obtain ⟨m,me⟩:=j.BXD z
 let W:=j.A*N^4+f.H*j.B z*T^2*N^2+j.Pz z*T^4
 let R:=T^4*m+j.A*f.H*J^2+j.B z*T^2*J
 have dvd:W=f.H^3*R:=by
  unfold W R
  rw[F,E]
  linear_combination T^4*me
 have nb:B≠0:=left_ne_zero_of_mul (eu ▸ j.hn z hz.mem:B*u≠0)
 have bj:B^2∣J:=L6 f.hs nb bt bn (f.msg z) e
 have br:B^4*f.AGt∣R:=p.K6 AJO hz eu WU bt bj me
 have n:W≠0:=by
  intro w
  apply f.FH8 z hz.mem N T tn
  rw[j.ea z hz.mem,show f.b z=j.h z*j.B z from j.eb z hz.mem,show f.c z=j.h z*j.Pz z from j.ec z hz.mem]
  unfold W at w
  linear_combination j.h z*w
 have d:f.H^3*(B^4*f.AGt)∣W:=by rw[dvd];exact mul_dvd_mul_left _ br
 have top:=natDegree_le_of_dvd d n
 have nv:=ne_zero_of_dvd_ne_zero f.hn (f.Fkt z hz.mem)
 rw[natDegree_mul (pow_ne_zero _ f.hn) (mul_ne_zero (pow_ne_zero _ nb) nv),
   natDegree_mul (pow_ne_zero _ nb) nv,natDegree_pow,natDegree_pow] at top
 obtain ⟨_,_,jointA,jointB,jointC⟩:=p.Lp3 AJO hz B u eu WU
 have LC:(j.h z).natDegree=B.natDegree+u.natDegree:=by
  have ne:B*u≠0:=eu ▸ j.hn z hz.mem
  rw[eu,natDegree_mul nb (right_ne_zero_of_mul ne)]
 have hd:=f.hd
 have hu:=f.hu
 have lo:f.H.natDegree+f.AUU=2097152:=by unfold AUU;omega
 rw[j.ea z hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at jointA
 have a:2*(j.A*N^4).natDegree<6*f.H.natDegree+8*B.natDegree+2*f.AGt.natDegree:=by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 natDegree_mul_le)
  rw[natDegree_pow]
  omega
 have b:2*(f.H*j.B z*T^2*N^2).natDegree<6*f.H.natDegree+8*B.natDegree+2*f.AGt.natDegree:=by
  have d:=natDegree_mul_le (p:=f.H*j.B z*T^2) (q:=N^2)
  have h:=natDegree_mul_le (p:=f.H*j.B z) (q:=T^2)
  have e:=natDegree_mul_le (p:=f.H) (q:=j.B z)
  have b0:=(natDegree_mul_le (p:=p.g) (q:=p.r z^2))
  rw[natDegree_pow] at b0
  rw[<-p.r2] at b0
  rw[natDegree_pow] at d h
  omega
 have c:2*(j.Pz z*T^4).natDegree<6*f.H.natDegree+8*B.natDegree+2*f.AGt.natDegree:=by
  by_cases v:j.Pz z=0
  .simp only[v,zero_mul,natDegree_zero];omega
  rw[show f.c z=j.h z*j.Pz z from j.ec z hz.mem,natDegree_mul (j.hn z hz.mem) v] at jointC
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 natDegree_mul_le)
  rw[natDegree_pow]
  omega
 have d1:=natDegree_add_le (j.A*N^4) (f.H*j.B z*T^2*N^2)
 have d2:=natDegree_add_le (j.A*N^4+f.H*j.B z*T^2*N^2) (j.Pz z*T^4)
 unfold W at top
 omega
end AAA
end vP
end
end Wz
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitLinPiece60
