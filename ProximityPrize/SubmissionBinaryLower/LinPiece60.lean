import ProximityPrize.SubmissionBinaryLower.LinFixed60
set_option Elab.async false
set_option linter.all false
section UnitLinPiece60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1950000
namespace ubr
open Matrix
private theorem gridDen78 {F:Type*} [Field F] [CharP F 2] {p:F[X]} (pn:p≠0):
 denominator p∣p:=by
 have gd:Twin.core47 p∣p:=EuclideanDomain.gcd_dvd_left _ _
 have gn0:=ne_zero_of_dvd_ne_zero pn gd
 have eq:Twin.core47 p*denominator p=p:=EuclideanDomain.mul_div_cancel' gn0 gd
 exact ⟨Twin.core47 p,by rw[mul_comm];exact eq.symm⟩
private theorem gridPrice78 {a b H L R u E n:K[X]}
 (an:a≠0) (bn:b≠0) (hn:H≠0) (ln:L≠0) (nn:n≠0) (en:E≠0)
 (hs:Squarefree (H*L)) (rH:R∣H) (rb:R^2∣b)
 (ua:u∣a) (ub:u∣b) (cp:IsCoprime u (H*L))
 (eq:H*L*n^2=H*b*L^2*E):
  2*(u.natDegree+(denominator a).natDegree+R.natDegree)+L.natDegree≤
  2*a.natDegree+b.natDegree+E.natDegree:=by
 have rn:=ne_zero_of_dvd_ne_zero hn rH
 have hit:n^2=b*L*E:=by
  apply mul_left_cancel₀ (mul_ne_zero hn ln)
  rw[eq]; ring
 have sqL:=hs.squarefree_of_dvd (dvd_mul_left L H)
 have dl:L∣n:=by
  apply (sqL.dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[hit]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
 have dr:R∣n:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[hit]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left rb _) _
 have rel:IsCoprime R L:=(squarefree_mul_iff.mp hs).1.isCoprime.of_isCoprime_of_dvd_left rH
 obtain ⟨w,ew⟩:=rel.mul_dvd dr dl
 have wn:=right_ne_zero_of_mul (show R*L*w≠0 by rw[←ew]; exact nn)
 have dw:u∣w^2:=by
  apply (cp.of_isCoprime_of_dvd_right (mul_dvd_mul_right rH L)).pow_right.dvd_of_dvd_mul_left
  rw[←mul_pow,←ew,hit]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ub _) _
 obtain ⟨x,ex⟩:=ua
 have un:=left_ne_zero_of_mul (show u*x≠0 by rw[←ex];exact an)
 have xn:=right_ne_zero_of_mul (show u*x≠0 by rw[←ex];exact an)
 have sf:Squarefree (denominator a):=Polynomial.Separable.squarefree (ueT a an)
 have dv:denominator a∣x*w:=by
  apply (sf.dvd_pow_iff_dvd (by decide:2≠0)).mp
  apply dvd_trans (gridDen78 an)
  rw[ex,mul_pow,mul_comm (x^2)]
  exact mul_dvd_mul dw (dvd_pow_self x (by decide:2≠0))
 have price:=natDegree_le_of_dvd dv (mul_ne_zero xn wn)
 rw[natDegree_mul xn wn] at price
 have m:=congrArg natDegree hit
 have nw:=congrArg natDegree ew
 have ax:=congrArg natDegree ex
 rw[natDegree_pow,natDegree_mul (mul_ne_zero bn ln) en,natDegree_mul bn ln] at m
 rw[natDegree_mul (mul_ne_zero rn ln) wn,natDegree_mul rn ln] at nw
 rw[natDegree_mul un xn] at ax
 omega

private theorem gridLow78 (D:ubN):loc (ugY D)*loc (low D)=Ndom:=by
 have union:ugY D∪low D=Finset.univ:=by
  ext i
  simp only[ugY,low,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  omega
 have dis:Disjoint (ugY D) (low D):=by
  rw[Finset.disjoint_left]
  intro i hi hj
  have hy:=(Finset.mem_filter.mp hi).2
  have ht:=(Finset.mem_filter.mp hj).2
  omega
 rw[show Ndom=loc Finset.univ by unfold Ndom;rfl]
 unfold loc
 rw[←Finset.prod_union dis,union]
private theorem gridStep78 {S:Finset K} {q:ℕ} {f:ubr S q} {z:K}
 (hz:z∈S) (bn:f.b z≠0) (h:f.H=loc (ugY D)) (b:f.H*f.b z=D.gj 1)
 (root:f.roots52.natDegree=D.n3) (hh:f.H.natDegree+(D.n0+D.n1)=2097152)
 {u:K[X]} (ua:u∣D.gj 2) (ub:u∣f.b z) (cop:IsCoprime u Ndom) (simul:u9c D):
 4*cost D+5*(D.n0+D.n1)≤1048577+(denominator (D.gj 2)).natDegree ∨
 2*u.natDegree+(denominator (D.gj 2)).natDegree+12*D.n3+2097168≤9*cost D+8*(D.n0+D.n1):=by
 have da:=(degABC D).1
 have dd:=Twin.unP _ D.ucc
 obtain ⟨_,_,ord79⟩:=simul
 rcases ord79 with simple|⟨E,n,en,nn,ne,cap',_⟩
 ·exact Or.inl simple
 right
 have hl:f.H*loc (low D)=Ndom:=by rw[h,gridLow78]
 have hs:Squarefree (f.H*loc (low D)):=by
  rw[hl,show Ndom=loc Finset.univ by unfold Ndom;rfl]
  exact uAGD _
 have cp:IsCoprime u (f.H*loc (low D)):=by rw[hl];exact cop
 rw[←hl,←b] at ne
 have val:=gridPrice78 D.ucc bn f.hn (udS _) nn en hs (f.rootsHigh64 z hz)
  (f.rootRows52 z hz).2.1 ua ub cp ne
 rw[loc_deg,low_card,root] at val
 have db:=(degABC D).2.1
 rw[←b,natDegree_mul f.hn bn] at db
 unfold wY at db
 clear * - val da db dd cap' hh
 omega
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
def span75 (f:ubr S q):ℕ:=
 min (min (min 399157 ((3506397+f.low51)/9)) ((99146187+7*f.low51)/250))
  (2*f.low51+(297055000000+1146553*f.roots52.natDegree-1230349*f.low51)/924707)

theorem span75lo (f:ubr S q):319383≤f.span75 ∧ f.span75≤399157 ∧ 250*f.span75≤99146187+7*f.low51:=by
 unfold span75
 omega

theorem spanFund79 (f:ubr S q):9*f.span75≤3506397+f.low51:=by
 unfold span75
 omega
theorem span75_price (f:ubr S q):
 924707*f.span75≤297055000000+619065*f.low51+1146553*f.roots52.natDegree:=by
 have hd:=f.hd
 have lo:f.low51≤115347:=by unfold low51;omega
 unfold span75
 omega

theorem span75_cost (f:ubr S q) {D:ubN}
 (low:D.n0+D.n1=f.low51) (root:f.roots52.natDegree=D.n3)
 (span:100*cost D+200*(D.n0+D.n1)≤39915713 ∧
   250*cost D+493*(D.n0+D.n1)≤99146187)
 (price:924707*cost D+2460846*D.n0+1230349*D.n1≤297055000000+1146553*D.n3)
 (fund:4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1048577+(denominator (D.gj 2)).natDegree ∨
       16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤3506397+7*(denominator (D.gj 2)).natDegree):
 cost D+2*(D.n0+D.n1)≤f.span75:=by
 unfold span75
 rw[←low,root]
 have a:=(degABC D).1
 have d:=Twin.unP _ D.ucc
 have low79:D.n0+D.n1≤115347:=by rw[low];unfold low51;have:=f.hd;omega
 rcases fund with h|h <;> omega
namespace LinearJet
variable {f} (j:f.LinearJet)
theorem hdeg2 (r:f.Rich) (z:K) (hz:z∈S) (D:ubN)
  (a₀:f.a z=D.gj 2) (b₀:f.H*f.b z=D.gj 1) (c₀:f.c z=D.gj 0):
  (j.h z).natDegree+3*f.H.natDegree≤ cost D+6056016:=by
 let p:=r.P z
 let v:=j.A*p^4+f.H*j.B z*p^2+j.Pz z
 have fit:r.J z^3∣v:=by
  have jh:=r.jh z hz
  have jp:=r.jy z hz
  let u:=p+f.msg z
  have h:p=f.msg z+u:=by
   unfold u
   rw[add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have dsp:r.J z^3∣j.A*u^4:=dvd_mul_of_dvd_right
   ((pow_dvd_pow _ (by decide:3≤4)).trans (pow_dvd_pow_of_dvd jp _)) _
  have dp:r.J z^3∣f.H*j.B z*u^2:=by
   rw[pow_succ' _ 2]
   exact mul_dvd_mul (dvd_mul_of_dvd_left jh _) (pow_dvd_pow_of_dvd jp 2)
  have m:=dvd_add (dvd_add ((pow_dvd_pow_of_dvd jh 3).trans (j.local_eq z)) dsp) dp
  convert m using 1
  unfold v
  rw[h,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  ring
 have eq:f.a z*p^4+f.H*f.b z*p^2+f.c z=j.h z*v:=by
  rw[j.ea z hz,j.eb z hz,j.ec z hz]
  unfold v B Pz
  ring
 have n:j.h z*v≠0:=by rw[←eq];exact r.fn z hz
 have d:=natDegree_le_of_dvd fit (right_ne_zero_of_mul n)
 rw[natDegree_pow] at d
 obtain ⟨ax,bx,cx⟩:=degABC D
 rw[←a₀] at ax
 rw[←b₀] at bx
 rw[←c₀] at cx
 have b1:=natDegree_mul_le (p:=f.a z) (q:=p^4)
 have b2:=natDegree_mul_le (p:=f.H*f.b z) (q:=p^2)
 rw[natDegree_pow] at b1 b2
 have c:=(natDegree_add_le _ _).trans
  (max_le_max ((natDegree_add_le _ _).trans (max_le_max b1 b2)) cx)
 rw[eq,natDegree_mul (j.hn z hz) (right_ne_zero_of_mul n)] at c
 have:p.natDegree≤1048575:=r.pd z hz
 have:=r.jd z hz
 norm_num[wY] at c ax bx
 omega
namespace Pencil
variable {j} (p:j.Pencil)
theorem uAB4 (A:Finset I):loc A∣Ndom:=by
 rw[show Ndom=loc Finset.univ by unfold Ndom;rfl,←pow_one (loc A)]
 apply umV
 intro i hi
 rw[pow_one]
 exact loc_factor i _ (Finset.mem_univ _)
open uhr
theorem uCCh (s:ubh D) (C₀:K[X])
  (qe:s.Q2.comp (X^2)=(loc (off s)*loc (ueL s))^4*(loc (off s))^4*
   (loc (peaks D)^4*C₀)^2):
  ∃A:Finset I,1476580≤A.card+D.n0+(loc (off s)).natDegree∧loc A∣s.UP*C₀:=by
 let A:=D.Az.filter fun i=>D.k i≠0∧i∉off s
 refine ⟨A,?_,?_⟩
 ·let zeroSet:=Finset.univ.filter fun i=>D.k i=0
  have sub:D.Az⊆A ∪ zeroSet ∪ off s:=by
   intro i hi
   by_cases mem:i∈off s
   ·exact Finset.mem_union_right _ mem
   apply Finset.mem_union_left
   by_cases z:D.k i=0
   ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
   exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,z,mem⟩)
  have size:1476580≤ D.Az.card:=D.hAz_card
  have h1:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have h2:=Finset.card_union_le A zeroSet
  have zd:zeroSet.card=D.n0:=by unfold zeroSet n0;congr 1
  rw[loc_deg,←zd]
  omega
 rw[←pow_one (loc A)]
 apply umV
 intro i hi
 rw[pow_one]
 obtain ⟨ia,kn,out⟩:=Finset.mem_filter.mp hi
 by_cases e:s.isU0 i
 ·exact dvd_mul_of_dvd_left (s.uAt9 i ia e) _
 have k:D.k i=1:=by
  by_contra! h
  exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,
   fun w=>e (Finset.mem_filter.mp w).2⟩)
 have miss (B:Finset I) (n:i∉B):(loc B).eval (BinaryIRSProfile.domain i)≠0:=by
  rw[loc,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro l hl
  rw[eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr fun h=>n ((BinaryIRSProfile.domain.injective h).symm ▸ hl)
 have d:=s.uAWN i e
 simp only[k,one_ne_zero,ite_false,ite_true,pow_one] at d
 have z:(s.Q2.comp (X^2)).eval (BinaryIRSProfile.domain i)=0:=by
  rw[eval_comp,eval_pow,eval_X]
  exact dvd_iff_isRoot.mp d
 have mg:=miss (ueL s) (fun h=>by have:=(Finset.mem_filter.mp h).2;omega)
 have mp:=miss (peaks D) (fun h=>by have:=(Finset.mem_filter.mp h).2;omega)
 apply dvd_mul_of_dvd_right
 rw[dvd_iff_isRoot,IsRoot]
 rw[qe] at z
 simpa [eval_mul,eval_pow,miss _ out,mg,mp] using z
theorem r_split (hard:f.Hard) (z:K) (hz:z∈S)
  (gr:IsCoprime (p.r z) (Ndom*p.q0)):
  ∀u0 a0:K[X],j.h z=a0*u0→IsCoprime u0 (Ndom*p.q0)→
  (u0.natDegree+2*(p.r z).natDegree≤208852 ∧
   u0.natDegree+2*(p.r z).natDegree+1500≤(denominator (f.a z)).natDegree ∧
   924707*u0.natDegree+611284*f.low51+1405722*f.roots52.natDegree≤198326156930)∧3*(p.r z).natDegree+(j.h z).natDegree≤485706∧(j.h z).natDegree≤279065∧
  (∀K0:ℕ,K0+167771≤(f.a z).natDegree→
   K0+(denominator (f.a z)).natDegree=(f.a z).natDegree→
   K0+f.low51≤115347∧2*(j.h z).natDegree+2*(p.r z).natDegree+3*K0≤699142)∧
  2*(j.h z).natDegree+4*(p.r z).natDegree+2*(f.a z).natDegree+f.low51≤1316492∧
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(f.a z).natDegree≤1550267:=by
 intro u0 a0 e0 cop0
 have denLo:=hard.1 z hz
 obtain ⟨_,_,rich,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_⟩:=rt z hz
 have rn:p.r z≠0:=by intro n;apply bn;rw[p.br z hz,n,zero_pow (by decide:2≠0),mul_zero]
 have cn:=(cop0.of_mul_right_right.mul_left (gr.of_mul_right_right.pow_left (m:=2)))
 have cp:=(cop0.of_mul_right_left.mul_left (gr.of_mul_right_left.pow_left (m:=2)))
 have nn:a0*u0≠0:=e0 ▸ j.hn z hz
 have un:=right_ne_zero_of_mul nn
 have sr:=pow_ne_zero 2 rn
 obtain ⟨u,eu⟩:=(uiP _).mp (ukK (D.gj 2*D.gj 0))
 obtain ⟨v,ev⟩:=(uiP _).mp (ukK (D.gj 2*D.gj 1))
 obtain ⟨w,ew⟩:=(uiP _).mp (ukK (D.gj 1*D.gj 0))
 obtain ⟨C0,nc,ic,deg⟩:=uBOI s u v w eu.symm ev.symm ew.symm
 obtain ⟨t⟩:=umv s
 have eq:discr (f.a z) (f.H*f.b z) (f.c z)=(u^2+v*w)^2:=by
  rw[discr,a,b,c,eu,ev,ew,add_pow_char _ _ 2,mul_pow]
 let m:=loc (ueL s)^2*loc (off s)^4*C0
 have dm:(j.h z*p.r z^2)^2∣delta s*m:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[←pow_mul,show delta s*m=u^2+v*w by unfold m;rw[ic];ring,←eq]
  exact p.deal_z z hz
 have pl:=p.plane_z z hz s a b
 rw[e0,mul_assoc a0] at dm pl
 have uprod:u0*p.r z^2∣s.UP*m:=k_cover (left_ne_zero_of_mul nn) (mul_ne_zero un sr) dm pl cn
 have cg:=cp.of_isCoprime_of_dvd_right (uAB4 (ueL s))
 have co:=cp.of_isCoprime_of_dvd_right (uAB4 (off s))
 have hit:u0*p.r z^2∣s.UP*C0:=by
  apply (cg.pow_right.mul_right co.pow_right).dvd_of_dvd_mul_left
   (y:=loc (ueL s)^2*loc (off s)^4)
  convert uprod using 1
  unfold m
  ring
 have qe:s.Q2.comp (X^2)=(loc (off s)*loc (ueL s))^4*(loc (off s))^4*C0^2:=by
  obtain ⟨ab,ac,bc⟩:=uuj s
  have hh:(u^2+v*w)^2=(delta s)^2*s.Q2.comp (X^2):=by
   rw[add_pow_char _ _ 2,mul_pow,←eu,←ev,←ew,ab,ac,bc]
   unfold delta ubh.Q2
   rw[add_comp,mul_comp,pow_comp]
   ring
  apply mul_left_cancel₀ (pow_ne_zero 2 (uiH s))
  rw[←hh,ic]
  ring
 have pk:loc (peaks D)^8∣C0^2:=by
  have e:=peaks_Q s
  rw[qe] at e
  exact (mul_dvd_mul_iff_left (mul_ne_zero
   (pow_ne_zero _ (mul_ne_zero (udS _) (udS _)))
   (pow_ne_zero _ (udS _)))).mp e
 have pk4:loc (peaks D)^4∣C0:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[←pow_mul]
  exact pk
 obtain ⟨C',e⟩:=pk4
 have cn':C'≠0:=right_ne_zero_of_mul (show loc (peaks D)^4*C'≠0 by rw[←e];exact nc)
 rw[e] at qe deg hit
 obtain ⟨A,load,fa⟩:=uCCh s C' qe
 have ca:=cp.of_isCoprime_of_dvd_right (uAB4 A)
 have cp3:=cp.of_isCoprime_of_dvd_right (uAB4 (peaks D))
 have kept:u0*p.r z^2∣s.UP*C':=by
  rw[mul_left_comm] at hit
  exact cp3.pow_right.dvd_of_dvd_mul_left hit
 have d:=natDegree_le_of_dvd (ca.mul_dvd kept fa) (mul_ne_zero s.UP_ne_zero cn')
 rw[natDegree_mul (mul_ne_zero un sr) (udS _),natDegree_mul un sr,natDegree_pow,
  loc_deg,natDegree_mul s.UP_ne_zero cn'] at d
 have tc:=t.ld
 rw[←natDegree_mul (udS _) t.ln,←t.lu] at tc
 rw[natDegree_mul (pow_ne_zero _ (udS _)) cn',natDegree_pow,loc_deg,
  show (peaks D).card=D.n3 by unfold peaks n3;congr 1,loc_deg (low D),low_card] at deg
 have hj:=j.hdeg2 rich z hz D a b c
 unfold wY at tc
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,uk0]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 obtain ⟨overall,⟨strong,strong₂⟩,fund,short,gap,simul,root,extra⟩:=cap
 have bonus79:=simul.1
 rw[←a] at fund gap bonus79
 have paid:u0.natDegree+2*(p.r z).natDegree+4*D.n3+428010≤2*cost D+2*(D.n0+D.n1)+D.n0:=by omega
 have dc:=(degABC D).1
 rw[←a] at dc
 have dcap:=Twin.unP _ D.ucc
 rw[←a] at dcap
 have dcDen: (denominator (f.a z)).natDegree≤cost D:=by omega
 unfold low51
 clear * - lowd paid dc strong strong₂ short hh hj overall fund gap extra denLo dcDen root bonus79
 have hsub:2097152-f.H.natDegree=D.n0+D.n1:=by omega
 refine ⟨⟨by linarith,by linarith only [paid,gap,bonus79,Nat.zero_le D.n0,Nat.zero_le D.n1,Nat.zero_le D.n3],by linarith⟩,by linarith,by linarith,?_,by rw[hsub];linarith,by linarith⟩
 intro k ka kd
 rcases fund.2 with step|step <;> constructor <;> linarith
end Pencil
end LinearJet
end
end ubr
end
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
section
structure Good (z:K):Prop where
 mem:z∈S
 cop:IsCoprime (p.r z) f.H
 rn:p.r z≠0
 rem60:∀u0 a0:K[X],j.h z=a0*u0→IsCoprime u0 (Ndom*p.q0)→
   u0.natDegree+2*(p.r z).natDegree≤208852
 rg:2*(p.r z).natDegree≤208852
 hr:3*(p.r z).natDegree+(j.h z).natDegree≤485706
 hw:(j.h z).natDegree≤279065
 usJ:(j.h z).natDegree+f.H.natDegree≤2260870
 fund53:∀K0:ℕ,K0+167771≤(f.a z).natDegree→
   K0+(denominator (f.a z)).natDegree=(f.a z).natDegree→
   K0+f.low51≤115347∧2*(j.h z).natDegree+2*(p.r z).natDegree+3*K0≤699142
 bg53:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   1136119+(denominator (f.a z)).natDegree
 -- The same disjunction controls the second column after dividing out H.
 bg72:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   1048577+(denominator (f.a z)).natDegree ∨
  16*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   3506397+7*(denominator (f.a z)).natDegree
 pay51:2*(j.h z).natDegree+4*(p.r z).natDegree+2*(f.a z).natDegree+f.low51≤1316492∧
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(f.a z).natDegree≤1550267
 aa51:(f.a z).natDegree+f.low51≤377998
 cc51:(f.c z).natDegree+f.low51≤4572298
 bg2:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3679801≤2*f.H.natDegree
 pp:2*(f.a z).natDegree+5534397≤3*f.H.natDegree
 bg:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree≤377998
 py:j.P.natDegree+(j.h z).natDegree+f.low51≤(2097148+f.span75)
 pw:j.P.natDegree+(j.h z).natDegree≤2475146
 aa71:4*((f.a z).natDegree+f.low51)+f.low51≤1048577+(denominator (f.a z)).natDegree ∨
  16*((f.a z).natDegree+f.low51)+f.low51≤3506397+7*(denominator (f.a z)).natDegree
 cc70:∀y∈S,(f.c y).natDegree+2*f.low51+(Twin.core47 (f.a z)).natDegree≤4620724
 bg75:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree≤115347+(denominator (f.a z)).natDegree
 cc75:∀y∈S,(f.c y).natDegree+f.low51≤4309647+(denominator (f.a z)).natDegree
 remDen:∀u0 a0:K[X],j.h z=a0*u0→IsCoprime u0 (Ndom*p.q0)→
   u0.natDegree+2*(p.r z).natDegree+1500≤(denominator (f.a z)).natDegree
 rem77:∀u0 a0:K[X],j.h z=a0*u0→IsCoprime u0 (Ndom*p.q0)→
  924707*u0.natDegree+611284*f.low51+1405722*f.roots52.natDegree≤198326156930
 spanB:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+f.low51≤f.span75
theorem gd:p.g.natDegree≤377998:=by
 by_cases n:j.B₀=0
 ·have u:p.r₀=0:=sq_eq_zero_iff.mp
     ((mul_eq_zero.mp (p.e0.symm.trans n)).resolve_left p.gn)
  have v:j.B₁≠0:=by
   intro h
   have m:=sq_eq_zero_iff.mp ((mul_eq_zero.mp (p.e1.symm.trans h)).resolve_left p.gn)
   have:=p.cop
   rw[u,m] at this
   exact this.isUnit_of_dvd (dvd_zero _)|>.ne_zero rfl
  exact (natDegree_le_of_dvd ⟨_,p.e1⟩ v).trans j.b1d
 exact (natDegree_le_of_dvd ⟨_,p.e0⟩ n).trans j.b0d
theorem qn:p.q0≠0:=by
 intro e
 obtain ⟨T,te⟩:=(uiP _).mp e
 have d:f.H∣T^2:=by rw[←te];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
 have div:f.H∣j.A*p.g:=by
  apply (mul_dvd_mul_iff_left f.hn).mp
  rw[show f.H*(j.A*p.g)=j.A*f.H*p.g by ring,te,←sq]
  exact pow_dvd_pow_of_dvd ((f.hs.dvd_pow_iff_dvd (by decide:2≠0)).mp d) 2
 have cap:=(natDegree_le_of_dvd div (mul_ne_zero j.an p.gn)).trans
  (natDegree_mul_le.trans (Nat.add_le_add j.ad p.gd))
 have:=f.hd
 omega
theorem pair_r (hq:q=1∨q=2) {y z:K} (h:y≠z):IsCoprime (p.r y) (p.r z):=by
 have unit:=uoh hq h
 have en:IsUnit (x q y-x q z):=by
  have e:(x q y-x q z)^2=zc47 q y-zc47 q z:=by
   rw[sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
   rfl
  rw[←e,sq] at unit
  exact isUnit_of_mul_isUnit_left unit
 exact udK.uAcl p.cop en
theorem clean (hq:q=1∨q=2) (T:Finset K) (u:K[X]) (un:u≠0):
  ∃ U⊆T,T.card≤ U.card+u.natDegree∧∀ z∈U,IsCoprime (p.r z) u:=by
 have good {z y:K} (h:z≠y) {X₀:K[X]} (_d:X₀∣u)
   (z0:X₀∣p.r z) (y0:X₀∣p.r y):=(p.pair_r hq h).isUnit_of_dvd' z0 y0
 obtain ⟨U,sub,sz,e⟩:=udK.uAwL un p.r T good
 exact ⟨U,sub,sz,fun z hz=> (e z hz).symm⟩
theorem p_count (hard:f.Hard) (hq:q=1∨q=2):
  (S.filter fun z=> (min 2475146 ((2097148+f.span75)-f.low51))< j.P.natDegree+(j.h z).natDegree).card≤3:=by
 let T:=S.filter fun z=> (min 2475146 ((2097148+f.span75)-f.low51))< j.P.natDegree+(j.h z).natDegree
 by_contra! h
 change 3< T.card at h
 obtain ⟨z,hz,maxh⟩:=Finset.exists_min_image T (fun x=> (j.h x).natDegree)
  (Finset.card_pos.mp (by omega:0< T.card))
 have n:j.P≠0:=by
  intro e
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hz
  rw[e,natDegree_zero] at v
  have w:=f.ad z u
  rw[j.ea _ u,natDegree_mul (j.hn z u) j.an] at w
  have:=f.hd
  have:=f.span75lo
  unfold low51 at v
  omega
 have cap (y:K) (hy:y∈T):
   (ugz (zc47 q y) j.C₀ (f.H*j.P) j.C₁ 0).natDegree≤ f.H.natDegree+(min 2475146 ((2097148+f.span75)-f.low51))-(j.h z).natDegree:=by
  have u:=(Finset.mem_filter.mp hy).1
  obtain ⟨_,_,rich,rt⟩:=hard
  obtain ⟨_,D,s,_,_,cy,h,cap,_,_⟩:=rt y u
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,uk0]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  have c:=(degABC D).2.2
  rw[←cy] at c
  norm_num[wY] at c
  have:=cap.1
  have capS:=f.span75_cost (D:=D) (by unfold low51;omega)
    cap.2.2.2.2.2.2.1 cap.2.1 cap.2.2.2.2.2.2.2 cap.2.2.1.2
  unfold low51 at capS ⊢
  have eq:ugz (zc47 q y) j.C₀ (f.H*j.P) j.C₁ 0=j.Pz y:=by unfold ugz Pz;ring
  rw[eq]
  by_cases v:j.Pz y=0
  ·simp[v]
  rw[show f.c y=j.h y*j.Pz y from j.ec y u,natDegree_mul (j.hn y u) v] at c
  have:=maxh y hy
  omega
 have d:=(uwj hq (by omega:4≤ T.card) cap).2.1
 rw[natDegree_mul f.hn n] at d
 have:=f.hd
 have:=(Finset.mem_filter.mp hz).2
 omega
end
section
theorem good_many (hard:f.Hard) (hq:q=1∨q=2) (hs:70000000≤ S.card):
  ∃ U:Finset K,S.card≤ U.card+10000000∧∀z∈U,p.Good z:=by
 obtain ⟨U,sub,sz,gr⟩:=p.clean hq S _ (mul_ne_zero ndomN p.qn)
 let B:=S.filter fun z=> (min 2475146 ((2097148+f.span75)-f.low51))< j.P.natDegree+(j.h z).natDegree
 refine ⟨U \ B,?_,?_⟩
 ·have bc:B.card≤3:=p_count (j:=j) hard hq
  have gh:U.card≤(U \ B).card+B.card:=Finset.card_le_card_sdiff_add_card
  have qd:p.q0.natDegree≤_:=((natDegree_derivative_le (j.A*f.H*p.g)).trans (Nat.sub_le _ _)).trans
   (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add j.ad f.hu)) p.gd))
  have cap:=(natDegree_mul_le (p:=Ndom) (q:=p.q0)).trans (Nat.add_le_add udu.le qd)
  omega
 intro z hz
 obtain ⟨u,v⟩:=Finset.mem_sdiff.mp hz
 have t:=sub u
 have all:=p.r_split hard z t (gr z u)
 obtain ⟨⟨rg,_⟩,hr,hw,fund,pay⟩:=all 1 (j.h z) (mul_one _).symm isCoprime_one_left
 rw[natDegree_one,zero_add] at rg
 obtain ⟨_,_,rich,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_,_,_,_,other71⟩:=rt z t
 have cp:IsCoprime (p.r z) f.H:=(gr z u).of_mul_right_left.of_isCoprime_of_dvd_right ⟨rich.l,rich.hl.symm⟩
 have rn:p.r z≠0:=by intro n;apply bn;rw[p.br z t,n,zero_pow (by decide:2≠0),mul_zero]
 have bd:=f.bd z t
 rw[p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
  natDegree_mul (j.hn z t) p.gn,natDegree_pow] at bd
 have pp:2*(f.a z).natDegree+5534397≤3*f.H.natDegree:=by
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,uk0]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  rw[a]
  have:=cap.2.1
  have:=cap.1
  have:=cap.2.2.1.1
  have aD:=(degABC D).1
  have dD:=Twin.unP _ D.ucc
  omega
 have bg2:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3679801≤2*f.H.natDegree:=by
  have:=f.hd
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,uk0]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  have d:=(degABC D).2.1
  rw[←b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have:=cap.2.1
  omega
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,uk0]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 have a51:=(degABC D).1
 have c51:=(degABC D).2.2
 rw[←a] at a51
 rw[←c] at c51
 unfold wY at c51
 have b51:=cap.1
 have usJ:(j.h z).natDegree+f.H.natDegree≤2260870:=by
  have hj:=j.hdeg2 rich z t D a b c
  have:=cap.2.1
  have:=cap.1
  omega
 have bg53:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   1136119+(denominator (f.a z)).natDegree:=by
  have d:=(degABC D).2.1
  rw[←b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have cc:=cap.2.2.1.1
  rw[←a] at cc
  unfold low51
  omega
 have bg72:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   1048577+(denominator (f.a z)).natDegree ∨
  16*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   3506397+7*(denominator (f.a z)).natDegree:=by
  have d:=(degABC D).2.1
  rw[←b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have cc:=cap.2.2.1.2
  rw[←a] at cc
  unfold low51
  clear * - hh d cc
  omega
 have gap75:=cap.2.2.2.2.1
 rw[←a] at gap75
 have bg75: (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree≤115347+(denominator (f.a z)).natDegree:=by
  have d:=(degABC D).2.1
  rw[←b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  clear * - hh d gap75
  omega
 have cc75:∀y∈S,(f.c y).natDegree+f.low51≤4309647+(denominator (f.a z)).natDegree:=by
  intro y hy
  have:=other71 y hy
  unfold low51
  omega
 have lim:j.P.natDegree+(j.h z).natDegree≤min 2475146 ((2097148+f.span75)-f.low51):=by
  by_contra! h
  apply v
  exact Finset.mem_filter.mpr ⟨t,lt_of_not_ge (by omega)⟩
 have spanB:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+f.low51≤f.span75:=by
  have d:=(degABC D).2.1
  rw[←b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have span:=f.span75_cost (D:=D) (by unfold low51;omega)
   cap.2.2.2.2.2.2.1 cap.2.1 cap.2.2.2.2.2.2.2 cap.2.2.1.2
  unfold low51 at span ⊢
  omega
 have:=f.hd
 have:=f.span75lo
 unfold low51 at lim
 refine ⟨t,cp,rn,fun _ _ a b=>(all _ _ a b).1.1,rg,hr,hw,usJ,fund,bg53,bg72,pay,by unfold low51;omega,by unfold low51;omega,bg2,pp,bd,by unfold low51;omega,by omega,?_,?_,bg75,cc75,fun _ _ a b=>(all _ _ a b).1.2.1,fun _ _ a b=>(all _ _ a b).1.2.2,spanB⟩
 ·have capA:=cap.2.2.1.2
  rw[←a] at capA
  unfold low51
  omega
 intro y hy
 have uAcn:=other71 y hy
 -- Both alternatives in the fundamental cost estimate improve the
 -- constant column when the core of the leading column is large.
 have fee:=cap.2.2.1.2
 have gap:=cap.2.2.2.2
 rw[←a] at fee gap
 have eq:=Twin.unP _ (f.an z t)
 unfold low51
 clear * - fee gap eq uAcn a51 hh
 rcases fee with u|u <;> omega
def xh (z:K):=j.h z*p.r z
def d (z y:K):=(p.xh z*p.xh y).derivative
def wt (z y:K):=(p.r z)^2*(p.r y)^2*p.d z y
theorem dd (z y:K):(p.d z y).natDegree≤(j.h z).natDegree+(p.r z).natDegree+
  ((j.h y).natDegree+(p.r y).natDegree):=
 ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans
  (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
theorem xhd {z:K} (hz:p.Good z):(p.xh z).natDegree≤328532:=by
 have:=hz.bg
 have:=hz.hw
 have:=hz.rg
 have:=hz.hr
 apply natDegree_mul_le.trans
 omega
theorem Ld {z:K} (hz:p.Good z):p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree≤1426572:=by
 have d:=(natDegree_mul_le (p:=p.g) (q:=j.P))
 rw[p.lp,natDegree_pow] at d
 have:=hz.pw
 have:=hz.bg
 omega
theorem Ld51 {z:K} (hz:p.Good z):
 p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree+649421≤f.H.natDegree:=by
 have d:=(natDegree_mul_le (p:=p.g) (q:=j.P))
 rw[p.lp,natDegree_pow] at d
 have a:=hz.py
 have b:=hz.spanB
 have span:=f.span75lo.2.1
 have h:=f.hu
 unfold low51 at a b
 omega
end
end Pencil
end LinearJet
end
end ubr
end
section
set_option maxHeartbeats 1950000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
theorem u7Z (hard:f.Hard) {z:K} (hz:p.Good z):
 (f.a z).natDegree+2*f.low51≤399157 ∧
 (f.c z).natDegree+2*f.low51≤4593457 ∧
 (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+f.low51≤f.span75:=by
 obtain ⟨_,_,_,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,_⟩:=rt z hz.mem
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,uk0]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 obtain ⟨a1,b1,c1⟩:=degABC D
 rw[←a] at a1
 rw[←c] at c1
 rw[←b,natDegree_mul f.hn bn,p.br z hz.mem,natDegree_mul (mul_ne_zero (j.hn z hz.mem) p.gn) (pow_ne_zero _ hz.rn),
  natDegree_mul (j.hn z hz.mem) p.gn,natDegree_pow] at b1
 have:=cap.2.1
 have:=cap.1
 unfold wY at b1 c1
 have capS:=f.span75_cost (D:=D) (by unfold low51;omega)
   cap.2.2.2.2.2.2.1 cap.2.1 cap.2.2.2.2.2.2.2 cap.2.2.1.2
 unfold low51 at capS ⊢
 omega
theorem ld60 (hard:f.Hard) {z:K} (hz:p.Good z):
 p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree+f.low51≤(1048574+f.span75):=by
 have d:=natDegree_mul_le (p:=p.g) (q:=j.P)
 rw[p.lp,natDegree_pow] at d
 have:=hz.py
 have:=(p.u7Z hard hz).2.2
 omega
theorem net72 (hard:f.Hard) {z:K} (hz:p.Good z) (B u:K[X])
 (eu:j.h z=B*u) (cop:IsCoprime u (Ndom*p.q0)):
  3*(j.h z).natDegree≤372497+3*f.low51+B.natDegree∧
  100*u.natDegree≤8309804+72*f.low51 ∧
  (f.a z).natDegree+3*u.natDegree+4*f.span75≤2097100+f.low51+f.roots52.natDegree ∧
  (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3*u.natDegree+4*f.span75≤2097098+2*f.low51+f.roots52.natDegree ∧
  (f.c z).natDegree+3*u.natDegree+4*f.span75≤6291400+f.low51+f.roots52.natDegree:=by
 obtain ⟨_,_,rich,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_,_,_,forced,_⟩:=rt z hz.mem
 have nn:B*u≠0:=eu ▸ j.hn z hz.mem
 have eqh:=congrArg natDegree eu
 rw[natDegree_mul (left_ne_zero_of_mul nn) (right_ne_zero_of_mul nn)] at eqh
 have du:u∣D.f1.eval D.P:=by
  rw[fp_eq,←a,←b,←c,j.ea z hz.mem,j.eb z hz.mem,j.ec z hz.mem,eu]
  refine ⟨B*(j.A*D.P^4+f.H*(j.B₀+zc47 q z*j.B₁)*D.P^2+
    (j.C₀+zc47 q z*f.H*j.P+zc47 q z^2*j.C₁)),by ring⟩
 obtain ⟨R,er⟩:=du
 have nr:u*R≠0:=by rw[←er];exact D.u0K
 have val (i:I) (hi:i∈D.Az):(X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣R:=by
  have g:=D.uABc i hi
  rw[er] at g
  have co:IsCoprime (X-C (BinaryIRSProfile.domain i)) u:=
   cop.of_mul_right_left.symm.of_isCoprime_of_dvd_left
    (show X-C (BinaryIRSProfile.domain i)∣Ndom by rw[show Ndom=loc Finset.univ by unfold Ndom;rfl];exact loc_factor i _ (Finset.mem_univ _))
  exact co.pow_left.dvd_of_dvd_mul_left g
 have ld:=utE D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
   R (right_ne_zero_of_mul nr) _ val
 have sa:D.a1+3*D.a2+5*D.a3≤R.natDegree:=by
  have e:D.a1+3*D.a2+5*D.a3 =
    ∑ i∈D.Az,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 3 else 0)+(if 3≤D.k i then 5 else 0)):=by
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
   simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
   unfold a1 a2 a3;ring
  rw[e];apply le_trans _ ld;apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 have charge:u.natDegree+235440+2*D.n3≤cost D+3*D.n0+2*D.n1:=by
  have top:=D.uAGb
  rw[er,natDegree_mul (left_ne_zero_of_mul nr) (right_ne_zero_of_mul nr)] at top
  have sz:1476580≤D.Az.card:=D.hAz_card
  have cnt:=D.u9z
  have lim:=D.a_le_n
  clear * - sa top sz cnt lim forced
  unfold cost wY at *
  omega
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,uk0]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 have hj:=j.hdeg2 rich z hz.mem D a b c
 have paid:u.natDegree+2*(p.r z).natDegree≤208852:=hz.rem60 _ _ eu cop
 obtain ⟨overall,⟨strong,strong₂⟩,fund,short,gap,simul,root,extra⟩:=cap
 have l:f.low51=D.n0+D.n1:=by unfold low51;omega
 rw[l]
 have capS:=f.span75lo.2.1
 have cash:=hz.rem77 _ _ eu cop
 have capV:=f.span75_price
 rw[l,root] at capV cash
 have joint:cost D+3*u.natDegree+4*f.span75≤2097100+(D.n0+D.n1)+D.n3:=by
  have ua:u∣D.gj 2:=by
   rw[←a,j.ea z hz.mem,eu]
   exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ub:u∣f.b z:=by
   rw[j.eb z hz.mem,eu]
   exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have step78:=gridStep78 (f:=f) hz.mem bn h b root hh ua ub cop.of_mul_right_left simul
  have bonus79:=simul.1
  have sf79:=f.spanFund79
  rw[l] at sf79
  have w79:(denominator (D.gj 2)).natDegree≤cost D:=by
   have a79:=(degABC D).1
   have d79:=Twin.unP _ D.ucc
   clear * - a79 d79
   omega
  rcases step78 with step|step
  ·linarith only[charge,cash,capV,short,w79,step,Nat.zero_le D.n1]
  ·linarith only[charge,capV,sf79,bonus79,w79,step,Nat.zero_le D.n0]
 obtain ⟨a1,b1,c1⟩:=degABC D
 rw[←a] at a1
 rw[←c] at c1
 rw[←b,natDegree_mul f.hn bn,p.br z hz.mem,natDegree_mul (mul_ne_zero (j.hn z hz.mem) p.gn) (pow_ne_zero _ hz.rn),
  natDegree_mul (j.hn z hz.mem) p.gn,natDegree_pow] at b1
 unfold wY at b1 c1
 clear * - hh hj eqh charge strong short overall lowd a1 b1 c1 joint extra root cash
 refine ⟨by linarith,by linarith,by omega,by omega,by omega⟩

theorem net65 (hard:f.Hard) {z:K} (hz:p.Good z) (B u:K[X])
 (eu:j.h z=B*u) (cop:IsCoprime u (Ndom*p.q0)):
  3*(j.h z).natDegree≤372497+3*f.low51+B.natDegree∧
  100*u.natDegree≤8309804+72*f.low51:=by
 have q:=p.net72 hard hz B u eu cop
 exact ⟨q.1,q.2.1⟩
/-- Recover the common factor even at roots of the squarefree grid.
The two contact polynomials have an extra copy of the overlap there. -/
private theorem uDHl {H B N T J:K[X]} (hs:Squarefree H) (nb:B≠0)
 (bt:B^2∣T) (bn:∀D:K[X],D∣H → D∣B → B*D^2∣H*N)
 (m:K[X]) (hit:N^2+T^2*m^2=H^2*J):B^2∣J:=by
 letI:NormalizedGCDMonoid K[X]:=Classical.choice inferInstance
 let D:=GCDMonoid.gcd H B
 let A:=H/D
 let C₀:=B/D
 have dh:D∣H:=GCDMonoid.gcd_dvd_left _ _
 have db:D∣B:=GCDMonoid.gcd_dvd_right _ _
 have dn:D≠0:=ne_zero_of_dvd_ne_zero nb db
 have eh:H=D*A:=(EuclideanDomain.mul_div_cancel' dn dh).symm
 have eb:B=D*C₀:=(EuclideanDomain.mul_div_cancel' dn db).symm
 have cp:IsCoprime A C₀:=isCoprime_div_gcd_div_gcd nb
 have sd:Squarefree (D*A):=eh ▸ hs
 have ad:IsCoprime A D:=(squarefree_mul_iff.mp sd).1.symm.isCoprime
 have ab:IsCoprime A B:=by rw[eb]; exact ad.mul_right cp
 have vn:B*D∣N:=by
  have v:=bn D dh db
  rw[eh,show B*D^2=D*(B*D) by ring,mul_assoc D A N] at v
  exact (ab.mul_right ad).symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left dn).mp v)
 have vt:B*D∣T:=(show B*D∣B^2 by rw[sq];exact mul_dvd_mul_left _ db).trans bt
 have q:(B*D)^2∣H^2*J:=by
  rw[←hit]
  exact dvd_add (pow_dvd_pow_of_dvd vn _) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd vt _) _)
 rw[eh,mul_comm B D,mul_pow,mul_pow,mul_assoc (D^2) (A^2) J] at q
 have qa:B^2∣A^2*J:=(mul_dvd_mul_iff_left (pow_ne_zero 2 dn)).mp q
 exact ab.symm.pow_left.pow_right.dvd_of_dvd_mul_left qa

/-- The entire residual polynomial retains four powers of the common factor. -/
/- Retain one factor of the high-contact polynomial. The factor of the
common denominator outside the grid is coprime to it. -/
private theorem root_gain77 (hard:f.Hard) {z:K} (hz:p.Good z)
 {B u T J m:K[X]} (eu:j.h z=B*u) (cop:IsCoprime u (Ndom*p.q0))
 (bt:B^2∣T) (bj:B^2∣J)
 (me:j.A*(f.msg z)^4+f.H*j.B z*(f.msg z)^2+j.Pz z=f.H^3*m):
 B^4*f.roots52∣T^4*m+j.A*f.H*J^2+j.B z*T^2*J:=by
 have r:=f.rootsHigh64 z hz.mem
 obtain ⟨_,_,rich,_⟩:=hard
 have co:IsCoprime f.roots52 u:=by
  apply cop.of_mul_right_left.symm.of_isCoprime_of_dvd_left
  rw[←rich.hl]
  exact dvd_mul_of_dvd_left r _
 have pull (P:K[X]) (hp:f.roots52∣j.h z*P): f.roots52∣B*P:=by
  rw[eu,mul_comm B u,mul_assoc] at hp
  exact co.dvd_of_dvd_mul_left hp
 have rb:f.roots52∣B*j.B z:=by
  apply pull
  rw[←show f.b z=j.h z*j.B z from j.eb z hz.mem]
  exact (dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans (f.rootRows52 z hz.mem).2.1
 have rm:f.roots52∣B*m:=by
  apply pull
  have h:=f.fit67 z hz.mem
  change f.H^3*f.roots52^2∣f.c z+f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2 at h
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
 ·apply dvd_trans (mul_dvd_mul_left (B^4) rm)
  exact ⟨B^3*t^4,by rw[et]; ring⟩
 ·apply dvd_trans (mul_dvd_mul_left (B^4) r)
  exact ⟨j.A*l^2,by rw[el]; ring⟩
 ·apply dvd_trans (mul_dvd_mul_left (B^4) rb)
  exact ⟨B*t^2*l,by rw[et,el]; ring⟩

theorem uDLz (hard:f.Hard) {z:K} (hz:p.Good z) (N T:K[X]) (tn:T≠0)
 (nd:N.natDegree+f.low51≤(1048580+f.span75)+(j.h z).natDegree)
 (td:T.natDegree+f.low51≤f.span75+(j.h z).natDegree)
 (B u:K[X]) (eu:j.h z=B*u) (cop:IsCoprime u (Ndom*p.q0))
 (bt:B^2∣T) (bn:∀D:K[X],D∣f.H → D∣B → B*D^2∣f.H*N) (hit:f.H^2∣N^2+T^2*(f.msg z)^2):False:=by
 obtain ⟨J,e⟩:=hit
 have E:N^2=T^2*(f.msg z)^2+f.H^2*J:=by
  rw[←e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 have F:N^4=T^4*(f.msg z)^4+f.H^4*J^2:=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul N,E,add_pow_char _ _ 2];ring
 obtain ⟨m,me⟩:=j.local_eq z
 let W:=j.A*N^4+f.H*j.B z*T^2*N^2+j.Pz z*T^4
 let R:=T^4*m+j.A*f.H*J^2+j.B z*T^2*J
 have dvd:W=f.H^3*R:=by
  unfold W R
  rw[F,E]
  linear_combination T^4*me
 have nb:B≠0:=left_ne_zero_of_mul (eu ▸ j.hn z hz.mem:B*u≠0)
 have bj:B^2∣J:=uDHl f.hs nb bt bn (f.msg z) e
 have br:B^4*f.roots52∣R:=p.root_gain77 hard hz eu cop bt bj me
 have n:W≠0:=by
  intro w
  apply f.noRoot z hz.mem N T tn
  rw[j.ea z hz.mem,show f.b z=j.h z*j.B z from j.eb z hz.mem,show f.c z=j.h z*j.Pz z from j.ec z hz.mem]
  unfold W at w
  linear_combination j.h z*w
 have d:f.H^3*(B^4*f.roots52)∣W:=by rw[dvd];exact mul_dvd_mul_left _ br
 have top:=natDegree_le_of_dvd d n
 have nv:=ne_zero_of_dvd_ne_zero f.hn (f.rootsHigh64 z hz.mem)
 rw[natDegree_mul (pow_ne_zero _ f.hn) (mul_ne_zero (pow_ne_zero _ nb) nv),
   natDegree_mul (pow_ne_zero _ nb) nv,natDegree_pow,natDegree_pow] at top
 obtain ⟨_,_,jointA,jointB,jointC⟩:=p.net72 hard hz B u eu cop
 have eu':(j.h z).natDegree=B.natDegree+u.natDegree:=by
  have ne:B*u≠0:=eu ▸ j.hn z hz.mem
  rw[eu,natDegree_mul nb (right_ne_zero_of_mul ne)]
 have hd:=f.hd
 have hu:=f.hu
 have lo:f.H.natDegree+f.low51=2097152:=by unfold low51;omega
 rw[j.ea z hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at jointA
 have a:2*(j.A*N^4).natDegree<6*f.H.natDegree+8*B.natDegree+2*f.roots52.natDegree:=by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 natDegree_mul_le)
  rw[natDegree_pow]
  omega
 have b:2*(f.H*j.B z*T^2*N^2).natDegree<6*f.H.natDegree+8*B.natDegree+2*f.roots52.natDegree:=by
  have d:=natDegree_mul_le (p:=f.H*j.B z*T^2) (q:=N^2)
  have h:=natDegree_mul_le (p:=f.H*j.B z) (q:=T^2)
  have e:=natDegree_mul_le (p:=f.H) (q:=j.B z)
  have b0:=(natDegree_mul_le (p:=p.g) (q:=p.r z^2))
  rw[natDegree_pow] at b0
  rw[←p.r2] at b0
  rw[natDegree_pow] at d h
  omega
 have c:2*(j.Pz z*T^4).natDegree<6*f.H.natDegree+8*B.natDegree+2*f.roots52.natDegree:=by
  by_cases v:j.Pz z=0
  ·simp only[v,zero_mul,natDegree_zero];omega
  rw[show f.c z=j.h z*j.Pz z from j.ec z hz.mem,natDegree_mul (j.hn z hz.mem) v] at jointC
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 natDegree_mul_le)
  rw[natDegree_pow]
  omega
 have d1:=natDegree_add_le (j.A*N^4) (f.H*j.B z*T^2*N^2)
 have d2:=natDegree_add_le (j.A*N^4+f.H*j.B z*T^2*N^2) (j.Pz z*T^4)
 unfold W at top
 omega
end Pencil
end LinearJet
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitLinPiece60
