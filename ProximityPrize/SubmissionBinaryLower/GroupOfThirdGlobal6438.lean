import ProximityPrize.SubmissionBinaryLower.OuterSpots72
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.TDich60
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl lY Fl ubQ
section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 900000
attribute [local irreducible] jF
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "ext" => extend (algebraMap K L)
noncomputable def urW (D:kA):Finset BinaryIRSProfile.Index:=
 Finset.univ.filter fun i=>D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 /\
  ((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 3=0 \/
   (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 5=0)
noncomputable def uo7 (D:kA):Finset BinaryIRSProfile.Index:=
 Finset.univ.filter fun i=>D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 /\
  ((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 3=0\/(D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 5=0) /\
  (taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i)))).coeff 4=0
noncomputable def u2S (D:kA):Finset BinaryIRSProfile.Index:=
 Finset.univ.filter fun i=>D.k i=1/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0 /\
  (D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).natDegree<4 /\
  (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 5=0
def Oy(i v r w g:ℤ):ℤ:=
 if g=0 then 0 else max 0 (2*r-w+2*i-4*v)
noncomputable def upo {D:kA}{s:pX D}{p q:K[X]}{R T:E}
  (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)(x:L):ℤ:=
 Oy (Fb D x) (PA D x)
   (2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B)))
   (ord x (ext (ji (A.tA B)))-ord x (ext R))
   (ord x (ext (ji (A.tA B))))
noncomputable def uqW {D:kA}{s:pX D}{p q:K[X]}{R T:E}
  (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):ℤ:=
 ∑ x∈HQ (ext (ji (A.tA B))),upo A B x
lemma cMj{D:kA}{s:pX D}{p q:K[X]}{R T:E}
  (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (S:Finset L)(c:HQ (ext (ji (A.tA B)))⊆S):
  (∑ x∈S,upo A B x)=uqW A B:=by
 symm
 apply Finset.sum_subset c
 intro x _ b
 let g:=ext (ji (A.tA B))
 have e:=Fh g (insert x (HQ g)) (Finset.subset_insert _ _)
 rw[Finset.sum_insert b,Fh g _ (Finset.Subset.refl _)] at e
 have a:ord x g=0:=by omega
 unfold upo Oy
 exact if_pos a
noncomputable def pU {D:kA}{s:pX D}{p q:K[X]}{R T:E}
  (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (r:K[X]):ℕ→ℚ
 | 0=>1
 | 1=>((D.W_F:ℤ)-5242874:ℤ)
 | 2=>D.W_F
 | 3=>((D.n0+D.n1:ℕ):ℤ)
 | 4=>D.n0
 | 5=>D.n1
 | 6=>D.n3
 | 7=>(Finset.univ.filter fun i:BinaryIRSProfile.Index=>D.k i=2 /\
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).card
 | 8=>((D.gj 2).natDegree:ℤ)
 | 9=>(((D.gj 1).natDegree:ℤ)-2097152:ℤ)
 | 10=>jO (PE p q r)
 | 11=>jO (ji q*Uy s q r)
 | 12=>((max 0 (jO (Ec s)-wY):ℤ):ℚ)
 | 13=>jO (Hj (St D))
 | 14=>jO R
 | 15=>jO A.lU.next
 | 16=>(A.lU.den.natDegree:ℤ)
 | 17=>jO A.P
 | 18=>jO (Hj A.lU.next)
 | 19=>jO B.next
 | 20=>(urW D).card
 | 22=>(u2S D).card
 | 23=>(uqW A B:ℤ)
 | 24=>(uo7 D).card
 | 25=>(uiU.aC2 D).card
 | _=>0
noncomputable def eoa {D:kA}(s:pX D)(p q r:K[X]):E:=
 (Uy s q r*PE p q r)⁻¹
structure ibl (x:ℕ→ℚ)(g d k cost v s y:ℤ):Prop where
 degree_G:(g:ℚ)=524288+(x 18-x 19)/2
 degree_D:(d:ℚ)=(x 17+x 19)/2
 degree_K:(k:ℚ)=x 10/2
 degree_cost:(cost:ℚ)=1048576+x 13-x 11-x 10
 degree_V:(v:ℚ)=x 10/2-(x 17+x 19)
 degree_S:(s:ℚ)=x 10+x 14-(524288+(x 18-x 19)/2)
 degree_Y:(y:ℚ)=x 15-2*x 19
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
lemma hB8(data:A.OR B r)
  (f:D.gj 1≠0)(l:q≠0)(p0:s.P0≠0)
  (j:q^2=(D.gj 2*D.gj 1).derivative)(y:r^2=(D.gj 1*D.gj 0).derivative)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681):
  ibl (pU A B r)
   (jO (ji (A.tA B))) (jO (A.aeo B))
   (jO A.adO) (jO (eoa s p q r))
   (jO (A.apl B)) (jO data.S)
   (jO (ji (Kr (C A.eta) B.num B.den))):=by
 let x:=pU A B r
 have t:=(A.uln B f width).2
 have c:=congrArg jO B.odd_eq
 have o:=adZ B.abU
 rw[EU B.next_ne (pow_ne_zero 2 o),El o,
  spatialDegree_algebraMap] at c
 have g:(jO (ji (A.tA B)):ℚ)=524288+(x 18-x 19)/2:=by
  rw[spatialDegree_algebraMap,t]
  change ((524288+B.den.natDegree:ℕ):ℚ)=524288+
   ((jO (Hj A.lU.next):ℚ)-(jO B.next:ℚ))/2
  have e:=congrArg (fun n:ℤ=>(n:ℚ)) c
  push_cast at e
  push_cast
  linarith only[e]
 obtain⟨_,dd,kk⟩:=data.elq f l j width
 have d:(jO (A.aeo B):ℚ)=(x 17+x 19)/2:=by
  have e:=congrArg (fun n:ℤ=>(n:ℚ)) dd
  push_cast at e
  change (jO (A.aeo B):ℚ)=
   ((jO A.P:ℚ)+(jO B.next:ℚ))/2
  linarith only[e]
 have k:(jO A.adO:ℚ)=x 10/2:=by
  have e:=congrArg (fun n:ℤ=>(n:ℚ)) kk
  push_cast at e
  change (jO A.adO:ℚ)=(jO (PE p q r):ℚ)/2
  linarith only[e]
 have on:Hj (St D)≠0:=by
  rw[A.lU.odd_eq]
  exact mul_ne_zero A.lU.next_ne (pow_ne_zero 2 (adZ A.lU.abU))
 have m:=ukT s p0 q r j y
 have b:(jO (eoa s p q r):ℚ)=1048576+x 13-x 11-x 10:=by
  have u:=EU (adZ l) m
  rw[spatialDegree_algebraMap,utm f q l j width on] at u
  unfold eoa
  rw[inv_eq_one_div,ufz one_ne_zero (mul_ne_zero m data.bis),EU m data.bis]
  have h:jO (1:E)=0:=by simp[jO]
  rw[h]
  have z:=congrArg (fun a:ℤ=>(a:ℚ)) u
  push_cast at z ⊢
  change (0:ℚ)-((jO (Uy s q r):ℚ)+
   (jO (PE p q r):ℚ))=
   1048576+(jO (Hj (St D)):ℚ)-
    (jO (ji q*Uy s q r):ℚ)-
    (jO (PE p q r):ℚ)
  linarith only[z]
 have v:(jO (A.apl B):ℚ)=x 10/2-(x 17+x 19):=by
  unfold CQ.apl
  rw[ufz data.root_ne (pow_ne_zero 2 data.abU),El data.abU]
  push_cast
  linarith only[k,d]
 have G:(jO data.S:ℚ)=x 10+x 14-(524288+(x 18-x 19)/2):=by
  have w:=(data.ib0 f width).2
  have e:=congrArg (fun n:ℤ=>(n:ℚ)) w
  push_cast at e
  change (jO data.S:ℚ)=(jO (PE p q r):ℚ)+
   (jO R:ℚ)-(524288+
   ((jO (Hj A.lU.next):ℚ)-(jO B.next:ℚ))/2)
  linarith only[e]
 have H:(jO (ji (Kr (C A.eta) B.num B.den)):ℚ)=x 15-2*x 19:=by
  rw[spatialDegree_algebraMap]
  change ((Kr (C A.eta) B.num B.den).natDegree:ℚ)=
   (jO A.lU.next:ℚ)-2*(jO B.next:ℚ)
  have e:=congrArg (fun n:ℤ=>(n:ℚ)) (A.ei2 B)
  push_cast at e
  linarith only[e]
 exact⟨g,d,k,b,v,G,H⟩
end
section
open jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
structure aeF (A:CQ s p q R T)(r:K[X]):Prop where
 p0:s.P0≠0
 bn:D.gj 1≠0
 qn:q≠0
 p2:p^2=(D.gj 2*D.gj 0).derivative
 q2:q^2=(D.gj 2*D.gj 1).derivative
 r2:r^2=(D.gj 1*D.gj 0).derivative
 Tn:T≠0
 norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2) =
  (ji jF)^3*R^4+(ji jF)^4*T^4
 width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681
 cap:∀ i,D.k i<=3
 aij:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
lemma eiT(x:L):
  TN D x<=Fb D x:=by
 unfold TN Fb
 by_cases h:x∈ui8 D
 ·obtain⟨i,hi,hx⟩:=Finset.mem_map.mp h
  have a:D.k i=1:=(Finset.mem_filter.mp hi).2
  rw[ite_eq_left h,ite_eq_left]
  exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,hx⟩
 ·rw[ite_eq_right h]
  split<;>decide
lemma u6G(data:A.OR B r)(a:aeF A r)
  {x:L}{b:oY}(c:ax8 D x b)
  {m:ℤ}(d:aaH b (data.Em x m)):
  let n:=data.Em x m
  ugh.Site b.qW (TN D x) b.RO n.determinantRoot
   (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection):=by
 dsimp only
 obtain⟨_,hi,hv⟩:=c.aiF
 have e:=eiT (D:=D) x
 rw[hi] at e
 have f:0<=TN D x:=by unfold TN;split<;>decide
 have o:=data.bYq A B a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.cap a.aij x
 rw[hi,hv] at o
 let n:=data.Em x m
 change aaH b n at d
 change ugh.Site b.qW (TN D x) b.RO n.determinantRoot
  (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
 change 4*b.RO-3*b.qW+TN D x<=n.resultantDirection at o
 obtain⟨hr,_,hk,_,_,_,hi01,hv01,_,_⟩:=uod d
 have h:b.qW+b.RO<=1:=by
  cases b<;>decide
 have p:=d.second_source_simple
 have t:0<=2*n.terminalDenominator+n.finalSource:=by
  by_cases j:n.secondNumerator=0
  ·exact(ul6 d j).2.1
  have k:0<n.secondNumerator:=lt_of_le_of_ne d.second_numerator_nonneg (Ne.symm j)
  by_cases l:n.crossPolynomial<n.secondNumerator
  ·exact(ukb d k l).2.2.1
  ·have q:=(unb d k (le_of_not_gt l)).2.1
   have s:b.qW<=1:=by omega
   have g:1<=n.secondNumerator:=by omega
   linarith only[q,s,g]
 refine⟨by omega,e,f,by omega,h,by omega,by omega,by omega,t,hk, ?_⟩
 have v:=d.S_eq
 have u:=d.det_eq
 omega
end
section
open jZ ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1000000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
lemma uqq:
  (B.den.natDegree:ℚ)=(pU A B r 18-pU A B r 19)/2:=by
 have h:=congrArg jO B.odd_eq
 have a:=adZ B.abU
 rw[EU B.next_ne (pow_ne_zero 2 a),El a,spatialDegree_algebraMap] at h
 have b:=congrArg (fun i:ℤ=>(i:ℚ)) h
 push_cast at b
 change (B.den.natDegree:ℚ) =
  ((jO (Hj A.lU.next):ℚ)-(jO B.next:ℚ))/2
 linarith only[b]
lemma umx:
  ((Kr (C A.eta) B.num B.den).natDegree:ℚ)=jH (pU A B r):=by
 have e:=congrArg (fun i:ℤ=>(i:ℚ)) (A.ei2 B)
 push_cast at e
 change ((Kr (C A.eta) B.num B.den).natDegree:ℚ) =
  (jO A.lU.next:ℚ)-2*(jO B.next:ℚ)
 linarith only[e]
lemma u5t:
  (jO A.P:ℚ)+(jO B.next:ℚ)+jH (pU A B r) =
   nJ (pU A B r):=by
 let x:=pU A B r
 change x 17+x 19+(x 15-2*x 19)=x 17+x 15-x 19
 ring
end
section
open jZ BetaKernel.Table Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
lemma u7r(data:A.OR B r)(wg:aeF A r):
  bcD (pU A B r):=by
 obtain⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,aij⟩:=wg
 have On:Hj (St D)≠0:=by
  rw[A.lU.odd_eq]
  exact mul_ne_zero A.lU.next_ne (pow_ne_zero _ (adZ A.lU.abU))
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=PE p q r
 let k:=jO Kd
 let j:=ji q*Uy s q r
 let e:=jO j
 let ε:=max 0 (jO (Ec s)-wY)
 let φ:=jO (Hj (St D))
 let ρ:=jO R
 let c:=jO A.lU.next
 let W:ℤ:=A.lU.den.natDegree
 let Q:=jO A.P
 let d:=jO B.next
 let fo:=jO (Hj A.lU.next)
 let x:=pU A B r
 have w:(wY:ℤ)=1048575:=by decide
 have w0:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  change 5242875<=D.W_F+1 at h
  omega
 have wa:=utm bn q qn q2 width On
 have kN:Kd≠0:=data.bis
 have U:2*φ+ε+3<=2*t:=by
  have u:=u2V s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at wa
  unfold t
  omega
 have wp:k+ε+5<=2*t:=by
  have h:=u4z s kN p2 q2 r2
  change k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have F:φ=c+2*W:=by
  have i:=congrArg jO A.lU.odd_eq
  have dn:=adZ A.lU.abU
  rw[EU A.lU.next_ne (pow_ne_zero _ dn),El dn,spatialDegree_algebraMap] at i
  exact i
 have wk:a<=t:=by
  have e:=D.uh3 2
  change (D.gj 2).natDegree<=D.W_F+1-5242875 at e
  unfold a t
  omega
 have wn:h+2<=t:=by
  have e:=D.uh3 1
  change (D.gj 1).natDegree<=D.W_F+1-3145725 at e
  unfold h t
  omega
 have wb:lZ.uhg x:=by change (0:ℚ)<=D.n0;positivity
 have wc:lZ.uhV x:=by change (0:ℚ)<=D.n1;positivity
 have wd:lZ.uhZ x:=by change (0:ℚ)<=D.n3;positivity
 have wf:lZ.uhl x:=by change (a:ℚ)<=(t:ℚ);exact_mod_cast wk
 have v:lZ.uhW x:=by change (h:ℚ)+2<=(t:ℚ);exact_mod_cast wn
 have we:lZ.uhN x:=by
  change (0:ℚ)<=(ε:ℚ)
  exact_mod_cast (le_max_left (0:ℤ) (jO (Ec s)-wY))
 have y:lZ.uhP x:=by
  change (k:ℚ)+(ε:ℚ)+5<=2*(t:ℚ)
  exact_mod_cast wp
 have G:lZ.uhX x:=by
  change 2*(φ:ℚ)+(ε:ℚ)+3<=2*(t:ℚ)
  exact_mod_cast U
 have H:lZ.uhh x:=by
  change (φ:ℚ)=(c:ℚ)+2*(W:ℚ)
  exact_mod_cast F
 have Pn:A.P≠0:=by
  intro z
  have i:=A.aIC B
  rw[z] at i
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (adZ data.a2g)) i.symm
 have Rn:R≠0:=data.am0
 have g:=hB8 data bn qn p0 q2 r2 width
 have m:=g.degree_S
 change (jO data.S:ℚ)=(k:ℚ)+(ρ:ℚ)-(524288+((fo:ℚ)-(d:ℚ))/2) at m
 have J:lZ.uhY x:=by
  change (d:ℚ)<=(fo:ℚ)
  have i:=congrArg jO B.odd_eq
  have dn:=adZ B.abU
  rw[EU B.next_ne (pow_ne_zero _ dn),El dn,
   spatialDegree_algebraMap] at i
  have wh:d<=fo:=by
   change fo=d+2*(B.den.natDegree:ℤ) at i
   omega
  exact_mod_cast wh
 have M:lZ.uhi x:=by
  change 2*(Q:ℚ)+(c:ℚ)+1<=(a:ℚ)+(h:ℚ)
  have b:=A.fre bn Pn
  have wo:2*Q+c+1<=a+h:=by unfold a h Q c;linarith only[b]
  exact_mod_cast wo
 have N:lZ.uhj x:=by
  change (e:ℚ)=2*(c:ℚ)+2*(W:ℚ)+(Q:ℚ)+(-(fo:ℚ))+2*(ρ:ℚ)
  have b:=(data.elq bn qn q2 width).1
  have z:=congrArg (fun n:ℤ=>(n:ℚ)) b
  push_cast at z
  change (e:ℚ)=1048576+(φ:ℚ)+(c:ℚ)+(Q:ℚ)-(d:ℚ)+
   2*(jO data.S:ℚ)-2*(k:ℚ) at z
  have wq:(φ:ℚ)=(c:ℚ)+2*(W:ℚ):=by exact_mod_cast F
  linarith only[z,m,wq]
 have O:lZ.uhk x:=by
  change (a:ℚ)+((c:ℚ)-2*(d:ℚ))+4*((k:ℚ)+(ρ:ℚ)-(524288+((fo:ℚ)-(d:ℚ))/2))+
   2097176<=9*(t:ℚ)
  have b:=Int.cast_le (R:=ℚ).mpr (data.ibk p2 q2 r2)
  push_cast at b
  have tQ:(t:ℚ)=(D.W_F:ℚ)-5242874:=by unfold t;push_cast;rfl
  rw[tQ]
  have b':((D.gj 2).natDegree:ℚ)+(c:ℚ)-2*(d:ℚ)+4*(jO data.S:ℚ)+2097176<=9*((D.W_F:ℚ)-5242874):=b
  have aQ:(a:ℚ)=((D.gj 2).natDegree:ℚ):=Int.cast_natCast _
  rw[aQ]
  linarith only[b',m]
 have wi:lZ.elJ x:=by
  have l:=A.frf bn qn Pn Rn p2 q2 width On
  rcases l with l|l
  ·left
   change (Q:ℚ)+(ρ:ℚ)<=(W:ℚ)+(t:ℚ)/2+(-(2:ℚ))
   have h:2*(Q+ρ)<=2*W+t-4:=l
   have b:=Int.cast_le (R:=ℚ).mpr h
   push_cast at b
   linarith only[b]
  ·right
   change (Q:ℚ)+(ρ:ℚ)<=(W:ℚ)+((h:ℚ)+(t:ℚ)-(φ:ℚ))/2+(-((ε:ℚ)/4))+(-(7/4:ℚ))
   have z:4*(Q+ρ)<=4*W+2*(h+t-φ)-ε-7:=l
   have b:=Int.cast_le (R:=ℚ).mpr z
   push_cast at b
   linarith only[b]
 have o:lZ.fHW x:=by
  have wr:=djf s r r2
  have f:=ukT s p0 q r q2 r2
  have h:=djh s q r qn f wa wr
  rcases h with first|V
  ·left
   change (e:ℚ)<=(φ:ℚ)+(t:ℚ)-4
   have h:e<=φ+t-4:=first
   exact_mod_cast h
  ·right
   change (e:ℚ)<=2*(φ:ℚ)+2*(ε:ℚ)-2
   exact_mod_cast V
 have wj:lZ.fKu x:=by
  have f:=ukT s p0 q r q2 r2
  have EN:j≠0:=mul_ne_zero (adZ qn) f
  let b:=ji (C (jF.coeff 1))*(ji (D.gj 2))^2*R^4
  have wm:=adZ (C_ne_zero.mpr ue4.2.1)
  have an:=adZ D.GV
  have ws:j=Kd+b:=utn s p q r p2 q2 r2 R T norm
  have wl:jO b=2*a+4*ρ:=by
   unfold b
   rw[EU (mul_ne_zero wm (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
    EU wm (pow_ne_zero _ an),El an,El Rn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
   push_cast
   simp only[a,ρ,zero_add]
  have hd:=ukm (ws ▸ EN)
  rw[<-ws,wl] at hd
  have h:=le_max_iff.mp hd
  rcases h with h|h
  ·left
   change (e:ℚ)<=(k:ℚ)
   exact_mod_cast h
  ·right
   change (e:ℚ)<=2*(a:ℚ)+4*(ρ:ℚ)
   exact_mod_cast h
 have wt:2*x 18+1<=x 15:=by
  change 2*(jO (Hj A.lU.next):ℚ)+1<=(jO A.lU.next:ℚ)
  exact_mod_cast u5M _ A.nextOdd_ne
 have sr:akC x:=by
  have z:=CQ.OR.ifK A B data p0 bn qn p2 q2 r2 Tn norm cap aij
  have hz:=Int.cast_le (R:=ℚ).mpr z
  push_cast at hz
  unfold akC kH
  change 4*(D.n3:ℚ)-2*(D.n1:ℚ)-3*(D.n0:ℚ) <=
   x 10+x 14-(524288+(x 18-x 19)/2)
  linarith only[hz,g.degree_S]
 exact⟨wb,wc,wd,we,wf,v,y,G,H,
  J,M,N,O,wt,wi,o,wj,sr⟩
private lemma mjW{F:Type*} [Field F](a:F[X])(b:a≠0):
  (sY.denominator a).natDegree<=a.natDegree:=by
 let g:=EuclideanDomain.gcd a a.derivative
 have c:g∣a:=EuclideanDomain.gcd_dvd_left _ _
 have e:g≠0:=by
  intro z
  exact b (by rwa [z,zero_dvd_iff] at c)
 have d:g*sY.denominator a=a:=
  EuclideanDomain.mul_div_cancel' e c
 exact natDegree_le_of_dvd ⟨g,d.symm.trans (mul_comm _ _)⟩ b
lemma djF:
  ((sY.denominator (D.gj 2)).natDegree:ℚ)<=pU A B r 8:=by
 change ((sY.denominator (D.gj 2)).natDegree:ℚ) <=
  (((D.gj 2).natDegree:ℤ):ℚ)
 rw[Int.cast_natCast]
 exact Nat.cast_le.mpr (mjW _ D.GV)
end
section
open ufC jZ BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
end
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
namespace ProximityPrize.SubmissionBinaryLower.jZ
open Polynomial ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
lemma l1f{D:oY}{n:TerminalPointNumbers}
  (O:aaH D n)
  (j:ℕ)(hj:4<=j)
  (b c a1:ℤ)
  (s:0<=a1)(p:a1<=D.qW)
  (wh:4*D.RO-3*D.qW+a1<=2*n.determinantRoot-
   (n.secondNumerator-n.firstDirection)):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=D.qW
  let v:=D.RO
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  b % 2=0 ->
  44*v-50*δ+4*a1<=20*K+15*r-20*w-5*e+5*c:=by
 intro H r w δ v G K e wj wD hc F wz
 change 4*v-3*δ+a1<=2*K-w at wh
 change a1<=δ at p
 obtain⟨hH16,hH16d,hH3,_⟩:=ayb j hj
 obtain⟨hc0,hG_cases,hG_2H⟩:=unj H G c hH16 O.second_numerator_nonneg wj hc
 obtain⟨hr_eq,hθ0,hK_lo,aCN,hshift_gt,he1,hδ01,hv01,hv1,hGpos_δ1⟩:=uod O
 have C:e=0\/e=1:=O.second_source_simple
 have wf:0<=e:=by rcases C with u | u<;>linarith only[s,p,u]
 have m:e<=1:=by rcases C with u | u<;>linarith only[s,p,u]
 have wd:0<=n.leading:=O.leading_nonneg
 have wu:0<=δ:=by rcases hδ01 with u | u<;>linarith only[s,p,u]
 rcases hG_cases with ww | l
 ·
  obtain⟨ho0,hr0,hδ1_e0,hw_le,_,hv1_A⟩:=ul6 O ww
  rcases hv01 with k | o
  ·rcases hδ01 with a | y
   ·rcases C with he0 | he1'
    ·linarith only[s,p,hc0,aCN,hw_le,hr0,k,a,he0]
    ·have wa:=he1 a he1'
     have wc:1<=n.wronskianOrder:=by
      have:=O.wronskian;have:=O.first_numerator_nonneg
      have:=O.second_factor;omega
     by_cases i:2*w>r
     ·have wk:=hshift_gt (by linarith only[s,p,i,a])
      linarith only[s,p,hc0,wk,hw_le,wa,wc,k,a,he1']
     ·linarith only[s,p,hc0,aCN,i,wa,k,a,he1']
   ·have he0:=hδ1_e0 y
    linarith only[s,p,hc0,aCN,hw_le,hr0,k,y,he0]
  ·obtain⟨a,_,h2Kw,_,_⟩:=hv1 o
   obtain⟨hr2,hwle0,_⟩:=hv1_A o
   linarith only[s,p,hc0,h2Kw,hr2,hwle0,o,a,m]
 ·
  have Q:0<G:=by rcases l with u | u<;>linarith only[s,p,u,hH16]
  have wt:n.secondDenominator=0:=by rcases O.coprime_second with u | u<;>omega
  by_cases U:w<=r
  ·
   rcases hv01 with k | o
   ·rcases hδ01 with a | y
    ·rcases C with he0 | he1'
     ·linarith only[s,p,hc0,aCN,U,k,a,he0]
     ·have wa:=he1 a he1'
      have wc:1<=n.wronskianOrder:=by
       have:=O.wronskian;have:=O.first_numerator_nonneg
       have:=O.uiX;have:=O.second_factor;omega
      by_cases i:2*w>r
      ·have wk:=hshift_gt (by linarith only[s,p,i,a])
       linarith only[s,p,hc0,wk,U,wa,wc,k,a,he1']
      ·linarith only[s,p,hc0,aCN,i,wa,k,a,he1']
    ·linarith only[s,p,hc0,aCN,U,k,y,m]
   ·obtain⟨a,_,h2Kw,_,_⟩:=hv1 o
    have hr2:2<=r:=by
     by_cases hC:n.crossPolynomial<G
     ·exact(ukb O Q hC).2.2.2.2 o
     ·push Not at hC
      have wr:=(unb O Q hC).2.1
      rcases l with u | u<;>linarith only[s,p,wr,u,hH16,a]
    linarith only[s,p,hc0,h2Kw,U,hr2,o,a,m]
  ·
   push Not at U
   have wF:16<=G:=by rcases l with u | u<;>linarith only[s,p,u,hH16]
   obtain⟨hC,huC,hθr,hr0,hmain_or_corner⟩:=uwK O (by omega) U
   rcases hmain_or_corner with ⟨f,wA,wb,V,wn,W⟩ |
     ⟨y,k,hw_r1,hK_m1,hr_le1,_,_⟩
   ·rcases l with z | wo
    ·
     have T:b<=4\/6<=b:=by omega
     rcases T with wx | wy
     ·have M:4*K=H*b+8*r-8*H-4*n.leading:=by
       linarith only[s,p,F,wt,f,z]
      have R:H*b<=4*H:=by nlinarith only[wx,hH16]
      have P:8*H+6*n.leading-6*δ<=10*r:=by
       linarith only[s,p,M,V,f,z,R]
      rcases hv01 with k | o
      ·rcases hδ01 with a | y
       ·by_cases we:1<=n.leading
        ·linarith only[s,p,z,hH16,hc0,f,V,P,we,k,a,m]
        ·have S:n.leading=0:=by omega
         rcases C with he0 | he1'
         ·linarith only[s,p,z,hH16,hc0,f,V,P,S,k,a,he0]
         ·have wg:w % 2=1:=by
           have wB:r % 2=1:=by dsimp only[r];omega
           have wq:H % 2=0:=by obtain⟨q,hq⟩:=hH16d;omega
           have:w=2*H-r:=by linarith only[s,p,f,z,S]
           omega
          have wi:=W a wg
          have J:8*H+2<=10*r:=by
           linarith only[s,p,M,wi,f,z,S,R]
          linarith only[s,p,z,hH16,hc0,f,wi,J,S,k,a,he1']
       ·linarith only[s,p,z,hH16,hc0,f,V,P,wd,k,y,m,wh,M,R]
      ·have⟨a,ha1,h2Kw,_,_⟩:=hv1 o
       have J:8*H+14<=10*r:=by
        linarith only[M,h2Kw,f,z,ha1,R]
       linarith only[s,p,z,hH16,hc0,f,h2Kw,J,ha1,o,a,m]
     ·have wm:6*H+4*r-4*w<=4*K:=by
       have wp:6*H<=H*b:=by nlinarith only[wy,hH16]
       linarith only[s,p,wp,F,wt]
      let t:=3*r-2*H
      have B:n.leading-δ+4*v<=t:=by
       dsimp only[t];linarith only[s,p,wb,f,z]
      have N:5*n.leading<=3*t-2*e+5*δ+2:=by
       dsimp only[t];linarith only[s,p,wn,f,z]
      have wv:t % 3≠0:=hTg r H hH3
      have g:25*t-40*n.leading-5*e<=20*K+15*r-20*w-5*e:=by
       dsimp only[t];linarith only[s,p,wm,f,z]
      rcases hv01 with k | o
      ·rcases hδ01 with a | y
       ·by_cases ws:16<=t
        ·linarith only[s,p,hc0,g,N,ws,k,a,wf,m]
        ·rcases C with he0 | he1'
         ·have wH:t % 2=0:=by
           have wG:r % 2=0:=by dsimp only[r];omega
           have wq:H % 2=0:=by obtain⟨q,hq⟩:=hH16d;omega
           have:(3*r-2*H) % 2=0:=by omega
           exact this
          have A:t=2\/t=4\/t=8\/t=10\/t=14:=by omega
          rcases A with u | u | u | u | u
          ·have d:n.leading<=1:=by omega
           linarith only[s,p,hc0,g,u,d,k,a,he0]
          ·have d:n.leading<=2:=by omega
           linarith only[s,p,hc0,g,u,d,k,a,he0]
          ·have d:n.leading<=5:=by omega
           linarith only[s,p,hc0,g,u,d,k,a,he0]
          ·have d:n.leading<=6:=by omega
           linarith only[s,p,hc0,g,u,d,k,a,he0]
          ·have d:n.leading<=8:=by omega
           linarith only[s,p,hc0,g,u,d,k,a,he0]
         ·by_cases wC:5<=t
          ·linarith only[s,p,hc0,g,N,wC,k,a,he1']
          ·have A:t=1\/t=2\/t=4:=by omega
           rcases A with u | u | u
           ·have d:n.leading<=0:=by omega
            linarith only[s,p,hc0,g,u,d,k,a,he1']
           ·have d:n.leading<=1:=by omega
            linarith only[s,p,hc0,g,u,d,k,a,he1']
           ·have d:n.leading<=2:=by omega
            linarith only[s,p,hc0,g,u,d,k,a,he1']
       ·have he1':=hGpos_δ1 Q y
        linarith only[s,p,hc0,g,B,N,wd,k,y,he1']
      ·have⟨a,ha1,_,_,_⟩:=hv1 o
       linarith only[s,p,hc0,g,B,N,ha1,o,a,m]
    ·have⟨hc23,_⟩:=hG_2H wo
     let t:=3*r-2*G
     have B:n.leading-δ+4*v<=t:=by
      dsimp[t];linarith only[s,p,wb,f]
     have N:5*n.leading<=3*t-2*e+5*δ+2:=by
      dsimp[t];linarith only[s,p,wn,f]
     have wE:(t-e)%2=0:=by
      dsimp[t,r,e]
      omega
     rcases hv01 with k | o
     ·have wl:-12*δ<=5*t-6*n.leading-3*e:=by
       clear*-B N wE C hδ01 wd k
       clear_value t
       have cases:t<=1\/2<=t:=by omega
       rcases cases with ht|ht<;>rcases hδ01 with h|h<;>rcases C with x|x<;>omega
      dsimp[t] at wl
      linarith only[s,p,wl,hc23,f,V,k,wh]
     ·have⟨a,_,h2Kw,_,_⟩:=hv1 o
      dsimp[t] at B N
      linarith only[s,p,hc23,f,wd,h2Kw,B,N,o,a,m]
   ·linarith only[s,p,hc0,y,k,hw_r1,hK_m1,hr_le1,m,wh]
end ProximityPrize.SubmissionBinaryLower.jZ
end
section
namespace ProximityPrize.SubmissionBinaryLower.jZ
open Polynomial ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
def u9x(c h b d e f a g:ℚ):Prop:=
 10*524288-10*c+(15/2:ℚ)*h <=
  5*b+(15/2:ℚ)*d-(15/8:ℚ)*e+25*f-25*a-5*g
private lemma mLO(i b v K d e w c:ℤ)
  (g:b<=i)(h:i+v<=1)(a:2∣c)
  (f:44*v-50*i+4*b<=20*K+15*(2*d+e)-20*w-5*e+5*c):
  50*v-50*i+10*b<=20*K+15*(2*d+e)-20*w-5*e+5*c:=by
 obtain⟨k,rfl⟩:=a
 omega
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma l6t(f:K[X])(h:f≠0):ji f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
lemma hCb
  (data:A.OR B r)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0)(norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap:∀ i,D.k i<=3)
  (b:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ)(t:4<=j)(J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
  (wi:A.tA B=J^(2^j))(y:B.den=e^(2^j))
  (h c:EL)(wg:h^4=ext (A.apl B)*ext data.S*ext (A.Rq B))
  (d:upA A B j e h=c^(2^(j-4)))
  (wq:rationalDerivative c=0):
  let wm:ℚ:=jO R
  let ws:ℚ:=(B.den.natDegree:ℤ)
  let wl:ℚ:=jO (PE p q r)
  let wh:ℚ:=((Kr (C A.eta) B.num B.den).natDegree:ℤ)
  let wo:ℚ:=(jO A.P:ℚ)+(jO B.next:ℚ)+wh
  let wr:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let we:ℚ:=(D.n3:ℤ)
  u9x wm ws wl wo wh wr we ((D.n1:ℤ):ℚ):=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 have l (w:E)(wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=l _ data.abU
 have Vn:=l _ data.aMX
 have Sn:=l _ data.aL9
 have Yn:=l _ (A.ulL B)
 have zn:(ext (ji e))^(2^(j-2))≠0:=pow_ne_zero _ (l _ (l6t _ en))
 have cn:h≠0:=fun z=>mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[<- wg,z,zero_pow (by decide)])
 have wf:upA A B j e h≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn
 have rn:c≠0:=fun hz=>wf (by rw[d,hz,zero_pow (by positivity)])
 have f:∀ x:L,ord x c % 2=0:=
  (utr c rn).2.2.2.2.2.1 wq
 let gV:=ext (ji (A.tA B))
 let rV:=ext R
 let kV:=ext A.adO
 let dV:=ext (A.aeo B)
 let yV:=ext (A.Rq B)
 let a:Finset L:=
  ((HQ gV∪HQ rV)∪(HQ kV∪HQ dV)) ∪
  (HQ yV∪(uil D∪ui8 D))
 have F:HQ gV⊆a:=by intro x v;simp[a,v]
 have wc:HQ rV⊆a:=by intro x v;simp[a,v]
 have wa:HQ kV⊆a:=by intro x v;simp[a,v]
 have W:HQ dV⊆a:=by intro x v;simp[a,v]
 have wd:HQ yV⊆a:=by intro x v;simp[a,v]
 have M:uil D⊆a:=by intro x v;simp[a,v]
 have wb:ui8 D⊆a:=by intro x v;simp[a,v]
 have V:∀ x∈a,
   50*PA D x-50*Fb D x+10*TN D x <=
    20*ord x kV+15*(2*ord x dV+ord x yV) -
    20*(ord x gV-ord x rV)-5*ord x yV +
    5*uf0 j J x:=by
  intro x _
  obtain⟨kind,Sp⟩:=ujT D cap x
  obtain⟨m,pr⟩:=data.alx p0 bn qn p2 q2 r2 Tn norm width cap b x Sp
  obtain⟨_,hδ_eq,hv_eq⟩:=Sp.aiF
  rw[hδ_eq,hv_eq]
  have g:=uk9 j J Jn x
  have o:=uk9 j e en x
  dsimp only at g o
  rw[<- wi] at g
  rw[<- y] at o
  have n:H∣(data.Em x m).secondNumerator:=
   Int.dvd_iff_emod_eq_zero.mpr g.2.1
  have wk:H∣(data.Em x m).secondDenominator:=
   Int.dvd_iff_emod_eq_zero.mpr o.2.1
  have G:uf0 j J x =
    (data.Em x m).secondNumerator-H*((data.Em x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (ji (A.tA B)))-H*(ord x (ext (ji (A.tA B)))/H % 2)
   have Q:((2^j:ℕ):ℤ)∣ord x (ext (ji (A.tA B))):=n
   dsimp only[H]
   rw[g.2.2.1,mul_sub,Int.mul_ediv_cancel' Q]
  have wj:=u1K data j t e en y h c wg d rn x m pr
  have st:=ucl.u6G data
   ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,b⟩ Sp pr
  have wt:2∣uf0 j J x:=by
   have hh:2∣H:=dvd_trans (by decide:(2:ℤ)∣16) (ayb j t).2.1
   rw[G]
   exact dvd_sub (dvd_trans hh n) (dvd_mul_of_dvd_left hh _)
  apply mLO _ _ _ _ _ _ _ _ st.bi st.iv wt
  exact l1f pr j t (ord x c) (uf0 j J x)
   (TN D x) st.bn st.bi st.so n wk G wj (f x)
 have N:=Finset.sum_le_sum V
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
  Fh gV a F,Fh rV a wc,
  Fh kV a wa,Fh dV a W,
  Fh yV a wd] at N
 have O:=uo9 D cap a M
 have u:=umP D a
 have U:=u09 A B j J e Jn en df wi y a
 obtain⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have wp:
   80*524288-80*jO R+60*(B.den.natDegree:ℤ) <=
    40*jO (PE p q r) +
    60*(jO A.P+jO B.next+((Kr (C A.eta) B.num B.den).natDegree:ℤ)) -
    15*((Kr (C A.eta) B.num B.den).natDegree:ℤ) +
    200*((D.n0+D.n1:ℕ):ℤ)-200*(D.n3:ℤ)-40*(D.n1:ℤ):=by
  rw[urE D a wb,O,hdG,hdY,hdR] at N
  linarith only[N,u,U,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr wp
 push_cast at hQ
 unfold u9x
 push_cast
 linarith only[hQ]
