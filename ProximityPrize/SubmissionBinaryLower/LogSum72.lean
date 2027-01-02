import ProximityPrize.SubmissionBinaryLower.FlatSite72
import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.LogToll72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
open jZ ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
open scoped Matrix
set_option maxRecDepth 7500
private lemma eiM{v:K[X]}(d:v≠0)(S:Finset L)
  (b:HQ (ext (ji v))⊆S):
  (∑ x∈S,ord x (ext (ji v)))=(v.natDegree:ℤ):=by
 have c:ji v≠0:=fun a=>
  d ((IsFractionRing.injective K[X] E) (by simpa [ji] using a))
 rw[Fh _ S b,uec _ _ c,spatialDegree_algebraMap]
set_option maxHeartbeats 4700000 in
lemma l0F(data:A.OR B r)(a:aeF A r)
  (J e:K[X])(Jn:J≠0)(en:e≠0)
  (t:A.tA B=J^(2^5))(j:B.den=e^(2^5))
  (M:(J*e).derivative≠0)
  (f:EL)(P:rationalDerivative f≠0)(V:rho data=f^(2^0))
  (h3:Z5.bHp (ext (A.Rq B)) f)
  (jS y C:K[X])(tn:C≠0)(cn:jS≠0)(pn:y≠0)
  (U:∀ data:A.OR B r,um0 data jS y C)
  (G:rationalDerivative (ext (ji (D.gj 1)/ji jF)*ext data.direction)≠0)
  :flw (pU A B r) jS.natDegree y.natDegree C.natDegree:=by
 let we:=ext (A.Rq B)
 let S:=aOU A B∪HQ (rationalDerivative f/f)
 have hp:=aWT data a 5 0 (by decide) (.inr (by decide)) J e Jn en t j f P V
 obtain⟨δ₁,δ₂,_,_,GA⟩:=gb9 data a J e Jn en t j M f P V h3
 have fn:=Z5.nz P
 let l:=ext (ji (D.gj 1)/ji jF)
 let O:=l*ext data.direction
 let Λ:=rationalDerivative O/O
 let c:=S∪HQ Λ∪HQ l ∪
   HQ (ext (ji C))∪HQ (ext (ji jS)) ∪
   HQ (ext (ji y))∪HQ (ext (ji B.den))
 have le:S⊆c:=by dsimp only[c];intro x I;simp[I]
 have ac:=Oo data a 5 J e Jn en t j M c (Finset.subset_union_left.trans le)
 have dn:=aO8 f fn P c (Finset.subset_union_right.trans le)
 have ts:=eiM tn c (by dsimp only[c];intro x I;simp only[Finset.mem_union,I,true_or,or_true])
 have cs:=eiM cn c (by dsimp only[c];intro x I;simp only[Finset.mem_union,I,true_or,or_true])
 have ps:=eiM pn c (by dsimp only[c];intro x I;simp only[Finset.mem_union,I,true_or,or_true])
 have bs:=eiM B.abU c (by dsimp only[c];intro x I;simp only[Finset.mem_union,I,true_or,or_true])
 have bq:((∑ x∈c,ord x (ext (ji B.den)):ℤ):ℚ)=
    (pU A B r 18-pU A B r 19)/2:=by
   rw[bs]
   exact uqq
 have hw:=bhJ false data a 5 0 (by decide) (by decide) (by simp) J e Jn en t j f P V
 have hi:(((∑ x∈c,ord x Λ)+(∑x∈c,ord x l):ℤ):ℚ)<=pU A B r 9:=by
   have wa:=aO8 O (Z5.nz G) G c (by dsimp only[c];intro x I;simp[Λ,I])
   change (∑ x∈c,ord x Λ)<=0 at wa
   have lc:HQ l⊆c:=by dsimp only[c];intro x I;simp[I]
   have N:=Hv.UZ
   have nn:jF≠0:=by intro z;rw[z,natDegree_zero] at N;omega
   have nz:=adZ a.bn
   have wb:=adZ nn
   have ql:((∑x∈c,ord x l:ℤ):ℚ)=pU A B r 9:=by
    rw[Fh l c lc]
    unfold l
    rw[uec _ _ (div_ne_zero nz wb),ufz nz wb,
       spatialDegree_algebraMap,spatialDegree_algebraMap,N]
    rfl
   rw[<-ql]
   exact Int.cast_le.mpr (add_le_of_nonpos_left wa)
 have pt (x:L):
    let k:=ord x (ext A.adO)
    let e:=ord x (ext (A.Rq B))
    let r:=2*ord x (ext (A.aeo B))+e
    let g:=ord x (ext (ji (A.tA B)))
    let w:=g-ord x (ext R)
    let i:=Fb D x
    let b:=TN D x
    let v:=PA D x
    let d:=ord x (rationalDerivative f/f)
    27*ord x (ext (ji jS))+16*ord x (ext (ji y))-32*ord x (ext (ji C))<=9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*d+2*(ord x Λ+ord x l) /\
    0<=11*k+9*r-4*e-3*w-11*g+23*i-30*v+11*d+3*(ord x Λ+ord x l):=by
   obtain⟨kind,site⟩:=ujT D a.cap x
   obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
     a.Tn a.norm a.width a.cap a.aij x site
   obtain⟨_,ai,av⟩:=site.aiF
   have Q:=hp x
   have T:=uqy data a x Q
   rw[ai,av] at Q T
   dsimp only
   rw[ai,av]
   have nn:0<=ord x (ext (ji jS)):=by
    rw[LD];exact Int.natCast_nonneg _
   have F:=lrS data a x e j V pr G
   have pm:=U data x m kind site pr
   have W:=l0G (h:=ord x Λ+ord x l) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) pr pm Q T (fun hu _=>Z5.bdY P x hu) nn F
   have q:=ibG data a x J e t j P V pr G
   have ct:dt9 (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource)
      (data.Em x m).finalSource ((data.Em x m).secondNumerator-(data.Em x m).firstDirection)
      (data.Em x m).secondNumerator (data.Em x m).leading (data.Em x m).secondDenominator
      (data.Em x m).middle (data.Em x m).firstDenominator (data.Em x m).crossPolynomial
      (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)) (ord x Λ+ord x l) \/
    dwo (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource)
      (data.Em x m).finalSource ((data.Em x m).secondNumerator-(data.Em x m).firstDirection)
      (data.Em x m).secondNumerator (data.Em x m).leading (data.Em x m).secondDenominator
      (data.Em x m).middle (data.Em x m).firstDenominator (data.Em x m).crossPolynomial
      (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)) (ord x (rationalDerivative (uuL A B))) (ord x Λ+ord x l):=by
    by_cases dz:rationalDerivative (uuL A B)=0
    ·exact .inl (q.1 dz)
    exact .inr (q.2 dz)
   have sr:=u26 data a x
   have wd:(data.Em x m).secondNumerator=0->(data.Em x m).finalSource=1 ->
       kind.qW+kind.RO=0:=by
    rw[ai,av] at sr
    have ii:=Q.st.ii
    have iv:=Q.st.iv
    have vn:=Q.st.vn
    intro gz e0
    have p:=sr gz
    change (kind.qW=1\/kind.RO=1)->(data.Em x m).finalSource=0 at p
    clear*-p ii iv vn e0
    omega
   have an:=pr.leading_nonneg
   have mb:=pr.middle_lower
   have H:=eiW data x P V pr 0 (by clear*-an;omega) (by clear*-mb;omega)
   simp only[mul_zero,add_zero] at H
   have node:=(bWy data a x (hw x)).node
   rw[ai] at node
   have st:=GA x
   refine⟨W,?_⟩
   have o:=iaT pr Q T st.1 st.2.1
     (fun u0 np gp=>(st.2.2.2.2 u0 np gp).1) H wd (bEP pr) node F ct
   simpa only[CQ.OR.Em,CQ.Rq] using o
 have wc:=Finset.sum_le_sum (s:=c) (fun x _=>(pt x).1)
 have o:=Finset.sum_le_sum (s:=c) (fun x _=>(pt x).2)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,ts,cs,ps] at wc
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at o
 exact l1o ac dn wc hi o bq
