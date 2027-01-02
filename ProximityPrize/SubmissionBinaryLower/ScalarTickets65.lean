import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.LineH74
import ProximityPrize.SubmissionBinaryLower.LineH73
import ProximityPrize.SubmissionBinaryLower.LineH72
import ProximityPrize.SubmissionBinaryLower.LineH71
import ProximityPrize.SubmissionBinaryLower.LateTerminalMove71
import ProximityPrize.SubmissionBinaryLower.PayBypass69
import ProximityPrize.SubmissionBinaryLower.LineG68
import ProximityPrize.SubmissionBinaryLower.LineH70
import ProximityPrize.SubmissionBinaryLower.LineE68
import ProximityPrize.SubmissionBinaryLower.FourthABBill49
import ProximityPrize.SubmissionBinaryLower.FourthCollision48
import ProximityPrize.SubmissionBinaryLower.NoOverlap60
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthLinearJet47
set_option Elab.async false
set_option linter.all false
section UnitFourthPrSelect48
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace HE.Iu.NO.Equiv
open unc uez jZ Ns
variable (u:v.Equiv w)
variable {B:K->K[X]}{U V:K[X]}{W:Finset K}
def eem{α β:Type} [DecidableEq β](W:Finset α)(tag:α→β)(gap mass:α→ℕ)(n l c:ℕ):Prop:=
 ∃cohortSet⊆W,90000010000<(cohortSet.image tag).card/\(∀y∈cohortSet,c<=gap y)/\(∀y∈cohortSet,mass y<=l+min 10 (n/121))
theorem lgX(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
  (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
  (wh:g.WF<=5625471)
  (side:flU x p B)(pa:TD.ueG S 84 f.a)
  (hu:j.h u.z=U*V)(ur:U∣p.r u.z^98000)(hc:IsCoprime (p.r u.z) V)
  (gap65:∀z∈W,udD.G_val g.WF g.k (Az z)<86001):
  let D:=(x.d u.z u.hz.mem).D
  D.n0+D.n1+D.n3<=122083/\D.n0+Df D v.t<=14125/\v.t.natDegree+SK v u.z<=10000 /\
  uz2 (TK.H D) D.n0 D.n1 D.n3 (3*((p.r u.z).natDegree+v.t.natDegree+SK v u.z)+2*(2560+D.n0+Df D v.t)) /\
  (∀ l c:ℕ,l<=D.n0->120300<=D.n0+D.n1+D.n3 ->
   ME.UM.uij D (p.r u.z) v.t U (SK v u.z)
    (2560+l+Df D v.t) c (uwJ D.n0 D.n1 D.n3)) /\
  ucl.emn D v.t (p.r u.z).natDegree U.natDegree (SK v u.z) (p.r u.z) U
   (fun l c=>c<=(p.r u.z).natDegree/\eem W u.abB (fun y=>(UG.gap u y).natDegree) (UG.mass g Az) (x.d u.z u.hz.mem).D.n0 l c) false (UG.bts u W (UG.mass g Az) (x.d u.z u.hz.mem).D.n0):=by
 obtain⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< W.card)
 have a:=all y hy
 obtain⟨s,t⟩:=side.1 u.z u.hz.mem
 obtain⟨s',_,bt⟩:=side.2 y a.good
 have b:aU0 w u.z s:=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
 have b':aU0 w y s':=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
 have XA:IsCoprime (p.r u.z) (delta s'*p.r y*v.t):=by
  rw[<-bt]
  exact(a.rb.mul_right a.sr.symm).mul_right ch.rt
 have tp:=u.bxG x hq ch
 let d:=x.d u.z u.hz.mem
 have H:=uez.cxN u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
 have cp:=u.hz.XA
 rw[x.high u.z u.hz.mem] at cp
 have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn u.z u.hz.mem)
 have mir:=uez.egS u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
 obtain⟨_,rfl,_,jG,_⟩:=uhr.eeQ tp (x.RG u.z u.hz.mem)
 have du:=natDegree_le_of_dvd (u.u9C x ch a hu ur) u.hz.rn
 have dsp (f:DF s):p.r u.z^12*U^7∣f.E*f.C0^2:=
  u.l7K b a.mem b' f (x.high u.z u.hz.mem) XA hu ur
 let qual:=eem W u.abB (fun y=>(UG.gap u y).natDegree) (UG.mass g Az) d.D.n0
 have extra (l limit ℓ:ℕ)(hc53:qual l limit)(le:ℓ=min d.D.n0 (l+min 10 (d.D.n0/121))):
   djH s v.t (p.r u.z) U (SK v u.z) limit ℓ:=by
  obtain⟨cohortSet,sub,many,jS,mass⟩:=hc53
  have cap:∀i,g.k i<=3:=fun i=>by rw[<-d.orders];exact x.kcap u.z u.hz.mem i
  have lm (y:K)(hy:y∈cohortSet):UG.mass g Az y<=ℓ:=by
    rw[le]
    exact le_min ((UG.bmG (g:=g) (y:=y) Az).trans (ucg.ueQ d cap).1.ge) (mass y hy)
  exact u.lga x hq ch lm (fun i hi=>all i (sub hi)) many
    (le.trans_le (min_le_left _ _)) limit jS wh hu ur hc pa s tp un du cp dsp (fun y h=>gap65 y (sub h))
 have packetProof (l limit ℓ:ℕ)(hc53:qual l limit)(le:ℓ=min d.D.n0 (l+min 10 (d.D.n0/121)))
   (c bonus:ℕ)(blocked:u8W s v.t (p.r u.z) U (SK v u.z) limit ℓ->False):
   cNc s v.t (p.r u.z) U (SK v u.z) c d.D.n0 bonus (UG.bts u W (UG.mass g Az) (x.d u.z u.hz.mem).D.n0 c bonus):=by
  intro f fc rd cheap lim gate fl
  have cap71:∀i,g.k i<=3:=fun i=>by rw[<-d.orders];exact x.kcap u.z u.hz.mem i
  have bound71 (y:K):UG.mass g Az y<=d.D.n0:=
   (UG.bmG (g:=g) (y:=y) Az).trans (ucg.ueQ d cap71).1.ge
  by_cases wz:uwL p=0
  ·obtain⟨cohortSet,sub,many,jS,mass⟩:=hc53
   have lm (y:K)(hy:y∈cohortSet):UG.mass g Az y<=ℓ:=by
    rw[le]
    exact le_min (bound71 y) (mass y hy)
   exact False.elim (blocked (u.lgc x hq ch lm (fun i hi=>all i (sub hi)) many
    (le.trans_le (min_le_left _ _)) limit jS wh hu ur hc pa s tp un du cp dsp (fun y h=>gap65 y (sub h)) fl wz))
  intro T₇₁ sub many jS back
  exact u.lgb (W:=T₇₁) x hq ch (fun y _=>bound71 y) (fun i hi=>all i (sub hi)) many
    le_rfl c jS wh hu ur hc pa s tp un du cp dsp (fun y h=>gap65 y (sub h)) back fl wz f fc rd cheap lim gate
 obtain⟨sm,led⟩:=uhr.lhi t tp (p.r u.z) U (SK v u.z) du jG qual H extra (UG.bts u W (UG.mass g Az) (x.d u.z u.hz.mem).D.n0) packetProof (by
  obtain⟨f,fc,_⟩:=t
  exact ubr.ugi.fNT (x.RG u.z u.hz.mem) f fc tp (u.biY x hq ch.rt)
   (u.uw8 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir) (by
  obtain⟨f,fc,_⟩:=t
  exact uhr.hBr f fc tp (u.biY x hq ch.rt) (x.RG u.z u.hz.mem)
   (u.uw8 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir) (by
  obtain⟨f,fc,_⟩:=t
  exact uhr.hBq f fc tp (u.biY x hq ch.rt) (x.RG u.z u.hz.mem)
   (u.uw8 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir)
 have jsmall:=ulf (x.d u.z u.hz.mem).D tp.tn
 have rsmall:=led.few
 obtain⟨dt65,_⟩:=t.che
 obtain⟨f,fc,no75,_,sh,_⟩:=t
 have nd:=uhr.hBq f fc tp (u.biY x hq ch.rt) (x.RG u.z u.hz.mem)
   (u.uw8 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir
 have eq:TK.H d.D=cost d.D+4194300:=by
  have z:=d.D.hWF_lo
  norm_num[wY] at z
  unfold TK.H cost wY
  omega
 let δ:=(denominator (d.D.gj 2)).natDegree
 let r:=(p.r u.z).natDegree
 let h:=v.t.natDegree
 let i:=SK v u.z
 let j:=Df d.D v.t
 have nd65:12*(r:ℤ)+18*h+18*i+11*d.D.n3+5*j+2097166<=
   7*(cost d.D:ℤ)+8*((d.D.n0:ℤ)+d.D.n1):=by
  clear*-nd
  unfold r h i j d
  omega
 have js65:(j:ℤ)<=h:=by exact_mod_cast jsmall
 have dt':(δ:ℤ)<=cost d.D:=by exact_mod_cast dt65
 have ex75:1000000*(cost d.D:ℤ)+2460846*(d.D.n0:ℤ)+1230349*(d.D.n1:ℤ)-
   1146553*(d.D.n3:ℤ)-75293*(δ:ℤ)<298224000000:=by
  by_contra paid
  apply no75
  unfold ujH
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (Ef.HV d.D)
  have lo:=d.D.hWF_lo
  unfold cost at paid
  rw [show wY=1048575 from rfl] at paid
  change 5242875<=d.D.W_F+1 at lo
  unfold δ at paid
  clear*-ex lo paid
  unfold d at *
  omega
 have cvu:h+i<=10000:=by
  clear*-nd65 dt' ex75
  omega
 refine⟨sm,by omega,cvu,?_,?_,led⟩
 ·change uz2 (TK.H d.D) d.D.n0 d.D.n1 d.D.n3 (3*(r+h+i)+2*(2560+d.D.n0+j))
  rw[eq]
  right
  have ok:=u9h.i6j (cost d.D) d.D.n0 d.D.n1 d.D.n3 δ r h i j (Int.natCast_nonneg _) (by exact_mod_cast sh) nd65 js65 dt' ex75
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  clear*-ok
  constructor<;>omega
 ·intro l c le hi
  have hs:=u9h.mlL (cost d.D) d.D.n0 d.D.n1 d.D.n3 δ r U.natDegree h i j c l
    (ubQ.aK8 d.D (p.r u.z) v.t U) (ME.UM.ce6 d.D v.t)
    nd65 (by exact_mod_cast du) js65 (by exact_mod_cast le) dt' ex75 (by exact_mod_cast hi)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have wt:(cost d.D:ℤ)=(d.D.W_F:ℤ)-5242874:=by
   have z:=d.D.hWF_lo
   unfold cost wY
   norm_num[wY] at z
   omega
  have eqS:(if (120301:ℤ)<=(d.D.n0:ℤ)+d.D.n1+d.D.n3 then (499:ℤ) else 500)=
    uwJ d.D.n0 d.D.n1 d.D.n3:=by
   unfold uwJ
   split_ifs<;>omega
  rw[wt,eqS] at hs
  unfold ME.UM.uij
  push_cast
  refine hs.trans (le_add_of_nonneg_right (mul_nonneg (by decide) ?_))
  unfold ME.UM.aOK
  split
  ·exact le_rfl
  exact le_max_left _ _
end HE.Iu.NO.Equiv
section
open Ns
open HE.Iu.NO.uez
open jZ
open ucl
namespace HE.Iu
def fmn:Prop:=
 ∀{D:kA}{S:Finset K}{q:ℕ}{f:ubr S q}{j:f.HE}{p:j.Iu}
  {z y:K}{m:K[X]}{s:pX D}{wR:f.abH},
  NO.Equiv.aU0 wR y s->unx s->p.Tt y->p.aW5 z m ->
  p.d z y=0->IsCoprime (p.r y) (p.blC z m) ->
  ∀{T₀ U V:K[X]},uh7 D T₀->IsCoprime (p.r y) T₀ ->
  j.h y=U*V->IsCoprime (p.r y) V->U∣p.r y^98000->U.natDegree<=(p.r y).natDegree ->
  ∀ix:ℕ,uj3 D ix->upa D (p.r y) T₀ U ix
end HE.Iu
end
namespace HE.Iu.NO.Equiv
open unc uez jZ
variable (u:v.Equiv w)
variable {B:K->K[X]}{U V:K[X]}{W:Finset K}
open Ns Ns.ME Ns.ME.UM TK ug2
open ugW (amh VH aum)
local notation "L" => AlgebraicClosure K
variable {A R:K->K[X]}{a b c i l:K}{n:ℕ}{o:L}
local notation "μ" => TK.ι
variable {M:Finset L}{Z₀:Finset I}{E H:Finset K}{G:K[X]}{ρ:K->K}
section
theorem hHd{α:Type}(T:Finset α)(P:α->K->Prop)
 (h:∀i∈T,∀a b,P i a->P i b->a=b):
 ∃F:Finset K,F.card<=T.card/\∀a∉F,∀i∈T,¬P i a:=by
 let w (i:α):K:=if e:∃a,P i a then e.choose else 0
 refine⟨T.image w,Finset.card_image_le,?_⟩
 intro a ha i hi p
 have e:∃a,P i a:=⟨a,p⟩
 exact ha (Finset.mem_image.mpr ⟨i,hi,h i hi _ _ (by simpa only [w,dif_pos e] using e.choose_spec) p⟩)
theorem l2r{α:Type}(T:Finset α)(P:α->K->Prop)(n:ℕ)
 (h:∀i∈T,∃F:Finset K,F.card<=n/\∀a∉F,¬P i a):
 ∃F:Finset K,F.card<=T.card*n/\∀a∉F,∀i∈T,¬P i a:=by
 choose! F small ok using h
 refine⟨T.biUnion F,Finset.card_biUnion_le.trans ?_,?_⟩
 ·exact(Finset.sum_le_sum small).trans (by rw[Finset.sum_const,smul_eq_mul])
 intro a ha i hi
 exact ok i hi a (fun h=>ha (Finset.mem_biUnion.mpr ⟨_,hi,h⟩))
def uzi(x:Pin f w g P Az)(i:I)(a:K):Prop:=
 v.t.eval (BinaryIRSProfile.domain i)≠0 /\
 ∃c:K,upD.val (x.d u.z u.hz.mem).D i c/\u.u3o x i a c
theorem m0X(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B):
 ∃F:Finset K,F.card<=(x.d u.z u.hz.mem).D.n0*5 /\
  ∀a∉F,∀i∈(Finset.univ.filter fun i=>g.k i=0),¬u.uzi x i a:=by
 let d:=x.d u.z u.hz.mem
 unfold kA.n0
 rw[d.orders]
 apply l2r
 intro k hk
 have zero:d.D.k k=0:=by rw[d.orders];exact(Finset.mem_filter.mp hk).2
 obtain⟨T,sz,ok⟩:=upD.few d k
 obtain⟨F,sm,free⟩:=hHd T
  (fun c a=>v.t.eval (BinaryIRSProfile.domain k)≠0/\upD.val d.D k c/\u.u3o x k a c)
  (by
   rintro c _ a b ⟨tn,val,ea⟩ ⟨_,_,eb⟩
   by_contra ne
   have zn:(u.denom u.z).eval (BinaryIRSProfile.domain k)≠0:=by
    rw[denom,eval_mul];exact mul_ne_zero (usH ch.rn k) tn
   have ev:=u.fvh x hq k zn ea eb ne
   rw[ev] at val
   exact mgl d k zero val)
 refine⟨F,sm.trans sz,?_⟩
 rintro a ha ⟨tn,c,hc,ec⟩
 exact free a ha c (ok _ hc) ⟨tn,hc,ec⟩
theorem u4W(x:Pin f w g P Az){s:ℕ}
 (graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) Z₀)
 (real:u.umI A R a i)(hi:i∈H)
 {k:I}(hk:k∈Z₀)(hit:k∈Az a)(free:¬u.uzi x k a):
 (b.d (some (TK.x k))).ugd i=0:=by
 by_cases t:v.t.eval (BinaryIRSProfile.domain k)=0
 ·rw[b.dry _ t,KA.ugd]
  have e:KA.blank.aGm i=∅:=by
   apply Finset.eq_empty_of_forall_notMem
   intro k hk
   exact(Finset.mem_filter.mp hk).2.1
  rw[e,Finset.sum_empty]
 apply KA.bmh
 by_contra! pos
 let Q:=R i*v.t
 let o:=BinaryIRSProfile.domain k
 have n:Q.eval o≠0:=by
  rw[show Q=R i*v.t from rfl,eval_mul]
  exact mul_ne_zero (usH (graph.base _ hi).2.2.1 k) t
 let c:=(A i).eval o/Q.eval o
 have fit:(A i).eval o=c*Q.eval o:=(div_mul_cancel₀ _ n).symm
 have alk:=lNH _ k _ _ _ n fit (graph.graph i hi).1 (pos.trans_le (b.low k hk i hi))
 apply free
 refine⟨t,c,alk,?_⟩
 obtain⟨ha,d,na,ra⟩:=real
 have e:(u.ac3 a).eval o=c*(u.denom a).eval o:=by
  rw[na,denom,ra,mul_assoc,eval_mul,fit]
  change _=c*(d*Q).eval o
  simp only[Q,eval_mul]
  ring
 rw[ac3,eval_add,eval_mul,u.uuh x ha k hit] at e
 change (u.denom u.z).eval o*(u₀ k+a^q*u₁ k)+(v.u u.z a).eval o=c*(u.denom a).eval o at e
 unfold u3o
 change (u.denom a).eval o*c+(v.u u.z a).eval o=(u₀ k+a^q*u₁ k)*(u.denom u.z).eval o
 rw[mul_comm _ c,<-e,add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
end
section
def u5T(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575):
 aJY L box:=by
 have v0:v.V.natDegree<=box.w+((p.r u.z).natDegree+v.t.natDegree+SK v u.z):=by
  rw[bw]
  unfold SK wY
  omega
 exact⟨p.r₀.map μ,p.r₁.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
   2790,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+SK v u.z,
   natDegree_map_le.trans (UG.cT1 u hq).1,natDegree_map_le.trans (UG.cT1 u hq).2,
   natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
   natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem u8q(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575)(ad:u.aiQ B g a):
 let N:=u.u5T hq box bw
 let G:=(UG.gap u a).map μ
 G∣N.jS (μ (a^q))/\IsCoprime G N.u/\IsCoprime G N.v /\
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=by
 intro N G
 have da:UG.gap u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have db:UG.gap u a∣u.ac3 a:=EuclideanDomain.gcd_dvd_right _ _
 have cu:IsCoprime (p.r a) p.r₁:=p.XA.add_mul_right_left (C (a^q))
 refine⟨?_,(cu.of_isCoprime_of_dvd_left da).map (mapRingHom μ),
    ((ad.sr.mul_right ad.st).of_isCoprime_of_dvd_left da).map (mapRingHom μ),?_⟩
 ·have h:=Polynomial.map_dvd μ da
  rw[Iu.r,HE.x,Polynomial.map_add,Polynomial.map_mul,map_C] at h
  exact h
 have eq:N.v*((w.P a).map μ)-N.num (μ (a^q))=(u.ac3 a).map μ:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  change ((p.r u.z*v.t).map μ)*((w.P a).map μ)+
    ((C (u.z^q)*v.V).map μ+C (μ (a^q))*(v.V.map μ))=_
  simp only[ac3,NO.u,HE.x,Polynomial.map_add,Polynomial.map_mul,map_C,add_mul]
 rw[eq]
 exact Polynomial.map_dvd μ db
def hRw(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575):
 aJY L box:={u.u5T hq box bw with m:=1200}
theorem mmZ(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575)(ad:u.aiQ B g a):
 let N:=u.hRw hq box bw
 let G:=(UG.gap u a).map μ
 G∣N.jS (μ (a^q))/\IsCoprime G N.u/\IsCoprime G N.v /\
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=u.u8q hq box bw ad
def f3W(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575):
 aJY L box:={u.u5T hq box bw with m:=2000}
theorem i0Q(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575)(ad:u.aiQ B g a):
 let N:=u.f3W hq box bw
 let G:=(UG.gap u a).map μ
 G∣N.jS (μ (a^q))/\IsCoprime G N.u/\IsCoprime G N.v /\
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=u.u8q hq box bw ad
def f3X(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575):
 aJY L box:={u.u5T hq box bw with m:=320}
theorem i0R(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575)(ad:u.aiQ B g a):
 let N:=u.f3X hq box bw
 let G:=(UG.gap u a).map μ
 G∣N.jS (μ (a^q))/\IsCoprime G N.u/\IsCoprime G N.v /\
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=u.u8q hq box bw ad
def f3Y(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575):
 aJY L box:={u.u5T hq box bw with m:=240}
theorem i0S(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575)(ad:u.aiQ B g a):
 let N:=u.f3Y hq box bw
 let G:=(UG.gap u a).map μ
 G∣N.jS (μ (a^q))/\IsCoprime G N.u/\IsCoprime G N.v /\
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=u.u8q hq box bw ad
def uBF581A(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575):
 aJY L box:={u.u5T hq box bw with m:=2444}
theorem uDLd81A(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575)(ad:u.aiQ B g a):
 let N:=u.uBF581A hq box bw
 let G:=(UG.gap u a).map μ
 G∣N.jS (μ (a^q))/\IsCoprime G N.u/\IsCoprime G N.v /\
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=u.u8q hq box bw ad
def uBF581B(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575):
 aJY L box:={u.u5T hq box bw with m:=1333}
theorem uDLd81B(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575)(ad:u.aiQ B g a):
 let N:=u.uBF581B hq box bw
 let G:=(UG.gap u a).map μ
 G∣N.jS (μ (a^q))/\IsCoprime G N.u/\IsCoprime G N.v /\
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=u.u8q hq box bw ad
def uBF581C(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575):
 aJY L box:={u.u5T hq box bw with m:=2814}
theorem uDLd81C(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575)(ad:u.aiQ B g a):
 let N:=u.uBF581C hq box bw
 let G:=(UG.gap u a).map μ
 G∣N.jS (μ (a^q))/\IsCoprime G N.u/\IsCoprime G N.v /\
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=u.u8q hq box bw ad
def uBF581D(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575):
 aJY L box:={u.u5T hq box bw with m:=1629}
theorem uDLd81D(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575)(ad:u.aiQ B g a):
 let N:=u.uBF581D hq box bw
 let G:=(UG.gap u a).map μ
 G∣N.jS (μ (a^q))/\IsCoprime G N.u/\IsCoprime G N.v /\
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=u.u8q hq box bw ad
def uBF581E(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575):
 aJY L box:={u.u5T hq box bw with m:=222}
theorem uDLd81E(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575)(ad:u.aiQ B g a):
 let N:=u.uBF581E hq box bw
 let G:=(UG.gap u a).map μ
 G∣N.jS (μ (a^q))/\IsCoprime G N.u/\IsCoprime G N.v /\
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=u.u8q hq box bw ad
def uBF581F(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575):
 aJY L box:={u.u5T hq box bw with m:=2814}
theorem uDLd81F(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575)(ad:u.aiQ B g a):
 let N:=u.uBF581F hq box bw
 let G:=(UG.gap u a).map μ
 G∣N.jS (μ (a^q))/\IsCoprime G N.u/\IsCoprime G N.v /\
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=u.u8q hq box bw ad
def uBF581G(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575):
 aJY L box:={u.u5T hq box bw with m:=3555}
theorem uDLd81G(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575)(ad:u.aiQ B g a):
 let N:=u.uBF581G hq box bw
 let G:=(UG.gap u a).map μ
 G∣N.jS (μ (a^q))/\IsCoprime G N.u/\IsCoprime G N.v /\
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=u.u8q hq box bw ad
def uBF581H(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575):
 aJY L box:={u.u5T hq box bw with m:=1629}
theorem uDLd81H(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575)(ad:u.aiQ B g a):
 let N:=u.uBF581H hq box bw
 let G:=(UG.gap u a).map μ
 G∣N.jS (μ (a^q))/\IsCoprime G N.u/\IsCoprime G N.v /\
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=u.u8q hq box bw ad
def uBF581I(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575):
 aJY L box:={u.u5T hq box bw with m:=1}
theorem uDLd81I(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575)(ad:u.aiQ B g a):
 let N:=u.uBF581I hq box bw
 let G:=(UG.gap u a).map μ
 G∣N.jS (μ (a^q))/\IsCoprime G N.u/\IsCoprime G N.v /\
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=u.u8q hq box bw ad
def f3Z(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575):
 aJY L box:={u.u5T hq box bw with m:=2000}
theorem i0T(hq:q=1\/q=2)(box:ug2.Box)(bw:box.w=1048575)(ad:u.aiQ B g a):
 let N:=u.f3Z hq box bw
 let G:=(UG.gap u a).map μ
 G∣N.jS (μ (a^q))/\IsCoprime G N.u/\IsCoprime G N.v /\
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=u.u8q hq box bw ad
theorem u5F(a:K)(x:L)(ok:VH x (p.r a)≠0):
 IsCoprime (X-C x) ((UG.gap u a).map μ):=by
 have h:IsCoprime (X-C x) ((p.r a).map μ):=
  (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (fun h=>ok (dvd_iff_isRoot.mp h))
 exact h.of_isCoprime_of_dvd_right (Polynomial.map_dvd μ (EuclideanDomain.gcd_dvd_left _ _))
theorem mgV(p:j.Iu)(hq:q=1\/q=2)(M:Finset L):
 ∃F:Finset K,F.card<=M.card/\∀a∉F,∀o∈M,VH o (p.r a)≠0:=by
 apply hHd M (fun o a=>VH o (p.r a)=0)
 intro o _ a b ha hb
 by_contra ne
 exact(((amh _ _).mp (p.cxJ hq ne) o).resolve_left (not_not.mpr ha)) hb
theorem u5X(x:Pin f w g P Az)(hq:q=1\/q=2)(ad:u.aiQ B g a)
 (sz:6<=W.card)(i:I)(hi:i∈Nq (x.d u.z u.hz.mem).D v.t):i∈Az a:=by
 have h:=(Finset.mem_filter.mp hi).2
 rw[(x.d u.z u.hz.mem).orders] at h
 have t:i∈UG.GA g (normalize v.t):=by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,?_⟩
  change (normalize v.t).IsRoot _
  rw[<-Polynomial.dvd_iff_isRoot,dvd_normalize_iff,Polynomial.dvd_iff_isRoot]
  exact h.2
 exact(UG.cRh (x.d a ad.good.mem) (UG.att u x hq ad.mem ad.st) i t W sz).1
end
section
theorem mKX{j:K}(ha:a∈u.V)(hi:i∈u.V)
 (tag:u.abB a=u.abB i)(XA:IsCoprime (A j) (R j))
 (pr:∃d:K[X],u.ac3 i=d*A j/\p.r i=d*R j):u.umI A R a j:=by
 obtain⟨d,na,ra⟩:=pr
 have nd:d*R j≠0:=ra ▸ (u.good i hi).rn
 have dn:=left_ne_zero_of_mul nd
 have rn:=right_ne_zero_of_mul nd
 have e:=(u.tags ha hi).mp tag
 rw[denom,denom,ra,na] at e
 have z:u.ac3 a*R j=A j*p.r a:=by
  apply mul_left_cancel₀ (mul_ne_zero dn v.tn)
  linear_combination e
 have dvd:R j∣p.r a:=XA.symm.dvd_of_dvd_mul_left (by rw[<-z];exact dvd_mul_left _ _)
 obtain⟨r,hr⟩:=dvd
 refine⟨ha,r,?_,hr.trans (mul_comm _ _)⟩
 apply mul_right_cancel₀ rn
 rw[z,hr]
 ring
theorem u3m(e:u.umI A R a i):
 (UG.gap u a).natDegree<=(p.r u.z).natDegree /\
 (p.r u.z).natDegree<=(UG.gap u a).natDegree+(R i).natDegree:=by
 obtain⟨ha,d,na,ra⟩:=e
 have n:=(u.good _ ha).rn
 have m:d*R i≠0:=ra ▸ n
 have gc:UG.gap u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have dn:UG.gap u a≠0:=by rintro h;rw[h,zero_dvd_iff] at gc;exact n gc
 have dvd:d∣UG.gap u a:=EuclideanDomain.dvd_gcd ⟨_,ra⟩ ⟨_,na⟩
 rw[u.abl a ha]
 refine⟨natDegree_le_of_dvd gc n,?_⟩
 rw[ra,natDegree_mul (left_ne_zero_of_mul m) (right_ne_zero_of_mul m)]
 exact Nat.add_le_add_right (natDegree_le_of_dvd dvd dn) _
theorem u4O(D:kA)(ad:u.aiQ B g a)(e:u.umI A R a i):
 uff D (u.ac3 a) (u.denom a) v.t⊆uff D (A i) (R i*v.t) v.t:=by
 obtain⟨_,d,na,ra⟩:=e
 intro k hk
 obtain⟨m,w,h⟩:=Finset.mem_filter.mp hk
 have n:=usH (ad.sn.of_isCoprime_of_dvd_left (show d∣p.r a from ⟨_,ra⟩)) k
 refine Finset.mem_filter.mpr ⟨m,w,?_⟩
 rw[denom,na,ra,mul_assoc,eval_mul,eval_mul] at h
 apply mul_left_cancel₀ n
 rw[h]
 ring
def ucJ(g:Model u₀ u₁ q):=Finset.univ.filter fun i=>g.k i=0
theorem umG{a:K}{P:K[X]}{A:Finset I}(d:Hz g a P A):
 (ucJ g).card=d.D.n0:=by unfold kA.n0;rw[d.orders];rfl
private theorem cNI(g:Model u₀ u₁ q)(S:Finset I):((S.filter fun i=>g.k i=0).card)<=(ucJ g).card:=
 Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
private theorem dtl(x:Pin f w g P Az):∀ k∈ucJ g,(x.d u.z u.hz.mem).D.k k=0:=fun k hk=>by
 rw[(x.d u.z u.hz.mem).orders];exact(Finset.mem_filter.mp hk).2
theorem hzl(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:ctq (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.dFu M/\5*(b.bn4 M).W<b.acw M i+5*(11150*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+2790*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.dsC ground graph (x.RG u.z u.hz.mem) pay (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem hzo(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:cts (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.edk M/\5*(b.bng M).W<b.u8b M i+5*(10000*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+2790*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.mjC ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem hzp(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:ctt (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.edl M/\5*(b.bnh M).W<b.u8c M i+5*(9150*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+2790*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.mjD ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem hzq(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:ctu (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.edm M/\5*(b.bni M).W<b.u8d M i+5*(8334*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+2790*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.mjE ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2v(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:cty (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.edp M/\5*(b.bnl M).W<b.u8g M i+5*(10100*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+1200*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.mjH ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem f3G(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:crH (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.dDR M/\5*(b.bmk M).W<b.ce9 M i+5*(10150*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+2000*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.i0E ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem f3H(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:crI (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.dDS M/\5*(b.bml M).W<b.cfa M i+5*(12134*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+320*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.i0F ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem f3I(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:crJ (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.dDT M/\5*(b.bmm M).W<b.cfb M i+5*(11338*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+240*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.i0G ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2v81A(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481A (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.uARL81A M/\5*(b.boxH7481A M).W<b.u8g81A M i+5*(8450*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+2444*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.uDGf81A ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2v81B(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481B (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.uARL81B M/\5*(b.boxH7481B M).W<b.u8g81B M i+5*(9000*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+1333*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.uDGf81B ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2v81C(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481C (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.uARL81C M/\5*(b.boxH7481C M).W<b.u8g81C M i+5*(9400*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+2814*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.uDGf81C ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2v81D(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481D (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.uARL81D M/\5*(b.boxH7481D M).W<b.u8g81D M i+5*(9400*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+1629*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.uDGf81D ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2v81E(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481E (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.uARL81E M/\5*(b.boxH7481E M).W<b.u8g81E M i+5*(10950*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+222*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.uDGf81E ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2v81F(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481F (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.uARL81F M/\5*(b.boxH7481F M).W<b.u8g81F M i+5*(8600*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+2814*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.uDGf81F ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2v81G(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481G (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.uARL81G M/\5*(b.boxH7481G M).W<b.u8g81G M i+5*(9500*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+3555*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.uDGf81G ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2v81H(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481H (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.uARL81H M/\5*(b.boxH7481H M).W<b.u8g81H M i+5*(10800*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+1629*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.uDGf81H ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2v81I(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481I (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.uARL81I M/\5*(b.boxH7481I M).W<b.u8g81I M i+5*(9600*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+1*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.uDGf81I ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem f3J(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:crK (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.dDU M/\5*(b.bmn M).W<b.cfd M i+5*(10500*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+2000*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.i0H ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem hzs(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:ctw (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.edo M/\5*(b.bnk M).W<b.u8f M i+5*(8480*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+2790*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.mjG ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem hzr(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:ctv (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.edn M/\5*(b.bnj M).W<b.u8e M i+5*(10328*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+2790*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.mjF ground graph (x.RG u.z u.hz.mem) pay (dtl u x) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem hzn(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:ctr (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W)(hi:i∈H)(e:u.umI A R a i)
 (no:¬UG.Bill u x U (SK v u.z) a):
 b.edj M/\5*(b.bir M).W<b.acw M i+5*(10000*UG.mass g Az a+
  20000*Df (x.d u.z u.hz.mem).D v.t+2790*(UG.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨kg,deg⟩:=u.u3m e
 refine b.mjB ground graph (x.RG u.z u.hz.mem) pay (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[<-umG d];exact cNI g (Az a)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
end
section
theorem mlN(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(EV:5000000000000000<=W.card)
 (pa:TD.ueG S 84 f.a)(jR:∀z∈S,ubx.ufs u₀ u₁ (Az z))
 (hu:j.h u.z=U*V)(ur:U∣p.r u.z^98000)(hc:IsCoprime (p.r u.z) V)
 (pay:upa (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z)):
 ∃E⊆W,W.card<=E.card+4282671645/\∃(H:Finset K)(A R:K->K[X])(G:K[X])(ρ:K->K),
 ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) (2560+2097152) /\
 ∀a∈E,ρ a∈H/\u.umI A R a (ρ a):=by
 have pick (t:RatK)(h:t∈W.image u.abB):∃y∈W,u.abB y=t:=Finset.mem_image.mp h
 choose! rep sr er using pick
 let ρ:=fun a=>rep (u.abB a)
 let J:=W.image ρ
 have eq (a:K)(ha:a∈W):u.abB (ρ a)=u.abB a:=er _ (Finset.mem_image_of_mem _ ha)
 have sub:J⊆W:=by
  intro b hb
  obtain⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
  exact sr _ (Finset.mem_image_of_mem _ ha)
 have inj:Set.InjOn u.abB J:=by
  intro b hb c hc h
  obtain⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
  obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hc
  rw[eq _ ha,eq _ hm] at h
  exact congrArg rep h
 have sz:6<=J.card:=by
  by_contra! small
  have se:W.image u.abB⊆J.image u.abB:=by
   intro t ht
   obtain⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
   exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem ρ ha,eq _ ha⟩
  have k:=u.eCs (N:=5) x hq jR ch all
    ((Finset.card_le_card se).trans (Finset.card_image_le.trans (by omega)))
  omega
 have d:=u.dDr x hq ch (W:=J) (fun y hy=>all _ (sub hy)) sz inj hu ur hc
   (Di:=2560+2097152) (by
    intro y hy
    have h:=Finset.card_le_univ (u.bx1 x y)
    rw[BinaryIRSProfile.card_index] at h
    omega)
 obtain⟨σ,_⟩:=x.FL u.z u.hz.mem
 have tp:=u.bxG x hq ch
 obtain⟨H,sH,hH,A,R,G,graph,expr,_⟩:=hN4 (x.RG u.z u.hz.mem) tp
   (fun n=>uhr.fwl σ n (u.biY x hq ch.rt) tp (x.RG u.z u.hz.mem)
     (u.uw8 x hq ch.rt pa tp)) d (fun _ _ _ _ ne=>u.dHz hq ch ne)
 let E:=W.filter fun a=>ρ a∈H
 have sE:E⊆W:=Finset.filter_subset _ _
 have aMR:(W\E).image u.abB⊆(J\H).image u.abB:=by
  intro t ht
  obtain⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
  obtain⟨m,n⟩:=Finset.mem_sdiff.mp ha
  exact Finset.mem_image.mpr ⟨ρ a,Finset.mem_sdiff.mpr
    ⟨Finset.mem_image_of_mem ρ m,fun h=>n (Finset.mem_filter.mpr ⟨m,h⟩)⟩,eq _ m⟩
 have cap:((W\E).image u.abB).card<=35080:=by
  apply(Finset.card_le_card aMR).trans
  apply Finset.card_image_le.trans
  rw[Finset.card_sdiff_of_subset sH]
  have:=pay.aoM.1
  omega
 have few:=u.eCs x hq jR ch (fun _ h=>all _ (Finset.mem_sdiff.mp h).1) cap
 rw[Finset.card_sdiff_of_subset sE] at few
 refine⟨E,sE,by omega,H,A,R,G,ρ,graph,?_⟩
 intro a ha
 obtain⟨ma,h⟩:=Finset.mem_filter.mp ha
 exact⟨h,u.mKX (all _ ma).mem (all _ (sub (sH h))).mem
   (eq a ma).symm (graph.XA _ h) (expr _ h)⟩
end
section
private theorem cNK(x:Pin f w g P Az)(hq:q=1\/q=2)(all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 {f₁ f₂:Option L->List L->L[X]}
 (aLH:∀a∈E,b.fw1 f₁ f₂ M (ρ a) (μ (a^q)) ((w.P a).map μ))
 {a:K}(ha:a∈E) :
 b.aNg f₁ f₂ u₀ u₁ M (ρ a) (μ (a^q)) ((w.P a).map μ) ((Az a).filter fun i=>g.k i=0):=by
 have ad:=all _ (sub ha);obtain⟨hi,ex⟩:=real _ ha
 have st:((Az a).filter fun i=>g.k i=0)⊆ucJ g:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
 refine⟨aLH a ha,st,?_,?_⟩
 ·intro i h
  refine⟨?_,u.u4W x graph b ex hi (st h) (Finset.mem_filter.mp h).1 (clear a ha i (st h))⟩
  rw[(x.d u.z u.hz.mem).orders];exact(Finset.mem_filter.mp h).2
 intro i h;apply u14;apply u.uuh x ad.mem
 rcases Finset.mem_union.mp h with l|l
 ·exact(Finset.mem_filter.mp l).1
 exact u.u5X x hq ad sz i l
private theorem cNJ(x:Pin f w g P Az) :
 Disjoint (ucJ g) (ugf (x.d u.z u.hz.mem).D v.t):=by
 refine Finset.disjoint_left.mpr fun i h0 h1=>?_
 have hk0:(x.d u.z u.hz.mem).D.k i=0:=by rw[(x.d u.z u.hz.mem).orders];exact(Finset.mem_filter.mp h0).2
 have hk1:(x.d u.z u.hz.mem).D.k i=1:=(Finset.mem_filter.mp h1).2.1
 omega
private theorem cNG(x:Pin f w g P Az){s:ℕ}
 (graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 {P:I->Prop}
 (pmark:∀ j,(x.d u.z u.hz.mem).D.k j=2\/(v.t.eval (BinaryIRSProfile.domain j)≠0/\((x.d u.z u.hz.mem).D.k j=1\/(x.d u.z u.hz.mem).D.k j=3))->P j)
 {Q:I→ℕ}{N₁ N₂ N₃:ℕ}(qG:N₁<=N₂)(DW:N₁<=N₃)
 (c1:∀ i∈Finset.univ.filter (fun j=>(x.d u.z u.hz.mem).D.k j=1/\v.t.eval (BinaryIRSProfile.domain j)=0),N₂<=Q i)
 (c2:(∀ j∈Finset.univ.filter (fun j=>(x.d u.z u.hz.mem).D.k j=2),P j) -> ∀ i∈Finset.univ.filter (fun j=>(x.d u.z u.hz.mem).D.k j=2),N₁<=Q i)
 (c3:(∀ j∈Finset.univ.filter (fun j=>(x.d u.z u.hz.mem).D.k j=3),P j) -> ∀ i∈Finset.univ.filter (fun j=>(x.d u.z u.hz.mem).D.k j=3),v.t.eval (BinaryIRSProfile.domain i)≠0->N₃<=Q i) :
 ∀ i,i∉ucJ g->i∉ugf (x.d u.z u.hz.mem).D v.t->N₁<=Q i:=by
 intro i h0 h1
 have auZ:(x.d u.z u.hz.mem).D.k i<=3:=x.kcap u.z u.hz.mem i
 have hk0:(x.d u.z u.hz.mem).D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[<-(x.d u.z u.hz.mem).orders];exact h⟩)
 by_cases hk1:(x.d u.z u.hz.mem).D.k i=1
 ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
   by_contra htn;exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
  exact qG.trans (c1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
 by_cases hk2:(x.d u.z u.hz.mem).D.k i=2
 ·exact c2 (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩)
 have hk3:(x.d u.z u.hz.mem).D.k i=3:=by omega
 have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2<=(x.d u.z u.hz.mem).D.k i;omega)
 exact DW.trans (c3 (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
theorem lpT(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:ctq (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.dFu M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.u5T hq (b.bn4 M) rfl
 let p₀:=b.usy f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.bn4 M).T p₀+Fintype.card (auO N.m N.cap (b.bn4 M).w)<Fintype.card (Col (b.bn4 M)):=
   b.utq ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.bn4 M).T<Fintype.card K:=by
  change q*362279250<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.bn4 M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.u8q hq (b.bn4 M) rfl ad
  refine b.mKw ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.hzl x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.bap hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.lXY f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.lX6 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:14100<=20000) (by decide:14100<=20000)
   (fun i h=>HO _ _ _ _ (b.lXy f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.lYm ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.lYe ground f₁ f₂ u₀ u₁ pm i h htn))
theorem lpV(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:cts (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.edk M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.u5T hq (b.bng M) rfl
 let p₀:=b.us0 f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.bng M).T p₀+Fintype.card (auO N.m N.cap (b.bng M).w)<Fintype.card (Col (b.bng M)):=
   b.lK7 ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.bng M).T<Fintype.card K:=by
  change q*364799000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.bng M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.u8q hq (b.bng M) rfl ad
  refine b.mKy ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.hzo x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.jau hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.lX0 f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.lX8 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:12950<=20000) (by decide:12950<=18850)
   (fun i h=>HO _ _ _ _ (b.lXA f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.lXs ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.lYg ground f₁ f₂ u₀ u₁ pm i h htn))
theorem lpW(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:ctt (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.edl M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.u5T hq (b.bnh M) rfl
 let p₀:=b.us1 f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.bnh M).T p₀+Fintype.card (auO N.m N.cap (b.bnh M).w)<Fintype.card (Col (b.bnh M)):=
   b.lK8 ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.bnh M).T<Fintype.card K:=by
  change q*339828630<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.bnh M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.u8q hq (b.bnh M) rfl ad
  refine b.mKz ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.hzp x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.jav hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.lX1 f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.lX9 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:12100<=20000) (by decide:12100<=18000)
   (fun i h=>HO _ _ _ _ (b.lXB f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.lXt ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.lYh ground f₁ f₂ u₀ u₁ pm i h htn))
theorem lpX(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:ctu (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.edm M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.u5T hq (b.bni M) rfl
 let p₀:=b.us2 f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.bni M).T p₀+Fintype.card (auO N.m N.cap (b.bni M).w)<Fintype.card (Col (b.bni M)):=
   b.lK9 ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.bni M).T<Fintype.card K:=by
  change q*340000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.bni M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.u8q hq (b.bni M) rfl ad
  refine b.mKA ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.hzq x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.jaw hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.lX2 f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.lYa ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:11284<=20000) (by decide:11284<=17184)
   (fun i h=>HO _ _ _ _ (b.lYo f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.lXu ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.lYi ground f₁ f₂ u₀ u₁ pm i h htn))
theorem lo9(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:cty (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.edp M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.hRw hq (b.bnl M) rfl
 let p₀:=b.us5 f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.bnl M).T p₀+Fintype.card (auO N.m N.cap (b.bnl M).w)<Fintype.card (Col (b.bnl M)):=
   b.lLc ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.bnl M).T<Fintype.card K:=by
  change q*380000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.bnl M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.mmZ hq (b.bnl M) rfl ad
  refine b.mKD ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.uA2v x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.jaz hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.lX5 f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.lYd ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:11608<=20000) (by decide:11608<=17508)
   (fun i h=>HO _ _ _ _ (b.lYr f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.lXx ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.lYl ground f₁ f₂ u₀ u₁ pm i h htn))
theorem iZC(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:crH (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.dDR M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.f3W hq (b.bmk M) rfl
 let p₀:=b.a9F f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.bmk M).T p₀+Fintype.card (auO N.m N.cap (b.bmk M).w)<Fintype.card (Col (b.bmk M)):=
   b.iZX ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.bmk M).T<Fintype.card K:=by
  change q*339828630<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.bmk M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.i0Q hq (b.bmk M) rfl ad
  refine b.i09 ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.f3G x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.iHe hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.i0f f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.i0j ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:12100<=20000) (by decide:12100<=18000)
   (fun i h=>HO _ _ _ _ (b.i0r f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.i0b ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.i0n ground f₁ f₂ u₀ u₁ pm i h htn))
theorem iZD(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:crI (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.dDS M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.f3X hq (b.bml M) rfl
 let p₀:=b.a9G f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.bml M).T p₀+Fintype.card (auO N.m N.cap (b.bml M).w)<Fintype.card (Col (b.bml M)):=
   b.iZY ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.bml M).T<Fintype.card K:=by
  change q*364799000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.bml M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.i0R hq (b.bml M) rfl ad
  refine b.i1a ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.f3H x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.iHf hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.i0g f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.i0k ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:12950<=20000) (by decide:12950<=18850)
   (fun i h=>HO _ _ _ _ (b.i0s f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.i0c ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.i0o ground f₁ f₂ u₀ u₁ pm i h htn))
theorem iZE(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:crJ (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.dDT M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.f3Y hq (b.bmm M) rfl
 let p₀:=b.a9H f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.bmm M).T p₀+Fintype.card (auO N.m N.cap (b.bmm M).w)<Fintype.card (Col (b.bmm M)):=
   b.iZZ ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.bmm M).T<Fintype.card K:=by
  change q*339828630<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.bmm M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.i0S hq (b.bmm M) rfl ad
  refine b.i1b ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.f3I x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.iHg hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.i0h f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.i0l ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:12100<=20000) (by decide:12100<=18000)
   (fun i h=>HO _ _ _ _ (b.i0t f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.i0d ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.i0p ground f₁ f₂ u₀ u₁ pm i h htn))
theorem uBd081A(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481A (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARL81A M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.uBF581A hq (b.boxH7481A M) rfl
 let p₀:=b.us581A f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.boxH7481A M).T p₀+Fintype.card (auO N.m N.cap (b.boxH7481A M).w)<Fintype.card (Col (b.boxH7481A M)):=
   b.uC9J81A ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH7481A M).T<Fintype.card K:=by
  change q*410000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH7481A M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.uDLd81A hq (b.boxH7481A M) rfl ad
  refine b.uDhP81A ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.uA2v81A x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.payH7481A hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.uCOh81A f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.uCOp81A ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:10700<=20000) (by decide:10700<=15500)
   (fun i h=>HO _ _ _ _ (b.uCPD81A f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.uCO581A ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.uCOx81A ground f₁ f₂ u₀ u₁ pm i h htn))
theorem uBd081B(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481B (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARL81B M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.uBF581B hq (b.boxH7481B M) rfl
 let p₀:=b.us581B f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.boxH7481B M).T p₀+Fintype.card (auO N.m N.cap (b.boxH7481B M).w)<Fintype.card (Col (b.boxH7481B M)):=
   b.uC9J81B ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH7481B M).T<Fintype.card K:=by
  change q*410000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH7481B M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.uDLd81B hq (b.boxH7481B M) rfl ad
  refine b.uDhP81B ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.uA2v81B x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.payH7481B hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.uCOh81B f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.uCOp81B ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:10500<=20000) (by decide:10500<=15300)
   (fun i h=>HO _ _ _ _ (b.uCPD81B f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.uCO581B ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.uCOx81B ground f₁ f₂ u₀ u₁ pm i h htn))
theorem uBd081C(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481C (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARL81C M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.uBF581C hq (b.boxH7481C M) rfl
 let p₀:=b.us581C f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.boxH7481C M).T p₀+Fintype.card (auO N.m N.cap (b.boxH7481C M).w)<Fintype.card (Col (b.boxH7481C M)):=
   b.uC9J81C ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH7481C M).T<Fintype.card K:=by
  change q*410000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH7481C M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.uDLd81C hq (b.boxH7481C M) rfl ad
  refine b.uDhP81C ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.uA2v81C x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.payH7481C hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.uCOh81C f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.uCOp81C ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:11900<=20000) (by decide:11900<=17800)
   (fun i h=>HO _ _ _ _ (b.uCPD81C f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.uCO581C ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.uCOx81C ground f₁ f₂ u₀ u₁ pm i h htn))
theorem uBd081D(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481D (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARL81D M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.uBF581D hq (b.boxH7481D M) rfl
 let p₀:=b.us581D f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.boxH7481D M).T p₀+Fintype.card (auO N.m N.cap (b.boxH7481D M).w)<Fintype.card (Col (b.boxH7481D M)):=
   b.uC9J81D ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH7481D M).T<Fintype.card K:=by
  change q*410000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH7481D M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.uDLd81D hq (b.boxH7481D M) rfl ad
  refine b.uDhP81D ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.uA2v81D x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.payH7481D hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.uCOh81D f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.uCOp81D ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:11100<=20000) (by decide:11100<=17000)
   (fun i h=>HO _ _ _ _ (b.uCPD81D f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.uCO581D ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.uCOx81D ground f₁ f₂ u₀ u₁ pm i h htn))
theorem uBd081E(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481E (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARL81E M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.uBF581E hq (b.boxH7481E M) rfl
 let p₀:=b.us581E f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.boxH7481E M).T p₀+Fintype.card (auO N.m N.cap (b.boxH7481E M).w)<Fintype.card (Col (b.boxH7481E M)):=
   b.uC9J81E ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH7481E M).T<Fintype.card K:=by
  change q*410000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH7481E M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.uDLd81E hq (b.boxH7481E M) rfl ad
  refine b.uDhP81E ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.uA2v81E x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.payH7481E hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.uCOh81E f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.uCOp81E ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:11700<=20000) (by decide:11700<=17600)
   (fun i h=>HO _ _ _ _ (b.uCPD81E f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.uCO581E ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.uCOx81E ground f₁ f₂ u₀ u₁ pm i h htn))
theorem uBd081F(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481F (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARL81F M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.uBF581F hq (b.boxH7481F M) rfl
 let p₀:=b.us581F f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.boxH7481F M).T p₀+Fintype.card (auO N.m N.cap (b.boxH7481F M).w)<Fintype.card (Col (b.boxH7481F M)):=
   b.uC9J81F ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH7481F M).T<Fintype.card K:=by
  change q*410000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH7481F M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.uDLd81F hq (b.boxH7481F M) rfl ad
  refine b.uDhP81F ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.uA2v81F x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.payH7481F hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.uCOh81F f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.uCOp81F ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:11100<=20000) (by decide:11100<=17000)
   (fun i h=>HO _ _ _ _ (b.uCPD81F f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.uCO581F ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.uCOx81F ground f₁ f₂ u₀ u₁ pm i h htn))
theorem uBd081G(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481G (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARL81G M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.uBF581G hq (b.boxH7481G M) rfl
 let p₀:=b.us581G f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.boxH7481G M).T p₀+Fintype.card (auO N.m N.cap (b.boxH7481G M).w)<Fintype.card (Col (b.boxH7481G M)):=
   b.uC9J81G ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH7481G M).T<Fintype.card K:=by
  change q*410000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH7481G M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.uDLd81G hq (b.boxH7481G M) rfl ad
  refine b.uDhP81G ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.uA2v81G x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.payH7481G hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.uCOh81G f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.uCOp81G ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:12500<=20000) (by decide:12500<=18400)
   (fun i h=>HO _ _ _ _ (b.uCPD81G f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.uCO581G ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.uCOx81G ground f₁ f₂ u₀ u₁ pm i h htn))
theorem uBd081H(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481H (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARL81H M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.uBF581H hq (b.boxH7481H M) rfl
 let p₀:=b.us581H f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.boxH7481H M).T p₀+Fintype.card (auO N.m N.cap (b.boxH7481H M).w)<Fintype.card (Col (b.boxH7481H M)):=
   b.uC9J81H ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH7481H M).T<Fintype.card K:=by
  change q*410000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH7481H M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.uDLd81H hq (b.boxH7481H M) rfl ad
  refine b.uDhP81H ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.uA2v81H x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.payH7481H hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.uCOh81H f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.uCOp81H ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:12500<=20000) (by decide:12500<=18400)
   (fun i h=>HO _ _ _ _ (b.uCPD81H f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.uCO581H ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.uCOx81H ground f₁ f₂ u₀ u₁ pm i h htn))
theorem uBd081I(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:AccountH7481I (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARL81I M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.uBF581I hq (b.boxH7481I M) rfl
 let p₀:=b.us581I f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.boxH7481I M).T p₀+Fintype.card (auO N.m N.cap (b.boxH7481I M).w)<Fintype.card (Col (b.boxH7481I M)):=
   b.uC9J81I ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH7481I M).T<Fintype.card K:=by
  change q*410000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH7481I M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.uDLd81I hq (b.boxH7481I M) rfl ad
  refine b.uDhP81I ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.uA2v81I x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.payH7481I hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.uCOh81I f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.uCOp81I ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:13000<=20000) (by decide:13000<=18400)
   (fun i h=>HO _ _ _ _ (b.uCPD81I f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.uCO581I ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.uCOx81I ground f₁ f₂ u₀ u₁ pm i h htn))
theorem iZF(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:crK (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.dDU M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.f3Z hq (b.bmn M) rfl
 let p₀:=b.a9I f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.bmn M).T p₀+Fintype.card (auO N.m N.cap (b.bmn M).w)<Fintype.card (Col (b.bmn M)):=
   b.iZ0 ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.bmn M).T<Fintype.card K:=by
  change q*364799000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.bmn M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.i0T hq (b.bmn M) rfl ad
  refine b.i1c ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.f3J x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.iHh hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.i0i f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.i0m ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:12450<=20000) (by decide:12450<=18350)
   (fun i h=>HO _ _ _ _ (b.i0u f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.i0e ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.i0q ground f₁ f₂ u₀ u₁ pm i h htn))
theorem lpZ(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:ctw (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.edo M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.u5T hq (b.bnk M) rfl
 let p₀:=b.us4 f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.bnk M).T p₀+Fintype.card (auO N.m N.cap (b.bnk M).w)<Fintype.card (Col (b.bnk M)):=
   b.lLb ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.bnk M).T<Fintype.card K:=by
  change q*381586166<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.bnk M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.u8q hq (b.bnk M) rfl ad
  refine b.mKC ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.hzs x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.jay hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.lX4 f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.lYc ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:11430<=20000) (by decide:11430<=17330)
   (fun i h=>HO _ _ _ _ (b.lYq f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.lXw ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.lYk ground f₁ f₂ u₀ u₁ pm i h htn))
theorem lpY(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:ctv (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.edn M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.u5T hq (b.bnj M) rfl
 let p₀:=b.us3 f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.bnj M).T p₀+Fintype.card (auO N.m N.cap (b.bnj M).w)<Fintype.card (Col (b.bnj M)):=
   b.lLa ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.bnj M).T<Fintype.card K:=by
  change q*340000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.bnj M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.u8q hq (b.bnj M) rfl ad
  refine b.mKB ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.hzr x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.jax hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.lX3 f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.lYb ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:13278<=20000) (by decide:13278<=19178)
   (fun i h=>HO _ _ _ _ (b.lYp f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.lXv ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.lYj ground f₁ f₂ u₀ u₁ pm i h htn))
theorem lpU(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (pay:ctr (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 {s:ℕ}(graph:ME (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (SK v u.z) s)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) (ucJ g))
 (ground:atu M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(sub:E⊆W)
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a)
 (aGu:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.edj M)(EV:1000000000<=E.card):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain⟨f₁,f₂,pmark,aLH⟩:=u.u5D x hq ch all sz b real aGu
 let N:=u.u5T hq (b.bir M) rfl
 let p₀:=b.usz f₁ f₂ u₀ u₁ M
 have b1Q:ug2.aqR (b.bir M).T p₀+Fintype.card (auO N.m N.cap (b.bir M).w)<Fintype.card (Col (b.bir M)):=
   b.lK5 ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.bir M).T<Fintype.card K:=by
  dsimp only[bir,ug2.u6h]
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.bir M)->L)(ok:aq9 p₀ c)(aiJ:ug2.aiJ c N.matrix)(a:K)(ha:a∈E):
   azY c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain⟨hi,ex⟩:=real _ ha
  have ck:=cNK u x hq all sz graph b real sub clear aLH ha
  rw[<-(x.d a ad.good.mem).message,<-x.msg a ad.good.mem]
  obtain⟨jS,cu,cv,gap⟩:=u.u8q hq (b.bir M) rfl ad
  refine b.mKx ground f₁ f₂ u₀ u₁ N rfl ck ok aiJ ((UG.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) jS cu cv gap
   (fun o ho=>u.u5F a o (aGu a ha o ho)) ?_
  rw[natDegree_map]
  exact(u.hzn x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain⟨Q,n,deg,ht,wt,van,HO⟩:=ug2.gate p₀ N q (by omega) b1Q size E P hit
 have ckf:=cNJ u x
 refine b.jat hq room (ucJ g) (umG d) ckf n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact HO _ _ _ _ (b.lXZ f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain⟨k,hk,hj⟩:=b.lX7 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (HO _ _ _ _ hj)
 ·exact cNG u x graph pmark (by decide:14100<=20000) (by decide:14100<=20000)
   (fun i h=>HO _ _ _ _ (b.lXz f₁ f₂ u₀ u₁ i h))
   (fun pm i h=>HO _ _ _ _ (b.lYn ground f₁ f₂ u₀ u₁ pm i h))
   (fun pm i h htn=>HO _ _ _ _ (b.lYf ground f₁ f₂ u₀ u₁ pm i h htn))
end
section
theorem lvH(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (all:∀y∈W,u.aiQ B g y)
 (pa:TD.ueG S 84 f.a)(jR:∀z∈S,ubx.ufs u₀ u₁ (Az z))
 (hu:j.h u.z=U*V)(ur:U∣p.r u.z^98000)(hc:IsCoprime (p.r u.z) V)
 (pay:upa (x.d u.z u.hz.mem).D (p.r u.z) v.t U (SK v u.z))
 (no:∀a∈W,¬UG.Bill u x U (SK v u.z) a):
 ∃E⊆W,W.card<=E.card+5000000000000000/\PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 by_cases EV:5000000000000000<=W.card
 case neg=>exact⟨W,Finset.Subset.refl _,by omega,uwE (by omega)⟩
 have sz:6<=W.card:=by omega
 obtain⟨T,sub,szT,H,A,R,G,ρ,graph,real⟩:=u.mlN x hq ch all EV pa jR hu ur hc pay
 let d:=x.d u.z u.hz.mem
 have ct:=x.RG u.z u.hz.mem
 obtain⟨ha,hb⟩:=u.gy3 x ch
 have lim:=pay.aoM.1
 have few:=pay.aoM.2
 obtain⟨b⟩:=graph.dG9 ct (x.kcap u.z u.hz.mem)
   (ME.fti ct (by omega) ha hb) (ucJ g)
   (by intro i hi;rw[d.orders];exact(Finset.mem_filter.mp hi).2)
 obtain⟨M,ground⟩:=ME.ground (D:=d.D) (U:=H) (P:=A) (S:=R)
  (r:=p.r u.z) (t:=v.t) (u:=U) (g:=G)
 obtain⟨a,h⟩:=Finset.card_pos.mp (show 0<T.card by omega)
 have ready:(b.uks M).card<=200000000 /\ ∀E:Finset K,E⊆T ->
    (∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0) ->
    (∀a∈E,∀i∈ucJ g,¬u.uzi x i a)->1000000000<=E.card ->
    PC u₀ u₁ q E P Az (4580000000000000000*q):=by
  rcases pay.mG5 graph.tn (ugW.ljq ct (u.bxG x hq ch)) with ac|ac|ac|ac|ac|ac|ac|ac|ac|ac|ac|ac|ac|ac|ac|ac|ac|ac|ac|ac|ac
  ·have room:=(u.hzl x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.lge M room,fun E sE aGu clear bigE=>
     u.lpT x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.hzo x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.lg5 M room,fun E sE aGu clear bigE=>
     u.lpV x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.hzn x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.lgf M room,fun E sE aGu clear bigE=>
     u.lpU x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.hzp x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.lg6 M room,fun E sE aGu clear bigE=>
     u.lpW x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.hzq x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.lg7 M room,fun E sE aGu clear bigE=>
     u.lpX x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.hzr x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.lg8 M room,fun E sE aGu clear bigE=>
     u.lpY x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.hzs x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.lg9 M room,fun E sE aGu clear bigE=>
     u.lpZ x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.uA2v x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.lha M room,fun E sE aGu clear bigE=>
     u.lo9 x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.f3G x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.iZn M room,fun E sE aGu clear bigE=>
     u.iZC x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.f3H x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.iZo M room,fun E sE aGu clear bigE=>
     u.iZD x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.f3I x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.iZp M room,fun E sE aGu clear bigE=>
     u.iZE x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.uA2v81A x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.uBTF81A M room,fun E sE aGu clear bigE=>
     u.uBd081A x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.uA2v81B x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.uBTF81B M room,fun E sE aGu clear bigE=>
     u.uBd081B x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.uA2v81C x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.uBTF81C M room,fun E sE aGu clear bigE=>
     u.uBd081C x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.uA2v81D x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.uBTF81D M room,fun E sE aGu clear bigE=>
     u.uBd081D x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.uA2v81E x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.uBTF81E M room,fun E sE aGu clear bigE=>
     u.uBd081E x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.uA2v81F x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.uBTF81F M room,fun E sE aGu clear bigE=>
     u.uBd081F x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.uA2v81G x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.uBTF81G M room,fun E sE aGu clear bigE=>
     u.uBd081G x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.uA2v81H x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.uBTF81H M room,fun E sE aGu clear bigE=>
     u.uBd081H x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.uA2v81I x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.uBTF81I M room,fun E sE aGu clear bigE=>
     u.uBd081I x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
  ·have room:=(u.f3J x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact⟨b.iZq M room,fun E sE aGu clear bigE=>
     u.iZF x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no aGu clear room bigE⟩
 obtain⟨small,finish⟩:=ready
 obtain⟨F,hF,free⟩:=u.m0X x hq ch
 obtain⟨J,hJ,clear⟩:=mgV p hq (b.uks M)
 let E:=T\(F∪J)
 have bx1:T.card<=E.card+(F∪J).card:=by
  have:=Finset.card_le_card (show T⊆E∪(F∪J) by
   intro a ha
   by_cases h:a∈F∪J
   ·exact Finset.mem_union_right _ h
   exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,h⟩))
  exact this.trans (Finset.card_union_le _ _)
 have both:=Finset.card_union_le F J
 have sE:E⊆T:=Finset.sdiff_subset
 refine⟨E,sE.trans sub,by omega,?_⟩
 refine finish E sE ?_ ?_ (by omega)
 ·intro a ha
  exact clear a (fun h=>(Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ h))
 intro a ha
 exact free a (fun h=>(Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ h))
end
end HE.Iu.NO.Equiv
namespace HE.Iu.NO.Equiv
open unc uez jZ Ns
variable (u:v.Equiv w)
variable {B:K->K[X]}{U V:K[X]}{W:Finset K}
theorem lSr{y:K}(hy:y∈u.V):
  (UG.gap u y).natDegree<=(p.r u.z).natDegree:=by
 rw[u.abl y hy]
 exact natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) (u.good _ hy).rn
theorem ma9(MS:dhd)(finance:HE.Iu.fmn)
  (x:Pin f w g P Az)(hq:q=1\/q=2)(win:Xo g)(ch:aly u g B)
  (gap52:∀z∈W,udD.G_val g.WF g.k (Az z)<86001)
  (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)(side:giM x p B)
  (pa:TD.ueG S 84 f.a)(jR:∀z∈S,ubx.ufs u₀ u₁ (Az z)):
  ∃E⊆W,PC u₀ u₁ q E P Az (4580000000000000000*q) /\
   ∃A⊆W\E,W.card<=A.card+E.card+1335000000000000000 /\
    (A.image u.abB).card<=90000010000:=by
 obtain⟨U,V,hu,ur0,hc⟩:=bzp (p.r u.z) (j.h u.z) (j.hn u.z u.hz.mem) _ u.hz.hw
 obtain⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< W.card)
 have a:=all y hy
 obtain⟨s,t⟩:=side.1 u.z u.hz.mem
 obtain⟨m,sp,bt⟩:=side.2 y a.good
 have b:aU0 w u.z s:=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
 have c:IsCoprime (p.r u.z) (p.blC y m):=bt ▸ a.rb
 have flat:p.d y u.z=0:=by
  unfold HE.Iu.d
  rw[mul_comm]
  exact u.flat y a.mem
 have H:=uez.cxN u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
 have ur:U∣p.r u.z^98000:=dvd_trans (u.u9C x ch (all y hy) hu ur0) (dvd_pow_self _ (by decide))
 have degree:=natDegree_le_of_dvd (u.u9C x ch (all y hy) hu ur0) u.hz.rn
 have led:=finance b t u.hz sp flat c (u.bxG x hq ch) ch.rt hu hc ur degree _ H
 let M:=W.filter (UG.Bill u x U (SK v u.z))
 have sm:M⊆W:=Finset.filter_subset _ _
 have kO:∀z∈M,UG.Bill u x U (SK v u.z) z:=fun y h=>(Finset.mem_filter.mp h).2
 have no:∀z∈W\M,¬UG.Bill u x U (SK v u.z) z:=by
  intro z hz e
  obtain⟨m,n⟩:=Finset.mem_sdiff.mp hz
  exact n (Finset.mem_filter.mpr ⟨m,e⟩)
 obtain⟨E,aQK,sizeE,pay⟩:=u.lvH x hq ch (fun _ h=>all _ (Finset.mem_sdiff.mp h).1)
   pa jR hu ur hc led no
 have subM:M⊆W\E:=by
  intro z h
  exact Finset.mem_sdiff.mpr ⟨sm h,fun e=>(Finset.mem_sdiff.mp (aQK e)).2 h⟩
 rw[Finset.card_sdiff_of_subset sm] at sizeE
 have aw:∀z∈M,u.aiQ B g z:=fun _ h=>all _ (sm h)
 have diag:let D:=(x.d u.z u.hz.mem).D
   uz2 (TK.H D) D.n0 D.n1 D.n3 (3*((p.r u.z).natDegree+v.t.natDegree+SK v u.z)+2*(2560+D.n0+Df D v.t)):=by
  have small:=t.1.uu3.2.1
  have few:=t.1.dzi
  have aJH:=ulf (x.d u.z u.hz.mem).D (u.bxG x hq ch).tn
  have room:=led.aoM.1
  obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,guard79,_⟩:=t.1
  have sh79:=guard79.short41b
  simp only[ucl.pU] at sh79
  refine u9h.lZq (wf:=(x.d u.z u.hz.mem).D.W_F) ?_ small few aJH room
  exact_mod_cast sh79
 have smallCount:(x.d u.z u.hz.mem).D.n0+(x.d u.z u.hz.mem).D.n1+
    (x.d u.z u.hz.mem).D.n3<=42000:=by
  have small:=t.1.uu3.2.1
  have few:=t.1.dzi
  omega
 have first:∀Lw⊆M,Set.InjOn u.abB Lw->Lw.card<=203400000000000000:=by
  intro Lw sub inj
  by_cases EV:6<=Lw.card
  ·exact(u.hK2 x hq ch pa (fun _ h=>aw _ (sub h)) EV inj hu ur hc (by have:=led.aoM.1;omega) diag
    (by
     have small:=t.1.uu3.2.1
     have few:=t.1.dzi
     dsimp only
     intro l c _ hi
     clear*-small few hi
     omega)
    515 (by decide) (by
     have small:=t.1.uu3.2.1
     have few:=t.1.dzi
     dsimp only;clear*-small few;omega)
    (fun _ h=>kO _ (sub h))).trans (by
     unfold aik
     rw[if_pos smallCount]
     decide)
  omega
 obtain⟨A,sa,sn,im⟩:=hGu 0 (by decide) MS x hq u ch M aw jR (fun y h=>gap52 y (sm h)) first
 exact⟨E,aQK.trans Finset.sdiff_subset,pay,A,sa.trans subM,by omega,im⟩
private theorem nWl{α β:Type} [DecidableEq α] [DecidableEq β]
  (W:Finset α)(tag:α→β)(gap mass:α→ℕ)(n:ℕ)(hn:n<=14125)(bound:∀y∈W,mass y<=n):
  ∃U⊆W,(∀y∈U,eem W tag gap mass n (mass y) (gap y)) /\
     ((W\U).image tag).card<=116000000000000:=by
 let U:=W.filter fun y=>eem W tag gap mass n (mass y) (gap y)
 refine⟨U,Finset.filter_subset _ _,fun _ h=>(Finset.mem_filter.mp h).2,?_⟩
 let tF (m:ℕ):=if n<1285 then m else m/11
 let H (i:ℕ):=(W\U).filter fun y=>tF (mass y)=i
 have small (i:ℕ)(hi:i∈Finset.range 1285):((H i).image tag).card<=90000010000:=by
  by_contra! hm
  obtain⟨y,hy,le⟩:=Finset.exists_min_image (H i) gap
   (Finset.card_pos.mp (lt_of_lt_of_le (lt_trans (by decide) hm) Finset.card_image_le))
  obtain⟨hy,eq⟩:=Finset.mem_filter.mp hy
  obtain⟨hw,nu⟩:=Finset.mem_sdiff.mp hy
  apply nu
  refine Finset.mem_filter.mpr ⟨hw,H i,(Finset.filter_subset _ _).trans Finset.sdiff_subset,hm,le,?_⟩
  intro z hz
  have he:tF (mass z)=i:=(Finset.mem_filter.mp hz).2
  by_cases a4M:n<1285
  ·simp only[tF,if_pos a4M] at eq he
   omega
  simp only[tF,if_neg a4M] at eq he
  omega
 have sub:(W\U).image tag⊆(Finset.range 1285).biUnion fun i=>(H i).image tag:=by
  intro v hv
  obtain⟨y,hy,rfl⟩:=Finset.mem_image.mp hv
  have:=bound y (Finset.mem_sdiff.mp hy).1
  exact Finset.mem_biUnion.mpr ⟨tF (mass y),Finset.mem_range.mpr (by unfold tF;split<;>omega),
   Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy,rfl⟩)⟩
 have up:=Finset.sum_le_sum small
 rw[Finset.sum_const,Finset.card_range,smul_eq_mul] at up
 exact(Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (up.trans (by decide)))
private theorem nRE{α β:Type} [DecidableEq α] [DecidableEq β]
  {M R:Finset α}{tag:α→β}(small:(R.image tag).card<=116000000000000)
  (first:∀A⊆M,Set.InjOn tag A->A.card<=208000000000000000):
  ∀A⊆M∪R,Set.InjOn tag A->A.card<=208116000000000000:=by
 intro A sub inj
 have h:=first (A∩M) Finset.inter_subset_right
  (fun _ hx _ hy=>inj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1)
 have rs:A\M⊆R:=by
  intro y hy
  obtain⟨ay,my⟩:=Finset.mem_sdiff.mp hy
  exact(Finset.mem_union.mp (sub ay)).resolve_left my
 have ir:Set.InjOn tag ↑(A\M):=fun _ hx _ hy=>inj (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
 have b:(A\M).card<=116000000000000:=by
  rw[<-Finset.card_image_of_injOn ir]
  exact(Finset.card_le_card (Finset.image_mono tag rs)).trans small
 have:=Finset.card_inter_add_card_sdiff A M
 omega
private theorem nTX{α β:Type} [DecidableEq α] [DecidableEq β]
  {M E U W:Finset α}{tag:α→β}(incl:U⊆W)(inclE:E⊆U)(inclM:M⊆U\E)
  (size:U.card<=M.card+E.card+200000000000)
  (small:((W\U).image tag).card<=116000000000000)
  (first:∀A⊆M,Set.InjOn tag A->A.card<=208000000000000000):
  ∃joined⊆W\E,W.card<=joined.card+E.card+200000000000 /\
   ∀A⊆joined,Set.InjOn tag A->A.card<=208116000000000000:=by
 refine⟨M∪(W\U),?_,?_,nRE small first⟩
 ·intro y hy
  rcases Finset.mem_union.mp hy with a|a
  ·obtain⟨b,c⟩:=Finset.mem_sdiff.mp (inclM a)
   exact Finset.mem_sdiff.mpr ⟨incl b,c⟩
  ·obtain⟨b,c⟩:=Finset.mem_sdiff.mp a
   exact Finset.mem_sdiff.mpr ⟨b,fun e=>c (inclE e)⟩
 ·have dis:Disjoint M (W\U):=Finset.disjoint_left.mpr fun _ a b=>
   (Finset.mem_sdiff.mp b).2 (Finset.mem_sdiff.mp (inclM a)).1
  rw[Finset.card_union_of_disjoint dis]
  have:=Finset.card_sdiff_add_card_eq_card incl
  omega
private theorem nr5{n a e j:ℕ}(h:n<=j+e+200000000000)
 (k:j<=max (1330000000000000000+2*4716000000000000) (a+1307400000000000000+6*4716000000000000)):
 n<=e+max 1339500000000000000 (a+1336000000000000000):=by omega
theorem ma8(MS:dhd)
  (x:Pin f w g P Az)(hq:q=1\/q=2)(win:Xo g)(ch:aly u g B)
  (gap52:∀z∈W,udD.G_val g.WF g.k (Az z)<86001)
  (all:∀y∈W,u.aiQ B g y)(sz:6<=W.card)(side:flU x p B)
  (pa:TD.ueG S 84 f.a)(jR:∀z∈S,ubx.ufs u₀ u₁ (Az z)):
  ∃E⊆W,PC u₀ u₁ q E P Az (4580000000000000000*q) /\
   ∃A⊆W\E,W.card<=E.card+max 1339500000000000000 (A.card+1336000000000000000) /\
    (A.image u.abB).card<=90000010000:=by
 by_cases many:90000010000<(W.image u.abB).card
 case neg=>
  refine⟨∅,Finset.empty_subset _,?_,W,by simp,by omega,le_of_not_gt many⟩
  exact⟨∅,0,fun _=>∅,fun _=>0,fun i=>Fin.elim0 i,Finset.empty_subset _,fun i=>Fin.elim0 i,by simp⟩
 obtain⟨U,V,hu,ur0,hc⟩:=bzp (p.r u.z) (j.h u.z) (j.hn u.z u.hz.mem) _ u.hz.hw
 have wh:g.WF<=5625471:=by
  obtain⟨_,input⟩:=side.1 u.z u.hz.mem
  have gg:=(input.narrow).1
  rw[(x.d u.z u.hz.mem).weight] at gg
  omega
 obtain⟨y,hy⟩:=Finset.card_pos.mp (by omega:0<W.card)
 have ur:U∣p.r u.z^98000:=dvd_trans (u.u9C x ch (all y hy) hu ur0) (dvd_pow_self _ (by decide))
 obtain⟨sm,lo,cvu,diag,cheap,led⟩:=u.lgX x hq ch all sz wh side pa hu ur hc gap52
 let d:=x.d u.z u.hz.mem
 have cap:∀i,g.k i<=3:=fun i=>by rw[<-d.orders];exact x.kcap u.z u.hz.mem i
 have bound (y:K)(_:y∈W):UG.mass g Az y<=d.D.n0:=
  (UG.bmG (g:=g) (y:=y) Az).trans (ucg.ueQ d cap).1.ge
 obtain⟨Low,lowSub,lowCut,small⟩:=nWl W u.abB (fun y=>(UG.gap u y).natDegree)
  (UG.mass g Az) d.D.n0 ((Nat.le_add_right _ _).trans lo) bound
 obtain⟨E,aQK,M,subM,ms,pay,kO⟩:=UG.mFW u x led hq win wh
  (fun y h=>⟨u.lSr (all y (lowSub h)).mem,lowCut y h⟩)
  (fun y h=>gap52 y (lowSub h)) (fun y h=>all y (lowSub h)) pa rfl lowSub
 have mW:M⊆W:=subM.trans (Finset.sdiff_subset.trans lowSub)
 have first:∀Lw⊆M,Set.InjOn u.abB Lw->Lw.card<=208000000000000000:=by
  intro Lw sub inj
  by_cases EV:6<=Lw.card
  ·exact(u.hK2 x hq ch pa (fun _ h=>all _ (mW (sub h))) EV inj hu ur hc
      cvu diag cheap (Ew.Ns.ME.UM.aCC (x.d u.z u.hz.mem).D) (by unfold Ew.Ns.ME.UM.aCC;split<;>decide) (fun _=>le_rfl) (fun _ h=>kO _ (sub h))).trans
      (by unfold aik;split_ifs<;>decide)
  omega
 obtain⟨joined,sy,ny,iy⟩:=nTX lowSub aQK subM ms small first
 have yW:joined⊆W:=sy.trans Finset.sdiff_subset
 obtain⟨A,sa,sn,im⟩:=hGu 4716000000000000 (by decide) MS x hq u ch joined (fun _ h=>all _ (yW h)) jR (fun y h=>gap52 y (yW h)) iy
 exact⟨E,aQK.trans lowSub,pay,A,sa.trans sy,nr5 ny sn,im⟩
end HE.Iu.NO.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFourthPrSelect48
section UnitGroupOfFourthPrMain47
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl lY Fl ubQ
open jZ u50 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
open sY (denominator)
open Ew.Ns (upa)
set_option maxHeartbeats 2000000
open ub2 ub2.ubr ub2.ubr.HE.Iu.NO.uez
theorem hBz[ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69](jS T₀ U:K[X])(cn:jS≠0)(tn:T₀≠0)(un:U≠0)
  (input:aeF A r)
  (low:D.n0+D.n1<=20272)
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=320796000+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=324779000+1145*(D.n3:ℤ))
  (fitCase:(aku (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ)/\(((aei (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ)\/T60.u9Z A B r) /\ ¬T60.uoJ A B r)\/T60.uoJ A B r)))
  (extra65:Xu (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ))
  (jR:¬ujH D)(zero:A.ag5 B=0)(as4:∀data:A.OR B r,um0 data jS (T₀^2*U) T₀)
  (degree:U.natDegree<=jS.natDegree)
  (ix sl:ℕ)(e:uj3 D ix)(si:sl<=ix)
  (ht:(denominator (D.gj 2)).natDegree+4*T₀.natDegree<=(D.gj 2).natDegree)
  (ha:(D.gj 2).natDegree+4*ix+sl+5242874<=D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+sl+2+5242874<=2097152+D.W_F)
  (hm:jO (PE p q r)+4*(ix:ℤ)+(sl:ℤ)+5<=2*((D.W_F:ℤ)-5242874))
  (tail:1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(Ef.HV D:ℤ)<297493000000)
  :
  upa D jS T₀ U ix:=by
 have no:¬ a8B (pU A B r)
   ((denominator (D.gj 2)).natDegree:ℚ):=by
  intro obj
  apply jR
  unfold a8B akU akT uhL at obj
  simp only[pU] at obj
  unfold ujH
  rcases obj with h₁ | h₂ | h₃
  ·left
   apply(Int.cast_le (R:=ℚ)).mp
   push_cast at h₁ ⊢
   linarith only[h₁]
  ·right;left
   apply(Int.cast_le (R:=ℚ)).mp
   push_cast at h₂ ⊢
   linarith only[h₂]
  ·iterate 10 right
   left
   apply(Int.cast_le (R:=ℚ)).mp
   push_cast at h₃ ⊢
   linarith only[h₃]
 obtain⟨fit65,path69⟩:=fitCase
 have cheap:uhL (pU A B r)
   ((denominator (D.gj 2)).natDegree:ℚ)<295074 :=
  lt_of_not_ge (fun g=>no (Or.inr (Or.inr g)))
 obtain⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=djF (A:=A) (B:=B) (r:=r)
 have hshort:let x:=pU A B r
        1000*x 1+1300*(2*x 4+x 5)<=320796000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[pU]
  push_cast at c ⊢
  exact c
 have htight:let x:=pU A B r
        1000*x 1+1317*(x 4+x 5)<=324779000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[pU]
  push_cast at c ⊢
  exact c
 have core:axw (pU A B r) ((denominator (D.gj 2)).natDegree:ℚ):=
  ⟨rows,hz,hshort,htight,cheap,lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
   lt_of_not_ge (fun h=>no (Or.inl h))⟩
 have ta:al5.eDd (pU A B r)
   ((denominator (D.gj 2)).natDegree:ℚ) (Ef.HV D):=by
  refine⟨by positivity,?_⟩
  have c:=Int.cast_lt (R:=ℚ).mpr tail
  simp only[pU]
  push_cast at c ⊢
  exact c
 have mv:ay8 (pU A B r) ((denominator (D.gj 2)).natDegree:ℚ)
   (Ef.HV D) jS.natDegree T₀.natDegree U.natDegree ix sl (Ew.Ns.ukt D jS T₀ U):=
  ⟨core,ta,l55 e data input,by positivity,by positivity,by positivity,
   by positivity,by exact_mod_cast si,
   by simp only[pU];exact_mod_cast ht,
   by simp only[pU];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr ha;push_cast at xx;linarith only[xx],
   by simp only[pU];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr hb;push_cast at xx;linarith only[xx],
   by simp only[pU];have xx:=Int.cast_le (R:=ℚ) |>.mpr hm;push_cast at xx ⊢;exact xx,
   by positivity,by unfold Ew.Ns.ukt;exact_mod_cast Nat.le_add_left (U.natDegree+9*T₀.natDegree) (aK8 D jS T₀ U),
   ProximityPrize.SubmissionBinaryLower.ucl.fx3 data input⟩
 have cross3:1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)<285150000000:=by
  by_contra! h
  apply jR
  unfold ujH
  iterate 3 right
  left
  have ee:=Int.natCast_nonneg (Ef.HV D)
  linarith only[h,ee]
 have spend:aS2 ((pU A B r) 1) ((pU A B r) 4)
   ((pU A B r) 5) ((pU A B r) 6)
   jS.natDegree T₀.natDegree U.natDegree ix (Ew.Ns.ukt D jS T₀ U) (ubQ.ukG T₀) (ubQ.aWX D jS (T₀^2*U) T₀):=by
  rcases path69 with ⟨fitFull,nb⟩|hp
  ·obtain⟨cor,extra⟩:=(hTH jS (T₀^2*U) T₀ tn cn (mul_ne_zero (pow_ne_zero _ tn) un) as4 input zero nb short39 tight42 extra65 (by by_contra h;exact jR (eeE A B r h))).resolve_left no
   rw[natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at extra
   push_cast at extra
   apply aS2.monoBack (back:=(ujD D jS (T₀^2*U):ℚ)) (by
     apply Nat.cast_le.mpr
     unfold Ew.Ns.ukt aK8
     omega)
   have special73 (FL:T60.u9Z A B r) :
       Price72 ((pU A B r) 1) ((pU A B r) 4)
        ((pU A B r) 5) ((pU A B r) 6)
        jS.natDegree T₀.natDegree U.natDegree ix (ujD D jS (T₀^2*U):ℚ) (ubQ.ukG T₀):=by
    have sp73:=FL.2.2 jS (T₀^2*U) T₀ tn cn (mul_ne_zero (pow_ne_zero _ tn) un) as4
    dsimp only at sp73
    rw[natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at sp73
    push_cast at sp73
    have free (d:A.OR B r):um0 d 1 1 1:=by
     intro x m kind site pr
     left
     simp[ji]
    have ws:=FL.2.2 1 1 1 one_ne_zero one_ne_zero one_ne_zero free
    dsimp only at ws
    simp only[natDegree_one,Nat.cast_zero,ubQ.ukG,Nat.zero_sub,mul_zero] at ws
    have mv':=mv.fE5 cor (raw:=(ujD D jS (T₀^2*U):ℚ)) (by positivity)
    exact hV9 (dsu input zero) extra65 (eDb (dsu input zero) extra65 mv'.core.uii FL.1 FL.2.1 ws)
     mv' (by exact_mod_cast degree) (by positivity)
     (by exact_mod_cast (show ubQ.ukG T₀<=50*T₀.natDegree by unfold ubQ.ukG;omega))
     FL.1 FL.2.1 sp73
   rcases fitFull with fitFull|FL
   ·rcases extra with extra|FL
    ·exact mGZ (x:=pU A B r) (lI:=ubQ.ukG T₀)
       (z:=((denominator (D.gj 2)).natDegree:ℚ))
       (dsu input zero) extra65 fitFull (by simp only[pU];exact_mod_cast low)
       (by simp only[pU];exact_mod_cast cross3) (mv.fE5 cor (by positivity)) (by exact_mod_cast degree) (by positivity) (by
         exact_mod_cast (show ubQ.ukG T₀<=50*T₀.natDegree by unfold ubQ.ukG;omega)) (by positivity)
       (by simp only[pU]
           exact_mod_cast (show ubQ.aWX D jS (T₀^2*U) T₀≤D.n1 by
             unfold ubQ.aWX kA.n1
             apply Finset.card_le_card
             intro i hi
             exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩)) extra
    exact Price72.aq4 (by positivity) (special73 FL)
   exact Price72.aq4 (by positivity) (special73 FL)
  ·have pay:=hp jS (T₀^2*U) T₀ tn cn (mul_ne_zero (pow_ne_zero _ tn) un) as4
   rw[natDegree_mul (pow_ne_zero 2 tn) un,natDegree_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at pay
   apply Price72.aq4 (by positivity)
   apply Price72.fmA (by positivity)
   exact T60.MoveProof69.MS extra65 fit65 mv (by exact_mod_cast degree) pay (by
     apply Nat.cast_le.mpr
     unfold Ew.Ns.ukt aK8
     omega)
 refine⟨?_,?_,?_,?_,?_⟩
 ·simp only[pU,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] at spend
  exact spend
 ·simpa only [pU] using fit65.aoy
 ·simpa only [pU] using fit65.low
 ·simpa only [pU,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] using fit65.range
 ·have hsz:=fit65.size
  simp only[pU,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] at hsz
  have hle:((denominator (D.gj 2)).natDegree:ℚ)+4*(ix:ℚ)+5242874<=D.W_F:=by
   exact_mod_cast (show (denominator (D.gj 2)).natDegree+4*ix+5242874<=D.W_F by omega)
  linarith only[hsz,hle]
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
section
set_option maxHeartbeats 900000
open Ew.Ns (upa u9v)
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace HE
variable {f}(j:f.HE)
namespace Iu
variable {j}(p:j.Iu)
open ucl ucl.u9d
local notation "L₀" => AlgebraicClosure K
open jZ
variable {p}{z y:K}{m n:K[X]}
private theorem m6U(a b w i:ℕ)
  (ha:a+4*i+5242874<=w)(hb:b+2*i+2+5242874<=2097152+w):
  let sl:=min i (min (w-(a+4*i+5242874)) (2097152+w-(b+2*i+2+5242874)))
  a+4*i+sl+5242874<=w/\b+2*i+sl+2+5242874<=2097152+w:=by
 dsimp only
 omega
open NO.uez
theorem aW5.lZ4[ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69]{s:pX D}{wR:f.abH}
  (b:NO.Equiv.aU0 wR y s)(h:uqd s)(g:p.Tt y)
  (a:p.aW5 z m)(flat:p.d z y=0)(c:IsCoprime (p.r y) (p.blC z m))
  {T₀ U V:K[X]}(tp:uh7 D T₀)(cp:IsCoprime (p.r y) T₀)
  (hu:j.h y=U*V)(cv:IsCoprime (p.r y) V)(du:U∣p.r y^98000)
  (degree:U.natDegree<=(p.r y).natDegree)
  (ix:ℕ)(e:uj3 D ix)
  (ha:(D.gj 2).natDegree+4*ix+5242874<=D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+2+5242874<=2097152+D.W_F)
  (tail:1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(Ef.HV D:ℤ)<297493000000)
  :upa D (p.r y) T₀ U ix:=by
 obtain⟨u,v,w,R,T,A,B,input,sh,tg,jR,zero,extra65,fit65,⟨data⟩⟩:=ftY h
 have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn y g.mem)
 have as4 (d:A.OR B w):um0 d (p.r y) (T₀^2*U) T₀:=by
  apply a.mKt b input d g flat c tp.tn cp hu cv du
  intro x h kind site pr hx
  exact tp.MS d input.p0 input.bn input.qn input.p2 input.q2 input.r2 x h kind site pr
 obtain⟨_,_,a0,b0,e0,_⟩:=tp.att
 have ht:=u7o (D:=D) (T₀:=T₀) ⟨a0,e0⟩
 let sl:=uhK D ix
 obtain⟨la,lb⟩:=m6U _ _ _ _ ha hb
 have det:=f1P input data ix sl la lb
 exact hBz _ _ _ g.rn tp.tn un input (by have:=h.uu3.2.1;omega) sh tg fit65 extra65 jR zero as4
  degree ix sl e (min_le_left _ _) ht la lb det tail
theorem ehk[ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69]:u9v:=by
 intro D s h
 obtain⟨p,q,r,R,T,A,B,input,sh,tg,jR,zero,extra65,fit65,⟨data⟩⟩:=ftY h.1
 have as4 (d:A.OR B r):um0 d 1 (1^2*1) 1:=by
  intro x m kind site pr
  left
  simp[ji]
 have e:=(urt.eir D).1
 obtain⟨la,lb⟩:=m6U _ _ _ 0 e.1 e.2.1
 have det:=f1P input data _ _ la lb
 have ht:=(u7o (D:=D) (T₀:=1) (by simp))
 exact(hBz _ _ _ one_ne_zero one_ne_zero one_ne_zero input
  (by have:=h.1.uu3.2.1;omega) sh tg fit65 extra65 jR zero as4
  le_rfl 0 _ e (min_le_left _ _) ht la lb det h.2).paid
end Iu
end HE
end
end ubr
end
section
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace HE.Iu.NO
open unc
variable {B:K->K[X]}
namespace Equiv
variable {U:Finset K}
open TD
private theorem nqt{k:ℕ}{u:K->K[X]}(h:ueG S k u):
  ueG S k (fun z=>hasseDeriv 2 (u z)):=by
 intro n
 obtain⟨p,hp,e⟩:=h (n+2)
 refine⟨C (((n+2).choose 2:ℕ):K)*p,natDegree_mul_le.trans (by simpa using hp),?_⟩
 intro z hz
 simp only[hasseDeriv_coeff,eval_mul,eval_C,e z hz]
private noncomputable def iaF (κ a b c r s:K[X]):=
 op a κ (jF*(b*(a*r+b*s)^2+c*((a*b).derivative)^2))
private theorem nWn{a b c r s:K->K[X]}(κ:K[X])
  (ha:ueG S 84 a)(hb:ueG S 84 b)(hc:ueG S 84 c)
  (hr:ueG S 84 r)(hs:ueG S 84 s):
  ueG S 588 (fun z=>iaF κ (a z) (b z) (c z) (r z) (s z)):=by
 have K0:=ueG.const (S:=S) κ
 have D0:=ueG.const (S:=S) jF
 have uq:=(ha.mul hb).deriv
 have l:=(ha.mul hr).add (hb.mul hs)
 have w:=D0.mul ((hb.mul (l.pow 2)).add (hc.mul (uq.pow 2)))
 exact(((ha.pow 2).mul (nqt w)).add
  (((ha.mul ha.deriv).add (K0.mul (ha.pow 2))).mul w.deriv)).add
  ((((ha.mul (nqt ha)).add (ha.deriv.pow 2)).add ((K0.mul ha).mul ha.deriv)).mul w)
private theorem nWm(σ:pX D):
  (D.gj 2*D.gj 1).derivative*σ.R =
   (σ.p.comp (X^2))*(D.gj 2*Mi D 1+D.gj 1*Mi D 2):=by
 have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
 have a:=uk2 σ 1
 have b:=uk2 σ 2
 rw[derivative_mul] at a b ⊢
 unfold Mi
 linear_combination D.gj 2*a+D.gj 1*b-two*(D.gj 1*D.gj 2*σ.R.derivative)
private theorem nWo(σ:pX D)(κ:K[X]):
  ((σ.p.comp (X^2))^2)*iaF κ (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 1) (Mi D 2) =
   ((D.gj 2*D.gj 1).derivative)^2*atw σ κ:=by
 unfold iaF atw
 rw[<-ukk _ _ _ _ (RA _)
    (by rw[ulk,uif,zero_pow (by decide:2≠0)]),
   <-ukk _ _ _ _ (RA _)
    (by rw[ulk,ukK,zero_pow (by decide:2≠0)])]
 apply congrArg (op _ _)
 have he:=congrArg (fun x:K[X]=>x^2) (nWm σ)
 linear_combination -jF*(D.gj 1)*he
private noncomputable def iaE (g:Model u₀ u₁ q)(κ:K[X])(t:K):=
 iaF κ (((g.F.coeff 1).coeff 4).map (evalRingHom t))
  (((g.F.coeff 1).coeff 2).map (evalRingHom t))
  (((g.F.coeff 1).coeff 0).map (evalRingHom t))
  (((g.F.coeff 0).coeff 2).map (evalRingHom t))
  (((g.F.coeff 0).coeff 4).map (evalRingHom t))
private theorem nqu{z:K}{V:K[X]}{A:Finset I}(d:Hz g z V A)
  (σ:pX d.D)(κ:K[X]):
  ((σ.p.comp (X^2))^2)*iaE g κ z =
   ((d.D.gj 2*d.D.gj 1).derivative)^2*atw σ κ:=by
 have E:=nWo σ κ
 rw[(u4g d 2).1,(u4g d 1).1,(u4g d 0).1,
  (u4g d 1).2,(u4g d 2).2] at E
 rw[(u4g d 2).1,(u4g d 1).1]
 exact E
theorem mHd(hq:q=1\/q=2)(win:Xo g)(many:1000<=U.card)
  (gs:∀y∈U,upe g P Az (@unx) y)(z:K):
  ¬ upe g P Az (@ui1) z:=by
 rintro⟨d,σ,f,_⟩
 have vanish (y:K)(hy:y∈U):iaE g f.κ y=0:=by
  obtain⟨dy,sy,⟨p,q,r,R,T,A,B,inp,_⟩,_⟩:=gs y hy
  have H:=TD.uArt sy f.κ f.mh R T inp.norm
  have e:=nqu dy sy f.κ
  rw[H,mul_zero] at e
  exact(mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 (uiH sy))
 let T:=insert z U
 have par:ueG T 588 (iaE g f.κ):=
  nWn f.κ (cK6 hq win 1 4 T) (cK6 hq win 1 2 T)
   (cK6 hq win 1 0 T) (cK6 hq win 0 2 T) (cK6 hq win 0 4 T)
 have pz:=par.interpolate (Finset.subset_insert z U) (by omega) z (Finset.mem_insert_self _ _)
 have ez:iaE g f.κ z=0:=pz.trans (Finset.sum_eq_zero fun y hy=>by rw[vanish y hy,mul_zero])
 have e:=nqu d σ f.κ
 rw[ez,mul_zero,<-f.q2,f.oe] at e
 exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ f.qn))
  (mul_ne_zero (pow_ne_zero _ (Ox _)) f.en) e.symm
end Equiv
end HE.Iu.NO
section
open HE.Iu.NO
private theorem nrq{n w m e d:ℕ}(jS:w<=m+1000000000000)
 (skin:m<=d+e+1335000000000000000)(z:n+e=w):
 n<=max 1340000000000000000 (d+1337000000000000000):=by omega
private theorem nrp{n w m e d:ℕ}(jS:w<=m+1000000000000)
 (skin:m<=e+max 1339500000000000000 (d+1336000000000000000))(z:n+e=w):
 n<=max 1340000000000000000 (d+1337000000000000000):=by omega
theorem hHk(MS:Equiv.dhd)(finance:HE.Iu.fmn)
  (hq:q=1\/q=2)(win:Xo g)(rate cap:ℕ)
  (W:Finset K)(large:10000000000000000<=W.card)
  (gap52:∀z∈W,udD.G_val g.WF g.k (Az z)<86001)
  (jR:∀z∈W,ubx.ufs u₀ u₁ (Az z))
  (stable49:∃nn:ℕ,∀ z∈W,∀ d:Hz g z (P z) (Az z),
   (sY.denominator (d.D.gj 2)).natDegree=nn)
  (side:((∀z∈W,upe g P Az (@unx) z) /\
    rate=1700000000000000000/\cap=5929000000000000000) \/
   ((∀z∈W,upe g P Az (@ui1) z)/\rate=280000000000000000/\cap=5929000000000000000)):
  PC u₀ u₁ q W P Az (cap*q):=by
 obtain⟨A,card,clean⟩:=TK.fnN g win.lower win.weightCap
 let T:=W \ A
 have t:T⊆W:=Finset.sdiff_subset
 have tc:W.card<=T.card+21000000000:=by
  have:=Finset.le_card_sdiff A W
  unfold T
  omega
 have lab:((∀z∈T,upe g P Az (@unx) z)/\rate=1700000000000000000) \/
   ((∀z∈T,upe g P Az (@ui1) z)/\rate=280000000000000000):=
  side.imp (fun a=>⟨fun z h=>a.1 z (t h),a.2.1⟩) (fun a=>⟨fun z h=>a.1 z (t h),a.2.1⟩)
 obtain⟨f,afX,aIp,l,w,x,al⟩:=mbw hq win (Finset.card_pos.mp (by omega:0< T.card))
  (fun z hz=>clean z (Finset.mem_sdiff.mp hz).2)
  (by obtain⟨k,Q⟩:=stable49;exact⟨k,fun z hz=>Q z (t hz)⟩) rate lab
 obtain⟨nn,btO⟩:=stable49
 have uni49: ∃den:ℕ,∀z∈T,(sY.denominator (f.a z)).natDegree=den:=by
  refine⟨nn,?_⟩
  intro z hz
  rw[x.a z hz]
  exact btO z (t hz) (x.d z hz)
 have lin:=f.lRY afX aIp l hq (by omega) uni49
 obtain⟨U,sub,k,Di,⟨j⟩⟩:=f.iGw hq (by omega) lin
 have hd:=afX.restrict sub
 have wd:=aIp.restrict sub
 let a:=x.restrict sub
 obtain⟨p⟩:=j.aJ1 hd (by omega)
 have pa:TD.ueG U 84 (f.restrict sub).a:=
  l.elim (fun h=>(h.restrict sub).1) (fun h=>(h.restrict sub).1)
 obtain⟨u⟩:=p.izd hd pa hq (by omega)
 obtain⟨v⟩:=p.reduced
 obtain⟨B,hb,hside⟩:=a2o a p rate
  (al.imp (fun g=>⟨fun z h=>g.1 z (sub h),g.2⟩) (fun g=>⟨fun z h=>g.1 z (sub h),g.2⟩))
 obtain⟨r,ch⟩:=v.lpz _ wd hq u a pa B hb
 obtain⟨M,subm,d,ok⟩:=r.ijk hq wd ch
 have wu:M⊆U:=fun z h=>(r.good z (subm h)).mem
 have ws:M⊆W:=(wu.trans sub).trans t
 have jS:W.card<=M.card+1000000000000:=by have:=r.Di;omega
 have pay {D F:Finset K}(sb:D⊆M)
   (e:F.card<=max 1340000000000000000 (D.card+1337000000000000000))
   (aiz:(D.image r.abB).card<=90000010000):
   PC u₀ u₁ q F P Az (1349000000000000000*q):=by
  have h:=r.eCs a hq (fun z hz=>jR z (t (sub hz))) ch (fun y hy=>ok y (sb hy)) aiz
  apply uwE
  clear*-h e hq
  rcases hq with rfl|rfl<;>omega
 rcases hside with ⟨gs,rg⟩|⟨az,ra⟩
 ·have bc:cap=5929000000000000000:=by rcases side with h|h<;>omega
  rw[bc,show 5929000000000000000*q=4580000000000000000*q+1349000000000000000*q by omega]
  by_cases sz:6<=M.card
  case neg=>
   apply uwE
   rcases hq with rfl|rfl<;>omega
  obtain⟨E,aQK,pE,D,sb,skin,aiz⟩:=r.ma9 MS finance a hq win ch (fun z hz=>gap52 z (ws hz)) ok sz gs pa (fun z hz=>jR z (t (sub hz)))
  have ew:E⊆W:=aQK.trans ws
  refine dhL ew pE (pay (sb.trans Finset.sdiff_subset) ?_ aiz)
  exact nrq jS skin (Finset.card_sdiff_add_card_eq_card ew)
 ·have bc:cap=5929000000000000000:=by rcases side with h|h<;>omega
  rw[bc,show 5929000000000000000*q=4580000000000000000*q+1349000000000000000*q by omega]
  by_cases sz:6<=M.card
  case neg=>
   apply uwE
   rcases hq with rfl|rfl<;>omega
  obtain⟨E,aQK,pE,D,sb,skin,aiz⟩:=r.ma8 MS a hq win ch (fun z hz=>gap52 z (ws hz)) ok sz az pa (fun z hz=>jR z (t (sub hz)))
  have ew:E⊆W:=aQK.trans ws
  refine dhL ew pE (pay (sb.trans Finset.sdiff_subset) ?_ aiz)
  exact nrp jS skin (Finset.card_sdiff_add_card_eq_card ew)
end
section
open HE.Iu.NO Ns
theorem hzY[ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69]:HE.Iu.fmn:=by
 intro D S q f j p z y m s w b h g sp flat c T₀ U V tp cp hu cv du degree ix H
 exact sp.lZ4 b h.1 g flat c tp cp hu cv du degree _ H H.1 H.2.1 h.2
theorem uBd1[ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69]:uAQj:=by
 constructor
 ·intro u₀ u₁ q hq g win P Az V n gs
  exact Equiv.mHd hq win n gs
 refine⟨Ns.mlS HE.Iu.ehk,?_⟩
 intro u₀ u₁ q hq g win S P Az _ gap52 ⟨nn,btO⟩ jR W sub large cap side
 rcases side with ⟨gl,rfl⟩|⟨ab,rfl⟩
 ·exact hHk (@Ns.egd HE.Iu.ehk) hzY hq win
   1700000000000000000 5929000000000000000 W large (fun z hz=>gap52 z (sub hz)) (fun z hz=>jR z (sub hz)) ⟨nn,fun z hz=>btO z (sub hz)⟩ (Or.inl ⟨gl,rfl,rfl⟩)
 ·exact hHk (@Ns.egd HE.Iu.ehk) hzY hq win
   280000000000000000 5929000000000000000 W large (fun z hz=>gap52 z (sub hz)) (fun z hz=>jR z (sub hz)) ⟨nn,fun z hz=>btO z (sub hz)⟩ (Or.inr ⟨ab,rfl,rfl⟩)
end
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitGroupOfFourthPrMain47
section UnitScalarTickets65
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial ubi NQ lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ucb ubQ ubQ.ub2
open ubw ucZ LG
open TK
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] jF
variable {D:kA}
set_option maxHeartbeats 2000000
open ubr
private theorem nVf(gprice:u9v){D:kA}(ct:adH D)(cap:∀i,D.k i<=3)(rt:dhm D)
  (U:Finset K)(P:K->K[X])(inj:Set.InjOn P U)(deg:∀y∈U,(P y).natDegree<=1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
  (l:ℕ)(C:Finset I)(loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1478981<=((uff D (P y) 1 1)\C).card+(l+2560))
  (signal:∀y∈U,uzw D (uff D (P y) 1 1))
  (sm:C.card<=D.n0)(none:C.card=0)(nl:l=0):
  U.card<=8000000000000000:=by
 exact egd gprice ct cap rt U P inj deg graph l C loC fits signal sm _
   (ei5 (by omega) (by omega) (by omega))
open udD (G_val)
open ubQ in
def hEn:Prop:=
 ∀ {u:I->K}(f:Model u (fun _=>0) 1)(U:Finset K)(P:K->K[X])(Az:K->Finset I),
  5242874<=f.WF->(∀z y,ubu f.F z=ubu f.F y)->21000000000<U.card ->
  (∀z∈U,G_val f.WF f.k (Az z)<86001) ->
  (∀z∈U,∃d:Hz f z (P z) (Az z),∃s:pX d.D,
   (∀i,d.D.k i<=3)/\(unx s\/ui1 s)) ->
  (U.image P).card<8000000000000001
theorem mlT(gprice:u9v):hEn:=by
 intro u g U P Az low abl many gap63 akD
 have cap:g.WF<=5677590:=by
  obtain⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<U.card)
  obtain⟨d,s,_,t⟩:=akD j hj
  have ar:aTr d.D:=by
   rcases t with t|t
   ·exact aTr.g47 t.1 t.2
   exact aTr.dRQ t
  have ht:=ar.cap
  unfold TK.H at ht
  rw[d.weight] at ht
  omega
 obtain⟨A,b,c⟩:=TK.fnN g low cap
 obtain⟨z,hz,cz⟩:∃z∈U,z∉A:=by
  by_contra! h
  have:=Finset.card_le_card (show U⊆A from fun z hz=>h z hz)
  omega
 obtain⟨d,s,ds,side⟩:=akD z hz
 have ct:=TK.fnJ d (c z cz)
 have each (y:K)(hy:y∈U):
   (P y).natDegree<=1048575 /\
   (d.D.f0.eval (P y)=d.D.f1.eval (P y)*(P y).derivative/\d.D.f1.eval (P y)≠0) /\
   1478981<=((uff d.D (P y) 1 1)\(∅:Finset I)).card+2560:=by
  obtain⟨e,_,_⟩:=akD y hy
  rw[<-e.message]
  have hh:d.D.F=e.D.F:=d.aed.trans ((abl z y).trans e.aed.symm)
  refine⟨e.D.hPdeg,?_,?_⟩
  ·have h0:d.D.f0=e.D.f0:=by
    unfold kA.f0
    rw[hh]
   have h1:d.D.f1=e.D.f1:=by
    unfold kA.f1
    rw[hh]
   rw[h0,h1]
   refine⟨?_,e.D.u0K⟩
   have h:=ugW.dhy e.D
   rw[mul_comm]
   exact(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  ·have sub:e.D.Az⊆uff d.D e.D.P 1 1:=by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
     rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
   rw[Finset.sdiff_empty]
   have ha:1476421<=e.D.Az.card:=e.D.hAz_card
   have:=Finset.card_le_card sub
   omega
 let T:=U.image P
 choose! r hr he using show ∀Q∈T,∃y∈U,P y=Q from fun Q h=>Finset.mem_image.mp h
 let V:=T.image r
 have sub:V⊆U:=by
  intro y hy
  obtain⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hy
  exact hr Q hQ
 have inj:Set.InjOn P V:=by
  intro x hx y hy e
  obtain⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hx
  obtain⟨R,hR,rfl⟩:=Finset.mem_image.mp hy
  rw[he Q hQ,he R hR] at e
  exact congrArg r e
 have sur:T⊆V.image P:=fun Q hQ=>Finset.mem_image.mpr ⟨r Q,Finset.mem_image_of_mem _ hQ,he Q hQ⟩
 have sig63:∀y∈V,uzw d.D (uff d.D (P y) 1 1):=by
  intro y hy
  obtain⟨e,_,_⟩:=akD y (sub hy)
  refine fqR d.D (Az y) _ ?_ ?_ ?_
  ·rw[<-e.fitSet];exact e.D.hAz_card
  ·rw[d.weight,d.orders];exact gap63 y (sub hy)
  intro i hi _
  rw[<-e.message]
  rw[<-e.fitSet] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
    rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
 have bnd:=nVf gprice ct ds ⟨s,side⟩ V P inj (fun y h=>(each y (sub h)).1)
  (fun y h=>(each y (sub h)).2.1) 0 ∅ (by simp) (fun y h=>(each y (sub h)).2.2)
  sig63 (by simp) (by simp) rfl
 exact((Finset.card_le_card sur).trans Finset.card_image_le).trans_lt (bnd.trans_lt (by decide))
theorem mlW[ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69]:hEn :=
 mlT ubQ.ub2.ubr.HE.Iu.ehk
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
end UnitScalarTickets65
