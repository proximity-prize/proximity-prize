-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart217
set_option linter.all false

set_option Elab.async false

noncomputable section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_R6960HelperSource6960
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace fAU.mru
open Finset Polynomial
open a6C (FX L Jet)
open dZW (dZ0 dZR l4p l4t l4u)
open dHs (lFd)
open lNM (a8L jetDegree jetDegree_le)
open mnl (mnj aDc)
def mJa:mnj:=⟨⟨294,408,89,7376⟩,777085255680,779461982⟩
theorem mJb:mn9.mnS mJa:=by
 have moment:mn6.mpc 408 89=779461982:=by
  refine mn7.mpd
   [(128,109021770),(128,353396160),(128,272672821),(113,44371231)] ?_ rfl rfl
  exact⟨rfl,rfl,rfl,rfl,True.intro⟩
 exact mn9.checked mJa rfl rfl rfl rfl rfl
  (by decide) (by decide) (by decide+kernel) (by decide) moment
inductive mI0 where
 | twoSlopes | seedBoundary | mixedBoundary | jetBoundary
def mI0.slope:mI0→ℕ
 | .twoSlopes=>2
 | _=>1
def mI0.agd:mI0→ℕ
 | .mixedBoundary=>1
 | .jetBoundary=>7
 | _=>0
def mI0.seed:mI0→ℕ
 | .seedBoundary=>86
 | .mixedBoundary=>79
 | _=>1
end fAU.mru
end Merged_R6960HelperSource6960
section Merged_R6960PrefixReceipt
section Merged_R6960DifferentialContact
noncomputable section
namespace fAU.mIX
open MvPolynomial lQd
open lQe (lVf)
variable{K:Type*} [CommRing K]
abbrev A(K:Type*) [CommRing K]:=MvPolynomial (Fin 2) K
def adI(I:Ideal (A K))(n:ℕ)(f:A K):Prop:=
 ∀w:List (Fin 2),w.length<n→lVe f w∈I
theorem khC(I:Ideal (A K))(f:A K):adI I 0 f:=by
 intro w h;omega
theorem mJs(I:Ideal (A K))(n:ℕ)(f:A K):
  adI I (n+1) f↔f∈I∧ ∀i,adI I n (pderiv i f):=by
 constructor
 · intro h;refine⟨h [] (by simp),?_⟩
   intro i w hw
   rw[←lVf]
   exact h _ (by simp;omega)
 · rintro ⟨hf,hd⟩ w hw
   induction w using List.reverseRecOn with
   | nil=>exact hf
   | append_singleton ws i _=>
    rw[lVf]
    apply hd i ws
    simpa using hw
theorem weaken{I:Ideal (A K)}{n m:ℕ}{f:A K}(h:adI I n f)(le:m≤n):
  adI I m f:=fun w hw=>h w (hw.trans_le le)
def mJt(I:Ideal (A K))(n:ℕ):Ideal (A K) where
 carrier:={f | adI I n f}
 zero_mem':=by
  change adI I n 0
  induction n with
  | zero=>exact khC I _
  | succ n ih=>exact(mJs I n 0).2 ⟨I.zero_mem,fun i=>by simpa using ih⟩
 add_mem':=by
  intro f g hf hg
  change adI I n f at hf
  change adI I n g at hg
  change adI I n (f+g)
  induction n generalizing f g with
  | zero=>exact khC I _
  | succ n ih=>
   obtain⟨f0,df⟩:=(mJs ..).1 hf
   obtain⟨g0,dg⟩:=(mJs ..).1 hg
   exact(mJs ..).2 ⟨I.add_mem f0 g0,fun i=>by rw[map_add];exact ih (df i) (dg i)⟩
 smul_mem':=by
  intro a f hf
  change adI I n f at hf
  change adI I n (a*f)
  induction n generalizing a f with
  | zero=>exact khC I _
  | succ n ih=>
   obtain⟨f0,df⟩:=(mJs ..).1 hf
   refine(mJs ..).2 ⟨I.mul_mem_left _ f0,?_⟩
   intro i;rw[pderiv_mul]
   have h1:=ih (pderiv i a) (weaken (m:=n) hf (by omega))
   have h2:=ih a (df i)
   intro w hw
   have distrib (g h:A K):lVe (g+h) w=lVe g w+lVe h w:=by
    clear hw
    induction w with
    | nil=>rfl
    | cons j w ih=>simp only[lVe,ih,map_add]
   rw[distrib]
   exact I.add_mem (h1 _ hw) (h2 _ hw)
theorem product{I:Ideal (A K)}(n m:ℕ)(f g:A K)
  (hf:adI I n f)(hg:adI I m g):adI I (n+m) (f*g):=by
 induction n generalizing m f g with
 | zero=>
  rw[Nat.zero_add]
  exact(mJt I m).mul_mem_left f hg
 | succ n ih=>
  induction m generalizing g with
  | zero=>
   rw[Nat.add_zero,mul_comm];exact(mJt I (n+1)).mul_mem_left g hf
  | succ m jh=>
   have df:=((mJs ..).1 hf).2
   have dg:=((mJs ..).1 hg).2
   refine(mJs ..).2 ⟨I.mul_mem_left f ((mJs ..).1 hg).1,?_⟩
   intro i;rw[pderiv_mul]
   apply(mJt I (n+1+m)).add_mem
   · change adI I (n+1+m) ((pderiv i f)*g)
     simpa only[Nat.succ_add,Nat.add_succ] using ih (m+1) (pderiv i f) g (df i) hg
   · change adI I (n+1+m) (f*(pderiv i g))
     exact jh (pderiv i g) (dg i)
theorem mJo{I:Ideal (A K)}{f:A K}{n:ℕ}(hf:adI I n f)(k:ℕ):
  adI I (k*n) (f^k):=by
 induction k with
 | zero=>rw[Nat.zero_mul];exact khC I _
 | succ k ih=>
  rw[pow_succ,Nat.succ_mul]
  exact product _ _ _ _ ih hf
theorem mJp{I:Ideal (A K)}(prime:I.IsPrime)(n:ℕ)(g f:A K)
  (unit:g∉I)(h:adI I n (g*f)):adI I n f:=by
 induction n generalizing f with
 | zero=>exact khC I _
 | succ n ih=>
  obtain⟨prod0,dprod⟩:=(mJs ..).1 h
  refine(mJs ..).2 ⟨(prime.mem_or_mem prod0).resolve_left unit,?_⟩
  have low:=ih f (weaken h (by omega))
  intro i
  apply ih
  have data:=dprod i
  rw[pderiv_mul] at data
  have first:=(mJt I n).mul_mem_left (pderiv i g) low
  have diff:=(mJt I n).sub_mem data first
  change g*(pderiv i f)∈mJt I n
  simpa only[add_sub_cancel_left] using diff
open a6C (Jet Seeds)
open dHs (dJB toJet)
open lQd (lWN lXr)
def Native(J:Ideal dJB)(n:ℕ)(P:Jet):Prop:=
 ∀w:List (Fin 2),w.length<n→toJet (lWN P w)∈J
private def coords:Jet →+* A Seeds:=lWy.toRingHom.comp toJet
private theorem mJh(J:Ideal dJB)(n:ℕ)(P:Jet):
  Native J n P↔adI (J.comap lWy.symm.toRingHom) n (coords P):=by
 have commute (w:List (Fin 2)):lVe (coords P) w=coords (lWN P w):=by
  have hh:=lXr (RingHom.id Seeds) P w
  simpa[coords,lXj,MvPolynomial.map_id] using hh.symm
 constructor
 · intro h w hw
   rw[commute]
   change lWy.symm (lWy (toJet (lWN P w)))∈J
   simpa using h w hw
 · intro h w hw
   have mem:=h w hw
   rw[commute] at mem
   change lWy.symm (lWy (toJet (lWN P w)))∈J at mem
   simpa using mem
theorem mJi{J:Ideal dJB}{n k r:ℕ}{P:Jet}(h:Native J n P)
  (fit:r≤k*n):Native J r (P^k):=by
 apply(mJh ..).2
 rw[map_pow]
 exact weaken (mJo ((mJh ..).1 h) k) fit
theorem mJj{J:Ideal dJB}(hJ:J.IsPrime){G P:Jet}(n:ℕ)
  (aCv:toJet G∉J)(h:Native J n (G*P)):Native J n P:=by
 let I:=J.comap lWy.symm.toRingHom
 let _:J.IsPrime:=hJ
 have mem:=(mJh ..).1 h
 rw[map_mul] at mem
 apply(mJh ..).2
 apply mJp (I:=I) (Ideal.IsPrime.comap lWy.symm.toRingHom) n (coords G) (coords P) _ mem
 change lWy.symm (lWy (toJet G))∉J
 simpa using aCv
end fAU.mIX
end
end Merged_R6960DifferentialContact
section Merged_R6960PrefixRows
noncomputable section
namespace fAU.mI2
open Polynomial Finset
open K1 (I K)
open a6C (Shape Jet FX Seeds Equation L a7X)
open dZW (dZ0 dZR kbG l4p d0b)
open dHs (dJB toJet lFd lFC)
open fAU.mIX (Native mJj mJi weaken)
open fAU.mHq (mHA mHT)
open lQd (lWN lWM)
open lNM (lOk)
open scoped Classical
theorem mI4{h lGs W aK5:ℕ}{D:dZ0 h}
  (Crt:dZR D)(word:I→ L)(s:Shape)(P:Jet)
  (inside:P∈l4p Crt word s W)(width:W+2*h*aK5<s.m*lGs)
  (noPole:∀j i,(D.block j).eval (d0b i)≠0)
  (z:K)(S:(Polynomial K))(residues:kbG D z S)
  (degree:(a7X S).natDegree≤131071+h)
  (akt:Finset I)(many:lGs≤akt.card)
  (agree:∀i∈akt,(a7X S).eval (d0b i)=word i):
  Native (RingHom.ker (lFC z S)) (aK5+1) P:=by
 intro w hw
 have shift:lER.lFb h (l4p Crt word) s:=
  fun _ _ hin i r=>mi0.mi7 Crt word hin i r
 have mem:=lWM shift inside w
 have fit:W+2*h*w.length<s.m*lGs:=
  lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega:w.length≤aK5)) _) width
 apply RingHom.mem_ker.mpr
 rw[dHs.lFp]
 exact mi0.mi5 Crt word noPole z S residues degree akt many agree _ _ fit _ mem
def Common(V:Submodule FX Jet)(G:Jet):Prop:=
 Irreducible G∧0<G.natDegree∧lFd G∧ ∀H∈V,G∣H
structure gff{ι:Type*} (P:ι→Jet) (s:ι→Shape) (ks:ι→ℕ)
  (V:Submodule FX Jet)(hs:Shape) where
 exception:Jet
 kind:exception=1∨Common V exception
 free:ι→Jet
 helper:Jet
 mJc:helper∈V
 mJd:helper≠0
 mI8:∀i,free i≠0
 lGf:∀i,∃k:ℕ,P i=exception^k*free i
 mI7:∀i,lEQ.lE5 (free i) (s i)
 mJg:∀i,lEQ.lE5 (helper^(ks i)) (mHT (ks i) hs)
 mJk:∀i,lER.lET (free i) (helper^(ks i))
 mI5:∀i (J:Ideal dJB),J.IsPrime→toJet exception∉J →
  ∀r a:ℕ,r≤ks i*a→Native J r (P i)→(∀H∈V,Native J a H) →
   Native J r (free i)∧Native J r (helper^(ks i))
theorem mJm{H:Jet}{hs:Shape}(hn:H≠0)
  (cap:lEQ.lE5 H hs)(k:ℕ):
  lEQ.lE5 (H^k) (mHT k hs):=by
  open lNM in
  obtain⟨hb,hj,hu⟩:=(lPo H hs).mp cap
  apply(lPo ..).mpr
  have b:jetDegree (H^k)=k*jetDegree H:=mrC.mso hn k 0
  have u:a8L (H^k)=k*a8L H:=mrC.mso hn k 2
  rw[b,u,natDegree_pow]
  exact⟨Nat.mul_le_mul_left k hb,Nat.mul_le_mul_left k hj,Nat.mul_le_mul_left k hu⟩
theorem mJn{ι:Type*} [Fintype ι](P:ι→Jet)(s:ι→Shape)(ks:ι→ℕ)
  (V:Submodule FX Jet)(hs:Shape)
  (proper:∀i,P i≠0)(bio:∀i,lEQ.lE5 (P i) (s i))
  (nonzero:∃H∈V,H≠0)(vcaps:∀H∈V,lEQ.lE5 H hs)
  (unique:∀G H,Common V G→ Common V H→IsRelPrime G H→False):
  Nonempty (gff P s ks V hs):=by
 classical
 let:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 let:UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
 let:UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
 have select (G:Jet) (kind:G=1∨Common V G) (F:ι→Jet)
   (fac:∀i,∃n:ℕ,P i=G^n*F i)(none:∀i Q,Common V Q→ ¬ Q∣F i):
   Nonempty (gff P s ks V hs):=by
  have nf (i):F i≠0:=by
   obtain⟨n,e⟩:=fac i
   exact right_ne_zero_of_mul (e ▸ proper i)
  obtain⟨H,mem,nh,avoid⟩:=mHA F ks V nonzero nf (by
   intro i Q irr div pos useed
   by_contra! all
   exact none i Q ⟨irr,pos,useed,all⟩ div)
  refine⟨⟨G,kind,F,H,mem,nh,nf,fac,?_,fun i=>mJm nh (vcaps H mem) _,avoid,?_⟩⟩
  · intro i
    obtain⟨n,e⟩:=fac i
    exact lOk (proper i) (bio i) (dvd_trans (dvd_mul_left (F i) (G^n)) (dvd_of_eq e.symm))
  · intro i J prime regular r a fit hp hc
    obtain⟨n,e⟩:=fac i
    rw[e] at hp
    have unit:toJet (G^n)∉J:=by
     rw[map_pow]
     exact fun bad=>regular (prime.mem_of_pow_mem _ bad)
    exact⟨mJj prime r unit hp,mJi (hc H mem) fit⟩
 by_cases ex:∃G,Common V G
 · obtain⟨G,g⟩:=ex
   choose F eq avoid using fun i=>(FiniteMultiplicity.of_prime_left g.1.prime (proper i)).exists_eq_pow_mul_and_not_dvd
   apply select G (Or.inr g) F (fun i=>⟨_,eq i⟩)
   intro i Q q div
   by_cases auP:G∣Q
   · exact avoid i (auP.trans div)
   · exact unique G Q g q (g.1.isRelPrime_iff_not_dvd.mpr auP)
 · apply select 1 (Or.inl rfl) P (fun i=>⟨0,by simp⟩)
   exact fun _ Q q _=>ex ⟨Q,q⟩
end fAU.mI2
end
end Merged_R6960PrefixRows
end Merged_R6960PrefixReceipt
end
section
section Merged_R6960MainPrefixSource
noncomputable section
namespace fAU.mI1
open Polynomial
open a6C (Jet L a7X)
open dZW (dZ0 dZR l4p l4u kbG d0b)
open dHs (lFC toJet)
open mru (mJa)
open mIX (Native)
open mI2 (gff)
open mfq (mgL)
open dJS (factorial_ne_zero)
open lQd (lWN)
open mfq (mgT mfJ)
theorem mI9{z:K1.K}{S:(Polynomial K1.K)}{P:Jet}{r:ℕ}
  (adO:Native (RingHom.ker (lFC z S)) (r+1) P)
  (j:Fin 2)(a:ℕ)(adG:a≤r)(small:a<K1.p):
  a6C.gbv (a6C.lF7 j a P) z S=0:=by
 have rep (n:ℕ):toJet (lWN P (List.replicate n j)) =
   (mfJ (mgL j))^[n] (toJet P):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
   rw[List.replicate_succ,lWN,Function.iterate_succ_apply',←ih]
   simpa using (mgT j 1 (lWN P (List.replicate n j))).symm
 have van:=RingHom.mem_ker.mp (adO (List.replicate a j) (by simpa using Nat.lt_succ_of_le adG))
 rw[rep,mgT,map_nsmul,nsmul_eq_mul,dHs.lFp] at van
 exact(mul_eq_zero.mp van).resolve_left (factorial_ne_zero small)
end fAU.mI1
end
end Merged_R6960MainPrefixSource
section Merged_R6960PrefixStage
noncomputable section
namespace fAU.mI3
open Polynomial
open a6C (Jet Shape gbv)
open dHs (dJB toJet lFC lEV)
open lEQ (lE5 Active dual lFU)
open lNK (lNZ)
open mIX (Native)
open lQd (lWN)
private theorem mJr{P:Jet}{s:Shape}(hp:lE5 P s)(w:List (Fin 2)):
  lE5 (lWN P w) s:=by
 induction w with
 | nil=>exact hp
 | cons j w ih=>exact mrD.proof _ _ ih j 1
theorem mI6{J:Ideal dJB}{P:Jet}{s:Shape}{r:ℕ}
  (cap:lE5 P s)(fails:¬Native J (r+1) P):
  ∃C:Jet,lE5 C s∧toJet C∉J ∧
   ∀z S,Native (RingHom.ker (lFC z S)) (r+1) P→ gbv C z S=0:=by
 classical
 unfold Native at fails
 push Not at fails
 obtain⟨w,hw,fail⟩:=fails
 refine⟨lWN P w,mJr cap w,fail,?_⟩
 intro z S aAN
 exact dHs.lFp _ _ _ ▸ RingHom.mem_ker.mp (aAN w hw)
theorem mJl{J:Ideal dJB}(active:Active J)(dualJ:dual J)
  {r:ℕ}(small:r<K1.p){P Q:Jet}{s t:Shape}
  (cp:lE5 P s)(cq:lE5 Q t)(nq:Q≠0)(slope:0<t.J):
  (lFU J P (r+1)∧lFU J Q (r+1)∧lNZ P Q J) ∨
   ∃C:Jet,(lE5 C s∨lE5 C t)∧toJet C∉J ∧
    ∀z S,lEV J z S →
     Native (RingHom.ker (lFC z S)) (r+1) P →
     Native (RingHom.ker (lFC z S)) (r+1) Q→ gbv C z S=0:=by
 classical
 by_cases p:Native J (r+1) P
 · by_cases q:Native J (r+1) Q
   · by_cases compat:lNZ P Q J
     · exact Or.inl ⟨mHq.mHv active dualJ P r small
        (fun w hw=>p w (Nat.lt_succ_of_le hw)),
        mHq.mHv active dualJ Q r small
        (fun w hw=>q w (Nat.lt_succ_of_le hw)),compat⟩
     · unfold lNZ at compat
       push Not at compat
       obtain⟨f,_,_,_,div,mem,g,a,clear,proper⟩:=compat
       refine Or.inr ⟨lNR.lN0 g,Or.inr
        (lNR.lN1 nq cq slope div clear),proper,?_⟩
       intro z S on _ _
       apply lNR.lN3 clear
       have hz:=RingHom.mem_ker.mp (on mem)
       simpa only[dHs.lFp,gbv,eval₂_C,coe_eval₂RingHom,a6C.lFe] using hz
   · obtain⟨C,cap,out,zero⟩:=mI6 cq q
     exact Or.inr ⟨C,Or.inr cap,out,fun z S _ _ hq=>zero z S hq⟩
 · obtain⟨C,cap,out,zero⟩:=mI6 cp p
   exact Or.inr ⟨C,Or.inl cap,out,fun z S _ hp _=>zero z S hp⟩
open mru (mJa)
open a6C (L a7X)
open dZW (dZ0 dZR l4p d0b kbG)
open mI2 (gff)
end fAU.mI3
end
end Merged_R6960PrefixStage
section Merged_R6960ExceptionalStage
noncomputable section
namespace fAU.mIY
open Polynomial Finset
open a6C (Jet Shape gbv)
open dHs (dJB toJet lFC)
open lEQ (lE5 Active dual lFU mass)
open lNt (lNC)
open mIX (Native)
open lNN (lOF lOG)
open fAU.mI2 (mJm)
open fAU.mI3 (mI6)
theorem filter{G Q:Jet}(irr:Irreducible G)(avoid:¬G∣Q){s t:Shape}
  (gs:lE5 G s)(qt:lE5 Q t)(js:s.J≤s.B)(jt:t.J≤t.B)
  (parents:Finset (Ideal dJB))
  (on:∀I∈parents,Active I∧dual I∧toJet G∈I)(r:ℕ)(small:r<K1.p):
  ∃survivors⊆parents,
   (∀I∈survivors,Native I (r+1) Q) ∧
   (∀c:Fin 4,(r+1)*mass survivors c≤lNC s t c) ∧
   ∀I∈parents,I∉survivors →
    ∃C:Jet,lE5 C t∧toJet C∉I ∧
     ∀z S,Native (RingHom.ker (lFC z S)) (r+1) Q→ gbv C z S=0:=by
 classical
 let kept:=parents.filter (fun I=>Native I (r+1) Q)
 have spec {I}:I∈kept↔I∈parents∧Native I (r+1) Q:=mem_filter
 have ambientPrime:Irreducible (toJet G):=by
  rw[←lOG]
  exact(MulEquiv.irreducible_iff lNN.lOF).mpr irr
 have proper:IsRelPrime (toJet G) (toJet Q):=by
  apply ambientPrime.isRelPrime_iff_not_dvd.mpr
  rwa[←lOG,←lOG,map_dvd_iff]
 refine⟨kept,fun _ hin=>(spec.mp hin).1,fun _ hin=>(spec.mp hin).2,?_,?_⟩
 · intro c
   apply mHq.mHw G Q s t kept (r+1) (Nat.succ_pos _) c irr.ne_zero
    (fun hz=>avoid (hz ▸ dvd_zero G)) proper js jt (mJm irr.ne_zero gs _) qt
   intro I hi
   obtain⟨p,d,g⟩:=on I (spec.mp hi).1
   exact⟨p,d,g,mHq.mHv p d Q r small
    (fun w hw=>(spec.mp hi).2 w (Nat.lt_succ_of_le hw))⟩
 · intro I inside fails
   exact mI6 qt (fun pass=>fails (spec.mpr ⟨inside,pass⟩))
end fAU.mIY
end
end Merged_R6960ExceptionalStage
end
section
section Merged_R6966ProofFarSourceData
namespace lBH.mIZ
open mIy (Request)
open fAU
def helper(test:mru.mI0):Request:=
 ⟨mru.mJa,10,test.slope,test.agd,test.seed⟩
end lBH.mIZ
end Merged_R6966ProofFarSourceData
end
