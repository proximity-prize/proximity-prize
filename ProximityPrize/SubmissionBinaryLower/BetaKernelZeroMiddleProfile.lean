import ProximityPrize.SubmissionBinaryLower.CrossPlan431
set_option Elab.async false
set_option linter.all false
section UnitGroupOfExteriorGraphCapture6411
section
namespace ProximityPrize.SubmissionBinaryLower.dg0
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def tT:sN.qZ:=
 ⟨6200,2600,1068,1518,357,17917,28317,30646296071,437542245,429111982,429221182,5936200000000000000,true,186446904382,3,
  ⟨true,1345,10836227700,181,104,427742,13827481058,24661611606,0,0⟩,⟨true,1345,10836227700,181,104,427742,13827481058,42410589711,0,0⟩,
  46595759,477990942522,2931022900,501209291992166150,6476269751671993893600,59062238823033376450,56326199402200,3811062102900,
  46567443,477584051308,2927642900,500782636097533543,6469225559547073167208,58980315032943481450,56248070704800,3805203437100,
  81944616000,415104864363150,81918911100,414943036959750,81890056000,414743216254850,92581744803,490668436499762,92490996410,490030626698410,115741299246,667522630499738,115635176189,666714618873940,131757876321,798968326330388,131604763230,797730161831130⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,k3t,k3s,k3r,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 21513613275 2600 21508370400 2599 22787137071 (-2136) 900 (-1422)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-5989542914419325201066) 19982169992080946 49523054232625160 24759315801259360 (-22930950171884286) 456232082161912 (-1450335012057100)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-5989801731359538994820) 19982168269085555 49523317369163370 24759581073074970 (-22929132774396620) 455134707145624 (-1450443334844400)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-5990188233105257112720) 19982059946298255 49523584497323370 24759848201234970 (-22929245328396620) 455312542465624 (-1450226564209800)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-11979085814882043195760) 39964339937594449 99046108349840318 49518631544818918 (-45861900290329568) 912464163259964 (-2900670020734200)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-11979603448762470783268) 39964336491603667 99046634622916738 49519162088450138 (-45858265495354236) 910269413227388 (-2900886666308800)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-11980376452253907019068) 39964119846029067 99047168879236738 49519696344770138 (-45858490603354236) 910625083867388 (-2900453125039600)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:299784*1000000<=1000000*t+2478426*n₀+1239127*n₁-1147673*n₃-72576*tau+22780*E):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b]
 ·apply sN.agm Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI acz];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI acC];linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI acA];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI acD];linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI acB];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI acE];linarith only[f,d,e,k,h,l,g,j,c,a,b]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=aCF.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
end ProximityPrize.SubmissionBinaryLower.dg0
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.MX
open ubi ubw ucq ucK
open umc up3 Fe.Gl Fa
open scoped Classical BigOperators
variable {K:Type} [Field K] [CharP K 2]{I:Type*} [DecidableEq I]
local notation "Tri" => BiPoly (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
noncomputable def umZ:K[X] →+* Tri:=C.comp (Polynomial.mapRingHom C)
lemma mGP{p:K[X]}(a:p≠0):umZ p≠0:=
 C_ne_zero.mpr ((Polynomial.map_ne_zero_iff C_injective).mpr a)
lemma mGs(p:K[X])(a:p≠0)(w:ℕ):
  tG (umZ p) w=p.natDegree:=by
 rw[show umZ p=C (p.map C) from rfl,esW]
 ·exact natDegree_map_eq_of_injective C_injective p
 ·exact(Polynomial.map_ne_zero_iff C_injective).mpr a
lemma hSC(p:K[X])(z:K)(P:K[X]):
  BCHKSSubstitutionVanish.triEval (umZ p) z P=p:=by
 rw[<-uiw.dqN]
 have h:(evalRingHom z).comp C=RingHom.id K:=by ext c;simp
 simp[umZ,uiw.bOt,Polynomial.map_map,h]
lemma mGO(p:K[X]){a:K}(b:p.eval a≠0)(y:K[X]):
  Da (umZ p) a y=0:=by
 have c:GU (umZ p) a=C (C (p.eval a)):=by
  simp[GU,umZ,eval_map,eval₂_at_apply]
 have d:GU (umZ p) a≠0:=by rw[c];simpa using b
 exact Nat.eq_zero_of_le_zero ((fs1 a y d).trans_eq (natDegree_C _))
lemma hHJ(p:K[X])(a:K)(b:p.eval a≠0):
  IsCoprime ((X:K[X])-C a) p:=by
 apply(irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
 exact fun h=>b (dvd_iff_isRoot.mp h)
lemma lNY(p:K[X])(r:p≠0)(x:I↪K)(S:Finset I)
  (b n w cap f:ℕ)(d: ∀ i,p.eval (x i)≠0)(Q:Tri)(s:Q≠0)
  (k:amW x S b∣Q)(g:umZ (p^n)∣Q)
  (u:tG Q w<=cap+n*p.natDegree)
  (v: ∀ j a,((Q.coeff j).coeff a).natDegree<=f):
  ∃ U:Tri,U≠0/\Q=amW x S b*umZ (p^n)*U /\
   U.natDegree<=Q.natDegree/\tG U w+2*b*S.card<=cap /\
   (∀ j a,((U.coeff j).coeff a).natDegree<=f) /\
   (∀ i (y:K[X]),Da Q (x i) y<=(if i∈S then 2*b else 0)+Da U (x i) y) /\
   ∀ (z:K)(P:K[X]),BCHKSSubstitutionVanish.triEval Q z P=0->BCHKSSubstitutionVanish.triEval U z P=0:=by
 classical
 have t:IsCoprime (amW x S b) (umZ (p^n)):=by
  apply IsCoprime.prod_left
  intro i A
  have h:=((hHJ p (x i) (d i)).pow (m:=2*b) (n:=n)).map umZ
  simpa [umZ,alk] using h
 obtain⟨U,eq⟩:=t.mul_dvd k g
 have l:U≠0:=fun h=>s (by rw[eq,h,mul_zero])
 have o:=mGP (pow_ne_zero n r)
 have q:=bnv x S b
 have c:=mul_ne_zero q o
 refine⟨U,l,eq,?_,?_,u8K Q _ U s eq _ v,?_,?_⟩
 ·rw[eq,natDegree_mul c l];omega
 ·rw[eq,uwM _ _ _ c l,uwM _ _ _ q o,
   b9V,mGs _ (pow_ne_zero n r),natDegree_pow] at u
  omega
 ·intro i y
  rw[eq,u7g c l,u7g q o,mGO (p^n) (by simpa using pow_ne_zero n (d i)) y,add_zero]
  exact Nat.add_le_add_right (ord_le x S b i y) _
 ·intro z P e
  rw[eq,uiw.u89,uiw.u89,hSC] at e
  exact(mul_eq_zero.mp e).resolve_left (mul_ne_zero (b0l x S b z P) (pow_ne_zero n r))
lemma mgm[Fintype I](x:I↪K)(p Q:K[X])(f:p≠0)
  (b: ∀ i,p.eval (x i)≠0)(n:ℕ)(m:I->ℕ)
  (d: ∀ i,(X-C (x i))^(m i)∣Q)(extra:p^n∣Q)
  (a:Q.natDegree<(∑ i,m i)+n*p.natDegree):Q=0:=by
 classical
 obtain⟨U,eq⟩:=extra
 by_contra g
 have e:U≠0:=fun h=>g (by rw[eq,h,mul_zero])
 have c (i:I):(X-C (x i))^(m i)∣U:=by
  have h:=(hHJ p (x i) (b i)).pow (m:=m i) (n:=n)
  apply h.dvd_of_dvd_mul_left
  exact eq ▸ d i
 rw[eq,natDegree_mul (pow_ne_zero n f) e,natDegree_pow] at a
 exact e (ueP.cNe x U m c (by omega))
end ProximityPrize.SubmissionBinaryLower.MX
end
namespace ProximityPrize.SubmissionBinaryLower.MX
open Polynomial ubi ubw ucq
open ucK uck ucz DG ujb
open LA ukL Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [Fintype R]
lemma lWA(F G:ContactPoly (Polynomial K))(a:K[X])(z:K)
  (P:K[X])(s n:ℕ)(e:F.natDegree<=1)(f:G.natDegree<=s)
  (d:evalContact (ubu F z) P=0)
  (g:IsCoprime a (((ubu F z).coeff 1).eval P))
  (c:umZ (a^n)∣resultant F G 1 s):
  a^n∣evalContact (ubu G z) P:=by
 obtain⟨v,hv⟩:=c
 let φ:=Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
 have h:=congrArg (fun Q=>(φ Q).eval P) hv
 have b:(φ (resultant F G 1 s)).eval P =
   ((ubu F z).coeff 1).eval P^s*evalContact (ubu G z) P:=by
  rw[<-Polynomial.resultant_map_map F G 1 s φ]
  exact ul7.uzM (ubu F z) (ubu G z) P s
   (natDegree_map_le.trans e) (natDegree_map_le.trans f) d
 change (φ (resultant F G 1 s)).eval P=(φ (umZ (a^n)*v)).eval P at h
 rw[b,map_mul,eval_mul] at h
 change _=BCHKSSubstitutionVanish.triEval (umZ (a^n)) z P*_ at h
 rw[hSC] at h
 exact g.pow.dvd_of_dvd_mul_left ⟨_,h⟩
lemma lks{w W WF s q T H J:ℕ}
  (hw:1< w)(hs:1<=s)
  (x:I↪K)(y:I->K[X])(f:R->I)(O:E->I)
  (k m b:I->ℕ)(br c:R->ℕ)(be er:E->ℕ)
  (wl: ∀ i,b i≠0 ->
   (∃ r:R,f r=i/\br r=b i)\/(∃ r:E,O r=i/\be r=b i))
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (V:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (wr:Irreducible F)(g:F.natDegree=1)(wq:contactDeriv F=0)
  (quartic:(F.coeff 1).natDegree=4)
  (wt: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (B: ∀ r,2*c r+3*s<=UL (m (f r)) (k (f r)) s)
  (t: ∀ r,al1 (x (f r)) (y (f r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (f r))))
  (wd: ∀ r,GU (F.coeff 1) (x (f r))≠0)
  (u:afD K w W s q T)(v:Aux K m k s 1 q T H)
  (A:K[X])(pn:A≠0)(wi: ∀ i,A.eval (x i)≠0)(extra:ℕ)
  (wn:umZ (A^extra)∣resultant F (source q T u) 1 s)
  (wp:resultant F (source q T u) 1 s≠0)
  (wm:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (o: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*akf (decode (alw q (T-H)) (v i))) (m i))
  (D: ∀ r,∀ l< br r,∀ j,2*c r+3*s<=2*l+j->j<=J+4*s ->
   ((DG.phi F (x (f r)) (y (f r)) u).coeff j).coeff (2*l)=0)
  (L:E->Nu K)
  (S: ∀ r,(localized (x (O r)) (y (O r)) fc).coeff 0=
   (X:Nu K)^(er r)*L r)
  (M: ∀ r,ato (localized (x (O r)) (y (O r)) fc)
   ((X:Nu K)^(er r)) (L r) (be r) (ug8.alc (x (O r)) (y (O r)) u)):
  ∃ afx:Finset K,afx.card<=Fintype.card R*H /\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<=T+s*H) /\
   (∀ i,ahY (resultant F (source q T u) 1 s) (x i) (y i) (UL (m i) (k i) s)) /\
   ∀ z∉afx,∀ P:K[X],P.natDegree<=w->evalContact (ubu F z) P=0 ->
    IsCoprime A (((ubu F z).coeff 1).eval P) ->
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i)+extra*A.natDegree ->
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have wj:0< w:=by omega
 obtain⟨Gi,Gs,Gw,Gz⟩:=unI wj u
 have wh:F.coeff 1≠0:=by rw[<-g,coeff_natDegree];exact leadingCoeff_ne_zero.mpr wr.ne_zero
 have wc (i:I):ahY Q (x i) (y i) (UL (m i) (k i) s):=by
  change ahY (resultant F G 1 s) (x i) (y i) _
  rw[V]
  have p:=u2Y wj hs (x i) (y i) fc (decode (width q T) u)
   (decode (alw q (T-H)) (v i)) (V ▸ wh) (wt i) (o i)
  simpa only[G,source,UL] using p
 have wa (r:R):ahY Q (x (f r)) (y (f r)) (2*c r+3*s):=by
  intro a j wf
  exact wc (f r) a j (wf.trans_le (B r))
 obtain⟨afx,count,safe⟩:=u1O.afx F q H height
  (fun r:R=>x (f r)) Finset.univ
  (fun r _=>u1O.cpE F _ _ (wd r) (t r))
 have ws (r:R):C ((X:(Polynomial K)[X])-C (C (x (f r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (f r)) (y (f r)) (c r) (br r) s J
   g.le Gs wq Gi _ wm (wa r) (D r)
  rintro⟨a,h⟩
  exact wd r (by simp[GU,h])
 have wo (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=DG.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 refine⟨afx,by simpa only[Finset.card_univ] using count,wo,wc,?_⟩
 intro z hz P pd N wg wk
 let n (i:I):=if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
 have wu (i:I):(X-C (x i))^(n i)∣evalContact (ubu G z) P:=by
  by_cases h:P.eval (x i)=(y i).eval z
  ·simp only[n,ite_eq_left h]
   exact urK.al6 (x i) (y i) z P fc (decode (width q T) u)
    (akf (decode (alw q (T-H)) (v i))) (m i) (o i) (V ▸ N) h
  simp only[n,ite_eq_right h]
  by_cases d:b i=0
  ·simp[d]
  rcases wl i d with ⟨r,hr,dR⟩|⟨r,hr,dE⟩
  ·have we:br r=b (f r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-we]
   exact und.cpF F G (x (f r)) (y (f r)) z P s (br r)
    g.le Gs N (t r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (ws r)
  ·have we:be r=b (O r):=dE.trans (congrArg b hr).symm
   rw[<-hr,<-we]
   exact u9N.cpB (x (O r)) (y (O r)) z P fc (decode (width q T) u)
    (er r) (be r) (L r) (S r) (M r) (V ▸ N) (hr.symm ▸ h)
 have dG:=uy6 w W hw.le (ubu G z) P pd
  (urK.uzR w W G Gw z)
 have U:=lWA F G A z P s extra g.le Gs N wg wn
 letI:=Classical.decEq I
 have wb:=mgm x A _ pn wi extra n wu U (dG.trans_lt wk)
 exact uxP F G 1 s g.le Gs (by omega) z P N wb
lemma lkr{w W WF s q T H J:ℕ}
  (hw:1< w)(hs:1<=s)
  (x:I↪K)(y:I->K[X])(c:R->I)(C:E->I)
  (k m b:I->ℕ)(br:R->ℕ)(be er:E->ℕ)
  (Q: ∀ i,b i≠0 ->
   (∃ r:R,c r=i/\br r=b i)\/(∃ r:E,C r=i/\be r=b i))
  (G:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (N:F=∑ e,cC (G e)*ucS e.1)(height:mixed q F<=H)
  (wc:Irreducible F)(t:F.natDegree=1)(O:contactDeriv F=0)
  (quartic:(F.coeff 1).natDegree=4)
  (S: ∀ i,twOrdGE (localized (x i) (y i) G) (k i))
  (D: ∀ r,k (c r)=2)
  (wa: ∀ r,GU (F.coeff 1) (x (c r))≠0)
  (u:afD K w W s q T)(v:Aux K m k s 1 q T H)
  (g:K[X])(pn:g≠0)(M: ∀ i,g.eval (x i)≠0)(extra:ℕ)
  (V:umZ (g^extra)∣resultant F (source q T u) 1 s)
  (B:resultant F (source q T u) 1 s≠0)
  (U:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (o: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) G*akf (decode (alw q (T-H)) (v i))) (m i))
  (f: ∀ r,∀ l< br r,∀ j,2*m (c r)+3*s<=2*l+j->j<=J+4*s ->
   ((DG.phi F (x (c r)) (y (c r)) u).coeff j).coeff (2*l)=0)
  (L:E->Nu K)
  (A: ∀ r,(localized (x (C r)) (y (C r)) G).coeff 0=
   (X:Nu K)^(er r)*L r)
  (n: ∀ r,ato (localized (x (C r)) (y (C r)) G)
   ((X:Nu K)^(er r)) (L r) (be r) (ug8.alc (x (C r)) (y (C r)) u)):
  ∃ afx:Finset K,afx.card<=Fintype.card R*H /\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<=T+s*H) /\
   (∀ i,ahY (resultant F (source q T u) 1 s) (x i) (y i) (UL (m i) (k i) s)) /\
   ∀ z∉afx,∀ P:K[X],P.natDegree<=w->evalContact (ubu F z) P=0 ->
    IsCoprime g (((ubu F z).coeff 1).eval P) ->
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i)+extra*g.natDegree ->
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 have wb:0< w:=by omega
 have d (r:R):2*m (c r)+3*s<=UL (m (c r)) (k (c r)) s:=by
  rw[D r]
  simp only[UL,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3,le_refl]
 have p (r:R):al1 (x (c r)) (y (c r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (c r))):=by
  have h:=S (c r)
  rw[D r] at h
  simpa only[und.top F _ _ quartic.le] using
   u9P.form wb (x (c r)) (y (c r)) G F N h t O quartic.le
 exact lks hw hs x y c C k m b br (fun r=>m (c r)) be er Q
  G F N height wc t O quartic S d p wa
  u v g pn M extra V B U o f L A n
end ProximityPrize.SubmissionBinaryLower.MX
namespace ProximityPrize.SubmissionBinaryLower.ujV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubi ubw NQ
open lY lY.kA VE Ew
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
lemma eg1(D:kA)(a:D.gj 1=0):
  D.f1=C (D.gj 2)*X^4+C (D.gj 0):=by
 rw[D.umE,Fin.sum_univ_three]
 norm_num[a,add_comm]
private lemma mnb(D:kA)(a:D.gj 1=0)(x y:K):
  tU x y D.f1=C ((D.gj 2).comp (C x+X))*X^4+
   C ((D.gj 2*(C y)^4+D.gj 0).comp (C x+X)):=by
 have t:(C (C y)+X:BiPoly K)^4=(C (C y))^4+X^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,<-pow_mul,<-pow_mul]
 rw[eg1 D a,uwC,ukZ,aLu,uoE,bcU,t,
  aLu,mul_add]
 simp only[<-map_pow,<-map_mul,add_comp,mul_comp,C_comp]
 rw[map_add]
 ring
lemma u2U(D:kA)(a:D.gj 1=0)(i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.gj 2*(C (D.y i))^4+D.gj 0:=by
 apply uum
 intro n b
 have h:=(D.unm i).2 n 0 (by omega)
 change ((tU (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff 0).coeff n=0 at h
 rw[mnb D a] at h
 simpa only[coeff_add,coeff_C_mul_X_pow,if_neg (by decide:(0:ℕ)≠4),
  zero_add,coeff_C,ite_true] using h
lemma l5U(D:kA)(b:D.gj 1=0)
  (d:2*(D.W_F+1-5*wY)+2097152+(D.W_F+1-wY)<
   4*((Finset.univ:Finset I).filter fun i=>2<=D.k i).card):
  ∃ κ:K[X],hasseDeriv 2 jF=κ*jF.derivative/\op (D.gj 2) κ (jF*D.gj 0)=0:=by
 obtain⟨κ,kd,rel⟩:=Hv.u7l
 refine⟨κ,rel,?_⟩
 apply l7P BinaryIRSProfile.domain D.y
  ((Finset.univ:Finset I).filter fun i=>2<=D.k i) (D.gj 2) (D.gj 0) jF κ rel kd
 ·intro i e
  have k:=(Finset.mem_filter.mp e).2
  exact(pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans (u2U D b i)
 ·intro i _
  exact Hv.ujw i
 ·have a:=D.uh3 2
  have c:=D.uh3 0
  have M:=Hv.UZ
  have f:(D.gj 2).natDegree<=D.W_F+1-5*wY:=a
  have g:(D.gj 0).natDegree<=D.W_F+1-wY:=c
  omega
end ProximityPrize.SubmissionBinaryLower.ujV
namespace ProximityPrize.SubmissionBinaryLower.uqc
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N jF)
open ubi ubw NQ
open lY lY.kA lY.pX
open Hv Fl ueD ujV
open ubQ (uj9 ujo)
open Ef (HV)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private lemma ed9{R:Type*} [CommRing R] [CharP R 2](u v:R):
  (u+v)^4=u^4+v^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  <- pow_mul,<- pow_mul]
lemma ur4{R:Type*} [CommRing R] [CharP R 2](p:R[X]):
  (p^2).derivative=0:=by
 have a:((2:ℕ):R)=0:=CharP.cast_eq_zero R 2
 rw[derivative_pow,a,map_zero,zero_mul,zero_mul]
lemma dg3{R:Type*} [CommRing R] [CharP R 2](p:R[X]):
  (p^4).derivative=0:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul]
 exact ur4 _
private lemma edO{D:kA}(S:pX D):
  S.p.comp (X^2)≠0:=
 fun z=>S.hp ((uhb _).mp z)
private lemma mgf{D:kA}(S:pX D)
  (a:D.gj 1=0):
  S.M21=0/\S.M10=0:=by
 have b:S.p.comp (X^2)≠0:=edO S
 obtain⟨ab,_,bc⟩:=uuj S
 rw[a,mul_zero,derivative_zero] at ab
 rw[a,zero_mul,derivative_zero] at bc
 exact⟨(uhb _).mp ((mul_eq_zero.mp ab.symm).resolve_left b),
  (uhb _).mp ((mul_eq_zero.mp bc.symm).resolve_left b)⟩
private lemma mgg{D:kA}(S:pX D)
  (a:D.gj 1=0):
  D.Pj 1=0/\D.Bj 1=0:=by
 have b:D.Bj 1=0:=by
  have h:=ulj D 1
  rw[a,derivative_zero] at h
  exact(uhb _).mp h.symm
 have c:D.Pj 1=0:=by
  have h:=uk2 S 1
  rw[a,zero_mul,derivative_zero] at h
  exact(uhb _).mp ((mul_eq_zero.mp h.symm).resolve_left (edO S))
 exact⟨c,b⟩
lemma uoi{D:kA}(S:pX D)
  (m:D.gj 1=0)(y:K):
  let a:=D.gj 2
  let b:=D.gj 0+a*C (y^4)
  let B:=(D.ahV y 2).comp (X^2)
  let d:=(D.ahV y 0).comp (X^2)
  let W:=(a*D.gj 0).derivative
  let δ:=S.p.comp (X^2)
  let U:=S.M20.comp (X^2)
  W=δ*U /\
  (a*b).derivative=W /\
  W≠0 /\
  b≠0 /\
  a*d+b*B=(S.R+C y*δ)*U /\
  D.ResY=a*(a*d+b*B)^4+b*W^4:=by
 dsimp only
 set a:=D.gj 2
 set c:=D.gj 0
 set b:=c+a*C (y^4)
 set B:=(D.ahV y 2).comp (X^2)
 set d:=(D.ahV y 0).comp (X^2)
 set W:=(a*c).derivative
 set δ:=S.p.comp (X^2)
 set U:=S.M20.comp (X^2)
 have M:δ≠0:=edO S
 have w:W=δ*U:=(uuj S).2.1
 have k:(a*b).derivative=W:=by
  have N:a*b=a*c+a^2*C (y^4):=by dsimp[b];ring
  have n:(a^2*C (y^4)).derivative=0:=by
   rw[derivative_mul,ur4,derivative_C,zero_mul,mul_zero,add_zero]
  rw[N,derivative_add,n,add_zero]
 obtain⟨hM21,hM10⟩:=mgf S m
 have H:S.Q2=S.M20^2:=by
  unfold pX.Q2
  rw[hM21,hM10,mul_zero,add_zero]
 have f:D.ResY=S.H1*U^4:=by
  rw[S.edi,H,pow_comp]
  dsimp[U]
  ring
 have J:U≠0:=by
  intro z
  apply D.aQX
  rw[f,z,zero_pow (by decide),mul_zero]
 have t:W≠0:=by
  rw[w]
  exact mul_ne_zero M J
 have x:b≠0:=by
  intro z
  apply t
  rw[<- k,z,mul_zero,derivative_zero]
 obtain⟨hP1,hB1⟩:=mgg S m
 have O:B=(D.Pj 2).comp (X^2)+C y*a.derivative:=by
  dsimp[B,a]
  unfold kA.ahV kA.Bsh
  simp only[Fin.val_two,add_comp,mul_comp,C_comp,<- ulj D 2]
 have e:b.derivative=c.derivative+C (y^4)*a.derivative:=by
  dsimp[b]
  rw[derivative_add,derivative_mul,derivative_C,mul_zero,add_zero]
  ring
 have P:d=(D.Pj 0).comp (X^2)+C (y^4)*(D.Pj 2).comp (X^2) +
   C y*b.derivative:=by
  dsimp[d]
  rw[e]
  unfold kA.ahV kA.Bsh
  simp only[Fin.val_zero,hP1,hB1,mul_zero,add_zero,add_comp,mul_comp,C_comp,
   <- ulj D 0,<- ulj D 2]
  dsimp[a,c]
 have j:a*d+b*B=(S.R+C y*δ)*U:=by
  apply mul_left_cancel₀ M
  have G:δ*(D.Pj 0).comp (X^2)=c.derivative*S.R+c*S.R.derivative:=by
   have h:=uk2 S 0
   rw[derivative_mul] at h
   exact h.symm
  have q:δ*(D.Pj 2).comp (X^2)=a.derivative*S.R+a*S.R.derivative:=by
   have h:=uk2 S 2
   rw[derivative_mul] at h
   exact h.symm
  have l:δ*U=a.derivative*b+a*b.derivative:=by
   rw[<- w,<- k,derivative_mul]
  have v:δ*d=b.derivative*S.R+b*S.R.derivative+C y*δ*b.derivative:=by
   rw[P]
   have g:δ*((D.Pj 0).comp (X^2)+C (y^4)*(D.Pj 2).comp (X^2) +
     C y*b.derivative) =
     (δ*(D.Pj 0).comp (X^2))+C (y^4)*(δ*(D.Pj 2).comp (X^2)) +
     C y*δ*b.derivative:=by ring
   rw[g,G,q,e]
   dsimp[b]
   ring
  have u:δ*B=a.derivative*S.R+a*S.R.derivative+C y*δ*a.derivative:=by
   rw[O]
   have g:δ*((D.Pj 2).comp (X^2)+C y*a.derivative) =
     (δ*(D.Pj 2).comp (X^2))+C y*δ*a.derivative:=by ring
   rw[g,q]
  have o:δ*(a*d+b*B)=a*(δ*d)+b*(δ*B):=by ring
  have r:δ*((S.R+C y*δ)*U)=(S.R+C y*δ)*(δ*U):=by ring
  rw[o,r,v,u,l]
  have n:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  linear_combination n*(a*b*S.R.derivative)
 have A:S.H1=a*(S.R+C y*δ)^4+b*δ^4:=by
  unfold pX.H1
  rw[m,mul_zero,add_zero,ed9,mul_pow,<- map_pow]
  dsimp[b,δ,a,c]
  have n:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  linear_combination -n*(a*C (y^4)*δ^4)
 have s:D.ResY=a*(a*d+b*B)^4+b*W^4:=by
  rw[f,A,j,w]
  ring
 exact⟨w,k,t,x,j,s⟩
lemma u9L{D:kA}(S:pX D)
  (x:D.gj 1=0)(R T:E)
  (e:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  ∃ (μ:K)(d r:K[X]),μ≠0/\d≠0/\r≠0 /\
   (D.gj 2*D.gj 0).derivative*d^4=C μ*(D.gj 2)^2*jF^2*r^4 /\
   ∀ y:K,∃ d₀ v:K[X],d₀≠0 /\
    C μ*(D.gj 2*(D.gj 0+D.gj 2*C (y^4))*d₀^4) =
     (D.gj 2*D.gj 0).derivative*jF*d₀^4+C μ*((D.gj 2)^2*v^4):=by
 set a:=D.gj 2
 set c:=D.gj 0
 set δ:=S.p.comp (X^2)
 set M:=jF
 set W:=(a*c).derivative
 have O:W≠0:=(uoi S x 0).2.2.1
 have G:δ≠0:=edO S
 have V:a≠0:=D.GV
 obtain⟨rN,rD,hrD,hR⟩:=IsFractionRing.div_surjective (A:=K[X]) R
 obtain⟨tN,tD,htD,hT⟩:=IsFractionRing.div_surjective (A:=K[X]) T
 have k:rD≠0:=nonZeroDivisors.ne_zero hrD
 have l:tD≠0:=nonZeroDivisors.ne_zero htD
 set d:=rD*tD
 set n:=rN*tD
 set B:=tN*rD
 have m:d≠0:=mul_ne_zero k l
 have w:Function.Injective ji:=IsFractionRing.injective K[X] E
 have t (p:K[X])(hp:p≠0):ji p≠0:=
  fun h=>hp (w (h.trans (map_zero ji).symm))
 have J:R=ji n/ji d:=by
  rw[<- hR]
  dsimp[n,d]
  rw[map_mul,map_mul]
  have F:=t rD k
  have h2:=t tD l
  field_simp
 have N:T=ji B/ji d:=by
  rw[<- hT]
  dsimp[B,d]
  rw[map_mul,map_mul]
  have F:=t rD k
  have h2:=t tD l
  field_simp
 have q:(D.f1.map ji).eval (Ec S) =
   ji a*(ji S.R/ji δ)^4+ji c:=by
  rw[(unF S).1]
  simp only[quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X,x,map_zero,zero_mul,
   add_zero]
  rfl
 rw[q,J,N] at e
 have g:ji (a*c*(δ*d)^4+a^2*(S.R*d)^4) =
   ji (a^2*M^3*(n*δ)^4+a^2*M^4*(B*δ)^4):=by
  have wa:=t a V
  have P:=t d m
  have U:=t δ G
  simp only[map_add,map_mul,map_pow]
  field_simp at e
  linear_combination ji a*e
 have f:a*c*(δ*d)^4+a^2*(S.R*d)^4 =
   a^2*M^3*(n*δ)^4+a^2*M^4*(B*δ)^4:=
  w g
 have b:=congrArg Polynomial.derivative f
 have H:(M^3).derivative=M^2*M.derivative:=by
  rw[show M^3=M^2*M by ring,derivative_mul,ur4 M,zero_mul,zero_add]
 simp only[derivative_add,derivative_mul,dg3,ur4,
  H,mul_zero,zero_mul,add_zero,zero_add] at b
 obtain⟨hMd,hμn,_⟩:=Hv.ue4
 rw[hMd] at b
 have s:W=a.derivative*c+a*c.derivative:=derivative_mul
 have j:δ^4*(W*d^4)=δ^4*(C (jF.coeff 1)*a^2*M^2*n^4):=by
  rw[s]
  linear_combination b
 have o:W*d^4=C (jF.coeff 1)*a^2*M^2*n^4:=
  mul_left_cancel₀ (pow_ne_zero 4 G) j
 have u:n≠0:=by
  intro z
  have i:W*d^4=0:=by rw[o,z,zero_pow (by decide),mul_zero]
  exact mul_ne_zero O (pow_ne_zero 4 m) i
 refine⟨jF.coeff 1,d,n,hμn,m,u,o, ?_⟩
 intro y
 refine⟨δ*d,S.R*d+M*(B*δ)+C y*(δ*d),mul_ne_zero G m, ?_⟩
 have Q:=eq_sub_of_add_eq f
 rw[CharTwo.sub_eq_add] at Q
 change C (jF.coeff 1)*(a*(c+a*C (y^4))*(δ*d)^4) =
   W*M*(δ*d)^4+_
 rw[mul_add a c,add_mul,Q,ed9,ed9,map_pow]
 linear_combination -(M*δ^4)*o
lemma mgi{D:kA}(S:pX D)
  (b:D.gj 1=0)(R T:E)
  (a:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  ∃ (μ:K)(d r:K[X]),μ≠0/\d≠0/\r≠0 /\
   (D.gj 2*D.gj 0).derivative*d^4=C μ*(D.gj 2)^2*jF^2*r^4:=by
 obtain⟨μ,d,r,hμ,hd,hr,h,_⟩:=u9L S b R T a
 exact⟨μ,d,r,hμ,hd,hr,h⟩
section PolyHelpers
variable {F:Type*} [Field F]
lemma uiK(p:F[X])(a:p≠0)(x:F)(n:ℕ):
  (p^n).rootMultiplicity x=n*p.rootMultiplicity x:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n a) a),ih,
   Nat.succ_mul]
lemma hQi(p:F[X])(x:F)(d:p.derivative≠0):
  p.rootMultiplicity x-1<=p.derivative.rootMultiplicity x:=by
 set k:=p.rootMultiplicity x with f
 by_cases e:k=0
 ·omega
 ·have b:(X-C x)^k∣p:=f ▸ pow_rootMultiplicity_dvd p x
  rcases b with ⟨q,g⟩
  have c:(X-C x)^k=(X-C x)^(k-1)*(X-C x):=by
   conv_lhs=>rw[<- Nat.sub_add_cancel (Nat.pos_of_ne_zero e),pow_succ]
  have a:(X-C x)^(k-1)∣p.derivative:=by
   rw[g,derivative_mul,derivative_pow]
   refine dvd_add ?_ ?_
   ·refine⟨C (k:F)*(X-C x).derivative*q, ?_⟩
    ring
   ·rw[c]
    exact⟨(X-C x)*q.derivative,by ring⟩
  exact(Polynomial.le_rootMultiplicity_iff d).mpr a
lemma fvx(p:F[X])(x:F)
  (j:p≠0)(h1:p.rootMultiplicity x=1):
  p.derivative.rootMultiplicity x=0:=by
 have a:(X-C x)^1∣p:=h1 ▸ pow_rootMultiplicity_dvd p x
 rw[pow_one] at a
 rcases a with ⟨q,f⟩
 have d:q.eval x≠0:=by
  intro e
  have b:X-C x∣q:=dvd_iff_isRoot.mpr e
  have g:(X-C x)^2∣p:=by
   rw[f,sq]
   exact mul_dvd_mul_left _ b
  have h:=(Polynomial.le_rootMultiplicity_iff j).mpr g
  omega
 have c:p.derivative.eval x≠0:=by
  rw[f,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
  exact d
 exact Polynomial.rootMultiplicity_eq_zero c
lemma u08(u:F)(a:u≠0)(x:F):
  (C u).rootMultiplicity x=0:=
 Polynomial.rootMultiplicity_eq_zero (by simpa using a)
private lemma mkZ[CharP F 2](p:F[X])(x:F)
  (g:p≠0)(b:p.IsRoot x)(a:p.derivative.eval x≠0):
  p.rootMultiplicity x=1:=by
 have d:1<=p.rootMultiplicity x:=(rootMultiplicity_pos g).mpr b
 have f:p.rootMultiplicity x<=1:=by
  by_contra e
  have c:(X-C x)^2∣p:=
   (pow_dvd_pow _ (by omega:2<=p.rootMultiplicity x)).trans (pow_rootMultiplicity_dvd p x)
  rcases c with ⟨q,h⟩
  apply a
  rw[h,derivative_mul,ur4,zero_mul,zero_add,
   eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow (by decide),zero_mul]
 omega
end PolyHelpers
lemma cbr:jF≠0:=by
 obtain⟨hMd,hμn,_⟩:=Hv.ue4
 intro z
 have a:jF.derivative=0:=by rw[z,derivative_zero]
 exact hμn (C_eq_zero.mp (hMd.symm.trans a))
lemma uup(i:I):
  (jF.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))=1:=by
 have c:jF.map ι≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr cbr
 have b:(jF.map ι).IsRoot (ι (BinaryIRSProfile.domain i)):=by
  rw[IsRoot,eval_map_apply,Hv.ujw i,map_zero]
 have a:(jF.map ι).derivative.eval (ι (BinaryIRSProfile.domain i))≠0:=by
  obtain⟨hMd,hμn,_⟩:=Hv.ue4
  rw[derivative_map,hMd,Polynomial.map_C,eval_C]
  exact fun z=>hμn (ι.injective (z.trans (map_zero ι).symm))
 exact mkZ (jF.map ι) _ c b a
lemma u5P(x:L)
  (a: ∀ i:I,ι (BinaryIRSProfile.domain i)≠x):
  (jF.map ι).rootMultiplicity x=0:=
 Polynomial.rootMultiplicity_eq_zero (Hv.u0m x a)
lemma u8D{p:K[X]}{a:K}{n:ℕ}
  (c:(X-C (a^2))^n∣p):
  (X-C (ι a))^(2*n)∣(p.comp (X^2)).map ι:=by
 rcases c with ⟨q,e⟩
 have b:p.comp (X^2)=(X-C a)^(2*n)*q.comp (X^2):=by
  rw[e,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
  have d:X^2-C (a^2)=(X-C a)^2:=by
   rw[CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_pow_char _ _ 2,map_pow]
  rw[d,<- pow_mul]
 rw[b,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
  Polynomial.map_C]
 exact dvd_mul_right _ _
lemma hUL(D:kA)(c:D.gj 1=0)
  (i:I)(d:D.k i=3):
  (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
 set x:=BinaryIRSProfile.domain i
 set y:=D.y i
 have b:=(D.unm i).2 0 4 (by omega)
 change ((tU x y D.f1).coeff 4).coeff 0=0 at b
 have a:tU x y D.f1 =
   C ((D.gj 2).comp (C x+X))*X^4 +
   C ((D.gj 2*(C y)^4+D.gj 0).comp (C x+X)):=by
  have t:(C (C y)+X:BiPoly K)^4=(C (C y))^4+X^4:=ed9 _ _
  rw[eg1 D c,uwC,ukZ,aLu,uoE,
   bcU,t,aLu,mul_add]
  simp only[<- map_pow,<- map_mul,add_comp,mul_comp,C_comp]
  rw[map_add]
  ring
 rw[a,coeff_add,coeff_C_mul_X_pow,ite_eq_left rfl,coeff_C,
  ite_eq_right (by decide:(4:ℕ)≠0),add_zero] at b
 simpa [Polynomial.coeff_zero_eq_eval_zero,eval_comp] using b
lemma fw0(D:kA)(b:D.gj 1=0)
  (i:I)(a:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0):
  (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
 have c:=congrArg (fun p:K[X]=>p.coeff 4) a
 rw[eg1 D b] at c
 simpa [coeff_add,coeff_C_mul_X_pow,coeff_C] using c
private lemma l7U{F:Type*} [Field F]
  (h a C₀ f B W:F[X])(x:F)(ℓ b:ℕ)
  (j:h≠0)(o:h=a*(a*f+C₀*B)^4+C₀*W^4)
  (z:(X-C x)^ℓ∣f)(y:(X-C x)^b∣B):
  min (5*a.rootMultiplicity x+4*ℓ)
   (min (a.rootMultiplicity x+4*C₀.rootMultiplicity x+4*b)
      (C₀.rootMultiplicity x+4*W.rootMultiplicity x)) <=
   h.rootMultiplicity x:=by
 set d:=a.rootMultiplicity x
 set c:=C₀.rootMultiplicity x
 set m:=W.rootMultiplicity x
 have q:(X-C x)^d∣a:=pow_rootMultiplicity_dvd a x
 have n:(X-C x)^c∣C₀:=pow_rootMultiplicity_dvd C₀ x
 have u:(X-C x)^m∣W:=pow_rootMultiplicity_dvd W x
 have r:(X-C x)^(d+ℓ)∣a*f:=by rw[pow_add];exact mul_dvd_mul q z
 have s:(X-C x)^(c+b)∣C₀*B:=by rw[pow_add];exact mul_dvd_mul n y
 set t:=min (d+ℓ) (c+b)
 have p:(X-C x)^t∣a*f+C₀*B:=
  dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans r)
   ((pow_dvd_pow _ (min_le_right _ _)).trans s)
 have k:(X-C x)^(d+4*t)∣a*(a*f+C₀*B)^4:=by
  rw[pow_add,mul_comm 4 t,pow_mul]
  exact mul_dvd_mul q (pow_dvd_pow_of_dvd p 4)
 have l:(X-C x)^(c+4*m)∣C₀*W^4:=by
  rw[pow_add,mul_comm 4 m,pow_mul]
  exact mul_dvd_mul n (pow_dvd_pow_of_dvd u 4)
 set e:=min (5*d+4*ℓ) (min (d+4*c+4*b) (c+4*m))
 have v:e<=d+4*t:=by dsimp[e,t];omega
 have w:e<=c+4*m:=by dsimp[e];omega
 have g:(X-C x)^e∣h:=by
  rw[o]
  exact dvd_add ((pow_dvd_pow _ v).trans k) ((pow_dvd_pow _ w).trans l)
 exact(Polynomial.le_rootMultiplicity_iff j).mpr g
lemma cLR{D:kA}(S:pX D)
  (d:D.gj 1=0)(y:K)(x:L)(ℓ b:ℕ)
  (g:(X-C x)^ℓ∣((D.ahV y 0).comp (X^2)).map ι)
  (f:(X-C x)^b∣((D.ahV y 2).comp (X^2)).map ι):
  min (5*((D.gj 2).map ι).rootMultiplicity x+4*ℓ)
   (min (((D.gj 2).map ι).rootMultiplicity x +
      4*((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x+4*b)
      (((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x +
      4*((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x)) <=
   (D.ResY.map ι).rootMultiplicity x:=by
 have c:=(uoi S d y).2.2.2.2.2
 have a:D.ResY.map ι =
   ((D.gj 2).map ι) *
    (((D.gj 2).map ι)*(((D.ahV y 0).comp (X^2)).map ι) +
     ((D.gj 0+D.gj 2*C (y^4)).map ι)*(((D.ahV y 2).comp (X^2)).map ι))^4 +
   ((D.gj 0+D.gj 2*C (y^4)).map ι)*((D.gj 2*D.gj 0).derivative.map ι)^4:=by
  have e:=congrArg (Polynomial.map ι) c
  simpa only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow] using e
 exact l7U (D.ResY.map ι) ((D.gj 2).map ι)
  ((D.gj 0+D.gj 2*C (y^4)).map ι) (((D.ahV y 0).comp (X^2)).map ι)
  (((D.ahV y 2).comp (X^2)).map ι) ((D.gj 2*D.gj 0).derivative.map ι) x ℓ b
  ((Polynomial.map_ne_zero_iff ι.injective).mpr D.aQX) a g f
lemma hEK(a C₀ m:ℕ)(d:a+C₀-1<=m)
  (e:m % 4=(2*a) % 4)(h1:a+C₀=1->m=0):
  a<=min (5*a) (min (a+4*C₀) (C₀+4*m)):=by
 by_cases f:a=0
 ·subst f;omega
 ·by_cases b:a=1
  ·subst b
   by_cases c:C₀=0
   ·subst c
    have:=h1 rfl
    omega
   ·omega
  ·omega
lemma hEF(a C₀ m:ℕ)(b:a+C₀-1<=m):
  a<=min (5*a) (min (a+4*C₀) (C₀+4*m))+1:=by
 omega
lemma hEG(a C₀ m:ℕ)(f:1<=C₀)(c:a+C₀-1<=m)
  (d:m % 4=(2*a+2) % 4)(h1:a+C₀=1->m=0):
  a+4<=min (5*a+8) (min (a+4*C₀) (C₀+4*m)):=by
 by_cases e:a=0
 ·subst e
  by_cases b:C₀=1
  ·subst b
   have:=h1 rfl
   omega
  ·omega
 ·omega
lemma hEH(a C₀ m:ℕ)(d:3<=C₀)(b:a+C₀-1<=m)
  (c:m % 4=(2*a+2) % 4):
  a+11<=min (5*a+16) (min (a+4*C₀) (C₀+4*m)):=by
 omega
lemma hEI(a C₀ m:ℕ)(d:1<=a)(e:3<=C₀)
  (b:a+C₀-1<=m)(c:m % 4=(2*a+2) % 4):
  a+12<=min (5*a+16) (min (a+4*C₀) (C₀+4*m)):=by
 omega
lemma hEJ(a C₀ m:ℕ)(d:1<=a)(e:5<=C₀)
  (b:a+C₀-1<=m)(c:m % 4=(2*a+2) % 4):
  a+27<=min (5*a+24) (min (a+4*C₀+8) (C₀+4*m)):=by
 omega
lemma cNd{D:kA}(S:pX D)
  (l:D.gj 1=0)(cap: ∀ i,D.k i<=3)
  (R T:E)
  (W:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (B:Finset L)(q: ∀ x∈B,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) /\
   ((D.gj 2).map ι).eval x=0/\((D.gj 0).map ι).eval x=0):
  2097176+16*D.n3+HV D+4*B.card <=
   8*(D.W_F-5242874)+12*D.n0+7*D.n1:=by
 obtain⟨μ,d,r,hμn,hdn,hrn,hWform⟩:=mgi S l R T W
 have wr:(D.gj 2*D.gj 0).derivative≠0:=(uoi S l 0).2.2.1
 have a: ∀ p:K[X],p≠0->p.map ι≠0:=
  fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have s: ∀ x:L,
   ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x % 4 =
    (2*((D.gj 2).map ι).rootMultiplicity x+2*(jF.map ι).rootMultiplicity x) % 4:=by
  intro x
  have hM:=congrArg (Polynomial.map ι) hWform
  simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] at hM
  have wA:=congrArg (fun p:L[X]=>p.rootMultiplicity x) hM
  have wo:(D.gj 2*D.gj 0).derivative.map ι≠0:=a _ wr
  have wt:(d.map ι)^4≠0:=pow_ne_zero 4 (a d hdn)
  have wb:ι μ≠0:=fun z=>hμn (ι.injective (z.trans (map_zero ι).symm))
  have N:C (ι μ)≠0:=C_ne_zero.mpr wb
  have M:((D.gj 2).map ι)^2≠0:=pow_ne_zero 2 (a _ D.GV)
  have F:(jF.map ι)^2≠0:=pow_ne_zero 2 (a jF cbr)
  have wu:(r.map ι)^4≠0:=pow_ne_zero 4 (a r hrn)
  rw[rootMultiplicity_mul (mul_ne_zero wo wt),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero N M) F) wu),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero N M) F),
   rootMultiplicity_mul (mul_ne_zero N M),
   uiK _ (a d hdn),
   uiK _ (a _ D.GV),
   uiK _ (a jF cbr),
   uiK _ (a r hrn),
   u08 _ wb,zero_add] at wA
  omega
 have f: ∀ (y:K)(x:L),
   ((D.gj 2).map ι).rootMultiplicity x +
    ((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x-1 <=
    ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x /\
   (((D.gj 2).map ι).rootMultiplicity x +
    ((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x=1 ->
    ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x=0):=by
  intro y x
  have wv:=(uoi S l y).2.1
  have wl:=(uoi S l y).2.2.2.1
  have wp:(D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι≠0:=
   a _ (mul_ne_zero D.GV wl)
  have H:((D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι).rootMultiplicity x =
    ((D.gj 2).map ι).rootMultiplicity x+((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x:=by
   rw[Polynomial.map_mul,
    rootMultiplicity_mul (mul_ne_zero (a _ D.GV) (a _ wl))]
  have wi:((D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι).derivative =
    (D.gj 2*D.gj 0).derivative.map ι:=by
   rw[derivative_map,wv]
  refine⟨?_, ?_⟩
  ·rw[<- H,<- wi]
   exact hQi _ x (wi.symm ▸ a _ wr)
  ·intro h1
   rw[<- wi]
   exact fvx _ x wp (H.trans h1)
 let b:I ↪ L:=⟨fun i=>ι (BinaryIRSProfile.domain i),
  fun _ _ e=>BinaryIRSProfile.domain.injective (ι.injective e)⟩
 let m:Finset L:=(Finset.univ:Finset I).map b
 let ext:Finset L:=((D.gj 2).map ι).roots.toFinset \ m
 let U:Finset L:=m∪ext
 have A:Disjoint m ext:=Finset.disjoint_sdiff
 have P:((D.gj 2).map ι).roots.toFinset⊆U:=by
  intro x hx
  by_cases h:x∈m
  ·exact Finset.mem_union_left _ h
  ·exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
 have wB:B⊆ext:=by
  intro x hx
  obtain⟨away,ax,_⟩:=q x hx
  refine Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr
   ((mem_roots (a _ D.GV)).mpr ax),?_⟩
  intro wy
  obtain⟨i,_,eq⟩:=Finset.mem_map.mp wy
  exact away i eq
 have wn: ∀ x∈ext,((D.gj 2).map ι).rootMultiplicity x+(if x∈B then 4 else 0) <=
   (D.ResY.map ι).rootMultiplicity x:=by
  intro x hx
  have wd: ∀ i:I,ι (BinaryIRSProfile.domain i)≠x:=by
   intro i hi
   exact(Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have j:=s x
  rw[u5P x wd,mul_zero,add_zero] at j
  obtain⟨hm_ge,h1⟩:=f 0 x
  have n:=cLR S l 0 x 0 0 (by simp) (by simp)
  by_cases hb:x∈B
  ·rw[if_pos hb]
   obtain⟨_,ax,cx⟩:=q x hb
   have wC:=(rootMultiplicity_pos (a _ D.GV)).mpr ax
   have cp:0<((D.gj 0+D.gj 2*C ((0:K)^4)).map ι).rootMultiplicity x:=by
    apply(rootMultiplicity_pos (a _ (uoi S l 0).2.2.2.1)).mpr
    simpa [Polynomial.IsRoot] using cx
   omega
  ·rw[if_neg hb,add_zero]
   exact(hEK _ _ _ hm_ge j h1).trans (by simpa using n)
 let u (i:I):Prop:=
  D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 let c (i:I):ℕ:=
  if D.k i=0 then 0
  else if D.k i=1 then 4
  else if D.k i=2 then (if u i then 12 else 11)
  else 27
 let g (i:I):ℕ:=if D.k i=0 then 1 else 0
 have wg: ∀ i:I,
   ((D.gj 2).map ι).rootMultiplicity (b i)+c i <=
    (D.ResY.map ι).rootMultiplicity (b i)+g i:=by
  intro i
  have j:=s (b i)
  change ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity (b i) % 4 =
    (2*((D.gj 2).map ι).rootMultiplicity (b i) +
     2*(jF.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))) % 4 at j
  rw[uup i,mul_one] at j
  obtain⟨hm_ge,h1⟩:=f (D.y i) (b i)
  have o:b i=ι (BinaryIRSProfile.domain i):=rfl
  have hL:(X-C (b i))^(2*D.k i)∣((D.ahV (D.y i) 0).comp (X^2)).map ι:=by
   rw[o]
   simpa only[Fin.val_zero,Nat.sub_zero] using
    u8D (D.upQ i 0).1
  have hB:(X-C (b i))^(2*(D.k i-2))∣((D.ahV (D.y i) 2).comp (X^2)).map ι:=
   u8D (D.upQ i 2).1
  have n:=cLR S l (D.y i) (b i) (2*D.k i) (2*(D.k i-2)) hL hB
  have O:(X-C (b i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
   have wa:=u2U D l i
   have wx:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
    rw[<- map_pow];ring
   rw[wx] at wa
   have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) wa
   rw[o]
   simpa only[Polynomial.coe_mapRingHom,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
  have wm:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
   a _ (uoi S l (D.y i)).2.2.2.1
  have w:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (b i):=
   (Polynomial.le_rootMultiplicity_iff wm).mpr O
  have ws:=cap i
  have V:D.k i=0\/D.k i=1\/D.k i=2\/D.k i=3:=by omega
  rcases V with t | t | t | t
  ·simp only[c,g,t, ↓reduceIte,add_zero]
   have ha:=hEF _ _ _ hm_ge
   rw[t] at n
   omega
  ·simp only[c,g,t,show (1:ℕ)≠0 by decide, ↓reduceIte,add_zero]
   rw[t] at n w
   have ha:=hEG _ _ _ (by omega) hm_ge j h1
   omega
  ·simp only[c,g,t,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,
    ↓reduceIte,add_zero]
   rw[t] at n w
   by_cases he:u i
   ·simp only[he, ↓reduceIte]
    have we:((D.gj 2).map ι).IsRoot (b i):=by
     rw[IsRoot,o,eval_map_apply,fw0 D l i he.2,map_zero]
    have v:1<=((D.gj 2).map ι).rootMultiplicity (b i):=
     (rootMultiplicity_pos (a _ D.GV)).mpr we
    have ha:=hEI _ _ _ v (by omega) hm_ge j
    omega
   ·simp only[he, ↓reduceIte]
    have ha:=hEH _ _ _ (by omega) hm_ge j
    omega
  ·simp only[c,g,t,show (3:ℕ)≠0 by decide,show (3:ℕ)≠1 by decide,
    show (3:ℕ)≠2 by decide, ↓reduceIte,add_zero]
   rw[t] at n w
   have we:((D.gj 2).map ι).IsRoot (b i):=by
    rw[IsRoot,o,eval_map_apply,hUL D l i t,map_zero]
   have v:1<=((D.gj 2).map ι).rootMultiplicity (b i):=
    (rootMultiplicity_pos (a _ D.GV)).mpr we
   have ha:=hEJ _ _ _ v (by omega) hm_ge j
   omega
 have wk:
   (∑ x∈m,((D.gj 2).map ι).rootMultiplicity x)+(∑ i:I,c i) <=
    (∑ x∈m,(D.ResY.map ι).rootMultiplicity x)+(∑ i:I,g i):=by
  simp only[m,Finset.sum_map,<- Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _=>wg i)
 have G:=Finset.sum_le_sum wn
 rw[Finset.sum_add_distrib,<- Finset.sum_filter,
   show ext.filter (fun x=>x∈B)=B from
    Finset.ext (fun x=>by simp only[Finset.mem_filter];exact⟨And.right,fun h=>⟨wB h,h⟩⟩),
   Finset.sum_const,smul_eq_mul] at G
 have wj:
   (∑ x∈U,((D.gj 2).map ι).rootMultiplicity x)+(∑ i:I,c i)+4*B.card <=
    (∑ x∈U,(D.ResY.map ι).rootMultiplicity x)+(∑ i:I,g i):=by
  rw[Finset.sum_union A,Finset.sum_union A]
  omega
 have wc:(∑ x∈U,((D.gj 2).map ι).rootMultiplicity x)=(D.gj 2).natDegree:=by
  rw[ujo _ _ P,natDegree_map_eq_of_injective ι.injective]
 have ww:(∑ x∈U,(D.ResY.map ι).rootMultiplicity x)<=D.ResY.natDegree:=by
  have h:=uj9 (D.ResY.map ι) U
  rwa [natDegree_map_eq_of_injective ι.injective] at h
 have J:=D.di5
 have wf:(∑ i:I,g i)=D.n0:=by
  unfold g kA.n0
  rw[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
 have Q:(∑ i:I,c i) =
   4*D.n1+11*D.n2+HV D+27*D.n3:=by
  have wz: ∀ i∈(Finset.univ:Finset I),c i =
    (if D.k i=1 then 4 else 0)+(if D.k i=2 then 11 else 0) +
    (if u i then 1 else 0)+(if 3<=D.k i then 27 else 0):=by
   intro i _
   have ws:=cap i
   dsimp only[c,u]
   by_cases h0:D.k i=0
   ·simp[h0]
   ·by_cases h1:D.k i=1
    ·simp[h1]
    ·by_cases h2:D.k i=2
     ·by_cases hf:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
      ·simp[h2,hf]
      ·simp[h2,hf]
     ·have h3:D.k i=3:=by omega
      simp[h3]
  rw[Finset.sum_congr rfl wz]
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one]
  unfold kA.n1 kA.n2 kA.n3 HV
  dsimp only[u]
  ring
 have wh:=D.asJ
 have wq:=D.hWF_lo
 change D.n0+D.n1+D.n2+D.n3=2097152 at wh
 change 5*1048575<=D.W_F+1 at wq
 change D.ResY.natDegree<=8*D.W_F-20*1048575+4+(D.gj 2).natDegree at J
 rw[wc,wf,Q] at wj
 omega
lemma mgh{D:kA}(S:pX D)
  (b:D.gj 1=0)(cap: ∀ i,D.k i<=3)
  (R T:E)
  (a:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  2097176+16*D.n3+HV D <=
   8*(D.W_F-5242874)+12*D.n0+7*D.n1:=by
 simpa using cNd S b cap R T a ∅ (by simp)
end ProximityPrize.SubmissionBinaryLower.uqc
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck ucz ucK LA
open Fa BCHKSSubstitutionVanish
open KW MX
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2]{I R:Type*} [Fintype I] [DecidableEq I] [Fintype R]
private lemma lsA{J:Type*} [Fintype J] [DecidableEq J]
  (base extra lI A W:ℕ)(k:0< base)(l:0< A)
  (R T Az:Finset J)(m b:J->ℕ)
  (j: ∀ i,m i=base+(if i∈R then extra else 0)+(if i∈T then lI else 0))
  (g: ∀ i,b i=if i∈R then extra else 0)
  (e:W<=2*(base*A+extra*R.card+lI*T.card)-1)
  (f:A<=Az.card)(c:T⊆Az):
  W<∑ i,if i∈Az then 2*m i else 2*b i:=by
 have h (i:J):(if i∈Az then 2*m i else 2*b i) =
   ((if i∈Az then 2*base else 0)+(if i∈R then 2*extra else 0)+
    (if i∈T then 2*lI else 0)):=by
  by_cases d:i∈Az
  ·simp only[ite_eq_left d,j]
   split_ifs<;>ring
  ·have a:i∉T:=fun h=>d (c h)
   simp only[ite_eq_right d,ite_eq_right a,g,add_zero,zero_add]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
 calc
  W<=2*(base*A+extra*R.card+lI*T.card)-1:=e
  _<2*(base*A+extra*R.card+lI*T.card):=by
   apply Nat.sub_lt _ (by decide)
   positivity
  _<=2*(base*Az.card+extra*R.card+lI*T.card):=
   Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left base f) _) _)
  _=_:=by ring
lemma uxF{w W WF s q T H J:ℕ}(hw:1< w)(hs:1<=s)(hH:H<=T)
  (x:I↪K)(y:I->K[X])(hy: ∀ i,(y i).natDegree<=q)
  (k m b:I->ℕ)(d:R->I)(N:R->ℕ)
  (marks: ∀ i,b i≠0 -> ∃ r,d r=i/\N r=b i)
  (R₀ T₀:Finset I)(base extra lI A:ℕ)(wl:0< base)(ap:0< A)
  (D: ∀ i∈R₀,∃ r,d r=i/\N r=extra)
  (hm: ∀ i,m i=base+(if i∈R₀ then extra else 0)+(if i∈T₀ then lI else 0))
  (hb: ∀ i,b i=if i∈R₀ then extra else 0)
  (S:W<=2*(base*A+extra*R₀.card+lI*T₀.card)-1)
  (U:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (V:F=∑ e,cC (U e)*ucS e.1)(height:mixed q F<=H)
  (C:Irreducible F)(h:F.natDegree=1)(wa:contactDeriv F=0)
  (g:wdeg w F<=WF)(wk:w-1<=WF)
  (G:Irreducible (adY F))(M:totalDegree F=5)
  (c:(F.coeff 1).natDegree=4)(B: ∀ j,(F.coeff j).natDegree<=5)
  (we: ∀ i,twOrdGE (localized (x i) (y i) U) (k i))
  (f: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) U) a b≠0)
  (wb: ∀ r,k (d r)=2)(wf: ∀ r,GU (F.coeff 1) (x (d r))≠0)
  (l:(∑ i,Fintype.card (FC (m i) s q T))+
    (∑ r,Fintype.card (DG.acV (m (d r)) s (N r) J (T+s*H)))+
    Fintype.card (Tg w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w W s q T J)+
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=Fintype.card R*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   Fe.Gl.tG Q w+2*extra*R₀.card<=W+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s<=Da Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z∉E,∀ (P:K[X])(Az:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    A<=Az.card->T₀⊆Az ->
    triEval Q z P=0:=by
 let O:=W/(w-1)
 have p:Fintype.card (akd Empty s O T H Empty.elim)=0:=by
  simp only[akd,Fintype.card_sigma,Fintype.sum_empty]
 have o:Fintype.card (alu Empty s O T H Empty.elim Empty.elim)=0:=by
  simp only[alu,Fintype.card_sigma,Fintype.sum_empty]
 have wj:
   (∑ i,Fintype.card (FC (m i) s q T))+
    (∑ r,Fintype.card (DG.acV (m (d r)) s (N r) J (T+s*H)))+
    Fintype.card (akd Empty s O T H Empty.elim)+
    Fintype.card (Tg w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w W s q T J)+
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H)))+
    Fintype.card (alu Empty s O T H Empty.elim Empty.elim):=by
  rw[p,o,add_zero,add_zero]
  exact l
 obtain⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl O) x y hy k m d
  (Empty.elim:Empty->I) N Empty.elim U F V height C h wa G M B we f
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) wj
 have wh:=uq4 F (source q T u) s J (B 0) c.le td
 obtain⟨Q',E,qn,qd,ec,zd,wt,ordQ,cap⟩:=urR hw hs x y d (Empty.elim:Empty->I)
  R₀ extra k m b N Empty.elim Empty.elim D (fun i hi=>Or.inl (marks i hi))
  U F V height C h wa g wk c we wb wf
  u v n wh pr re Empty.elim (fun x=>x.elim) (fun x=>x.elim)
 refine⟨Q',E,qn,qd,ec,zd,wt,ordQ,?_⟩
 intro z hz P Az pd wg wi wd t
 have wc:=lsA base extra lI A W wl ap R₀ T₀ Az m b hm hb S wd t
 exact cap z hz P Az pd wg wi wc
end ProximityPrize.SubmissionBinaryLower.udj
section
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def GJ:ℕ:=1476421
end ProximityPrize.SubmissionBinaryLower.ueX
end
namespace ProximityPrize.SubmissionBinaryLower.leS
open LG BE
open KW (qJ)
set_option maxHeartbeats 1500000
end ProximityPrize.SubmissionBinaryLower.leS
end
end UnitGroupOfExteriorGraphCapture6411
section UnitGroupOfGateMiddle41
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma lSc:
  oN 1048575 1154 13016 1155 =
   ![667590,513599240,0,538547066283380,466247122634836235,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma lSe:
  oN 1048575 1154 13016 13015 =
   ![14359960,97517197470,0,102254087183229750,889363091404757118765,0,0,0]:=by
 apply Iq 1048575 1154 13016 1155 5930 0 1154 0 1155 0 0 (by decide) _ _ lSc
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma lSd:
  oN 1048575 1154 13016 13016 =
   ![14361114,97532216780,0,102269836055547719,889568062977975485300,0,0,0]:=by
 rw[show (13016:ℕ)=13015+1 by decide,Xp,lSe]
 decide+kernel
private lemma lSf:
  ae3 1048575 1154 13016 =
   (14361114,97532216780,102269836055547719,889568062977975485300):=by
 rw[uj1,lSd];rfl
private lemma lR7:
  oN 1048575 1153 13011 1154 =
   ![666435,512266370,0,537149452789565,464634276662973725,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma lR9:
  oN 1048575 1153 13011 13010 =
   ![14342331,97358126858,0,102087289733257613,887569206772805808845,0,0,0]:=by
 apply Iq 1048575 1153 13011 1154 5928 0 1153 0 1154 0 0 (by decide) _ _ lR7
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma lR8:
  oN 1048575 1153 13011 13011 =
   ![14343484,97373127388,0,102103018913338235,887773843405654701065,0,0,0]:=by
 rw[show (13011:ℕ)=13010+1 by decide,Xp,lR9]
 decide+kernel
private lemma lSa:
  ae3 1048575 1153 13011 =
   (14343484,97373127388,102103018913338235,887773843405654701065):=by
 rw[uj1,lR8];rfl
private lemma hKi:
  rankKerD 4623 1154=21854664364/\tH 4623 1154=76122490599917:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma hKh:
  rankKerD 4623 1153=21837957273/\tH 4623 1153=76056360898575:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma hKg:
  rankKerD 4622 1153=21827957293/\tH 4622 1153=76007065396952:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma hKf:
  rankKerD 4621 1153=21817959620/\tH 4621 1153=75957791221237:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma hKe:
  rankKerD 5919 1154=36765738580/\tH 5919 1154=159683149491965:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma hKd:
  rankKerD 5916 1153=36697900710/\tH 5916 1153=159302287504992:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
attribute [local irreducible] rankKerD tH
def eeS(n₃:ℕ):ℕ:=2*(4623*GJ+1296*n₃)-1
noncomputable def uqH {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 4623+if i∈three f then 1296 else 0
def utg(q T H m k:ℕ):ℤ:=
 (rankKerD m 1154:ℤ)*(T+1)-q*tH m 1154 -
  ((rankKerD (m-k) 1153:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 1153)
def din(q T H:ℕ)(n₀ n₁ n₃:ℤ):ℤ:=
 let c:=utg q T H 4623 2
 2097152*c+n₀*(utg q T H 4623 0-c) +
  n₁*(utg q T H 4623 1-c)+n₃*(utg q T H 5919 3-c)
def uuY(q:ℕ)(W WF:ℤ)(H:ℕ)(n₀ n₁ n₃:ℤ):ℤ:=
 let T:=1639333691*q
 ((W+1)*(((T:ℤ)+1)*14361114-q*97532216780) -
  (((T:ℤ)+1)*102269836055547719-q*889568062977975485300)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*14343484-q*97373127388) -
  (((T:ℤ)-H+1)*102103018913338235-q*887773843405654701065)) -
 2*din q T H n₀ n₁ n₃
def u4Z(q:ℕ)(a:Bool)(t n₀ n₁ n₃:ℤ):ℤ:=
 if q=1 then
  if a=false then
   -8032937854583456305857+23513659208735540*t+65565455508295076*n₀+32778945832646002*n₁-27162578662673542*n₃
  else
   -8032849093430012894583+23513658606309212*t+65565453828492224*n₀+32778944992841470*n₁-27162267088682926*n₃
 else
  if a=false then
   -16065875704266909232166+47027318403127596*t+131130910976594846*n₀+65557891645296658*n₁-54325157308777792*n₃
  else
   -16065698181960022409618+47027317198274940*t+131130907616989142*n₀+65557889965687594*n₁-54324534160796560*n₃
lemma hK3(q:ℕ)(b:q=1\/q=2)(a:Bool)
  (t n₀ n₁ n₃:ℤ):
  uuY q (9246*GJ-1+2592*n₃) (t+5242874)
   ((if a then 42 else 0)*q) n₀ n₁ n₃ =
  u4Z q a t n₀ n₁ n₃:=by
 rcases b with rfl | rfl<;>cases a<;>
  norm_num[uuY,u4Z,din,utg,GJ,
   hKi.1,hKi.2,hKh.1,hKh.2,
   hKg.1,hKg.2,hKf.1,hKf.2,
   hKe.1,hKe.2,hKd.1,hKd.2]<;>
  ring
private lemma lRF(q:ℕ)(W WF:ℤ)(H:ℕ)(n₀ n₁ n₃:ℤ)
  (h:0<q)(g:H<=42*q)
  (p0:0<uuY q W WF 0 n₀ n₁ n₃)
  (p1:0<uuY q W WF (42*q) n₀ n₁ n₃):
  0<uuY q W WF H n₀ n₁ n₃:=by
 have e:(42*(q:ℤ))*uuY q W WF H n₀ n₁ n₃ =
   ((42*(q:ℤ))-H)*uuY q W WF 0 n₀ n₁ n₃ +
   (H:ℤ)*uuY q W WF (42*q) n₀ n₁ n₃:=by
  unfold uuY din utg
  push_cast;ring
 by_contra! b
 have f:42*(q:ℤ)*uuY q W WF H n₀ n₁ n₃<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) b
 have c:0<=(H:ℤ):=Int.natCast_nonneg H
 have d:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg d p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg c p1.le;omega
def fmo(q:ℕ)(t n₀ n₁ n₃:ℤ):Prop:=
 0<u4Z q false t n₀ n₁ n₃ /\
 0<u4Z q true t n₀ n₁ n₃
lemma lRG(q:ℕ)(e:q=1\/q=2)
  (t n₀ n₁ n₃:ℕ)(f:n₃<=99880)(g:n₃<=t)
  (a: ¬fmo q t n₀ n₁ n₃):
  t+5242874<=5699975/\n₀+n₁<=245100+2*n₃:=by
 have c:1000*t+1394*(n₀+n₁)<=341630000+1156*n₃:=by
  unfold fmo at a
  push Not at a
  by_cases d:0<u4Z q false t n₀ n₁ n₃
  ·have b:=a d
   rcases e with rfl | rfl<;>unfold u4Z at b<;>omega
  ·have b:u4Z q false t n₀ n₁ n₃<=0:=le_of_not_gt d
   rcases e with rfl | rfl<;>unfold u4Z at b<;>omega
 omega
def hDy(b c:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ Q:BiPoly (Polynomial K),Q≠0/\Q.natDegree<=17633 /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=1639382159*q) /\
  tG Q wY<=19476134209 /\
  (∀ z∈S,BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(tG Q wY:ℤ) -
   (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow b c q i):ℤ)) +
   2*(4623:ℤ)*((Az z).card-(GJ:ℤ))<=110899400)
private lemma lSv{d e:I->K}{q:ℕ}(f:Model d e q)
  (T H:ℕ)(a: ∀ i,f.k i<=3):
  (∑ i:I,utg q T H (uqH f i) (f.k i)) =
   din q T H (count f.k 0) (count f.k 1) (count f.k 3):=by
 let c:=utg q T H 4623 2
 have b (i:I):
   utg q T H (uqH f i) (f.k i) =
   c+(if f.k i=0 then utg q T H 4623 0-c else 0) +
    (if f.k i=1 then utg q T H 4623 1-c else 0) +
    (if f.k i=3 then utg q T H 5919 3-c else 0):=by
  have g:=a i
  interval_cases h:f.k i<;>simp[uqH,three,h,c]
 simp only[b,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  ahk.ahW,count,din,c]
 rfl
private lemma lRI(W q T:ℕ)(h:1048575*13015<=W)(r:q*13015<=T+1):
  (aay 1048575 W 1154 q T 13015 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*14361114-q*97532216780) -
    (((T:ℤ)+1)*102269836055547719-q*889568062977975485300):=by
 have a:=ulF 1048575 W 1154 q T 13015 1 (by decide) (by decide) h r
 dsimp only at a
 rw[lSf] at a
 dsimp only at a
 zify at a
 linear_combination a
private lemma lSu(W WF q T H:ℕ)(c:WF<=W)(b:H<=T)
  (h:1048575*13010<=W-WF)(r:q*13010<=T-H+1):
  (aay 1048575 (W-WF) 1153 q (T-H) 13010 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*14343484-q*97373127388) -
    (((T:ℤ)-H+1)*102103018913338235-q*887773843405654701065):=by
 have a:=ulF 1048575 (W-WF) 1153 q (T-H) 13010 2 (by decide) (by decide) h r
 dsimp only at a
 rw[lSa] at a
 dsimp only at a
 zify [c,b] at a
 linear_combination a
private lemma lRH(wf n₃:ℕ)(a:wf<=5872020):
  1048575*13015<=2*(4623*1476421+1296*n₃)-1 /\
  1048575*13010<=2*(4623*1476421+1296*n₃)-1-wf /\
  wf<=2*(4623*1476421+1296*n₃)-1:=by
 omega
lemma lRE{c d:I->K}{q:ℕ}(v:q=1\/q=2)
  (f:Model c d q)(ww:5242874<=f.WF)(wf:f.WF<=5872020)
  (height:mixed q f.F<=42*q)(t: ∀ i,f.k i<=3)
  (we:(three f).card<=99880)(vn:count f.k 3<=f.WF-5242874)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (wu: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (wd: ∀ z∈S,GJ<=(Az z).card)
  (y: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=c i+z^q*d i)
  (m: ∀ z∈S,three f⊆Az z)
  (wh: ∀ z∈S,G_val f.WF f.k (Az z)<=96100):
  hDy c d q S P Az \/
   (f.WF<=5699975/\count f.k 0+count f.k 1<=245100+2*count f.k 3):=by
 have u:(three f).card=count f.k 3:=rfl
 by_cases l:fmo q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
 ·left
  let H:=mixed q f.F
  let T:=1639333691*q
  let W:=eeS (three f).card
  have g:(W:ℤ)=9246*GJ-1+2592*((count f.k 3:ℕ):ℤ):=by
   dsimp only[W,eeS,GJ]
   rw[u]
   omega
  have n:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have wm:0<uuY q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3):=by
   have O:=hK3 q v false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
   rw[ite_eq_right Bool.false_ne_true,zero_mul,<- g,n] at O
   exact O.symm ▸ l.1
  have wn:0<uuY q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3):=by
   have O:=hK3 q v true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
   rw[ite_eq_left rfl,<- g,n] at O
   exact O.symm ▸ l.2
  have p:0<uuY q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3):=
   lRF q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3)
    (by rcases v with rfl | rfl<;>decide) height wm wn
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  obtain⟨hsr,hcr,hWle⟩:=lRH f.WF (three f).card wf
  have wr:q*13015<=T+1:=by rcases v with rfl | rfl<;>decide
  have wq:q*13010<=T-H+1:=by rcases v with rfl | rfl<;>omega
  have wb (i:I):
    utg q T H (uqH f i) (f.k i) =
     (Fintype.card (FC (uqH f i) 1154 q T):ℤ) -
      Fintype.card (FC (uqH f i-f.k i) 1153 q (T-H)):=by
   have hd:uqH f i<=5919:=by unfold uqH;split_ifs<;>omega
   have wo:q*(1154+2*uqH f i)<=T+1:=by rcases v with rfl | rfl<;>omega
   have wp:q*(1153+2*(uqH f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (uqH f i) (f.k i)
    rcases v with rfl | rfl<;>omega
   have a:=TB (uqH f i) 1154 q T wo
   have b:=TB (uqH f i-f.k i) 1153 q (T-H) wp
   unfold utg
   zify [hT] at a b
   linarith only[a,b]
  have wv:=(uki wY W 1154 q T 13015 (by decide) hsr).1
  have wl:=(uki wY (W-f.WF) 1153 q (T-H) 13010 (by decide) hcr).2
  have ws:=lRI W q T hsr wr
  have wi:=lSu W f.WF q T H hWle hT hcr wq
  have M:
    (∑ i,Fintype.card (FC (uqH f i) 1154 q T)) +
     Fintype.card (Tg wY (W-wdeg wY f.F) 1153 q (T-H) 13010) <
    Fintype.card (Tg wY W 1154 q T 13015) +
     ∑ i,Fintype.card (FC (uqH f i-f.k i) 1153 q (T-H)):=by
   rw[f.fw]
   have wa:(aay wY (W-f.WF) 1153 q (T-H) 13010 2:ℤ) +
     2*(∑ i,utg q T H (uqH f i) (f.k i)) <
     (aay wY W 1154 q T 13015 1:ℤ):=by
    rw[lSv f T H t]
    change (aay 1048575 (W-f.WF) 1153 q (T-H) 13010 2:ℤ)+_ <
     (aay 1048575 W 1154 q T 13015 1:ℤ)
    rw[ws,wi]
    unfold uuY at p
    dsimp only[T,H,W] at p ⊢
    linarith only[p]
   simp only[wb,Finset.sum_sub_distrib,<- Nat.cast_sum] at wa
   omega
  obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=uxF
   (R:=Fin 0) (w:=wY) (W:=W) (WF:=f.WF) (s:=1154) (q:=q) (T:=T) (H:=H) (J:=13015)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow c d q)
   (ubx.ugF c d q) f.k (uqH f) (fun _=>0)
   Fin.elim0 (fun _=>0) (fun _ h=>(h rfl).elim) ∅ (three f) 4623 0 1296 GJ
   (by decide) (by decide) (fun _ h=>(Finset.notMem_empty _ h).elim)
   (fun i=>by simp[uqH]) (fun i=>by simp) (by simp[W,eeS])
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=>r.elim0) (fun r=>r.elim0)
   (by simpa only[Finset.univ_eq_empty,Finset.sum_empty,add_zero] using M)
  simp only[Fintype.card_fin,zero_mul] at exc
  have U:E = ∅ :=Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have wc:tG Q wY<=W+1154*(f.WF-(wY-1)):=by simpa using wt
  have C:tG Q wY<=19476134209:=by
   have:W+1154*(f.WF-(wY-1))<=19476134209:=by
    dsimp only[W,eeS,GJ]
    change 2*(4623*1476421+1296*(three f).card)-1+1154*(f.WF-1048574)<=_
    omega
   exact wc.trans this
  have B: ∀ j a,((Q.coeff j).coeff a).natDegree<=1639382159*q:=by
   intro j a
   have:=zcap j a
   have:T+1154*H<=1639382159*q:=by dsimp only[T,H];omega
   exact(zcap j a).trans this
  have A: ∀ z∈S,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=fun z x=>
   roots z (by simp[U]) (P z) (Az z) (deg z x) (wu z x)
    (fun i=>by rw[udz];exact y z x i) (wd z x) (m z x)
  have N: ∀ z∈S,(tG Q wY:ℤ) -
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow c d q i):ℤ)) +
    2*(4623:ℤ)*((Az z).card-(GJ:ℤ))<=110899400:=by
   intro z x
   have G (i:I):
     (9246:ℤ)+(if i∈three f then (2592:ℤ) else 0) +
      (1154:ℤ)*ucU.charge (f.k i) <=
      Da Q (BinaryIRSProfile.domain i) (linePow c d q i):=by
    have o:UL (uqH f i) (f.k i) 1154 <=
      Da Q (BinaryIRSProfile.domain i) (linePow c d q i):=by
     simpa using ord i
    have hk:=t i
    unfold UL uqH at o
    unfold ucU.charge
    rw[min_eq_left hk]
    by_cases hi:i∈three f<;>simp only[hi,ite_true,ite_false,add_zero] at o ⊢<;>
     interval_cases h:f.k i<;>simp at o ⊢<;>omega
   have e:=Finset.sum_le_sum (fun i (_:i∈Az z)=>G i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (m z x),
    Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at e
   simp only[nsmul_eq_mul] at e
   have wj:=urQ f t (Az z)
   have V:=wh z x
   rw[<- wj] at V
   have wk:wY-1<=f.WF:=f.lower
   have D:(tG Q wY:ℤ) <=
     (9246*GJ-1+2592*((three f).card:ℤ))+1154*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wc
    push_cast [Nat.cast_sub wk] at this
    rw[g,<- u,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    exact this
   push_cast at e ⊢
   linarith only[e,D,V]
  exact⟨Q,qn,qd.trans (by decide),B,C,A,N⟩
 ·right
  have wg:=lRG q v (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) we vn l
  omega
end ProximityPrize.SubmissionBinaryLower.ueX
end
section
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private lemma uvr{R:Type} [Fintype R](m s b J T:ℕ)
  (e:2*m<=J+s)(d:b<=m)(n:ℕ)(g:R->ℕ)
  (a:Fintype.card R=n)(c: ∀j,g j=m):
  (∑j,Fintype.card (DG.acV (g j) s b J T)) =
  n*(MY m s b J*(T+1)):=by
 simp only[c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,a,
  DG.aUG m s b J T e d]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
namespace fmC
private lemma uow:
  oN 1048575 2483 29409 2484 =
   ![3086370,5108971140,0,5357136858639930,9977667399216869625,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma u2C:
  oN 1048575 2483 29409 29408 =
   ![69952124,1071316858278,0,1123355989117247762,22072494114174767977683,0,0,0]:=by
 apply Iq 1048575 2483 29409 2484 13462 0 2483 0 2484 0 0 (by decide) _ _ uow
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uox:
  oN 1048575 2483 29409 29409 =
   ![69954607,1071389878342,0,1123432556127775159,22074745796820357668659,0,0,0]:=by
 rw[show (29409:ℕ)=29408+1 by decide,Xp,u2C]
 decide+kernel
private lemma uoy:
  ae3 1048575 2483 29409 =
   (69954607,1071389878342,1123432556127775159,22074745796820357668659):=by
 rw[uj1,uox];rfl
private lemma uot:
  oN 1048575 2482 29404 2483 =
   ![3083886,5102803368,0,5350669490198916,9961608923377831863,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma u2B:
  oN 1048575 2482 29404 29403 =
   ![69912786,1070522548348,0,1122523095664641376,22052356616707461917803,0,0,0]:=by
 apply Iq 1048575 2482 29404 2483 13460 0 2482 0 2483 0 0 (by decide) _ _ uot
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uou:
  oN 1048575 2482 29404 29404 =
   ![69915268,1070595526594,0,1122599618825861905,22054606627216829131990,0,0,0]:=by
 rw[show (29404:ℕ)=29403+1 by decide,Xp,u2B]
 decide+kernel
private lemma uov:
  ae3 1048575 2482 29404 =
   (69915268,1070595526594,1122599618825861905,22054606627216829131990):=by
 rw[uj1,uou];rfl
private lemma uuX:
  rankKerD 10199 2483=229456856670/\tH 10199 2483=1758103938543415:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuW:
  rankKerD 10199 2482=229375069584/\tH 10199 2482=1757394100965417:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma u4Y:
  rankKerD 10197 2483=229361712543/\tH 10197 2483=1757070804283107:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuT:
  rankKerD 10196 2482=229232414583/\tH 10196 2482=1755845175466908:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuS:
  rankKerD 10432 2483=240677131508/\tH 10432 2483=1881258823910757:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuR:
  rankKerD 10430 2482=240493693716/\tH 10430 2482=1879418949430860:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma u4X:
  rankKerD 10195 2483=229266588284/\tH 10195 2483=1756038075210791:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuQ:
  rankKerD 10193 2482=229089804267/\tH 10193 2482=1754297161184919:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuV:
  rankKerD 13463 2483=411206738238/\tH 13463 2483=4041782868957495:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuU:
  rankKerD 13460 2482=410864547351/\tH 13460 2482=4037454325062300:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
noncomputable def ufJ {a b:I->K}{q:ℕ}(f:Model a b q):ℕ:=
 20390*GJ+474*(regular f).card+2*234963+6540*(three f).card -
  2*(f.WF-5242874)-1
noncomputable def tY {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if f.k i=0 then 10199
 else if f.k i=1 then 10197
 else if f.k i=2 then (if i∈regular f then 10432 else 10195)
 else 13463
noncomputable def ufg {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if i∈regular f then 237 else 0
def Ka(q T H m k:ℕ):ℤ:=
 (rankKerD m 2483:ℤ)*(T+1)-q*tH m 2483 -
  ((rankKerD (m-k) 2482:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 2482)
def uhE(q T H:ℕ)(n₀ n₁ n₃ a b:ℕ):ℤ:=
 (n₀:ℤ)*Ka q T H 10199 0 +
 (n₁:ℤ)*Ka q T H 10197 1 +
 (b:ℤ)*Ka q T H 10195 2 +
 (a:ℤ)*Ka q T H 10432 2 +
 (n₃:ℤ)*Ka q T H 13463 3
def RF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b:ℕ):ℤ:=
 let T:=776927817*q
 ((W+1)*(((T:ℤ)+1)*69954607-q*1071389878342) -
  (((T:ℤ)+1)*1123432556127775159-q*22074745796820357668659)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*69915268-q*1070595526594) -
  (((T:ℤ)-H+1)*1122599618825861905-q*22054606627216829131990)) -
 2*(uhE q T H n₀ n₁ n₃ a b +
  (a:ℤ)*(MY 10432 2483 237 29408:ℤ)*((T:ℤ)+2483*H+1))
def ug6(q:ℕ)(b:Bool)(t n₀ n₁ n₃ a:ℤ):ℤ:=
 if q=1 then
  if b=false then
   -18320692441671544031489+54256920478437522*t+147609633085977870*n₀+73785625332268408*n₁-57132533534237012*n₃+178601820502*a
  else
   -18320070627691251624083+54256911669113754*t+147609731974386510*n₀+73785736203697132*n₁-57128475436146560*n₃+301452515770*a
 else
  if b=false then
   -36641384859765309224844+108513840887038454*t+295219265981961878*n₀+147571250569564702*n₁-114265066994937344*n₃+357203641004*a
  else
   -36640141231804724410032+108513823268390918*t+295219463758779158*n₀+147571472312422150*n₁-114256950798756440*n₃+602905031540*a
lemma unk(q:ℕ)(f:q=1\/q=2)(a:Bool)
  (t:ℤ)(n₀ n₁ n₃ b c:ℕ)(d:n₀+n₁+n₃+b+c=2097152):
  RF q (20390*GJ-1+474*(b:ℤ)+2*(234963-t)+6540*(n₃:ℤ))
   (t+5242874) ((if a then 42 else 0)*q) n₀ n₁ n₃ b c =
  ug6 q a t n₀ n₁ n₃ c:=by
 have e:(b:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-c:=by omega
 rcases f with rfl | rfl<;>cases a<;>
  norm_num[RF,ug6,uhE,Ka,MY,GJ,
   uuX.1,uuX.2,uuW.1,uuW.2,
   u4Y.1,u4Y.2,uuT.1,uuT.2,
   uuS.1,uuS.2,uuR.1,uuR.2,
   u4X.1,u4X.2,uuQ.1,uuQ.2,
   uuV.1,uuV.2,uuU.1,uuU.2,e]<;>
  ring
private lemma usC(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ b c:ℕ)
  (k:0<q)(j:H<=42*q)
  (p0:0<RF q W WF 0 n₀ n₁ n₃ b c)
  (p1:0<RF q W WF (42*q) n₀ n₁ n₃ b c):
  0<RF q W WF H n₀ n₁ n₃ b c:=by
 have g:(42*(q:ℤ))*RF q W WF H n₀ n₁ n₃ b c =
   ((42*(q:ℤ))-H)*RF q W WF 0 n₀ n₁ n₃ b c +
   (H:ℤ)*RF q W WF (42*q) n₀ n₁ n₃ b c:=by
  unfold RF uhE Ka
  push_cast;ring
 by_contra! d
 have h:42*(q:ℤ)*RF q W WF H n₀ n₁ n₃ b c<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) d
 have e:0<=(H:ℤ):=Int.natCast_nonneg H
 have f:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg f p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg e p1.le;omega
def ulO(q:ℕ)(t n₀ n₁ n₃ a:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ a /\
 0<ug6 q true t n₀ n₁ n₃ a
lemma usD(q:ℕ)(f:q=1\/q=2)
  (t n₀ n₁ n₃ b:ℕ)(h3:n₃<=t)(g:n₃<=99880)(a: ¬ulO q t n₀ n₁ n₃ b):
  1000*t+1360*(n₀+n₁)<=337685000+1053*n₃:=by
 have c:1000*t+1360*(n₀+n₁)<=337685000+1053*n₃:=by
  unfold ulO at a
  push Not at a
  by_cases e:0<ug6 q false t n₀ n₁ n₃ b
  ·have d:=a e
   rcases f with rfl | rfl<;>unfold ug6 at d<;>omega
  ·have d:ug6 q false t n₀ n₁ n₃ b<=0:=le_of_not_gt e
   rcases f with rfl | rfl<;>unfold ug6 at d<;>omega
 exact c
def uj2(b c:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=39340 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=777032103*q) /\
  tG Q wY<=42306423796 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(tG Q wY:ℤ) -
   (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow b c q i):ℤ)) +
   2*(10198:ℤ)*((Az z).card-(GJ:ℤ))<=238424100)
private lemma un8(W q T:ℕ)(h:1048575*29408<=W)(r:q*29408<=T+1):
  (aay 1048575 W 2483 q T 29408 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*69954607-q*1071389878342) -
    (((T:ℤ)+1)*1123432556127775159-q*22074745796820357668659):=by
 have a:=ulF 1048575 W 2483 q T 29408 1 (by decide) (by decide) h r
 dsimp only at a
 rw[uoy] at a
 dsimp only at a
 zify at a
 linear_combination a
private lemma un5(W WF q T H:ℕ)(c:WF<=W)(b:H<=T)
  (h:1048575*29403<=W-WF)(r:q*29403<=T-H+1):
  (aay 1048575 (W-WF) 2482 q (T-H) 29403 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*69915268-q*1070595526594) -
    (((T:ℤ)-H+1)*1122599618825861905-q*22054606627216829131990):=by
 have a:=ulF 1048575 (W-WF) 2482 q (T-H) 29403 2 (by decide) (by decide) h r
 dsimp only at a
 rw[uov] at a
 dsimp only at a
 zify [c,b] at a
 linear_combination a
private lemma usG
  {p:Type} [Field p] [CharP p 2]
  {o R':Type*} [Fintype o] [DecidableEq o] [Fintype R']
  {w W WF s q T H J:ℕ}(hw:1<w)(hs:1<=s)(hH:H<=T)
  (x:o ↪ p)(y:o->p[X])(hy: ∀ i,(y i).natDegree<=q)
  (k m b:o->ℕ)(d:R'->o)(N:R'→ℕ)
  (R₀:Finset o)(extra:ℕ)
  (D: ∀ i∈R₀,∃ r,d r=i/\N r=extra)
  (marks: ∀ i,b i≠0 -> ∃ r,d r=i/\N r=b i)
  (R:KerDIdx w WF 1->p[X])(F:ContactPoly (Polynomial p))
  (S:F = ∑ e,cC (R e)*ucS e.1)(height:mixed q F<=H)
  (C:Irreducible F)(h:F.natDegree=1)(U:contactDeriv F=0)
  (g:wdeg w F<=WF)(we:w-1<=WF)
  (G:Irreducible (adY F))(M:totalDegree F=5)
  (c:(F.coeff 1).natDegree=4)(B: ∀ j,(F.coeff j).natDegree<=5)
  (wa: ∀ i,twOrdGE (localized (x i) (y i) R) (k i))
  (f: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) R) a b≠0)
  (V: ∀ r,k (d r)=2)(wb: ∀ r,GU (F.coeff 1) (x (d r))≠0)
  (l:(∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r,Fintype.card (DG.acV (m (d r)) s (N r) J (T+s*H))) +
    Fintype.card (Tg w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w W s q T J) +
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial p))(E:Finset p),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q w+2*extra*R₀.card<=W+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s<=Da Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,∀ (P:p[X])(Az:Finset o),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈Az then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let O:=W/(w-1)
 have A:Fintype.card (akd Empty s O T H Empty.elim)=0:=by
  simp only[akd,Fintype.card_sigma,Fintype.sum_empty]
 have t:Fintype.card (alu Empty s O T H Empty.elim Empty.elim)=0:=by
  simp only[alu,Fintype.card_sigma,Fintype.sum_empty]
 have wd:
   (∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r,Fintype.card (DG.acV (m (d r)) s (N r) J (T+s*H))) +
    Fintype.card (akd Empty s O T H Empty.elim) +
    Fintype.card (Tg w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w W s q T J) +
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H))) +
    Fintype.card (alu Empty s O T H Empty.elim Empty.elim):=by
  rw[A,t,add_zero,add_zero]
  exact l
 obtain⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl O) x y hy k m d
  (Empty.elim:Empty->o) N Empty.elim R F S height C h U G M B wa f
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) wd
 have wc:=udj.uq4 F (source q T u) s J (B 0) c.le td
 exact urR hw hs x y d (Empty.elim:Empty->o)
  R₀ extra k m b N Empty.elim Empty.elim D (fun i hi=>Or.inl (marks i hi))
  R F S height C h U g we c wa V wb
  u v n wc pr re Empty.elim (fun x=>x.elim) (fun x=>x.elim)
private lemma un7{o p:I->K}{q:ℕ}
  (f:Model o p q)(T H:ℕ)(g: ∀ i,f.k i<=3):
  let e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
  (∑ i:I,Ka q T H (tY f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card e.card:=by
 dsimp only
 let l:=Finset.univ.filter fun i:I=>f.k i=0
 let m:=Finset.univ.filter fun i:I=>f.k i=1
 let b:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let c:=regular f
 let n:=Finset.univ.filter fun i:I=>f.k i=3
 have d: ∀ i:I,
   Ka q T H (tY f i) (f.k i) =
   (if i∈l then Ka q T H 10199 0 else 0) +
   (if i∈m then Ka q T H 10197 1 else 0) +
   (if i∈b then Ka q T H 10195 2 else 0) +
   (if i∈c then Ka q T H 10432 2 else 0) +
   (if i∈n then Ka q T H 13463 3 else 0):=by
  intro i
  have r:=g i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have j:=a (by decide);simp[l,m,b,c,n,hki,j,tY]
  ·have j:=a (by decide);simp[l,m,b,c,n,hki,j,tY]
  ·by_cases hr:i∈regular f<;>simp[l,m,b,c,n,hki,hr,tY]
  ·have j:=a (by decide);simp[l,m,b,c,n,hki,j,tY]
 simp only[d,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private lemma un6{t u:I->K}{q:ℕ}(f:Model t u q)
  (d: ∀ i,f.k i<=3)(y:5242874<=f.WF)(x:f.WF<=5699975)
  (Az:Finset I)(n:GJ<=Az.card)(b:three f⊆Az)
  (c:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:=by
 have l (i:I):
   ((if i∈Az then 2*tY f i else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (474:ℤ) else 0) +
    (if i∈three f then (6536:ℤ) else 0) +
    (if i∈Az then (20390:ℤ)+(if f.k i=0 then 8 else 0)+(if f.k i=1 then 4 else 0) else 0):=by
  have C:=d i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases m:i∈Az
  ·interval_cases hki:f.k i
   ·have s:=a (by decide);simp[m,s,three,hki,tY]
   ·have s:=a (by decide);simp[m,s,three,hki,tY]
   ·by_cases hr:i∈regular f<;>simp[m,hr,three,hki,tY]
   ·have s:=a (by decide);simp[m,s,three,hki,tY]
  ·have G:i ∉ three f:=fun z=>m (b z)
   by_cases hr:i∈regular f<;>simp[m,hr,G,ufg]
 have p:((∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:ℕ):ℤ) =
   474*((regular f).card:ℤ)+6536*((three f).card:ℤ)+20390*(Az.card:ℤ) +
   8*((Az.filter fun i=>f.k i=0).card:ℤ) +
   4*((Az.filter fun i=>f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[l,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have o:(Az.filter fun i=>3<=f.k i).card=(three f).card:=by
  have v:(Az.filter fun i=>3<=f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have C:=d i
   constructor
   ·intro h;omega
   ·intro h;exact⟨b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[v]
 have g:(Az.filter fun i=>f.k i=0).card+(Az.filter fun i=>f.k i=1).card +
   (Az.filter fun i=>f.k i=2).card+(Az.filter fun i=>3<=f.k i).card=Az.card:=by
  have D: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3<=f.k i then 1 else 0)=1:=by
   intro i _;have:=d i;interval_cases f.k i<;>decide
  have w:=Finset.sum_congr (s₁:=Az) rfl D
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at w
  exact w
 have A:G_val f.WF f.k Az =
   (f.WF:ℤ)-1048574+((Az.filter fun i=>f.k i=0).card:ℤ) -
    ((Az.filter fun i=>f.k i=1).card:ℤ)-3*((Az.filter fun i=>f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold G_val
  rw[o,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have B:(ufJ f:ℤ) =
   20390*GJ-1+474*((regular f).card:ℤ) +
    2*(234963-((f.WF-5242874:ℕ):ℤ))+6540*((three f).card:ℤ):=by
  unfold ufJ GJ
  omega
 apply Int.ofNat_lt.mp
 rw[p,B]
 rw[A] at c
 change (GJ:ℕ)<=Az.card at n
 have m:(1476421:ℤ)<=(Az.card:ℤ):=by exact_mod_cast n
 have j:((Az.filter fun i=>f.k i=0).card:ℤ) +
   ((Az.filter fun i=>f.k i=1).card:ℤ)+((Az.filter fun i=>f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[<- o];exact_mod_cast g
 have e:(GJ:ℤ)=1476421:=rfl
 rw[e]
 have r:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[r]
 linarith only[c,m,j]
private lemma usE(wf c n₃:ℕ)(b:5242874<=wf)(a:wf<=5699975)
  (d:2097152-245100-299639<=c):
  let W:=20390*1476421+474*c+2*234963+6540*n₃-2*(wf-5242874)-1
  1048575*29408<=W/\1048575*29403<=W-wf/\wf<=W:=by
 dsimp only;omega
private lemma usF(wf e n₃ d:ℕ)(c:5242874<=wf)(b:wf<=5699975)
  (a:n₃<=99880)
  (f:d+474*e <=
   (20390*1476421+474*e+2*234963+6540*n₃-2*(wf-5242874)-1) +
    2483*(wf-1048574)):
  d<=42306423796:=by
 omega
lemma usB{e g:I->K}{q:ℕ}(U:q=1\/q=2)
  (f:Model e g q)(G:5242874<=f.WF)(D:f.WF<=5699975)
  (height:mixed q f.F<=42*q)(l: ∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (wH:count f.k 0+count f.k 1<=245100+2*count f.k 3)
  (wb:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=299639)
  (V:(three f).card<=99880)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (wF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (wq: ∀ z∈S,GJ<=(Az z).card)
  (wa: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=e i+z^q*g i)
  (u: ∀ z∈S,three f⊆Az z)
  (wd: ∀ z∈S,0<=G_val f.WF f.k (Az z))
  (wc: ∀ z∈S,G_val f.WF f.k (Az z)<=96100):
  uj2 e g q S P Az \/
   (1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<=337685000+1053*count f.k 3):=by
 let d:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have y:(three f).card=count f.k 3:=rfl
 have B:count f.k 0+count f.k 1+count f.k 3+(regular f).card+d.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=l i
   have c (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[c (by decide)]
   ·simp[c (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[c (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,ahk.ahW] at hs
  have wp:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[wp] at hs
  exact hs
 by_cases p:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) d.card
 ·left
  let H:=mixed q f.F
  let T:=776927817*q
  let W:=ufJ f
  have n:(W:ℤ) =
    20390*GJ-1+474*((regular f).card:ℤ) +
    2*(234963-((f.WF-5242874:ℕ):ℤ))+6540*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,GJ]
   rw[y]
   omega
  have x:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have wy:0<RF q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card:=by
   have he:=unk q U false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card B
   rw[ite_eq_right Bool.false_ne_true,zero_mul,<- n,x] at he
   exact he.symm ▸ p.1
  have wz:0<RF q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card:=by
   have he:=unk q U true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card B
   rw[ite_eq_left rfl,<- n,x] at he
   exact he.symm ▸ p.2
  have C:0<RF q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card
    (by rcases U with rfl | rfl<;>decide) height wy wz
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have wl:d.card+3*count f.k 3<=299639:=by rw[<- y];exact wb
  have N:2097152-245100-299639<=(regular f).card:=by omega
  obtain⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card G D N
  have wD:q*29408<=T+1:=by rcases U with rfl | rfl<;>decide
  have wC:q*29403<=T-H+1:=by rcases U with rfl | rfl<;>omega
  have wo (i:I):
    Ka q T H (tY f i) (f.k i) =
     (Fintype.card (FC (tY f i) 2483 q T):ℤ) -
      Fintype.card (FC (tY f i-f.k i) 2482 q (T-H)):=by
   have hd:tY f i<=13463:=by unfold tY;split_ifs<;>omega
   have wA:q*(2483+2*tY f i)<=T+1:=by rcases U with rfl | rfl<;>omega
   have wB:q*(2482+2*(tY f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (tY f i) (f.k i)
    rcases U with rfl | rfl<;>omega
   have a:=TB (tY f i) 2483 q T wA
   have b:=TB (tY f i-f.k i) 2482 q (T-H) wB
   unfold Ka
   zify [hT] at a b
   linarith only[a,b]
  have wG:=(uki wY W 2483 q T 29408 (by decide) hsr).1
  have wx:=(uki wY (W-f.WF) 2482 q (T-H) 29403 (by decide) hcr).2
  have wE:=un8 W q T hsr wD
  have ws:=un5 W f.WF q T H hWle hT hcr wC
  let R:= ↥(regular f)
  have v:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have A (r:R):tY f r.val=10432:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[tY,hr,r.property]
  have m:
    (∑ r:R,Fintype.card (DG.acV (tY f r.val) 2483 237 29408 (T+2483*H))) =
     (regular f).card*(MY 10432 2483 237 29408*(T+2483*H+1)):=by
   exact uvr 10432 2483 237 29408 (T+2483*H) (by decide)
    (by decide) _ (fun r:R=>tY f r.val) v A
  have wj:
    (∑ i,Fintype.card (FC (tY f i) 2483 q T)) +
     (∑ r:R,Fintype.card (DG.acV (tY f r.val) 2483 237 29408 (T+2483*H))) +
     Fintype.card (Tg wY (W-wdeg wY f.F) 2482 q (T-H) 29403) <
    Fintype.card (Tg wY W 2483 q T 29408) +
     ∑ i,Fintype.card (FC (tY f i-f.k i) 2482 q (T-H)):=by
   rw[f.fw,m]
   have wn:(aay wY (W-f.WF) 2482 q (T-H) 29403 2:ℤ) +
     2*((∑ i,Ka q T H (tY f i) (f.k i)) +
      ((regular f).card:ℤ)*(MY 10432 2483 237 29408:ℤ)*((T:ℤ)+2483*H+1)) <
     (aay wY W 2483 q T 29408 1:ℤ):=by
    rw[un7 f T H l]
    change (aay 1048575 (W-f.WF) 2482 q (T-H) 29403 2:ℤ)+_ <
     (aay 1048575 W 2483 q T 29408 1:ℤ)
    rw[wE,ws]
    unfold RF at C
    dsimp only[T,H,W,d] at C ⊢
    linarith only[C]
   simp only[wo,Finset.sum_sub_distrib,<- Nat.cast_sum] at wn
   have wr:(((regular f).card*(MY 10432 2483 237 29408*(T+2483*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(MY 10432 2483 237 29408:ℤ)*((T:ℤ)+2483*H+1):=by
    push_cast;ring
   omega
  obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2483) (q:=q) (T:=T) (H:=H) (J:=29408)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow e g q)
   (ubx.ugF e g q) f.k (tY f) (ufg f)
   (Subtype.val:R->I) (fun _=>237) (regular f) 237
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=>by
    by_cases hr:i∈regular f
    ·exact⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact(hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) wj
  have M:E.card<=2097152*(42*q):=by
   have wm:Fintype.card R<=2097152:=by
    rw[v];exact(Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
   exact exc.trans (Nat.mul_le_mul wm height)
  have wf: ∀ j a,((Q.coeff j).coeff a).natDegree<=777032103*q:=by
   intro j a
   have:T+2483*H<=777032103*q:=by dsimp only[T,H];omega
   exact(zcap j a).trans this
  have wg:tG Q wY<=42306423796:=by
   have h1:tG Q wY+474*(regular f).card <=
     W+2483*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (tG Q wY) G D V h1
  have we: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z O he
   exact roots z he (P z) (Az z) (deg z O) (wF z O)
    (fun i=>by rw[udz];exact wa z O i)
    (un6 f l G D (Az z) (wq z O) (u z O) (wd z O))
  have wk: ∀ z∈S,(tG Q wY:ℤ) -
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow e g q i):ℤ)) +
    2*(10198:ℤ)*((Az z).card-(GJ:ℤ))<=238424100:=by
   intro z O
   have wi (i:I):
     (20396:ℤ)+2481*ucU.charge (f.k i) +
      (if i∈three f then (6540:ℤ) else 0) <=
      Da Q (BinaryIRSProfile.domain i) (linePow e g q i):=by
    have o:=ord i
    have hk:=l i
    have c (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    unfold UL tY at o
    unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
    ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
   have t:=Finset.sum_le_sum (fun i (_:i∈Az z)=>wi i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (u z O),
    Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at t
   simp only[nsmul_eq_mul] at t
   have wu:=urQ f l (Az z)
   have ww:=wc z O
   rw[<- wu] at ww
   have wv:wY-1<=f.WF:=f.lower
   have wh:(tG Q wY:ℤ)+474*((regular f).card:ℤ) <=
     (20390*GJ-1+474*((regular f).card:ℤ) +
      2*(234963-((f.WF-5242874:ℕ):ℤ))+6540*((three f).card:ℤ)) +
     2483*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub wv] at this
    rw[n,<- y,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at t ⊢
   change _<=(238424100:ℤ)
   dsimp only[GJ] at wh ⊢
   omega
  exact⟨Q,E,qn,qd.trans (by decide),M,wf,wg,we,wk⟩
 ·right
  exact usD q U (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) d.card h3 V p
end fmC
end ProximityPrize.SubmissionBinaryLower.ueX
end
end UnitGroupOfGateMiddle41
section UnitBetaKernelZeroMiddleProfile
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.bOl
open lY ubQ sY
open scoped Classical
noncomputable def tax (D:kA):ℕ:=(denominator (D.gj 2)).natDegree
noncomputable def exceptional (D:kA):ℕ:=Ef.HV D
noncomputable def avd (D:kA):ℕ:=(uui D).card
lemma u0L(D:kA):avd D<=D.n1:=by
 change (uui D).card<=_
 unfold uui kA.n1
 apply Finset.card_le_card
 intro i a
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp a).2.1⟩
