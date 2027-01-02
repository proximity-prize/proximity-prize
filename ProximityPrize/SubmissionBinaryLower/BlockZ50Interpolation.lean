import ProximityPrize.SubmissionBinaryLower.BlockCrossExtraMoments501
import ProximityPrize.SubmissionBinaryLower.TailCapture49
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ecb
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
 ⟨7200,3140,1369,1784,2,20857,33417,36151940919,271238555,683152892,683284772,5936200000000000000,true,329650871222,3,
  ⟨true,839,9762499174,237,160,427686,8619503193,18339369575,0,0⟩,⟨true,839,9762499174,237,160,427686,8619503193,32390372904,0,0⟩,
  65504549,785939952432,5162321710,824116882795616000,12434617971525754095810,121400518977546933355,115776678953980,8106135048510,
  65471133,785375341078,5157391910,823524845530285783,12423166158964337511808,121260250989591840955,115642908834120,8095815334890,
  132480124410,785540294457045,132445956980,785286284925265,132405676410,784960821845835,132560726913,786191699305147,132445956980,785286284925265,193529741645,1321430413989855,193380536982,1320083863365003,214361482950,1522249479134365,214149615159,1520240999490375⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,k3B,k3A,k3z,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 25162654275 3140 25157411400 3139 27002464575 (-2738) 830 (-2734)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-13336773918340022658756) 44726008214241026 110061340936418460 55026416411005000 (-51278695222188824) 9113558175102 (-3367699148751090)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-13337344932732836411840) 44726005791809105 110061834810450430 55026913265799150 (-51275604181767972) 9605959076344 (-3367889972251760)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-13338080800302996515550) 44725814968308435 110062334228769230 55027412684117950 (-51275755575925972) 10104647784744 (-3367508142847820)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-26673547817159063000340) 89452016363010919 220122681711727198 110052832741461418 (-102557390369314936) 18227116336964 (-6735398292572380)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-26674689845944690506508) 89452011518147077 220123669459791138 110053826451049718 (-102551208288473232) 19211918139448 (-6735779939573720)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-26676161581085010713928) 89451629871145737 220124668296428738 110054825287687318 (-102551511076789232) 20209295556248 (-6735016280765840)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:298224*1000000<=1000000*t+2460846*n₀+1230349*n₁-1146553*n₃-75293*tau+144*E):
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
end ProximityPrize.SubmissionBinaryLower.ecb
namespace ProximityPrize.SubmissionBinaryLower.MX
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH Sc
open LA hiding Aux
open ug8 ukL umH urJ
open Fa uf4 LG BE sY
open KW (bGG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2]{I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
lemma lYx{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(ws:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K)(y:I->K[X])(hy:∀ i,(y i).natDegree<=q)
  (n f:I->ℕ)(P:R->I)(M:B->I)(m k:R->ℕ)(c:B->ℕ)
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (wo:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (wf:Irreducible F)(Q:F.natDegree=1)(wq:contactDeriv F=0)
  (wh:Irreducible (adY F))
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (wm:∀ j,(F.coeff j).natDegree<=5)
  (wt:∀ i,twOrdGE (localized (x i) (y i) fc) (n i))
  (wb:∀ i,∃ a b,a+b=n i/\acO (localized (x i) (y i) fc) a b≠0)
  (a L:B->Nu K)(db:B->ℕ)
  (hd:∀ i,db i<=JB)(wn:∀ i,L i≠0)
  (ha:∀ i,Pl (a i) 0 5 0)(hL:∀ i,Pl (L i) 0 (db i) H)
  (wk:∀j,GU (F.coeff 1) (x (M j))=0)
  {A:Type*} [Fintype A](D:afD K w W s q T→ₗ[K] (A->K))
  (wc:(∑ i,Fintype.card (FC (f i) s q T))+
    (∑ r,Fintype.card (DG.aap (k r) s (m r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H c)+Fintype.card A+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (f i-n i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H c db)):
  ∃ (u:afD K w W s q T)(v:Aux K f n s 1 q T H),D u=0 /\
   resultant F (source q T u) 1 s≠0/\(alI (ajt d) (source q T u)).natDegree<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*akf (decode (alw q (T-H)) (v i))) (f i)) /\
   (∀ r:R,∀ l< m r,∀ j,2*k r+3*s<=2*l+j->j<=J+4*s ->
    ((DG.phi F (x (P r)) (y (P r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,ato (localized (x (M r)) (y (M r)) fc) (a r) (L r) (c r)
    (alc (x (M r)) (y (M r)) u)):=by
 classical
 let U:=SU w W s q T J d.natDegree (TS d)->K
 let V:=Aux K f n s 1 q T H
 let C:=ud7 B s JB T H c db->K
 let bx:=x∘M
 let wa:=y∘M
 let bf (r:B):=localized (bx r) (wa r) fc
 let wj:(U×V)→ₗ[K](afD K w W s q T×V):=
  ((aon d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let o:=(aon d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let O:=(primary f n x y fc).comp
  (wj.comp (LinearMap.fst K (U×V) C))
 let E:((U×V)×C)→ₗ[K]((r:R)->DG.aap (k r) s (m r) J q (T+s*H)->K):=
  LinearMap.pi (fun i =>
   (DG.bly F (x (P i)) (y (P i)) (k i) (m i) J (T+s*H)).comp o)
 let G (i:B):C→ₗ[K] ut0 K s JB T H (db i) (c i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let S (i:B):((U×V)×C)→ₗ[K] bWL K s JB T H (c i):=
  (ug8.urh (bf i) (a i) (L i) (alc (bx i) (wa i))).comp
   (o.prod ((G i).comp (LinearMap.snd K (U×V) C)))
 let N:((U×V)×C)→ₗ[K](ud2 B s JB T H c->K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (S r.1))
 let wg:=(O.prod (E.prod N)).prod (D.comp o)
 have bz (uvz:(U×V)×C)(h:N uvz=0)(i:B):S i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let wr:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have wi:0< w:=by omega
 have wp:=wo ▸ height
 have hf r j:Pl ((bf r).coeff (j+1)) (2*(j+1)) 5 H:=
  umH.bWM.caG (by omega) _ _ (hy (M r)) fc F wo height wm Q (wk r) j
 have we:∀ u,wg u=0->wr u=0->u=0:=by
  rintro⟨⟨u,v⟩,z⟩ both eu
  have eq:=congrArg Prod.fst both
  have p:primary f n x y fc (aon d w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:aon d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=brp f n x y fc wi hs hH hy wp wt wb
   (aon d w W s q T J u,v) p uu
  have ez:N ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (wa i)
   have e:o ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (o ((u,v),z),G i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Pl ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact(awo _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.caH (bf i) (a i) (L i) g (0,G i z)
    hH (hd i) (wn i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K ((Rows K f s q T ×
    (((r:R)->DG.aap (k r) s (m r) J q (T+s*H)->K)×(ud2 B s JB T H c->K)))×(A->K))+
    Module.finrank K (SU w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (TS d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only[Nat.add_assoc,Nat.cast_id] using wc
 obtain⟨co,inj⟩:=bWS dn dp w W s q T J hw F wf.ne_zero Q wq cap
 obtain⟨⟨⟨u,v⟩,z⟩,both,notBad⟩:=caF wg wr _ co inj we sz
 let U':=aon d w W s q T J u
 have zero:=congrArg Prod.fst both
 have hp:primary f n x y fc (U',v)=0:=congrArg Prod.fst zero
 have wd:=bWT dn dp w W s q T J hw F wf wh Q wq u notBad
 have wl:=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine⟨U',v,congrArg Prod.snd both,r.symm ▸ wd,r.symm ▸ wl,?_,?_,?_⟩
 ·exact uyy f n x y fc wi hs hH hy wp (U',v) hp
 ·have er:E ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:DG.bly F (x (P i)) (y (P i)) (k i) (m i) J (T+s*H) U'=0:=
   congrFun er i
  exact DG.cpS F (x (P i)) (y (P i)) (k i) (m i) J H wi
   (hy (P i)) height U' eo l j hl lo hi
 ·have eb:N ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (wa i)
  change ug8.urh (bf i) (a i) (L i) g (U',G i z)=0 at e
  have gr j:Pl ((g U').coeff j) (s+2*j) JB T:=by
   rcases ws with h | h
   ·exact(cqM hw (bx i) (wa i) (hy (M i)) U' j).mono le_rfl h le_rfl
   ·exact(cN2 dn dp hw (bx i) (wa i) (hy (M i)) u j).mono le_rfl h le_rfl
  exact ug8.cqL (bf i) (a i) (L i) g (U',G i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
