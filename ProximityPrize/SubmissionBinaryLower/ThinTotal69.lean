import ProximityPrize.SubmissionBinaryLower.TailCapture49
set_option Elab.async false
set_option linter.all false
section ProofsThinTotal69
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH Sc
open LA hiding Aux
open ug8 ukL umH urJ
open Fa uf4 LG BE sY
open KW MX
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2]{I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
section
open ucK uck ucz DG ujb
open LA ukL Sc Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open LG BE sY
open Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
end
end ProximityPrize.SubmissionBinaryLower.udj
end ProofsThinTotal69
section ProofsThinGraded69
namespace ProximityPrize.SubmissionBinaryLower.MX
open Polynomial ubi ubw ucq
section
open uck uf8 ucK ucz
open uoH Sc
open LA hiding Aux
open ug8 ukL umH urJ
open Fa uf4 LG BE sY
open KW (bGG)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2]{I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
lemma lYA{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(wq:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K)(y:I->K[X])(hy:∀ i,(y i).natDegree<=q)
  (n f:I->ℕ)(N:R->I)(E:B->I)(m k:R->ℕ)(c:B->ℕ)
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (wm:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (wd:Irreducible F)(O:F.natDegree=1)(wo:contactDeriv F=0)
  (wf:Irreducible (adY F))
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (wk:∀ j,(F.coeff j).natDegree<=5)
  (wr:∀ i,twOrdGE (localized (x i) (y i) fc) (n i))
  (S:∀ i,∃ a b,a+b=n i/\acO (localized (x i) (y i) fc) a b≠0)
  (a L:B->Nu K)(db:B->ℕ)
  (hd:∀ i,db i<=JB)(wl:∀ i,L i≠0)
  (ha:∀ i,Pl (a i) 0 5 0)(hL:∀ i,Pl (L i) 0 (db i) H)
  (wi:∀j,GU (F.coeff 1) (x (E j))=0)
  (wa:(∑ i,Fintype.card (FC (f i) s q T))+
    (∑ r,Fintype.card (DG.aap (k r) s (m r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H c)+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (f i-n i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H c db)):
  ∃ (u:afD K w W s q T)(v:Aux K f n s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(alI (ajt d) (source q T u)).natDegree<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*akf (decode (alw q (T-H)) (v i))) (f i)) /\
   (∀ r:R,∀ l< m r,∀ j,2*k r+3*s<=2*l+j->j<=J+4*s ->
    ((DG.phi F (x (N r)) (y (N r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,ato (localized (x (E r)) (y (E r)) fc) (a r) (L r) (c r)
    (alc (x (E r)) (y (E r)) u)):=by
 classical
 let U:=SU w W s q T J d.natDegree (TS d)->K
 let V:=Aux K f n s 1 q T H
 let C:=ud7 B s JB T H c db->K
 let bx:=x∘E
 let Q:=y∘E
 let bf (r:B):=localized (bx r) (Q r) fc
 let wh:(U×V)→ₗ[K](afD K w W s q T×V):=
  ((aon d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let o:=(aon d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let M:=(primary f n x y fc).comp
  (wh.comp (LinearMap.fst K (U×V) C))
 let A:((U×V)×C)→ₗ[K]((r:R)->DG.aap (k r) s (m r) J q (T+s*H)->K):=
  LinearMap.pi (fun i =>
   (DG.bly F (x (N i)) (y (N i)) (k i) (m i) J (T+s*H)).comp o)
 let D (i:B):C→ₗ[K] ut0 K s JB T H (db i) (c i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let P (i:B):((U×V)×C)→ₗ[K] bWL K s JB T H (c i):=
  (ug8.urh (bf i) (a i) (L i) (alc (bx i) (Q i))).comp
   (o.prod ((D i).comp (LinearMap.snd K (U×V) C)))
 let G:((U×V)×C)→ₗ[K](ud2 B s JB T H c->K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (P r.1))
 let we:=M.prod (A.prod G)
 have bz (uvz:(U×V)×C)(h:G uvz=0)(i:B):P i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let wp:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have wg:0< w:=by omega
 have wn:=wm ▸ height
 have hf r j:Pl ((bf r).coeff (j+1)) (2*(j+1)) 5 H:=
  umH.bWM.caG (by omega) _ _ (hy (E r)) fc F wm height wk O (wi r) j
 have wc:∀ u,we u=0->wp u=0->u=0:=by
  rintro⟨⟨u,v⟩,z⟩ eq eu
  have p:primary f n x y fc (aon d w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:aon d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=brp f n x y fc wg hs hH hy wn wr S
   (aon d w W s q T J u,v) p uu
  have ez:G ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (Q i)
   have e:o ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (o ((u,v),z),D i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Pl ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact(awo _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.caH (bf i) (a i) (L i) g (0,D i z)
    hH (hd i) (wl i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K (Rows K f s q T ×
    (((r:R)->DG.aap (k r) s (m r) J q (T+s*H)->K)×(ud2 B s JB T H c->K)))+
    Module.finrank K (SU w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (TS d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only[Nat.add_assoc,Nat.cast_id] using wa
 obtain⟨co,inj⟩:=bWS dn dp w W s q T J hw F wd.ne_zero O wo cap
 obtain⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=caF we wp _ co inj wc sz
 let U':=aon d w W s q T J u
 have hp:primary f n x y fc (U',v)=0:=congrArg Prod.fst zero
 have wb:=bWT dn dp w W s q T J hw F wd wf O wo u notBad
 have wj:=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine⟨U',v,r.symm ▸ wb,r.symm ▸ wj,?_,?_,?_⟩
 ·exact uyy f n x y fc wg hs hH hy wn (U',v) hp
 ·have er:A ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:DG.bly F (x (N i)) (y (N i)) (k i) (m i) J (T+s*H) U'=0:=
   congrFun er i
  exact DG.cpS F (x (N i)) (y (N i)) (k i) (m i) J H wg
   (hy (N i)) height U' eo l j hl lo hi
 ·have eb:G ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (Q i)
  change ug8.urh (bf i) (a i) (L i) g (U',D i z)=0 at e
  have gr j:Pl ((g U').coeff j) (s+2*j) JB T:=by
   rcases wq with h | h
   ·exact(cqM hw (bx i) (Q i) (hy (E i)) U' j).mono le_rfl h le_rfl
   ·exact(cN2 dn dp hw (bx i) (Q i) (hy (E i)) u j).mono le_rfl h le_rfl
  exact ug8.cqL (bf i) (a i) (L i) g (U',D i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
lemma lYD{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(S:H<=T)(G:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K)(y:I->K[X])(hy:∀ i,(y i).natDegree<=q)
  (h c:I->ℕ)(n:R->I)(k:B->I)(g:R->ℕ)(f:B->ℕ)
  (z:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (M:F=∑ e,cC (z e)*ucS e.1)(height:mixed q F<=H)
  (E:Irreducible F)(t:F.natDegree=1)(N:contactDeriv F=0)
  (p:Irreducible (adY F))
  (d:K[X][X])(P:d≠0)(Q:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (C:∀ j,(F.coeff j).natDegree<=5)
  (O:∀ i,twOrdGE (localized (x i) (y i) z) (h i))
  (m:∀ i,∃ a b,a+b=h i/\acO (localized (x i) (y i) z) a b≠0)
  (a L:B->Nu K)(db:B->ℕ)
  (hd:∀ i,db i<=JB)(D:∀ i,L i≠0)
  (V:∀ i,Pl (a i) 0 5 0)(U:∀ i,Pl (L i) 0 (db i) H)
  (A:∀j,GU (F.coeff 1) (x (k j))=0)
  (o:(∑ i,Fintype.card (FC (c i) s q T))+
    (∑ r,Fintype.card (DG.aap (c (n r)) s (g r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H f)+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (c i-h i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H f db)):
  ∃ (u:afD K w W s q T)(v:Aux K c h s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(alI (ajt d) (source q T u)).natDegree<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) z*akf (decode (alw q (T-H)) (v i))) (c i)) /\
   (∀ r:R,∀ l< g r,∀ j,2*c (n r)+3*s<=2*l+j->j<=J+4*s ->
    ((DG.phi F (x (n r)) (y (n r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,ato (localized (x (k r)) (y (k r)) z) (a r) (L r) (f r)
    (alc (x (k r)) (y (k r)) u)):=
 lYA hw hs S G x y hy h c n k g
  (fun r=>c (n r)) f z F M height E t N p d P Q
  cap C O m a L db hd D V U A o
end
section
open ucK uck ucz DG ujb
open LA ukL Sc Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open LG BE sY
open Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private lemma lS2(n:ℕ)(h:n<=5):
  Pl ((X:Nu K)^n) 0 5 0:=by
 have o:ukd.auG (aee:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.aOD
 have b:=(o.pow n) 0
 change Pl (((Polynomial.C (X:Nu K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
lemma diK{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(wh:W/(w-1)<=JB\/J+s<=JB)
  (x:I↪K)(y:I->K[X])(g:R->I)(D:E->I)
  (c:Finset I)(f:ℕ)
  (k m b:I->ℕ)(O:R->ℕ)(N Q:E->ℕ)
  (B: ∀ i∈c,∃ r,g r=i/\O r=f)
  (wd: ∀ i,b i≠0 ->
   (∃ r:R,g r=i/\O r=b i)\/(∃ r:E,D r=i/\N r=b i))
  (G:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (V:F=∑ e,cC (G e)*ucS e.1)(height:mixed q F<=H)
  (wb:Irreducible F)(h:F.natDegree=1)(wa:contactDeriv F=0)
  (n:wdeg w F<=WF)(wi:w-1<=WF)
  (o:(F.coeff 1).natDegree=4)
  (we: ∀ i,twOrdGE (localized (x i) (y i) G) (k i))
  (S: ∀ j,(F.coeff j).natDegree<=5)
  (C:Irreducible (adY F))
  (l: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) G) a b≠0)
  (hy: ∀ i,(y i).natDegree<=q)
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (wc: ∀ r,k (g r)=2)
  (wf: ∀ r,GU (F.coeff 1) (x (g r))≠0)
  (L:E->Nu K)(db:E->ℕ)
  (hd: ∀ i,db i<=JB)(U: ∀ i,L i≠0)
  (wg: ∀ i,Q i<=5)(hL: ∀ i,Pl (L i) 0 (db i) H)
  (t: ∀ r,(localized (x (D r)) (y (D r)) G).coeff 0=
   (X:Nu K)^(Q r)*L r)
  (M: ∀j,GU (F.coeff 1) (x (D j))=0)
  (p:(∑ i,Fintype.card (FC (m i) s q T))+
    (∑ r:R,Fintype.card (DG.aap (m (g r)) s (O r) J q (T+s*H)))+
    Fintype.card (ud2 E s JB T H N)+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 E s JB T H N db)):
  ∃ (Q':BiPoly (Polynomial K))(afx:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   afx.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q' w+2*f*c.card<=W+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s<=
    Da Q' (x i) (y i)+(if i∈c then 2*f else 0)) /\
   ∀ z∉afx,∀ (P:K[X])(fits:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain⟨u,v,proper,capG,primary,rtests,etests⟩:=lYD hw hs hH wh x y hy k m g D O N
  G F V height wb h wa C d dn dp cap S we l (fun i=>(X:Nu K)^Q i) L db hd U
  (fun i=>lS2 (Q i) (wg i)) hL M p
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have A:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  LG.bWU (R:=K[X][X]) (F:=FractionRing K[X][X])
   (ajt d) F (source q T u) s J h gs cap.le capG
 exact urR hw hs x y g D c f k m b O N Q B wd
  G F V height wb h wa n wi o we wc wf u v proper A primary rtests L t etests
end
end ProximityPrize.SubmissionBinaryLower.MX
end ProofsThinGraded69
section ProofsPlainPayer49
namespace ProximityPrize.SubmissionBinaryLower.fl8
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
section
private lemma u8s:oN 1048575 2800 10855 2801 = ![3924201,7325175200,0,7680991922752400,16132003285760728100,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma fyx:oN 1048575 2800 10855 10855 = ![26479428,161320989556,0,169157121389415100,1246456749288998459300,0,0,0]:=by
 apply Iq 1048575 2800 10855 2801 4027 0 2800 0 2801 0 0 (by decide) _ _ u8s
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma fyy:oN 1048575 2800 10855 10856 = ![26482228,161351383556,0,169188991774046500,1246802702314172306300,0,0,0]:=by
 rw[show (10856:ℕ)=10855+1 by decide,Xp,fyx]
 decide+kernel
lemma Vi:oN 1048575 2800 10855 13656 = ![30402228,207563609756,3660626200,217645969544377700,1819844243317355035400,47041047306237553100,44861888747200,5125791346200]:=by
 apply Iq 1048575 2800 10855 10856 1400 1 2800 2 2798 2 (-2) (by decide) _ _ fyy
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma u6V:oN 1048575 2799 10851 2800 = ![3921400,7317332400,0,7672768162663800,16108976757512648100,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma fx1:oN 1048575 2799 10851 10852 = ![26462974,161174847750,0,169003880779491624,1244980122376691159550,0,0,0]:=by
 apply Iq 1048575 2799 10851 2800 4026 0 2799 0 2800 0 0 (by decide) _ _ u6V
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma fx2:oN 1048575 2799 10851 13650 = ![30380174,207337091150,3656706200,217408447843151424,1817191498263069252450,46973418678605603100,44797392990000,5118474013800]:=by
 apply Iq 1048575 2799 10851 10852 1399 1 2798 2 2798 2 (-2) (by decide) _ _ fx1
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2799 10851 13651 = ![30380174,207337091150,3656706200,217408447843151424,1817191498263069252450,46973418678605603100,44797392990000,5118474013800]:=by
 rw[show (13651:ℕ)=13650+1 by decide,Xp,fx2]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,754,11266956888,135,162,427684,7751528907,(if q=1 then 19016388643 else 34158106738),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 3600 22055 23766468095 241985056 q (765722916*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma k3c:rankKerD 3600 2800=25846188000/\tH 3600 2800=89680099325700:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k3b:rankKerD 3600 2799=25839385800/\tH 3600 2799=89645330500500:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k3a:rankKerD 3599 2799=25823148000/\tH 3599 2799=89572783698300:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private def tT:sN.qZ:=
 ⟨3600,2800,1279,886,2,10855,22055,23768461595,241998555,765605316,765722916,5936200000000000000,true,128528168060,3,
  ⟨true,752,10865524268,140,163,427683,7732479384,18595906500,0,0⟩,⟨true,752,10865524268,140,163,427683,7732479384,33326667218,0,0⟩,
  30402228,207563609756,3660626200,217645969544377700,1819844243317355035400,47041047306237553100,44861888747200,5125791346200,
  30380174,207337091150,3656706200,217408447843151424,1817191498263069252450,46973418678605603100,44797392990000,5118474013800,
  25846188000,89680099325700,25839385800,89645330500500,25823148000,89572783698300,25878689203,89825365754102,25839385800,89645330500500,51204716360,219417049109020,51143857197,219069489192948,42437639741,171124246490890,42362574514,170722582556532⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,k3c,k3b,k3a,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 14318291625 2800 14313048750 2799 15994746015 (-2558) (-786) (-2554)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-6525233660852554289644) 23259015256793138 49718157458467428 24854810681684628 (-24886862137757610) 2633043282838 (-3001126630413800)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-6526118119409667913154) 23259014132726700 49718526312951202 24855180737765602 (-24885724153510536) 3000728480772 (-3001261928543200)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-6526645089059028169354) 23258878834597300 49718897325271202 24855551750085602 (-24885610152070536) 3371160640772 (-3000991187244400)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-13050467313182370494610) 46518030483206102 99436314851994854 49709621330904854 (-49773724243008856) 5266086562284 (-6002253256907600)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-13052236230296597741630) 46518028235073226 99437052560962402 49710361443066802 (-49771448274514708) 6001456958152 (-6002523853166400)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-13053290169595318254030) 46517757638814426 99437794585602402 49711103467706802 (-49771220271634708) 6742321278152 (-6001982370568800)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:280613*1000000<=1000000*t+2137647*n₀+1068663*n₁-1070781*n₃-129025*tau+104*E):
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
end
end ProximityPrize.SubmissionBinaryLower.fl8
end ProofsPlainPayer49
namespace ProximityPrize.SubmissionBinaryLower.ass
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK uck ucz LA Sc Sf ucb LG BE sY MX lY Og
open KW (TB MY)
open udj (regular three)
open ucg (count)
open ubx (A linePow)
open udD (G_val)
open Ef (tM)
open sN ctB
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma fPk{c:qZ}{a:ℕ}(l:cbi c a)(m:c.isTight=true)(B:c.excStep=2)
  {n o:I->K}{q:ℕ}(V:q=1\/q=2)
  (f:Model n o q)(p:Xo f)
  (y: ∀ i,f.k i<=3)(U:f.WF<=5677590)(_n3:(three f).card<=99880)
  (d:K[X][X])(w:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (v: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (G: ∀ z∈S,2*(c.e:ℤ)*(tM f:ℤ)+(c.s:ℤ)*G_val f.WF f.k (Az z)<=(a:ℤ))
  (D:c.MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC n o q S P Az (c.pBud1*q+2097152*(42*q)):=by
 classical
 have ok:=of_decide_eq_true l.hok
 have O:1<=c.s:=by omega
 have x:2<=c.J+c.s:=by omega
 let H:=mixed q f.F;let h:=TS d;let T:=c.aux1*q
 obtain⟨hT,hbud⟩ := dwQ l V f p y U d w D
 simp only[m, ↓reduceIte] at hbud
 have rr:=cRR l m q H
 have R:=(ejX c B x (OL f).card T H hT).trans_eq (by rw[ud4])
 have u:
   (∑ i,Fintype.card (FC (c.Ie f i) c.s q T)) +
    (regular f).card*Fintype.card (DG.aap (c.b+c.r) c.s c.r c.J q (T+c.s*H)) +
    Fintype.card (ud2 (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e)) +
    Fintype.card (SU wY (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h) <
   Fintype.card (SU wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (ud7 (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];dsimp only[T,H,h] at hbud R ⊢;push_cast at hbud R ⊢;linarith only[hbud,R]
 obtain⟨r,rmem,ronto⟩ := uex (regular f)
 obtain⟨e,emem,eonto⟩ := uex (OL f)
 choose L Ln Lb Lf using fun i=>b0n c f le_rfl (e i) (emem i)
 have g (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
 have t:
   (∑ i,Fintype.card (FC (c.Ie f i) c.s q T)) +
    (∑ j,Fintype.card (DG.aap (c.Ie f (r j)) c.s c.r c.J q (T+c.s*H))) +
    Fintype.card (ud2 (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e)) +
    Fintype.card (SU wY (c.weight f-wdeg wY f.F) (c.s-1) q (T-mixed q f.F) (c.J-4) d.natDegree h) <
   Fintype.card (SU wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (ud7 (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
  have tc:=cR1 (fun j=>c.Ie f (r j)) c.s c.r c.J q (T+c.s*H) (fun j=>(g j).2.2.1)
  have gc:=ugk (congrArg (c.weight f - ·) f.fw) wY (c.s-1) q (T-H) (c.J-4) d.natDegree h
  rw[tc,gc];exact u
 have A (i:I)(hi':i∈regular f): ∃ j,r j=i/\c.r=c.r:=by
  obtain⟨j,hj⟩ := ronto i hi';exact⟨j,hj,rfl⟩
 have C (i:I)(non:c.abZ f i≠0):
   (∃ j,r j=i/\c.r=c.abZ f i)\/(∃ j,e j=i/\c.e=c.abZ f i):=by
  by_cases N:i∈regular f
  ·obtain⟨j,hj⟩ := ronto i N;exact Or.inl ⟨j,hj,(ueH c f i N).2.2.2.symm⟩
  by_cases M:i∈OL f
  ·obtain⟨j,hj⟩ := eonto i M;exact Or.inr ⟨j,hj,(ax4 c f i M).2.2.symm⟩
  ·simp[qZ.abZ,N,M] at non
 have W:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d w).1
 obtain⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩ := diK
  (J:=c.J) (JB:=c.J+c.s) (by decide:1 < wY) O hT (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow n o q) r e (regular f) c.r f.k (c.Ie f) (c.abZ f)
  (fun _=>c.r) (fun _=>c.e) (fun _=>3) A C f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF n o q)
  d w.1 w.2.1 W (fun j=>(g j).1) (fun j=>(g j).2.1)
  L (fun _=>2) (fun _=>x) Ln (fun _=>by decide) Lb Lf (fun j=>(ax4 c f (e j) (emem j)).2.1) t
 exact fGc l V f p y U S P Az v G Q E proper qcap ec sc wt ordQ capQ
lemma Tr{c:qZ}(l:Cert c)(b:c.isTight=true)(j:c.excStep=2)
  {g h:I->K}{q:ℕ}(s:q=1\/q=2)
  (f:Model g h q)(a:Xo f)
  (m: ∀ i,f.k i<=3)(r:f.WF<=5677590)(_n3:(three f).card<=99880)
  (d:K[X][X])(p:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (e: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (o: ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
  (n:c.MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC g h q S P Az (c.pBud1*q+2097152*(42*q)):=by
 exact fPk l b j s f a m r _n3 d p S P Az e (fun z t=>fGd c f a (Az z) (o z t)) n
end ProximityPrize.SubmissionBinaryLower.ass
namespace ProximityPrize.SubmissionBinaryLower.a8i
open Polynomial ubi ubw ucq uck uf8 ucK ucz
open uoH Sc MX
local notation (priority:=high) "X" => Polynomial.X
open LA hiding Aux
open ug8 ukL umH urJ
open Fa uf4 LG BE sY
open KW (bGG)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
section
variable {K:Type} [Field K] [CharP K 2]
abbrev bNv(B:Type*)(s JB T H:ℕ)(b a c:B->ℕ):=
 Σ i:B,Σ j:Fin (b i),↥(inp s JB T H (a i) (c i) j.val)
abbrev bEY(B:Type*)(s JB T H:ℕ)(a b:B->ℕ):=
 Σ i:B,Σ j:Fin (a i),↥(out s JB T H (b i) j.val)
lemma hYz{w WF q H:ℕ}(f:0< w)(x:K)(y:K[X])(k:y.natDegree<=q)
  (a:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (c:F=∑ e,cC (a e)*ucS e.1)(height:mixed q F<=H)
  (b:∀ i,(F.coeff i).natDegree<=5):
  ao2 (shift (localized x y a)) 1 5 H:=by
 have h:=native (J:=5) (T:=H) x y q k f a
 have m (e:KerDIdx w WF 1)(hn:a e≠0):(a e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=H:=by
  have o:=drR f a (c ▸ height) e hn
  have p:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
  omega
 have n (e:KerDIdx w WF 1)(hn:a e≠0):2*e.1.2.2.1+e.1.2.1<=5:=by
  have j:coord F e=a e:=c ▸ coord_sum f a e
  have d:coord F e≠0:=j ▸ hn
  have g:(F.coeff e.1.1).coeff (2*e.1.2.2.1+e.1.2.1)≠0:=by
   intro l;apply d;simp[coord,l]
  exact(le_natDegree_of_ne_zero g).trans (b _)
 exact h m n
lemma aIp{w W s q T:ℕ}(d:1< w)(x:K)(y:K[X])(f:y.natDegree<=q)
  (u:afD K w W s q T):
  ao2 (shift (alc x y u)) s (W/(w-1)) T:=by
 have h:=native (J:=W/(w-1)) (T:=T) x y q f (by omega:0< w) (decode (width q T) u)
 have g (e:KerDIdx w W s)(hn:decode (width q T) u e≠0):
   (decode (width q T) u e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=T:=by
  have b:=u0F (fun e:KerDIdx w W s=>q*uck.grade e.1) T u e hn
  change (decode (width q T) u e).natDegree+q*uck.grade e.1<=T at b
  have a:2*e.1.2.2.1+e.1.2.1<=uck.grade e.1:=by unfold uck.grade;omega
  have:=Nat.mul_le_mul_left q a;omega
 have j (e:KerDIdx w W s)(_:decode (width q T) u e≠0):2*e.1.2.2.1+e.1.2.1<=W/(w-1):=by
  have c:=unw.u7P w W s d e
  unfold uck.grade at c;omega
 exact h g j
lemma ej8{a:K[X][X]}(g:a≠0)(f:(line a a.derivative).IsPrimitive)
  {w W s q T J:ℕ}(k:1< w)(x:K)(y:K[X])(l:y.natDegree<=q)
  (u:SU w W s q T J a.natDegree (TS a)->K):
  ao2 (shift (alc x y (aon a w W s q T J u))) s (J+s) T:=by
 let v:=aon a w W s q T J u
 have c:0< w:=by omega
 have h:=native (J:=J+s) (T:=T) x y q l c (decode (width q T) v)
 have m (e:KerDIdx w W s)(hn:decode (width q T) v e≠0):
   (decode (width q T) v e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=T:=by
  have d:=u0F (fun e:KerDIdx w W s=>q*uck.grade e.1) T v e hn
  change (decode (width q T) v e).natDegree+q*uck.grade e.1<=T at d
  have o:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
  unfold uck.grade at d
  omega
 have n (e:KerDIdx w W s)(hn:decode (width q T) v e≠0):
   2*e.1.2.2.1+e.1.2.1<=J+s:=by
  have b:coord (aLk a w W s q T J u) e=decode (width q T) v e:=by
   rw[<-u8S g f w W s q T J k u]
   change coord (∑ e',cC (decode (width q T) v e')*ucS e'.1) e=_
   exact coord_sum c _ _
  by_contra! j
  apply hn
  rw[<-b]
  unfold coord
  rw[fxD a w W s q T J c u _ _ j,coeff_zero]
 exact h m n
variable {K:Type} [Field K] [CharP K 2]{I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
lemma iHV{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(wq:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K)(y:I->K[X])(hy:∀ i,(y i).natDegree<=q)
  (n f:I->ℕ)(N:R->I)(D:B->I)(m k:R->ℕ)(c:B->ℕ)
  (S:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (wm:F=∑ e,cC (S e)*ucS e.1)(height:mixed q F<=H)
  (wd:Irreducible F)(wa:F.natDegree=1)(wo:contactDeriv F=0)
  (wf:Irreducible (adY F))
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (wk:∀ j,(F.coeff j).natDegree<=5)
  (ws:∀ i,twOrdGE (localized (x i) (y i) S) (n i))
  (Q:∀ i,∃ a b,a+b=n i/\acO (localized (x i) (y i) S) a b≠0)
  (er:B->ℕ)(L:B->Nu K)(db st:B->ℕ)
  (hd:∀ i,db i<=JB)(wl:∀ i,L i≠0)
  (he:∀ i,er i=3\/er i=4)
  (wr:∀ i,(localized (x (D i)) (y (D i)) S).coeff 0=(X:Nu K)^(er i)*L i)
  (wg:∀ i,aYZ (L i) (st i))(hL:∀ i,Pl (L i) 0 (db i) H)
  (wt:∀j,GU (F.coeff 1) (x (D j))=0)
  (wb:(∑ i,Fintype.card (FC (f i) s q T))+
    (∑ r,Fintype.card (DG.aap (k r) s (m r) J q (T+s*H)))+
    Fintype.card (bEY B s JB T H c st)+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (f i-n i) (s-1) q (T-H)))+
    Fintype.card (bNv B s JB T H c db st)):
  ∃ (u:afD K w W s q T)(v:Aux K f n s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(alI (ajt d) (source q T u)).natDegree<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) S*akf (decode (alw q (T-H)) (v i))) (f i)) /\
   (∀ r:R,∀ l< m r,∀ j,2*k r+3*s<=2*l+j->j<=J+4*s ->
    ((DG.phi F (x (N r)) (y (N r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,ato (localized (x (D r)) (y (D r)) S) ((X:Nu K)^(er r)) (L r) (c r)
    (alc (x (D r)) (y (D r)) u)):=by
 classical
 let U:=SU w W s q T J d.natDegree (TS d)->K
 let V:=Aux K f n s 1 q T H
 let C:=bNv B s JB T H c db st->K
 let bx:=x∘D
 let P:=y∘D
 let bf (r:B):=localized (bx r) (P r) S
 let wi:(U×V)→ₗ[K](afD K w W s q T×V):=
  ((aon d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let o:=(aon d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let M:=(primary f n x y S).comp
  (wi.comp (LinearMap.fst K (U×V) C))
 let A:((U×V)×C)→ₗ[K]((r:R)->DG.aap (k r) s (m r) J q (T+s*H)->K):=
  LinearMap.pi (fun i =>
   (DG.bly F (x (N i)) (y (N i)) (k i) (m i) J (T+s*H)).comp o)
 let E (i:B):C→ₗ[K] Vars K s JB T H (db i) (st i) (c i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let O (i:B):((U×V)×C)→ₗ[K] Eqs K s JB T H (st i) (c i):=
  (aiJ (bf i) (er i) (L i) (alc (bx i) (P i))).comp
   (o.prod ((E i).comp (LinearMap.snd K (U×V) C)))
 let G:((U×V)×C)→ₗ[K](bEY B s JB T H c st->K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (O r.1))
 let we:=M.prod (A.prod G)
 have bz (uvz:(U×V)×C)(h:G uvz=0)(i:B):O i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let wp:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have wh:0< w:=by omega
 have wn:=wm ▸ height
 have hf r:ao2 (shift (bf r)) 1 5 H:=
  hYz (by omega) _ _ (hy (D r)) S F wm height wk
 have unique:∀ u,we u=0->wp u=0->u=0:=by
  rintro⟨⟨u,v⟩,z⟩ eq eu
  have p:primary f n x y S (aon d w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:aon d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=brp f n x y S wh hs hH hy wn ws Q
   (aon d w W s q T J u,v) p uu
  have ez:G ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (P i)
   have e:o ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change aiJ (bf i) (er i) (L i) g
    (o ((u,v),z),E i z)=0 at et
   rw[e] at et
   have h:=a8i.unique (bf i) (er i) (L i) g (0,E i z)
    hH (hd i) (wl i) (hL i) et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K (Rows K f s q T ×
    (((r:R)->DG.aap (k r) s (m r) J q (T+s*H)->K)×(bEY B s JB T H c st->K)))+
    Module.finrank K (SU w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (TS d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only[Nat.add_assoc,Nat.cast_id] using wb
 obtain⟨co,inj⟩:=bWS dn dp w W s q T J hw F wd.ne_zero wa wo cap
 obtain⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=caF we wp _ co inj unique sz
 let U':=aon d w W s q T J u
 have hp:primary f n x y S (U',v)=0:=congrArg Prod.fst zero
 have wc:=bWT dn dp w W s q T J hw F wd wf wa wo u notBad
 have wj:=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine⟨U',v,r.symm ▸ wc,r.symm ▸ wj,?_,?_,?_⟩
 ·exact uyy f n x y S wh hs hH hy wn (U',v) hp
 ·have er:A ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:DG.bly F (x (N i)) (y (N i)) (k i) (m i) J (T+s*H) U'=0:=
   congrFun er i
  exact DG.cpS F (x (N i)) (y (N i)) (k i) (m i) J H wh
   (hy (N i)) height U' eo l j hl lo hi
 ·have eb:G ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (P i)
  change aiJ (bf i) (er i) (L i) g (U',E i z)=0 at e
  have gr:ao2 (shift (g U')) s JB T:=by
   rcases wq with h|h
   ·exact(aIp hw (bx i) (P i) (hy (D i)) U').mono le_rfl h le_rfl
   ·exact(ej8 dn dp hw (bx i) (P i) (hy (D i)) u).mono le_rfl h le_rfl
  exact hYB (bf i) (er i) (L i) g (U',E i z)
   hH (hd i) (he i) (hf i) (wr i) (wg i) (hL i) gr e
lemma interp{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(O:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K)(y:I->K[X])(hy:∀ i,(y i).natDegree<=q)
  (h c:I->ℕ)(n:R->I)(k:B->I)(g:R->ℕ)(f:B->ℕ)
  (p:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (P:F=∑ e,cC (p e)*ucS e.1)(height:mixed q F<=H)
  (M:Irreducible F)(A:F.natDegree=1)(S:contactDeriv F=0)
  (t:Irreducible (adY F))
  (d:K[X][X])(V:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (E:∀ j,(F.coeff j).natDegree<=5)
  (U:∀ i,twOrdGE (localized (x i) (y i) p) (h i))
  (m:∀ i,∃ a b,a+b=h i/\acO (localized (x i) (y i) p) a b≠0)
  (D:B->ℕ)(L:B->Nu K)(db N:B->ℕ)
  (hd:∀ i,db i<=JB)(G:∀ i,L i≠0)
  (he:∀ i,D i=3\/D i=4)
  (Q:∀ i,(localized (x (k i)) (y (k i)) p).coeff 0=(X:Nu K)^(D i)*L i)
  (z:∀ i,aYZ (L i) (N i))(hL:∀ i,Pl (L i) 0 (db i) H)
  (C:∀j,GU (F.coeff 1) (x (k j))=0)
  (o:(∑ i,Fintype.card (FC (c i) s q T))+
    (∑ r,Fintype.card (DG.aap (c (n r)) s (g r) J q (T+s*H)))+
    Fintype.card (bEY B s JB T H f N)+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (c i-h i) (s-1) q (T-H)))+
    Fintype.card (bNv B s JB T H f db N)):
  ∃ (u:afD K w W s q T)(v:Aux K c h s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(alI (ajt d) (source q T u)).natDegree<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) p*akf (decode (alw q (T-H)) (v i))) (c i)) /\
   (∀ r:R,∀ l< g r,∀ j,2*c (n r)+3*s<=2*l+j->j<=J+4*s ->
    ((DG.phi F (x (n r)) (y (n r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,ato (localized (x (k r)) (y (k r)) p) ((X:Nu K)^(D r)) (L r) (f r)
    (alc (x (k r)) (y (k r)) u)):=
 iHV hw hs hH O x y hy h c n k g
  (fun r=>c (n r)) f p F P height M A S t d V dp
  cap E U m D L db N hd G he Q z hL C o
end
section
open ucK uck ucz DG ujb
open LA ukL Sc Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
open LG BE sY
open Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
lemma capture{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(wh:W/(w-1)<=JB\/J+s<=JB)
  (x:I↪K)(y:I->K[X])(g:R->I)(G:E->I)
  (c:Finset I)(f:ℕ)
  (k m b:I->ℕ)(Q:R->ℕ)(O S:E->ℕ)
  (B: ∀ i∈c,∃ r,g r=i/\Q r=f)
  (we: ∀ i,b i≠0 ->
   (∃ r:R,g r=i/\Q r=b i)\/(∃ r:E,G r=i/\O r=b i))
  (M:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (wa:F=∑ e,cC (M e)*ucS e.1)(height:mixed q F<=H)
  (wc:Irreducible F)(h:F.natDegree=1)(wb:contactDeriv F=0)
  (o:wdeg w F<=WF)(wj:w-1<=WF)
  (p:(F.coeff 1).natDegree=4)
  (wf: ∀ i,twOrdGE (localized (x i) (y i) M) (k i))
  (U: ∀ j,(F.coeff j).natDegree<=5)
  (C:Irreducible (adY F))
  (n: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) M) a b≠0)
  (hy: ∀ i,(y i).natDegree<=q)
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (wd: ∀ r,k (g r)=2)
  (wg: ∀ r,GU (F.coeff 1) (x (g r))≠0)
  (L:E->Nu K)(db st:E->ℕ)
  (hd: ∀ i,db i<=JB)(V: ∀ i,L i≠0)
  (wi:∀ i,S i=3\/S i=4)(D:∀ i,aYZ (L i) (st i))(hL: ∀ i,Pl (L i) 0 (db i) H)
  (l: ∀ r,(localized (x (G r)) (y (G r)) M).coeff 0=
   (X:Nu K)^(S r)*L r)
  (N: ∀j,GU (F.coeff 1) (x (G j))=0)
  (t:(∑ i,Fintype.card (FC (m i) s q T))+
    (∑ r:R,Fintype.card (DG.aap (m (g r)) s (Q r) J q (T+s*H)))+
    Fintype.card (bEY E s JB T H O st)+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H)))+
    Fintype.card (bNv E s JB T H O db st)):
  ∃ (Q':BiPoly (Polynomial K))(afx:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   afx.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q' w+2*f*c.card<=W+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s<=
    Da Q' (x i) (y i)+(if i∈c then 2*f else 0)) /\
   ∀ z∉afx,∀ (P:K[X])(fits:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain⟨u,v,proper,capG,primary,rtests,etests⟩:=interp hw hs hH wh x y hy k m g G Q O
  M F wa height wc h wb C d dn dp cap U wf n S L db st hd V wi l D hL N t
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have A:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  LG.bWU (R:=K[X][X]) (F:=FractionRing K[X][X])
   (ajt d) F (source q T u) s J h gs cap.le capG
 exact urR hw hs x y g G c f k m b Q O S B we
  M F wa height wc h wb o wj p wf wd wg u v proper A primary rtests L l etests
end
end ProximityPrize.SubmissionBinaryLower.a8i
namespace ProximityPrize.SubmissionBinaryLower.a8i
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK uck ucz LA Sc Sf ucb LG BE sY MX lY Og
open KW (TB MY)
open udj (regular three)
open ucg (count)
open ubx (A linePow)
open udD (G_val)
open Ef (tM)
open sN ctB
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open Fa ufW ukL ujb
local notation (priority:=high) "X" => Polynomial.X
def aeP(c:qZ)(T:ℕ):ℤ:=(c.e:ℤ)*(c.e-1:ℤ)*(T+1:ℤ)
def aY0(d t:ℕ)(P:Prop):Prop:=
 (d=2/\t=2 /\ ¬P)\/(d=2/\t=1/\P)\/(d=1/\t=2/\P)
private lemma iqA(e T:ℕ):
 (∑ i∈Finset.range e,2*(i:ℤ)*(T+1:ℤ))=(e:ℤ)*(e-1:ℤ)*(T+1:ℤ):=by
 induction e with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];push_cast;ring
private lemma aDB(c:qZ)(f:c.excStep=2)(n:2<=c.J+c.s)
 (T H:ℕ)(o:H<=T)(d t:ℕ)(P:Prop)(kO:aY0 d t P):
 (∑ i:Fin c.e,(((out c.s (c.J+c.s) T H t i.val).card:ℤ) -
  (inp c.s (c.J+c.s) T H d t i.val).card))+(if P then aeP c T else 0) <=
  2*c.aec*((T:ℤ)+1)+c.aiZ*H:=by
 have j:(∑ i∈Finset.range c.e,((c.s:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*(i:ℤ)+1)*H)) =
     2*c.aec*((T:ℤ)+1)+c.aiZ*H:=by
   have a:(∑ i∈Finset.range c.e,((c.s:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*(i:ℤ)+1)*H)) =
       (2*((T:ℤ)+1))*(∑ i∈Finset.range c.e,((c.s:ℤ)+2*i+1)) +
       (H:ℤ)*(∑ i∈Finset.range c.e,((c.s:ℤ)+2*i+1)*(2*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1)):=by
     rw[Finset.mul_sum,Finset.mul_sum, <- Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro i _;ring
   have g:=cau c;have h:=car c;rw[f] at g h
   push_cast at g h;rw[a,g,h];ring
 have k:(if P then aeP c T else 0)=
   ∑ i∈Finset.range c.e,if P then 2*(i:ℤ)*(T+1:ℤ) else 0:=by
  by_cases b:P
  ·simp only[b, ↓reduceIte,aeP,iqA]
  ·simp[b]
 rw[<-j,k,<-Fin.sum_univ_eq_sum_range,<-Fin.sum_univ_eq_sum_range,
    <-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro i _
 unfold out inp
 rw[ar8,ar8]
 have l:H<=T+i.val*H:=o.trans (Nat.le_add_right ..)
 have m:d<=c.J+c.s+5*i.val:=by rcases kO with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩<;>omega
 push_cast [Nat.cast_sub l,Nat.cast_sub m]
 rcases kO with ⟨rfl,rfl,b⟩|⟨rfl,rfl,b⟩|⟨rfl,rfl,b⟩
 ·rw[if_neg b,<- sub_nonneg];push_cast;ring_nf;positivity
 ·rw[if_pos b,<- sub_nonneg];push_cast;ring_nf;positivity
 ·rw[if_pos b,<- sub_nonneg];push_cast;ring_nf;positivity
lemma dGO(c:qZ)(a:c.excStep=2)(b:2<=c.J+c.s)
 (T H:ℕ)(f:H<=T)(B:Finset I)(P:I->Prop)(d t:B->ℕ)
 (kO:∀ i:B,aY0 (d i) (t i) (P i)):
 (Fintype.card (bEY B c.s (c.J+c.s) T H (fun _=>c.e) t):ℤ) -
 Fintype.card (bNv B c.s (c.J+c.s) T H (fun _=>c.e) d t) +
 ((B.filter P).card:ℤ)*aeP c T <=
 B.card*(2*c.aec*((T:ℤ)+1)+c.aiZ*H):=by
 have h:=Finset.sum_le_sum (s:=Finset.univ) fun i:B=>fun _=>aDB c a b T H f (d i) (t i) (P i) (kO i)
 have e:(∑ i:B,if P i then aeP c T else 0)=((B.filter P).card:ℤ)*aeP c T:=by
  change (∑ i∈B.attach,if P i then aeP c T else 0)=_
  rw[Finset.sum_attach B (fun i=>if P i then aeP c T else 0),<-Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul]
 simp only[bEY,bNv,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum]
 simpa only[Finset.sum_add_distrib,Finset.sum_sub_distrib,e,Finset.sum_const,
   Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_add] using h
private lemma hWB{R:Type*} [CommRing R](p:R[X])(x:R)(n k:ℕ)
  (d:p.natDegree< n):
  (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)):=by
 nth_rw 1 [p.as_sum_range' n d]
 simp only[map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
private lemma hU4(p:K[X][X])(x:K[X])(c:p.natDegree<=5):
  (taylor x p).coeff 3=p.coeff 3:=by
 rw[hWB _ _ 6 _ (c.trans_lt (by decide))]
 have a:(4:K[X])=0:=by
  rw[show (4:K[X])=2*2 by ring,CharTwo.two_eq_zero,zero_mul]
 have b:(10:K[X])=0:=by
  rw[show (10:K[X])=2*5 by ring,CharTwo.two_eq_zero,zero_mul]
 simp only[Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
  show Nat.choose 0 3=0 by decide,show Nat.choose 1 3=0 by decide,
  show Nat.choose 2 3=0 by decide,show Nat.choose 3 3=1 by decide,
  show Nat.choose 4 3=4 by decide,show Nat.choose 5 3=10 by decide,
  Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,a,b,mul_zero,
  Nat.sub_self,pow_zero,mul_one,zero_add,add_zero]
def bNu{a b:I->K}{q:ℕ}(f:Model a b q)(i:I):Prop:=
 (GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0 \/
 (taylor (linePow a b q i) (GU (f.F.coeff 0) (BinaryIRSProfile.domain i))).coeff 4=0
private lemma iO3{L:Nu K}{H:ℕ}(b:Pl L 0 2 H):
 Pl L.divX 0 1 H:=by
 have h (a j k:ℕ)(n:c3 L.divX a j k≠0):c3 L a (j+1) k≠0:=by
  unfold c3 at *;rw[coeff_divX] at n;exact n
 refine⟨fun a j k n=>?_,fun a j k n=>?_,fun a j k n=>?_⟩
 ·have:=b.slope _ _ _ (h a j k n);omega
 ·have:=b.aOD _ _ _ (h a j k n);omega
 ·have:=b.seed _ _ _ (h a j k n);omega
private lemma fzb{L:Nu K}{H:ℕ}(b:Pl L 0 2 H)
 (z:L.coeff 1=0):L.derivative=0:=by
 apply Polynomial.ext
 intro i
 rw[coeff_derivative,coeff_zero]
 rcases i with _|_|i
 ·rw[z,zero_mul]
 ·rw[show ((1:ℕ):K[X][X])+1=0 by rw[Nat.cast_one,one_add_one_eq_two,CharTwo.two_eq_zero],mul_zero]
 ·have h:L.coeff (i+2+1)=0:=by
   apply Polynomial.ext;intro a
   rw[coeff_zero]
   apply Polynomial.ext;intro l
   rw[coeff_zero]
   by_contra c
   have:=b.aOD a (i+2+1) l c
   omega
  rw[h,zero_mul]
lemma f8Z(c:qZ){a j:I->K}{q H:ℕ}(f:Model a j q)
 (height:mixed q f.F<=H)(i:I)(v:i∈OL f):
 ∃ (L:Nu K)(d t r:ℕ),L≠0/\Pl L 0 d H/\(r=3\/r=4) /\
  (localized (BinaryIRSProfile.domain i) (linePow a j q i) f.fc).coeff 0=
    (X:Nu K)^r*L/\aYZ L t/\aY0 d t (bNu f i):=by
 obtain⟨k,ex,_⟩:=ax4 c f i v
 obtain⟨L,n,b,e⟩:=b0n c f height i v
 by_cases o:bNu f i
 case neg=>exact⟨L,2,2,3,n,b,.inl rfl,e,.inl rfl,.inl ⟨rfl,rfl,o⟩⟩
 let x:=BinaryIRSProfile.domain i
 let y:=linePow a j q i
 let g:=al1 x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have A:al1 x y (f.F.coeff 1)=0:=by
  change taylor y (GU (f.F.coeff 1) x)=0
  rw[show GU (f.F.coeff 1) x=0 from ex,map_zero]
 have z:p=g.map C:=by
  unfold p g
  rw[u2N,<-f.eq,u2M x y f.F f.slope.le,A,Polynomial.map_zero,zero_mul,add_zero]
 have s (m:ℕ)(h:g.coeff (m+3)=0):L.coeff m=0:=by
  change p=(X:Nu K)^3*L at e
  rw[<-coeff_X_pow_mul L 3 m,<-e,z,coeff_map,h,map_zero]
 by_cases l:L.coeff 0=0
 ·have u:(X:Nu K)*L.divX=L:=by
   exact(commute_X L.divX).eq.trans (by simpa only[l,map_zero,add_zero] using L.divX_mul_X_add)
  have w:L.divX≠0:=by intro h;apply n;rw[<-u,h,mul_zero]
  refine⟨L.divX,1,2,4,w,iO3 b,.inr rfl,?_,.inl rfl,.inr (.inr ⟨rfl,rfl,o⟩)⟩
  rw[e,show (4:ℕ)=3+1 by decide,pow_succ (X:Nu K) 3,mul_assoc,u]
 exact⟨L,2,1,3,n,b,.inl rfl,e,.inr ⟨rfl,l,fzb b (s 1 (by
  rcases o with h|h
  ·exact False.elim (l (s 0 ((hU4 _ y (natDegree_map_le.trans (f.degree 0))).trans h)))
  ·exact h))⟩,.inr (.inl ⟨rfl,rfl,o⟩)⟩
lemma iUQ{c:qZ}(g:Cert c)(l:c.isTight=true)(B:c.excStep=2)
  {m n:I->K}{q:ℕ}(W:q=1\/q=2)
  (f:Model m n q)(o:Xo f)
  (x: ∀ i,f.k i<=3)(V:f.WF<=5677590)(_n3:(three f).card<=99880)
  (d:K[X][X])(v:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (u: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (N: ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
  (G:c.cBY (2*(((OL f).filter (bNu f)).card:ℤ)*aeP c (c.aux1*q)) q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC m n q S P Az (c.pBud1*q+2097152*(42*q)):=by
 classical
 have ok:=of_decide_eq_true g.hok
 have R:1<=c.s:=by omega
 have C:2<=c.J+c.s:=by omega
 let H:=mixed q f.F;let h:=TS d;let T:=c.aux1*q
 obtain⟨hT,hbud⟩ := fE2 _ g W f o x V d v G
 simp only[l, ↓reduceIte] at hbud
 have rr:=cRR g l q H
 let e:↥(OL f)->I:=Subtype.val
 have w (i:↥(OL f)):e i∈OL f:=i.property
 have A (i:I)(h:i∈OL f):∃ j,e j=i:=⟨⟨i,h⟩,rfl⟩
 choose L db st er Ln Lb he Lf sp kO using fun i:↥(OL f)=>f8Z c f le_rfl (e i) (w i)
 have hd (i:↥(OL f)):db i<=c.J+c.s:=by
  rcases kO i with ⟨U,_⟩|⟨U,_⟩|⟨U,_⟩<;>omega
 have M:=dGO c B C T H hT (OL f) (bNu f) db st kO
 rw[ud4] at M
 have t:
   (∑ i,Fintype.card (FC (c.Ie f i) c.s q T)) +
    (regular f).card*Fintype.card (DG.aap (c.b+c.r) c.s c.r c.J q (T+c.s*H)) +
    Fintype.card (bEY ↥(OL f) c.s (c.J+c.s) T H (fun _=>c.e) st) +
    Fintype.card (SU wY (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h) <
   Fintype.card (SU wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (bNv ↥(OL f) c.s (c.J+c.s) T H (fun _=>c.e) db st):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];dsimp only[T,H,h] at hbud M ⊢;push_cast at hbud M ⊢;linarith only[hbud,M]
 obtain⟨r,rmem,ronto⟩ := uex (regular f)
 have a (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
 have p:
   (∑ i,Fintype.card (FC (c.Ie f i) c.s q T)) +
    (∑ j,Fintype.card (DG.aap (c.Ie f (r j)) c.s c.r c.J q (T+c.s*H))) +
    Fintype.card (bEY ↥(OL f) c.s (c.J+c.s) T H (fun _=>c.e) st) +
    Fintype.card (SU wY (c.weight f-wdeg wY f.F) (c.s-1) q (T-mixed q f.F) (c.J-4) d.natDegree h) <
   Fintype.card (SU wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (bNv ↥(OL f) c.s (c.J+c.s) T H (fun _=>c.e) db st):=by
  have tc:=cR1 (fun j=>c.Ie f (r j)) c.s c.r c.J q (T+c.s*H) (fun j=>(a j).2.2.1)
  have gc:=ugk (congrArg (c.weight f - ·) f.fw) wY (c.s-1) q (T-H) (c.J-4) d.natDegree h
  rw[tc,gc];exact t
 have y (i:I)(hi':i∈regular f): ∃ j,r j=i/\c.r=c.r:=by
  obtain⟨j,hj⟩ := ronto i hi';exact⟨j,hj,rfl⟩
 have D (i:I)(non:c.abZ f i≠0):
   (∃ j,r j=i/\c.r=c.abZ f i)\/(∃ j,e j=i/\c.e=c.abZ f i):=by
  by_cases O:i∈regular f
  ·obtain⟨j,hj⟩ := ronto i O;exact Or.inl ⟨j,hj,(ueH c f i O).2.2.2.symm⟩
  by_cases he:i∈OL f
  ·obtain⟨j,hj⟩ := A i he;exact Or.inr ⟨j,hj,(ax4 c f i he).2.2.symm⟩
  ·simp[qZ.abZ,O,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d v).1
 obtain⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩ := capture
  (J:=c.J) (JB:=c.J+c.s) (by decide:1 < wY) R hT (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow m n q) r e (regular f) c.r f.k (c.Ie f) (c.abZ f)
  (fun _=>c.r) (fun _=>c.e) er y D f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF m n q)
  d v.1 v.2.1 cd (fun j=>(a j).1) (fun j=>(a j).2.1)
  L db st hd Ln he sp Lb Lf (fun j=>(ax4 c f (e j) (w j)).2.1) p
 exact dxI g W f o x V S P Az u N Q E proper qcap ec sc wt ordQ capQ
