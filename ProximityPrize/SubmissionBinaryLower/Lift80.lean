import ProximityPrize.SubmissionBinaryLower.ThinTotal69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.dFp
open Polynomial ubi ubw ucq uck uf8 ucK u3T ucz LG BE sY Fa ujb DG
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local instance:CommRing (K[X][X]):=AddMonoidAlgebra.commRing
local instance:CommRing (K[X][X][X]):=AddMonoidAlgebra.commRing
set_option synthInstance.maxHeartbeats 350000
local notation "CP" => ContactPoly (Polynomial K)
local notation "R0" => Polynomial (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
lemma dxj(q w d:ℕ)(a:R0):
 let f:CP:=cX^(2*d)
 f≠0/\contactDeriv f=0/\f.natDegree=0/\wdeg w f<=2*d/\mixed q f<=0 /\
 (alI (ajt a) f).natDegree<=0:=by
 dsimp only
 refine⟨pow_ne_zero _ (C_ne_zero.mpr (C_ne_zero.mpr X_ne_zero)),?_,?_,?_,?_,?_⟩
 .rw[pow_mul];exact co4 _ _ (eiB _)
 .simp[cX,<-map_pow]
 .apply(ug4 _ _ _).mpr
  intro k j i b
  have c:(cX:CP)^(2*d)=C (C (X^(2*d))):=by simp[cX]
  rw[c] at b
  have h:k=0:=by by_contra e;rw[coeff_C,if_neg e,coeff_zero,coeff_zero] at b;exact b rfl
  subst k
  rw[coeff_C_zero] at b
  have g:j=0:=by by_contra e;rw[coeff_C,if_neg e,coeff_zero] at b;exact b rfl
  subst j
  rw[coeff_C_zero] at b
  have:=le_natDegree_of_ne_zero b
  rw[natDegree_X_pow] at this
  simpa using this
 .apply(ujW _ _ _).mpr
  intro k j i b
  have c:(cX:CP)^(2*d)=C (C (X^(2*d))):=by simp[cX]
  rw[c] at b ⊢
  have h:k=0:=by by_contra e;rw[coeff_C,if_neg e,coeff_zero,coeff_zero] at b;exact b rfl
  subst k
  rw[coeff_C_zero] at b ⊢
  have g:j=0:=by by_contra e;rw[coeff_C,if_neg e,coeff_zero] at b;exact b rfl
  subst j
  rw[coeff_C_zero] at b ⊢
  rw[coeff_X_pow];split<;>simp
 .simp[cX,alI,baseChange,shift,<-map_pow,Bivariate.swap_C]
lemma fQ0{a:R0}(g:a≠0)(f:(line a a.derivative).IsPrimitive)
 (w W s q T J:ℕ)(h:1< w)
 (F:CP)(c:F≠0)(d:contactDeriv F=0)
 (e:F.natDegree<=s)(m:wdeg w F<=W)(l:mixed q F<=T)
 (k:(alI (ajt a) F).natDegree<=J)
 (P:CP)(j:contactDeriv P=0)(n:P.natDegree<=s-F.natDegree)
 (r:wdeg w P<=W-wdeg w F)(p:mixed q P<=T-mixed q F)
 (o:(alI (ajt a) P).natDegree<=J-(alI (ajt a) F).natDegree):
 F*P∈LinearMap.range (aLk a w W s q T J):=by
 by_cases b:P=0
 .rw[b,mul_zero];exact Submodule.zero_mem _
 apply ejt g f w W s q T J h
 .rw[urS,d,j,mul_zero,zero_mul,zero_add]
 .rw[wdeg_mul _ c b];omega
 .rw[natDegree_mul c b];omega
 .rw[bOI _ c b];omega
 .rw[hUU,natDegree_mul (eja _ c) (eja _ b)];omega
open Fe.Gl
lemma i7T{w W WF s d:ℕ}(F P G Q:CP)(b:F.natDegree=1)(j:1<=s)
 (k:Q.natDegree<=s-1)(c:(cX:CP)^(2*d)*P=G+F*Q)
 (wf:wdeg w F<=WF)(f:w-1<=WF)(g:wdeg w G<=W+2*d)
 (a:resultant F P 1 s≠0):
 tG (A:=Polynomial K) (resultant F P 1 s) w<=W+s*(WF-(w-1)):=by
 have e:resultant F G 1 s=(C (X^(2*d)):BiPoly (Polynomial K))*resultant F P 1 s:=by
  rw[<-resultant_add_mul_right F G Q 1 s (by omega) b.le,<-c]
  rw[unr,unr,cX,<-C_pow,<-C_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw[coeff_C_mul];ring
 have h:=uu4 F G w WF (W+2*d) 1 s wf g (by simpa using f)
 rw[e,uwM _ _ _ (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero)) a] at h
 have l:=ukg (C (X^(2*d)):BiPoly (Polynomial K)) w 0 (by rw[coeff_C_zero];exact pow_ne_zero _ X_ne_zero)
 simp only[coeff_C_zero,natDegree_X_pow,mul_zero,add_zero] at l
 simp only[one_mul] at h
 omega
lemma iMw{w W d:ℕ}(F P G Q:CP)(c:(cX:CP)^(2*d)*P=G+F*Q)
 (g:1<=w)(k:wdeg w G<=W+2*d)(z:K)(p:K[X])(j:p.natDegree<=w)
 (a:evalContact (ubu F z) p=0):
 (evalContact (ubu P z) p).natDegree<=W:=by
 have e:=congrArg (fun V:CP=>evalContact (ubu V z) p) c
 simp only[ubu,Polynomial.map_add,Polynomial.map_mul,cMN,upN] at e
 change evalContact (ubu _ z) p*evalContact (ubu P z) p=
   evalContact (ubu G z) p+evalContact (ubu F z) p*evalContact (ubu Q z) p at e
 have f:evalContact (ubu ((cX:CP)^(2*d)) z) p=X^(2*d):=by
  simp[ubu,evalContact,cX]
 rw[f,a,zero_mul,add_zero] at e
 have h:=uy6 w (W+2*d) g (ubu G z) p j (urK.uzR w _ G k z)
 by_cases b:evalContact (ubu P z) p=0
 .simp[b]
 rw[<-e,natDegree_mul (pow_ne_zero _ X_ne_zero) b,natDegree_X_pow] at h
 omega
lemma join{U E:Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
 [AddCommGroup E] [Module K E] [FiniteDimensional K E]
 {a:R0}(C:a≠0)(L:(line a a.derivative).IsPrimitive)
 (w W s q T J d:ℕ)(O:1<w)(hs:1<=s)(hj:4<=J)
 (F:CP)(fn:F≠0)(V:F.natDegree=1)(S:contactDeriv F=0)
 (fw:wdeg w F<=W)(ft:mixed q F<=T)
 (cap:(alI (ajt a) F).natDegree=4)
 (rows:U→ₗ[K]E)
 (c:U→ₗ[K](SU w (W+2*d) s q T J a.natDegree (TS a)->K))
 (P:∀u,rows u=0->c u=0->u=0)
 (wa:Module.finrank K E+
  Fintype.card (SU w (W+2*d+2*d) s q T J a.natDegree (TS a))+
  2*Fintype.card (SU w (W+2*d-wdeg w F) (s-1) q (T-mixed q F) (J-4) a.natDegree (TS a)) <
  Module.finrank K U+
  Fintype.card (SU w (W+2*d) s q T J a.natDegree (TS a))+
  Fintype.card (SU w (W+2*d+2*d-wdeg w F) (s-1) q (T-mixed q F) (J-4) a.natDegree (TS a))):
 ∃ u:U,rows u=0/\c u ∉ cQI a w (W+2*d) s q T J F /\
  ∃ G Q:CP,wdeg w G<=W+2*d/\Q.natDegree<=s-1 /\
   (cX:CP)^(2*d)*aLk a w (W+2*d) s q T J (c u)=G+F*Q:=by
 let A:=SU w (W+2*d) s q T J a.natDegree (TS a)->K
 let M:=SU w (W+2*d+2*d) s q T J a.natDegree (TS a)->K
 let B:=SU w (W+2*d+2*d-wdeg w F) (s-1) q (T-mixed q F) (J-4) a.natDegree (TS a)->K
 let f:=aLk a w (W+2*d) s q T J
 let l:=aLk a w (W+2*d+2*d) s q T J
 let m:=aLk a w (W+2*d+2*d-wdeg w F) (s-1) q (T-mixed q F) (J-4)
 let y:=cQI a w (W+2*d) s q T J F
 let π:CP:=cX^(2*d)
 have mi:Function.Injective l:=dsi C _ _ _ _ _ _ (by omega)
 have h1 (u:A):π*f u∈LinearMap.range l:=by
  obtain⟨n,i,g,h,t,j⟩:=dxj q w d a
  obtain⟨ii,gg,hh,tt,jj⟩:=u4c C L w (W+2*d) s q T J O u
  exact fQ0 C L w _ s q T J O π n i (by unfold π;omega) (by unfold π;omega) (by unfold π;omega) (by unfold π;omega) _ ii (gg.trans (by unfold π;omega)) (hh.trans (by unfold π;omega)) (tt.trans (by unfold π;omega)) (jj.trans (by unfold π;omega))
 have h2 (u:A):f u∈LinearMap.range l:=by
  obtain⟨i,g,h,t,j⟩:=u4c C L w (W+2*d) s q T J O u
  exact ejt C L w _ s q T J O _ i (h.trans (by omega)) g t j
 have h3 (b:B):F*m b∈LinearMap.range l:=by
  obtain⟨i,g,h,t,j⟩:=u4c C L w _ _ _ _ _ O b
  exact fQ0 C L w _ s q T J O F fn S (by omega) (by omega) ft (by omega)
   _ i (by rw[V];exact g) h t (by rw[cap];exact j)
 let fst:=LinearMap.fst K U (A×B)
 let snd:=(LinearMap.fst K A B).comp (LinearMap.snd K U (A×B))
 let wc:=(LinearMap.snd K A B).comp (LinearMap.snd K U (A×B))
 let o:U×A×B→ₗ[K] CP:=((LinearMap.mulLeft K π).comp (f.comp (c.comp fst))) -
    (f.comp snd+(LinearMap.mulLeft K F).comp (m.comp wc))
 let D:=o.codRestrict (LinearMap.range l) fun v =>
   Submodule.sub_mem _ (h1 (c v.1)) (Submodule.add_mem _ (h2 v.2.1) (h3 v.2.2))
 let R:=(LinearEquiv.ofInjective l mi).symm.toLinearMap.comp D
 let k:=(rows.comp fst).prod R
 let x:=(c.comp fst).prod snd
 let N:=LinearMap.prodMap y.subtype y.subtype
 have H (v:U×A×B)(e:k v=0):
   rows v.1=0 /\ π*f (c v.1)=f v.2.1+F*m v.2.2:=by
  have z:R v=0:=congrArg Prod.snd e
  have h:(LinearEquiv.ofInjective l mi).symm (D v)=0:=z
  have z':D v=0:=(LinearEquiv.ofInjective l mi).symm.injective (h.trans (map_zero _).symm)
  have zl:o v=0:=congrArg Subtype.val z'
  exact⟨congrArg Prod.fst e,sub_eq_zero.mp zl⟩
 have wb (v:U×A×B)(e:k v=0)(h:x v=0):v=0:=by
  rcases v with ⟨u,g,b⟩
  obtain⟨r,z⟩:=H _ e
  have u0:c u=0:=congrArg Prod.fst h
  have g0:g=0:=congrArg Prod.snd h
  dsimp only at z
  rw[u0,g0,map_zero,mul_zero,zero_add] at z
  have b0:b=0:=(dsi C _ _ _ _ _ _ (by omega)) (((mul_eq_zero.mp z.symm).resolve_left fn).trans (map_zero m).symm)
  exact Prod.ext (P _ r u0) (Prod.ext g0 b0)
 obtain⟨co,ci⟩:=bWS C L w (W+2*d) s q T J O F fn V S cap
 have sz:Module.finrank K (E×M)+Module.finrank K (y×y)<Module.finrank K (U×A×B):=by
  have z:=LinearMap.finrank_le_finrank_of_injective ci
  simp only[M,A,B,Module.finrank_prod,Module.finrank_pi] at z ⊢
  unfold y
  omega
 obtain⟨⟨u,g,b⟩,e,nb⟩:=uoH.co5 k x N wb sz
 obtain⟨r,z⟩:=H _ e
 dsimp only at z
 refine⟨u,r,?_,f g,m b,(u4c C L _ _ _ _ _ _ O g).2.2.1,(u4c C L _ _ _ _ _ _ O b).2.1,z⟩
 intro hb
 obtain⟨p,hp⟩:=hb
 change F*p=f (c u) at hp
 have gb:g∈y:=by
  refine⟨π*p-m b,?_⟩
  change F*(π*p-m b)=f g
  linear_combination π*hp+z
 exact nb ⟨(⟨c u,⟨p,hp⟩⟩,⟨g,gb⟩),rfl⟩
end
end ProximityPrize.SubmissionBinaryLower.dFp
namespace ProximityPrize.SubmissionBinaryLower.MX
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH Sc
open LA hiding Aux
open ug8 ukL umH urJ
open Fa uf4 LG BE sY
open KW (bGG)
open scoped Classical BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
section
variable {K:Type} [Field K] [CharP K 2]{I B:Type*} [Fintype I] [Fintype B]
open a8i
local notation (priority:=high) "X" => Polynomial.X
lemma izL{n w W WF s q T H J JB:ℕ}
  (hj:4<=J)
  (hw:1< w)(hs:1<=s)(hH:H<=T)(wo:(W+2*n)/(w-1)<=JB\/J+s<=JB)
  (x:I->K)(y:I->K[X])(hy:∀ i,(y i).natDegree<=q)
  (k c:I->ℕ)(m:B->I)(f:B->ℕ)
  (O:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (wi:F=∑ e,cC (O e)*ucS e.1)(height:mixed q F<=H)
  (wa:Irreducible F)(P:F.natDegree=1)(wl:contactDeriv F=0)
  (wc:Irreducible (adY F))
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (wg:∀ j,(F.coeff j).natDegree<=5)
  (wq:∀ i,twOrdGE (localized (x i) (y i) O) (k i))
  (N:∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) O) a b≠0)
  (R:B->ℕ)(L:B->Nu K)(db st:B->ℕ)
  (hd:∀ i,db i<=JB)(wh:∀ i,L i≠0)
  (he:∀ i,R i=3\/R i=4)
  (wp:∀ i,(localized (x (m i)) (y (m i)) O).coeff 0=(X:Nu K)^(R i)*L i)
  (wd:∀ i,aYZ (L i) (st i))(hL:∀ i,Pl (L i) 0 (db i) H)
  (wr:∀j,GU (F.coeff 1) (x (m j))=0)
  (fw:wdeg w F<=W)
  (wn:(∑ i,Fintype.card (FC (c i) s q T))+
    Fintype.card (bEY B s JB T H f st)+
    Fintype.card (SU w (W+2*n+2*n) s q T J d.natDegree (TS d))+
    2*Fintype.card (SU w (W+2*n-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   2*Fintype.card (SU w (W+2*n) s q T J d.natDegree (TS d))+
    Fintype.card (SU w (W+2*n+2*n-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (c i-k i) (s-1) q (T-H)))+
    Fintype.card (bNv B s JB T H f db st)):
  ∃ (u:afD K w (W+2*n) s q T)(v:Aux K c k s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(alI (ajt d) (source q T u)).natDegree<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) O*akf (decode (alw q (T-H)) (v i))) (c i)) /\
   (∃ G Q:ContactPoly (Polynomial K),wdeg w G<=W+2*n/\Q.natDegree<=s-1 /\
    cX^(2*n)*source q T u=G+F*Q) /\
   (∀ r:B,ato (localized (x (m r)) (y (m r)) O) ((X:Nu K)^(R r)) (L r) (f r)
    (alc (x (m r)) (y (m r)) u)):=by
 classical
 let U:=SU w (W+2*n) s q T J d.natDegree (TS d)->K
 let V:=Aux K c k s 1 q T H
 let C:=bNv B s JB T H f db st->K
 let bx:=x∘m
 let M:=y∘m
 let bf (r:B):=localized (bx r) (M r) O
 let we:(U×V)→ₗ[K](afD K w (W+2*n) s q T×V):=
  ((aon d w (W+2*n) s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let l:=(aon d w (W+2*n) s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let D:=(primary c k x y O).comp
  (we.comp (LinearMap.fst K (U×V) C))
 let o (i:B):C→ₗ[K] Vars K s JB T H (db i) (st i) (f i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let E (i:B):((U×V)×C)→ₗ[K] Eqs K s JB T H (st i) (f i):=
  (a8i.aiJ (bf i) (R i) (L i) (alc (bx i) (M i))).comp
   (l.prod ((o i).comp (LinearMap.snd K (U×V) C)))
 let A:((U×V)×C)→ₗ[K](bEY B s JB T H f st->K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (E r.1))
 let wb:=D.prod A
 have bz (uvz:(U×V)×C)(h:A uvz=0)(i:B):E i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let wm:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have wk:0< w:=by omega
 have wj:=wi ▸ height
 have hf r:ao2 (shift (bf r)) 1 5 H:=
  hYz (by omega) _ _ (hy (m r)) O F wi height wg
 have unique:∀ u,wb u=0->wm u=0->u=0:=by
  rintro⟨⟨u,v⟩,z⟩ eq eu
  have p:primary c k x y O (aon d w (W+2*n) s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:aon d w (W+2*n) s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=brp c k x y O wk hs hH hy wj wq N
   (aon d w (W+2*n) s q T J u,v) p uu
  have ez:A ((u,v),z)=0:=congrArg (fun p=>p.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=alc (w:=w) (W:=(W+2*n)) (s:=s) (q:=q) (T:=T) (bx i) (M i)
   have e:l ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change a8i.aiJ (bf i) (R i) (L i) g
    (l ((u,v),z),o i z)=0 at et
   rw[e] at et
   have h:=a8i.unique (bf i) (R i) (L i) g (0,o i z)
    hH (hd i) (wh i) (hL i) et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have ft:mixed q F<=T:=height.trans hH
 obtain⟨⟨⟨u,v⟩,z⟩,zero,notBad,delta⟩:=dFp.join dn dp w W s q T J n hw hs hj F wa.ne_zero P wl fw ft cap wb wm unique (by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,Finset.card_univ,nsmul_eq_mul]
  omega)
 let U':=aon d w (W+2*n) s q T J u
 have hp:primary c k x y O (U',v)=0:=congrArg Prod.fst zero
 have S:=bWT dn dp w (W+2*n) s q T J hw F wa wc P wl u notBad
 have wf:=(u4c dn dp w (W+2*n) s q T J hw u).2.2.2.2
 have r:=u8S dn dp w (W+2*n) s q T J hw u
 refine⟨U',v,r.symm ▸ S,r.symm ▸ wf,?_,r.symm ▸ delta,?_⟩
 .exact uyy c k x y O wk hs hH hy wj (U',v) hp
 .have eb:A ((u,v),z)=0:=congrArg (fun p=>p.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=alc (w:=w) (W:=(W+2*n)) (s:=s) (q:=q) (T:=T) (bx i) (M i)
  change a8i.aiJ (bf i) (R i) (L i) g (U',o i z)=0 at e
  have gr:ao2 (shift (g U')) s JB T:=by
   rcases wo with h|h
   ·exact(aIp hw (bx i) (M i) (hy (m i)) U').mono le_rfl h le_rfl
   ·exact(ej8 dn dp hw (bx i) (M i) (hy (m i)) u).mono le_rfl h le_rfl
  exact hYB (bf i) (R i) (L i) g (U',o i z)
   hH (hd i) (he i) (hf i) (wp i) (wd i) (hL i) gr e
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
variable {K:Type} [Field K] [CharP K 2]{I E:Type*} [Fintype I] [DecidableEq I] [Fintype E] [Fintype E]
open a8i
lemma fOe{n w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(wr:J+s<=JB)
  (x:I↪K)(y:I->K[X])(O:E->I)
  (k m b:I->ℕ)(be er:E->ℕ)
  (hj:4<=J)
  (wl: ∀ i,b i≠0 -> ∃ r:E,O r=i/\be r=b i)
  (S:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (A:F=∑ e,cC (S e)*ucS e.1)(height:mixed q F<=H)
  (wj:Irreducible F)(c:F.natDegree=1)(wt:contactDeriv F=0)
  (t:wdeg w F<=WF)(ws:w-1<=WF)
  (wo:(F.coeff 1).natDegree=4)
  (wm: ∀ i,twOrdGE (localized (x i) (y i) S) (k i))
  (wf: ∀ j,(F.coeff j).natDegree<=5)
  (wa:Irreducible (adY F))
  (l: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) S) a b≠0)
  (hy: ∀ i,(y i).natDegree<=q)
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (fw:wdeg w F<=W)
  (L:E->Nu K)(db st:E->ℕ)(wb:∀ i,aYZ (L i) (st i))
  (hd: ∀ i,db i<=JB)(wh: ∀ i,L i≠0)
  (he:∀ i,er i=3\/er i=4)(hL: ∀ i,Pl (L i) 0 (db i) H)
  (g: ∀ r,(localized (x (O r)) (y (O r)) S).coeff 0=
   (X:Nu K)^(er r)*L r)
  (we: ∀j,GU (F.coeff 1) (x (O j))=0)
  (B:(∑ i,Fintype.card (FC (m i) s q T))+
    Fintype.card (bEY E s JB T H be st)+
    Fintype.card (SU w (W+2*n+2*n) s q T J d.natDegree (TS d))+
    2*Fintype.card (SU w (W+2*n-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   2*Fintype.card (SU w (W+2*n) s q T J d.natDegree (TS d))+
    Fintype.card (SU w (W+2*n+2*n-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H)))+
    Fintype.card (bNv E s JB T H be db st)):
  ∃ (Q':BiPoly (Polynomial K))(afx:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   afx.card<=0 /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q' w<=W+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s<=
    Da Q' (x i) (y i)) /\
   ∀ z∉afx,∀ (P:K[X])(o:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈o↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈o then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain⟨u,v,proper,capG,primary,⟨Y',Z',wg,qs,eq⟩,exTests⟩:=izL hj hw hs hH (Or.inr wr) x y hy k m O be
  S F A height wj c wt wa d dn dp cap wf wm l er L db st hd wh he g wb hL we fw B
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have V:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  LG.bWU (R:=K[X][X]) (F:=FractionRing K[X][X])
   (ajt d) F (source q T u) s J c gs cap.le capG
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have wi:0< w:=by omega
 obtain⟨Gi,Gs,Gw,Gz⟩:=unI wi u
 have wd:F.coeff 1≠0:=by rw[<-c,coeff_natDegree];exact leadingCoeff_ne_zero.mpr wj.ne_zero
 have wn (i:I):ahY Q (x i) (y i) (UL (m i) (k i) s):=by
  change ahY (resultant F G 1 s) (x i) (y i) _
  rw[A]
  have p:=u2Y wi hs (x i) (y i) S (decode (width q T) u)
   (decode (alw q (T-H)) (v i)) (A ▸ wd) (wm i) (primary i)
  simpa only[G,source,UL] using p
 have wp (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro nn hn
  by_contra ne
  have h:=DG.uv9 F G q H T s height Gz a j nn ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 have N:=dFp.i7T F G Y' Z' c hs qs eq t ws wg proper
 refine⟨Q,∅,proper,V,le_rfl,wp,N,?_,?_⟩
 .intro i
  exact(aOZ proper _ _ _).mp (wn i)
 intro z hz P o pd D U wk
 let f (i:I):=if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
 have wu (i:I):(X-C (x i))^(f i)∣evalContact (ubu G z) P:=by
  by_cases h:P.eval (x i)=(y i).eval z
  .simp only[f,ite_eq_left h]
   exact urK.al6 (x i) (y i) z P S (decode (width q T) u)
    (akf (decode (alw q (T-H)) (v i))) (m i) (primary i) (A ▸ D) h
  simp only[f,ite_eq_right h]
  by_cases d:b i=0
  .simp[d]
  obtain⟨r,hr,dE⟩:=wl i d
  have wq:be r=b (O r):=dE.trans (congrArg b hr).symm
  rw[<-hr,<-wq]
  exact u9N.cpB (x (O r)) (y (O r)) z P S (decode (width q T) u)
   (er r) (be r) (L r) (g r) (exTests r) (A ▸ D) (hr.symm ▸ h)
 have dG:=dFp.iMw F G Y' Z' eq hw.le wg z P pd D
 have wc:W<∑ i,f i:=by
  refine wk.trans_eq (Finset.sum_congr rfl ?_)
  intro i _
  simp only[f,U]
 have M:=ueP.cNe x _ f wu (dG.trans_lt wc)
 exact uxP F G 1 s c.le Gs (by omega) z P D M
end
end ProximityPrize.SubmissionBinaryLower.MX
namespace ProximityPrize.SubmissionBinaryLower.LG
open BE
open scoped Classical BigOperators
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
private lemma iL9(w tau J k r i:ℕ)(a:1< w):
  (aER w tau J (k,r,i,0):ℤ)=a4Z w tau J (k+r+2*i) k:=by
 have b:1<=w:=a.le
 unfold aER a4Z grade
 push_cast [Nat.cast_sub b]
 rw[show k+(2*i+r)=k+r+2*i by omega]
 ring
lemma fTl(n w W s q T J tau h:ℕ)(E:1< w)
  (e:w*(J+s)+tau*s<=W+2*n)(l:q*(J+s)+h*s<=T+1):
  ag4 w W s q T J tau h 1<=2*((2*(a1X w (W+2*n) s q T J tau h:ℤ)-(a1X w (W+2*n+2*n) s q T J tau h:ℤ))) /\
  2*((2*(a1X w (W+2*n) s q T J tau h:ℤ)-(a1X w (W+2*n+2*n) s q T J tau h:ℤ)))<=ag4 w W s q T J tau h 2:=by
 classical
 unfold ag4 a1X
 simp only[Nat.cast_sum,Nat.cast_mul,Finset.mul_sum,<-Finset.sum_sub_distrib]
 have m (k r i:ℕ):
   (if k+r<=s/\2*i+r<=J then
    ((W:ℤ)+1-a4Z w tau J (k+r+2*i) k)*bha q T J h (k+r+2*i)
    else 0) <=
    2*((2*((aSV w (W+2*n) s J tau k r i:ℤ)*aLt q T J h (k+(2*i+r)))-((aSV w (W+2*n+2*n) s J tau k r i:ℤ)*aLt q T J h (k+(2*i+r))))) /\
   2*((2*((aSV w (W+2*n) s J tau k r i:ℤ)*aLt q T J h (k+(2*i+r)))-((aSV w (W+2*n+2*n) s J tau k r i:ℤ)*aLt q T J h (k+(2*i+r))))) <=
    (if k+r<=s/\2*i+r<=J then
    ((W:ℤ)+2-a4Z w tau J (k+r+2*i) k)*bha q T J h (k+r+2*i)
    else 0):=by
  by_cases c:k+r<=s/\2*i+r<=J
  .let d:=k+r+2*i
   have f:k+(2*i+r)=d:=by dsimp[d];omega
   have A:d<=J+s:=by dsimp[d];omega
   have B:jS J d<=s:=by unfold jS;omega
   have t:k*(w-1)+r*w+2*i*w<=w*d:=by
    have D:=Nat.mul_le_mul_left k (Nat.sub_le w 1)
    dsimp[d]
    rw[mul_add,mul_add,mul_comm w k,mul_comm w r,mul_comm w (2*i)]
    exact Nat.add_le_add_right (Nat.add_le_add_right D _) _
   have p:aER w tau J (k,r,i,0)<=W+2*n:=by
    unfold aER grade
    rw[f]
    simp only[mul_zero,add_zero]
    exact(Nat.add_le_add t le_rfl).trans
     ((Nat.add_le_add (Nat.mul_le_mul_left w A) (Nat.mul_le_mul_left tau B)).trans e)
   have L:q*d+h*jS J d<=T+1:=
    (Nat.add_le_add (Nat.mul_le_mul_left q A) (Nat.mul_le_mul_left h B)).trans l
   have G:q*d<=T+1:=by omega
   have H:h*jS J d<=T+1-q*d:=by omega
   have j:(aLt q T J h d:ℤ)=bha q T J h d:=by
    unfold aLt bha
    push_cast [Nat.cast_sub G,Nat.cast_sub H]<;>rfl
   have g:0<=bha q T J h d:=by rw[<-j];exact Int.ofNat_zero_le _
   have y:k+r<=s/\2*i+r<=J/\aER w tau J (k,r,i,0)<=W+2*n:=
    ⟨c.1,c.2,p⟩
   have x:k+r<=s/\2*i+r<=J/\aER w tau J (k,r,i,0)<=W+2*n+2*n:=
    ⟨c.1,c.2,by omega⟩
   simp only[ite_eq_left c,aSV,ite_eq_left y,ite_eq_left x,f,j,<-mul_assoc,<-sub_mul]
   have o:=iL9 w tau J k r i E
   let u:=aER w tau J (k,r,i,0)
   change (u:ℤ)=a4Z w tau J d k at o
   change u<=W+2*n at p
   have a:((W:ℤ)+1-a4Z w tau J d k)<=
     2*(2*((W+2*n-u)/2+1:ℕ)-((W+2*n+2*n-u)/2+1:ℕ):ℤ):=by omega
   have b:2*(2*((W+2*n-u)/2+1:ℕ)-((W+2*n+2*n-u)/2+1:ℕ):ℤ)<=
     ((W:ℤ)+2-a4Z w tau J d k):=by omega
   exact⟨mul_le_mul_of_nonneg_right a g,mul_le_mul_of_nonneg_right b g⟩
  .have z (v:ℕ): ¬(k+r<=s/\2*i+r<=J/\aER w tau J (k,r,i,0)<=v):=
    fun C=>c ⟨C.1,C.2.1⟩
   simp[c,aSV,z]
 constructor<;>
  apply Finset.sum_le_sum<;>intro k _<;>
  apply Finset.sum_le_sum<;>intro r _<;>
  apply Finset.sum_le_sum<;>intro i _
 .exact(m k r i).1
 .exact(m k r i).2
end ProximityPrize.SubmissionBinaryLower.LG
namespace ProximityPrize.SubmissionBinaryLower.sN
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
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma fS9:A=1476421:=rfl
private lemma iGd:0 < 1476421:=by decide+kernel
private lemma nuv:(wY-1:ℕ)=1048574:=by decide+kernel
private lemma dzP:1 < wY:=by decide+kernel
def qZ.bGu(c:qZ)(q:ℕ)(t n₀ n₁ n₃ E tau:ℤ):Prop:=
 0 < c.KX q (5*q) 0 t n₀ n₁ n₃ E tau /\
 0 < c.KX q (42*q) 0 t n₀ n₁ n₃ E tau /\
 0 < c.KX q (42*q) (37*q) t n₀ n₁ n₃ E tau
def qZ.gaB(c:qZ)(a:ℤ)(q:ℕ)(t n₀ n₁ n₃ E tau:ℤ):Prop:=
 0 < c.KX q (5*q) 0 t n₀ n₁ n₃ E tau+a /\
 0 < c.KX q (42*q) 0 t n₀ n₁ n₃ E tau+a /\
 0 < c.KX q (42*q) (37*q) t n₀ n₁ n₃ E tau+a
lemma iYj(c:qZ)(d:ℤ)(q H h:ℕ)(n:q=1\/q=2)
  (m:5*q<=H)(l:H<=42*q)(j:h+5*q<=H)
  (t n₀ n₁ n₃ E tau:ℤ)(f:c.gaB d q t n₀ n₁ n₃ E tau):
  0 < (c.KX q H h t n₀ n₁ n₃ E tau+d):=by
 obtain⟨p0,p1,p2⟩ := f
 have o:37*(q:ℤ)*(c.KX q H h t n₀ n₁ n₃ E tau+d) =
   (42*(q:ℤ)-H)*(c.KX q (5*q) 0 t n₀ n₁ n₃ E tau+d) +
   ((H:ℤ)-5*q-h)*(c.KX q (42*q) 0 t n₀ n₁ n₃ E tau+d) +
   (h:ℤ)*(c.KX q (42*q) (37*q) t n₀ n₁ n₃ E tau+d):=by
  unfold qZ.KX qZ.afL qZ.afK qZ.bca qZ.UC;push_cast;ring
 have p:0 < q:=by rcases n with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have k:0<=(h:ℤ):=by omega
 by_contra! g
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) g
 rcases(show 0 < 42*(q:ℤ)-H\/0 < (H:ℤ)-5*q-h\/0 < (h:ℤ) by omega) with e | e | e
 . have:=mul_pos e p0;have:=mul_nonneg b p1.le;have:=mul_nonneg k p2.le;omega
 . have:=mul_nonneg a p0.le;have:=mul_pos e p1;have:=mul_nonneg k p2.le;omega
 . have:=mul_nonneg a p0.le;have:=mul_nonneg b p1.le;have:=mul_pos e p2;omega
private lemma i1e(c:qZ)(j:1<=c.b)(d n₀ n₁ n₃ E:ℕ)(f:n₀+n₁+n₃+d+E=2097152):
    ((2*(c.b*1476421+c.r*d+c.t*n₃+c.e*E)-1:ℕ):ℤ) =
     c.OO n₀ n₁ n₃ E:=by
  have a:1<=c.b*1476421:=Nat.mul_pos j iGd
  have g:1<=2*(c.b*1476421+c.r*d+c.t*n₃+c.e*E):=
    Nat.le_trans a (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))))
  have h:1<=2*(c.b*1476421+c.r*2097152):=
    Nat.le_trans a (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))
  unfold qZ.OO
  rw[Nat.cast_sub g,Nat.cast_sub h]
  have k:(d:ℤ)=2097152-n₀-n₁-n₃-E:=by omega
  push_cast;rw[k];ring
private lemma i1i(c:qZ){y z:I->K}{q:ℕ}(f:Model y z q)(T H:ℕ)(w: ∀ i,f.k i<=3):
    (∑ i:I,c.LU q T H (c.Ie f i) (f.k i)) =
     (count f.k 0:ℤ)*c.LU q T H c.b 0 +
     (count f.k 1:ℤ)*c.LU q T H c.b 1 +
     (tM f:ℤ)*c.LU q T H (c.b+c.e) 2 +
     ((regular f).card:ℤ)*c.LU q T H (c.b+c.r) 2 +
     (count f.k 3:ℤ)*c.LU q T H (c.b+c.t) 3:=by
  classical
  let p:=Finset.univ.filter fun i:I=>f.k i=0
  let s:=Finset.univ.filter fun i:I=>f.k i=1
  let j:=OL f
  let l:=regular f
  let u:=Finset.univ.filter fun i:I=>f.k i=3
  have n: ∀ i:I,
      c.LU q T H (c.Ie f i) (f.k i) =
      (if i∈p then c.LU q T H c.b 0 else 0) +
      (if i∈s then c.LU q T H c.b 1 else 0) +
      (if i∈j then c.LU q T H (c.b+c.e) 2 else 0) +
      (if i∈l then c.LU q T H (c.b+c.r) 2 else 0) +
      (if i∈u then c.LU q T H (c.b+c.t) 3 else 0):=by
    intro i;have A:=w i
    have g (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    have d (h:f.k i≠2):i ∉ OL f:=fun he=>h (Finset.mem_filter.mp he).2.1
    have a (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
    interval_cases hki:f.k i
    . have o:=g (by decide);have x:=d (by decide);have v:=a (by decide)
      simp[p,s,j,l,u,hki,o,x,v,qZ.Ie]
    . have o:=g (by decide);have x:=d (by decide);have v:=a (by decide)
      simp[p,s,j,l,u,hki,o,x,v,qZ.Ie]
    . have v:=a (by decide)
      by_cases m:exceptional f i
      . have o:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 m
        have he:i∈OL f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,m⟩
        simp[p,s,j,l,u,hki,o,he,v,qZ.Ie]
      . have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,m⟩
        have he:i ∉ OL f:=fun h=>m (Finset.mem_filter.mp h).2.2
        simp[p,s,j,l,u,hki,hr,he,v,qZ.Ie]
    . have o:=g (by decide);have x:=d (by decide)
      have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
      simp[p,s,j,l,u,hki,o,x,ht,qZ.Ie]
  simp only[n,Finset.sum_add_distrib, <- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  dsimp only[p,s,j,l,u]
  rw[ud4];rfl
private lemma iog(c:qZ){a d:I->K}{q:ℕ}(f:Model a d q)(i:I):
  c.Ie f i<=c.b+c.r+c.t+c.e:=by
 unfold qZ.Ie;split_ifs<;>omega
private lemma jbL(a b w h:ℕ): ∃ n:ℕ,a<=w+2*n/\b<=h+2*n:=⟨a+b,by omega⟩
lemma fOd{c:qZ}(x:ℤ)(g:Cert c){V W:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model V W q)(y:Xo f)(z: ∀ i,f.k i<=3)(hi:f.WF<=5677590)
    (d:K[X][X])(wc:IsReduced ((f.F.coeff 1).coeff 4) d)
    (U:c.gaB x q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
    let H:=mixed q f.F;let h:=TS d;let T:=c.aux1*q
    H<=T/\f.WF<=c.weight f /\ ∃ n:ℕ,
    (2*((2*(Fintype.card (SU wY ((c.weight f-f.WF)+2*n) (c.s-1) q (T-H) (c.J-4) d.natDegree h):ℤ)-(Fintype.card (SU wY ((c.weight f-f.WF)+2*n+2*n) (c.s-1) q (T-H) (c.J-4) d.natDegree h):ℤ))) +
      2*((∑ i,(Fintype.card (FC (c.Ie f i) c.s q T):ℤ)) -
           (∑ i,(Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H)):ℤ)) +
           ((regular f).card:ℤ)*((c.aPe:ℤ)*((T:ℤ)+c.s*H+1)-(if c.isTight then (c.ttB:ℤ)*q else 0)) +
           (tM f:ℤ)*(2*c.aec*((T:ℤ)+1)+c.aiZ*H))-x <
     2*((2*(Fintype.card (SU wY ((c.weight f)+2*n) c.s q T c.J d.natDegree h):ℤ)-(Fintype.card (SU wY ((c.weight f)+2*n+2*n) c.s q T c.J d.natDegree h):ℤ)))):=by
  classical
  have D:=of_decide_eq_true g.hok
  have hb:1<=c.b:=D.1
  have wj:2<=c.s:=D.2.1
  have wh:5<=c.J:=D.2.2.1
  have w:42<=c.aux1:=D.2.2.2.2.2.2.2.1
  have C:5677590<=2*(c.b*1476421)-1:=D.2.2.2.2.2.2.2.2.1
  have m:c.J+43*c.s<=c.aux1:=D.2.2.2.2.2.2.2.2.2.1
  have L:c.s+2*(c.b+c.r+c.t+c.e)+42<=c.aux1:=D.2.2.2.2.2.2.2.2.2.2.1
  let H:=mixed q f.F
  let h:=TS d
  let T:=c.aux1*q
  have height:H<=42*q:=y.height
  have hT:H<=T:=by
    have:42*q<=c.aux1*q:=Nat.mul_le_mul_right q w
    omega
  have u:h+5*q<=H:=
    (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d wc).2.2
  have wa:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) u
  obtain⟨part,h3⟩ := ugn f z
  have A:(c.weight f:ℤ)=c.OO (count f.k 0) (count f.k 1) (count f.k 3) (tM f):=by
    unfold qZ.weight;rw[fS9,h3,ud4];exact i1e c hb (regular f).card _ _ _ _ part
  have l:f.WF<=c.weight f:=by
    unfold qZ.weight;rw[fS9]
    exact Nat.le_trans hi (Nat.le_trans C (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) 1))
  obtain⟨n,roomS,roomC⟩ : ∃ n:ℕ,1048575*(c.J+c.s)+d.natDegree*c.s<=c.weight f+2*n /\
      1048575*((c.J-4)+(c.s-1))+d.natDegree*(c.s-1)<=c.weight f-f.WF+2*n:=by
    exact jbL _ _ _ _
  have wi:1<=q:=by rcases hq with rfl | rfl<;>decide
  have sr:q*(c.J+c.s)+h*c.s<=T+1:=by
    have hh:h<=42*q:=by omega
    have E:h*c.s<=42*q*c.s:=Nat.mul_le_mul_right c.s hh
    have G:q*(c.J+43*c.s)<=q*c.aux1:=Nat.mul_le_mul_left q m
    have wd:q*(c.J+c.s)+42*q*c.s=q*(c.J+43*c.s):=by ring
    have h4:q*c.aux1=T:=Nat.mul_comm q c.aux1
    omega
  have cr:q*((c.J-4)+(c.s-1))+h*(c.s-1)<=T-H+1:=by
    have E:h*(c.s-1)<=h*c.s:=Nat.mul_le_mul_left h (Nat.sub_le c.s 1)
    have G:q*((c.J-4)+(c.s-1))+5*q=q*(c.J+c.s):=by
      have:(c.J-4)+(c.s-1)+5=c.J+c.s:=by omega
      calc q*((c.J-4)+(c.s-1))+5*q=q*((c.J-4)+(c.s-1)+5):=by ring
        _=q*(c.J+c.s):=by rw[this]
    have M:h<=37*q:=by omega
    have hA:h*(c.s-1)<=37*q*(c.s-1):=Nat.mul_le_mul_right _ M
    have we:37*q*(c.s-1)+37*q=37*q*c.s:=by
      rw[<- Nat.mul_add_one,Nat.sub_add_cancel (by omega:1<=c.s)]
    have wf:37*q*c.s+5*q*c.s=42*q*c.s:=by ring
    have wg:5*q<=5*q*c.s:=Nat.le_mul_of_pos_right (5*q) (by omega)
    have hB:37*q*(c.s-1)+42*q<=42*q*c.s+5*q:=by omega
    have hC:q*(c.J+43*c.s)<=T:=by
      rw[show T=q*c.aux1 from Nat.mul_comm c.aux1 q];exact Nat.mul_le_mul_left q m
    have hD:q*(c.J+c.s)+42*q*c.s=q*(c.J+43*c.s):=by ring
    omega
  have S:ag4 1048575 (c.weight f) c.s q T c.J d.natDegree h 1 <=
      2*((2*(Fintype.card (SU wY ((c.weight f)+2*n) c.s q T c.J d.natDegree h):ℤ)-(Fintype.card (SU wY ((c.weight f)+2*n+2*n) c.s q T c.J d.natDegree h):ℤ))):=by
    rw[uf2 _ _ _ _ _ _ _ _ dzP,uf2 _ _ _ _ _ _ _ _ dzP]
    exact(fTl n 1048575 (c.weight f) c.s q T c.J d.natDegree h (by decide)
      (by simpa only[Nat.mul_comm d.natDegree] using roomS) sr).1
  have B:2*((2*(Fintype.card (SU wY ((c.weight f-f.WF)+2*n) (c.s-1) q (T-H) (c.J-4) d.natDegree h):ℤ)-(Fintype.card (SU wY ((c.weight f-f.WF)+2*n+2*n) (c.s-1) q (T-H) (c.J-4) d.natDegree h):ℤ))) <=
      ag4 1048575 (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h 2:=by
    rw[uf2 _ _ _ _ _ _ _ _ dzP,uf2 _ _ _ _ _ _ _ _ dzP]
    exact(fTl n 1048575 (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h (by decide)
      (by simpa only[Nat.mul_comm d.natDegree] using roomC) cr).2
  have se:ag4 1048575 (c.weight f) c.s q T c.J d.natDegree h 1 =
      c.afL q h (c.weight f) d.natDegree:=by
    rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by omega),g.hufc]
    dsimp only[qZ.afL,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    push_cast;ring
  have ce:ag4 1048575 (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h 2 =
      c.afK q H h (c.weight f) f.WF d.natDegree:=by
    rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by omega),g.hufa,
      Nat.cast_sub l,Nat.cast_sub hT]
    dsimp only[qZ.afK,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    push_cast;ring
  have p:=iYj c x q H h hq wa height u _ _ _ _ _ _ U
  have wb:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(tM f:ℤ):=by
    omega
  have o (i:I):c.LU q T H (c.Ie f i) (f.k i) =
      (Fintype.card (FC (c.Ie f i) c.s q T):ℤ) -
       Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H)):=by
    have hd:=iog c f i
    have r1:q*(c.s+2*c.Ie f i)<=T+1:=by
      have E:c.s+2*c.Ie f i<=c.aux1:=by omega
      have G:q*(c.s+2*c.Ie f i)<=q*c.aux1:=Nat.mul_le_mul_left q E
      rw[Nat.mul_comm q c.aux1] at G;omega
    have r2:q*((c.s-1)+2*(c.Ie f i-f.k i))<=T-H+1:=by
      have E:(c.s-1)+2*(c.Ie f i-f.k i)+42<=c.aux1:=by omega
      have G:q*((c.s-1)+2*(c.Ie f i-f.k i))+42*q<=q*c.aux1:=by
        calc q*((c.s-1)+2*(c.Ie f i-f.k i))+42*q
            = q*((c.s-1)+2*(c.Ie f i-f.k i)+42):=by ring
          _<=q*c.aux1:=Nat.mul_le_mul_left q E
      rw[Nat.mul_comm q c.aux1] at G;omega
    have a:=TB (c.Ie f i) c.s q T r1
    have b:=TB (c.Ie f i-f.k i) (c.s-1) q (T-H) r2
    unfold qZ.LU;zify [hT] at a b;linarith only[a,b]
  have N:c.LU q T H c.b 0=qZ.UC c.rkB0s c.lmB0s c.rkB0c c.lmB0c q (c.aux1*q) H:=by
    unfold qZ.LU qZ.UC;simp only[Nat.sub_zero,g.hrkB0s.1,g.hrkB0s.2,g.hrkB0c.1,g.hrkB0c.2,T];push_cast;ring
  have O:c.LU q T H c.b 1=qZ.UC c.rkB0s c.lmB0s c.rkB1c c.lmB1c q (c.aux1*q) H:=by
    unfold qZ.LU qZ.UC;simp only[g.hrkB0s.1,g.hrkB0s.2,g.hrkB1c.1,g.hrkB1c.2,T];push_cast;ring
  have Q:c.LU q T H (c.b+c.e) 2=qZ.UC c.rkE0s c.lmE0s c.rkE2c c.lmE2c q (c.aux1*q) H:=by
    unfold qZ.LU qZ.UC;simp only[g.hrkE0s.1,g.hrkE0s.2,g.hrkE2c.1,g.hrkE2c.2,T];push_cast;ring
  have R:c.LU q T H (c.b+c.r) 2=qZ.UC c.rkR0s c.lmR0s c.rkR2c c.lmR2c q (c.aux1*q) H:=by
    unfold qZ.LU qZ.UC;simp only[g.hrkR0s.1,g.hrkR0s.2,g.hrkR2c.1,g.hrkR2c.2,T];push_cast;ring
  have P:c.LU q T H (c.b+c.t) 3=qZ.UC c.rkT0s c.lmT0s c.rkT3c c.lmT3c q (c.aux1*q) H:=by
    unfold qZ.LU qZ.UC;simp only[g.hrkT0s.1,g.hrkT0s.2,g.hrkT3c.1,g.hrkT3c.2,T];push_cast;ring
  have j:ag4 1048575 (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h 2 +
      2*((∑ i,c.LU q T H (c.Ie f i) (f.k i)) +
        ((regular f).card:ℤ)*((c.aPe:ℤ)*((T:ℤ)+c.s*H+1)-(if c.isTight then (c.ttB:ℤ)*q else 0)) +
        (tM f:ℤ)*(2*c.aec*((T:ℤ)+1)+c.aiZ*H))-x <
      ag4 1048575 (c.weight f) c.s q T c.J d.natDegree h 1:=by
    rw[se,ce,i1i c f T H z,N,O,Q,R,P]
    unfold qZ.KX qZ.bca at p
    rw[<- A, <- wb] at p
    have v:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
    rw[v] at p
    dsimp only[T] at p ⊢
    push_cast at p ⊢
    linarith only[p]
  simp only[o] at j
  rw[Finset.sum_sub_distrib] at j
  refine⟨hT,l,n, ?_⟩
  exact lt_of_le_of_lt (sub_le_sub (add_le_add B le_rfl) le_rfl) (lt_of_lt_of_le j S)
end ProximityPrize.SubmissionBinaryLower.sN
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
open a8i
private lemma eyE(p q x y a b c d:ℕ)(i j k:ℤ)
 (t:(x:ℤ)-y+j*k<=i)(m:2*(2*(a:ℤ)-b)+2*((p:ℤ)-q+i)-2*j*k<2*(2*(c:ℤ)-d)):
 p+x+d+2*a<2*c+b+q+y:=by zify;linarith only[t,m]
lemma cdU{c:qZ}(p:Cert c)(w:c.isTight=false)(hr:c.r=0)(M:c.excStep=2)
    {g l:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model g l q)(m:Xo f)
    (B: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(_n3:(three f).card<=99879)
    (d:K[X][X])(y:IsReduced ((f.F.coeff 1).coeff 4) d)
    (S:Finset K)(P:K->K[X])(Az:K->Finset I)
    (x: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
    (wa: ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
    (W D a:ℕ)(v:aax)
    (paid:uhe.ail c.b c.pDeg W D q (c.pSeed1*q) (a*q) v=true)
    (o:2*((c.b:ℤ)*1476421+c.t*(count f.k 3:ℤ)+c.e*(tM f:ℤ))-1 +
      c.s*((f.WF:ℤ)-1048574)<=W)
    (G:(2*(c.e:ℤ)*(tM f:ℤ)+c.s*((f.WF:ℤ)-5242874 +
      4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ)-234963)<=(D:ℤ)+1) \/
      (2*(c.e:ℤ)*(tM f:ℤ)+c.s*86000<=(D:ℤ)+1))
    (u:c.bGu q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
    PC g l q S P Az (a*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true p.hok
  have wd:1<=c.s:=by omega
  have R:2<=c.J+c.s:=by omega
  let H:=mixed q f.F;let h:=TS d;let T:=c.aux1*q
  have O:0<=2*(((OL f).filter (bNu f)).card:ℤ)*aeP c (c.aux1*q):=by
    unfold aeP
    have V:0<=(c.e:ℤ)*(c.e-1):=by
      by_cases e:c.e=0
      ·simp[e]
      exact mul_nonneg (by omega) (by omega)
    exact mul_nonneg (by positivity) (mul_nonneg V (by positivity))
  have N:c.gaB (2*(((OL f).filter (bNu f)).card:ℤ)*aeP c (c.aux1*q)) q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree:=
    ⟨add_pos_of_pos_of_nonneg u.1 O,add_pos_of_pos_of_nonneg u.2.1 O,add_pos_of_pos_of_nonneg u.2.2 O⟩
  obtain⟨hT,hw,n,hbud⟩:=fOd _ p hq f m B hi d y N
  have wc:c.aPe=0:=by simp[qZ.aPe,MY,hr]
  simp only[wc,w,Bool.false_eq_true,↓reduceIte,Nat.cast_zero,zero_mul,sub_zero,mul_zero,add_zero,<-Nat.cast_sum] at hbud
  let e:↥(OL f)->I:=Subtype.val
  have A (i:↥(OL f)):e i∈OL f:=i.property
  have C (i:I)(h:i∈OL f):∃ j,e j=i:=⟨⟨i,h⟩,rfl⟩
  choose L db st V Ln Lb he Lf sp kO using fun i:↥(OL f)=>f8Z c f le_rfl (e i) (A i)
  have hd (i:↥(OL f)):db i<=c.J+c.s:=by
   rcases kO i with ⟨dh,_⟩|⟨dh,_⟩|⟨dh,_⟩<;>omega
  have td:=dGO c M R T H hT (OL f) (bNu f) db st kO
  rw[ud4] at td
  have U (i:I)(non:c.abZ f i≠0):∃j,e j=i/\c.e=c.abZ f i:=by
    by_cases he:i∈OL f
    .obtain⟨j,hj⟩:=C i he
     exact⟨j,hj,(ax4 c f i he).2.2.symm⟩
    .simp[qZ.abZ,he,hr] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d y).1
  have wb:wdeg wY f.F<=c.weight f:=f.fw.le.trans hw
  have hj:4<=c.J:=by omega
  obtain⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=fOe
    (n:=n) (T:=T) (H:=H) (J:=c.J) (JB:=c.J+c.s) (by decide:1<wY) wd hT le_rfl
    BinaryIRSProfile.domain (linePow g l q) e f.k (c.Ie f) (c.abZ f)
    (fun _=>c.e) V hj U f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF g l q)
    d y.1 y.2.1 cd wb
    L db st sp hd Ln he Lb Lf (fun j=>(ax4 c f (e j) (A j)).2.1) (by
      rw[f.fw,show c.weight f+2*n-f.WF=c.weight f-f.WF+2*n by omega,
        show c.weight f+2*n+2*n-f.WF=c.weight f-f.WF+2*n+2*n by omega]
      exact eyE _ _ _ _ _ _ _ _ _ _ _ td hbud)
  refine idq p hq f m B hi S P Az x wa W D a v paid o G Q E proper qcap
    (ec.trans (Nat.zero_le _)) sc ?_ ?_ capQ
  .simpa only[hr,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using wt
  .intro i
   exact(ordQ i).trans (Nat.le_add_right _ _)
