import ProximityPrize.SubmissionBinaryLower.ThinTotal69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Lift78
open Polynomial ubi ubw ucq uck uf8 ucK u3T ucz udR ucF uby ucV ujb ubo
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local instance : CommRing (K[X][X]) := AddMonoidAlgebra.commRing
local instance : CommRing (K[X][X][X]) := AddMonoidAlgebra.commRing
set_option synthInstance.maxHeartbeats 350000
local notation "CP" => ContactPoly (Polynomial K)
local notation "R0" => Polynomial (Polynomial K)
local notation (priority := high) "X" => Polynomial.X
theorem shiftBounds (q w d:ℕ) (a:R0) :
 let f:CP:=cX^(2*d)
 f≠0 ∧ contactDeriv f=0 ∧ f.natDegree=0 ∧ wdeg w f<=2*d ∧ mixed q f<=0 ∧
 (changedOrdinate (shearRatio a) f).natDegree<=0:=by
 dsimp only
 refine ⟨pow_ne_zero _ (C_ne_zero.mpr (C_ne_zero.mpr X_ne_zero)),?_,?_,?_,?_,?_⟩
 .rw[pow_mul];exact uAAN _ _ (uAck _)
 .simp[cX,←map_pow]
 .apply (ug4 _ _ _).mpr
  intro k j i nz
  have ex:(cX:CP)^(2*d)=C (C (X^(2*d))):=by simp[cX]
  rw[ex] at nz
  have hk:k=0:=by by_contra e;rw[coeff_C,if_neg e,coeff_zero,coeff_zero] at nz;exact nz rfl
  subst k
  rw[coeff_C_zero] at nz
  have hj:j=0:=by by_contra e;rw[coeff_C,if_neg e,coeff_zero] at nz;exact nz rfl
  subst j
  rw[coeff_C_zero] at nz
  have := le_natDegree_of_ne_zero nz
  rw[natDegree_X_pow] at this
  simpa using this
 .apply (ujW _ _ _).mpr
  intro k j i nz
  have ex:(cX:CP)^(2*d)=C (C (X^(2*d))):=by simp[cX]
  rw[ex] at nz ⊢
  have hk:k=0:=by by_contra e;rw[coeff_C,if_neg e,coeff_zero,coeff_zero] at nz;exact nz rfl
  subst k
  rw[coeff_C_zero] at nz ⊢
  have hj:j=0:=by by_contra e;rw[coeff_C,if_neg e,coeff_zero] at nz;exact nz rfl
  subst j
  rw[coeff_C_zero] at nz ⊢
  rw[coeff_X_pow];split <;>simp
 .simp [cX,changedOrdinate,baseChange,shift,←map_pow,Bivariate.swap_C]
theorem rangeWide {a:R0} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
 (w W s q T J:ℕ) (hw:1< w)
 (F:CP) (fn:F≠0) (inv:contactDeriv F=0)
 (fdeg:F.natDegree<=s) (fw:wdeg w F<=W) (ft:mixed q F<=T)
 (fj:(changedOrdinate (shearRatio a) F).natDegree<=J)
 (P:CP) (pi:contactDeriv P=0) (pd:P.natDegree<=s-F.natDegree)
 (pw:wdeg w P<=W-wdeg w F) (pt:mixed q P<=T-mixed q F)
 (pj:(changedOrdinate (shearRatio a) P).natDegree<=J-(changedOrdinate (shearRatio a) F).natDegree):
 F*P ∈ LinearMap.range (gradedSource a w W s q T J):=by
 by_cases pn:P=0
 .rw[pn,mul_zero];exact Submodule.zero_mem _
 apply uAzb an ab w W s q T J hw
 .rw[urS,inv,pi,mul_zero,zero_mul,zero_add]
 .rw[wdeg_mul _ fn pn];omega
 .rw[natDegree_mul fn pn];omega
 .rw[mixed_mul _ fn pn];omega
 .rw[uBbr,natDegree_mul (uArQ _ fn) (uArQ _ pn)];omega
open ucT.Weighted
theorem dropWt {w W WF s d:ℕ} (F P G Q:CP) (lin:F.natDegree=1) (hs:1<=s)
 (qs:Q.natDegree<=s-1) (eq:(cX:CP)^(2*d)*P=G+F*Q)
 (wf:wdeg w F<=WF) (hw:w-1<=WF) (wg:wdeg w G<=W+2*d)
 (proper:resultant F P 1 s≠0) :
 ubm (A:=Polynomial K) (resultant F P 1 s) w<=W+s*(WF-(w-1)):=by
 have e:resultant F G 1 s=(C (X^(2*d)):BiPoly (Polynomial K))*resultant F P 1 s:=by
  rw[←resultant_add_mul_right F G Q 1 s (by omega) lin.le,←eq]
  rw[unr,unr,cX,←C_pow,←C_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw[coeff_C_mul];ring
 have h:=uu4 F G w WF (W+2*d) 1 s wf wg (by simpa using hw)
 rw[e,uwM _ _ _ (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero)) proper] at h
 have l:=ukg (C (X^(2*d)):BiPoly (Polynomial K)) w 0 (by rw[coeff_C_zero];exact pow_ne_zero _ X_ne_zero)
 simp only [coeff_C_zero,natDegree_X_pow,mul_zero,add_zero] at l
 simp only [one_mul] at h
 omega
theorem dropEval {w W d:ℕ} (F P G Q:CP) (eq:(cX:CP)^(2*d)*P=G+F*Q)
 (hw:1<=w) (wg:wdeg w G<=W+2*d) (z:K) (p:K[X]) (pd:p.natDegree<=w)
 (onF:evalContact (ubu F z) p=0) :
 (evalContact (ubu P z) p).natDegree<=W:=by
 have e:=congrArg (fun V:CP=>evalContact (ubu V z) p) eq
 simp only [ubu,Polynomial.map_add,Polynomial.map_mul,uAEq,upN] at e
 change evalContact (ubu _ z) p*evalContact (ubu P z) p=
   evalContact (ubu G z) p+evalContact (ubu F z) p*evalContact (ubu Q z) p at e
 have he:evalContact (ubu ((cX:CP)^(2*d)) z) p=X^(2*d):=by
  simp [ubu,evalContact,cX]
 rw[he,onF,zero_mul,add_zero] at e
 have h:=uy6 w (W+2*d) hw (ubu G z) p pd (urK.uzR w _ G wg z)
 by_cases ne:evalContact (ubu P z) p=0
 .simp[ne]
 rw[←e,natDegree_mul (pow_ne_zero _ X_ne_zero) ne,natDegree_X_pow] at h
 omega
theorem join {U E:Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
 [AddCommGroup E] [Module K E] [FiniteDimensional K E]
 {a:R0} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
 (w W s q T J d:ℕ) (hw:1<w) (hs:1<=s) (hj:4<=J)
 (F:CP) (fn:F≠0) (lin:F.natDegree=1) (inv:contactDeriv F=0)
 (fw:wdeg w F<=W) (ft:mixed q F<=T)
 (cap:(changedOrdinate (shearRatio a) F).natDegree=4)
 (rows:U→ₗ[K]E)
 (out:U→ₗ[K](GradedSlots w (W+2*d) s q T J a.natDegree (seedDegree a)→K))
 (unique:∀u,rows u=0 → out u=0→u=0)
 (surplus:Module.finrank K E+
  Fintype.card (GradedSlots w (W+2*d+2*d) s q T J a.natDegree (seedDegree a))+
  2*Fintype.card (GradedSlots w (W+2*d-wdeg w F) (s-1) q (T-mixed q F) (J-4) a.natDegree (seedDegree a)) <
  Module.finrank K U+
  Fintype.card (GradedSlots w (W+2*d) s q T J a.natDegree (seedDegree a))+
  Fintype.card (GradedSlots w (W+2*d+2*d-wdeg w F) (s-1) q (T-mixed q F) (J-4) a.natDegree (seedDegree a))) :
 ∃ u:U,rows u=0 ∧ out u ∉ gradedBad a w (W+2*d) s q T J F ∧
  ∃ G Q:CP,wdeg w G<=W+2*d ∧ Q.natDegree<=s-1 ∧
   (cX:CP)^(2*d)*gradedSource a w (W+2*d) s q T J (out u)=G+F*Q:=by
 let A:=GradedSlots w (W+2*d) s q T J a.natDegree (seedDegree a)→K
 let M:=GradedSlots w (W+2*d+2*d) s q T J a.natDegree (seedDegree a)→K
 let B:=GradedSlots w (W+2*d+2*d-wdeg w F) (s-1) q (T-mixed q F) (J-4) a.natDegree (seedDegree a)→K
 let src:=gradedSource a w (W+2*d) s q T J
 let big:=gradedSource a w (W+2*d+2*d) s q T J
 let mul:=gradedSource a w (W+2*d+2*d-wdeg w F) (s-1) q (T-mixed q F) (J-4)
 let bad:=gradedBad a w (W+2*d) s q T J F
 let π:CP:=cX^(2*d)
 have mi:Function.Injective big:=uAg2 an _ _ _ _ _ _ (by omega)
 have h1 (u:A):π*src u ∈ LinearMap.range big:=by
  obtain ⟨n,i,g,h,t,j⟩:=shiftBounds q w d a
  obtain ⟨ii,gg,hh,tt,jj⟩:=u4c an ab w (W+2*d) s q T J hw u
  exact rangeWide an ab w _ s q T J hw π n i (by unfold π;omega) (by unfold π;omega) (by unfold π;omega) (by unfold π;omega) _ ii (gg.trans (by unfold π;omega)) (hh.trans (by unfold π;omega)) (tt.trans (by unfold π;omega)) (jj.trans (by unfold π;omega))
 have h2 (u:A):src u∈LinearMap.range big:=by
  obtain ⟨i,g,h,t,j⟩:=u4c an ab w (W+2*d) s q T J hw u
  exact uAzb an ab w _ s q T J hw _ i (h.trans (by omega)) g t j
 have h3 (b:B):F*mul b∈LinearMap.range big:=by
  obtain ⟨i,g,h,t,j⟩:=u4c an ab w _ _ _ _ _ hw b
  exact rangeWide an ab w _ s q T J hw F fn inv (by omega) (by omega) ft (by omega)
   _ i (by rw[lin];exact g) h t (by rw[cap];exact j)
 let fst:=LinearMap.fst K U (A×B)
 let snd:=(LinearMap.fst K A B).comp (LinearMap.snd K U (A×B))
 let thd:=(LinearMap.snd K A B).comp (LinearMap.snd K U (A×B))
 let linMap:U×A×B →ₗ[K] CP:=((LinearMap.mulLeft K π).comp (src.comp (out.comp fst))) -
    (src.comp snd + (LinearMap.mulLeft K F).comp (mul.comp thd))
 let into:=linMap.codRestrict (LinearMap.range big) fun v =>
   Submodule.sub_mem _ (h1 (out v.1)) (Submodule.add_mem _ (h2 v.2.1) (h3 v.2.2))
 let lift:=(LinearEquiv.ofInjective big mi).symm.toLinearMap.comp into
 let system:=(rows.comp fst).prod lift
 let output:=(out.comp fst).prod snd
 let badMap:=LinearMap.prodMap bad.subtype bad.subtype
 have zeros (v:U×A×B) (e:system v=0):
   rows v.1=0 ∧ π*src (out v.1)=src v.2.1+F*mul v.2.2:=by
  have z:lift v=0:=congrArg Prod.snd e
  have h:(LinearEquiv.ofInjective big mi).symm (into v)=0:=z
  have z':into v=0:=(LinearEquiv.ofInjective big mi).symm.injective (h.trans (map_zero _).symm)
  have zl:linMap v=0:=congrArg Subtype.val z'
  exact ⟨congrArg Prod.fst e,sub_eq_zero.mp zl⟩
 have inj (v:U×A×B) (e:system v=0) (h:output v=0):v=0:=by
  rcases v with ⟨u,g,b⟩
  obtain ⟨r,z⟩:=zeros _ e
  have u0:out u=0:=congrArg Prod.fst h
  have g0:g=0:=congrArg Prod.snd h
  dsimp only at z
  rw[u0,g0,map_zero,mul_zero,zero_add] at z
  have b0:b=0:=(uAg2 an _ _ _ _ _ _ (by omega)) (((mul_eq_zero.mp z.symm).resolve_left fn).trans (map_zero mul).symm)
  exact Prod.ext (unique _ r u0) (Prod.ext g0 b0)
 obtain ⟨co,ci⟩:=uAFj an ab w (W+2*d) s q T J hw F fn lin inv cap
 have sz:Module.finrank K (E×M)+Module.finrank K (bad×bad)<Module.finrank K (U×A×B):=by
  have z:=LinearMap.finrank_le_finrank_of_injective ci
  simp only [M,A,B,Module.finrank_prod,Module.finrank_pi] at z ⊢
  unfold bad
  omega
 obtain ⟨⟨u,g,b⟩,e,nb⟩:=uoH.uAAh system output badMap inj sz
 obtain ⟨r,z⟩:=zeros _ e
 dsimp only at z
 refine ⟨u,r,?_,src g,mul b,(u4c an ab _ _ _ _ _ _ hw g).2.2.1,(u4c an ab _ _ _ _ _ _ hw b).2.1,z⟩
 intro hb
 obtain ⟨p,hp⟩:=hb
 change F*p=src (out u) at hp
 have gb:g∈bad:=by
  refine ⟨π*p-mul b,?_⟩
  change F*(π*p-mul b)=src g
  linear_combination π*hp+z
 exact nb ⟨(⟨out u,⟨p,hp⟩⟩,⟨g,gb⟩),rfl⟩
end
end ProximityPrize.SubmissionBinaryLower.Lift78

namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH (BadRows)
open scoped Classical BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
section
variable {K:Type} [Field K] [CharP K 2] {I B:Type*} [Fintype I] [Fintype B]
theorem liftSource {n w W WF s q T H J JB:ℕ}
  (hj:4<=J)
  (hw:1< w) (hs:1<= s) (hH:H<= T) (hJB:(W+2*n)/(w-1)<= JB\/J+s<= JB)
  (x:I-> K) (y:I-> K[X]) (hy:∀ i,(y i).natDegree<= q)
  (orders primaryOrder:I->ℕ) (bad:B-> I) (exceptionalDepth:B->ℕ)
  (fc:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B-> Fibre K) (db:B->ℕ)
  (hd:∀ i,db i<= JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
  (fw:wdeg w F<=W)
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    Fintype.card (ud2 B s JB T H exceptionalDepth)+
    Fintype.card (GradedSlots w (W+2*n+2*n) s q T J d.natDegree (seedDegree d))+
    2*Fintype.card (GradedSlots w (W+2*n-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   2*Fintype.card (GradedSlots w (W+2*n) s q T J d.natDegree (seedDegree d))+
    Fintype.card (GradedSlots w (W+2*n+2*n-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w (W+2*n) s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) /\
   (∃ G Q:ContactPoly (Polynomial K),wdeg w G<=W+2*n ∧ Q.natDegree<=s-1 ∧
    cX^(2*n)*source q T u=G+F*Q) /\
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=GradedSlots w (W+2*n) s q T J d.natDegree (seedDegree d)-> K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ud7 B s JB T H exceptionalDepth db-> K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](Global K w (W+2*n) s q T×V) :=
  ((gradedNative d w (W+2*n) s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(gradedNative d w (W+2*n) s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let zread (i : B) : C→ₗ[K] ut0 K s JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs49 K s JB T H (exceptionalDepth i) :=
  (ug8.urh (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows : ((U×V)×C)→ₗ[K](ud2 B s JB T H exceptionalDepth-> K) :=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod BRows
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H :=
  umH.Sharp.uAHz (by omega) _ _ (hy (bad r)) fc F heq height fdeg slope (bad0 r) j
 have unique:∀ u,rows u=0 -> out u=0 -> u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary primaryOrder orders x y fc (gradedNative d w (W+2*n) s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:gradedNative d w (W+2*n) s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
   (gradedNative d w (W+2*n) s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p => p.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=localSource (w:=w) (W:=(W+2*n)) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.uAP6 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have ft:mixed q F<= T:=height.trans hH
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad,delta⟩:=Lift78.join dn dp w W s q T J n hw hs hj F hirr.ne_zero slope inv fw ft cap rows out unique (by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,Finset.card_univ,nsmul_eq_mul]
  omega)
 let U':=gradedNative d w (W+2*n) s q T J u
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=uAFk dn dp w (W+2*n) s q T J hw F hirr hirrK slope inv u notBad
 have cap':=(u4c dn dp w (W+2*n) s q T J hw u).2.2.2.2
 have r:=u8S dn dp w (W+2*n) s q T J hw u
 refine ⟨U',v,r.symm ▸ proper,r.symm ▸ cap',?_,r.symm ▸ delta,?_⟩
 .exact uyy primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 .have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=(W+2*n)) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.urh (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=by
   rcases hJB with h | h
   .exact (uAW9 hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
   .exact (uAlw dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
  exact ug8.uAS7 (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
end
section
open ucK uck ucz ubo ujb
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I E:Type*} [Fintype I] [DecidableEq I] [Fintype E] [Fintype E]
private theorem uCIbLift (n:ℕ) (h:n<=5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem liftInterp {n w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1<= s) (hH:H<= T) (hJB:J+s<= JB)
  (x:I↪K) (y:I-> K[X]) (ex:E-> I)
  (k m b:I->ℕ) (be er:E->ℕ)
  (hj:4<=J)
  (mark: ∀ i,b i≠0 -> ∃ r:E,ex r=i/\be r=b i)
  (fc:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F<= WF) (hwf:w-1<= WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (hirrK:Irreducible (liftCRat F))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (hy: ∀ i,(y i).natDegree<= q)
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fw:wdeg w F<=W)
  (L:E-> Fibre K) (db:E->ℕ)
  (hd: ∀ i,db i<= JB) (hLne: ∀ i,L i≠0)
  (er5: ∀ i,er i<=5) (hL: ∀ i,Bounds (L i) 0 (db i) H)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (bad0: ∀j,evalXAt (F.coeff 1) (x (ex j))=0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T))+
    Fintype.card (ud2 E s JB T H be)+
    Fintype.card (GradedSlots w (W+2*n+2*n) s q T J d.natDegree (seedDegree d))+
    2*Fintype.card (GradedSlots w (W+2*n-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   2*Fintype.card (GradedSlots w (W+2*n) s q T J d.natDegree (seedDegree d))+
    Fintype.card (GradedSlots w (W+2*n+2*n-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 E s JB T H be db)) :
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0/\Q'.natDegree<= J+4*s /\
   excluded.card<=0 /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<= T+s*H) /\
   ubm Q' w<= W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=
    lineOrd Q' (x i) (y i)) /\
   ∀ z∉excluded,∀ (P:K[X]) (fits:Finset I),P.natDegree<= w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,proper,capG,primary,⟨Y',Z',wg,qs,eq⟩,exTests⟩:=liftSource hj hw hs hH (Or.inr hJB) x y hy k m ex be
  fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i=> (X:Fibre K)^er i) L db hd hLne
  (fun i=>uCIbLift _ (er5 i)) hL bad0 fw surplus
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<= J+4*s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J slope gs cap.le capG
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Ftop:F.coeff 1≠0:=by rw[<-slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 have zcap (j a:ℕ):((Q.coeff j).coeff a).natDegree<= T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro nn hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j nn ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 have weight:=Lift78.dropWt F G Y' Z' slope hs qs eq fweight hwf wg proper
 refine ⟨Q,∅,proper,bound,le_rfl,zcap,weight,?_,?_⟩
 .intro i
  exact (ordGE_iff proper _ _ _).mp (ordR i)
 intro z hz P fits pd onF agree load
 let ords (i:I):=if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
 have pow (i:I):(X-C (x i))^(ords i)∣evalContact (ubu G z) P:=by
  by_cases h:P.eval (x i)=(y i).eval z
  .simp only[ords,ite_eq_left h]
   exact urK.fitted (x i) (y i) z P fc (decode (width q T) u)
    (multiplier (decode (localWidth q (T-H)) (v i))) (m i) (primary i) (heq ▸ onF) h
  simp only[ords,ite_eq_right h]
  by_cases d:b i=0
  .simp[d]
  obtain ⟨r,hr,dE⟩:=mark i d
  have dep:be r=b (ex r):=dE.trans (congrArg b hr).symm
  rw[<-hr,<-dep]
  exact u9N.uATK (x (ex r)) (y (ex r)) z P fc (decode (width q T) u)
   (er r) (be r) (L r) (exForm r) (exTests r) (heq ▸ onF) (hr.symm ▸ h)
 have dG:=Lift78.dropEval F G Y' Z' eq hw.le wg z P pd onF
 have load':W<∑ i,ords i:=by
  refine load.trans_eq (Finset.sum_congr rfl ?_)
  intro i _
  simp only [ords,agree]
 have vanish:=ueP.uAYC x _ ords pow (dG.trans_lt load')
 exact uxP F G 1 s slope.le Gs (by omega) z P onF vanish
end
end ProximityPrize.SubmissionBinaryLower.uda

namespace ProximityPrize.SubmissionBinaryLower.udR
open ucF
open scoped Classical BigOperators
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
private theorem charge78 (w tau J k r i:ℕ) (hw:1< w):
  (flatCharge w tau J (k,r,i,0):ℤ)=rectangleCharge w tau J (k+r+2*i) k:=by
 have w1:1<= w:=hw.le
 unfold flatCharge rectangleCharge grade
 push_cast [Nat.cast_sub w1]
 rw[show k+(2*i+r)=k+r+2*i by omega]
 ring
theorem liftRect (n w W s q T J tau h:ℕ) (hw:1< w)
  (spatialRoom:w*(J+s)+tau*s<= W+2*n) (seedRoom:q*(J+s)+h*s<= T+1):
  rectangleDimension w W s q T J tau h 1<=2*((2*(gradedCount w (W+2*n) s q T J tau h:ℤ)-(gradedCount w (W+2*n+2*n) s q T J tau h:ℤ))) /\
  2*((2*(gradedCount w (W+2*n) s q T J tau h:ℤ)-(gradedCount w (W+2*n+2*n) s q T J tau h:ℤ)))<=rectangleDimension w W s q T J tau h 2:=by
 classical
 unfold rectangleDimension gradedCount
 simp only[Nat.cast_sum,Nat.cast_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
 have bound (k r i:ℕ):
   (if k+r<= s/\2*i+r<= J then
    ((W:ℤ)+1-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
    else 0) <=
    2*((2*((flatWidth w (W+2*n) s J tau k r i:ℤ)*seedWidth q T J h (k+(2*i+r)))-((flatWidth w (W+2*n+2*n) s J tau k r i:ℤ)*seedWidth q T J h (k+(2*i+r))))) /\
   2*((2*((flatWidth w (W+2*n) s J tau k r i:ℤ)*seedWidth q T J h (k+(2*i+r)))-((flatWidth w (W+2*n+2*n) s J tau k r i:ℤ)*seedWidth q T J h (k+(2*i+r))))) <=
    (if k+r<= s/\2*i+r<= J then
    ((W:ℤ)+2-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
    else 0):=by
  by_cases valid:k+r<= s/\2*i+r<= J
  .let d:=k+r+2*i
   have gradeEq:k+(2*i+r)=d:=by dsimp[d];omega
   have du:d<= J+s:=by dsimp[d];omega
   have eu:cut J d<= s:=by unfold cut;omega
   have wbase:k*(w-1)+r*w+2*i*w<= w*d:=by
    have hk:=Nat.mul_le_mul_left k (Nat.sub_le w 1)
    dsimp[d]
    rw[mul_add,mul_add,mul_comm w k,mul_comm w r,mul_comm w (2*i)]
    exact Nat.add_le_add_right (Nat.add_le_add_right hk _) _
   have wlim:flatCharge w tau J (k,r,i,0)<= W+2*n:=by
    unfold flatCharge grade
    rw[gradeEq]
    simp only[mul_zero,add_zero]
    exact (Nat.add_le_add wbase le_rfl).trans
     ((Nat.add_le_add (Nat.mul_le_mul_left w du) (Nat.mul_le_mul_left tau eu)).trans spatialRoom)
   have sl:q*d+h*cut J d<= T+1:=
    (Nat.add_le_add (Nat.mul_le_mul_left q du) (Nat.mul_le_mul_left h eu)).trans seedRoom
   have s1:q*d<= T+1:=by omega
   have s2:h*cut J d<= T+1-q*d:=by omega
   have seedEq:(seedWidth q T J h d:ℤ)=rectangleSeed q T J h d:=by
    unfold seedWidth rectangleSeed
    push_cast [Nat.cast_sub s1,Nat.cast_sub s2]<;>rfl
   have seedNon:0<= rectangleSeed q T J h d:=by rw[<-seedEq];exact Int.ofNat_zero_le _
   have fOn:k+r<= s/\2*i+r<= J/\flatCharge w tau J (k,r,i,0)<= W+2*n:=
    ⟨valid.1,valid.2,wlim⟩
   have fOn':k+r<= s/\2*i+r<= J/\flatCharge w tau J (k,r,i,0)<= W+2*n+2*n:=
    ⟨valid.1,valid.2,by omega⟩
   simp only[ite_eq_left valid,flatWidth,ite_eq_left fOn,ite_eq_left fOn',gradeEq,seedEq,←mul_assoc,←sub_mul]
   have exactC:=charge78 w tau J k r i hw
   let k0:=flatCharge w tau J (k,r,i,0)
   change (k0:ℤ)=rectangleCharge w tau J d k at exactC
   change k0<=W+2*n at wlim
   have a:((W:ℤ)+1-rectangleCharge w tau J d k)<=
     2*(2*((W+2*n-k0)/2+1:ℕ)-((W+2*n+2*n-k0)/2+1:ℕ):ℤ):=by omega
   have b:2*(2*((W+2*n-k0)/2+1:ℕ)-((W+2*n+2*n-k0)/2+1:ℕ):ℤ)<=
     ((W:ℤ)+2-rectangleCharge w tau J d k):=by omega
   exact ⟨mul_le_mul_of_nonneg_right a seedNon,mul_le_mul_of_nonneg_right b seedNon⟩
  .have off (v:ℕ): ¬(k+r<= s/\2*i+r<= J/\flatCharge w tau J (k,r,i,0)<= v):=
    fun h0=> valid ⟨h0.1,h0.2.1⟩
   simp[valid,flatWidth,off]
 constructor <;>
  apply Finset.sum_le_sum<;>intro k _ <;>
  apply Finset.sum_le_sum<;>intro r _ <;>
  apply Finset.sum_le_sum<;>intro i _
 .exact (bound k r i).1
 .exact (bound k r i).2
end ProximityPrize.SubmissionBinaryLower.udR
namespace ProximityPrize.SubmissionBinaryLower.UgZCore
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem hAeqLift : A = 1476660 := rfl
private theorem hAposLift : 0 < 1476660 := by decide +kernel
private theorem hwYsubLift : (wY - 1 : ℕ) = 1048574 := by decide +kernel
private theorem hwY1Lift : 1 < wY := by decide +kernel
def Cfg.passLift (c : Cfg) (q : ℕ) (t n₀ n₁ n₃ E tau : ℤ) : Prop :=
  0 < c.rawMargin q (5 * q) 0 t n₀ n₁ n₃ E tau /\
  0 < c.rawMargin q (42 * q) 0 t n₀ n₁ n₃ E tau /\
  0 < c.rawMargin q (42 * q) (37 * q) t n₀ n₁ n₃ E tau
theorem rawLift (c : Cfg) (q H h : ℕ) (hq : q = 1 \/ q = 2)
    (hlo : 5 * q <= H) (hhi : H <= 42 * q) (hseed : h + 5 * q <= H)
    (t n₀ n₁ n₃ E tau : ℤ) (pass : c.passLift q t n₀ n₁ n₃ E tau) :
    0 < c.rawMargin q H h t n₀ n₁ n₃ E tau := by
  obtain ⟨p0, p1, p2⟩ := pass
  have eq : 37 * (q : ℤ) * c.rawMargin q H h t n₀ n₁ n₃ E tau =
      (42 * (q : ℤ) - H) * c.rawMargin q (5 * q) 0 t n₀ n₁ n₃ E tau +
      ((H : ℤ) - 5 * q - h) * c.rawMargin q (42 * q) 0 t n₀ n₁ n₃ E tau +
      (h : ℤ) * c.rawMargin q (42 * q) (37 * q) t n₀ n₁ n₃ E tau := by
    unfold Cfg.rawMargin Cfg.sourcePart Cfg.cofactorPart Cfg.groupedDebtVal Cfg.pcVal; push_cast; ring
  have qp : 0 < q := by rcases hq with rfl | rfl <;> decide
  have a : 0 <= 42 * (q : ℤ) - H := by omega
  have b : 0 <= (H : ℤ) - 5 * q - h := by omega
  have hc : 0 <= (h : ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 <= 37 * (q : ℤ)) bad
  rcases (show 0 < 42 * (q : ℤ) - H \/ 0 < (H : ℤ) - 5 * q - h \/ 0 < (h : ℤ) by omega) with e | e | e
  . have := mul_pos e p0; have := mul_nonneg b p1.le; have := mul_nonneg hc p2.le; omega
  . have := mul_nonneg a p0.le; have := mul_pos e p1; have := mul_nonneg hc p2.le; omega
  . have := mul_nonneg a p0.le; have := mul_nonneg b p1.le; have := mul_pos e p2; omega
private theorem uf1Lift (c : Cfg) (hb : 1 <= c.b) (nr n₀ n₁ n₃ E : ℕ) (part : n₀ + n₁ + n₃ + nr + E = 2097152) :
    ((2 * (c.b * 1476660 + c.r * nr + c.t * n₃ + c.e * E) - 1 : ℕ) : ℤ) =
     c.affineWeight n₀ n₁ n₃ E := by
  have hbA : 1 <= c.b * 1476660 := Nat.mul_pos hb hAposLift
  have h1 : 1 <= 2 * (c.b * 1476660 + c.r * nr + c.t * n₃ + c.e * E) :=
    Nat.le_trans hbA (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))))
  have h2 : 1 <= 2 * (c.b * 1476660 + c.r * 2097152) :=
    Nat.le_trans hbA (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))
  unfold Cfg.affineWeight
  rw [Nat.cast_sub h1, Nat.cast_sub h2]
  have hp : (nr : ℤ) = 2097152 - n₀ - n₁ - n₃ - E := by omega
  push_cast; rw [hp]; ring
private theorem ugmLift (c : Cfg) {u₀ u₁ : I -> K} {q : ℕ} (f : Model u₀ u₁ q) (T H : ℕ) (kcap : ∀ i, f.k i <= 3) :
    (∑ i : I, c.localCost q T H (c.primaryDepth f i) (f.k i)) =
     (count f.k 0 : ℤ) * c.localCost q T H c.b 0 +
     (count f.k 1 : ℤ) * c.localCost q T H c.b 1 +
     (exceptionalCount f : ℤ) * c.localCost q T H (c.b + c.e) 2 +
     ((regular f).card : ℤ) * c.localCost q T H (c.b + c.r) 2 +
     (count f.k 3 : ℤ) * c.localCost q T H (c.b + c.t) 3 := by
  classical
  let s0 := Finset.univ.filter fun i : I => f.k i = 0
  let s1 := Finset.univ.filter fun i : I => f.k i = 1
  let s2e := excTwo f
  let s2r := regular f
  let s3 := Finset.univ.filter fun i : I => f.k i = 3
  have hpart : ∀ i : I,
      c.localCost q T H (c.primaryDepth f i) (f.k i) =
      (if i ∈ s0 then c.localCost q T H c.b 0 else 0) +
      (if i ∈ s1 then c.localCost q T H c.b 1 else 0) +
      (if i ∈ s2e then c.localCost q T H (c.b + c.e) 2 else 0) +
      (if i ∈ s2r then c.localCost q T H (c.b + c.r) 2 else 0) +
      (if i ∈ s3 then c.localCost q T H (c.b + c.t) 3 else 0) := by
    intro i; have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    have notexc (h : f.k i ≠ 2) : i ∉ excTwo f := fun he => h (Finset.mem_filter.mp he).2.1
    have notthree (h : f.k i ≠ 3) : i ∉ three f := fun ht => h (Finset.mem_filter.mp ht).2
    interval_cases hki : f.k i
    . have nr := notreg (by decide); have ne := notexc (by decide); have nt := notthree (by decide)
      simp [s0, s1, s2e, s2r, s3, hki, nr, ne, nt, Cfg.primaryDepth]
    . have nr := notreg (by decide); have ne := notexc (by decide); have nt := notthree (by decide)
      simp [s0, s1, s2e, s2r, s3, hki, nr, ne, nt, Cfg.primaryDepth]
    . have nt := notthree (by decide)
      by_cases hex : exceptional f i
      . have nr : i ∉ regular f := fun hr => (Finset.mem_filter.mp hr).2.2 hex
        have he : i ∈ excTwo f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki, hex⟩
        simp [s0, s1, s2e, s2r, s3, hki, nr, he, nt, Cfg.primaryDepth]
      . have hr : i ∈ regular f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki, hex⟩
        have he : i ∉ excTwo f := fun h => hex (Finset.mem_filter.mp h).2.2
        simp [s0, s1, s2e, s2r, s3, hki, hr, he, nt, Cfg.primaryDepth]
    . have nr := notreg (by decide); have ne := notexc (by decide)
      have ht : i ∈ three f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩
      simp [s0, s1, s2e, s2r, s3, hki, nr, ne, ht, Cfg.primaryDepth]
  simp only [hpart, Finset.sum_add_distrib, <- Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  dsimp only [s0, s1, s2e, s2r, s3]
  rw [ud4]; rfl
private theorem depth_leLift (c : Cfg) {u₀ u₁ : I -> K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) :
    c.primaryDepth f i <= c.b + c.r + c.t + c.e := by
  unfold Cfg.primaryDepth; split_ifs <;> omega
private theorem room78 (a b w h:ℕ): ∃ n:ℕ, a<=w+2*n ∧ b<=h+2*n:=⟨a+b,by omega⟩
theorem liftBudget {c : Cfg} (cert : Cert c) {u₀ u₁ : I -> K} {q : ℕ} (hq : q = 1 \/ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (kcap : ∀ i, f.k i <= 3) (hi : f.WF <= 5671510)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (pass : c.passLift q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    let H := mixed q f.F; let h := seedDegree d; let T := c.aux1 * q
    H <= T /\ f.WF <= c.weight f /\ ∃ n:ℕ,
    (2 * ((2*(Fintype.card (GradedSlots wY ((c.weight f - f.WF)+2*n) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) : ℤ)-(Fintype.card (GradedSlots wY ((c.weight f - f.WF)+2*n+2*n) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) : ℤ))) +
      2 * ((∑ i, (Fintype.card (Seeds (c.primaryDepth f i) c.s q T) : ℤ)) -
           (∑ i, (Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H)) : ℤ)) +
           ((regular f).card : ℤ) * ((c.regFee : ℤ) * ((T : ℤ) + c.s * H + 1) - (if c.isTight then (c.ttB : ℤ) * q else 0)) +
           (exceptionalCount f : ℤ) * (2 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H)) <
     2 * ((2*(Fintype.card (GradedSlots wY ((c.weight f)+2*n) c.s q T c.J d.natDegree h) : ℤ)-(Fintype.card (GradedSlots wY ((c.weight f)+2*n+2*n) c.s q T c.J d.natDegree h) : ℤ)))) := by
  classical
  have ok := of_decide_eq_true cert.hok
  have hb : 1 <= c.b := ok.1
  have hs2 : 2 <= c.s := ok.2.1
  have hJ5 : 5 <= c.J := ok.2.2.1
  have haux42 : 42 <= c.aux1 := ok.2.2.2.2.2.2.2.1
  have hwf_b : 5671510 <= 2 * (c.b * 1476660) - 1 := ok.2.2.2.2.2.2.2.2.1
  have hsr_ok : c.J + 43 * c.s <= c.aux1 := ok.2.2.2.2.2.2.2.2.2.1
  have hdep_ok : c.s + 2 * (c.b + c.r + c.t + c.e) + 42 <= c.aux1 := ok.2.2.2.2.2.2.2.2.2.2.1
  let H := mixed q f.F
  let h := seedDegree d
  let T := c.aux1 * q
  have height : H <= 42 * q := window.height
  have hT : H <= T := by
    have : 42 * q <= c.aux1 * q := Nat.mul_le_mul_right q haux42
    omega
  have hseed : h + 5 * q <= H :=
    (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have hlo : 5 * q <= H := Nat.le_trans (Nat.le_add_left _ _) hseed
  obtain ⟨part, h3⟩ := ugn f kcap
  have hW_eq : (c.weight f : ℤ) = c.affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) := by
    unfold Cfg.weight; rw [hAeqLift, h3, ud4]; exact uf1Lift c hb (regular f).card _ _ _ _ part
  have hWF_le : f.WF <= c.weight f := by
    unfold Cfg.weight; rw [hAeqLift]
    exact Nat.le_trans hi (Nat.le_trans hwf_b (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) 1))
  obtain ⟨n,roomS,roomC⟩ : ∃ n:ℕ,1048575*(c.J+c.s)+d.natDegree*c.s<=c.weight f+2*n ∧
      1048575*((c.J-4)+(c.s-1))+d.natDegree*(c.s-1)<=c.weight f-f.WF+2*n:=by
    exact room78 _ _ _ _
  have hq1 : 1 <= q := by rcases hq with rfl | rfl <;> decide
  have sr : q * (c.J + c.s) + h * c.s <= T + 1 := by
    have hh : h <= 42 * q := by omega
    have h1 : h * c.s <= 42 * q * c.s := Nat.mul_le_mul_right c.s hh
    have h2 : q * (c.J + 43 * c.s) <= q * c.aux1 := Nat.mul_le_mul_left q hsr_ok
    have h3' : q * (c.J + c.s) + 42 * q * c.s = q * (c.J + 43 * c.s) := by ring
    have h4 : q * c.aux1 = T := Nat.mul_comm q c.aux1
    omega
  have cr : q * ((c.J - 4) + (c.s - 1)) + h * (c.s - 1) <= T - H + 1 := by
    have h1 : h * (c.s - 1) <= h * c.s := Nat.mul_le_mul_left h (Nat.sub_le c.s 1)
    have h2 : q * ((c.J - 4) + (c.s - 1)) + 5 * q = q * (c.J + c.s) := by
      have : (c.J - 4) + (c.s - 1) + 5 = c.J + c.s := by omega
      calc q * ((c.J - 4) + (c.s - 1)) + 5 * q = q * ((c.J - 4) + (c.s - 1) + 5) := by ring
        _ = q * (c.J + c.s) := by rw [this]
    have hh37 : h <= 37 * q := by omega
    have hA : h * (c.s - 1) <= 37 * q * (c.s - 1) := Nat.mul_le_mul_right _ hh37
    have hB1 : 37 * q * (c.s - 1) + 37 * q = 37 * q * c.s := by
      rw [<- Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 <= c.s)]
    have hB2 : 37 * q * c.s + 5 * q * c.s = 42 * q * c.s := by ring
    have hB3 : 5 * q <= 5 * q * c.s := Nat.le_mul_of_pos_right (5 * q) (by omega)
    have hB : 37 * q * (c.s - 1) + 42 * q <= 42 * q * c.s + 5 * q := by omega
    have hC : q * (c.J + 43 * c.s) <= T := by
      rw [show T = q * c.aux1 from Nat.mul_comm c.aux1 q]; exact Nat.mul_le_mul_left q hsr_ok
    have hD : q * (c.J + c.s) + 42 * q * c.s = q * (c.J + 43 * c.s) := by ring
    omega
  have lowG : rectangleDimension 1048575 (c.weight f) c.s q T c.J d.natDegree h 1 <=
      2 * ((2*(Fintype.card (GradedSlots wY ((c.weight f)+2*n) c.s q T c.J d.natDegree h) : ℤ)-(Fintype.card (GradedSlots wY ((c.weight f)+2*n+2*n) c.s q T c.J d.natDegree h) : ℤ))) := by
    rw [uf2 _ _ _ _ _ _ _ _ hwY1Lift,uf2 _ _ _ _ _ _ _ _ hwY1Lift]
    exact (liftRect n 1048575 (c.weight f) c.s q T c.J d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
  have highG : 2 * ((2*(Fintype.card (GradedSlots wY ((c.weight f - f.WF)+2*n) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) : ℤ)-(Fintype.card (GradedSlots wY ((c.weight f - f.WF)+2*n+2*n) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) : ℤ))) <=
      rectangleDimension 1048575 (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h 2 := by
    rw [uf2 _ _ _ _ _ _ _ _ hwY1Lift,uf2 _ _ _ _ _ _ _ _ hwY1Lift]
    exact (liftRect n 1048575 (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
  have se : rectangleDimension 1048575 (c.weight f) c.s q T c.J d.natDegree h 1 =
      c.sourcePart q h (c.weight f) d.natDegree := by
    rw [ufm _ _ _ _ _ _ _ _ _ (by decide) (by omega), cert.hufc]
    dsimp only [Cfg.sourcePart, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have ce : rectangleDimension 1048575 (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h 2 =
      c.cofactorPart q H h (c.weight f) f.WF d.natDegree := by
    rw [ufm _ _ _ _ _ _ _ _ _ (by decide) (by omega), cert.hufa,
      Nat.cast_sub hWF_le, Nat.cast_sub hT]
    dsimp only [Cfg.cofactorPart, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have pos := rawLift c q H h hq hlo height hseed _ _ _ _ _ _ pass
  have hnr : ((regular f).card : ℤ) = 2097152 - (count f.k 0 : ℤ) - (count f.k 1 : ℤ) - (count f.k 3 : ℤ) - (exceptionalCount f : ℤ) := by
    omega
  have local_eq (i : I) : c.localCost q T H (c.primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (c.primaryDepth f i) c.s q T) : ℤ) -
       Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H)) := by
    have hd := depth_leLift c f i
    have r1 : q * (c.s + 2 * c.primaryDepth f i) <= T + 1 := by
      have h1 : c.s + 2 * c.primaryDepth f i <= c.aux1 := by omega
      have h2 : q * (c.s + 2 * c.primaryDepth f i) <= q * c.aux1 := Nat.mul_le_mul_left q h1
      rw [Nat.mul_comm q c.aux1] at h2; omega
    have r2 : q * ((c.s - 1) + 2 * (c.primaryDepth f i - f.k i)) <= T - H + 1 := by
      have h1 : (c.s - 1) + 2 * (c.primaryDepth f i - f.k i) + 42 <= c.aux1 := by omega
      have h2 : q * ((c.s - 1) + 2 * (c.primaryDepth f i - f.k i)) + 42 * q <= q * c.aux1 := by
        calc q * ((c.s - 1) + 2 * (c.primaryDepth f i - f.k i)) + 42 * q
            = q * ((c.s - 1) + 2 * (c.primaryDepth f i - f.k i) + 42) := by ring
          _ <= q * c.aux1 := Nat.mul_le_mul_left q h1
      rw [Nat.mul_comm q c.aux1] at h2; omega
    have a := udb (c.primaryDepth f i) c.s q T r1
    have b := udb (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H) r2
    unfold Cfg.localCost; zify [hT] at a b; linarith only [a, b]
  have hpc0 : c.localCost q T H c.b 0 = Cfg.pcVal c.rkB0s c.lmB0s c.rkB0c c.lmB0c q (c.aux1 * q) H := by
    unfold Cfg.localCost Cfg.pcVal; simp only [Nat.sub_zero, cert.hrkB0s.1, cert.hrkB0s.2, cert.hrkB0c.1, cert.hrkB0c.2, T]; push_cast; ring
  have hpc1 : c.localCost q T H c.b 1 = Cfg.pcVal c.rkB0s c.lmB0s c.rkB1c c.lmB1c q (c.aux1 * q) H := by
    unfold Cfg.localCost Cfg.pcVal; simp only [cert.hrkB0s.1, cert.hrkB0s.2, cert.hrkB1c.1, cert.hrkB1c.2, T]; push_cast; ring
  have hpcE : c.localCost q T H (c.b + c.e) 2 = Cfg.pcVal c.rkE0s c.lmE0s c.rkE2c c.lmE2c q (c.aux1 * q) H := by
    unfold Cfg.localCost Cfg.pcVal; simp only [cert.hrkE0s.1, cert.hrkE0s.2, cert.hrkE2c.1, cert.hrkE2c.2, T]; push_cast; ring
  have hpcR : c.localCost q T H (c.b + c.r) 2 = Cfg.pcVal c.rkR0s c.lmR0s c.rkR2c c.lmR2c q (c.aux1 * q) H := by
    unfold Cfg.localCost Cfg.pcVal; simp only [cert.hrkR0s.1, cert.hrkR0s.2, cert.hrkR2c.1, cert.hrkR2c.2, T]; push_cast; ring
  have hpc3 : c.localCost q T H (c.b + c.t) 3 = Cfg.pcVal c.rkT0s c.lmT0s c.rkT3c c.lmT3c q (c.aux1 * q) H := by
    unfold Cfg.localCost Cfg.pcVal; simp only [cert.hrkT0s.1, cert.hrkT0s.2, cert.hrkT3c.1, cert.hrkT3c.2, T]; push_cast; ring
  have budget : rectangleDimension 1048575 (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h 2 +
      2 * ((∑ i, c.localCost q T H (c.primaryDepth f i) (f.k i)) +
        ((regular f).card : ℤ) * ((c.regFee : ℤ) * ((T : ℤ) + c.s * H + 1) - (if c.isTight then (c.ttB : ℤ) * q else 0)) +
        (exceptionalCount f : ℤ) * (2 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H)) <
      rectangleDimension 1048575 (c.weight f) c.s q T c.J d.natDegree h 1 := by
    rw [se, ce, ugmLift c f T H kcap, hpc0, hpc1, hpcE, hpcR, hpc3]
    unfold Cfg.rawMargin Cfg.groupedDebtVal at pos
    rw [<- hW_eq, <- hnr] at pos
    have hwf_sub : ((f.WF : ℤ) - 5242874) + 5242874 = (f.WF : ℤ) := by ring
    rw [hwf_sub] at pos
    dsimp only [T] at pos ⊢
    push_cast at pos ⊢
    linarith only [pos]
  simp only [local_eq] at budget
  rw [Finset.sum_sub_distrib] at budget
  refine ⟨hT,hWF_le,n, ?_⟩
  exact lt_of_le_of_lt (add_le_add highG le_rfl) (lt_of_lt_of_le budget lowG)
end ProximityPrize.SubmissionBinaryLower.UgZCore

namespace ProximityPrize.SubmissionBinaryLower.UgZAFuCore
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK uck ucz udC ueF ueS ucb udR ucF uby uda ubY udo
open udH (udb feeRows)
open udj (regular three)
open ucg (count)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount)
open UgZCore UgZUtiCore
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem liftSum (p q x y a b c d:ℕ) (i:ℤ)
 (t:(x:ℤ)-y<=i) (m:2*(2*(a:ℤ)-b)+2*((p:ℤ)-q+i)<2*(2*(c:ℤ)-d)):
 p+x+d+2*a<2*c+b+q+y:=by omega
theorem ugZLift {c : Cfg} (cert : Cert c) (htight : c.isTight = false) (hr : c.r = 0) (hstep : c.excStep = 2)
    {u₀ u₁ : I -> K} {q : ℕ} (hq : q = 1 \/ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i <= 3) (hi : f.WF <= 5671510) (_n3 : (three f).card <= 96471)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K -> K[X]) (Az : K -> Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 83301)
    (W D budget : ℕ) (price : CapWitness)
    (paid : uhe.allowance c.b c.pDeg W D q (c.pSeed1 * q) (budget * q) price = true)
    (weight78 : 2 * ((c.b : ℤ) * 1476660 + c.t * (count f.k 3 : ℤ) + c.e * (exceptionalCount f : ℤ)) - 1 +
      c.s * ((f.WF : ℤ) - 1048574) <= W)
    (gap78 : (2 * (c.e : ℤ) * (exceptionalCount f : ℤ) + c.s * ((f.WF : ℤ) - 5242874 +
      4 * (count f.k 0 : ℤ) + 2 * (count f.k 1 : ℤ) - 2 * (count f.k 3 : ℤ) - 235680) <= (D : ℤ) + 1) ∨
      (2 * (c.e : ℤ) * (exceptionalCount f : ℤ) + c.s * 83300 <= (D : ℤ) + 1))
    (pass : c.passLift q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (budget * q + 2097152 * (42 * q)) := by
  classical
  have ok := of_decide_eq_true cert.hok
  have hs1 : 1 <= c.s := by omega
  have hJs2 : 2 <= c.J + c.s := by omega
  let H := mixed q f.F; let h := seedDegree d; let T := c.aux1 * q
  obtain ⟨hT,hw,n,hbud⟩:=liftBudget cert hq f window kcap hi d red pass
  have hr0:c.regFee=0:=by simp[Cfg.regFee,feeRows,hr]
  simp only[hr0,htight,Bool.false_eq_true,↓reduceIte,Nat.cast_zero,zero_mul,sub_zero,mul_zero,add_zero,←Nat.cast_sum] at hbud
  have td := (tail_debt_uti c hstep hJs2 (excTwo f).card T H hT).trans_eq (by rw [ud4])
  obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
  choose L Ln Lb Lf using fun i => exc_tail c f le_rfl (e i) (emem i)
  have mark (i:I) (non:c.missDepth f i≠0):∃j,e j=i /\ c.e=c.missDepth f i:=by
    by_cases he:i ∈ excTwo f
    .obtain ⟨j,hj⟩:=eonto i he
     exact ⟨j,hj,(exc_site c f i he).2.2.symm⟩
    .simp[Cfg.missDepth,he,hr] at non
  have cd := (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  have hfw:wdeg wY f.F<=c.weight f:=f.fw.le.trans hw
  have hj:4<=c.J:=by omega
  obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=liftInterp
    (n:=n) (T:=T) (H:=H) (J:=c.J) (JB:=c.J+c.s) (by decide:1<wY) hs1 hT le_rfl
    BinaryIRSProfile.domain (linePow u₀ u₁ q) e f.k (c.primaryDepth f) (c.missDepth f)
    (fun _ => c.e) (fun _ => 3) hj mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d red.1 red.2.1 cd hfw
    L (fun _ => 2) (fun _ => hJs2) Ln (fun _ => by decide) Lb Lf (fun j => (exc_site c f (e j) (emem j)).2.1) (by
      rw[f.fw,show c.weight f+2*n-f.WF=c.weight f-f.WF+2*n by omega,
        show c.weight f+2*n+2*n-f.WF=c.weight f-f.WF+2*n+2*n by omega]
      exact liftSum _ _ _ _ _ _ _ _ _ td hbud)
  refine finish78WithGap cert hq f window kcap hi S P Az native gap W D budget price paid weight78 gap78 Q E proper qcap
    (ec.trans (Nat.zero_le _)) sc ?_ ?_ capQ
  .simpa only [hr,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using wt
  .intro i
   exact (ordQ i).trans (Nat.le_add_right _ _)
end ProximityPrize.SubmissionBinaryLower.UgZAFuCore

namespace ProximityPrize.SubmissionBinaryLower.Swift78x8301
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem ufcAux0:affineMoments 1048575 4490 27082 4491 = ![10086786,30193112760,0,31659728115760620,106622049361852828005,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 4490 27082 27083 = ![111536162,1631723692632,0,1710984428176553420,31141848180688835034885,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
theorem ufc:affineMoments 1048575 4490 27082 31573 = ![121616212,1919803123087,15091516355,2013057286792954630,39786676902998450593735,464091565260237989630,442592676803315,33884230877205]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 4489 27078 4490 = ![10082295,30172948170,0,31638584040883665,106527112465655300055,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 4489 27078 27078 = ![111491121,1630759158988,0,1709973042462607441,31117675889448031322743,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 4489 27078 27079 = ![111495610,1630880712130,0,1710100500038406775,31121127185685525688795,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 4489 27078 31567 = ![121571170,1918788157626,15081431816,2011993019546582415,39759483102671713692461,463710273743808023746,442229048487072,33854037773424]:= udB_t ufaAux2 (by decide +kernel)
theorem ufa:affineMoments 1048575 4489 27078 31568 = ![121571171,1918788189193,15081436305,2011993052646944951,39759484147550857866373,463710422331335447850,442229190191335,33854057924545]:= udB_s ufaAux3 (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨9345,4490,0,2040,680,27082,45042,48749358359,767617320,394529797,394718377,1000000000000000000000,false,0,2,⟨true,2790,15145428138,206,65,428020,28755985209,43899316195,0,0⟩,⟨true,2790,15145428138,206,65,428020,28755985209,73421781344,0,0⟩,121616212,1919803123087,15091516355,2013057286792954630,39786676902998450593735,464091565260237989630,442592676803315,33884230877205,121571171,1918788189193,15081436305,2011993052646944951,39759484147550857866373,463710422331335447850,442229190191335,33854057924545,313060377795,2460121862524705,313004920670,2459562684349855,312931089720,2458778630865330,365354540535,3033203413611945,365129099969,3030712162693597,313060377795,2460121862524705,312857267749,2457994745180357,482401309215,4434806129530425,482036303057,4430316563296498⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.passLift
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _rm10 : _cfg.checkRM 1 5 0 (-14078932135269749535625) 47961530141208410 116503816837611710 58248366103594060 (-55242640642254354) 997530423776720 (-3976592010899445) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-14077808574061631234235) 47961525643075083 116503805911295556 58248360640768206 (-55236807506892986) 990920511810400 (-3977150024042730) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-14076925168065729736180) 47960967629931798 116503805911295556 58248360640768206 (-55238329191240986) 990413283694400 (-3976033624794310) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-28157864234858727489270) 95923060160845649 233007633379917578 116496732059544178 (-110485281144483764) 1995060845021120 (-7953184011718840) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-28155617112442490886490) 95923051164578995 233007611527285270 116496721133892470 (-110473614873761028) 1981841021088480 (-7954300038005410) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-28153850300450687890380) 95921935138292425 233007611527285270 116496721133892470 (-110476658242457028) 1980826564856480 (-7952067239508570) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (bad : ¬ (0≤(-1042480000) + 4490*t + 4080*n₃ + 1360*E ∨ 0≤(-27289801) + 1360*E ∨ 0≤293546350456680 - 1000000000*t - 2429109673*n₀ - 1214480979*n₁ + 1151811473*n₃ - 20798552*E + 82912118*tau ∨ 0≤293522951684801 - 1000000000*t - 2429109673*n₀ - 1214480979*n₁ + 1151689960*n₃ - 20660737*E + 82923760*tau ∨ 0≤293507947476867 - 1000000000*t - 2429137935*n₀ - 1214495109*n₁ + 1151735087*n₃ - 20650402*E + 82901448*tau ∨ 0≤293546350456742 - 1000000000*t - 2429109673*n₀ - 1214480979*n₁ + 1151811473*n₃ - 20798552*E + 82912118*tau ∨ 0≤293522951684834 - 1000000000*t - 2429109673*n₀ - 1214480979*n₁ + 1151689960*n₃ - 20660737*E + 82923760*tau ∨ 0≤293507947476881 - 1000000000*t - 2429137935*n₀ - 1214495109*n₁ + 1151735087*n₃ - 20650402*E + 82901448*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain ⟨_,_,r10,r11,r12,r20,r21,r22⟩:=bad
 refine ⟨?_,?_,?_⟩
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[r10,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[r20,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[r11,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[r21,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[r12,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[r22,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (bad : ¬ (0≤(-1042480000) + 4490*((f.WF:ℤ)-5242874) + 4080*(count f.k 3:ℤ) + 1360*(exceptionalCount f:ℤ) ∨ 0≤(-27289801) + 1360*(exceptionalCount f:ℤ) ∨ 0≤293546350456680 - 1000000000*((f.WF:ℤ)-5242874) - 2429109673*(count f.k 0:ℤ) - 1214480979*(count f.k 1:ℤ) + 1151811473*(count f.k 3:ℤ) - 20798552*(exceptionalCount f:ℤ) + 82912118*(d.natDegree:ℤ) ∨ 0≤293522951684801 - 1000000000*((f.WF:ℤ)-5242874) - 2429109673*(count f.k 0:ℤ) - 1214480979*(count f.k 1:ℤ) + 1151689960*(count f.k 3:ℤ) - 20660737*(exceptionalCount f:ℤ) + 82923760*(d.natDegree:ℤ) ∨ 0≤293507947476867 - 1000000000*((f.WF:ℤ)-5242874) - 2429137935*(count f.k 0:ℤ) - 1214495109*(count f.k 1:ℤ) + 1151735087*(count f.k 3:ℤ) - 20650402*(exceptionalCount f:ℤ) + 82901448*(d.natDegree:ℤ) ∨ 0≤293546350456742 - 1000000000*((f.WF:ℤ)-5242874) - 2429109673*(count f.k 0:ℤ) - 1214480979*(count f.k 1:ℤ) + 1151811473*(count f.k 3:ℤ) - 20798552*(exceptionalCount f:ℤ) + 82912118*(d.natDegree:ℤ) ∨ 0≤293522951684834 - 1000000000*((f.WF:ℤ)-5242874) - 2429109673*(count f.k 0:ℤ) - 1214480979*(count f.k 1:ℤ) + 1151689960*(count f.k 3:ℤ) - 20660737*(exceptionalCount f:ℤ) + 82923760*(d.natDegree:ℤ) ∨ 0≤293507947476881 - 1000000000*((f.WF:ℤ)-5242874) - 2429137935*(count f.k 0:ℤ) - 1214495109*(count f.k 1:ℤ) + 1151735087*(count f.k 3:ℤ) - 20650402*(exceptionalCount f:ℤ) + 82901448*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain ⟨hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZLift _cert rfl rfl rfl hq f window kcap hi n3 d red S P Az native gap 47473662399 401306800 5939999900000000000 ⟨true,1462,10812467922,281,110,427975,15043810576,(if q=1 then 25854181346 else 44187596528),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl <;> decide +kernel
 . change 2 * ((9345:ℤ)*1476660+2040*(count f.k 3:ℤ)+680*(exceptionalCount f:ℤ))-1+4490*((f.WF:ℤ)-1048574) <= (47473662399:ℤ)
   omega
 . right;change 2*(680:ℤ)*(exceptionalCount f:ℤ)+4490*83300 <= (401306800:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x8301
namespace ProximityPrize.SubmissionBinaryLower.Swift78x8302
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem ufcAux0:affineMoments 1048575 4494 27108 4495 = ![10104760,30273860960,0,31744398619201520,107002431645673523540,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 4494 27108 27109 = ![111743383,1636316567948,0,1715800401742564568,31259453141262594933983,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
theorem ufc:affineMoments 1048575 4494 27108 31603 = ![121841401,1925185521363,15131881471,2018701134316035516,39936263339332094152828,465777139467848760461,444200167339453,34005124423585]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 4493 27104 4494 = ![10100265,30253660430,0,31723216858557035,106907240813337207950,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 4493 27104 27104 = ![111698300,1635350222030,0,1714787115723688090,31235212349566344554435,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 4493 27104 27105 = ![111702793,1635472000302,0,1714914809365159212,31238673358024777845123,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 4493 27104 31597 = ![121796317,1924168653758,15121778960,2017634872529315524,39908992758294780170636,465394808268709645065,443835547503452,33974850571612]:= udB_t ufaAux2 (by decide +kernel)
theorem ufa:affineMoments 1048575 4493 27104 31598 = ![121796318,1924168685355,15121783453,2017634905661135306,39908993805160889822490,465394957129975925591,443835689468773,33974870758661]:= udB_s ufaAux3 (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨9354,4494,0,1954,764,27108,45084,48843051199,816571736,419395228,419583976,1000000000000000000000,false,0,2,⟨true,2970,16196620013,193,61,428024,30588430820,46782953681,0,0⟩,⟨true,2970,16196620013,193,61,428024,30588430820,78272833688,0,0⟩,121841401,1925185521363,15131881471,2018701134316035516,39936263339332094152828,465777139467848760461,444200167339453,34005124423585,121796318,1924168685355,15121783453,2017634905661135306,39908993805160889822490,465394957129975925591,443835689468773,33974870758661,313947679720,2469430578830385,313892114155,2468869786802725,313818145528,2468083522392460,373097425714,3120749679260697,372868755790,3118204245423057,313947679720,2469430578830385,313744185888,2467297426093017,475679455649,4349690933571117,475317735144,4345265148107436⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.passLift
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _rm10 : _cfg.checkRM 1 5 0 (-14993985168132058996141) 51078869901299877 124077672627374200 62035067376919834 (-58826766192592356) 1032537265999368 (-4234771702602707) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-14992858348138859389925) 51078865394836111 124077661680682442 62035061903906474 (-58821111374839772) 1024821068595360 (-4235331208590468) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-14991972589864466873568) 51078305888848350 124077661680682442 62035061903906474 (-58822571507850500) 1024250167049712 (-4234211822988280) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-29987970300516988788998) 102157739680803436 248155344958891866 124070134605920388 (-117653532244915730) 2065074529532544 (-8469543395107396) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-29985716660530589576566) 102157730667875904 248155323065508350 124070123659893668 (-117642222609410562) 2049642134724528 (-8470662407082918) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-29983945143981804543852) 102156611655900382 248155323065508350 124070123659893668 (-117645142875432018) 2048500331633232 (-8468423635878542) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (bad : ¬ (0≤(-830686415) + 4494*t + 3908*n₃ + 1528*E ∨ 0≤(-3145881) + 1528*E ∨ 0≤293545749878670 - 1000000000*t - 2429138954*n₀ - 1214495690*n₁ + 1151684960*n₃ - 20214567*E + 82906527*tau ∨ 0≤293523715381012 - 1000000000*t - 2429138954*n₀ - 1214495690*n₁ + 1151574354*n₃ - 20063504*E + 82917489*tau ∨ 0≤293509589423122 - 1000000000*t - 2429165562*n₀ - 1214508994*n₁ + 1151615554*n₃ - 20052547*E + 82896482*tau ∨ 0≤293545749878725 - 1000000000*t - 2429138954*n₀ - 1214495690*n₁ + 1151684960*n₃ - 20214567*E + 82906527*tau ∨ 0≤293523715381041 - 1000000000*t - 2429138954*n₀ - 1214495690*n₁ + 1151574354*n₃ - 20063504*E + 82917489*tau ∨ 0≤293509589423134 - 1000000000*t - 2429165562*n₀ - 1214508994*n₁ + 1151615554*n₃ - 20052547*E + 82896482*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain ⟨_,_,r10,r11,r12,r20,r21,r22⟩:=bad
 refine ⟨?_,?_,?_⟩
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[r10,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[r20,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[r11,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[r21,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[r12,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[r22,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (bad : ¬ (0≤(-830686415) + 4494*((f.WF:ℤ)-5242874) + 3908*(count f.k 3:ℤ) + 1528*(exceptionalCount f:ℤ) ∨ 0≤(-3145881) + 1528*(exceptionalCount f:ℤ) ∨ 0≤293545749878670 - 1000000000*((f.WF:ℤ)-5242874) - 2429138954*(count f.k 0:ℤ) - 1214495690*(count f.k 1:ℤ) + 1151684960*(count f.k 3:ℤ) - 20214567*(exceptionalCount f:ℤ) + 82906527*(d.natDegree:ℤ) ∨ 0≤293523715381012 - 1000000000*((f.WF:ℤ)-5242874) - 2429138954*(count f.k 0:ℤ) - 1214495690*(count f.k 1:ℤ) + 1151574354*(count f.k 3:ℤ) - 20063504*(exceptionalCount f:ℤ) + 82917489*(d.natDegree:ℤ) ∨ 0≤293509589423122 - 1000000000*((f.WF:ℤ)-5242874) - 2429165562*(count f.k 0:ℤ) - 1214508994*(count f.k 1:ℤ) + 1151615554*(count f.k 3:ℤ) - 20052547*(exceptionalCount f:ℤ) + 82896482*(d.natDegree:ℤ) ∨ 0≤293545749878725 - 1000000000*((f.WF:ℤ)-5242874) - 2429138954*(count f.k 0:ℤ) - 1214495690*(count f.k 1:ℤ) + 1151684960*(count f.k 3:ℤ) - 20214567*(exceptionalCount f:ℤ) + 82906527*(d.natDegree:ℤ) ∨ 0≤293523715381041 - 1000000000*((f.WF:ℤ)-5242874) - 2429138954*(count f.k 0:ℤ) - 1214495690*(count f.k 1:ℤ) + 1151574354*(count f.k 3:ℤ) - 20063504*(exceptionalCount f:ℤ) + 82917489*(d.natDegree:ℤ) ∨ 0≤293509589423134 - 1000000000*((f.WF:ℤ)-5242874) - 2429165562*(count f.k 0:ℤ) - 1214508994*(count f.k 1:ℤ) + 1151615554*(count f.k 3:ℤ) - 20052547*(exceptionalCount f:ℤ) + 82896482*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain ⟨hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZLift _cert rfl rfl rfl hq f window kcap hi n3 d red S P Az native gap 47305225894 377496080 5939999900000000000 ⟨true,1377,10660325751,284,115,427970,14152467621,(if q=1 then 24810696220 else 42546297432),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl <;> decide +kernel
 . change 2 * ((9354:ℤ)*1476660+1954*(count f.k 3:ℤ)+764*(exceptionalCount f:ℤ))-1+4494*((f.WF:ℤ)-1048574) <= (47305225894:ℤ)
   omega
 . right;change 2*(764:ℤ)*(exceptionalCount f:ℤ)+4494*83300 <= (377496080:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x8302
