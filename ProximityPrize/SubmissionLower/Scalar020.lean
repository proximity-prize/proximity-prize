import ProximityPrize.SubmissionLower.SurfaceElim
import ProximityPrize.SubmissionLower.Arc018
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4300000
set_option maxRecDepth 55000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Shadow
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E}{B:Box Coord}
 {d:Derivation ℤ E E}{s v b w l:ℕ}
theorem u71{I:Ideal (MvPolynomial (Fin 3) E)}{H:MvPolynomial (Fin 3) E}
  (hd:dim I=2)(h:Prime H)(hm:H∈I):Ideal.span {H}=I:=by
 have hi:=Ideal.isPrime_span_singleton_of_prime h
 have hdim:=natDegree_affineHilbertPolynomial_span_singleton_add_one h.ne_zero hi.ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hdim
 have he:dim (Ideal.span {H})=2:=Nat.succ.inj hdim
 have hl:=(Ideal.span_singleton_le_iff_mem I).mpr hm
 refine le_antisymm hl ?_
 intro g hg
 by_contra hn
 have hu:=sup_le hl ((Ideal.span_singleton_le_iff_mem _).mpr hg)
 have hx:=(natDegree_affineHilbertPolynomial_le_of_le hu).trans (an4 hi hn)
 change dim I≤dim (Ideal.span {H})-1 at hx
 omega
theorem remove{I:Ideal (MvPolynomial (Fin 3) E)}(hi:I.IsPrime)(hd:dim I=2)
  {H:MvPolynomial (Fin 3) E}(hn:H≠0):
  ∃L,L∣H∧L∉I∧ ∀J:Ideal (MvPolynomial (Fin 3) E),J.IsPrime→dim J=2 →
   H∈J→ L∉J→I=J:=by
 induction H using WellFounded.induction (measure totalDegree).wf with
 | h H ih=>
  by_cases hh:H∈I
  · obtain⟨f,hf,hp,g,rfl⟩:=avA hi hh hn
    have hne:=right_ne_zero_of_mul hn
    have hpos:0<f.totalDegree:=by
     by_contra! he
     have hu:f.vars= ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact mem_vars_iff_degreeOf_ne_zero.mp hi
       (Nat.eq_zero_of_le_zero ((degreeOf_le_totalDegree ..).trans he))
     have he':=vars_eq_empty_iff_eq_C.mp hu
     have hne:f.coeff 0≠0:=fun h=>hp.ne_zero (he'.trans (by rw[h,map_zero]))
     apply hp.not_isUnit
     rw[he']
     exact(isUnit_iff_ne_zero.mpr hne).map _
    have hlt:g.totalDegree<(f*g).totalDegree:=by
     rw[totalDegree_mul_of_isDomain hp.ne_zero hne];omega
    obtain⟨L,hL,hL',he⟩:=ih g hlt hne
    refine⟨L,dvd_mul_of_dvd_right hL _,hL',fun J hj hd' hfg hLJ=> ?_⟩
    rcases hj.mem_or_mem hfg with h|h
    · exact(u71 hd hp hf).symm.trans (u71 hd' hp h)
    exact he _ hj hd' h hLJ
  exact⟨H,dvd_refl _,hh,fun _ _ _ h h'=>(h' h).elim⟩
theorem charge{w:Coord→ℕ}{a b k:ℕ}(hQ:abo w a Q)(hF:abo w b F)
  (hne:(roll E 3 Q).resultant (roll E 3 F)≠0)
  {L:MvPolynomial (Fin 3) E}(hl:L∣(roll E 3 Q).resultant (roll E 3 F))
  (ht:(roll E 3 Q).natDegree*b+(roll E 3 F).natDegree*a≤k):
  abo w k (Projection.lower E L):=by
 have hc:=agx (u7T hQ) (u7T hF)
 let u:=fun i:Fin 3=>w i.castSucc
 have hu:weightedTotalDegree u ((roll E 3 Q).resultant (roll E 3 F))≤k:=
  Finset.sup_le_iff.mpr (hc.mono ht)
 have h₁:abo u k L:=Finset.sup_le_iff.mp
  ((weightedTotalDegree_le_of_dvd u hl hne).trans hu)
 refine h₁.substitute (Projection.lower E).toRingHom ?_ ?_
 · intro c
   change abo w 0 (rename Fin.castSucc (C (σ:=Fin 3) c))
   rw[rename_C];exact abo.const _
 intro i
 change abo w (w i.castSucc) (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
 rw[rename_X];exact abo.var _
theorem separate[Infinite E][CharP E 2130706433]
  (hp:P.IsPrime)(hd:dim P=2)(hm:R∈P)(hr:pderiv 3 R∉P)
  (ht:Tangent ((agF d R).differential d) P)
  (he:af0 B l s v)(hs:96≤ s)(hmax:s≤420)(hv:96≤v)
  (hq:Prime Q)(ha:3∈Q.vars)(hl:Law Q 3 b w)
  (hb:2*(b-1)≤ s)(hb':b≤210)(hw:w≤90)(hws:33*v≤20*s+19)(hwv:2*(w-3)+1≤v)
  (hF:F∉Ideal.span {Q})(hF':F.totalDegree≤7652)(hfw:abo Fin.val 3284 F)
  (hqp:Q∈P)(hfp:F∈P):
  ∃L∉P,af2 B s v L 1380 ∧
   (∃g∈P,active g 2∧ ∀x,eval x L≠0→eval x (pderiv 2 g)≠0) ∧
   ∀J:Ideal (MvPolynomial Coord E),
   J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
   Tangent ((agF d R).differential d) J →
   Q∈J→F∈J→ L∉J→J≤P:=by
 have hu:0<Q.degreeOf (Fin.last 3):=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
 have hn:=dP7 hq hu hF
 have pd:=Projection.aoV hp hd hm hr
 have pp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨L,hL,hL',hsep⟩:=remove pp pd hn
 have hq':abo Fin.val w Q:=hl.index
 have h₁:=dQm hq'
 have h₂:=dQm hfw
 change (roll E 3 Q).natDegree*3≤w at h₁
 change (roll E 3 F).natDegree*3≤3284 at h₂
 have hfull:af2 B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 1380:=by
  refine⟨?_,?_⟩
  · rw[he.first]
    apply charge (abo.acJ hl.agv) (abo.acJ hF') hn (dvd_refl _)
    have:=Nat.mul_le_mul_right b (show(roll E 3 F).natDegree≤1094 by omega)
    omega
  · rw[he.second]
    apply charge hq' hfw hn (dvd_refl _)
    have:=Nat.mul_le_mul_right w (show(roll E 3 F).natDegree≤1094 by omega)
    omega
 have hm':(roll E 3 Q).resultant (roll E 3 F)∈Projection.base P:=ab6 hqp hu hfp
 obtain⟨a,heq⟩:=hL
 rw[heq] at hm' hn
 rw[heq,map_mul] at hfull
 have ha':Projection.lower E a∈P:=(pp.mem_or_mem hm').resolve_left hL'
 have hne:Projection.lower E a≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
   (right_ne_zero_of_mul hn)
 have hne':Projection.lower E L≠0:=fun h=>hL' (show Projection.lower E L∈P by
  rw[h];exact Ideal.zero_mem _)
 have H:=hfull.first
 have K:=hfull.second
 rw[he.first] at H
 rw[he.second] at K
 have hd':=acP H
 have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤1380*v:=
  Finset.sup_le_iff.mpr K
 rw[totalDegree_mul_of_isDomain hne' hne] at hd'
 rw[weightedTotalDegree_mul _ _ _ hne' hne] at hw'
 obtain⟨g,hg,hU,hV,hj,hk⟩:=Trace.parameter hp hr ht ha' hne (Projection.apj _)
  (by omega)
 refine⟨Projection.lower E L*pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
 · rw[he.first]
   exact abo.acJ ((totalDegree_mul ..).trans (by omega))
 · rw[he.second]
   exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
 · intro x hx
   rw[map_mul] at hx
   exact right_ne_zero_of_mul hx
 intro J hj hjd hjr hjr' hjt hjq hjf hjl
 have pj:(Projection.base J).IsPrime:=Ideal.comap_isPrime _ _
 have heq':=hsep _ pj (Projection.aoV hj hjd hjr hjr') (ab6 hjq hu hjf)
  (fun h=>hjl (Ideal.mul_mem_right _ _ h))
 exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end aaa.Shadow
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Shadow
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P J:Ideal (MvPolynomial Coord E)}
  {R F G Q:MvPolynomial Coord E} {B:Box Coord}
  {d:Derivation ℤ E E} {s v b w l:ℕ}
def tSK (cut:Bool):=if cut then 40 else 1510
theorem tJZ [Infinite E] [CharP E 2130706433]
    (hp:P.IsPrime) (hd:dim P=2) (hm:R∈P) (hr:pderiv 3 R∉P)
    (ht:Tangent ((agF d R).differential d) P)
    (he:af0 B l s v) (hs:25≤ s) (hmax:s≤456) (hv:25≤v)
    (hq:Prime Q) (ha:3∈Q.vars) (hl:Law Q 3 b w)
    (hb:2*(b-1)≤ s) (hb':b≤229) (hw:w≤98) (hws:33*v≤20*s+19) (hwv:2*(w-3)+1≤v)
    (hF:F∉Ideal.span {Q}) (hF':F.totalDegree≤7652) (hfw:abo Fin.val 3284 F)
    {cut:Bool} (hcut:cut→175≤v∧400≤ s∧F.totalDegree≤253∧abo Fin.val 110 F)
    (hqp:Q∈P) (hfp:F∈P) :
    ∃ L∉P,af2 B s v L (tSK cut) ∧
      (∃ g∈P,active g 2 ∧ ∀ x,eval x L≠0→eval x (pderiv 2 g)≠0) ∧
      ∀ J:Ideal (MvPolynomial Coord E),
      J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
      Tangent ((agF d R).differential d) J →
      Q∈J→F∈J→ L∉J→J≤P:=by
  have hu:0<Q.degreeOf (Fin.last 3):=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
  have hn:=dP7 hq hu hF
  have pd:=Projection.aoV hp hd hm hr
  have pp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
  obtain ⟨L,hL,hL',hsep⟩:=remove pp pd hn
  have hq':abo Fin.val w Q:=hl.index
  have h₁:=dQm hq'
  have h₂:=dQm hfw
  change (roll E 3 Q).natDegree*3≤w at h₁
  change (roll E 3 F).natDegree*3≤3284 at h₂
  have hfull:af2 B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) (tSK cut):=by
    unfold tSK
    split
    · rename_i hz
      obtain ⟨hv₁,hs₁,hF₁,hF₂⟩:=hcut hz
      have hf₃:=dQm hF₂
      change (roll E 3 F).natDegree*3≤110 at hf₃
      refine ⟨?_,?_⟩
      · rw [he.first]
        apply charge (abo.acJ hl.agv) (abo.acJ hF₁) hn (dvd_refl _)
        have:=Nat.mul_le_mul_right b (show (roll E 3 F).natDegree≤36 by omega)
        omega
      rw [he.second]
      apply charge hq' hF₂ hn (dvd_refl _)
      have:=Nat.mul_le_mul_right w (show (roll E 3 F).natDegree≤36 by omega)
      omega
    refine ⟨?_,?_⟩
    · rw [he.first]
      apply charge (abo.acJ hl.agv) (abo.acJ hF') hn (dvd_refl _)
      have:=Nat.mul_le_mul_right b (show (roll E 3 F).natDegree≤1094 by omega)
      by_cases hs₀:s<45
      · have:(roll E 3 Q).natDegree≤5:=by omega
        omega
      omega
    · rw [he.second]
      apply charge hq' hfw hn (dvd_refl _)
      have:=Nat.mul_le_mul_right w (show (roll E 3 F).natDegree≤1094 by omega)
      omega
  have hm':(roll E 3 Q).resultant (roll E 3 F)∈Projection.base P:=ab6 hqp hu hfp
  obtain ⟨a,heq⟩:=hL
  rw [heq] at hm' hn
  rw [heq,map_mul] at hfull
  have ha':Projection.lower E a∈P:=(pp.mem_or_mem hm').resolve_left hL'
  have hne:Projection.lower E a≠0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
      (right_ne_zero_of_mul hn)
  have hne':Projection.lower E L≠0:=fun h => hL' (show Projection.lower E L∈P by
    rw [h];exact Ideal.zero_mem _)
  have H:=hfull.first
  have K:=hfull.second
  rw [he.first] at H
  rw [he.second] at K
  have hd':=acP H
  have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤(tSK cut)*v :=
    Finset.sup_le_iff.mpr K
  rw [totalDegree_mul_of_isDomain hne' hne] at hd'
  rw [weightedTotalDegree_mul _ _ _ hne' hne] at hw'
  obtain ⟨g,hg,hU,hV,hj,hk⟩:=Trace.parameter hp hr ht ha' hne (Projection.apj _)
    (by have hm:tSK cut≤1510:=by unfold tSK;split <;> omega
        have:=Nat.mul_le_mul hm hmax
        omega)
  refine ⟨Projection.lower E L*pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
  · rw [he.first]
    exact abo.acJ ((totalDegree_mul ..).trans (by omega))
  · rw [he.second]
    exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
  · intro x hx
    rw [map_mul] at hx
    exact right_ne_zero_of_mul hx
  intro J hj hjd hjr hjr' hjt hjq hjf hjl
  have pj:(Projection.base J).IsPrime:=Ideal.comap_isPrime _ _
  have heq':=hsep _ pj (Projection.aoV hj hjd hjr hjr') (ab6 hjq hu hjf)
    (fun h => hjl (Ideal.mul_mem_right _ _ h))
  exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end aaa.Shadow
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E}{B:Box Coord}
 {d:Derivation ℤ E E}{s v b w l:ℕ}
variable{A:Ideal (MvPolynomial Coord E)}{x:Coord→E}
theorem u70(j:Coord)(h:∀i,i≤2→i≠j→ offset x i∈A)
  (h₂:(afE x 1)^2≤A)(p:MvPolynomial (Fin 3) E):
  Projection.lower E p-C (eval x (Projection.lower E p))-
   C (eval x (pderiv j (Projection.lower E p)))*offset x j∈A:=by
 induction p using MvPolynomial.induction_on with
 | C c=>simp[Projection.lower]
 | add p q hp hq=>
  rw[map_add,map_add,map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm,
   add_sub_add_comm]
  exact Ideal.add_mem _ hp hq
 | mul_X p i hp=>
  rw[map_mul,show Projection.lower E (MvPolynomial.X i)=MvPolynomial.X i.castSucc by
   simp[Projection.lower]]
  generalize Projection.lower E p=r at hp ⊢
  have hle:i.castSucc≤(2:Coord):=by fin_cases i<;>decide
  generalize i.castSucc=k at hle ⊢
  have hx:offset x j*offset x k∈A:=by
   apply h₂
   rw[sq]
   exact Ideal.mul_mem_mul (apq _ _) (apq _ _)
  have h':(r-C (eval x r))*MvPolynomial.X k -
    C (eval x (pderiv j r))*C (x k)*offset x j∈A:=by
   have hh:=Ideal.add_mem _ (Ideal.mul_mem_right (MvPolynomial.X k) _ hp)
    (Ideal.mul_mem_left _ (C (eval x (pderiv j r))) hx)
   convert hh using 1
   unfold offset
   ring
  rw[map_mul,eval_X,map_mul,pderiv_mul]
  by_cases hi:k=j
  · subst k
    simpa only[pderiv_X_self,mul_one,map_add,map_mul,eval_X,
     add_mul,sub_mul] using (show
     r*MvPolynomial.X j-C (eval x r)*C (x j)-
      (C (eval x (pderiv j r))*C (x j)+C (eval x r))*offset x j∈A by
      convert h' using 1;unfold offset;ring)
  · rw[pderiv_X_of_ne hi,mul_zero,add_zero,map_mul,eval_X,map_mul]
    convert Ideal.add_mem _ h' (Ideal.mul_mem_left _ (C (eval x r)) (h k hle hi)) using 1
    unfold offset
    ring
theorem nzH(hx:x∈zeroLocus E P)
  (hR:R∈P)(hr:eval x (pderiv 3 R)≠0)
  (hf:F∈P)(ha:active F 2)(hs:eval x (pderiv 2 F)≠0)
  (hp:P≤A)(h₂:(afE x 1)^2≤A)
  (ho:∀i:Fin 2,offset x i.castSucc.castSucc∈A):afE x 1≤A:=by
 have hv:eval x F=0:=by rw[←aeval_eq_eval];exact hx F hf
 have he (i:Coord) (hi:i≤2) (hn:i≠2):offset x i∈A:=ho ⟨i.val,by omega⟩
 apply apB hx hR hr hp h₂
 intro i
 by_cases hi:i.castSucc=2
 · rw[hi]
   have hl:=u70 2 he h₂ (Projection.apF 0 F)
   rw[Projection.back ha,hv,map_zero,sub_zero] at hl
   have hh:=Ideal.sub_mem _ (hp hf) hl
   rw[sub_sub_cancel] at hh
   have hd:=Ideal.mul_mem_left _ (C ((eval x (pderiv 2 F))⁻¹)) hh
   rwa[←mul_assoc,←map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at hd
 exact he i.castSucc (by fin_cases i<;>decide) hi
def axc(x:Fin 4→E):MvPolynomial (Fin 2) E →ₐ[E] MvPolynomial (Fin 4) E:=
 aeval (fun i:Fin 2=>offset x i.castSucc.castSucc)
theorem axd(x:Fin 4→E)(i:Fin 2):
  axc x (MvPolynomial.X i)= offset x i.castSucc.castSucc:=by simp[axc]
theorem axe(_hp:P.IsPrime)(hd:dim P=1)(hx:x∈zeroLocus E P):
  ∃p:MvPolynomial (Fin 2) E,p≠0∧p.coeff 0=0∧axc x p∈P:=by
 have he:dim (P.comap (axc x))≤dim P:=
  natDegree_affineHilbertPolynomial_le_of_injective (Ideal.quotientMapₐ P (axc x) le_rfl)
   Ideal.quotientMap_injective
 have hn:¬ P.comap (axc x)≤ ⊥ := by
  intro h
  rw[bot_unique h,dim,natDegree_affineHilbertPolynomial_bot] at he
  simp[hd] at he
 have hb:∃p:MvPolynomial (Fin 2) E,p≠0∧axc x p∈P:=by
  by_contra! h
  apply hn
  intro p hm
  rw[Ideal.mem_bot]
  exact by_contra fun hn'=>h p hn' hm
 obtain⟨p,hp',hm⟩:=hb
 refine⟨p,hp',?_,hm⟩
 have hh:(aeval x).comp (axc x)=aeval (0:Fin 2→E):=by
  ext i
  simp[axc,offset]
 rw[←constantCoeff_eq,←eval_zero,←aeval_eq_eval,←hh]
 exact hx _ hm
theorem dQo[Infinite E](hp:P.IsPrime)(hd:dim P=1)
  (hx:x∈zeroLocus E P)(hH:R∈P)
  (hs:eval x (pderiv 3 R)≠0)
  (hf:F∈P)(ha:active F 2)(ht:eval x (pderiv 2 F)≠0):∃e,afW P x 1 e:=by
 obtain⟨p,hp',h0,hm⟩:=axe hp hd hx
 obtain⟨e,v,hv,hv',hl,hr⟩:=aaa.apb hp' h0 1
 let D:=afE x 1
 let z:=offset x 1*C ((v 1)⁻¹)
 have hz:z∈D:=Ideal.mul_mem_right _ _ (apq _ _)
 let w (i:Fin 2):=offset x i.castSucc.castSucc-z*C (v i)
 let L:=[w 0]
 let B:=an1 L
 have hw (i:Fin 2):w i∈B:=by
  fin_cases i
  · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  · have hh:w 1=0:=by
     change offset x 1-offset x 1*C ((v 1)⁻¹)*C (v 1)=0
     rw[mul_assoc,←map_mul,inv_mul_cancel₀ hv,map_one,mul_one,sub_self]
    change w 1∈B
    rw[hh];exact Ideal.zero_mem _
 have hd' (i:Fin 2):w i∈D:=Ideal.sub_mem _ (apq _ _)
  (Ideal.mul_mem_right _ _ hz)
 refine⟨e,L,rfl,?_,?_⟩
 · simp only[L,an1,sup_le_iff,Ideal.span_singleton_le_iff_mem]
   exact⟨hd' _,bot_le⟩
 refine aaa.apD hz ?_ (aaa.ao7 (fun i=>by
  rw[axd];exact apq _ _) hm hz (fun i=>by
  rw[axd];exact hw i) hv' hl hr)
 apply nzH hx hH hs hf ha ht (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right
 intro i
 have hu:offset x i.castSucc.castSucc∈B⊔Ideal.span {z}:=by
  exact Submodule.mem_sup.mpr ⟨_,hw i,_,
   Ideal.mul_mem_right (C (v i)) _ (Ideal.mem_span_singleton_self _),sub_add_cancel _ _⟩
 exact Ideal.mem_sup_left ((sup_le_sup (le_sup_right:B≤P⊔B) le_rfl) hu)
end aaa.Trace
end
section SurfaceRankProof
/-! The scalar coefficient bound at arbitrary dimension, assuming the
physical equations, plus the singular determinant, cut out a component. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
def Trace.Cut(k:Type)[Field k][Algebra (Polynomial k) E]
  (D:Ideal (MvPolynomial Coord E))(U:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E))
  (R:MvPolynomial Coord E)(m:ℕ):Prop:=
 ∀G:Ideal (MvPolynomial Coord E),G.IsPrime→G≤D →
  (∀S∈D,aeU k S→ S∈G)→R∈G→Tangent U G→dim G≤ m+1
theorem afV.hOO
  (g:afV φ b ι (ν Polynomial.X) (agF d R) d n r.x)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)(hd:afS k d)
  (hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(agF d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:R∈RingHom.ker φ)(hR':aeU k R)
  (hcut:Trace.Cut k (RingHom.ker φ) ((agF d R).differential d)
   ((agF d R).check d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (af9 k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(auo k E F H).toAlgebra
 have h:atz k F E H:=fun p=>aup p
 obtain⟨δ,hδ⟩:=auD F H
 let θ:=awo E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.old hd hc hι hf hp hr.aay.2.2.1
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,aeU k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 3 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (agF d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change awo E H _ _ (MvPolynomial.X 0)=_
  rw[awp]
  change awn H g.num g.den 0=_
  rw[awn,aww,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.awf h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply axt (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 apply hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
 intro p hp'
 rw[RingHom.mem_ker] at hp' ⊢
 rw[hor.coeff,hp',map_zero,mul_zero]
end aaa
end
end SurfaceRankProof
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem Trace.closed(h:Trace B₀ D T j₀ l s v₀ 79409)
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D)(hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(agF d R).Regular d (j₀ z))
  (hsp:(agF d R).Small B₀.T v₀)
  (htan:Tangent ((agF d R).differential d) D)
  (hsing:(agF d R).check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:Trace.Cut k D ((agF d R).differential d) ((agF d R).check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hl':=h.boX.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=agh D h.prime
 have hD:φ (agF d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh htan hD (by rw[agH,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠af4 φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.agI z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.agd (agq h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤79409 from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.ae6 hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:afV φ b ι (ν Polynomial.X) (agF d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase hjet rfl hreg hs h.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 1 (4*L):=by
  refine g.hOO hbase hι hd hjet.ae6 hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) hv hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.dQo h.prime h.dim_eq (h.agI z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq (by decide) he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.agd
 refine af5 hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.aeX E) (RingHom.ker φ) 1:=by
  apply Box.agk hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 linarith only[show 0<L*(w:ℚ) by positivity]
end aaa
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
theorem Trace.long[CharP E 2130706433](h:Trace B₀ D T j₀ l s v₀ 79409)
  {i:Coord}(hjet:afR f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.agK≤75359)
  (hs:96≤ s)(hv:96≤v₀)(hs':s≤438)(hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1610000)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤210)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.check d b ι u n r.x∉G):
  M.check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.aay
 have h':b.d≤r.x:=by omega
 have hfee:af2 B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hc:=aeH.aga h₁ h₂ hreg
 have hc':=hr.af7.1
 generalize hδ:(18836:ℕ)=δ at hc' hb
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega
 have hlen:4050*t<2130706433:=by unfold t;omega
 have hw:r.wt b.d≤75359*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 have hstill:af1 (M.differential d) D (4050*t) H:=
  h.agJ hfee ht' (by omega) (hjet.check hreg h₀ b hδ (by omega) hn)
   (fun z hz=>Tangent.agM (hreg z hz).acz _) hc.deriv
 refine⟨by simpa using hstill 0 (by omega),?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.u7Z hc hz hs hv (by decide) (by omega) hjet.values
 by_cases hmid:affineDegree D≤8150*affineDegree G
 · exact h.u7Y hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) hmid hs hv (by decide)
 refine dQq hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have ad3:H.totalDegree≤4050*t*8150:=by
  have hh:=hfee.first
  rw[h.boX.first] at hh
  exact(acP hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
 calc
  _≤((4050*t*8150:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ad3) (affineDegree_nonneg _)
  _=((4050*t:ℕ):ℚ)*(8150*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)
end aaa
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
def Shadow.tJH(d:Derivation ℤ E E)(G:Ideal (MvPolynomial Coord E))
  (R U V L:MvPolynomial Coord E):=
 ∀J:Ideal (MvPolynomial Coord E),J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
  Tangent ((agF d R).differential d) J→U∈J→V∈J→ L∉J→J≤G
theorem Trace.cap[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75359)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:96≤ s)(hv:96≤v₀)(hs':s≤420)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1610000)
  (ht:Tangent ((agF d R).differential d) G)
  (h₁:(agF d R).Small B₀.S s)(h₂:(agF d R).Small B₀.T v₀)
  (hreg:∀z∈T,(agF d R).Regular d (j₀ z))
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤210)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U})(hV':V∈G)
  (hRk:aeU k R)(hUk:aeU k U)(hVk:aeU k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:Shadow.tJH d G R U V L)
  (hcheck:(agF d R).check d b ι (ν Polynomial.X) n r.x∉G):
  aeR (B₀.aeX E) G T j₀ (fun _=>1) 1 (79409/(l:ℚ)):=by
 intro D hle hprime hdim
 let U₁:=agn D T j₀
 have hY:U₁⊆T:=ago
 have hj:=hjet.sub hY (le_refl 3)
 rw[←agp]
 by_contra hex
 have h:Trace B₀ D U₁ j₀ l s v₀ 79409:=
  ⟨hprime,hdim,he,hj.inj,fun z hz=>(agr.mp hz).2,by simpa using hex⟩
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (agq hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.agI y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hreg y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 obtain⟨hc,hc'⟩:=h.long hj rfl hreg' h₁ h₂ hr (by omega) hmax hs hv (by omega) hl hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hcheck
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 refine h.closed hj (hle hR) hrd hreg' h₂ hc' hc
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=hgen _ (hle hU') hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=axv hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')
end aaa
end
end
section
noncomputable section
namespace aaa.Trace
theorem costs{r:aeQ}{l:ℕ}(hc:r.c+1≤117765)(hm:r.agK≤75359)
  (hprod:79000*r.agK+(r.c+1)*1380≤6086500000):
  ((r.c+1:ℚ)/l)*(50000/l)≤6117321831/(l:ℚ)^2 ∧
  (79409/(l:ℚ))*(r.agK/l)+((r.c+1:ℚ)/l)*(1380/l)≤6117321831/(l:ℚ)^2 ∧
  6117321831/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤6117439596/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117765:=by exact_mod_cast hc
 have hv:(r.agK:ℚ)≤75359:=by exact_mod_cast hm
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 · linarith only[hh]
 · exact_mod_cast (show 79409*r.agK+(r.c+1)*1380≤6117321831 by omega)
 · linarith only[hh]
end aaa.Trace
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem Trace.trim[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75359)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:96≤ s)(hv:96≤v₀)(hs':s≤420)
  (hh:afQ B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 50000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hb':b₀≤209)(hw:w₀≤90)(hws:33*v₀≤20*s+19)(hwv:2*(w₀-3)+1≤v₀)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7652)(hVw:abo Fin.val 3284 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hLaw:Law R 3 b₀ w₁)(hw':2*(w₁-3)+1≤v₀)
  (hRk:aeU k R)(hUk:aeU k U)(hVk:aeU k V):
  Cap (load G T j₀ (fun _=>1)) 2 ((6117321831/(l:ℚ)^2)*coeff (B₀.aeX E) G 2):=by
 have hc:r.c+1≤117765:=by have:=hr.anE;omega
 have h₁:(agF d R).Small B₀.S s:=by
  rw[he.first];exact hLaw.first he.agv hb
 have h₂:(agF d R).Small B₀.T v₀:=by
  rw[he.second];exact hLaw.second hw'
 have hreg' (z:K) (hz:z∈T):(agF d R).Regular d (j₀ z):=
  (hjet.aeW z hz).agj (by rw[←aeval_eq_eval];exact hh.agI z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.avy V)
  (t:=1) (by decide) (by omega)
  (fun z hz=>afF.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.agv.trans hb'
 have ht:=hh.avv he (p:=2130706433) (by decide) (by decide)
  hLaw hb hw' hjet.aeW hreg hR hR' (by omega) hU' hU (by omega) ⟨V,hV,hVd,hVz⟩
 have hcheck:(agF d R).check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:Stable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R:=
   ⟨hh,hjet,hR,hR',hreg',h₁,h₂,ht,h'⟩
  exact hstable.closed (by decide) hι hd' hchar hr hn hn' he.index hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (af8 hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨L,hL,ad3,haux,hsep⟩:=Shadow.separate hh.prime hh.dim_eq hR hR' ht he hs hs' hv
  hU hi hu hb (by omega) hw hws hwv hV hVd hVw hU' hmem
 have hgd:affineDegree G≤1610000:=by
  refine(bpu hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:209*7652≤1610000)
 have hpd:=aoT (hdeg.trans_lt (by decide:209<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hreg' z (hy hz)
 have hyc:=Trace.cap hj he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs' hh.prime hh.dim_eq hgd
  ht h₁ h₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck
 refine af5 ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (costs (l:=l) hc hmax hr.amU).2.1 (amq hh.dim_eq.le))
 refine hh.avr.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
  (ad3.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hheavy:afQ B₀ G Y₀ j₀ s v₀ l (79409/(l:ℚ)) r.agK:=
  ⟨hh.prime,hh.dim_eq,fun z hz=>hh.agI z (hy hz),he.pos,he.horizontal,he.vertical,
   by positivity,hyc,hex⟩
 exact hcheck (hheavy.singular hr (by omega) hj hreg₁ rfl h₁ h₂)
end aaa
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem afR.reduced[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75359)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:96≤ s)(hv:96≤v₀)(hs':s≤420)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)(hws:33*v₀≤20*s+19)
  (hi:3∈U.vars)(hb':b₀≤209)(hw':w₀≤90)(hq:Prime U)
  (hU:ayJ k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧abo Fin.val 3284 V ∧
   aeU k V∧ ∀z∈T,eval (j₀ z) V=0):
  aeR (B₀.aeX E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6117439596/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hc':=hr.aay.2.2.2.1
 have hc:r.c+1≤117765:=by have:=hr.anE;omega
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 obtain⟨ad3,_,hend⟩:=Trace.costs (l:=l) hc hmax hr.amU
 intro P hP hprime hdim
 let W₀:=agn P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(50000/l)
 let M₀:=coeff (B₀.aeX E) P 2
 have hm:0≤M₀:=amq hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=ago
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(agr.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have hcur:=((hj.curve hu hi (by omega:b₀<2130706433) he hb hw hr
  (by omega) (by omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←agp]
 have hdir:6117321831/(l:ℚ)^2≤6117439596/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact af5 hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (ad3.trans hdir) hm)
 have hh₀:afQ B₀ P W₀ j₀ s v₀ l C₀ 50000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh₀.full he hj.aeW (by omega) hu hi (by omega:b₀<2130706433) hbase
 let S₀:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 R)≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 have hwt:2*(a-3)+1≤v₀:=by omega
 refine af5 ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hunk (hf.allowed he hb hwt) ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact af5 hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ad3 hm)
 have hh₁:afQ B₀ P S₀ j₀ s v₀ l C₀ 50000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
  hh₁ hq hbase hi hu hb hb' hw' hws hw hV hVd hVw (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(mem_filter.mp hz).2) hf hwt (hder.short hd' hU hu' (hu.agv.trans (by omega)))
  (hU.short hu' (hu.agv.trans (by omega))) hVk
end aaa
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
namespace Trace
def aNd(v:ℕ):=if 181≤v then 77967 else if 175≤v then 78048 else if 165≤v then 78292 else if 97≤v then 80361 else if 55≤v then 84081 else 91723
def bound(v:ℕ):=if 181≤v then 13180 else if 175≤v then 12780 else if 165≤v then 11720 else if 97≤v then 6870 else if 55≤v then 3940 else 2100
theorem uEU(v:ℕ):77250≤aNd v∧aNd v≤91723:=by
 unfold aNd
 split_ifs<;>omega
theorem uE7{v:ℕ}{a b:ℚ}(hv:25≤v)(he:b≤(bound v:ℚ)*a):
  tSF v (aNd v) a b:=by
 unfold bound at he
 unfold aNd
 split
 · rename_i h
   rw[ite_eq_left h] at he
   exact Or.inl ⟨h,by decide,by simpa using he⟩
 rename_i ha₁
 rw[ite_eq_right ha₁] at he
 right
 split
 · rename_i h
   rw[ite_eq_left h] at he
   exact Or.inl ⟨h,by decide,by simpa using he⟩
 rename_i ha₀
 rw[ite_eq_right ha₀] at he
 right
 split
 · rename_i h
   rw[ite_eq_left h] at he
   exact Or.inl ⟨h,by decide,by simpa using he⟩
 rename_i h₀
 rw[ite_eq_right h₀] at he
 right
 split
 · rename_i h
   rw[ite_eq_left h] at he
   exact Or.inl ⟨h,by decide,by simpa using he⟩
 rename_i h
 rw[ite_eq_right h] at he
 split
 · rename_i h'
   rw[ite_eq_left h'] at he
   exact Or.inr (Or.inl ⟨h',by decide,by simpa using he⟩)
 rename_i h'
 rw[ite_eq_right h'] at he
 exact Or.inr (Or.inr ⟨hv,by decide,by simpa using he⟩)
theorem uE0{v:ℕ}:
  75359*456≤(aNd v-75359)*bound v:=by
 unfold aNd bound
 split_ifs<;>decide
/-- The residual plane after fixing the degree-nine factor has slope at most 164.
The determinant charge can use this smaller degree. -/
def sbL(s v:ℕ):=if s≤172∧55≤v∧v<97 then 78649 else aNd v
theorem uE2(s v:ℕ):77250≤ sbL s v∧sbL s v≤91723:=by
 unfold sbL
 split
 · decide
 exact uEU _
theorem uE5{s v:ℕ}{a b:ℚ}(hv:25≤v)(he:b≤(bound v:ℚ)*a):
  tSF v (sbL s v) a b:=by
 unfold sbL
 split
 · rename_i h
   have hu:bound v=3940:=by unfold bound;split_ifs<;>omega
   rw[hu] at he
   exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1,by decide,by simpa using he⟩))))
 exact uE7 hv he
theorem uE3{s v:ℕ}(hs:s≤456):75359*s≤(sbL s v-75359)*bound v:=by
 unfold sbL
 split
 · have hu:bound v=3940:=by unfold bound;split_ifs<;>omega
   rw[hu];omega
 exact(Nat.mul_le_mul_left _ hs).trans uE0
end Trace
open Trace in
theorem Trace.uE1[CharP E 2130706433]{c₀:ℕ}(h:Trace B₀ D T j₀ l s v₀ c₀)
  {i:Coord}(hjet:afR f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.agK≤75359)
  (hs:v₀≤ s)(hv:25≤v₀)(hq:77250≤c₀∧c₀≤91723)
  (hs':75359*s≤(c₀-75359)*bound v₀)
  (hspan:∀a b:ℚ,b≤(bound v₀:ℚ)*a→tSF v₀ c₀ a b)(hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1982000)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤247)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.check d b ι u n r.x∉G):
  M.check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.aay
 have h':b.d≤r.x:=by omega
 have hfee:af2 B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hc:=aeH.aga h₁ h₂ hreg
 have hc':=hr.af7.1
 generalize hδ:(18836:ℕ)=δ at hc' hb
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega
 have hlen:(c₀-75359)*t<2130706433:=by
  have ht₀:t≤37236:=by unfold t;omega
  exact lt_of_le_of_lt (Nat.mul_le_mul (show c₀-75359≤17000 by omega) ht₀) (by decide)
 have hw:r.wt b.d≤75359*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 have hstill:af1 (M.differential d) D ((c₀-75359)*t) H:=
  h.agJ hfee ht' (by
   have he:75359*t+(c₀-75359)*t=t*c₀:=by
    rw[←Nat.add_mul,Nat.add_sub_of_le (show 75359≤c₀ by omega),Nat.mul_comm]
   rw[←he]
   exact Nat.add_le_add_right hw _) (hjet.check hreg h₀ b hδ (by omega) hn)
   (fun z hz=>Tangent.agM (hreg z hz).acz _) hc.deriv
 have htotal:0<(c₀-75359)*t:=Nat.mul_pos (by omega) ht'
 refine⟨by simpa using hstill 0 htotal,?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.pIE hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
 by_cases hmid:affineDegree D≤(bound v₀:ℚ)*affineDegree G
 · exact h.uE6 hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) (hspan _ _ hmid) hs
 refine dQq hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have ad3:H.totalDegree≤(c₀-75359)*t*bound v₀:=by
  have hh:=hfee.first
  rw[h.boX.first] at hh
  exact(acP hh).trans ((Nat.mul_le_mul_right s hw).trans (by
   have hbudget:=Nat.mul_le_mul_right t hs'
   rw[Nat.mul_right_comm 75359 s,Nat.mul_right_comm (c₀-75359) (bound v₀)] at hbudget
   exact hbudget))
 calc
  _≤(((c₀-75359)*t*bound v₀:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ad3) (affineDegree_nonneg _)
  _=(((c₀-75359)*t:ℕ):ℚ)*((bound v₀:ℚ)*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)
open Trace in
theorem Trace.uEZ[CharP E 2130706433](h:Trace B₀ D T j₀ l s v₀ (aNd v₀))
  {i:Coord}(hjet:afR f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.agK≤75359)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)(hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1982000)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤247)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.check d b ι u n r.x∉G):
  M.check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D  :=
 h.uE1 hjet h₀ hreg h₁ h₂ hr hn hmax hs hv (uEU v₀)
  ((Nat.mul_le_mul_left _ hs').trans uE0) (fun _ _=>uE7 hv)
  hl hp hd hgd hle ht hU hU' hU'' hdeg hR hR' hcheck
open Trace in
theorem Trace.uE4[CharP E 2130706433](h:Trace B₀ D T j₀ l s v₀ (sbL s v₀))
  {i:Coord}(hjet:afR f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.agK≤75359)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)(hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1982000)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤247)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.check d b ι u n r.x∉G):
  M.check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D  :=
 h.uE1 hjet h₀ hreg h₁ h₂ hr hn hmax hs hv (uE2 s v₀)
  (uE3 hs') (fun _ _=>uE5 hv)
  hl hp hd hgd hle ht hU hU' hU'' hdeg hR hR' hcheck
end aaa
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem Trace.uEY(h:Trace B₀ D T j₀ l s v₀ (Trace.aNd v₀))
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D)(hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(agF d R).Regular d (j₀ z))
  (hsp:(agF d R).Small B₀.T v₀)
  (htan:Tangent ((agF d R).differential d) D)
  (hsing:(agF d R).check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:Trace.Cut k D ((agF d R).differential d) ((agF d R).check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hpay:=(Trace.uEU v₀).1
 have hl':=h.boX.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=agh D h.prime
 have hD:φ (agF d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh htan hD (by rw[agH,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠af4 φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.agI z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.agd (agq h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤(Trace.aNd v₀) from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.ae6 hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:afV φ b ι (ν Polynomial.X) (agF d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase hjet rfl hreg hs h.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 1 (4*L):=by
  refine g.hOO hbase hι hd hjet.ae6 hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) hv hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.dQo h.prime h.dim_eq (h.agI z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq (by decide) he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.agd
 refine af5 hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.aeX E) (RingHom.ker φ) 1:=by
  apply Box.agk hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 have hpp:0<Trace.aNd v₀:=by omega
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 have hx:=mul_le_mul_of_nonneg_right (show(77250:ℚ)≤Trace.aNd v₀ by exact_mod_cast hpay)
  (show 0≤L*(w:ℚ) by positivity)
 linarith only[hx,show 0<L*(w:ℚ) by positivity]
end aaa
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
theorem Trace.uEV[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75359)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1982000)
  (ht:Tangent ((agF d R).differential d) G)
  (h₁:(agF d R).Small B₀.S s)(h₂:(agF d R).Small B₀.T v₀)
  (hreg:∀z∈T,(agF d R).Regular d (j₀ z))
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤247)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U})(hV':V∈G)
  (hRk:aeU k R)(hUk:aeU k U)(hVk:aeU k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:Shadow.tJH d G R U V L)
  (hcheck:(agF d R).check d b ι (ν Polynomial.X) n r.x∉G):
  aeR (B₀.aeX E) G T j₀ (fun _=>1) 1 ((Trace.aNd v₀)/(l:ℚ)):=by
 have hpos:0<Trace.aNd v₀:=lt_of_lt_of_le (by decide) (Trace.uEU v₀).1
 intro D hle hprime hdim
 let U₁:=agn D T j₀
 have hY:U₁⊆T:=ago
 have hj:=hjet.sub hY (le_refl 3)
 rw[←agp]
 by_contra hex
 have h:Trace B₀ D U₁ j₀ l s v₀ (Trace.aNd v₀):=
  ⟨hprime,hdim,he,hj.inj,fun z hz=>(agr.mp hz).2,by simpa using hex⟩
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (agq hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.agI y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hreg y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 obtain⟨hc,hc'⟩:=h.uEZ hj rfl hreg' h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hcheck
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 refine h.uEY hj (hle hR) hrd hreg' h₂ hc' hc
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=hgen _ (hle hU') hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=axv hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')
end aaa
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{B:Box Coord}{s v l r:ℕ}{c:ℚ}{J:Type}
 {T:Finset J}{u:J→ Coord→E}
theorem afQ.uE8[CharP E p][Infinite E]
  (h:afQ B P T u s v l c r)(hs:af0 B l s v)(hc:avf B D T u s v)
  (hp:17000<p)(hr:49000≤r)
  (hH:H∈P)(hH':pderiv 3 H∉P)(hb:H.totalDegree≤229)
  (hD:D H∈Ideal.span {H})
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (u z) F=0):
  Tangent D P:=by
 have ht:=(Tangent.principal hD).inside ((Ideal.span_singleton_le_iff_mem _).mpr hH)
  (Ideal.mem_span_singleton_self H) 17000
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=avH h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤106
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤106:=by exact_mod_cast hf'.trans he
   exact h.avw hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.avw hs hc hfv (n:=17000) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤229:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤7652:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]
end aaa
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:aeQ}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{M:aeH E Coord}{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}
theorem afQ.tJ0[CharP E p][Infinite E]
  (h:afQ B P T j s v l c m)(hs:af0 B l s v)(hp:17000<p)
  (hr:49000≤ m)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hx:∀z∈T,Aligned d (j z) 3)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤229)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤229)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent ((agF d Q).differential d) P:=by
 have hv (z:K) (hz:z∈T):eval (j z) Q=0:=by
  rw[←aeval_eq_eval];exact h.agI z hz Q hH
 refine h.uE8 hs (hQ.aga hs hb hw hx hv ha) hp hr hH hH'
  (hQ.agv.trans bmax) (by rw[avK];exact Ideal.zero_mem _) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
  fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz R hR⟩
end aaa
end
end
section
noncomputable section
namespace aaa.Trace
def buffer(v:ℕ):=aNd v*75359+1510*104000
def agx(v:ℕ):=buffer v+117765
def a4T(v:ℕ)(cut:Bool):=aNd v*75359+Shadow.tSK cut*102992
def ae6(v:ℕ)(cut:Bool):=a4T v cut+117765
theorem aEH(v:ℕ)(cut:Bool):ae6 v cut≤agx v:=by
 unfold ae6 agx a4T buffer Shadow.tSK
 split<;>omega
theorem uEW(v:ℕ)(cut:Bool){r:aeQ}{l:ℕ}(hc:r.c+1≤117765)(hm:r.agK≤75359)
  (hprod:(r.c+1)*r.agK+117765≤7732000000):
  ((r.c+1:ℚ)/l)*(49000/l)≤(a4T v cut)/(l:ℚ)^2 ∧
  ((aNd v)/(l:ℚ))*(r.agK/l)+((r.c+1:ℚ)/l)*((Shadow.tSK cut:ℚ)/l)≤(a4T v cut)/(l:ℚ)^2 ∧
  (a4T v cut)/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤(ae6 v cut)/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117765:=by exact_mod_cast hc
 have hv:(r.agK:ℚ)≤75359:=by exact_mod_cast hm
 unfold ae6 a4T Shadow.tSK aNd
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 · split_ifs<;>push_cast<;>linarith only[hh]
 · by_cases hx:r.c+1≤102992
   · split_ifs<;>push_cast<;>linarith only[hv,show(r.c:ℚ)+1≤102992 by exact_mod_cast hx]
   have hu:102992*r.agK≤(r.c+1)*r.agK:=
    Nat.mul_le_mul_right _ (by omega)
   have hm':(r.agK:ℚ)≤75072:=by
    exact_mod_cast (show r.agK≤75072 by omega)
   split_ifs<;>push_cast<;>linarith only[hh,hm']
 · push_cast;linarith only[hh]
end aaa.Trace
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem Trace.uEX[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75359)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)
  (hh:afQ B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 49000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hb':b₀≤229)(hw:w₀≤98)(hws:33*v₀≤20*s+19)(hwv:2*(w₀-3)+1≤v₀)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7652)(hVw:abo Fin.val 3284 V)
  {cut:Bool}(hcut:cut→175≤v₀∧400≤ s∧V.totalDegree≤253∧abo Fin.val 110 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hLaw:Law R 3 b₀ w₁)(hw':2*(w₁-3)+1≤v₀)
  (hRk:aeU k R)(hUk:aeU k U)(hVk:aeU k V):
  Cap (load G T j₀ (fun _=>1)) 2 (((Trace.a4T v₀ cut)/(l:ℚ)^2)*coeff (B₀.aeX E) G 2):=by
 have hc:r.c+1≤117765:=by have:=hr.anE;omega
 have h₁:(agF d R).Small B₀.S s:=by
  rw[he.first];exact hLaw.first he.agv hb
 have h₂:(agF d R).Small B₀.T v₀:=by
  rw[he.second];exact hLaw.second hw'
 have hreg' (z:K) (hz:z∈T):(agF d R).Regular d (j₀ z):=
  (hjet.aeW z hz).agj (by rw[←aeval_eq_eval];exact hh.agI z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.avy V)
  (t:=1) (by decide) (by omega)
  (fun z hz=>afF.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.agv.trans hb'
 have ht:=hh.tJ0 he (p:=2130706433) (by decide) (by decide)
  hLaw hb hw' hjet.aeW hreg hR hR' hb' hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hcheck:(agF d R).check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:Stable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R 49000:=
   ⟨hh,hjet,hR,hR',hreg',h₁,h₂,ht,h'⟩
  exact hstable.closed (by decide) hι hd' hchar hr hn hn' he.index hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (af8 hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨L,hL,ad3,haux,hsep⟩:=Shadow.tJZ hh.prime hh.dim_eq hR hR' ht he (hv.trans hs) hs' hv
  hU hi hu hb (by omega) hw hws hwv hV hVd hVw hcut hU' hmem
 have hgd:affineDegree G≤1982000:=by
  refine(bpu hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:229*7652≤1982000)
 have hpd:=aoT (hdeg.trans_lt (by decide:229<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hreg' z (hy hz)
 have hyc:=Trace.uEV hj he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs' hh.prime hh.dim_eq hgd
  ht h₁ h₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck
 refine af5 ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (uEW v₀ cut (l:=l) hc hmax hr.af7.2.2.1.le).2.1 (amq hh.dim_eq.le))
 refine hh.avr.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
  (ad3.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hplus:0<Trace.aNd v₀:=lt_of_lt_of_le (by decide) (Trace.uEU v₀).1
 have hheavy:afQ B₀ G Y₀ j₀ s v₀ l ((Trace.aNd v₀)/(l:ℚ)) r.agK:=
  ⟨hh.prime,hh.dim_eq,fun z hz=>hh.agI z (hy hz),he.pos,he.horizontal,he.vertical,
   by positivity,hyc,hex⟩
 exact hcheck (hheavy.singular hr (by omega) hj hreg₁ rfl h₁ h₂)
end aaa
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
 {φ:MvPolynomial Coord E →+* F}{M N:aeH E Coord}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {s v l n y:ℕ}{a:ℚ}{P Q:Ideal (MvPolynomial Coord E)}
def Normal(d:Derivation ℤ E E)(M:aeH E Coord):=
 M.differential d M.D=M.D*M.R
theorem Orbit.dP8(h:Orbit φ M d δ)(g:Orbit φ N d δ)(hv:M.value=N.value)
  (hc:∀i,i+1<n→(i+1:E)≠0):
  anG φ M.D (M.flow d) n=anG φ N.D (N.flow d) n:=by
 ext i
 by_cases hi:i<n
 · have hm:=atE.auO.mp (h.horizontal hc)
   have hn:=atE.auO.mp (g.horizontal hc)
   induction i with
   | zero=>
    rw[Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_eq_eval_zero]
    rw[anI _ _ _ hi,anI _ _ _ hi,aeH.flow,aeH.flow,hv]
   | succ i ih=>
    have hh:(i+1:F)≠0:=by
     simpa using (map_ne_zero_iff (φ.comp MvPolynomial.C) (RingHom.injective _)).mpr (hc i hi)
    apply mul_left_cancel₀ hh
    rw[←hm i (by omega),←hn i (by omega),ih (by omega)]
 simp only[anG,Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi)]
open Polynomial in
theorem Orbit.hKN(h:Orbit φ M d δ)(g:Orbit φ N d δ)(hv:M.value=N.value)
  (hc:∀i,i+1<n→(i+1:E)≠0)(b:f.Basis)(ι:K →+* E)(u:E)
  (hy:b.d≤y)(hn:2*y≤n):
  φ (M.check d b ι u n y)=0↔φ (N.check d b ι u n y)=0:=by
 have hh (L₁:aeH E Coord) (hz:Orbit φ L₁ d δ):
   ajW φ L₁.D (b.anr ι u L₁.D (L₁.flow d) n) (b.ans ι u L₁.D (L₁.flow d) n)
    ((translate ι u b.P).map (af4 φ) -
     (translate ι u b.Q).map (af4 φ)*anG φ L₁.D (L₁.flow d) n)
    ((translate ι u b.R).map (af4 φ) -
     (translate ι u b.S).map (af4 φ)*anG φ L₁.D (L₁.flow d) n) n:=
  ⟨hz.denom,amz (fun _=>rfl) (anH hz.denom (L₁.flow d)) _ _,
   amz (fun _=>rfl) (anH hz.denom (L₁.flow d)) _ _⟩
 have he:y+b.d+(y-b.d)≤n:=by omega
 unfold aeH.check
 rw[(hh M h).alG he,(hh N g).alG he,h.dP8 g hv hc]
def Parallel(d:Derivation ℤ E E)(P:Ideal (MvPolynomial Coord E))(M N:aeH E Coord):=
 ∀A,N.D*M.differential d A-M.D*N.differential d A∈P
theorem Parallel.tangent(h:Parallel d P M N)(hp:Q.IsPrime)(hle:P≤Q)
  (hm:M.D∉Q)(ht:Tangent (M.differential d) Q):Tangent (N.differential d) Q:=by
 intro A hA
 have hh:M.D*N.differential d A∈Q:=by
  have:=Q.sub_mem (Q.mul_mem_left N.D (ht A hA)) (hle (h A))
  simpa only[sub_sub_cancel] using this
 exact(hp.mem_or_mem hh).resolve_left hm
theorem Parallel.check(h:Parallel d P M N)(hp:Q.IsPrime)(hle:P≤Q)
  (hm:M.D∉Q)(hn:N.D∉Q)(ht:Tangent (M.differential d) Q)
  (hM:Normal d M)(hN:Normal d N)(hv:M.value=N.value)
  (hc:∀i,i+1<n→(i+1:E)≠0)(b:f.Basis)(ι:K →+* E)(u:E)
  (hy:b.d≤y)(hlen:2*y≤n):
  M.check d b ι u n y∈Q↔N.check d b ι u n y∈Q:=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh Q hp
 have hm':φ M.D≠0:=hm
 obtain⟨δ,hδ⟩:=Orbit.agf hh ht hm' (by rw[show M.differential d M.D=M.D*M.R from hM,map_mul])
 have he (A:MvPolynomial Coord E):φ (N.differential d A)=φ N.D*δ (φ A):=by
  have h₀:=RingHom.mem_ker.mp (hle (h A))
  rw[map_sub,map_mul,map_mul,hδ.coeff,sub_eq_zero,mul_left_comm] at h₀
  exact mul_left_cancel₀ hm' h₀.symm
 have hn':φ N.D≠0:=hn
 have hg:Orbit φ N d δ:=by
  refine⟨he,hn',mul_left_cancel₀ hn' ?_⟩
  rw[←he,show N.differential d N.D=N.D*N.R from hN,map_mul]
 exact hδ.hKN hg hv hc b ι u hy hlen
theorem afQ.parallel(h:afQ B P T j s v l a 49000)(hs:af0 B l s v)
  (hu:s≤456)(hM:M.Small B.S s)(hN:N.Small B.S 456)
  (hm:∀z∈T,M.Regular d (j z))(hn:∀z∈T,N.Regular d (j z)):
  Parallel d P M N:=by
 rw[hs.first] at hM hN
 have hh (i:Coord):N.D*M.v i-M.D*N.v i∈P:=by
  refine h.contains (hs.avy _) (t:=1) (by decide) ?_ ?_
  · have h₀:=acP (hN.denom.mul (hM.acz i))
    have h₁:=acP (hM.denom.mul (hN.acz i))
    have h₂:=(totalDegree_sub ..).trans (max_le_max h₀ h₁)
    omega
  intro z hz
  rw[afF,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).acz,(hn z hz).acz,
   mul_left_comm,sub_self]
 intro A
 unfold aeH.differential
 rw[aeJ,aeJ,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
  add_sub_add_left_eq_sub,←sum_sub_distrib]
 apply Ideal.sum_mem
 intro i _
 rw[←mul_assoc,←mul_assoc,←sub_mul]
 exact Ideal.mul_mem_right _ _ (hh i)
end aaa
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{B:Box Coord}{s v l r:ℕ}{c:ℚ}{J:Type}
 {T:Finset J}{u:J→ Coord→E}
theorem afQ.hKP[CharP E p][Infinite E]
  (h:afQ B P T u s v l c r)(hs:af0 B l s v)(hc:avf B D T u s v)
  (hp:18700<p)(hr:49000≤r)
  (hH:H∈P)(hH':pderiv 3 H∉P)(hb:H.totalDegree≤259)
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (u z) F=0):
  Tangent D P:=by
 have ht:=h.avw hs hc (F:=H) (n:=18700)
  (fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz H hH) (by omega)
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=avH h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤106
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤106:=by exact_mod_cast hf'.trans he
   exact h.avw hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.avw hs hc hfv (n:=18700) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤259:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤7652:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]
end aaa
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:aeQ}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{M:aeH E Coord}{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}
theorem afQ.hKO[CharP E p][Infinite E]
  (h:afQ B P T j s v l c m)(hs:af0 B l s v)(hp:18700<p)
  (hr:49000≤ m)
  {M:aeH E Coord}(hQ:Law Q 3 b w)
  (h₁:M.Small B.S s)(h₂:M.Small B.T v)(hx:∀z∈T,M.Regular d (j z))
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤259)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤259)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent (M.differential d) P:=by
 refine h.hKP hs (aeH.aga h₁ h₂ hx) hp hr hH hH'
  (hQ.agv.trans bmax) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
  fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz R hR⟩
end aaa
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{Z₀:MvPolynomial Coord (Polynomial k)}{w₀ h₀:ℕ}
theorem ayJ.tJ1(h:ayJ k w₀ R)
  (hw:w₀≤1100000000)(ht:R.totalDegree≤229):aeU k R:=by
 obtain⟨F,rfl,hF⟩:=h.ayS
 have hf:F.support=(MvPolynomial.map ν F).support:=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈F.support):Finsupp.degree i≤229:=
  (le_totalDegree (hf ▸ hi)).trans ht
 refine⟨F,932,1133000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw':=hF i
   omega
 · intro i hi
   have ht':abo Fin.val (229*3) (MvPolynomial.map ν F):=
    (agO (k:=3) (fun j:Coord=>by omega) _).mono
     (Nat.mul_le_mul_right _ ht)
   have hx:=ht' i (hf ▸ hi)
   have hdeg:=hm i hi
   omega
theorem Derived.tJ1(h:Derived d R S)(hd:afS k d)
  (hR:ayJ k w₀ R)(hw:w₀≤1100000000)(ht:R.totalDegree≤229):
  aeU k S:=(h.azd hd hR).tJ1 hw (h.total ht)
end aaa
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem afR.aFt[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75359)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)(hws:33*v₀≤20*s+19)
  (hi:3∈U.vars)(hb':b₀≤229)(hw':w₀≤98)(hq:Prime U)
  (hU:ayJ k w₁ U)(hu':w₁≤1100000000)
  {cut:Bool}(haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧abo Fin.val 3284 V ∧
   (cut→175≤v₀∧400≤ s∧V.totalDegree≤253∧abo Fin.val 110 V) ∧
   aeU k V∧ ∀z∈T,eval (j₀ z) V=0):
  aeR (B₀.aeX E) (Ideal.span {U}) T j₀ (fun _=>1) 2 ((Trace.ae6 v₀ cut)/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hcut,hVk,hVz⟩:=haux
 have hc':=hr.aay.2.2.2.1
 have hc:r.c+1≤117765:=by have:=hr.anE;omega
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 obtain⟨ad3,_,hend⟩:=Trace.uEW v₀ cut (l:=l) hc hmax hr.af7.2.2.1.le
 intro P hP hprime hdim
 let W₀:=agn P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(49000/l)
 let M₀:=coeff (B₀.aeX E) P 2
 have hm:0≤M₀:=amq hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=ago
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(agr.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have hcur:=((hj.curve hu hi (by omega:b₀<2130706433) he hb hw hr
  (by omega) (by omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←agp]
 have hdir:(Trace.a4T v₀ cut)/(l:ℚ)^2≤(Trace.ae6 v₀ cut)/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact af5 hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (ad3.trans hdir) hm)
 have hh₀:afQ B₀ P W₀ j₀ s v₀ l C₀ 49000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh₀.full he hj.aeW (by omega) hu hi (by omega:b₀<2130706433) hbase
 let S₀:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 R)≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 have hwt:2*(a-3)+1≤v₀:=by omega
 refine af5 ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hunk (hf.allowed he hb hwt) ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact af5 hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ad3 hm)
 have hh₁:afQ B₀ P S₀ j₀ s v₀ l C₀ 49000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.uEX (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
  hh₁ hq hbase hi hu hb hb' hw' hws hw hV hVd hVw hcut (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(mem_filter.mp hz).2) hf hwt (hder.tJ1 hd' hU hu' (hu.agv.trans hb'))
  (hU.tJ1 hu' (hu.agv.trans hb')) hVk
end aaa
end
end
section
section
/-! A fresh rational point specializes to the original jet, and every short
physical equation at the original jet holds at the fresh point. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
def f3v(E H:Type)[Field E][Field H][Algebra (Polynomial F) H][Algebra E H]
  (P Q:Polynomial F):MvPolynomial Coord E →ₐ[E] H:=
 MvPolynomial.aeval (fun i:Coord=>if i=3 then 0 else awn H P Q i)
structure f3l(k:Type) [Field k] [Algebra k F] [Algebra (Polynomial k) E]
  (φ:MvPolynomial Coord E →+* F)(δ₀:Derivation ℤ F F)(P Q:Polynomial F):Prop where
 old:avW δ₀ (af4 φ (algebraMap (Polynomial k) E Polynomial.X))
  (φ (MvPolynomial.X 0)) P Q
 scale:∀a:k,af4 φ (afd E a)=algebraMap k F a
 fixed:∀a:k,δ₀ (algebraMap k F a)=0
 jets:∀i:Coord,φ (MvPolynomial.X i)=if i=3 then 0 else δ₀^[i.val] (φ (MvPolynomial.X 0))
variable[Algebra E H][Algebra k F]
variable(h:f3l k φ δ₀ P Q)(hf:atz k F E H)
theorem f3w(P Q:Polynomial F)(i:Coord):
  f3v E H P Q (MvPolynomial.X i)=if i=3 then 0 else awn H P Q i:=by
 rw[f3v,MvPolynomial.aeval_X]
include h hf in
theorem f3l.specialize:
  RingHom.ker (f3v E H P Q).toRingHom≤RingHom.ker φ:=by
 refine auS (v:=af4 φ (ν Polynomial.X)) (fun a=> ?_) (fun i=> ?_)
 · change atG _ _ (f3v E H P Q (MvPolynomial.C a))
   rw[show f3v E H P Q (MvPolynomial.C a)=algebraMap E H a from
    (f3v E H P Q).commutes _]
   exact hf.auP (af4 φ) h.scale a
 · change atG _ _ (f3v E H P Q (MvPolynomial.X i))
   rw[h.jets i,f3w]
   split
   · exact⟨0,1,by simp,by simp,by simp⟩
   exact h.old.awH i
include h hf in
theorem f3l.lift(R:MvPolynomial Coord (Polynomial k))
  (hR:avX Fin.val N g R)(hs:φ (MvPolynomial.map ν R)=0)
  (hn:∀i<g+N*102332,(i+1:F)≠0):
  f3v E H P Q (MvPolynomial.map ν R)=0:=by
 have hq:Q≠0:=fun hh=>h.old.akE (by rw[hh,eval_zero])
 refine avR.awe (awa (φ:=φ)
  (ψ:=(f3v E H P Q).toRingHom) ?_ ?_ h.old.right h.old.den hR)
  h.old.deriv hq hn hs
 · intro p
   refine⟨p.map (algebraMap k F),atT _ h.fixed _,?_,?_,?_⟩
   · exact(natDegree_map_le ..).trans (by omega)
   · rw[pow_zero,mul_one,auQ (af4 φ) h.scale]
     rfl
   · rw[pow_zero,mul_one,←hf]
     exact((f3v E H P Q).commutes _).symm
 · intro j
   change avR _ _ _ _ _ _ (f3v E H P Q (MvPolynomial.X j))
   rw[h.jets j,f3w]
   split
   · exact avR.zero
   exact h.old.awj _
theorem f3l.extend{R:MvPolynomial Coord E}(h:f3l k φ δ₀ P Q)(hf:atz k F E H)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hR:R∈RingHom.ker φ)(hr:aeU k R):
  R∈RingHom.ker (f3v E H P Q).toRingHom:=by
 obtain⟨S,N',g',hs,hn,rfl⟩:=hr
 refine h.lift hf S hs hR ?_
 intro i hi
 have hh:=(map_ne_zero_iff (af4 φ) (af4 φ).injective).mpr
  (hchar i (by omega))
 rwa[map_add,map_natCast,map_one] at hh
end aaa
end
end
section
/-! On the coordinate plane, the three known velocities determine
the remaining differential equation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
variable{R:MvPolynomial Coord E}
def f3u(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):=
 Implicit.agt d (after 2) Q 2 0
theorem pIG(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):
  (f3u d Q).differential d Q=0:=by
 have h:=Implicit.an5 d (after 2) Q 2
 rw[Implicit.delta,aeJ] at h
 unfold f3u aeH.differential
 rw[aeJ]
 simp only[Implicit.agt,mul_assoc]
 rw[←mul_sum,←mul_add,h,mul_zero]
theorem f3A(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):
  (f3u d Q).differential d (f3u d Q).D =
   (f3u d Q).D*(f3u d Q).R:=by
 have he (P:MvPolynomial Coord E):
   (f3u d Q).differential d P =
    pderiv 2 Q*(Implicit.delta d (after 2) Q 2 P):=by
  unfold f3u aeH.differential Implicit.delta
  rw[aeJ,aeJ]
  simp only[Implicit.agt,mul_add,mul_sum,mul_assoc]
 rw[he]
 simp only[f3u,Implicit.agt,Derivation.leibniz,smul_eq_mul]
 ring
theorem pII(d:Derivation ℤ E E)(R:MvPolynomial Coord E)
  (i:Coord)(hi:i<2):
  (f3u d R).v i=(f3u d R).D*MvPolynomial.X ⟨i.val+1,by omega⟩:=by
 simp only[f3u,Implicit.agt,Implicit.W,ite_eq_right hi.ne,sub_zero,after,
  dite_eq_left hi,mul_assoc]
theorem Orbit.f3x(h:Orbit φ (f3u d R) d δ₀):
  ∀i:Coord,i≤2→φ (MvPolynomial.X i)=δ₀^[i.val] (φ (MvPolynomial.X 0)):=by
 have he (i:Coord) (hi:i<2):
   φ (MvPolynomial.X ⟨i.val+1,by omega⟩)=δ₀ (φ (MvPolynomial.X i)):=by
  have hh:=h.coeff (MvPolynomial.X i)
  rw[aeH.differential,acE,pII _ _ i hi,map_mul] at hh
  exact mul_left_cancel₀ h.denom hh
 intro i hi
 fin_cases i
 · rfl
 · exact he 0 (by decide)
 · exact(he 1 (by decide)).trans (congrArg δ₀ (he 0 (by decide)))
 · exact False.elim ((by decide:¬(3:Fin 4)≤2) hi)
theorem pIJ(hd:∀c,δ (ψ (C c))=ψ (C (d c)))
  (hv:∀i:Coord,i≠2→ψ (M.v i)=ψ M.D*δ (ψ (MvPolynomial.X i)))
  (R:MvPolynomial Coord E):
  ψ (M.differential d R)-ψ M.D*δ (ψ R) =
   (ψ (M.v 2)-ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 R):=by
 induction R using MvPolynomial.induction_on with
 | C c=>rw[aeH.differential,acD,map_mul,hd,pderiv_C,map_zero,mul_zero,sub_self]
 | add p q hp hq=>
  simp only[map_add]
  linear_combination hp+hq
 | mul_X p i hp=>
  have hi:ψ (M.differential d (MvPolynomial.X i))-ψ M.D*δ (ψ (MvPolynomial.X i)) =
    (ψ (M.v 2)-ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 (MvPolynomial.X i)):=by
   rw[aeH.differential,acE]
   by_cases he:i=2
   · subst i;rw[pderiv_X_self,map_one,mul_one]
   rw[pderiv_X_of_ne he,map_zero,mul_zero,hv i (by omega),sub_self]
  simp only[Derivation.leibniz,smul_eq_mul,map_add,map_mul]
  linear_combination ψ p*hi+ψ (MvPolynomial.X i)*hp
theorem pIH(hd:∀c,δ (ψ (C c))=ψ (C (d c)))
  (hv:∀i:Coord,i≠2→ψ (M.v i)=ψ M.D*δ (ψ (MvPolynomial.X i)))
  (hq:ψ R=0)(hp:ψ (pderiv 2 R)≠0)(hM:M.differential d R=0)
  (hD:ψ M.D≠0)(hr:M.differential d M.D=M.D*M.R):Orbit ψ M d δ:=by
 have hh:=pIJ hd hv R
 rw[hq,hM,map_zero,map_zero,mul_zero,sub_zero] at hh
 have he:=(mul_eq_zero.mp hh.symm).resolve_right hp
 have h (p:MvPolynomial Coord E):=pIJ hd hv p
 have ha (p:MvPolynomial Coord E):ψ (M.differential d p)=ψ M.D*δ (ψ p):=by
  apply sub_eq_zero.mp
  rw[h,he,zero_mul]
 refine⟨ha,hD,mul_left_cancel₀ hD ?_⟩
 rw[←ha,hr,map_mul]
end aaa
end
end
section
/-! Scalar jet motions on independent centers. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
variable{R:MvPolynomial Coord E}
variable[Algebra k F][Algebra E H]
theorem f3l.orbit(h:f3l k φ δ₀ P Q)
  (hf:atz k F E H)(he:afS k d)(hd:afS F δ)
  (hR:f3v E H P Q R=0)(hs:φ (pderiv 2 R)≠0):
  Orbit (f3v E H P Q).toRingHom (f3u d R) d δ:=by
 let g:=f3v E H P Q
 have hp:g (pderiv 2 R)≠0:=fun h'=>hs (h.specialize hf h')
 have hD:g (f3u d R).D≠0:=by
  change g (pderiv 2 R*pderiv 2 R)≠0
  rw[map_mul]
  exact mul_ne_zero hp hp
 refine pIH ?_ ?_ hR hp (pIG ..) hD (f3A ..)
 · intro c
   change δ (g (C c))=g (C (d c))
   have hc (a:E):g (C a)=algebraMap E H a:=g.commutes a
   rw[hc,hc,hf.deriv he hd]
 · intro i hi
   by_cases hi₃:i=3
   · subst i
     change g ((f3u d R).v 3)=g (f3u d R).D*δ (g (MvPolynomial.X 3))
     have hz:(f3u d R).v 3=0:=by
      simp[f3u,Implicit.agt,Implicit.W,after]
     unfold g
     rw[hz,map_zero,f3w,ite_eq_left rfl,map_zero,mul_zero]
   have hil:i<2:=by omega
   have his:(⟨i.val+1,by omega⟩:Coord)≠3:=by intro hh;have hf:=congrArg Fin.val hh;change i.val+1=3 at hf;omega
   change g ((f3u d R).v i)=g (f3u d R).D*δ (g (MvPolynomial.X i))
   rw[pII _ _ i hil,map_mul]
   congr 1
   unfold g
   rw[f3w,f3w,ite_eq_right his,ite_eq_right hi₃,h.old.awr hd,h.old.awr hd]
   exact Function.iterate_succ_apply' _ _ _
theorem afV.f3y(h:afV φ b ι (ν Polynomial.X)
  (f3u d R) d n s)(he:afS k d)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤37236)
  (hx:φ (MvPolynomial.X 3)=0):
  f3l k φ h.deriv h.num h.den:=by
 refine⟨h.awu hc' he.var hf hn hs,hc,?_,?_⟩
 · intro c
   have hd:h.deriv (af4 φ (afd E c)) =
     af4 φ (d (afd E c)):=h.orbit.base _
   rw[←hc,hd,he.constant,map_zero]
 intro i
 split
 · subst i
   exact hx
 exact h.orbit.f3x i (by omega)
end aaa
end
end
end
section
section
/-! The scalar coefficient bound at arbitrary dimension, assuming the
physical equations, plus the singular determinant, cut out a component. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
theorem afV.f3z
  (g:afV φ b ι (ν Polynomial.X) (f3u d R) d n r.x)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)(hd:afS k d)
  (hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(f3u d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hz:φ (MvPolynomial.X 3)=0)
  (hR:R∈RingHom.ker φ)(hR':aeU k R)
  (hcut:afO k (RingHom.ker φ)
   ((f3u d R).check d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (af9 k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(auo k E F H).toAlgebra
 have h:atz k F E H:=fun p=>aup p
 obtain⟨δ,hδ⟩:=auD F H
 let θ:=f3v E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.f3y hd hc hι hf hp hr.aay.2.2.1 hz
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,aeU k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 2 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 2 R*MvPolynomial.pderiv 2 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (f3u d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change f3v E H _ _ (MvPolynomial.X 0)=_
  rw[f3w,ite_eq_right (by decide:(0:Fin 4)≠3)]
  change awn H g.num g.den 0=_
  rw[awn,aww,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.awf h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply axt (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
end aaa
end
end
end
section
noncomputable section
namespace aaa
set_option backward.isDefEq.respectTransparency false
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:aeQ}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
structure pIu(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:aeQ)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E)(p₀:ℕ):Prop where
 agl:afQ B P S j s v l ((r.c+1:ℚ)/l) p₀
 jets:afR f ι u d j S 2 n
 top:MvPolynomial.X 3∈P
 law:Q∈P
 sep:pderiv 2 Q∉P
 regular:∀z∈S,(f3u d Q).Regular d (j z)
 speed₁:(f3u d Q).Small B.S s
 speed₂:(f3u d Q).Small B.T v
 tangent:Tangent ((f3u d Q).differential d) P
 singular:(f3u d Q).check d basis ι u n r.x∈P
variable{p₀:ℕ}
theorem pIu.agB(h:pIu P T basis ι u d j n r B l s v Q p₀)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤p₀):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (afV φ basis ι u (f3u d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh P h.agl.prime
 have hD:φ (f3u d Q).D≠0:=by
  have h₀:φ (pderiv 2 Q)≠0:=h.sep
  simpa only[f3u,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh h.tangent hD (by rw[f3A,map_mul])
 have hl':=h.agl.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(p₀:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.agl.agu (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.ae6 hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end
section
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{p₀:ℕ}
theorem pIu.closed(h:pIu D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R p₀)
  (ht:49584≤p₀)(hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((f3u d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.aay.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.agB hr (by omega) (by omega) (by omega)
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (f3u d R) g.deriv (j₀ z):=by
  intro z hz A hA _ he
  apply agw
  intro i
  by_cases hi:i=3
  · subst i
    have hx:j₀ z 3=0:=by
     simpa using (show MvPolynomial.aeval (j₀ z) (MvPolynomial.X 3)=(0:E) from
      h.agl.agI z hz _ h.top)
    rw[offset,hx,map_zero,sub_zero]
    exact hA h.top
  exact he i (g.orbit.f3x i (by omega))
 have hg:=g.covered (afd E) hbase h.jets rfl h.regular hs h.agl.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.agl.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 2 (204000*v₀*L):=by
  refine g.f3z hbase hι hd h.jets.ae6 hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) hv h.top h.law hR hcut h.agl.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 2 t:=by
  apply agC h.agl.prime h.agl.dim_eq (h.agl.agI z hz) h.top
  simp
 have hm:=hg.mass h.agl.prime h.agl.dim_eq (by decide) he hu
  (b:=30000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.agl.agd
 refine af5 hm (fun _=>le_rfl) ?_
 have hl':=h.agl.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply azi _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.agk (by positivity) _ _ h.agl.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end
end aaa
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P:Ideal (MvPolynomial Coord E)}
 {F Q:MvPolynomial Coord E}{i:Coord}{d:Derivation ℤ E E}
theorem bpj[Infinite E](hp:P.IsPrime)(hd:dim P=2)
  (hx:MvPolynomial.X 3∈P)(hq:Prime Q)(hQ:Q∈P)(ha:active Q 2)
  (hf:F∈P)(h:active F 2):F∈Ideal.span {Q}:=by
 have hdim:=Projection.aoV hp hd hx (by rw[pderiv_X_self];exact hp.one_notMem)
 have hp':(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨g,_,hg⟩:=Projection.apw hp' hdim
 have hmem:Projection.lower E g∈P:=by
  change g∈Projection.base P
  rw[hg]
  exact Ideal.mem_span_singleton_self _
 have hdvd (R:MvPolynomial Coord E) (hR:R∈P) (hr:active R 2):
   Projection.lower E g∣R:=by
  have h':Projection.apF 0 R∈Projection.base P:=by
   change Projection.lower E (Projection.apF 0 R)∈P
   rwa[Projection.back hr]
  rw[hg,Ideal.mem_span_singleton] at h'
  simpa only[Projection.back hr] using map_dvd (Projection.lower E) h'
 obtain⟨r,he⟩:=hdvd Q hQ ha
 have hr:=(hq.irreducible.isUnit_or_isUnit he).resolve_left
  (fun hu=>hp.ne_top (P.eq_top_of_isUnit_mem hmem hu))
 apply Ideal.mem_span_singleton.mpr
 refine dvd_trans ?_ (hdvd F hf h)
 rw[he]
 obtain⟨v,hv⟩:=(show r∣1 from hr.dvd)
 exact⟨v,by rw[mul_assoc,←hv,mul_one]⟩
theorem tangent[Infinite E](hp:P.IsPrime)(hd:dim P=2)
  (hx:MvPolynomial.X 3∈P)(hq:Prime Q)(hQ:Q∈P)(ha:active Q 2):
  Tangent ((f3u d Q).differential d) P:=by
 intro G hG
 obtain⟨n,q,hq₂,he⟩:=Trace.pIv (A:=1) (Z₀:=0) (by simp[active]) (by simp[active]) G
 have ht (I:Ideal (MvPolynomial Coord E)) (hI:MvPolynomial.X 3∈I):q-G∈I:=by
  apply Ideal.Quotient.eq.mp
  simpa using he I (by simpa using hI)
 have hm:=bpj hp hd hx hq hQ ha (show q∈P from by
  simpa using P.add_mem (ht P hx) hG) hq₂
 let D:=(f3u d Q).differential d
 have hf:D Q∈Ideal.span {Q}:=by unfold D;rw[pIG];exact Ideal.zero_mem _
 have hx':D (MvPolynomial.X 3)∈Ideal.span {MvPolynomial.X 3}:=by
  simp[D,f3u,aeH.differential,acE,Implicit.agt,Implicit.W,after]
 have h₁:D q∈P:=
  (Ideal.span_singleton_le_iff_mem _).mpr hQ (Tangent.principal hf _ hm)
 have h₂:D (q-G)∈P:=(Ideal.span_singleton_le_iff_mem _).mpr hx
  (Tangent.principal hx' _ (ht _ (Ideal.mem_span_singleton_self _)))
 rw[map_sub] at h₂
 simpa using P.sub_mem h₁ h₂
theorem f3B(k:Type)[Field k][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]:aeU k (MvPolynomial.X 3:MvPolynomial Coord E):=by
 have h:ayJ k 0 (1:MvPolynomial Coord E):=by
  intro i
  rw[coeff_one]
  split
  · exact⟨1,by simp,by simp⟩
  · exact⟨0,by simp,by simp⟩
 have hx:=h.var 3
 rw[mul_one] at hx
 exact hx.short (by decide) (by simp)
end aaa.Plane
end
end
section
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
/-- With a linear vertical equation the projection degree controls the
whole surface degree. One interval suffices for all the relevant curves. -/
theorem pIy{a b:ℚ}{m:ℕ}
  (ha:0<a)(ha':a≤251)(hm:a≤1*m)(hb:40000≤b)
  (hv:25≤v)(hr:75000≤r)(hx:b≤120000*a):
  ∃n c k j:ℕ,2*n≤k*v∧k+j≤r∧j≤37000∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/100∧(n:ℚ)*b+1<99*c*(n:ℚ)^2/200):=by
 refine⟨400000,min m 4000,32000,2600,by omega,by omega,by decide,
  min_le_left _ _,by omega,?_,?_⟩
 · push_cast;linarith
 right
 refine⟨by omega,?_⟩
 rcases le_total m 4000 with h|h
 · rw[min_eq_left h];push_cast;linarith
 rw[min_eq_right h];push_cast;linarith
theorem pIx[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:avf B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤1)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤251)
  (hz:40000≤affineDegree P)(hv:25≤v)(hfee:75000≤r)
  (hx:affineDegree P≤120000*affineDegree I)
  (hs:v≤ s):Tangent D P:=by
 have he:=Projection.aoV hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.apw hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤1*p.totalDegree:=by
  apply(pID hd hr hm (Projection.independent hp₁ (Projection.apj _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  pIy (affineDegree_pos hi.ne_top) ha hbound hz hv hfee hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.agd
  exact agq h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=dQs h.prime h.dim_eq (h.agI z hz) n
 have abw:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (hOX hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (pIC hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at abw
 norm_num[Nat.factorial] at abw
 rw[←hp'] at abw
 have hrank:=((Nat.cast_le.mpr (Projection.aoU P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt abw
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=hOZ hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have ad3:af2 B s v L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*v:=hn
  constructor
  · rw[h.boX.first]
    exact abo.acJ (by omega)
  rw[h.boX.second]
  have hcap:abo (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   agO (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*v by omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change abo Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact abo.const _
  intro i
  change abo Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact abo.var _
 have hc':af1 D P j₁ L:=h.agJ ad3 (t:=1) Dp (by omega)
  (fun z hz=>afF.mpr (h.agI z hz L hg)) hc.afs hc.deriv
 apply dQq hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'
end aaa.Trace
end
section PlaneCurve
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem Trace.pIB{budget:ℕ}(h:Trace B₀ D T j₀ l s v₀ budget)(hfee:77750≤budget)
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 2 n)
  (htop:MvPolynomial.X 3∈D)(hlaw:R∈D)(hsep:pderiv 2 R∉D)
  (hreg:∀z∈T,(f3u d R).Regular d (j₀ z))
  (hsp:(f3u d R).Small B₀.T v₀)
  (htan:Tangent ((f3u d R).differential d) D)
  (hsing:(f3u d R).check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((f3u d R).check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hl':=h.boX.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=agh D h.prime
 have hD:φ (f3u d R).D≠0:=by
  have h₀:φ (pderiv 2 R)≠0:=hsep
  simpa only[f3u,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh htan hD (by rw[f3A,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠af4 φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.agI z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.agd (agq h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤budget from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.ae6 hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:afV φ b ι (ν Polynomial.X) (f3u d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (f3u d R) g.deriv (j₀ z):=by
  intro z hz A hA _ he
  apply agw
  intro i
  by_cases hi:i=3
  · subst i
    have hx:j₀ z 3=0:=by
     simpa using (show MvPolynomial.aeval (j₀ z) (MvPolynomial.X 3)=(0:E) from
      h.agI z hz _ htop)
    rw[offset,hx,map_zero,sub_zero]
    exact hA htop
  exact he i (g.orbit.f3x i (by omega))
 have hg:=g.covered (afd E) hbase hjet rfl hreg hs h.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 1 (4*L):=by
  refine g.f3z hbase hι hd hjet.ae6 hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) hv htop hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.dQo h.prime h.dim_eq (h.agI z hz) htop ?_ hS hA (hV z hz)
  simp
 have hm':=hg.mass h.prime h.dim_eq Dp he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.agd
 refine af5 hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.aeX E) (RingHom.ker φ) 1:=by
  apply Box.agk hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 have hc:(135:ℚ)≤budget:=by exact_mod_cast (show 135≤budget by omega)
 linarith only[mul_le_mul_of_nonneg_right hc (show 0≤L*(w:ℚ) by positivity)]
end aaa
end
end PlaneCurve
section PlaneTrace
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
theorem Trace.pIw[CharP E 2130706433](h:Trace B₀ D T j₀ l s v₀ 78000)
  {i:Coord}(hjet:afR f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.agK≤75359)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤438)(hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤251)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤1)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.check d b ι u n r.x∉G):
  M.check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.aay
 have h':b.d≤r.x:=by omega
 have hfee:af2 B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hc:=aeH.aga h₁ h₂ hreg
 have hc':=hr.af7.1
 generalize hδ:(18836:ℕ)=δ at hc' hb
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega
 have hlen:2641*t<2130706433:=by unfold t;omega
 have hw:r.wt b.d≤75359*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 have hstill:af1 (M.differential d) D (2641*t) H:=
  h.agJ hfee ht' (by omega) (hjet.check hreg h₀ b hδ (by omega) hn)
   (fun z hz=>Tangent.agM (hreg z hz).acz _) hc.deriv
 refine⟨by simpa using hstill 0 (by omega),?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.pIE hc hz (hv.trans hs) hv Dp (by omega) hjet.values
 by_cases hmid:affineDegree D≤120000*affineDegree G
 · exact h.pIx hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) hv Dp hmid hs
 refine dQq hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have ad3:H.totalDegree≤2641*t*120000:=by
  have hh:=hfee.first
  rw[h.boX.first] at hh
  exact(acP hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
 calc
  _≤((2641*t*120000:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ad3) (affineDegree_nonneg _)
  _=((2641*t:ℕ):ℚ)*(120000*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)
theorem Trace.pIz[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 2 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤438)
  (hp:G.IsPrime)(hd:dim G=2)(htop:MvPolynomial.X 3∈G)
  (ht:Tangent ((f3u d R).differential d) G)
  (h₁:(f3u d R).Small B₀.S s)(h₂:(f3u d R).Small B₀.T v₀)
  (hreg:∀z∈T,(f3u d R).Regular d (j₀ z))
  (hR:R∈G)(hpR:Prime R)(hdeg:R.totalDegree≤251)
  (hRk:aeU k R)(hact:active R 2)(hneq:∀z∈T,eval (j₀ z) (pderiv 2 R)≠0)
  (hcheck:(f3u d R).check d b ι (ν Polynomial.X) n r.x∉G):
  aeR (B₀.aeX E) G T j₀ (fun _=>1) 1 (78000/(l:ℚ)):=by
 have ho:MvPolynomial.X 3∉Ideal.span {R}:=aae.aCv hpR (hact.silent Dp)
 have hg:affineDegree G≤251:=by
  refine(Trace.bpu hd hpR hR ho htop).trans ?_
  rw[totalDegree_X,Nat.cast_one,mul_one]
  exact_mod_cast (show R.totalDegree≤251 by omega)
 intro D hle hprime hdim
 let U₁:=agn D T j₀
 have hY:U₁⊆T:=ago
 have hj:=hjet.sub hY (le_refl 2)
 rw[←agp]
 by_contra hex
 have h:Trace B₀ D U₁ j₀ l s v₀ 78000:=
  ⟨hprime,hdim,he,hj.inj,fun z hz=>(agr.mp hz).2,by simpa using hex⟩
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (agq hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hrd:pderiv 2 R∉D:=fun h'=>hneq y (hY hy)
  (by rw[←aeval_eq_eval];exact h.agI y hy _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 have hpd:pderiv 3 (MvPolynomial.X (R:=E) 3:MvPolynomial Coord E)∉G:=by
  rw[pderiv_X_self]
  exact hp.one_notMem
 obtain⟨hc,hc'⟩:=h.pIw hj rfl hreg' h₁ h₂ hr (by omega) hr.af6 hs hv hs' hl hp hd hg hle
  ht MvPolynomial.prime_X htop (by simp) (by simp) htop hpd hcheck
 refine h.pIB Dp hj (hle htop) (hle hR) hrd hreg' h₂ hc' hc
  ⟨R,hle hR,hact,fun z hz=>hneq _ (hY hz)⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck'
 have hju:=hgen _ (hle hR) hRk
 have hjv:=hgen _ (hle htop) (Plane.f3B k)
 have hjdim:=axv hpR hju ho hjv
 by_contra! hdim'
 have hj2:dim J=2:=by omega
 have hjg:J≤G:=by
  intro F hF
  obtain⟨n',q,hq₂,he⟩:=Trace.pIv (A:=1) (Z₀:=0) (by simp[active]) (by simp[active]) F
  have hshift (I:Ideal (MvPolynomial Coord E)) (hI:MvPolynomial.X 3∈I):q-F∈I:=by
   apply Ideal.Quotient.eq.mp
   simpa using he I (by simpa using hI)
  have hm:=Plane.bpj hjp hj2 hjv hpR hju hact (show q∈J from by
   simpa using J.add_mem (hshift J hjv) hF) hq₂
  have hqg:q∈G:=(Ideal.span_singleton_le_iff_mem _).mpr hR hm
  simpa using G.sub_mem hqg (hshift G htop)
 exact hcheck (hjg hcheck')
end aaa
end
end PlaneTrace
section f3k
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace aae
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
def aE4(s v:ℕ):ℕ:=
 if v≤ s∧25≤v∧s≤438 then 5878202000 else 7732000000
theorem pIA(s v:ℕ):0<aE4 s v:=by
 unfold aE4
 split<;>decide
theorem pIF(hm:Model B₀ R b₀ u₀)
  (hj:afR f ι (ν Polynomial.X) d j₀ T i₀ n)
  (hr:r.Valid b.d)(hd:afT k d ι n)
  (hvar:i₀∈R.vars)(ha:active R i₀)(hi:i₀<3)
  (hz:∀z∈T, ∀i:Coord,i₀< i→j₀ z i=0)
  (hs:af0 B₀ 6 s v₀)(hb:2*(b₀-1)≤ s)(hw:2*(u₀-i₀.val)+1≤v₀)
  (hdeg:b₀≤251)(hR:aeU k R):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((aE4 s v₀:ℚ)/(6:ℚ)^2):=by
 have hl:Law R i₀ b₀ u₀:=⟨hm.law.agv,hm.law.index,ha⟩
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hc₀:=hr.aay.2.2.2.1
 have ht:=hr.aay.2.2.2.2.2.1
 have hx:=hr.aay.2.2.1
 have hn:=hd.length
 intro P hP hprime hdim
 let U:=agn P T j₀
 let C₀:=(r.c+1:ℚ)/6
 let A:=if v₀≤ s∧25≤v₀∧s≤438 then (5878002000:ℚ)/6^2 else C₀*((r.agK:ℚ)/6)
 have hc':(r.c:ℚ)+1≤117765:=by exact_mod_cast (show r.c+1≤117765 by have:=hr.anE;omega)
 have ha':C₀*(49584/6)≤A:=by
  unfold A
  split
  · unfold C₀;linarith only[hc']
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
   (by exact_mod_cast (show 49584≤r.agK from ht)) (by norm_num)) (by unfold C₀;positivity)
 have hent:A+C₀*(1/6)≤(aE4 s v₀:ℚ)/6^2:=by
  unfold aE4 A
  split
  · unfold C₀;push_cast;linarith only[hc']
  exact hr.avJ (l:=6)
 have hdirect:A≤(aE4 s v₀:ℚ)/6^2:=le_trans (le_add_of_nonneg_right
  (by unfold C₀;positivity)) hent
 let M:=coeff (B₀.aeX E) P 2
 have hm₀:0≤M:=amq hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hU:U⊆T:=ago
 have hv (z:K) (hu:z∈U):j₀ z∈zeroLocus E P:=(agr.mp hu).2
 have h:=hj.sub hU (le_refl i₀)
 have hc:=((h.curve hl hvar (by omega:b₀<2130706433) hs hb hw hr (by omega) (by omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self R)
 rw[←agp]
 by_cases hh:Cap (load P U j₀ (fun _=>1)) 2 (A*M)
 · exact af5 hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hdirect hm₀)
 have he:afQ B₀ P U j₀ s v₀ 6 C₀ 49584:=
  ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,fun h₀=>
   hh (af5 h₀ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
 have htop (i:Coord) (hi':i₀< i):MvPolynomial.X i∈P:=by
  apply he.contains (hs.avy _) (t:=1) Dp
  · rw[totalDegree_X];omega
  intro z hu
  rw[afF,aeval_eq_eval,eval_X,hz _ (hU hu) _ hi']
 have h₃:=htop 3 hi
 have ha₂:active R 2:=fun a ha'=>(ha _ ha').trans (by omega)
 have hi₂:i₀=2:=by
  by_contra hne
  have hh':i₀<2:=by omega
  have hm':=Plane.bpj hprime hdim h₃ hm.prime hbase ha₂ (htop 2 hh')
   (by simp[active])
  obtain⟨F,hf⟩:=Ideal.mem_span_singleton.mp hm'
  have hh'':=congrArg (pderiv 2) hf
  rw[pderiv_X_self,pderiv_mul,ha.silent hh',zero_mul,zero_add] at hh''
  exact hm.prime.not_isUnit (isUnit_of_dvd_one ⟨_,hh''⟩)
 subst i₀
 have hsep:pderiv 2 R∉P:=fun h'=>
  afh (aoT (hl.agv.trans_lt (by omega:b₀<2130706433)) hvar)
   (Plane.bpj hprime hdim h₃ hm.prime hbase ha₂ h' (acB ha₂))
 let S:=U.filter (fun z=>eval (j₀ z) (pderiv 2 R)≠0)
 have hS:S⊆U:=filter_subset _ _
 have hcap:Cap (load P S j₀ (fun _=>1)) 2 (A*M):=by
  by_contra h'
  have he':afQ B₀ P S j₀ s v₀ 6 C₀ 49584:=
   ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,fun h₀=>
    h' (af5 h₀ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
  have hj':=h.sub hS le_rfl
  have hreg (z:K) (hu:z∈S):(f3u d R).Regular d (j₀ z):=by
   have hm':eval (j₀ z) R=0:=by
    rw[←aeval_eq_eval];exact hv z (hS hu) _ hbase
   have heq:an8 2 (j₀ z)=j₀ z:=by
    funext i
    unfold an8
    split
    · rfl
    exact(hz _ (hU (hS hu)) _ (by omega)).symm
   have ha':=(hj'.aeW z hu).regular ha hm' (mem_filter.mp hu).2
   rwa[heq] at ha'
  have h₁:(f3u d R).Small B₀.S s:=by
   rw[hs.first];exact hl.first hs.agv hb
  have h₂:(f3u d R).Small B₀.T v₀:=by
   rw[hs.second];exact hl.second hw
  have htan:=Plane.tangent (d:=d) hprime hdim h₃ hm.prime hbase ha
  obtain⟨κ',hι⟩:=hd.inclusion
  have amP:6*v₀≤B₀.a:=hs.vertical.trans hm.agE.flat.le
  have hneq:(f3u d R).check d b ι (ν Polynomial.X) n r.x∉P:=by
   intro hsing
   have hg:pIu P S b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R 49584:=
    ⟨he',hj',h₃,hbase,hsep,hreg,h₁,h₂,htan,hsing⟩
   refine hg.closed le_rfl hι hd.deriv hd.char hr (by omega) hd.upper hs.index Dp
    Dp hs.second ?_ hs.vertical hR
    (af8 hbase hR hm.prime (aCv hm.prime (ha.silent Dp)) h₃
     (Or.inl (Plane.f3B k)))
   intro i
   rw[hs.first,mul_one]
   exact amP
  apply hneq
  by_cases hsp:v₀≤ s∧25≤v₀∧s≤438
  · have hc₂:=Trace.pIz hj' hs hι hd.deriv hd.char hr (by omega) hd.upper Dp
     Dp amP hsp.1 hsp.2.1 hsp.2.2 hprime hdim h₃ htan h₁ h₂ hreg hbase hm.prime
     (hm.law.agv.trans hdeg) hR ha (fun z hz=>(mem_filter.mp hz).2) hneq
    have hm':(78000/(6:ℚ))*(r.agK/6)≤A:=by
     rw[show A=(5878002000:ℚ)/6^2 from if_pos hsp]
     linarith only[show(r.agK:ℚ)≤75359 by exact_mod_cast hr.af6]
    have agl:afQ B₀ P S j₀ s v₀ 6 (78000/(6:ℚ)) r.agK:=
     ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,
      by norm_num,hc₂,fun h₀=>h' (af5 h₀ (fun _=>le_rfl)
       (mul_le_mul_of_nonneg_right hm' hm₀))⟩
    exact agl.singular hr (by omega) hj' hreg rfl h₁ h₂
  rw[show A=C₀*((r.agK:ℚ)/6) from if_neg hsp] at h'
  have agl:afQ B₀ P S j₀ s v₀ 6 C₀ r.agK:=
   ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,h'⟩
  exact agl.singular hr (by omega) hj' hreg rfl h₁ h₂
 have he':=hc.discard (d:=2) hC Dp le_rfl hprime hdim hsep
  (hl.allowed hs hb hw) (a:=A) hcap
 exact af5 he' (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hent hm₀)
theorem Model.thin
  (hm:Model B₀ R b₀ u₀)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hd:afT k d ι n)(hR:aeU k R)
  (hvar:i₀∈R.vars)(ha:active R i₀)(hi:i₀<3)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hs:af0 B₀ 6 s v₀)(hb:2*(b₀-1)≤ s)(hw:2*(u₀-i₀.val)+1≤v₀)
  (hdeg:b₀≤251):
  (T.card:ℚ)≤((aE4 s v₀:ℚ)/(6:ℚ)^2)*mixed B₀.a B₀.b b₀ u₀ 1 3:=by
 have hn:=hd.length
 have h₀:=aCl hj i₀
 have hl:Law R i₀ b₀ u₀:=⟨hm.law.agv,hm.law.index,ha⟩
 have hc:=hr.aay.2.2.2.1
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hchar:b₀<2130706433:=by omega
 have hscene:B₀.aeS R T (an8 i₀ ∘ j₀) (fun _=>1)
   (((aE4 s v₀:ℚ)/(6:ℚ)^2)) ((r.c+1:ℚ)/6):=by
  refine⟨hm.prime,hm.agE.toStandard,?_,?_,?_,?_,by have:=pIA s v₀;positivity,by positivity⟩
  · intro z hz
    rw[afF,aeval_eq_eval,Function.comp_apply,aoh (aca.mpr ha),he _ hz]
  · simpa using card_pos.mpr ht
  · exact pIF hm h₀ hr hd hvar ha hi
     (by intro z _ i hi';simp[an8,hi'.not_ge]) hs hb hw hdeg hR
  simpa only[Nat.cast_ofNat] using h₀.curve hl hvar hchar hs hb hw hr (by omega) (by omega)
 have hf:MvPolynomial.X 3∈B₀.frame E 1 3:=by
  rw[B₀.azZ,hs.first,hs.second]
  exact⟨abo.var _,abo.var _⟩
 have hh:=hm.aCA hscene (aCv hm.prime (ha.silent hi)) hf
 simpa[an8,hi.not_ge] using hh
end aae
end aaa
end
end
end f3k
end
section
set_option backward.isDefEq.respectTransparency false
namespace tJI
theorem tSG{a b:ℚ}{m v r:ℕ}(ha:0<a)
  (ha':a≤1982000)(hm:a≤247*m)
  (hv:75≤v)(hr:77750≤r)(hlo:3940*a<b)(hhi:b≤5780*a):
  ∃n c k j:ℕ,2*n≤k*v∧k+j≤r∧j≤37000∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/100∧(n:ℚ)*b+1<99*c*(n:ℚ)^2/200):=by
 refine⟨2886000,min m 28860,76960,750,by omega,by omega,by decide,
  min_le_left _ _,by omega,?_,?_⟩
 · push_cast
   linarith only[ha,hlo]
 right
 refine⟨by omega,?_⟩
 rcases le_total m 28860 with h|h
 · have hp:(1:ℚ)≤ m:=by
    have:m≠0:=by
     intro he
     rw[he] at hm
     norm_num at hm
     exact(not_lt_of_ge hm) ha
    exact_mod_cast (show 1≤ m by omega)
   rw[min_eq_left h]
   push_cast
   linarith only[hm,hhi,hp]
 rw[min_eq_right h]
 push_cast
 linarith only[ha',hhi]
def aNd(v:ℕ):ℕ:=if v=75 then 77915 else 79108
def span(v:ℕ):ℕ:=if v=75 then 5780 else 3940
def ae6(v:ℕ):ℕ:=if v=75 then 6027244250 else 6139442687
theorem tSH{v s:ℕ}(h:s≤196):
  75359*s≤(aNd v-75359)*span v∧77750≤aNd v∧aNd v≤91673:=by
 unfold aNd span
 split<;>omega
theorem a4T{c hHi v t:ℕ}(hc:c≤117765)(hv:hHi≤75359)
  (hp:c*hHi+117765≤7732000000)(ht:t≤1510):
  49000*c+117765≤ae6 v∧aNd v*hHi+c*t+117765≤ae6 v:=by
 have ht':c*t≤c*1510:=Nat.mul_le_mul_left c ht
 unfold ae6 aNd
 split
 · by_cases h:c≤103000
   · omega
   have hs:hHi≤75066:=by
    by_contra! h'
    have:103001*75067≤c*hHi:=Nat.mul_le_mul (by omega) (by omega)
    omega
   omega
 omega
theorem agx{u:ℕ}:
  ae6 (2*u-5)=if u=40 then 6027244250 else 6139442687:=by
 unfold ae6
 split_ifs<;>omega
end tJI
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
def nfA(v r:ℕ)(a b:ℚ):Prop:=
 tSF v r a b∨(75≤v∧77750≤r∧3940*a<b∧b≤5780*a)
theorem tSL{a b:ℚ}{m:ℕ}
  (ha:0<a)(ha':a≤1982000)(hm:a≤247*m)
  (hb:40000≤b)(hx:nfA v r a b):
  ∃n c k j:ℕ,2*n≤k*v∧k+j≤r∧j≤37000∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/100∧(n:ℚ)*b+1<99*c*(n:ℚ)^2/200):=by
 rcases hx with h|⟨hv,hr,hlo,hhi⟩
 · exact tSI ha ha' hm hb h
 exact tJI.tSG ha ha' hm hv hr hlo hhi
theorem tSJ[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:avf B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤247)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤1982000)
  (hz:40000≤affineDegree P)(hx:nfA v r (affineDegree I) (affineDegree P))
  (hs:v≤ s):Tangent D P:=by
 have he:=Projection.aoV hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.apw hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤247*p.totalDegree:=by
  apply(pID hd hr hm (Projection.independent hp₁ (Projection.apj _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  tSL (affineDegree_pos hi.ne_top) ha hbound hz hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.agd
  exact agq h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=dQs h.prime h.dim_eq (h.agI z hz) n
 have abw:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (hOX hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (pIC hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at abw
 norm_num[Nat.factorial] at abw
 rw[←hp'] at abw
 have hrank:=((Nat.cast_le.mpr (Projection.aoU P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt abw
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=hOZ hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have ad3:af2 B s v L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*v:=hn
  constructor
  · rw[h.boX.first]
    exact abo.acJ (by omega)
  rw[h.boX.second]
  have hcap:abo (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   agO (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*v by omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change abo Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact abo.const _
  intro i
  change abo Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact abo.var _
 have hc':af1 D P j₁ L:=h.agJ ad3 (t:=1) (by decide) (by omega)
  (fun z hz=>afF.mpr (h.agI z hz L hg)) hc.afs hc.deriv
 apply dQq hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'
end aaa.Trace
end
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
open Trace in
theorem Trace.tJK[CharP E 2130706433]{c₀:ℕ}(h:Trace B₀ D T j₀ l s v₀ c₀)
  {i:Coord}(hjet:afR f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.agK≤75359)
  (hs:v₀≤ s)(hv:25≤v₀)(hq:77250≤c₀∧c₀≤91723)
  (hs':75359*s≤(c₀-75359)*tJI.span v₀)
  (hspan:∀a b:ℚ,b≤(tJI.span v₀:ℚ)*a→nfA v₀ c₀ a b)(hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1982000)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤247)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.check d b ι u n r.x∉G):
  M.check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.aay
 have h':b.d≤r.x:=by omega
 have hfee:af2 B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hc:=aeH.aga h₁ h₂ hreg
 have hc':=hr.af7.1
 generalize hδ:(18836:ℕ)=δ at hc' hb
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega
 have hlen:(c₀-75359)*t<2130706433:=by
  have ht₀:t≤37236:=by unfold t;omega
  exact lt_of_le_of_lt (Nat.mul_le_mul (show c₀-75359≤17000 by omega) ht₀) (by decide)
 have hw:r.wt b.d≤75359*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 have hstill:af1 (M.differential d) D ((c₀-75359)*t) H:=
  h.agJ hfee ht' (by
   have he:75359*t+(c₀-75359)*t=t*c₀:=by
    rw[←Nat.add_mul,Nat.add_sub_of_le (show 75359≤c₀ by omega),Nat.mul_comm]
   rw[←he]
   exact Nat.add_le_add_right hw _) (hjet.check hreg h₀ b hδ (by omega) hn)
   (fun z hz=>Tangent.agM (hreg z hz).acz _) hc.deriv
 have htotal:0<(c₀-75359)*t:=Nat.mul_pos (by omega) ht'
 refine⟨by simpa using hstill 0 htotal,?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.pIE hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
 by_cases hmid:affineDegree D≤(tJI.span v₀:ℚ)*affineDegree G
 · exact h.tSJ hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) (hspan _ _ hmid) hs
 refine dQq hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have ad3:H.totalDegree≤(c₀-75359)*t*tJI.span v₀:=by
  have hh:=hfee.first
  rw[h.boX.first] at hh
  exact(acP hh).trans ((Nat.mul_le_mul_right s hw).trans (by
   have hbudget:=Nat.mul_le_mul_right t hs'
   rw[Nat.mul_right_comm 75359 s,Nat.mul_right_comm (c₀-75359) (tJI.span v₀)] at hbudget
   exact hbudget))
 calc
  _≤(((c₀-75359)*t*tJI.span v₀:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ad3) (affineDegree_nonneg _)
  _=(((c₀-75359)*t:ℕ):ℚ)*((tJI.span v₀:ℚ)*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)
end aaa
end
noncomputable section
namespace aaa.Trace
def tJO:=tJI.aNd
def tJM(v:ℕ)(_:Bool):=tJI.ae6 v-117765
def tJN(v:ℕ)(_:Bool):=tJI.ae6 v
theorem tJP(v:ℕ):77250≤tJO v∧tJO v≤91723:=by
 unfold tJO tJI.aNd
 split<;>decide
theorem tJQ{v s:ℕ}(hb:55≤v∧v<97)(hs:s≤196):
  75359*s≤(tJO v-75359)*tJI.span v ∧
  ∀a b:ℚ,b≤(tJI.span v:ℚ)*a→nfA v (tJO v) a b:=by
 obtain⟨hc,hu,hh⟩:=tJI.tSH (v:=v) hs
 refine⟨hc,?_⟩
 intro a b he
 by_cases h:b≤3940*a
 · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨hb.1,hu,h⟩)))))
 by_cases hv:v=75
 · exact .inr ⟨hv.ge,hu,lt_of_not_ge h,by simpa[tJI.span,hv] using he⟩
 exact(h (by simpa[tJI.span,hv] using he)).elim
theorem tJT(v:ℕ)(cut:Bool){r:aeQ}{l:ℕ}
  (hc:r.c+1≤117765)(hm:r.agK≤75359)
  (hprod:(r.c+1)*r.agK+117765≤7732000000):
  ((r.c+1:ℚ)/l)*(49000/l)≤(tJM v cut)/(l:ℚ)^2 ∧
  ((tJO v)/(l:ℚ))*(r.agK/l)+((r.c+1:ℚ)/l)*((Shadow.tSK cut:ℚ)/l) ≤
   (tJM v cut)/(l:ℚ)^2 ∧
  (tJM v cut)/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤(tJN v cut)/(l:ℚ)^2:=by
 have ht:Shadow.tSK cut≤1510:=by unfold Shadow.tSK;split<;>decide
 obtain⟨ha,hb⟩:=tJI.a4T (v:=v) hc hm hprod ht
 have h₁:(r.c+1)*49000≤tJM v cut:=by unfold tJM;omega
 have h₂:tJO v*r.agK+(r.c+1)*Shadow.tSK cut≤tJM v cut:=by
  unfold tJO tJM
  omega
 have h₃:tJM v cut+(r.c+1)*1≤tJN v cut:=by
  unfold tJM tJN
  omega
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 · exact_mod_cast h₁
 · exact_mod_cast h₂
 · exact_mod_cast h₃
end aaa.Trace
end
end
end
section
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
section
/-! An exact filtration by successive powers of one factor.
Multiplication identifies each kernel with the next residual space. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
def extract(F:MvPolynomial Coord E)(V:Submodule E (MvPolynomial Coord E)):=
 V.comap (LinearMap.mul E _ F)
theorem aDC:G∈extract F V↔F*G∈V:=Iff.rfl
theorem aDj(F G:MvPolynomial Coord E)(V:Submodule E (MvPolynomial Coord E)):
  extract G (extract F V)=extract (F*G) V:=by
 ext H
 rw[aDC,aDC,aDC,mul_assoc]
theorem aDi(hF:F≠0)(hV:V≤flat.frame E a w):
  extract F V≤flat.frame E a w:=
 fun _ h=>aCg (hV (aDC.mp h)) hF
theorem aDh(hF:F≠0)(hV:∀p∈V,F∣p):
  finrank E (extract F V)=finrank E V:=by
 have hh:(extract F V).map (LinearMap.mul E _ F)=V:=by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact hq
  intro hp
  obtain⟨q,rfl⟩:=hV _ hp
  exact⟨q,hp,rfl⟩
 have he:=(Submodule.equivMapOfInjective (LinearMap.mul E _ F)
  (fun _ _ he=>mul_left_cancel₀ hF he) (extract F V)).finrank_eq
 rwa[hh] at he
theorem aDk(V:Submodule E (MvPolynomial Coord E)):extract 1 V=V:=by
 ext F
 rw[aDC,one_mul]
theorem aDl[FiniteDimensional E V](hH:H≠0):
  Box.aBu (Ideal.span {H}) V+finrank E (extract H V)=finrank E V:=by
 have hh:V⊓LinearMap.ker (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap =
   (extract H V).map (LinearMap.mul E _ H):=by
  ext p
  rw[Submodule.mem_inf,LinearMap.mem_ker]
  change p∈V∧Ideal.Quotient.mk _ p=0↔_
  rw[Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨hp,q,rfl⟩
    exact⟨q,hp,rfl⟩
  rintro ⟨q,hq,rfl⟩
  exact⟨hq,q,rfl⟩
 have hs:=azM (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap V
 rw[hh,(Submodule.equivMapOfInjective (LinearMap.mul E _ H)
  (fun _ _ he=>mul_left_cancel₀ hH he) _).finrank_eq.symm] at hs
 exact hs
theorem aDm(hV:V≤flat.frame E a w)(hH:H≠0)(hF:F≠0)
  (hdiv:∀p∈V,F∣p)(j:ℕ):
  (∑i∈range j,Box.aBu (Ideal.span {H}) (extract (F*H^i) V)) +
   finrank E (extract (F*H^j) V)=finrank E V:=by
 induction j with
 | zero=>rw[range_zero,sum_empty,zero_add,pow_zero,mul_one,aDh hF hdiv]
 | succ j ih=>
  have _:=Submodule.finiteDimensional_of_le
   (aDi (mul_ne_zero hF (pow_ne_zero j hH)) hV)
  rw[sum_range_succ,add_assoc,pow_succ,←mul_assoc,←aDj (F*H^j) H,aDl hH]
  exact ih
end aaa.aeP
end
end
section
/-! The residual box after removing the prescribed powers
and the tested factor. Empty boxes have zero rank. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
def aDc(a w c d:ℕ):=
 if c≤a∧d≤w then flat.count (a-c) (w-d) else 0
theorem aDv(h:F≠0)(n:ℕ):idx (F^n)=n*idx F:=by
 induction n with
 | zero=>
  rw[pow_zero,zero_mul]
  exact Nat.eq_zero_of_le_zero (agS.mpr abo.one)
 | succ n ih=>
  rw[pow_succ,Nat.succ_mul,idx,aia _ (pow_ne_zero _ h) h]
  exact congrArg (· + idx F) ih
structure Envelope(V:Submodule E (MvPolynomial Coord E))
  (a w c d:ℕ):Prop where
 frame:V≤flat.frame E (a-c) (w-d)
 fit:V≠ ⊥ → c≤a∧d≤w
namespace Envelope
theorem rank(h:Envelope V a w r t):finrank E V≤aDc a w r t:=by
 unfold aDc
 split
 · exact(Submodule.finrank_mono h.frame).trans_eq (flat.azT _ _ _)
 rename_i he
 have hh:V= ⊥ := Classical.byContradiction (fun hn=>he (h.fit hn))
 rw[hh,finrank_bot]
theorem aDF(hV:V≤flat.frame E a w)(hF:F≠0)
  (hr:r≤F.totalDegree)(ht:t≤ idx F):
  Envelope (extract F V) a w r t:=by
 have h₀ {G:MvPolynomial Coord E} (hg:G∈extract F V) (hG:G≠0):
   r≤a∧t≤w∧G∈flat.frame E (a-r) (w-t):=by
  have hh:=aCi.mp (hV (aDC.mp hg))
  rw[totalDegree_mul_of_isDomain hF hG,idx,aia _ hF hG] at hh
  rw[aCi]
  unfold idx at *
  omega
 refine⟨fun G hg=> ?_,fun hn=> ?_⟩
 · by_cases hG:G=0
   · rw[hG];exact Submodule.zero_mem _
   exact(h₀ hg hG).2.2
 by_contra h
 apply hn
 apply eq_bot_iff.mpr
 intro G hg
 apply(Submodule.mem_bot _).mpr
 by_contra hG
 exact h ⟨(h₀ hg hG).1,(h₀ hg hG).2.1⟩
end Envelope
def residual(D H:MvPolynomial Coord E)(V:Submodule E (MvPolynomial Coord E))
  (j z i:ℕ):=extract (D^(j-z)*H^i) V
theorem aDf(hV:V≤flat.frame E a w)
  (hp:aB4 D T y a w r t z)(h:TypeCap H b u)(j i:ℕ):
  Envelope (residual D H V j z i) a w ((j-z)*r+i*b) ((j-z)*t+i*u):=by
 have hd:=pow_ne_zero (j-z) hp.ne
 have hh:=pow_ne_zero i h.prime.ne_zero
 refine Envelope.aDF hV (mul_ne_zero hd hh) ?_ ?_
 · rw[totalDegree_mul_of_isDomain hd hh,aDH hp.ne,aDH h.prime.ne_zero,h.degree]
   exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp.degree) _
 change _≤weightedTotalDegree Fin.val (D^(j-z)*H^i)
 rw[aia _ hd hh,←idx,←idx,aDv hp.ne,aDv h.prime.ne_zero,h.index]
 exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp.index) _
end aaa.aeP
end
end
section
/-! A physical layer has high ambient contact at the initial
points. Passing to a complementary factor preserves this contact before
we remove its own powers. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
structure aCN(T:Finset J) (y:J→ Coord→E) (a w j:ℕ)
  (V:Submodule E (MvPolynomial Coord E)):Prop where
 cap:V≤flat.frame E a w
 adO:∀F∈V,∀x∈T,F∈afE (y x) j
def aDR(a w b u r t z j:ℕ):=aDc a w ((j-z)*r+j*b) ((j-z)*t+j*u)
def aDG(H D:MvPolynomial Coord E)(V:Submodule E (MvPolynomial Coord E))
  (j z i:ℕ):=Box.aBu (Ideal.span {H}) (residual D H V j z i)
/-- The smallest degree in a window controls the number of factors
    that can be removed, including the prior powers already extracted. -/
def aDe(a r z L:ℕ):=(a+z*r)/(L+r)+1
namespace aCN
variable(h:aCN T y a w j V)(hp:aB4 D T y a w r t z)
 (hH:TypeCap H b u)
include h
theorem small(h₀:j>a)(ht:T.Nonempty):V= ⊥ := by
 apply eq_bot_iff.mpr
 intro F hF
 apply(Submodule.mem_bot _).mpr
 by_contra hn
 obtain⟨x,hx⟩:=ht
 obtain⟨n,he⟩:=Exact.aAQ (y x) hn
 exact h₀.not_ge (((he.order.mp (h.adO _ hF _ hx)).trans he.upper).trans
  (aCi.mp (h.cap hF)).1)
include hp hH
theorem rank:
  finrank E V≤aDR a w b u r t z j + ∑i∈range j,aDG H D V j z i:=by
 have he:=aDm h.cap hH.prime.ne_zero (pow_ne_zero (j-z) hp.ne)
  (fun F hF=>hp.divides (h.cap hF) (h.adO F hF)) j
 rw[←he,add_comm]
 exact Nat.add_le_add_right (aDf h.cap hp hH j j).rank _
theorem aDK{L:ℕ}(hl:0<L)(hb:L≤b):
  finrank E V≤aDR a w b u r t z j +
   ∑i∈range (min j (aDe a r z L)),aDG H D V j z i:=by
 let R:=aDe a r z L
 by_cases hj:j≤R
 · rw[min_eq_left hj]
   exact h.rank hp hH
 have hs:a+z*r<R*(L+r):=by
  rw[show R=(a+z*r)/(L+r)+1 from rfl]
  exact(Nat.div_lt_iff_lt_mul (show 0<L+r by omega)).mp (by omega)
 have hj':R≤j:=by omega
 have h₁:=Nat.mul_le_mul_right r (show R≤j-z+z by omega)
 rw[Nat.add_mul] at h₁
 rw[Nat.mul_add] at hs
 have h₂:=Nat.mul_le_mul_left R hb
 have hbad:¬ ((j-z)*r+R*b≤a∧(j-z)*t+R*u≤w):=by omega
 have hzero:=(aDf h.cap hp hH j R).rank
 rw[aDc,if_neg hbad] at hzero
 have he:=aDm h.cap hH.prime.ne_zero (pow_ne_zero (j-z) hp.ne)
  (fun F hF=>hp.divides (h.cap hF) (h.adO F hF)) R
 rw[min_eq_right hj',←he,add_comm]
 exact Nat.add_le_add_right (hzero.trans (Nat.zero_le _)) _
theorem forced(hc:IsRelPrime D H)(hf:∀p∈V,H^j∣p):
  finrank E V≤aDR a w b u r t z j:=by
 have he:∀p∈V,D^(j-z)*H^j∣p:=
  fun p hp'=>hc.pow.mul_dvd (hp.divides (h.cap hp') (h.adO p hp')) (hf p hp')
 rw[←aDh (mul_ne_zero (pow_ne_zero (j-z) hp.ne)
  (pow_ne_zero j hH.prime.ne_zero)) he]
 exact(aDf h.cap hp hH j j).rank
omit hH hp in
theorem aDP(hS:S⊆T)
  (hd:∀x∈S,eval (y x) D≠0)
  (he:∀x∈S,Exact (y x) H (e x))
  (hF:F∈residual D H V j z i) (x)(hx:x∈S):
  F∈afE (y x) (j-i*e x):=by
 have hr:=((Exact.absent (hd x hx)).pow (j-z)).mul ((he _ hx).pow i)
 rw[mul_zero,zero_add] at hr
 exact hr.divide (h.adO _ (aDC.mp hF) _ (hS hx))
end aCN
end aaa.aeP
end
end
section
/-! Normalize the leading and mixed coefficients by the tile
scale. A factor of 720 clears the numerical denominators. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{l:ℕ}
def aD7(B:Box Coord)(l b u:ℕ):ℚ:=
 720*volume B.a B.b b u/(l:ℚ)^3
def charge(B:Box Coord)(l b u a w:ℕ):ℚ:=
 720*mixed B.a B.b b u a w/(l:ℚ)^2
theorem aCZ(B:Box Coord)(l b u a w r t:ℕ):
  charge B l b u (a+r) (w+t)=charge B l b u a w+charge B l b u r t:=by
 unfold charge mixed
 push_cast
 ring
theorem charge_mul(B:Box Coord)(l b u i a w:ℕ):
  charge B l b u (i*a) (i*w)=i*charge B l b u a w:=by
 unfold charge mixed
 push_cast
 ring
theorem aC2(hB:Room B)(l b u a w:ℕ):0≤charge B l b u a w:=by
 have hh:(B.b:ℚ)≤B.a:=by exact_mod_cast hB.flat.le
 unfold charge mixed
 apply div_nonneg _ (sq_nonneg _)
 apply mul_nonneg (by norm_num)
 apply div_nonneg _ (by norm_num)
 apply mul_nonneg _ (by positivity)
 have h₁:=mul_le_mul_of_nonneg_left hh (show 0≤(u:ℚ)*w by positivity)
 linarith only[h₁,(show 0≤(u:ℚ)*w*B.b by positivity),
  (show 0≤(u:ℚ)*a*B.b by positivity),(show 0≤(w:ℚ)*b*B.b by positivity)]
theorem charge_mono(hB:Room B)(l b u:ℕ)(ha:a≤r)(hw:w≤t):
  charge B l b u a w≤charge B l b u r t:=by
 have he:=aCZ B l b u a w (r-a) (t-w)
 rw[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at he
 exact(le_add_of_nonneg_right (aC2 hB _ _ _ _ _)).trans_eq he.symm
theorem aC0(hB:Room B)(l:ℕ)
  (ha:(j-z)*r+i*b≤a)(hw:(j-z)*t+i*u≤w):
  charge B l b u (a-((j-z)*r+i*b)+3) (w-((j-z)*t+i*u)+3) ≤
   charge B l b u (a+3) (w+3)+z*charge B l b u r t -
   i*charge B l b u b u-j*charge B l b u r t:=by
 have hh:=aCZ B l b u ((j-z)*r+i*b) ((j-z)*t+i*u)
  (a-((j-z)*r+i*b)+3) (w-((j-z)*t+i*u)+3)
 rw[←add_assoc,←add_assoc,Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,
  aCZ B l b u ((j-z)*r),charge_mul,charge_mul] at hh
 have hz:(j:ℚ)≤((j-z:ℕ):ℚ)+z:=by exact_mod_cast (show j≤j-z+z by omega)
 linarith only[hh,mul_le_mul_of_nonneg_right hz (aC2 hB l b u r t)]
theorem aDN(hl:0<l)(B:Box Coord)(b u a w:ℕ)(f:ℚ):
  2*(f/(l:ℚ)^2)*(mixed B.a B.b b u a w/2)=(f/720)*charge B l b u a w:=by
 unfold charge
 ring
end aaa.aeP
end
end
section
/-! A scalar chart with rational slope s/20. Only the tile scale depends on the denominator. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{s:ℚ}{l:ℕ}
def ajQ(u:ℕ):=2*u-5
def aDT(b u:ℕ):=max (33*ajQ u/20) (2*(b-1))
def ajL(b u:ℕ):=max (33*ajQ u) (40*(b-1))
def aC5(b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=ajQ u
 ((6*b-11*u)*20*v+18*u*s)*v^2
def aC6(b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=ajQ u
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)
structure Gauge(B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 speed:af0 B l (aDT b u) (ajQ u)
 scale:l≤49584
 auB:3∣l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*ajQ u
 low:3≤u
 high:b≤251
namespace Gauge
variable(h:Gauge B b u l s)
include h
theorem band(hH:TypeCap H b u)(hi:3∈H.vars):
  aB3 B H b u (aDT b u) (ajQ u) l:=
 ⟨hH.model h.toRoom,hi,h.high,h.speed,h.scale,h.auB,le_max_right ..,
  by have:=h.low;unfold ajQ;omega⟩
theorem volume_eq:aD7 B l b u=aC5 b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold aD7 aae.volume aC5
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
theorem aDD(a w:ℕ):charge B l b u a w=aC6 b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed aC6
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
end Gauge
theorem gauge{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hv:33*(ajQ u:ℚ)≤ s)(hs:40*((b-1:ℕ):ℚ)≤ s)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,Gauge B b u l s:=by
 have h₁:33*(l*ajQ u)≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
  exact_mod_cast (show 33*((l:ℚ)*ajQ u)≤(j:ℚ) by linarith only[hh,he])
 have h₂:40*(l*(b-1))≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
  exact_mod_cast (show 40*((l:ℚ)*((b-1:ℕ):ℚ))≤(j:ℚ) by linarith only[hh,he])
 have hv':0<ajQ u:=by unfold ajQ;omega
 have hp:0<l*ajQ u:=by positivity
 have hm:120*l*ajQ u<6*j:=by rw[mul_assoc];omega
 have hn:6*(20*l*ajQ u)=120*l*ajQ u:=by ring
 have hd:6*(20*l*ajQ u)≤6*j:=hn.le.trans hm.le
 have hq:120*l*aDT b u≤6*j:=by
  unfold aDT
  rw[mul_max_of_nonneg _ _ (show 0≤120*l by omega)]
  refine max_le ?_ ?_
  · have h₃:20*(33*ajQ u/20)≤33*ajQ u:=by omega
    have h₄:=Nat.mul_le_mul_left l h₃
    rw[show 120*l*(33*ajQ u/20)=6*(l*(20*(33*ajQ u/20))) by ring]
    rw[show l*(33*ajQ u)=33*(l*ajQ u) by ring] at h₄
    omega
  rw[show 120*l*(2*(b-1))=240*(l*(b-1)) by ring]
  omega
 have h₀:=standard (show 0<20*l*ajQ u by positivity) hd
 refine⟨aox _ _ (by positivity) hd,120*l,
  ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
  ⟨h₀.first,h₀.second,by positivity,by unfold aDT;omega,hv',hq,hn.ge⟩,
  by omega,by omega,?_,hn,hu,hb⟩
 change ((6*j:ℕ):ℚ)*20=((120*l:ℕ):ℚ)*s
 push_cast
 linarith only[he]
end aaa.aeP
end
end
section
/-! Rescaling the moving-part inequality and the error estimate.
No rounding is needed in the algebraic part of the proof. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{f h M g l τ X₀ S₀ Y₀ ε κ:ℚ}
def aqf(x:ℚ):=(max 0 x)^3
theorem aDa(x:ℚ):0≤aqf x:=pow_nonneg (le_max_left ..) _
theorem aC9{x y:ℚ}(h:x≤y):aqf x≤aqf y:=
 pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl h) _
theorem aDb(hc:0≤C)(x:ℚ):aqf (C*x)=C^3*aqf x:=by
 unfold aqf
 rw[←mul_pow,mul_max_of_nonneg _ _ hc,mul_zero]
theorem aC7(hl:0<l)(hf:0<f)
  (hh:27*(h/6)^2*g*(2*(f/l^2))^3≤(max 0 ((f/720)*M+(f/720)*ε-S₀))^3):
  6*720*(720*h/l^3)^2*g≤aqf (M+ε-(720/f)*S₀):=by
 apply le_of_mul_le_mul_left _ (show 0<(f/720)^3 by positivity)
 rw[←aDb (by positivity)]
 rw[show f/720*(M+ε-720/f*S₀)=f/720*M+f/720*ε-S₀ by field_simp<;>ring]
 apply le_trans _ hh
 exact le_of_eq (by field_simp<;>ring)
theorem aC8(hl:0<l)(hf:0<f)
  (hτ:0≤τ)(hy:0≤Y₀)
  (hs:S₀≤(f/720)*M)
  (hε:117765*Y₀*τ*M≤ε^2*f):
  2*(117765/l*(τ/l))*(Y₀*l^2/(2*720))*S₀≤((f/720)*ε)^2:=by
 calc
  _≤2*(117765/l*(τ/l))*(Y₀*l^2/(2*720))*((f/720)*M):=
   mul_le_mul_of_nonneg_left hs (by positivity)
  _=f/720^2*(117765*Y₀*τ*M):=by field_simp<;>ring
  _≤f/720^2*(ε^2*f):=mul_le_mul_of_nonneg_left hε (by positivity)
  _=_:=by ring
theorem aC1{l:ℕ}(hl:0<l)
  (hy:charge B l b u a w≤Y₀):
  mixed B.a B.b b u a w/2≤Y₀*(l:ℚ)^2/(2*720):=by
 unfold charge at hy
 have hh:=(div_le_iff₀ (by positivity:0<(l:ℚ)^2)).mp hy
 linarith only[hh]
end aaa.aeP
end
end
section
/-! The multiplicity budget and the maximum error allowed for
the moving part, uniform over all residual layers. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{l:ℕ}{f τ Y₀ ε κ:ℚ}
structure aCP(B:Box Coord) (H:MvPolynomial Coord E) (b u l:ℕ)
  (T:Finset J)(y:J→ Coord→E)(e:J→ℕ)(f κ:ℚ):Prop where
 model:Model B H b u
 aeX:Accessible (Ideal.span {H})
 sep:pderiv 3 H≠0
 scale:0<l
 agx:0<f
 aCF:B.aeS H T y e (f/(l:ℚ)^2) (117765/(l:ℚ))
 orders:∀x∈T,Exact (y x) H (e x)
 positive:∀x∈T,0<e x
 top:charge B l b u b u≤κ
structure aCM(B:Box Coord) (b u l a w:ℕ) (N:ℕ) (f κ ε:ℚ):Prop where
 pos:0<ε
 aEe:∃τ:ℚ,0≤τ∧((a+3:ℕ):ℚ)≤(τ/l)*B.a∧((w+3:ℕ):ℚ)≤(τ/l)*B.b ∧
  117765*charge B l b u (a+3) (w+3)*τ*min ((720/f)*N+κ/2) (2*((720/f)*N)+κ/6)≤ε^2*f
namespace aCP
variable(h:aCP B H b u l T y e f κ)
include h
theorem singular:((∑x∈T,(e x-1)*e x:ℕ):ℚ)≤(f/720)*κ:=by
 have hf:=B.azZ.mp h.model.frame
 have hf':pderiv 3 H∈B.frame E b u:=B.azZ.mpr
  ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩
 have hh:=h.aCF.proper (v:=fun x=>e x-1) (afh h.sep) hf' (h.model.cost b u)
  (fun x hx=>Ideal.mem_sup_right (Box.aBk 3 (h.aCF.orders x hx)))
 rw[aDN h.scale] at hh
 exact hh.trans (mul_le_mul_of_nonneg_left h.top (div_nonneg h.agx.le (by norm_num)))
theorem total:((∑x∈T,e x:ℕ):ℚ)≤T.card+(f/720)*κ/2:=by
 linarith only[Box.aBZ e T,h.singular]
theorem aEc:((∑x∈T,e x:ℕ):ℚ)≤(f/720) *
  min ((720/f)*T.card+κ/2) (2*((720/f)*T.card)+κ/6):=by
 have hf:=h.agx
 have one:f/720*(720/f)=1:=by field_simp
 have hi (n:ℕ):6*n≤(n-1)*n+12:=by
  by_cases he:n≤3
  · interval_cases n<;>decide
  have hn:(n-1)*n+n=n*n:=by
   rw[←Nat.succ_mul,show Nat.succ (n-1)=n by omega]
  nlinarith
 have hn:=Finset.sum_le_sum (s:=T) (fun x _=>hi (e x))
 rw[←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hn
 have hr:6*((∑x∈T,e x:ℕ):ℚ) ≤
   ((∑x∈T,(e x-1)*e x:ℕ):ℚ)+T.card*12:=by exact_mod_cast hn
 rw[mul_min_of_nonneg _ _ (show 0≤f/720 by positivity)]
 refine le_min ?_ ?_
 · rw[mul_add,←mul_assoc,one,one_mul]
   linarith only[h.total]
 rw[mul_add,mul_left_comm (f/720) 2,←mul_assoc (f/720) (720/f),one,one_mul]
 linarith only[hr,h.singular]
theorem error(hm:aCM B b u l a w T.card f κ ε):
  ∃L:ℚ,0≤L∧((a+3:ℕ):ℚ)≤L*B.a∧((w+3:ℕ):ℚ)≤L*B.b ∧
   2*(117765/l*L)*(charge B l b u (a+3) (w+3)*(l:ℚ)^2/(2*720))*((∑x∈T,e x:ℕ):ℚ) ≤
   ((f/720)*ε)^2:=by
 obtain⟨τ,hτ,h₁,h₂,hε⟩:=hm.aEe
 exact⟨τ/l,div_nonneg hτ (Nat.cast_nonneg _),h₁,h₂,
  aC8 (Nat.cast_pos.mpr h.scale) h.agx hτ
   (aC2 h.model.agE _ _ _ _ _) h.aEc hε⟩
end aCP
end aaa.aeP
end
end
section
/-! The normalized positive-part cube bounds the rank surviving
each power of the tested factor. A missing box contributes zero. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{l a₀ w₀:ℕ}{f τ Y₀ ε κ:ℚ}{v:J→ℕ}
namespace aCP
variable(h:aCP B H b u l S y e f κ)
include h
theorem bound[Infinite E](hm:aCM B b u l a w S.card f κ ε)
  (ha:a₀≤a)(hw:w₀≤w)(hV:V≤flat.frame E a₀ w₀)
  (hv:∀F∈V,∀x∈S,F∈afE (y x) (v x)):
  6*720*(aD7 B l b u)^2*Box.aBu (Ideal.span {H}) V ≤
   aqf (charge B l b u (a₀+3) (w₀+3)+ε -
    (720/f)*((∑x∈S,v x*e x:ℕ):ℚ)):=by
 obtain⟨L,hL,h₁,h₂,h₃⟩:=h.error hm
 have ha':=Nat.add_le_add_right ha 3
 have hw':=Nat.add_le_add_right hw 3
 rw[←aCa h.model.agE.toStandard] at hV
 have he:=h.aCF.bound h.aeX hV (h.model.cost _ _) (h.model.cost _ _)
  (aC1 h.scale (charge_mono h.model.agE _ _ _ ha' hw'))
  hL ((Nat.cast_le.mpr ha').trans h₁) ((Nat.cast_le.mpr hw').trans h₂)
  (mul_pos (div_pos h.agx (by norm_num)) hm.pos) h₃
  (v:=v) (fun F hF x hx=>Ideal.mem_sup_right (hv F hF x hx))
 rw[h.model.leading,aDN h.scale] at he
 exact aC7 (Nat.cast_pos.mpr h.scale) h.agx he
theorem aDO[Infinite E](hm:aCM B b u l a w S.card f κ ε)
  (hp:aB4 D T y a w r t z)(hV:aCN T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)(i:ℕ):
  6*720*(aD7 B l b u)^2*aDG H D V j z i ≤
   aqf (charge B l b u (a+3) (w+3)+ε+z*charge B l b u r t -
    i*charge B l b u b u-j*charge B l b u r t -
    (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
 have hH:TypeCap H b u:=by
  have h₁:=h.model.degree
  have h₂:=h.model.index
  rw[h.model.agE.first,aCu] at h₁
  rw[h.model.agE.second] at h₂
  exact⟨h.model.prime,h₁,h₂⟩
 have hh:=aDf hV.cap hp hH j i
 by_cases h₀:residual D H V j z i= ⊥
 · rw[aDG,h₀,Box.aBu,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact aDa _
 have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*e x) (fun F hF x hx=>hV.aDP hS hd h.orders hF _ hx)
 refine h₁.trans (aC9 (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 linarith only[aC0 h.model.agE l ha hw]
end aCP
end aaa.aeP
end
end
section
/-! A supporting-plane proof of both convexity estimates.
The second permits the numerical checks on an interval to use only
its two endpoints. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{p x₀ x₁ x₂ c d g h s:ℚ}
theorem aD9(hp:0≤p)(x:ℚ):
  3*p^2*x-2*p^3≤aqf x:=by
 unfold aqf
 rcases le_total x 0 with hx|hx
 · rw[max_eq_left hx,zero_pow (by decide:3≠0)]
   exact sub_nonpos_of_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans
    (by positivity))
 rw[max_eq_right hx]
 have hh:0≤(x-p)^2*(x+2*p):=by positivity
 linarith only[hh]
theorem aC3(x:ℚ):
  3*(max 0 x)^2*x-2*(max 0 x)^3=aqf x:=by
 unfold aqf
 rcases le_total x 0 with hx|hx
 · rw[max_eq_left hx];ring
 rw[max_eq_right hx];ring
theorem aDw(h:J→ℚ)(T:Finset J)(x:ℚ)(he: ∑z∈T,h z=T.card*x):
  T.card*aqf x≤ ∑z∈T,aqf (h z):=by
 have hh:=sum_le_sum (s:=T) (fun z _=>aD9 (le_max_left 0 x) (h z))
 rw[sum_sub_distrib,←mul_sum,he,sum_const,nsmul_eq_mul] at hh
 rw[←aC3]
 exact(le_of_eq (by ring)).trans hh
def aDU(h x:ℚ):=aqf x/(6*720*h^2)
theorem aDY(h x:ℚ):0≤aDU h x:=
 div_nonneg (aDa _) (by positivity)
theorem aDX(hp:0≤p)(hh:0<h)(x:ℚ):
  3*p^2*x-2*p^3*h≤(6*720)*aDU h x:=by
 have he:=aD9 (mul_nonneg hp hh.le) x
 unfold aDU
 field_simp
 linarith only[he]
theorem aDW(hh:0<h)(x:ℚ):
  3*(max 0 x/h)^2*x-2*(max 0 x/h)^3*h=(6*720)*aDU h x:=by
 unfold aDU
 rw[←aC3]
 field_simp
theorem aDV(hc:0≤c)(hd:0≤d)
  (hh:0<h)(hg:0<g)(hs:0<s)
  (he:h=c*g+d*s)(hx:x₀=c*x₁+d*x₂):
  aDU h x₀≤c*aDU g x₁+d*aDU s x₂:=by
 let p:=max 0 x₀/h
 have hp:0≤p:=div_nonneg (le_max_left ..) hh.le
 have h₁:=mul_le_mul_of_nonneg_left (aDX hp hg x₁) hc
 have h₂:=mul_le_mul_of_nonneg_left (aDX hp hs x₂) hd
 have h₀:3*p^2*x₀-2*p^3*h=6*720*aDU h x₀:=aDW hh x₀
 have ht:3*p^2*x₀-2*p^3*h=3*p^2*(c*x₁+d*x₂)-2*p^3*(c*g+d*s):=by
  rw[←he,←hx]
 linarith only[ht,h₀,h₁,h₂]
end aaa.aeP
end
end
section
/-! Jensen's inequality over the sample multiplicities, before
summing over either of the layer indices. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{g h d k c p Z₀:ℚ}{l:ℕ}{f κ ε:ℚ}
def aDd(j i e:ℕ):ℚ:=(↑((j-i*e)*e:ℕ):ℚ)
def cell(h k c Z₀ d:ℚ)(e i j:ℕ):=
 aDU h (Z₀-i*k-j*c-d*aDd j i e)
theorem aCV(h k c Z₀ d:ℚ)(e i j:ℕ):0≤cell h k c Z₀ d e i j:=
 aDY _ _
theorem average(hh:0<h)
  (hg:6*720*h^2*g≤aqf (Z₀-i*k-j*c-p*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ))):
  S.card*g≤ ∑x∈S,cell h k c Z₀ (p*S.card) (e x) i j:=by
 have he: ∑x∈S,(Z₀-i*k-j*c-(p*S.card)*aDd j i (e x)) =
   S.card*(Z₀-i*k-j*c-p*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
  rw[sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  simp only[aDd,←Nat.cast_sum]
  ring
 have hj:=aDw _ _ _ he
 have h₀:=mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg S.card)
 unfold cell aDU
 rw[←sum_div,le_div_iff₀ (by positivity)]
 linarith only[h₀,hj]
def center(B:Box Coord)(l b u a w r t z:ℕ)(ε:ℚ):=
 charge B l b u (a+3) (w+3)+ε+z*charge B l b u r t
def density(f:ℚ)(n:ℕ):=(720/f)*n
theorem aCP.aCR[Infinite E]
  (h:aCP B H b u l S y e f κ)
  (hm:aCM B b u l a w S.card f κ ε)
  (hp:aB4 D T y a w r t z)(hV:aCN T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)
  (h₀:0<aD7 B l b u)(i:ℕ):
  (S.card:ℚ)*aDG H D V j z i ≤
   ∑x∈S,cell (aD7 B l b u) (charge B l b u b u) (charge B l b u r t)
    (center B l b u a w r t z ε) (density f S.card) (e x) i j:=
 average h₀ (h.aDO hm hp hV hS hd i)
theorem aCP.budget(h:aCP B H b u l S y e f κ):
  density f S.card*(∑x∈S,((e x:ℚ)-1)*e x)≤S.card*κ:=by
 have he:(∑x∈S,((e x:ℚ)-1)*e x)=((∑x∈S,(e x-1)*e x:ℕ):ℚ):=by
  rw[Nat.cast_sum]
  refine sum_congr rfl fun x hx=> ?_
  rw[Nat.cast_mul,Nat.cast_sub (h.positive x hx),Nat.cast_one]
 rw[he,density]
 have hf:=h.agx
 refine(mul_le_mul_of_nonneg_left h.singular (by positivity:0≤(720/f)*(S.card:ℚ))).trans ?_
 exact le_of_eq (by field_simp)
end aaa.aeP
end
end
section
/-! Reindex the triangular sum by the power removed and the
positive excess of the layer above this power. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{N:ℕ}{h k c Z₀ d:ℚ}
theorem aDM(F:ℕ→ℚ)(hi:i≤N):
  (∑j∈range N,if i<j+1 then F (j+1) else 0) =
   ∑x∈range (N-i),F (i+x+1):=by
 conv_lhs=>rw[←Nat.add_sub_of_le hi,sum_range_add]
 rw[sum_eq_zero,zero_add]
 · exact sum_congr rfl fun x _=>if_pos (by omega)
 intro j hj
 rw[mem_range] at hj
 exact if_neg (by omega)
theorem triangle(F:ℕ→ℕ→ℚ)(hF:∀i j,0≤F i j)(N:ℕ):
  (∑j∈range N, ∑i∈range (j+1),F i (j+1)) ≤
   ∑i∈range N, ∑x∈range N,F i (i+x+1):=by
 have hh (j) (hj:j∈range N):
   (∑i∈range (j+1),F i (j+1)) =
   ∑i∈range N,if i<j+1 then F i (j+1) else 0:=by
  rw[←sum_filter]
  have he:(range N).filter (fun i=>i<j+1)=range (j+1):=by
   ext i
   simp only[mem_filter,mem_range]
   rw[mem_range] at hj
   omega
  rw[he]
 rw[sum_congr rfl hh,sum_comm]
 refine sum_le_sum fun i hi=> ?_
 rw[aDM _ (le_of_lt (mem_range.mp hi))]
 exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
  (fun x _ _=>hF _ _)
theorem aEd(F:ℕ→ℕ→ℚ)(hF:∀i j,0≤F i j)
  (N R:ℕ)(hn:N≤144500):
  (∑j∈range N, ∑i∈range (min (j+1) R),F i (j+1)) ≤
   ∑i∈range R, ∑x∈range 144500,F i (i+x+1):=by
 have hh (j) (_:j∈range N):
   (∑i∈range (min (j+1) R),F i (j+1)) =
   ∑i∈range R,if i<j+1 then F i (j+1) else 0:=by
  rw[←sum_filter]
  have he:(range R).filter (fun i=>i<j+1)=range (min (j+1) R):=by
   ext i
   rw[mem_filter,mem_range,mem_range]
   omega
  rw[he]
 rw[sum_congr rfl hh,sum_comm]
 refine sum_le_sum fun i _=> ?_
 by_cases hi:i≤N
 · rw[aDM _ hi]
   exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun x _ _=>hF _ _)
 rw[sum_eq_zero]
 · exact sum_nonneg fun _ _=>hF _ _
 intro j hj
 rw[mem_range] at hj
 exact if_neg (by omega)
def row(h k c Z₀ d:ℚ)(N e i:ℕ):=
 ∑x∈range N,cell h k c Z₀ d e i (i+x+1)
def aav(h k c Z₀ d:ℚ)(N e:ℕ):=
 ∑i∈range N,row h k c Z₀ d 144500 e i
def aDE(a w b u r t z N:ℕ):=
 ∑j∈range N,aDR a w b u r t z (j+1)
end aaa.aeP
end
end
section
/-! Discrete fourth-power primitives bound both the midpoint
estimate and the estimate at a breakpoint. No improper integral occurs. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
def aum(y:ℚ):=(max 0 y)^4
def tail(y q:ℚ):=aum y/(4*q)
theorem aDr(y:ℚ):0≤aum y:=by
 unfold aum
 positivity
theorem aDp(y:ℚ):aum y≤y^4:=by
 unfold aum
 rcases le_total 0 y with h|h
 · rw[max_eq_right h]
 rw[max_eq_left h,zero_pow (by decide:4≠0)]
 positivity
theorem aDq(h:y≤z):aum y≤aum z:=
 pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl h) _
theorem aEb(y:ℚ)(hq:0<q):0≤tail y q:=
 div_nonneg (aDr _) (by positivity)
theorem ah2(h:y≤z)(hq:0<q):tail y q≤tail z q:=
 div_le_div_of_nonneg_right (aDq h) (by positivity)
theorem midpoint(y:ℚ)(hq:0<q):
  aqf y≤tail (y+q/2) q-tail (y-q/2) q:=by
 rcases le_total y 0 with hy|hy
 · exact le_trans (by rw[aqf,max_eq_left hy,zero_pow (by decide:3≠0)])
    (sub_nonneg.mpr (ah2 (by linarith) hq))
 unfold tail
 rw[aqf,max_eq_right hy,←sub_div,le_div_iff₀ (by positivity)]
 have hs:aum (y+q/2)=(y+q/2)^4:=by
  rw[aum,max_eq_right (by positivity)]
 rw[hs]
 linarith only[aDp (y-q/2),(show 0≤q^3*y by positivity)]
theorem aDQ(y:ℚ)(hq:0<q):
  aqf y≤tail (y+q) q-tail y q:=by
 have hh:=(aC9 (show y≤y+q/2 by linarith)).trans (midpoint _ hq)
 rwa[add_sub_cancel_right,add_assoc,add_halves] at hh
theorem telescope{F P:ℕ→ℚ}(hp:∀n,0≤P n)
  (h:∀n,F n≤P n-P (n+1))(N:ℕ):
  ∑n∈range N,F n≤P 0:=by
 refine(sum_le_sum (s:=range N) (fun n _=>h n)).trans ?_
 rw[sum_range_sub']
 exact sub_le_self _ (hp _)
end aaa.aeP
end
end
section
/-! A row has one kink, at the multiplicity surplus times
the extracted power. The first estimate uses the ordinary and shifted
midpoint bounds on the two pieces. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
def agd(y c p:ℚ)(m x:ℕ):=
 aqf (y-c*((x:ℚ)+1)-p*(↑(x+1-m:ℕ)))
def abZ(y q:ℚ)(m x:ℕ):=
 (↑(m-x:ℕ):ℚ)*aqf y+tail (y-q*((↑(x-m:ℕ):ℚ)+1/2)) q
theorem aCX(hc:0≤c)(hq:0<c+p)(y:ℚ)(m x:ℕ):
  agd y c p m x≤abZ y (c+p) m x-abZ y (c+p) m (x+1):=by
 rcases lt_or_ge x m with hx|hx
 · unfold agd abZ
   rw[Nat.sub_eq_zero_of_le hx.le,Nat.sub_eq_zero_of_le (show x+1≤ m from hx),
    Nat.cast_zero,mul_zero,sub_zero,show m-x=m-(x+1)+1 by omega,Nat.cast_add,Nat.cast_one]
   have hh:=aC9 (sub_le_self y (show 0≤c*((x:ℚ)+1) by positivity))
   linarith only[hh]
 unfold agd abZ
 rw[Nat.sub_eq_zero_of_le hx,Nat.sub_eq_zero_of_le (show m≤x+1 by omega),Nat.cast_zero,
  zero_mul,zero_add,zero_add,show x+1-m=x-m+1 by omega,Nat.cast_add,Nat.cast_one]
 let z:=y-(c+p)*((↑(x-m:ℕ):ℚ)+1)
 have h₁:y-c*((x:ℚ)+1)-p*((↑(x-m:ℕ):ℚ)+1)≤z:=by
  unfold z
  rw[Nat.cast_sub hx]
  linarith only[mul_nonneg hc (Nat.cast_nonneg m:(0:ℚ)≤_)]
 have ht:=(aC9 h₁).trans (midpoint z hq)
 convert ht using 1
 unfold z
 congr 2<;>ring
theorem aCY(hc:0≤c)(hq:0<c+p)(y:ℚ)(m N:ℕ):
  (∑x∈range N,agd y c p m x)≤ m*aqf y+tail (y-(c+p)/2) (c+p):=by
 have hh:=telescope (P:=abZ y (c+p) m)
  (fun n=>add_nonneg (mul_nonneg (Nat.cast_nonneg _) (aDa _)) (aEb _ hq))
  (aCX hc hq _ _) N
 simpa[abZ,div_eq_mul_inv] using hh
end aaa.aeP
end
end
section
/-! An alternative row estimate accounts for the decay along
the entire initial interval, even before the multiplicity breakpoint. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
def aD0(y c q:ℚ)(m x:ℕ):=
 tail (y-c*min x m) c-tail (y-c*m) c+tail (y-c*m-q*(↑(x-m:ℕ))) q
theorem aD1(hc:0<c)(hq:0<q)(y:ℚ)(m x:ℕ):
  0≤aD0 y c q m x:=by
 have he:(((min x m):ℕ):ℚ)≤ m:=Nat.cast_le.mpr (min_le_right _ _)
 exact add_nonneg (sub_nonneg.mpr (ah2
  (sub_le_sub_left (mul_le_mul_of_nonneg_left he hc.le) y) hc)) (aEb _ hq)
theorem aD2(hc:0<c)(hq:0<c+p)(y:ℚ)(m x:ℕ):
  agd y c p m x≤aD0 y c (c+p) m x-aD0 y c (c+p) m (x+1):=by
 rcases lt_or_ge x m with hx|hx
 · unfold agd aD0
   have hx':x+1≤ m:=hx
   rw[min_eq_left hx.le,min_eq_left hx',Nat.sub_eq_zero_of_le hx.le,Nat.sub_eq_zero_of_le hx',
    Nat.cast_zero,mul_zero,sub_zero,Nat.cast_add,Nat.cast_one]
   have hh:=aDQ (y-c*((x:ℚ)+1)) hc
   rw[show y-c*((x:ℚ)+1)+c=y-c*x by ring] at hh
   linarith only[hh]
 unfold agd aD0
 rw[min_eq_right hx,min_eq_right (show m≤x+1 by omega),sub_self,zero_add,zero_add,
  show x+1-m=x-m+1 by omega,Nat.cast_add,Nat.cast_one,Nat.cast_sub hx]
 have hh:=aDQ (y-c*((x:ℚ)+1)-p*((x:ℚ)-m+1)) hq
 exact hh.trans_eq (by congr 2<;>ring)
theorem aD3(hc:0<c)(hq:0<c+p)(y:ℚ)(m N:ℕ):
  (∑x∈range N,agd y c p m x) ≤
   aum y/(4*c)-p*aum (y-c*m)/(4*c*(c+p)):=by
 have hh:=telescope (aD1 hc hq y m) (aD2 hc hq _ _) N
 apply hh.trans_eq
 simp only[aD0,tail,Nat.zero_min,Nat.zero_sub,Nat.cast_zero,mul_zero,sub_zero]
 field_simp
 ring
end aaa.aeP
end
end
section
/-! Rewrite one row of the triangular sum in terms of the
two row estimates, with all numerical denominators displayed. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
theorem aA1(he:1≤e)(h k c z d:ℚ)(N i:ℕ):
  row h k c z d N e i =
   (∑x∈range N,agd (z-i*(k+c)) c (e*d) (i*(e-1)) x)/(6*720*h^2):=by
 rw[row,sum_div]
 refine sum_congr rfl fun x _=> ?_
 unfold cell aDU aDd agd
 rw[show i+x+1-i*e=x+1-i*(e-1) by
  have h₀:i*e=i*(e-1)+i:=by rw[←mul_add_one,Nat.sub_add_cancel he]
  omega]
 push_cast
 congr 2
 ring
theorem aDS(he:1≤e)(hc:0≤c)(hd:0<d)(h k z:ℚ)(N i:ℕ):
  row h k c z d N e i ≤
   ((e:ℚ)-1)*i*aqf (z-i*(k+c))/(6*720*h^2) +
   aum (z-(c+d)/2-i*(k+c))/(24*720*h^2*(c+e*d)):=by
 have he':(1:ℚ)≤e:=by exact_mod_cast he
 have hq:0<c+e*d:=by positivity
 rw[aA1 he]
 refine(div_le_div_of_nonneg_right (aCY hc hq _ _ _) (by positivity)).trans ?_
 have h₁:=mul_le_mul_of_nonneg_right he' hd.le
 have h₂:=ah2
  (show z-i*(k+c)-(c+e*d)/2≤z-(c+d)/2-i*(k+c) by linarith only[h₁]) hq
 refine(div_le_div_of_nonneg_right (add_le_add le_rfl h₂) (by positivity)).trans_eq ?_
 rw[Nat.cast_mul,Nat.cast_sub he,Nat.cast_one,tail]
 by_cases hh:h=0
 · simp[hh]
 field_simp
 ring
theorem ahY(he:1≤e)(hc:0<c)(hd:0<d)
  (hh:0<h)(k z:ℚ)(N i:ℕ):
  row h k c z d N e i ≤
   aum (z-i*(k+c))/(24*720*h^2*c) -
   (e*d)*aum (z-i*(k+e*c))/(24*720*h^2*c*(c+e*d)):=by
 have hq:0<c+e*d:=by positivity
 rw[aA1 he]
 refine(div_le_div_of_nonneg_right (aD3 hc hq _ _ _) (by positivity)).trans_eq ?_
 rw[Nat.cast_mul,Nat.cast_sub he,Nat.cast_one,
  show z-i*(k+c)-c*(i*((e:ℚ)-1))=z-i*(k+e*c) by ring]
 field_simp
 ring
end aaa.aeP
end
end
section
/-! Closed sums of the two row estimates. The first moment
with respect to row index is recovered from the cubic and quartic sums. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
def powers(z k:ℚ)(N m:ℕ):= ∑i∈range N,(max 0 (z-i*k))^m
def aaL(h z k:ℚ)(N:ℕ):=powers z k N 4/(24*720*h^2)
def aDI(h z k:ℚ)(N:ℕ):=
 (z*powers z k N 3-powers z k N 4)/(6*720*k*h^2)
def basic(h z k q:ℚ)(N:ℕ):=aaL h (z-q/2) k N/q
theorem aDt(h z k:ℚ)(N:ℕ):0≤aaL h z k N:=
 div_nonneg (sum_nonneg fun _ _=>aDr _) (by positivity)
theorem moment(hk:0<k)(z:ℚ)(N:ℕ):
  ∑i∈range N,(i:ℚ)*aqf (z-i*k) =
   (z*powers z k N 3-powers z k N 4)/k:=by
 unfold powers
 rw[eq_div_iff hk.ne',sum_mul,mul_sum,←sum_sub_distrib]
 refine sum_congr rfl fun i _=> ?_
 unfold aqf
 rcases le_total 0 (z-i*k) with h|h
 · rw[max_eq_right h];ring
 rw[max_eq_left h];ring
theorem aDJ(hk:0<k)(z h:ℚ)(N:ℕ):0≤aDI h z k N:=by
 have he:=(eq_div_iff hk.ne').mp (moment hk z N)
 rw[aDI,←he]
 exact div_nonneg (mul_nonneg (sum_nonneg (fun _ _=>
  mul_nonneg (Nat.cast_nonneg _) (aDa _))) hk.le) (by positivity)
theorem aCT(he:1≤e)(hc:0≤c)(hd:0<d)
  (hh:0<h)(hk:0<k+c)(z:ℚ)(N:ℕ):
  aav h k c z d N e ≤
   ((e:ℚ)-1)*aDI h z (k+c) N+basic h z (k+c) (c+d) N*(c+d)/(c+e*d):=by
 have hq:0<c+e*d:=by positivity
 refine(sum_le_sum (s:=range N) (fun i _=>aDS he hc hd h k z 144500 i)).trans_eq ?_
 simp only[sum_add_distrib,←sum_div,mul_assoc ((e:ℚ)-1),←mul_sum]
 rw[moment hk]
 unfold basic aaL aDI
 rw[show(∑i∈range N,aum (z-(c+d)/2-i*(k+c)))=powers (z-(c+d)/2) (k+c) N 4 from rfl]
 generalize powers z (k+c) N 3=x₁
 generalize powers z (k+c) N 4=x₂
 generalize powers (z-(c+d)/2) (k+c) N 4=x₃
 have hq':0<c+d:=by positivity
 field_simp
theorem aCU(he:1≤e)(hc:0<c)(hd:0<d)
  (hh:0<h)(k z:ℚ)(N:ℕ):
  aav h k c z d N e ≤
   aaL h z (k+c) N/c-e*d*aaL h z (k+e*c) N/(c*(c+e*d)):=by
 have hq:0<c+e*d:=by positivity
 refine(sum_le_sum (s:=range N) (fun i _=>ahY he hc hd hh k z 144500 i)).trans_eq ?_
 rw[sum_sub_distrib,←sum_div,←sum_div,←mul_sum]
 unfold aaL
 rw[show(∑i∈range N,aum (z-i*(k+c)))=powers z (k+c) N 4 from rfl,
   show(∑i∈range N,aum (z-i*(k+e*c)))=powers z (k+e*c) N 4 from rfl]
 generalize powers z (k+c) N 4=x₁
 generalize powers z (k+e*c) N 4=x₂
 field_simp
end aaa.aeP
end
end
section
/-! Two uniform ways to pay for the excess at a singular
sample. The second completes a square before averaging. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
def Bound(h k c z d:ℚ)(N m:ℕ)(a t:ℚ):=
 0≤t∧ ∀e:ℕ,1≤e→e≤ m→aav h k c z d N e≤a+((e:ℚ)-1)*e*t
theorem aD6{A B q E:ℚ}(ht:0≤t)(hb:0≤B)
  (he:0≤E)(hq:0<q)
  (h:A^2*q≤4*B*t*E):A≤E*t+B/q:=by
 have h₁:=mul_le_mul_of_nonneg_right h hq.le
 have h₂:(A*q)^2≤(E*t*q+B)^2:=by
  linarith only[h₁,sq_nonneg (E*t*q-B)]
 have h₄:A*q≤E*t*q+B:=by
  by_cases hA:A*q<0
  · exact hA.le.trans (by positivity)
  exact(sq_le_sq₀ (le_of_not_gt hA) (by positivity)).mp h₂
 rw[←sub_le_iff_le_add',le_div_iff₀ hq]
 linarith only[h₄]
theorem aDg{A B E:ℚ}
  (hc:0≤c)(hd:0<d)(he:1≤E)(ht:0≤t)(hb:0≤B)
  (h:A≤t∨A^2*(c+d)≤4*B*t*d):
  (E-1)*A+B*(c+d)/(c+E*d)≤B+(E-1)*E*t:=by
 have hq:0<c+E*d:=by positivity
 have h₀:A≤E*t+(B*d)/(c+E*d):=by
  rcases h with h|h
  · exact h.trans ((le_mul_of_one_le_left ht he).trans (le_add_of_nonneg_right (by positivity)))
  apply aD6 ht (by positivity) (by positivity) hq
  have h₁:=mul_le_mul_of_nonneg_left h (show 0≤E by positivity)
  have h₂:=mul_le_mul_of_nonneg_left (show c+E*d≤E*(c+d) by
   linarith only[mul_le_mul_of_nonneg_right he hc]) (sq_nonneg A)
  linarith only[h₁,h₂]
 refine(add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr he)) le_rfl).trans_eq ?_
 field_simp
 ring
theorem aCW(hc:0≤c)(hd:0<d)(hh:0<h)(hk:0<k+c)
  (ht:0≤t)
  (hp:aDI h z (k+c) N≤t ∨
   (aDI h z (k+c) N)^2*(c+d)≤4*basic h z (k+c) (c+d) N*t*d)(m:ℕ):
  Bound h k c z d N m (basic h z (k+c) (c+d) N) t:=by
 refine⟨ht,fun e he _=> ?_⟩
 exact(aCT he hc hd hh hk z N).trans (aDg hc hd
  (by exact_mod_cast he) ht (div_nonneg (aDt ..) (by positivity)) hp)
end aaa.aeP
end
end
section
/-! The marginal saving from increasing the order controls all larger orders. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
theorem aEa(hp:0≤p)(x:ℚ):
  4*p^3*x-3*p^4≤aum x:=by
 unfold aum
 rcases le_total x 0 with hx|hx
 · rw[max_eq_left hx,zero_pow (by decide:4≠0)]
   exact sub_nonpos_of_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans
    (by positivity))
 rw[max_eq_right hx]
 have hh:0≤(x-p)^2*(x^2+2*p*x+3*p^2):=by positivity
 linarith only[hh]
theorem aC4(x:ℚ):
  4*(max 0 x)^3*x-3*(max 0 x)^4=aum x:=by
 unfold aum
 rcases le_total x 0 with hx|hx
 · rw[max_eq_left hx];ring
 rw[max_eq_right hx];ring
theorem aDo(hp:1≤p)(hq:p≤q)(x:ℚ):
  (p-1)*(aum (x-c)-aum (x-q*c)) ≤
   (q-1)*(aum (x-c)-aum (x-p*c)):=by
 have hh:=mul_le_mul_of_nonneg_left
  (aEa (le_max_left 0 (x-p*c)) (x-c)) (sub_nonneg.mpr hq)
 have hg:=mul_le_mul_of_nonneg_left
  (aEa (le_max_left 0 (x-p*c)) (x-q*c)) (sub_nonneg.mpr hp)
 have he:=congrArg (fun t:ℚ=>(q-1)*t) (aC4 (x-p*c))
 linarith only[hh,hg,he]
theorem aDs(hp:1≤p)(hq:p≤q)(h z k c:ℚ)(N:ℕ):
  (p-1)*(aaL h z (k+c) N-aaL h z (k+q*c) N) ≤
   (q-1)*(aaL h z (k+c) N-aaL h z (k+p*c) N):=by
 unfold aaL powers
 rw[←sub_div,←sub_div,←mul_div_assoc,←mul_div_assoc]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[←sum_sub_distrib,←sum_sub_distrib,mul_sum,mul_sum]
 refine sum_le_sum fun j _=> ?_
 have ht:=aDo (c:=(j:ℚ)*c) hp hq (z-j*k)
 rw[show z-j*k-j*c=z-j*(k+c) by ring,
   show z-j*k-q*(j*c)=z-j*(k+q*c) by ring,
   show z-j*k-p*(j*c)=z-j*(k+p*c) by ring] at ht
 exact ht
end aaa.aeP
end
end
section
/-! Singular samples of order at least m are paid for by a single quartic comparison. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
theorem aDu(hc:0<c)(hd:0<d)(hp:1<p)(hq:p≤q)(ht:0≤t)
  (h₀:d*(aaL h z (k+c) N-aaL h z (k+p*c) N)≤t*c*(c+d)*p*(p-1)):
  d*(aaL h z (k+c) N/(c+d)-q*aaL h z (k+q*c) N/(c+q*d))≤t*c*q*(q-1):=by
 have hq':1≤q:=hp.le.trans hq
 have ha:=aDt h z (k+q*c) N
 have hb:aaL h z (k+q*c) N/(c+d)≤q*aaL h z (k+q*c) N/(c+q*d):=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)]
  have hh:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq' ha) hc.le
  linarith only[hh]
 refine(mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) hd.le).trans ?_
 rw[←sub_div,←mul_div_assoc,div_le_iff₀ (by positivity)]
 apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
 have h₁:=mul_le_mul_of_nonneg_left (aDs hp.le hq h z k c N) hd.le
 have h₂:=mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hq')
 have h₃:=mul_le_mul_of_nonneg_left hq
  (show 0≤t*c*(c+d)*(q-1)*(p-1) by
   have:=sub_nonneg.mpr hq'
   have:=sub_nonneg.mpr hp.le
   positivity)
 linarith only[h₁,h₂,h₃]
theorem aD5{A B:ℚ}(hc:0<c)(hd:0<d)(hq:1≤q)
  (h₀:d*(A/(c+d)-q*B/(c+q*d))≤t*c*q*(q-1)):
  A/c-q*d*B/(c*(c+q*d))≤A/(c+d)+(q-1)*q*t:=by
 have hp:0<c+q*d:=by positivity
 have hg:0<c+d:=by positivity
 have he:A/c-q*d*B/(c*(c+q*d))=A/(c+d)+d*(A/(c+d)-q*B/(c+q*d))/c:=by
  field_simp
  ring
 rw[he]
 exact add_le_add le_rfl ((div_le_iff₀ hc).mpr (by linarith only[h₀]))
theorem aD4{l:ℕ}(hc:0<c)(hd:0<d)(hh:0<h)
  (hm:2≤ m)(ht:0≤t)
  (hs:∀e:ℕ,2≤e→e< m →
   d*(aaL h z (k+c) N/(c+d)-e*aaL h z (k+e*c) N/(c+e*d))≤t*c*e*((e:ℚ)-1))
  (hb:m≤l →
   d*(aaL h z (k+c) N-aaL h z (k+m*c) N)≤t*c*(c+d)*m*((m:ℚ)-1)):
  Bound h k c z d N l (aaL h z (k+c) N/(c+d)) t:=by
 refine⟨ht,fun e he hl=>(aCU he hc hd hh k z N).trans
  (aD5 hc hd (by exact_mod_cast he) ?_)⟩
 rcases lt_or_ge e m with hem|hem
 · by_cases he':2≤e
   · exact hs e he' hem
   have he':e=1:=by omega
   simp[he']
 exact aDu hc hd (by exact_mod_cast (show 1< m from hm))
  (by exact_mod_cast hem) ht (hb (hem.trans hl))
end aaa.aeP
end
end
section
/-! A uniform test over all sample multiplicity distributions. Anchor values can be combined without recomputing an interior optimum. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
variable{A κ σ:ℚ}
def aDz{J:Type}(S:Finset J)(w:J→ℕ)(i j:ℕ):=
 (∑x∈S,aDd j i (w x))/(S.card:ℚ)
def aDy{J:Type}(h k c z d:ℚ)(S:Finset J)(w:J→ℕ)(i j:ℕ):=
 aDU h (z-i*k-j*c-d*aDz S w i j)
def aDx{J:Type}(h k c z d:ℚ)(N:ℕ)(S:Finset J)(w:J→ℕ):=
 ∑i∈range N,∑j∈range 144500,aDy h k c z d S w i (i+j+1)
theorem aDA{J:Type}(S:Finset J)(w:J→ℕ)(hS:S.Nonempty)
  (h k c z d:ℚ)(N:ℕ):
  (S.card:ℚ)*aDx h k c z d N S w≤ ∑x∈S,aav h k c z d N (w x):=by
 have hs:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS)
 unfold aav row aDx
 rw[mul_sum,sum_comm (s:=S)]
 refine sum_le_sum fun i _=> ?_
 rw[mul_sum,sum_comm (s:=S)]
 refine sum_le_sum fun j _=> ?_
 generalize i+j+1=l
 have he: ∑x∈S,(z-i*k-l*c-d*aDd l i (w x)) =
   (S.card:ℚ)*(z-i*k-l*c-d*aDz S w i l):=by
  rw[sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,aDz]
  field_simp
 unfold aDy cell aDU
 rw[←sum_div,←mul_div_assoc]
 exact div_le_div_of_nonneg_right (aDw _ _ _ he) (by positivity)
def Valid(h k c z d:ℚ)(N m:ℕ)(A κ σ:ℚ):Prop:=
 ∀{J:Type} (S:Finset J) (w:J→ℕ),S.Nonempty →
  (∀x∈S,1≤w x∧w x≤ m) →
  d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ →
  A+aDx h k c z d N S w<σ
theorem Bound.valid(hb:Bound h k c z d N m a t)
  (hd:0<d)(ht:A+a+κ*t/d<σ):
  Valid h k c z d N m A κ σ:=by
 intro J S w hS hw hbudget
 have hl:=sum_le_sum (s:=S) (fun x hx=>hb.2 _ (hw x hx).1 (hw x hx).2)
 rw[sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul] at hl
 have h₀:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS)
 have hu:=mul_le_mul_of_nonneg_right hbudget hb.1
 have h₁:(∑x∈S,((w x:ℚ)-1)*w x)*t≤S.card*(κ*t/d):=by
  rw[←mul_div_assoc,le_div_iff₀ hd]
  linarith only[hu]
 apply lt_of_mul_lt_mul_left _ h₀.le
 linarith only[hl,h₁,mul_lt_mul_of_pos_left ht h₀,aDA S w hS h k c z d N]
theorem aD8(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hr:r<z)(ht:t<z):p*r+q*t<z:=by
 have he:=congrArg (fun y=>y*z) hs
 rcases hp.eq_or_lt with hh|hh
 · subst p
   simp only[zero_add] at hs
   simpa[hs] using ht
 linarith only[he,mul_lt_mul_of_pos_left hr hh,mul_le_mul_of_nonneg_left ht.le hq]
variable{h₁ k₁ c₁ z₁ A₁ h₂ k₂ c₂ z₂ A₂:ℚ}
theorem Valid.aax(h₀:Valid h₁ k₁ c₁ z₁ d N m A₁ κ σ)
  (h₃:Valid h₂ k₂ c₂ z₂ d N m A₂ κ σ)
  (hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hh:0<h)(ha:0<h₁)(hb:0<h₂)
  (eh:h=p*h₁+q*h₂)(ek:k=p*k₁+q*k₂)
  (ec:c=p*c₁+q*c₂)(ez:z=p*z₁+q*z₂)
  (eA:A≤p*A₁+q*A₂):
  Valid h k c z d N m A κ σ:=by
 intro J S w hS hw hbudget
 have h₄:aDx h k c z d N S w ≤
   p*aDx h₁ k₁ c₁ z₁ d N S w+q*aDx h₂ k₂ c₂ z₂ d N S w:=by
  unfold aDx aDy
  rw[mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _=> ?_
  rw[mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _=>aDV hp hq hh ha hb eh ?_
  rw[ez,ek,ec]
  linarith only[congrArg (fun y=>y*d*aDz S w i (i+j+1)) hs]
 have h₅:=aD8 hp hq hs (h₀ S w hS hw hbudget) (h₃ S w hS hw hbudget)
 linarith only[h₄,h₅,eA]
end aaa.aeP
end
end
section
/-! Interface to physical interpolation. At each multiplicity
level retain the span of its physical rows and the sum of these ranks. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{P:ℕ→MvPolynomial Coord E→ Prop}{N l:ℕ}{f κ ε σ:ℚ}
structure aCO(T:Finset J) (y:J→ Coord→E) (a w N:ℕ)
  (P:ℕ→MvPolynomial Coord E→ Prop)(σ:ℚ) where
 aDZ:ℕ→ Submodule E (MvPolynomial Coord E)
 proper:∀j<N,aCN T y a w (j+1) (aDZ j)
 rows:∀j<N,aDZ j≤Submodule.span E {F | P (j+1) F}
 lower:σ≤((∑j∈range N,finrank E (aDZ j):ℕ):ℚ)
namespace aCO
variable(h:aCO T y a w N P σ)
include h
theorem extra(hp:aB4 D T y a w r t z)
  (hH:TypeCap H b u)(hc:IsRelPrime D H)
  (hs:(aDE a w b u r t z N:ℚ)<σ):
  ∃j<N, ∃F,P (j+1) F∧ ¬H^(j+1)∣F:=by
 by_contra! ht
 have hh (j) (hj:j<N):∀F∈h.aDZ j,H^(j+1)∣F:=by
  have hm:Submodule.span E {F | P (j+1) F} ≤
    (Ideal.span {H^(j+1)}).restrictScalars E:=
   Submodule.span_le.mpr (fun F hF=>Ideal.mem_span_singleton.mpr (ht j hj F hF))
  exact fun F hF=>Ideal.mem_span_singleton.mp (hm (h.rows j hj hF))
 apply hs.not_ge
 refine h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj=> ?_))
 exact(h.proper j (mem_range.mp hj)).forced hp hH hc (hh _ (mem_range.mp hj))
theorem axa[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)
  (hd:aCP B H b u l S y e f κ)
  (hp:aB4 D T y a w r t z)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:aCM B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<aD7 B l b u)(hj:j<N):
  finrank E (h.aDZ j) ≤
   aDR a w b u r t z (j+1) +
   ∑i∈range (min (j+1) (aDe a r z L)),
    aDy (aD7 B l b u) (charge B l b u b u) (charge B l b u r t)
     (center B l b u a w r t z ε) (density f S.card) S e i (j+1):=by
 have hH:TypeCap H b u:=by
  have h₁:=hd.model.degree
  have h₂:=hd.model.index
  rw[hd.model.agE.first,aCu] at h₁
  rw[hd.model.agE.second] at h₂
  exact⟨hd.model.prime,h₁,h₂⟩
 refine(Nat.cast_le.mpr ((h.proper j hj).aDK hp hH hl hb)).trans ?_
 rw[Nat.cast_add,Nat.cast_sum]
 refine add_le_add le_rfl (sum_le_sum fun i _=> ?_)
 have hs:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS₀)
 have hdens:density f S.card*aDz S e i (j+1) =
   (720/f)*((∑x∈S,((j+1)-i*e x)*e x:ℕ):ℚ):=by
  unfold density aDz aDd
  rw[←Nat.cast_sum]
  field_simp
 unfold aDy aDU center
 rw[hdens,le_div_iff₀ (by positivity),mul_comm]
 exact hd.aDO hm hp (h.proper j hj) hS hD i
theorem aCQ[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)(hn:N≤144500)
  (hd:aCP B H b u l S y e f κ)
  (hp:aB4 D T y a w r t z)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:aCM B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<aD7 B l b u):
  σ≤aDE a w b u r t z N +
   aDx (aD7 B l b u) (charge B l b u b u) (charge B l b u r t)
    (center B l b u a w r t z ε) (density f S.card) (aDe a r z L) S e:=by
 have h₀:=sum_le_sum (s:=range N) fun j hj=>
  h.axa hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
 rw[sum_add_distrib,←Nat.cast_sum,←Nat.cast_sum] at h₀
 have h₁:=aEd
  (aDy (aD7 B l b u) (charge B l b u b u) (charge B l b u r t)
   (center B l b u a w r t z ε) (density f S.card) S e)
  (fun i j=>aDY ..) N (aDe a r z L) hn
 unfold aDx aDE
 exact h.lower.trans (h₀.trans (add_le_add le_rfl h₁))
end aCO
end aaa.aeP
end
end
end
end
section
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
section
open Finset Polynomial ProximityPrize.Benchmark abk.Protocol abk.a5m
open abk.a5m.Orbit
open scoped Classical
structure bhy where
 r:I→K
 g:a5j
 aaR:Finset K
 many:1<aaR.card
 mass:∀z∈aaR,178276≤(marks r (g z)).card
 degree:∀{z},z∈aaR→(g z).natDegree≤131075
 inj:Set.InjOn g (aaR:Set K)
namespace bhy
variable(f:bhy){z y:K}{i:I}
theorem distinct(hz:z∈f.aaR)(hy:y∈f.aaR)(hne:z≠y):
  f.g z≠f.g y:=fun h=>hne (f.inj hz hy h)
def akt(z:K):=marks f.r (f.g z)
def akR(z:K):=(f.akt z)ᶜ
theorem am3:i∈f.akt z↔eval (P1.node i) (f.g z)=f.r i:=by
 simp only[akt,marks,mem_filter,mem_univ,true_and]
theorem ayh:i∈f.akR z↔eval (P1.node i) (f.g z)≠f.r i:=by
 rw[akR,mem_compl,am3]
theorem be2(hz:z∈f.aaR):(f.akR z).card≤83868:=by
 have hh:178276≤(f.akt z).card:=f.mass z hz
 rw[akR,card_compl,IRSProfile.card_index]
 omega
theorem ayl(hz:z∈f.aaR)(hy:y∈f.aaR)(hne:z≠y):
  (f.akt z ∩ f.akt y).card≤131075:=by
 have h:(f.akt z ∩ f.akt y).card≤(f.g z-f.g y).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (f.distinct hz hy hne)) P1.node.injective.injOn
  intro i hi
  rw[eval_sub,f.am3.mp (mem_inter.mp hi).1,
   f.am3.mp (mem_inter.mp hi).2,sub_self]
 exact h.trans ((natDegree_sub_le ..).trans (max_le (f.degree hz) (f.degree hy)))
theorem pair:∃z∈f.aaR, ∃y∈f.aaR,z≠y:=by
 exact Finset.one_lt_card.mp f.many
end bhy
section SiteProduct
variable{E J:Type} [Field E](x:J→E)(s:Finset J)
end SiteProduct
namespace bhy
variable(f:bhy){z:K}
def akO(z:K):Polynomial K:=akH P1.node (f.akR z)
theorem a5R(z:K):f.akO z≠0:=aJv _ _
theorem a5Q(z:K)(i:I):
  eval (P1.node i) (f.akO z)=0↔i∈f.akR z:=
 akJ P1.node _ P1.node.injective i
theorem a5P(hz:z∈f.aaR):(f.akO z).natDegree≤83868:=by
 rw[akO,akI]
 exact f.be2 hz
theorem interpolate(z:K)(i:I):
  eval (P1.node i) (f.g z*f.akO z)=f.r i*eval (P1.node i) (f.akO z):=by
 rw[eval_mul]
 by_cases h:i∈f.akR z
 · rw[(f.a5Q z i).mpr h,mul_zero,mul_zero]
 · rw[not_not.mp (mt f.ayh.mpr h)]
end bhy
end
section
open Finset Polynomial ProximityPrize.Benchmark abk.Protocol
open scoped Classical
namespace bhy
variable(f:bhy){z y:K}
theorem fits(hz:z∈f.aaR):
  Fit 131076 214944 (f.g z*f.akO z) (f.akO z):=by
 have h:=f.a5P hz
 refine⟨natDegree_mul_le.trans ?_, .inr (by omega)⟩
 have:=f.degree hz
 omega
theorem akl(z:K):
  Matches P1.node f.r univ (f.g z*f.akO z) (f.akO z):=
 fun i _=>f.interpolate z i
theorem independent(hz:z∈f.aaR)(hy:y∈f.aaR)(hne:z≠y):
  f.g z*f.akO z*f.akO y-f.akO z*(f.g y*f.akO y)≠0:=by
 rw[show f.g z*f.akO z*f.akO y-f.akO z*(f.g y*f.akO y) =
  (f.g z-f.g y)*f.akO z*f.akO y by ring]
 exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (f.distinct hz hy hne)) (f.a5R z))
  (f.a5R y)
structure Basis extends Duo P1.node f.r univ 131076 where
 d:ℕ
 akD:a+d=196610
 ali:b=196610+d
 range:d≤18334
theorem basis:Nonempty f.Basis:=by
 obtain⟨b,hle⟩:=Duo.ordered P1.node f.r univ 131076
 obtain⟨z,hz,y,hy,hne⟩:=f.pair
 have bound:=b.bound P1.node.injective (f.akl z) (f.fits hz)
  (f.akl y) (f.fits hy) (f.independent hz hy hne)
 have ht:=b.sum
 rw[card_univ,IRSProfile.card_index] at ht
 exact⟨⟨b,b.b-196610,by omega,by omega,by omega⟩⟩
theorem a5T{i:I}(hi:i∈f.akR z):
  ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i))∣f.akO z:=by
 exact a5O P1.node _ P1.node.injective hi
theorem a5V{i:I}(hi:i∈f.akR z):
  ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i)) ∣
   f.g z*f.akO z-C (f.r i)*f.akO z:=by
 intro hd
 rw[←sub_mul] at hd
 have hpr:=prime_X_sub_C (P1.node i)
 have hn:¬ Polynomial.X-C (P1.node i)∣f.g z-C (f.r i):=by
  rw[dvd_iff_isRoot,IsRoot,eval_sub,eval_C,sub_eq_zero]
  exact f.ayh.mp hi
 obtain⟨T,hT⟩:=dvd_iff_isRoot.mpr ((f.a5Q z i).mpr hi)
 rw[hT,mul_left_comm,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
 have hc:=(hpr.dvd_or_dvd hd).resolve_left hn
 apply f.a5T hi
 rw[hT]
 exact mul_dvd_mul_left _ hc
end bhy
namespace bhy.Basis
variable{f:bhy}(b:f.Basis){z:K}
structure ajU(z:K) where
 L:Polynomial K
 M:Polynomial K
 a5W:Small b.a 214944 L
 a5X:Small b.b 214944 M
 abE:f.g z*f.akO z=L*b.P+M*b.R
 denominator:f.akO z=L*b.Q+M*b.S
theorem akh(hz:z∈f.aaR):Nonempty (b.ajU z):=by
 obtain⟨L,M,hL,hM,hp,hq⟩:=
  b.solve P1.node.injective (f.akl z) (f.fits hz)
 exact⟨⟨L,M,hL,hM,hp,hq⟩⟩
namespace ajU
variable{b}(h:b.ajU z)
theorem aj1{i:I}(hi:i∈f.akR z):
  eval (P1.node i) h.L≠0∨eval (P1.node i) h.M≠0:=by
 by_contra! hn
 have hl:=dvd_iff_isRoot.mpr (show IsRoot h.L (P1.node i) from hn.1)
 have hm:=dvd_iff_isRoot.mpr (show IsRoot h.M (P1.node i) from hn.2)
 have hb (P Q:Polynomial K) (hv:Matches P1.node f.r univ P Q):
   (Polynomial.X-C (P1.node i))∣P-C (f.r i)*Q:=by
  rw[dvd_iff_isRoot,IsRoot,eval_sub,eval_mul,eval_C,hv i (mem_univ _),sub_self]
 apply f.a5V hi
 rw[h.abE,h.denominator,show h.L*b.P+h.M*b.R -
   C (f.r i)*(h.L*b.Q+h.M*b.S) =
   h.L*(b.P-C (f.r i)*b.Q)+h.M*(b.R-C (f.r i)*b.S) by ring]
 exact dvd_add (mul_dvd_mul hl (hb _ _ b.left)) (mul_dvd_mul hm (hb _ _ b.right))
end ajU
end bhy.Basis
end
section
open Polynomial Finset ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E:Type} [Field E]{f:bhy}{z:K}{b:f.Basis}
variable(ρ:K →+* E)(u:E)(P Q:Polynomial K)
namespace bhy
def aks(f:bhy)(z:K):=akH P1.node (f.akt z)
theorem cover(f:bhy)(z:K):
  f.akO z*f.aks z=akH P1.node univ:=by
 unfold akO aks akH akR
 rw[mul_comm]
 exact prod_mul_prod_compl _ _
namespace Basis.ajU
variable(l:b.ajU z)
theorem alA:b.P-f.g z*b.Q=f.aks z*l.M:=by
 apply mul_left_cancel₀ (f.a5R z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.P*l.denominator-b.Q*l.abE
theorem alB:b.R-f.g z*b.S=f.aks z*(-l.L):=by
 apply mul_left_cancel₀ (f.a5R z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.R*l.denominator-b.S*l.abE
theorem akr:l.M.natDegree+b.d≤18334:=by
 have:=b.ali
 rcases l.a5X with h|h
 · rw[h,natDegree_zero,zero_add]
   exact b.range
 omega
theorem akq:l.L.natDegree≤18334+b.d:=by
 have:=b.akD
 rcases l.a5W with h|h
 · rw[h,natDegree_zero]
   omega
 omega
theorem akQ{i:I}(hi:i∈f.akR z):
  ∃c:K,c≠0∧eval (P1.node i) l.M=c*eval (P1.node i) b.Q ∧
   -eval (P1.node i) l.L=c*eval (P1.node i) b.S:=by
 let a:=P1.node i
 have hid:eval a l.L*eval a b.Q+eval a l.M*eval a b.S=0:=by
  have h:=(f.a5Q z i).mpr hi
  rw[l.denominator,eval_add,eval_mul,eval_mul] at h
  exact h
 have hne:=l.aj1 hi
 rcases b.clean P1.node.injective (mem_univ i) with h|h
 · have hm:eval a l.M≠0:=by
    intro h0
    rw[h0,zero_mul,add_zero] at hid
    exact hne.elim (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h)) (fun h'=>h' h0)
   refine⟨eval a l.M/eval a b.Q,div_ne_zero hm h,(div_mul_cancel₀ _ h).symm,?_⟩
   rw[div_mul_eq_mul_div,eq_div_iff h]
   rw[neg_mul]
   exact(eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)).symm
 · have hl:eval a l.L≠0:=by
    intro h0
    rw[h0,zero_mul,zero_add] at hid
    exact hne.elim (fun h'=>h' h0) (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h))
   refine⟨-eval a l.L/eval a b.S,div_ne_zero (neg_ne_zero.mpr hl) h,?_,
    (div_mul_cancel₀ _ h).symm⟩
   rw[div_mul_eq_mul_div,eq_div_iff h,neg_mul]
   exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)
end Basis.ajU
end bhy
end
section
open Matrix Polynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]
 {f:bhy}{b:f.Basis}{z:K}{ι:K →+* E}{u:E}
 {ρ:E →+* F}{s:Finset I}{g:Duo P1.node f.r s 131076}
 {D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
 {j:σ→E}{A B:Polynomial F}{n t y a k m:ℕ}
namespace bhy.Basis
def ajY(b:f.Basis)(ι:K →+* E)(u:E)(D:MvPolynomial σ E)
  (V W:Polynomial (MvPolynomial σ E))(n:ℕ)(z:K)(j:σ→E):Prop:=
 ajW (MvPolynomial.eval j) D V W
  (translate ι u (b.P-f.g z*b.Q)) (translate ι u (b.R-f.g z*b.S)) n
theorem ajY.present(h:b.ajY ι u D V W n z j)(l:b.ajU z):
  ajW (MvPolynomial.eval j) D V W
   (translate ι u (f.aks z)*translate ι u l.M)
   (translate ι u (f.aks z)*translate ι u (-l.L)) n:=by
 rw[←al4,←al4,←l.alA,←l.alB]
 exact h
theorem ajU.short(l:b.ajU z)(ι:K →+* E)(u:E)(hy:b.d≤y):
  Short (translate ι u l.M) (translate ι u (-l.L)) (y+b.d) (y-b.d) (y+18334):=by
 constructor
 · rw[al2]
   have:=l.akr
   omega
 rw[al2,natDegree_neg]
 have:=l.akq
 omega
theorem ajY.square(h:b.ajY ι u D V W n z j)(hz:z∈f.aaR)
  {δ:ℕ}(hδ:18334=δ)(hy:δ≤y)(hn:2*y≤n):
  (aaa.square V W (y+b.d) (y-b.d)).det∈afE j (y-δ):=by
 let l:b.ajU z:=Classical.choice (b.akh hz)
 have hb:b.d≤δ:=b.range.trans_eq hδ
 have hd:=hb.trans hy
 have hs:=l.short ι u hd
 rw[hδ] at hs
 exact aj5 (ajY.present h l) hn hb hy hs
theorem ajU.matched(l:b.ajU z)
  (r:(b.shift ι u).Residual (g.shift ι u) ρ A B t)
  {i:I}(hi:i∈s)(hm:i∈f.akR z):
  ∃c:E,c≠0 ∧
   eval (ρ (ak0 ι u i)) ((translate ι u l.M).map ρ*A+(translate ι u (-l.L)).map ρ*B) =
    ρ c*eval (ρ (ak0 ι u i)) (r.scalar i):=by
 obtain⟨c,hc,hM,hL⟩:=l.akQ hm
 have hne:eval (ak0 ι u i) (akH (ak0 ι u) sᶜ)≠0:=by
  intro he
  exact(mem_compl.mp ((akJ _ _ (ak1 ι u) _).mp he)) hi
 refine⟨ι c*eval (ak0 ι u i) (akH (ak0 ι u) sᶜ),
  mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr hc) hne,?_⟩
 rw[map_mul,mul_assoc]
 refine Eq.trans ?_ (congrArg (ρ (ι c) * ·) (r.aj2 i))
 change _=ρ (ι c)*eval (ρ (ak0 ι u i))
  ((translate ι u b.Q).map ρ*A+(translate ι u b.S).map ρ*B)
 simp only[eval_add,eval_mul,eval_map_apply,ak0,al3,eval_neg,hM,hL,map_mul]
 ring
end bhy.Basis
end
section
open Polynomial Finset ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:bhy}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
structure bhz(b:f.Basis) (ι:K →+* E) (u:E)
  (φ:MvPolynomial σ E →+* F)(ρ:E →+* F)
  (D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (V W:Polynomial F)(v:F)(n:ℕ):Prop where
 coeff:∀y,φ (MvPolynomial.C y)=ρ y
 ae6:∀i,ak0 ι u i≠0
 agu:∀c,v≠ρ c
 ak6:ajW φ D P Q V W n
 left:eval 0 V=eval 0 ((b.shift ι u).P.map ρ)-v*eval 0 ((b.shift ι u).Q.map ρ)
 right:eval 0 W=eval 0 ((b.shift ι u).R.map ρ)-v*eval 0 ((b.shift ι u).S.map ρ)
namespace bhz
variable(h:bhz b ι u φ ρ D P Q V W v n)
include h in
theorem akF:¬ Polynomial.X∣V:=by
 refine akX h.agu ?_ h.left
 intro hq hp
 have H:=(b.shift ι u).amb h.ae6
 apply H
 rw[hp,hq,zero_mul,zero_mul,sub_zero]
include h in
theorem akG:¬ Polynomial.X∣W:=by
 refine akX h.agu ?_ h.right
 intro hs hr
 have H:=(b.shift ι u).amb h.ae6
 apply H
 rw[hs,hr,mul_zero,mul_zero,sub_zero]
end bhz
end
section
open Polynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
section
variable{E F σ:Type} [Field E][Field F]
 {f:bhy}{b:f.Basis}{z:K}{ι:K →+* E}{u:E}
 {ρ:E →+* F}{s:Finset I}{g:Duo P1.node f.r s 131076}
 {D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{A B:Polynomial F}{n t y x:ℕ}
namespace bhy.Basis
def aln(b:f.Basis)(z:K):ℕ:=
 min (18334-b.d) (min 5000 ((f.akt z).card-178276))
def akp(b:f.Basis)(z:K):=18334-b.aln z
theorem alz(b:f.Basis)(hz:z∈f.aaR)(ι:K →+* E)(u:E)
  (hy:b.d≤y):
  ∃l:b.ajU z,Short (translate ι u l.M) (translate ι u (-l.L))
   (y+b.d) (y-b.d) (y+b.akp z):=by
 have hmass:178276≤(f.akt z).card:=f.mass z hz
 have hmiss:(f.akO z).natDegree+(f.akt z).card=262144:=by
  rw[bhy.akO,akI,bhy.akR,card_compl,IRSProfile.card_index]
  have h:(f.akt z).card≤262144:=by rw[←IRSProfile.card_index];exact card_le_univ _
  omega
 have hfit:Fit 131076 (214944-b.aln z) (f.g z*f.akO z) (f.akO z):=by
  have hd:=f.degree hz
  unfold aln
  exact⟨natDegree_mul_le.trans (by omega),.inr (by omega)⟩
 obtain⟨L,M,hL,hM,hp,hq⟩:=b.solve P1.node.injective (f.akl z) hfit
 have hL':Small b.a 214944 L:=hL.imp_right (fun h=>h.trans (Nat.sub_le ..))
 have hM':Small b.b 214944 M:=hM.imp_right (fun h=>h.trans (Nat.sub_le ..))
 let l:b.ajU z:=⟨L,M,hL',hM',hp,hq⟩
 refine⟨l,?_,?_⟩
 · rw[al2]
   dsimp only[l,akp]
   have:=b.ali
   have hr:=b.range
   unfold Small at hM
   have hs:b.aln z≤18334-b.d:=min_le_left ..
   generalize b.aln z=k at hs hM ⊢
   rcases hM with e|e
   · rw[e,natDegree_zero];omega
   omega
 · rw[al2,natDegree_neg]
   dsimp only[l,akp]
   have:=b.akD
   unfold Small at hL
   have hs:b.aln z≤18334-b.d:=min_le_left ..
   generalize b.aln z=k at hs hL ⊢
   rcases hL with e|e
   · rw[e,natDegree_zero];omega
   omega
theorem ale
  (r:(b.shift ι u).Residual (g.shift ι u) ρ A B t)
  (hnz:∀i,ak0 ι u i≠0)
  (hx:b.d≤x)(hxy:x<y)(hy:18334≤y)(hn:2*y≤n)
  (e:(Fin (x+y) ⊕ Fin (y-x)) ≃ Col (y+b.d) (y-b.d))
  (h:Common φ ρ e D V W A B){i:I}(hi:i∈s):
  ∃P,φ P≠0∧Cost D V W n (x*x-b.d*b.d+2*x+(y-x)*(t+1)) P ∧
   ∀z∈f.aaR, ∀j,b.ajY ι u D V W n z j →
    ajV φ j (if i∈f.akt z then x-b.akp z else y-b.akp z) P:=by
 obtain⟨L,M,hLM⟩:=r.akM hnz i (t+(y-x))
 let v:=ak0 ι u i
 have hd:b.d≤y:=hx.trans hxy.le
 refine⟨witness e D V W t L M v,h.proper _ _ _ _ (r.alp i) (r.akE hi) hLM,
  ?_,fun z hz j hj=> ?_⟩
 · intro w c hD hB
   have hw:=hB.witness hD e L M v (d:=b.d) (x:=x) (t:=t)
    (by omega) (by omega) (by omega) hx (by omega)
   rw[←add_mul] at hw
   have he:alZ b.d x (y-x) t+(x+y)=x*x-b.d*b.d+2*x+(y-x)*(t+1):=by
    rw[alZ,mul_add (y-x) t 1,mul_one]
    omega
   rwa[he] at hw
 obtain⟨l,ht⟩:=b.alz hz ι u hd
 have hy0:b.akp z≤y:=(Nat.sub_le ..).trans hy
 have hh:=hj.present l
 generalize hδ:b.akp z=δ at ht hy0 ⊢
 split_ifs with hm
 · apply Ideal.mem_sup_right
   by_cases hl:δ≤x
   · exact amd L M v hh (by omega) ht (by omega)
   rw[show x-δ=0 by omega]
   exact aku.mpr fun _ h'=>(Nat.not_lt_zero _ h').elim
 have hm':i∈f.akR z:=mem_compl.mpr hm
 obtain⟨c,hc,hvalue⟩:=l.matched r hi hm'
 exact h.aj1 L M _ _ _ v _ (r.alp i) hLM hh (by omega) ht (by omega) hc hvalue
end bhy.Basis
end
section
variable{E F σ:Type} [Field E][Field F]{f:bhy}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c:ℕ}{w:σ→ℕ}
namespace bhy.Basis
def anr(b:f.Basis)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.P) (translate ι u b.Q)
def ans(b:f.Basis)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.R) (translate ι u b.S)
theorem ant(b:f.Basis)(ι:K →+* E)(u:E)
  (hD:abo w c D)(hG:∀i<n,abo w (i*c+c) (G i)):
  ajS w c c n (b.anr ι u D G n) (b.ans ι u D G n):=
 ⟨amy hD hG _ _,amy hD hG _ _⟩
theorem anv(b:f.Basis)(ι:K →+* E)(u:E)(z:K){j:σ→E}
  (hD:MvPolynomial.eval j D≠0)
  (hG:∀i<n,MvPolynomial.eval j (G i) =
   (MvPolynomial.eval j D)^i*(translate ι u (f.g z)).coeff i):
  b.ajY ι u D (b.anr ι u D G n) (b.ans ι u D G n) n z j:=by
 have H (P Q:Polynomial K) (i:ℕ) (hi:i<n):
   MvPolynomial.eval j ((defect D G n (translate ι u P) (translate ι u Q)).coeff i) =
   (MvPolynomial.eval j D)^i*(translate ι u (P-f.g z*Q)).coeff i:=by
  have hh:=amz (ρ:=RingHom.id E) (φ:=MvPolynomial.eval j) (fun c=>MvPolynomial.eval_C c) hG
   (translate ι u P) (translate ι u Q) i hi
  rw[Polynomial.map_id,Polynomial.map_id,mul_comm (translate ι u Q),
   ←al4,←anF] at hh
  exact hh
 exact⟨hD,H _ _,H _ _⟩
end bhy.Basis
end
end
end aaa
end
end
end
section
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
section
namespace aaa
structure bjX where
 lo:ℕ
 hi:ℕ
 x:ℕ
 c:ℕ
 agK:ℕ
 graph:ℕ
 alpha:ℕ
 beta:ℕ
 cross:ℕ
namespace bjX
def wt(r:bjX)(d:ℕ):=r.x*r.x+2*r.x-d*d
def amg(r:bjX):Prop:=
  r.lo≤r.hi∧r.hi≤18334 ∧
  31008≤r.x∧r.x≤36798 ∧
  95000≤r.c∧r.c+2≤116000 ∧
  49584≤r.agK∧64000≤r.graph∧r.c≤r.cross ∧
  18334<r.alpha∧r.alpha<r.beta∧2*r.beta<262144∧r.alpha+10<65534 ∧
  r.alpha+r.beta+2=r.c ∧
  r.alpha*r.alpha+2*r.alpha+10≤r.c*(r.alpha-18334)+r.lo*r.lo ∧
  r.beta*r.beta+2*r.beta+10≤r.c*(r.beta-18334)+r.lo*r.lo ∧
  65532+r.hi≤r.cross∧r.cross≤262144 ∧
  (r.cross=262144∨(r.hi≤13500∧r.cross=178276+(65532+r.hi))) ∧
  (r.alpha+r.hi+2)*r.cross≤r.c*(65532+r.hi) ∧
  r.wt r.lo<r.agK*(r.x-18334) ∧
  r.wt r.lo+1600010≤r.graph*(r.x-18334) ∧
  (r.c+1)*r.agK+116000<7500000000 ∧
  (r.c+1)*r.graph*(max 64000 r.agK)≤524000000000000 ∧
  (r.x+r.hi+2)*1000000+r.wt r.lo≤51000000000 ∧
  r.wt r.lo+21000000≤(r.x-18334)*(r.agK+1190) ∧
  (r.c+1)*(r.agK+1190)≤89000^2∧r.agK≤73340
instance (r:bjX):Decidable r.amg:=by unfold amg;infer_instance
def chain:ℕ→ List bjX→Bool
 | l,[]=>decide (18334<l)
 | l,r :: rs=>decide (r.lo=l∧r.amg) && chain (r.hi+1) rs
theorem amI{d l:ℕ}{rs:List bjX}
  (h:chain l rs=true)(h₁:l≤d)(h₂:d≤18334):
  ∃r:bjX,r.amg∧r.lo≤d∧d≤r.hi:=by
 induction rs generalizing l with
 | nil=>
  simp[chain] at h
  omega
 | cons r rs ih=>
  rw[chain,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨hl,hr⟩,ht⟩
  by_cases h':d≤r.hi
  · exact⟨r,hr,hl.symm ▸ h₁,h'⟩
  · exact ih ht (by omega)
private def table:List bjX:=[
 ⟨0,2312,36669,97302,73340,73428,24507,72793,246120⟩,
 ⟨2313,2904,36525,98082,73048,73135,24301,73779,246712⟩,
 ⟨2905,3245,36480,98539,72877,72966,24185,74352,247053⟩,
 ⟨3246,3478,36378,98854,72761,72850,24107,74745,247286⟩,
 ⟨3479,3652,36352,99090,72674,72763,24049,75039,247460⟩,
 ⟨3653,3790,36300,99280,72605,72694,24004,75274,247598⟩,
 ⟨3791,3903,36271,99435,72548,72637,23967,75466,247711⟩,
 ⟨3904,3999,36247,99567,72500,72589,23936,75629,247807⟩,
 ⟨4000,4083,36226,99684,72457,72547,23909,75773,247891⟩,
 ⟨4084,4159,36224,99787,72419,72509,23884,75901,247967⟩,
 ⟨4160,4228,36224,99883,72384,72474,23862,76019,248036⟩,
 ⟨4229,4294,36173,99975,72352,72441,23841,76132,248102⟩,
 ⟨4295,4355,36157,100062,72320,72410,23822,76238,248163⟩,
 ⟨4356,4414,36143,100143,72291,72380,23803,76338,248222⟩,
 ⟨4415,4471,36128,100223,72262,72351,23785,76436,248279⟩,
 ⟨4472,4528,36114,100303,72233,72323,23767,76534,248336⟩,
 ⟨4529,4585,36099,100382,72204,72294,23749,76631,248393⟩,
 ⟨4586,4643,36096,100464,72175,72265,23731,76731,248451⟩,
 ⟨4644,4702,36096,100547,72145,72235,23712,76833,248510⟩,
 ⟨4703,4764,36096,100634,72114,72204,23693,76939,248572⟩,
 ⟨4765,4829,36037,100726,72080,72171,23673,77051,248637⟩,
 ⟨4830,4898,36020,100825,72045,72136,23652,77171,248706⟩,
 ⟨4899,4974,36001,100932,72007,72098,23628,77302,248782⟩,
 ⟨4975,5057,35980,101050,71965,72055,23603,77445,248865⟩,
 ⟨5058,5151,35968,101183,71918,72008,23574,77607,248959⟩,
 ⟨5152,5257,35977,101334,71863,71954,23542,77790,249065⟩,
 ⟨5258,5379,35935,101508,71803,71891,23505,78001,249187⟩,
 ⟨5380,5523,35907,101715,71731,71817,23462,78251,249331⟩,
 ⟨5524,5697,35852,101965,71645,71728,23410,78553,249505⟩,
 ⟨5698,5913,35796,102278,71537,71616,23346,78930,249721⟩,
 ⟨5914,6192,35735,102684,71397,71473,23265,79417,250000⟩,
 ⟨6193,6569,35632,103237,71209,71278,23158,80077,250377⟩,
 ⟨6570,7108,35491,104035,70939,70999,23008,81025,250916⟩,
 ⟨7109,7944,35277,105295,70521,70566,22785,82508,251752⟩,
 ⟨7945,9353,34903,107452,69796,69816,22429,85021,253161⟩,
 ⟨9354,11061,34148,109731,68347,68311,21913,87816,254869⟩,
 ⟨11062,13500,33002,113118,66156,66024,21242,91874,257308⟩,
 ⟨13501,15554,31008,115997,61954,64000,20324,95671,262144⟩,
 ⟨15555,16960,31008,115998,57245,64000,19540,96456,262144⟩,
 ⟨16961,18017,31008,115998,53638,64000,18951,97045,262144⟩,
 ⟨18018,18334,31008,115084,50721,64000,18482,96600,262144⟩]
private theorem anB:chain 0 table=true:=by decide+kernel
theorem amE{d:ℕ}(hd:d≤18334):
  ∃r:bjX,r.amg∧r.lo≤d∧d≤r.hi:=
 amI anB (Nat.zero_le d) hd
structure Valid(r:bjX) (d:ℕ):Prop where
 good:r.amg
 left:r.lo≤d
 right:d≤r.hi
theorem valid{d:ℕ}(hd:d≤18334):∃r:bjX,r.Valid d:=by
 obtain⟨r,hr,h₁,h₂⟩:=amE hd
 exact⟨r,hr,h₁,h₂⟩
namespace Valid
variable{r:bjX}{d:ℕ}(h:r.Valid d)
include h in
theorem aay:
  d≤18334∧31008≤r.x∧r.x≤36798 ∧
  95000≤r.c∧r.c+1≤116000∧49584≤r.agK∧64000≤r.graph ∧
  18334<r.alpha∧r.alpha<r.beta∧2*r.beta<262144∧r.alpha+10<65534 ∧
  r.alpha+r.beta+2=r.c:=by
 obtain⟨_,hd,hx,hx',hc,hc',hs,hg,_,ha,hb,hb',ha',he,_⟩:=h.good
 exact⟨h.right.trans hd,hx,hx',hc,by omega,hs,hg,ha,hb,hb',ha',he⟩
include h in
theorem af7:
  r.wt d<r.agK*(r.x-18334) ∧
  r.wt d+1600010≤r.graph*(r.x-18334) ∧
  (r.c+1)*r.agK+116000<7500000000 ∧
  (r.c+1)*r.graph*(max 64000 r.agK)≤524000000000000 ∧
  (r.x+d+2)*1000000+r.wt d≤51000000000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,h5,_⟩:=h.good
 have hw:r.wt d≤r.wt r.lo:=
  Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
 have hr:r.x+d+2≤r.x+r.hi+2:=
  Nat.add_le_add_right (Nat.add_le_add_left h.right _) _
 exact⟨lt_of_le_of_lt hw h1,(Nat.add_le_add_right hw _).trans h2,h3,h4,
  (Nat.add_le_add (Nat.mul_le_mul_right 1000000 hr) hw).trans h5⟩
include h in
theorem determinant{y:ℕ}(ha:r.alpha≤y)(hb:y≤r.beta):
  y*y+2*y+10≤r.c*(y-18334)+d*d:=by
 obtain⟨_,_,_,_,_,_,_,_,_,ha',_,_,_,he,h1,_⟩:=h.good
 have h2:=Nat.mul_le_mul h.left h.left
 have h4:r.c*18334+r.c*(y-18334)=r.c*y:=by
  rw[←Nat.mul_add,Nat.add_sub_of_le (by omega)]
 have h5:r.c*18334+r.c*(r.alpha-18334)=r.c*r.alpha:=by
  rw[←Nat.mul_add,Nat.add_sub_of_le (by omega)]
 have h6:y*y+r.alpha*r.beta≤y*r.alpha+y*r.beta:=by
  have hm:=Nat.mul_le_mul_left (r.beta-y) ha
  rw[Nat.sub_mul,Nat.sub_mul] at hm
  have h₁:=Nat.mul_le_mul_right r.alpha hb
  have h₂:=Nat.mul_le_mul_right y hb
  rw[mul_comm r.beta r.alpha] at h₁ hm
  rw[mul_comm r.beta y] at h₂ hm
  omega
 have h7:r.c*y=y*r.alpha+y*r.beta+2*y:=by rw[←he];ring
 have h8:r.c*r.alpha=r.alpha*r.alpha+r.alpha*r.beta+2*r.alpha:=by rw[←he];ring
 omega
end Valid
end bjX
end aaa
end
section
noncomputable section
namespace aaa.bjX
private theorem amQ{m c H h u t μ:ℝ}
  (hm:0< m)(hc:0≤c)(hcm:c≤ m)(hh:h≤H)
  (hμ:h≤ m*μ)(hprice:(u+H-t)*m≤c*H):
  u+h-t≤c*μ:=by
 apply le_of_mul_le_mul_right _ hm
 have h1:=mul_le_mul_of_nonneg_left hμ hc
 have h2:=mul_nonneg (sub_nonneg.mpr hcm) (sub_nonneg.mpr hh)
 linarith only[h1,h2,hprice]
namespace Valid
variable{r:bjX}{d:ℕ}(h:r.Valid d)
include h in
theorem ami{n μ u δ:ℝ}
  (hu:u≤65534+d)(hn:n≤262144)(hμ:0≤μ)(hle:μ≤1)
  (hδ:0≤δ)(hfloor:u-2≤n*μ)
  (hbulk:d≤13500→μ≤1/3→n*(1-μ)≤178276+4*δ):
  u-2≤(r.cross:ℝ)*(μ+δ/120000):=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcr,_⟩:=h.good
 rcases hcr with hfull | ⟨hsmall,hcross⟩
 · rw[hfull,Nat.cast_ofNat]
   linarith only[hfloor,mul_le_mul_of_nonneg_right hn hμ,hδ]
 have hc:(r.cross:ℝ)=178276+(65532+r.hi:ℝ):=by exact_mod_cast hcross
 have hl:(243438:ℝ)≤r.cross:=by
  linarith only[hc,Nat.cast_nonneg (α:=ℝ) r.hi]
 have ha:u-2≤65532+(r.hi:ℝ):=by
  have hd:(d:ℝ)≤r.hi:=by exact_mod_cast h.right
  linarith only[hu,hd]
 have hx:=mul_le_mul_of_nonneg_right hl hδ
 rcases le_or_gt μ (1/3) with hm|hm
 · have hb:=hbulk (h.right.trans hsmall) hm
   have h₁:=mul_le_mul_of_nonneg_right hfloor (sub_nonneg.mpr hle)
   have h₂:=mul_le_mul_of_nonneg_right hb hμ
   have h₃:=mul_le_mul_of_nonneg_right ha hμ
   have h₄:=mul_le_mul_of_nonneg_right hm hδ
   have h₅:=congrArg (fun v:ℝ=>v*μ) hc
   linarith only[h₁,h₂,h₃,h₄,h₅,hx,hδ]
 · have hh:(r.hi:ℝ)≤13500:=by exact_mod_cast hsmall
   linarith only[ha,hh,hm,hx,hδ,mul_le_mul_of_nonneg_right hl hμ]
include h in
theorem am5{μ h':ℝ}
  (hmax:h'≤65534+d)(hbound:h'-2≤r.cross*μ):
  (r.alpha:ℝ)+h'-65532≤r.c*μ:=by
 obtain⟨_,_,_,_,_,_,_,_,hcm,_,_,_,_,_,_,_,hh,_,hcr,hp,_⟩:=h.good
 have hm:(0:ℝ)<r.cross:=by exact_mod_cast (show 0<r.cross by omega)
 have hm':(65532:ℝ)+r.hi≤r.cross:=by exact_mod_cast hh
 have hh':h'-2≤(65532:ℝ)+r.hi:=by
  have h':(d:ℝ)≤r.hi:=by exact_mod_cast h.right
  linarith only[h',hmax]
 have hp':((r.alpha:ℝ)+r.hi+2)*r.cross≤(r.c:ℝ)*(65532+r.hi):=by
  exact_mod_cast hp
 have hfinal:=amQ (u:=(r.alpha:ℝ)) (t:=65530) (c:=(r.c:ℝ))
  hm (by positivity) (by exact_mod_cast hcm) hh' hbound (by linarith only[hp'])
 linarith only[hfinal]
include h in
theorem impossible{μ u s:ℝ}
  (hs:s≤r.alpha)(hu:u≤65534+d)(hcross:u-2≤(r.cross:ℝ)*μ)
  (hminor:(r.c:ℝ)*(s-18334+(r.beta-s)*μ) ≤
   s*s-(d:ℝ)*d+2*s+(r.beta-s)*(s+u-65533)):False:=by
 obtain⟨_,_,_,_,_,_,_,ha,hb,_,_,he⟩:=h.aay
 have hA:(r.alpha:ℝ)≤r.beta:=by exact_mod_cast hb.le
 have he':(r.alpha:ℝ)+r.beta+2=r.c:=by exact_mod_cast he
 have amJ:=h.determinant (le_refl _) hb.le
 have hl:(r.alpha:ℝ)*r.alpha+2*r.alpha+10 ≤
   (r.c:ℝ)*((r.alpha-18334:ℕ):ℝ)+(d:ℝ)*d:=by exact_mod_cast amJ
 rw[Nat.cast_sub ha.le,Nat.cast_ofNat] at hl
 have h1:=mul_le_mul_of_nonneg_left (h.am5 hu hcross)
  (sub_nonneg.mpr (hs.trans hA))
 have h2:=congrArg (fun x:ℝ=>x*(s-r.alpha)) he'
 linarith only[hminor,hl,h1,h2,hs,hA]
end Valid
end aaa.bjX
end
end
noncomputable section
namespace aaa
open Finset Polynomial ProximityPrize.Benchmark abk.Protocol
open scoped Classical
structure bjW(f:bhy) where
 support:Finset K
 inside:support⊆f.aaR
 weight:K→ℝ
 pos:∀z∈support,0≤weight z
 total: ∑z∈support,weight z=1
 atom:∀z∈support,262144*weight z≤5
namespace bjW
variable{f:bhy}(p:bjW f){s:Finset I}
def hit(i:I):= ∑z∈p.support,if i∈f.akt z then p.weight z else 0
theorem amM(i:I):0≤p.hit i:=by
 apply sum_nonneg
 intro z hz
 exact ite_nonneg (p.pos z hz) le_rfl
theorem amL(i:I):p.hit i≤1:=by
 rw[←p.total]
 apply sum_le_sum
 intro z hz
 split_ifs
 · exact le_rfl
 · exact p.pos z hz
theorem anA(s:Finset I):
  ∑i∈s,p.hit i =
   ∑z∈p.support,p.weight z*((s ∩ f.akt z).card:ℝ):=by
 unfold hit
 rw[sum_comm]
 apply sum_congr rfl
 intro z _
 rw[←sum_filter,show s.filter (fun i=>i∈f.akt z)=s ∩ f.akt z by
  ext i;simp,sum_const,nsmul_eq_mul,mul_comm]
theorem except(v:K→ℕ)(a:ℕ)(z:K)
  (hd:v z≤262144)
  (hs:∀y∈p.support,y≠z→v y≤a):
  ∑y∈p.support,p.weight y*(v y:ℝ)≤a+5:=by
 calc
  _≤ ∑y∈p.support,(p.weight y*(a:ℝ)+if y=z then 5 else 0):=by
   apply sum_le_sum
   intro y hy
   by_cases he:y=z
   · subst y
     rw[ite_eq_left rfl]
     have hd':(v z:ℝ)≤262144:=by exact_mod_cast hd
     have hz:=mul_le_mul_of_nonneg_left hd' (p.pos z hy)
     have hn:=mul_nonneg (p.pos z hy) (Nat.cast_nonneg (α:=ℝ) a)
     linarith only[p.atom z hy,hz,hn]
   · rw[ite_eq_right he,add_zero]
     exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
  _≤_:=by
   rw[sum_add_distrib, ←sum_mul,p.total,one_mul,sum_ite_eq']
   split_ifs<;>linarith
theorem amK(b:f.Basis)(hd:b.d≤13500){i:I}
  (hmin:∀j∈s,p.hit i≤p.hit j)(hi:1-p.hit i≤1/3)
  (z:K)(hz:z∈p.support):
  (s ∩ f.akt z).card≤178276+4*b.aln z:=by
 have hs: ∑j∈s ∩ f.akt z,p.hit j≤131081:=by
  rw[p.anA]
  have hh:=p.except (fun y=>((s ∩ f.akt z) ∩ f.akt y).card) 131076 z
   (by rw[←IRSProfile.card_index];exact card_le_univ _) (by
     intro y hy hne
     have hd:=f.ayl (p.inside hz) (p.inside hy) hne.symm
     rw[inter_assoc]
     exact(card_le_card (inter_subset_right (s₁:=s))).trans (hd.trans (by decide)))
  exact hh.trans_eq (by norm_num)
 have hf:∀j∈s ∩ f.akt z,(2:ℝ)/3≤p.hit j:=by
  intro j hj
  exact le_trans (by linarith only[hi]) (hmin j (mem_inter.mp hj).1)
 have hconst:=(sum_le_sum hf).trans hs
 rw[sum_const,nsmul_eq_mul] at hconst
 have hu:(s ∩ f.akt z).card≤196630:=by
  exact_mod_cast (show((s ∩ f.akt z).card:ℝ)≤196630 by linarith only[hconst])
 have ht:(s ∩ f.akt z).card≤(f.akt z).card:=card_le_card inter_subset_right
 unfold bhy.Basis.aln
 omega
def amv(b:f.Basis):= ∑z∈p.support,p.weight z*(b.aln z:ℝ)
theorem aml(b:f.Basis)(hd:b.d≤13500){i:I}
  (hmin:∀j∈s,p.hit i≤p.hit j)(hi:1-p.hit i≤1/3):
  (s.card:ℝ)*(1-(1-p.hit i))≤178276+4*p.amv b:=by
 rw[sub_sub_cancel]
 have h:=sum_le_sum hmin
 rw[sum_const,nsmul_eq_mul,p.anA] at h
 refine h.trans ?_
 calc
  _≤ ∑z∈p.support,(p.weight z*178276+4*(p.weight z*(b.aln z:ℝ))):=by
   apply sum_le_sum
   intro z hz
   have hc:((s ∩ f.akt z).card:ℝ)≤178276+4*(b.aln z:ℝ):=by
    exact_mod_cast p.amK b hd hmin hi z hz
   exact(mul_le_mul_of_nonneg_left hc (p.pos z hz)).trans_eq (by ring)
  _=_:=by rw[sum_add_distrib, ←sum_mul, ←mul_sum,p.total,one_mul];rfl
theorem amD(v:K→ℕ)(a:ℕ)(z:K)
  (hd:v z≤a+83868)
  (hs:∀y∈p.support,y≠z→v y≤a):
  ∑y∈p.support,p.weight y*(v y:ℝ)≤a+2:=by
 calc
  _≤ ∑y∈p.support,(p.weight y*(a:ℝ)+if y=z then 2 else 0):=by
   apply sum_le_sum
   intro y hy
   by_cases he:y=z
   · subst y
     rw[ite_eq_left rfl]
     have hd':(v z:ℝ)≤(a:ℝ)+83868:=by exact_mod_cast hd
     have hz:=mul_le_mul_of_nonneg_left hd' (p.pos z hy)
     linarith only[p.atom z hy,hz]
   · rw[ite_eq_right he,add_zero]
     exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
  _≤_:=by
   rw[sum_add_distrib, ←sum_mul,p.total,one_mul,sum_ite_eq']
   split_ifs<;>linarith
theorem reduced(b:Duo P1.node f.r s 131076)(hsz:s.card≤b.a+83868):
  ∑i∈s,p.hit i≤(b.a:ℝ)+2:=by
 let v (y:K):=(s ∩ f.akt y).card
 rw[p.anA]
 have singled:∃z:K, ∀y,y∈p.support→y≠z→ b.P≠f.g y*b.Q:=by
  by_cases he:∃z∈p.support,b.P=f.g z*b.Q
  · obtain⟨z,hz,hp⟩:=he
    refine⟨z,fun y hy hne H=> ?_⟩
    have hq:b.Q≠0:=by
     intro h
     apply b.amA
     simp[hp,h]
    exact f.distinct (p.inside hy) (p.inside hz) hne
     (mul_right_cancel₀ hq (H.symm.trans hp))
  · exact⟨0,fun y hy _ hp=>he ⟨y,hy,hp⟩⟩
 obtain⟨z,hz⟩:=singled
 apply p.amD v b.a z
 · exact(card_le_card (inter_subset_left (s₁:=s) (s₂:=f.akt z))).trans hsz
 intro y hy hne
 have ht:v y≤(b.P-f.g y*b.Q).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (hz y hy hne)) P1.node.injective.injOn
  intro i hi
  obtain⟨hi,hj⟩:=mem_inter.mp hi
  rw[eval_sub,eval_mul,f.am3.mp hj,b.left i hi,sub_self]
 apply ht.trans
 apply(natDegree_sub_le ..).trans
 refine max_le b.akj.num ?_
 rcases b.akj.den with hq|hq
 · simp[hq]
 apply natDegree_mul_le.trans
 have:=f.degree (p.inside hy)
 omega
theorem amG(b:Duo P1.node f.r s 131076)(hs:s.Nonempty)
  (hsz:s.card≤b.a+83868):
  ∃i∈s,0≤1-p.hit i ∧
   (s.card:ℝ)-b.a-2≤ s.card*(1-p.hit i)∧(∀j∈s,p.hit i≤p.hit j):=by
 obtain⟨i,hi,hmin⟩:=exists_min_image s p.hit hs
 refine⟨i,hi,sub_nonneg.mpr (p.amL i),?_,hmin⟩
 · have hx:=(sum_le_sum hmin).trans (p.reduced b hsz)
   rw[sum_const,nsmul_eq_mul] at hx
   linarith only[hx]
theorem anx(i:I)(x y:ℝ):
  ∑z∈p.support,p.weight z*(if i∈f.akt z then x else y) =
   x+(y-x)*(1-p.hit i):=by
 calc
  _= ∑z∈p.support,(p.weight z*y+(x-y)*
    (if i∈f.akt z then p.weight z else 0)):=by
   apply sum_congr rfl
   intro z _
   split_ifs<;>ring
  _=_:=by
   rw[sum_add_distrib, ←sum_mul, ←mul_sum,p.total]
   unfold hit
   ring
theorem am4(b:f.Basis){r:bjX}(hr:r.Valid b.d)
  (g:Duo P1.node f.r s 131076)(hs:s.Nonempty){x₀ A:ℕ}
  (hx₁:b.d≤x₀)(hx₂:x₀≤r.alpha)
  (ha:A+g.a+65534≤x₀+s.card)
  (hm:∀i∈s,(r.c:ℝ) *
    ∑z∈p.support,p.weight z*(if i∈f.akt z then ((x₀-b.akp z:ℕ):ℝ)
     else ((r.beta-b.akp z:ℕ):ℝ)) ≤
    ((x₀*x₀-b.d*b.d+2*x₀+(r.beta-x₀)*(A+1):ℕ):ℝ)):False:=by
 have bound:=b.anj P1.node.injective g (subset_univ _)
 have hsize:s.card≤65534+b.d+g.a:=by
  have:=b.akD
  have:=b.ali
  have:=g.sum
  omega
 have hsz:s.card≤g.a+83868:=by have:=b.range;omega
 obtain⟨i,hi,hμ,hfloor,hmin⟩:=p.amG g hs hsz
 have hu:(s.card:ℝ)-g.a≤65534+b.d:=by
  rw[sub_le_iff_le_add]
  exact_mod_cast hsize
 have hn:(s.card:ℝ)≤262144:=by
  exact_mod_cast (show s.card≤262144 by rw[←IRSProfile.card_index];exact card_le_univ _)
 have hδ:0≤p.amv b:=
  sum_nonneg (fun z hz=>mul_nonneg (p.pos z hz) (Nat.cast_nonneg _))
 have hcross:=hr.ami hu hn hμ
  (by linarith only[p.amM i]) hδ hfloor (fun hd=>p.aml b hd hmin)
 apply hr.impossible (s:=(x₀:ℝ)) (by exact_mod_cast hx₂) hu hcross
 obtain⟨_,_,_,_,amP,_,_,hα,hβ,_,_,he⟩:=hr.aay
 have hbx:x₀≤r.beta:=hx₂.trans hβ.le
 have hbx':(x₀:ℝ)≤r.beta:=by exact_mod_cast hbx
 have hA:(A:ℝ)+g.a+65534≤x₀+(s.card:ℝ):=by exact_mod_cast ha
 have hA':=mul_le_mul_of_nonneg_left
  (show(A:ℝ)+1≤x₀+((s.card:ℝ)-g.a)-65533 by linarith only[hA])
  (sub_nonneg.mpr hbx')
 have hc:=hm i hi
 have hupper:(r.beta:ℝ)≤120000:=by
  exact_mod_cast (show r.beta≤120000 by omega)
 have hgap:(r.beta:ℝ)-x₀≤120000:=by
  linarith only[hupper,Nat.cast_nonneg (α:=ℝ) x₀]
 have hgain:(x₀:ℝ)-18334+(r.beta-x₀)*(1-p.hit i+p.amv b/120000) ≤
   ∑z∈p.support,p.weight z*(if i∈f.akt z then ((x₀-b.akp z:ℕ):ℝ)
     else ((r.beta-b.akp z:ℕ):ℝ)):=by
  calc
   _≤(x₀:ℝ)-18334+(r.beta-x₀)*(1-p.hit i)+p.amv b:=by
    linarith only[mul_le_mul_of_nonneg_right hgap hδ]
   _=(∑z∈p.support,p.weight z*(if i∈f.akt z then (x₀:ℝ)-18334
     else (r.beta:ℝ)-18334))+p.amv b:=by rw[p.anx];ring
   _≤_:=by
    unfold amv
    rw[←sum_add_distrib]
    apply sum_le_sum
    intro z hz
    rw[←mul_add]
    apply mul_le_mul_of_nonneg_left _ (p.pos z hz)
    have hbase (w:ℕ):(w:ℝ)-18334+b.aln z≤((w-b.akp z:ℕ):ℝ):=by
     have h:w+b.aln z≤w-b.akp z+18334:=by
      unfold bhy.Basis.akp
      have hh:b.aln z≤18334:=(min_le_left ..).trans (Nat.sub_le ..)
      omega
     have h':=(Nat.cast_le (α:=ℝ)).mpr h
     rw[Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at h'
     linarith only[h']
    split_ifs<;>exact hbase _
 have hw:=(mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg (α:=ℝ) r.c)).trans hc
 rw[Nat.cast_add,Nat.cast_add,Nat.cast_sub (Nat.mul_le_mul hx₁ hx₁)] at hw
 push_cast at hw
 rw[Nat.cast_sub hbx] at hw
 linarith only[hw,hA']
end bjW
end aaa
end
noncomputable section
namespace aaa
open Polynomial Finset ProximityPrize.Benchmark abk.Protocol
open scoped Classical
section
variable{E F σ:Type} [Field E][Field F]{f:bhy}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
namespace bhz
variable(h:bhz b ι u φ ρ D P Q V W v n)
include h in
theorem anf(p:Primitive V W b.d x t)(ht:0<t):
  (b.shift ι u).akT ρ p.A p.B≠0:=by
 let d:=b.shift ι u
 exact p.akW d ρ v h.ae6 ht h.left h.right
end bhz
end
section
variable{E F σ:Type} [Field E][Field F]{f:bhy}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
theorem bjZ{k:ℕ}(hk:k=262144)(hx:x≤65534):
  196610+x<k+131076:=by omega
theorem bjY{s:Finset I}{a t:ℕ}(h:t+a+sᶜ.card=196610+x):
  t+a+65534≤x+s.card:=by
 have hs:=card_add_card_compl s
 rw[IRSProfile.card_index] at hs
 omega
namespace bhz
variable(h:bhz b ι u φ ρ D P Q V W v n)
include h in
theorem residual(p:Primitive V W b.d x t)(ht:0<t)(hx:x≤65534):
  ∃(s:Finset I) (g:Duo P1.node f.r s 131076) (A:ℕ),
   s.Nonempty∧A+g.a+65534≤x+s.card ∧
   Nonempty ((b.shift ι u).Residual (g.shift ι u) ρ p.A p.B A):=by
 let d:=b.shift ι u
 have hq:=h.anf p ht
 have ha:d.a+p.A.natDegree≤196610+x:=by
  change b.a+p.A.natDegree≤_
  have:=b.akD
  have:=p.aj7
  omega
 have hb:d.b+p.B.natDegree≤196610+x:=by
  change b.b+p.B.natDegree≤_
  have:=b.ali
  have:=p.aj8
  omega
 have hn:=bjZ (k:=Fintype.card I) IRSProfile.card_index hx
 obtain⟨s,g,A,hs,hA,hG⟩:=d.ank (n:=196610+x) ha hb hq hn
 exact⟨s,g,A,hs,bjY hA,hG⟩
end bhz
end
end aaa
end
end
end
section
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
section
open Polynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
section
variable{E F σ:Type} [Field E][Field F]{f:bhy}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}{r:bjX}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
structure bj0(b:f.Basis) (ι:K →+* E) (u:E)
  (φ:MvPolynomial σ E →+* F)(D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (n:ℕ)(r:bjX) where
 valid:r.Valid b.d
 amB:2*r.beta≤n
 p:bjW f
 j:K→σ→E
 afs:∀z∈p.support,b.ajY ι u D P Q n z (j z)
 cut:∀(R:MvPolynomial σ E) (height:ℕ) (order:K→ℕ),
  φ R≠0→ Cost D P Q n height R→(∀z∈p.support,order z≤262144) →
  (∀z∈p.support,ajV φ (j z) (order z) R) →
  (r.c:ℝ)*(∑z∈p.support,p.weight z*(order z:ℝ))≤(height:ℝ)
namespace bj0
variable(C:bj0 b ι u φ D P Q n r)
 (h:bhz b ι u φ ρ D P Q V W v n)
include C in
theorem singular(h₁:r.alpha≤y)(h₂:y≤r.beta):
  φ (square P Q (y+b.d) (y-b.d)).det=0:=by
 by_contra hne
 obtain⟨hd,_,_,_,_,_,_,ha,_,hbeta,_,_⟩:=C.valid.aay
 have hy:18334≤y:=ha.le.trans h₁
 have hn:2*y≤n:=(Nat.mul_le_mul_left _ h₂).trans C.amB
 generalize hδ:(18334:ℕ)=δ at hd hy
 have hs (z:K) (hz:z∈C.p.support):=
  bhy.Basis.ajY.square (C.afs z hz) (C.p.inside hz) hδ hy hn
 have hk:=C.cut _ _ (fun _=>y-δ) hne (alC (hd.trans hy) hn)
  (fun _ _=>by omega) (fun z hz=>Ideal.mem_sup_right (hs z hz))
 rw[←hδ,←sum_mul,C.p.total,one_mul] at hk
 have hx:r.c*(y-18334)≤y*y-b.d*b.d+2*y:=by exact_mod_cast hk
 have hdy:=Nat.mul_le_mul (hd.trans hy) (hd.trans hy)
 have he:=C.valid.determinant h₁ h₂
 omega
include C h in
theorem primitive:∃x,b.d≤x∧x<r.alpha ∧
  Nonempty (Primitive V W b.d x (r.beta+x)):=by
 obtain⟨hd,_,_,_,_,_,_,ha,hb,_,_,_⟩:=C.valid.aay
 refine amT (hd.trans_lt ha) hb.le h.akF h.akG ?_
 intro y h₁ h₂
 have hn:2*y≤n:=(Nat.mul_le_mul_left _ h₂).trans C.amB
 exact(h.ak6.alG (by omega:y+b.d+(y-b.d)≤n)).mp (C.singular h₁ h₂)
include C h in
theorem impossible : False := by
  obtain ⟨hd,_,_,_,_,_,_,ha,hb,hbeta,halpha,_⟩ := C.valid.aay
  obtain ⟨x,hx,hx',p⟩ := C.primitive h
  let p' := Classical.choice p
  obtain ⟨s,g,T,hs,hT,H⟩ := h.residual p' (by omega) (by omega)
  let e : (Fin (x+r.beta) ⊕ Fin (r.beta-x)) ≃ Col (r.beta+b.d) (r.beta-b.d) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hm : x+r.beta ≤ n := (show x+r.beta ≤ 2*r.beta by omega).trans C.amB
  let c := Classical.choice (p'.common h.coeff h.ak6 h.akF
    (by omega) (by omega) (by omega) (by omega) hm (by omega) e)
  apply C.p.am4 b C.valid g hs hx hx'.le hT
  intro i hi
  obtain ⟨R,hne,hw,ho⟩ := bhy.Basis.ale (Classical.choice H)
    h.ae6 hx (hx'.trans hb) (ha.trans hb).le C.amB e c hi
  have hc := C.cut R _ (fun z => if i ∈ f.akt z then x-b.akp z else r.beta-b.akp z) hne hw
    (fun z _ => by split_ifs <;> omega) (fun z hz => ho z (C.p.inside hz) _ (C.afs z hz))
  simpa only [Nat.cast_ite] using hc
end bj0
end
section
variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t l h c:ℕ}
 {T:Finset K}{S:Ideal (MvPolynomial τ E)}{r:bjX}{j:K→τ→E}
namespace bhz
variable(H:bhz b ι u φ ρ D P Q V W v n)
include H in
theorem am7(hn:0<n):
  ∃G,Cost D P Q n 1 G∧ ∀c,φ G≠ρ c:=by
 have hL:=H.ak6.left 0 hn
 have hR:=H.ak6.right 0 hn
 rw[pow_zero,one_mul] at hL hR
 let d:=b.shift ι u
 by_cases hq:eval 0 d.Q≠0
 · refine⟨P.coeff 0,fun w c _ hB=> ?_,?_⟩
   · simpa only[zero_mul,zero_add,one_mul] using hB.left 0 hn
   rw[hL]
   exact am6 H.agu hq H.left
 have hs:eval 0 d.S≠0:=by
  intro hs
  apply d.amb H.ae6
  rw[not_not.mp hq,hs,mul_zero,zero_mul,sub_zero]
 refine⟨Q.coeff 0,fun w c _ hB=> ?_,?_⟩
 · simpa only[zero_mul,zero_add,one_mul] using hB.right 0 hn
 rw[hR]
 exact am6 H.agu hs H.right
include H in
theorem separator(hn:0<n)(x:σ→E):
  ∃G,φ G≠0∧Cost D P Q n 1 G∧ajV φ x 1 G:=by
 obtain⟨G,hG,hc⟩:=H.am7 hn
 refine⟨G-MvPolynomial.C (MvPolynomial.eval x G),?_,fun w c hD hB=> ?_,?_⟩
 · rw[map_sub,H.coeff,sub_ne_zero]
   exact hc _
 · exact(hG w c hD hB).sub ((abo.const _).mono (Nat.zero_le _))
 apply Ideal.mem_sup_right
 rw[afF,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]
end bhz
namespace Chart
variable(C:Chart φ S D P Q n l)
 (hl:amf S T j l r.c 262144 t)
 (H:bhz b ι u φ ρ D P Q V W v n)
include C H hl in
theorem bj3(hr:r.Valid b.d)(hn:0<n){z:K}(hz:z∈T):
  262144*amf.weight S T j t z≤5:=by
 let ord:=fun y:K=>if z=y then 1 else (0:ℕ)
 obtain⟨G,hG,hc,he⟩:=H.separator hn (C.point (j z))
 have hh:=C.amu hl (ord:=ord) hG hc
  (fun _ _=>by unfold ord;split_ifs<;>decide) (by
   intro y hy
   unfold ord
   split_ifs with h
   · subst y
     exact he
   apply Ideal.mem_sup_right
   exact aku.mpr fun _ h'=>(Nat.not_lt_zero _ h').elim)
 have hh':(r.c:ℝ)*amf.weight S T j t z≤1:=by
  simpa[ord,mul_ite,hz] using hh
 have hc:(95000:ℝ)≤r.c:=by exact_mod_cast hr.aay.2.2.2.1
 have hp:0≤amf.weight S T j t z:=by unfold amf.weight;positivity
 linarith only[hh',mul_le_mul_of_nonneg_right hc hp,hp]
include C H in
theorem bj5(hr:r.Valid b.d)(hn:2*r.beta≤n)
  (ht:T⊆f.aaR)(hu:Set.InjOn j (T:Set K))(hs:S.IsPrime)(hd:dim S=1)
  (hj:∀z∈T,b.ajY ι u D P Q n z (C.point (j z))):
  Cap (volume S (T.image j)) 1 (amx S l r.c):=by
 by_contra agl
 obtain⟨m,hm⟩:=am8 agl (262144*l)
 rw[Nat.cast_mul,Nat.cast_ofNat] at hm
 have h₀:amf S T j l r.c 262144 m:=⟨hs,hd,hu,C.scale,hm⟩
 have hp:0<n:=by
  obtain⟨_,_,_,_,_,_,_,ha,hb,_⟩:=hr.aay
  omega
 let p:bjW f:=⟨T,ht,amf.weight S T j m,
  fun z _=>by unfold amf.weight;positivity,h₀.total,
  fun z hz=>C.bj3 h₀ H hr hp hz⟩
 let curve:bj0 b ι u φ D P Q n r:=
  ⟨hr,hn,p,fun z=>C.point (j z),hj,fun R h order hne hc ho hv=>
   C.amu h₀ hne hc ho hv⟩
 exact curve.impossible H
end Chart
end
section
variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}
namespace bhy.Basis
theorem anu(b:f.Basis)(ι:K →+* E)(u:E)
  (hf:∀i,ak0 ι u i≠0)
  (hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)(hn:0<n):
  bhz b ι u φ ρ D (b.anr ι u D G n) (b.ans ι u D G n)
   ((translate ι u b.P).map ρ-(translate ι u b.Q).map ρ*anG φ D G n)
   ((translate ι u b.R).map ρ-(translate ι u b.S).map ρ*anG φ D G n)
   (φ (G 0)) n:=by
 refine⟨hφ,hf,hm,⟨hD,amz hφ (anH hD G) _ _,
  amz hφ (anH hD G) _ _⟩,?_,?_⟩
 · rw[eval_sub,eval_mul,anI φ D G hn,mul_comm _ (φ (G 0))]
   rfl
 rw[eval_sub,eval_mul,anI φ D G hn,mul_comm _ (φ (G 0))]
 rfl
end bhy.Basis
end
end
section
open MvPolynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ τ:Type} [Field E][Field F]
 {f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}
namespace Embedding
variable(B:Embedding E σ τ)
variable[Finite τ]{r:bjX}{T:Finset K}{j:K→σ→E}
theorem bj5(hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:0<l)
  (hf:∀i,ak0 ι u i≠0)(hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)
  (h:B.amh D (b.anr ι u D G n) (b.ans ι u D G n) n l)
  (hd:dim (B.pull (RingHom.ker φ))=1)
  (ht:T⊆f.aaR)(hj:Set.InjOn j (T:Set K))
  (hu:∀z∈T,eval (j z) D≠0)
  (hG:∀z∈T, ∀i<n,eval (j z) (G i) =
   (eval (j z) D)^i*(translate ι u (f.g z)).coeff i):
  Cap (volume (B.pull (RingHom.ker φ)) (T.image (B.image ∘ j))) 1
   (amx (B.pull (RingHom.ker φ)) l r.c):=by
 have hi:0<n:=by
  obtain⟨_,_,_,_,_,_,_,ha,hb,_⟩:=hr.aay
  omega
 have H:=b.anu ι u hf hφ hD hm hi
 have hp:(B.pull (RingHom.ker φ)).IsPrime:=
  (RingHom.ker_isPrime φ).comap B.afH
 have hji:Set.InjOn (B.image ∘ j) (T:Set K):=
  fun _ hx _ hy he=>hj hx hy (B.image_inj he)
 refine(B.aeX φ hl h).bj5 H hr hn ht hji hp hd (fun z hz=> ?_)
 rw[Function.comp_apply,B.amo]
 exact b.anv ι u z (hu z hz) (hG z hz)
end Embedding
end
section
open MvPolynomial Finset abk.Geometry
open scoped Classical
variable{E σ:Type} [Field E][Fintype σ]{n a b c l:ℕ}
namespace Box
variable(p:Box σ)
theorem bj7{f:bhy}(B:f.Basis)(ι:abk.Protocol.K →+* E)
  (u:E){D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
  (ha:l*a≤p.a)(hb:l*b≤p.b)
  (h₁:abo p.S a D)(h₂:abo p.T b D)
  (h₃:∀i<n,abo p.S (i*a+a) (G i))
  (h₄:∀i<n,abo p.T (i*b+b) (G i)):
  (p.aeX E).amh D (B.anr ι u D G n) (B.ans ι u D G n) n l:=by
 intro R h hR
 exact p.power (hR _ _ h₁ (B.ant ι u h₁ h₃))
  (hR _ _ h₂ (B.ant ι u h₂ h₄)) ha hb
end Box
end
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
section
variable{E F σ:Type} [Field E][Field F][Fintype σ]
 {f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n a c l:ℕ}{r:bjX}
 {T:Finset K}{j:K→σ→E}{B:Box σ}
structure bj2(f:bhy) (ι:K →+* E) (u:E) (j:K→σ→E)
  (T:Finset K)(B:Box σ)(l n:ℕ)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E):Prop where
 scale:0<l
 ae6:∀i,ak0 ι u i≠0
 inside:T⊆f.aaR
 inj:Set.InjOn j (T:Set K)
 unit:∀z∈T,eval (j z) D≠0
 agt:∀z∈T, ∀i<n,eval (j z) (G i) =
   (eval (j z) D)^i*(translate ι u (f.g z)).coeff i
 first:∃a,l*a≤B.a∧abo B.S a D ∧
  ∀i<n,abo B.S (i*a+a) (G i)
 second:∃c,l*c≤B.b∧abo B.T c D ∧
  ∀i<n,abo B.T (i*c+c) (G i)
attribute [-instance] Fintype.decidablePiFintype in
theorem bj2.cap(h:bj2 f ι u j T B l n D G)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)
  (hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)
  (hd:dim (RingHom.ker φ)=1):
  Cap (volume (RingHom.ker φ) (T.image j)) 1
   (((r.c:ℚ)*leading B (RingHom.ker φ))/l):=by
 obtain⟨a,ha,h₁,h₃⟩:=h.first
 obtain⟨c,hc,h₂,h₄⟩:=h.second
 have H:(B.aeX E).amh D (b.anr ι u D G n) (b.ans ι u D G n) n l:=
  B.bj7 b ι u ha hc h₁ h₂ h₃ h₄
 have he:=(B.aeX E).bj5 hr hn h.scale h.ae6 hφ hD hm H
  (((B.aeX E).dimension _).trans hd) h.inside h.inj h.unit h.agt
 rw[←Finset.image_image,(B.aeX E).volume_eq] at he
 exact he
end
section
variable{E σ:Type} [Field E][Fintype σ]{d:Derivation ℤ E E}
 {w:σ→ℕ}{n c:ℕ}{P:MvPolynomial σ E}
namespace aeH
variable(m:aeH E σ)
variable{f:bhy}{ι:K →+* E}{u:E}{j:K→σ→E}
 {T:Finset K}{B:Box σ}{a l:ℕ}
theorem bj8(h:∀z∈T,m.Regular d (j z))
  (h₀:∀z∈T,j z m.value=(translate ι u (f.g z)).coeff 0)
  (hd:∀c,d (ι c)=0)(hu:d u=1)
  (hc:∀i,i+1<n→(i+1:E)≠0)
  (z:K)(hz:z∈T)(i:ℕ)(hi:i<n):
  eval (j z) (m.flow d i) =
   (eval (j z) m.D)^i*(translate ι u (f.g z)).coeff i:=
 (h z hz).run (fun i=>(translate ι u (f.g z)).coeff i)
  (h₀ z hz) (aoQ hd hu (f.g z)) hc i hi
theorem bj6(h:∀z∈T,m.Regular d (j z))
  (h₀:∀z∈T,j z m.value=(translate ι u (f.g z)).coeff 0)
  (hd:∀c,d (ι c)=0)(hu:d u=1)
  (hc:∀i,i+1<n→(i+1:E)≠0)
  (hf:∀i,ak0 ι u i≠0)(ht:T⊆f.aaR)
  (hj:Set.InjOn j (T:Set K))(hl:0<l)
  (h₁:m.Small B.S a)(h₂:m.Small B.T c)
  (ha:l*a≤B.a)(hb:l*c≤B.b):
  bj2 f ι u j T B l n m.D (m.flow d):=
 ⟨hl,hf,ht,hj,fun z hz=>(h z hz).unit,m.bj8 h h₀ hd hu hc,
  ⟨a,ha,h₁.denom,fun i _=>h₁.flow d i⟩,
  ⟨c,hb,h₂.denom,fun i _=>h₂.flow d i⟩⟩
end aeH
end
end
section
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
variable{E σ τ J:Type} [Field E][Fintype σ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}
open abk.Protocol
variable{f:bhy}{basis:f.Basis}{ι:K →+* E}{X₀:E}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}{n:ℕ}{r:bjX}
 {U S:Finset K}{j:K→σ→E}{B:Box σ}
omit [Fintype σ] in
theorem bj2.sub(h:bj2 f ι X₀ j U B l n D G)(hs:S⊆U):
  bj2 f ι X₀ j S B l n D G:=
 ⟨h.scale,h.ae6,Subset.trans hs h.inside,h.inj.mono hs,
  fun z hz=>h.unit z (hs hz),fun z hz=>h.agt z (hs hz),h.first,h.second⟩
attribute [-instance] Fintype.decidablePiFintype in
theorem bj2.apr (h : bj2 f ι X₀ j U B l n D G)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hv : Set.InjOn (fun z => eval (j z) (G 0)) (U : Set K))
    (hp : P.IsPrime) (hd : dim P = 1) (hs : ∀ z ∈ U, j z ∈ zeroLocus E P) :
    Cap (load P U j (fun _ => 1)) 1 (((r.c:ℚ)/l)*coeff (B.aeX E) P 1) := by
  by_cases hu : U.card ≤ 1
  · refine agq hd ?_
    rw [le_div_iff₀ (Nat.cast_pos.mpr h.scale)]
    exact_mod_cast (Nat.mul_le_mul_right l hu).trans (by simpa using hl)
  obtain ⟨z,hz,z',hz',hne⟩ := Finset.one_lt_card.mp (lt_of_not_ge hu)
  obtain ⟨F,inst,φ,rfl⟩ := aot hp
  let ρ : E →+* F := φ.comp MvPolynomial.C
  have he {p : MvPolynomial σ E} (a : K) (ha : a ∈ U) (h₀ : φ p = 0) :
      eval (j a) p = 0 := by
    rw [←aeval_eq_eval]
    exact hs a ha p h₀
  have hD : φ D ≠ 0 := fun h₀ => h.unit z hz (he z hz h₀)
  have hm (c : E) : φ (G 0) ≠ ρ c := by
    intro h₀
    have h₁ : φ (G 0 - MvPolynomial.C c) = 0 := by rw [map_sub];exact sub_eq_zero.mpr h₀
    have h₂ (a : K) (ha : a ∈ U) : eval (j a) (G 0) = c := by
      have h₃ := he a ha h₁
      rwa [eval_sub,eval_C,sub_eq_zero] at h₃
    exact hne (hv hz hz' ((h₂ z hz).trans (h₂ z' hz').symm))
  have hh := h.cap hr hn (ρ:=ρ) (fun _ => rfl) hD hm hd
  have hq : leading B (RingHom.ker φ) = coeff (B.aeX E) (RingHom.ker φ) 1 := by
    rw [leading,Polynomial.leadingCoeff,coeff]
    exact congrArg _ (((B.aeX E).dimension _).trans hd)
  rw [aph h.inj,div_mul_eq_mul_div,←hq]
  exact hh
theorem bj2.all (h : bj2 f ι X₀ j U B l n D G)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hv : Set.InjOn (fun z => eval (j z) (G 0)) (U : Set K)) :
    aeR (B.aeX E) I U j (fun _ => 1) 1 ((r.c:ℚ)/l) := by
  intro P _ hp hd
  rw [←agp]
  exact (h.sub ago).apr hr hn hl (hv.mono ago) hp hd
    (fun _ hz => (agr.mp hz).2)
end
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
section
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:bhy}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:bjX}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
structure bj1(f:bhy) (ι:K →+* E) (u:E) (d:Derivation ℤ E E)
  (j:K→ Coord→E)(T:Finset K)(i:Coord)(n:ℕ):Prop where
 constant:∀c,d (ι c)=0
 unit:d u=1
 char:∀m,m+1<n→(m+1:E)≠0
 ae6:∀a,ak0 ι u a≠0
 inside:T⊆f.aaR
 values:Set.InjOn (fun z=>j z 0) (T:Set K)
 init:∀z∈T,j z 0=(translate ι u (f.g z)).coeff 0
 aeW:∀z∈T,Aligned d (j z) i
theorem bj1.inj(h:bj1 f ι u d j T i n):Set.InjOn j (T:Set K):=
 fun _ hz _ hy h'=>h.values hz hy (congrFun h' 0)
theorem bj1.sub{a:Coord}(h:bj1 f ι u d j T i n)
  (hs:S⊆T)(ha:a≤ i):bj1 f ι u d j S a n:=
 ⟨h.constant,h.unit,h.char,h.ae6,Subset.trans hs h.inside,h.values.mono hs,
  fun z hz=>h.init z (hs hz),fun z hz=>(h.aeW z (hs hz)).sub ha⟩
end
section
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:bhy}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:bjX}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{M:aeH E Coord}{c:ℚ}
def aeH.bj4(M:aeH E Coord)(d:Derivation ℤ E E)
  {f:bhy}(basis:f.Basis)(ι:K →+* E)(u:E)(n y:ℕ):=
 (square (basis.anr ι u M.D (M.flow d) n) (basis.ans ι u M.D (M.flow d) n)
  (y+basis.d) (y-basis.d)).det
theorem aeH.Small.bj4{W:Coord→ℕ}(h:M.Small W s)(d:Derivation ℤ E E)
  (basis:f.Basis)(ι:K →+* E)(u:E){y:ℕ}
  (hy:basis.d≤y)(hn:2*y≤n):
  abo W ((y*y+2*y-basis.d*basis.d)*s) (M.bj4 d basis ι u n y):=by
 have hh:=(basis.ant (G:=M.flow d) (n:=n) ι u h.denom
  (fun _ _=>h.flow d _)).square hy hn
 have he:y*y+2*y-basis.d*basis.d=y*y-basis.d*basis.d+2*y:=by
  have:=Nat.mul_le_mul hy hy
  omega
 rw[he,add_mul]
 exact hh
theorem bj1.bj4(h:bj1 f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (basis:f.Basis){y δ:ℕ}(hδ:18334=δ)(hy:δ≤y)(hn:2*y≤n):
  ∀z∈T,M.bj4 d basis ι u n y∈afE (j z) (y-δ):=by
 intro z hz
 have hc:∀a∈T,j a M.value=(translate ι u (f.g a)).coeff 0:=
  by rw[h₀];exact h.init
 have hh:=M.bj8 hm hc h.constant h.unit h.char z hz
 exact(basis.anv ι u z (hm _ hz).unit hh).square (h.inside hz) hδ hy hn
theorem afQ.bj9(h:afQ B P T j s v l c r.graph)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:bj1 f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (hs:M.Small B.S s)(hv:M.Small B.T v):
  af1 (M.differential d) P 1600000 (M.bj4 d basis ι u n r.x):=by
 obtain⟨hd,hx,_⟩:=hr.aay
 have h':basis.d≤r.x:=hd.trans (le_trans (by decide) hx)
 have hfee:af2 B s v (M.bj4 d basis ι u n r.x) (r.wt basis.d):=
  ⟨hs.bj4 _ _ _ _ h' hn,hv.bj4 _ _ _ _ h' hn⟩
 have ht:=hr.af7.2.1
 have hw:18334<r.x:=by omega
 generalize hδ:(18334:ℕ)=δ at hw ht
 exact h.agJ hfee (t:=r.x-δ) (by omega)
  (by rw[mul_comm _ r.graph];omega)
  (hJ.bj4 hm h₀ basis hδ hw.le hn)
  (fun z hz=>Tangent.agM (hm z hz).acz _) (aeH.aga hs hv hm).deriv
end
end
end aaa
end
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
section
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 4)}
 {n a b k x:ℕ}{u:E}{ι:K →+* E}
variable{f:bhy}{b:f.Basis}
abbrev blz(φ:MvPolynomial (Fin 4) E →+* F) (b:f.Basis)
  (ι:K →+* E)(u:E)(G:Polynomial F)(x n:ℕ):=
 Primitive (row φ ι u G b.P b.Q) (row φ ι u G b.R b.S) b.d x n
namespace Orbit
variable(h:Orbit φ M d δ)
include h
theorem blF (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, ak0 ι u i ≠ 0)
    (hm : ∀ c, φ (MvPolynomial.X M.value) ≠ af4 φ c)
    (hx : b.d < x) (hn : 2*x ≤ n) (hs : φ (M.bj4 d b ι u n x) = 0) :
    ∃ y, b.d ≤ y ∧ y < x ∧
      ∃ q : blz φ b ι u (anG φ M.D (M.flow d) n) y n,
        ai3 δ q.A = 0 ∧ ai3 δ q.B = 0 := by
  have hh := b.anu ι u hf (φ:=φ) (ρ:=af4 φ) (G:=M.flow d)
    (fun _ => rfl) h.denom (by rw [aeH.flow];exact hm) (by omega : 0<n)
  have hv := (hh.ak6.alG (by omega : x+b.d+(x-b.d) ≤ n)).mp hs
  have hc' (i : ℕ) (hi : i+1 < n) : (i+1:F) ≠ 0 := by
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (af4 φ) (af4 φ).injective).mpr (hchar i hi)
  have hm₁ := h.avu hc hu hchar b.P b.Q
  have hm₂ := h.avu hc hu hchar b.R b.S
  exact avq (d:=δ) (E:=F) (k:=b.d) (x:=x) hn hc' hh.akF hh.akG hm₁ hm₂ hx hv
end Orbit
end
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:bhy}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:bjX}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
structure blA(φ:MvPolynomial Coord E →+* F) (basis:f.Basis)
  (ι:K →+* E)(u:E)(M:aeH E Coord)(d:Derivation ℤ E E)
  (n x:ℕ) where
 deriv:Derivation ℤ F F
 orbit:Orbit φ M d deriv
 agu:∀a,φ (MvPolynomial.X M.value)≠af4 φ a
 clear:Fractions φ
 size:ℕ
 lower:basis.d≤ size
 upper:size<x
 blF:blz φ basis ι u (anG φ M.D (M.flow d) n) size n
 left:ai3 deriv blF.A=0
 right:ai3 deriv blF.B=0
end
section
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:bjX}{u:E}{ι:K →+* E}
variable{f:bhy}{b:f.Basis}
theorem bjX.Valid.block(h:r.Valid a)(hk:k=1000000)
  (hd:a≤x)(hx:x<r.x)(s:ℕ):
  alZ a x k (x+a)*s+(2*x+k)*s≤k*(51000*s):=by
 rw[←add_mul,←mul_assoc]
 apply Nat.mul_le_mul_right
 obtain⟨_,_,_,_,hh⟩:=h.af7
 have h1:=Nat.mul_le_mul hd hd
 have h2:=Nat.mul_le_mul hx.le hx.le
 unfold bjX.wt at hh
 unfold alZ
 rw[←hk] at hh
 have he:k*51000=51000000000:=by rw[hk]
 rw[he]
 have h3:=Nat.mul_le_mul_right k (Nat.add_le_add_right hx.le a)
 rw[mul_comm k (x+a)]
 rw[show r.x+a+2=(r.x+a)+2 from rfl,add_mul] at hh
 omega
namespace blA
variable(h:blA φ b ι u M d n x)
def A:=back (af4 φ) u h.blF.A.leadingCoeff⁻¹ h.blF.A
def B:=back (af4 φ) u h.blF.A.leadingCoeff⁻¹ h.blF.B
include h in
theorem center(hu:d u=1):h.deriv (af4 φ u)=1:=by
 have he:h.deriv (af4 φ u)=af4 φ (d u):=h.orbit.base _
 rw[he,hu,map_one]
include h in
theorem fixed(hu:d u=1):ab0 h.deriv h.A=0∧ab0 h.deriv h.B=0:=
 let hf:=avm (h.center hu) h.left
 ⟨avl (h.center hu) h.left hf,avl (h.center hu) h.right hf⟩
include h in
theorem normalized:h.A.coeff h.blF.A.natDegree=1:=
 avn _ _ h.blF.ak2
end blA
end
section
open Polynomial Finset ProximityPrize.Benchmark abk.Geometry abk.Protocol
open scoped Classical
section
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:bjX}{u:E}{ι:K →+* E}
variable{f:bhy}{b:f.Basis}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
theorem blE(b:f.Basis)(h:IsCoprime A B)
  (hf:∀i,χ (P1.node i)≠v)
  (hv:eval v (b.akS χ A B)=z*eval v (b.akT χ A B)):
  eval v (b.akT χ A B)≠0:=by
 have hh:eval v (b.P.map χ)*eval v (b.S.map χ) -
   eval v (b.Q.map χ)*eval v (b.R.map χ)≠0:=by
  rw[←eval_mul,←eval_mul,←eval_sub,←Polynomial.map_mul,←Polynomial.map_mul,
   ←Polynomial.map_sub,b.det,akH,Polynomial.map_prod,eval_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by
   rw[Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
   exact sub_ne_zero.mpr (hf i).symm
 intro hq
 rw[hq,mul_zero] at hv
 simp only[Duo.akS,Duo.akT,eval_add,eval_mul] at hv hq
 have ha:eval v A=0:=by
  apply mul_left_cancel₀ hh
  rw[mul_zero]
  linear_combination eval v (b.S.map χ)*hv-eval v (b.R.map χ)*hq
 have hb:eval v B=0:=by
  apply mul_left_cancel₀ hh
  rw[mul_zero]
  linear_combination eval v (b.P.map χ)*hq-eval v (b.Q.map χ)*hv
 obtain⟨x,y,he⟩:=h
 have he':=congrArg (eval v) he
 rw[eval_add,eval_mul,eval_mul,ha,hb,mul_zero,mul_zero,zero_add,eval_one] at he'
 exact zero_ne_one he'
end
section
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:bjX}{u:E}{ι:K →+* E}
variable{f:bhy}{b:f.Basis}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
namespace blA
variable(h:blA φ b ι u M d n x)
def num:=b.akS ((af4 φ).comp ι) h.A h.B
def den:=b.akT ((af4 φ).comp ι) h.A h.B
theorem normalizer:h.blF.A.leadingCoeff⁻¹≠0:=
 inv_ne_zero (leadingCoeff_ne_zero.mpr h.blF.ak2)
theorem coprime:IsCoprime h.A h.B:=
 avY h.blF.gcd _ _ h.normalizer
theorem neA:h.A≠0:=avZ _ _ h.normalizer h.blF.ak2
theorem neB:h.B≠0:=avZ _ _ h.normalizer h.blF.auE
theorem value(hf:∀i,ak0 ι u i≠0)(hn:0<n):
  eval (af4 φ u) h.num=φ (MvPolynomial.X M.value)*eval (af4 φ u) h.den:=by
 have hh:=b.anu ι u hf (φ:=φ)
  (ρ:=af4 φ) (G:=M.flow d) (fun _=>rfl) h.orbit.denom
  (by rw[aeH.flow];exact h.agu) hn
 obtain⟨G,hG⟩:=h.blF.adO
 have hc:=congrArg (eval (0:F)) hG
 unfold row at hc
 rw[eval_add,eval_mul,eval_mul,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul,
  hh.left,hh.right] at hc
 change (eval 0 ((translate ι u b.P).map (af4 φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.Q).map (af4 φ)))*eval 0 h.blF.A +
  (eval 0 ((translate ι u b.R).map (af4 φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.S).map (af4 φ)))*eval 0 h.blF.B=0 at hc
 simp only[awJ] at hc
 simp only[num,den,Duo.akS,Duo.akT,eval_add,eval_mul,A,B,av0]
 linear_combination h.blF.A.leadingCoeff⁻¹*hc
theorem unit(hf:∀i,ak0 ι u i≠0)(hn:0<n):
  eval (af4 φ u) h.den≠0:=by
 apply blE _ h.coprime _ (h.value hf hn)
 intro i he
 apply hf i
 exact sub_eq_zero.mpr ((af4 φ).injective he)
theorem awb(hc:∀a,d (ι a)=0):
  ∀a,h.deriv (((af4 φ).comp ι) a)=0:=by
 intro a
 have he:h.deriv (af4 φ (ι a))=af4 φ (d (ι a)):=h.orbit.base _
 rw[RingHom.comp_apply,he,hc,map_zero]
theorem constants(hc:∀a,d (ι a)=0)(hu:d u=1):
  ab0 h.deriv h.num=0∧ab0 h.deriv h.den=0:=by
 obtain⟨ha,hb⟩:=h.fixed hu
 constructor<;>simp only[num,den,Duo.akS,Duo.akT,map_add,Derivation.leibniz,ha,hb,
  atT _ (h.awb hc),smul_zero,zero_add]
end blA
end
section
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:bjX}{u:E}{ι:K →+* E}
variable{f:bhy}{b:f.Basis}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
structure bly(δ:Derivation ℤ F F) (v z:F) (P Q:Polynomial F):Prop where
 deriv:δ v=1
 left:ab0 δ P=0
 right:ab0 δ Q=0
 akE:eval v Q≠0
 value:eval v P=z*eval v Q
 num:P.natDegree≤233408
 den:Q.natDegree≤102332
namespace blA
variable(h:blA φ b ι u M d n x)
theorem awt:
  h.A.natDegree=h.blF.A.natDegree∧h.B.natDegree=h.blF.B.natDegree:=
 ⟨avj _ _ h.normalizer _,avj _ _ h.normalizer _⟩
theorem fit(hx:x≤36798):Fit 131076 233408 h.num h.den:=by
 let g:=b.lift ((af4 φ).comp ι)
 apply g.akj.combine g.akk h.A h.B
 · change b.a+h.A.natDegree≤_
   rw[h.awt.1]
   have:=b.akD
   have:=h.blF.aj7
   have:=h.upper
   omega
 · change b.b+h.B.natDegree≤_
   rw[h.awt.2]
   have:=b.ali
   have:=h.blF.aj8
   have:=h.upper
   omega
theorem awu(hc:∀a,d (ι a)=0)(hu:d u=1)
  (hf:∀i,ak0 ι u i≠0)(hn:0<n)(hx:x≤36798):
  bly h.deriv (af4 φ u) (φ (MvPolynomial.X M.value)) h.num h.den:=by
 obtain⟨ha,hb⟩:=h.constants hc hu
 have hq:=h.unit hf hn
 have hz:h.den≠0:=fun he=>hq (by rw[he,eval_zero])
 have hh:=(h.fit hx).den.resolve_left hz
 exact⟨h.center hu,ha,hb,hq,h.value hf hn,(h.fit hx).num,by omega⟩
end blA
end
section
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:bjX}{u:E}{ι:K →+* E}
variable{f:bhy}{b:f.Basis}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
variable{i j:ℕ}
theorem blG(hp:P.natDegree≤233408)(hq:Q.natDegree≤102332)
  (i:ℕ):(aww P Q i).natDegree≤131076+(i+1)*102332:=by
 induction i with
 | zero=>exact hp
 | succ i ih=>
  rw[aww,Nat.succ_mul]
  apply(natDegree_sub_le ..).trans
  have hd:=natDegree_derivative_le (aww P Q i)
  have he:=natDegree_derivative_le Q
  apply max_le
  · exact(natDegree_mul_le ..).trans (by omega)
  · exact(natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
     (by omega))
theorem blH(h:bly δ v z P Q)(i:ℕ):
  eval v (aww P Q i)=(δ^[i] z)*(eval v Q)^(i+1):=by
 induction i with
 | zero=>rw[aww,pow_one,Function.iterate_zero_apply,h.value]
 | succ i ih=>
  have he:=congrArg δ ih
  rw[awd h.deriv (awy h.left h.right i),Derivation.leibniz,
   Derivation.leibniz_pow,awd h.deriv h.right,smul_eq_mul,nsmul_eq_mul,
   smul_eq_mul,smul_eq_mul,Nat.succ_sub_one] at he
  rw[aww,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,he,ih,Function.iterate_succ_apply']
  push_cast
  ring
end
end
section
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}{a b:H}
 {σ:Type}{φ:MvPolynomial σ E →+* F}{ψ:MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
theorem bly.awq(h:bly δ₀ v x P Q):κ Q≠0:=
 (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun he=>
  h.akE (by rw[he,eval_zero])
theorem bly.awh(h:bly δ₀ v x P Q)(hd:afS F δ):
  bly δ (κ Polynomial.X) (κ P/κ Q) (P.map (afd H)) (Q.map (afd H)):=by
 refine⟨hd.var,atT _ hd.constant _,atT _ hd.constant _,
  ?_,?_,(natDegree_map_le ..).trans h.num,(natDegree_map_le ..).trans h.den⟩
 · rw[awg]
   exact h.awq
 · rw[awg,awg,div_mul_cancel₀ _ h.awq]
theorem bly.awr(h:bly δ₀ v x P Q)(hd:afS F δ)(i:ℕ):
  awn H P Q i=δ^[i] (κ P/κ Q):=by
 have hh:=blH (h.awh hd) i
 rw[←awz,awg,awg] at hh
 exact(div_eq_iff (pow_ne_zero _ h.awq)).mpr hh
theorem bly.awH(h:bly δ₀ v x P Q)(i:ℕ):
  atG v (δ₀^[i] x) (awn H P Q i):=by
 refine⟨aww P Q i,Q^(i+1),?_,?_,?_⟩
 · rw[eval_pow]
   exact pow_ne_zero _ h.akE
 · rw[eval_pow]
   exact blH h i
 · rw[awn,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ h.awq)]
end
section
open Polynomial Finset abk.Geometry
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}{a b:H}
 {σ:Type}{φ:MvPolynomial σ E →+* F}{ψ:MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
variable{r:σ→ℕ}{N g:ℕ}
theorem bly.awj(h:bly δ₀ v x P Q)(i:ℕ):
  avR δ₀ v Q (i+1) 131076 (δ₀^[i] x) (awn H P Q i):=
 ⟨aww P Q i,awy h.left h.right _,blG h.num h.den _,
  blH h _,(div_mul_cancel₀ _ (pow_ne_zero _ h.awq)).symm⟩
theorem blC[Fintype σ]
  (hc:∀j,avR δ₀ v Q (r j+1) 131076
   (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))(a:σ →₀ ℕ):
  avR δ₀ v Q (a.degree+Finsupp.weight r a) (131076*a.degree)
   (φ (∏j,MvPolynomial.X j^a j)) (ψ (∏j,MvPolynomial.X j^a j)):=by
 rw[map_prod,map_prod]
 simp_rw [map_pow]
 have h:=avR.prod (s:=univ) (fun j _=>(hc j).pow (a j))
 have he:a.degree= ∑j,a j:=by
  rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
  simp
 rw[Finsupp.weight_eq_sum,he]
 simp only[mul_add,mul_one,sum_add_distrib,←sum_mul] at h
 rw[add_comm,mul_comm 131076]
 exact h
def blB(r:σ→ℕ)(N g:ℕ)(R:MvPolynomial σ (Polynomial k)):=
 Height 131076 g R∧ ∀a∈R.support,a.degree+Finsupp.weight r a≤N
theorem blD[Fintype σ]{R:MvPolynomial σ (Polynomial k)}
  (hc:∀p:Polynomial k,avR δ₀ v Q 0 p.natDegree
   (φ (MvPolynomial.C (ν p))) (ψ (MvPolynomial.C (ν p))))
  (hv:∀j,avR δ₀ v Q (r j+1) 131076
   (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))
  (hQ:ab0 δ₀ Q=0)(hd:Q.natDegree≤102332)
  (h:blB r N g R):
  avR δ₀ v Q N g (φ (MvPolynomial.map ν R)) (ψ (MvPolynomial.map ν R)):=by
 rw[MvPolynomial.as_sum R,map_sum,map_sum,map_sum]
 refine avR.sum fun a ha=> ?_
 rw[MvPolynomial.map_monomial,MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),
  map_mul,map_mul]
 have he:=(hc (R.coeff a)).mul (blC hv a)
 rw[zero_add] at he
 exact(he.mono (h.1 a ha)).pad (h.2 a ha) hQ hd
end
section
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
structure blx(k:Type) [Field k] [Algebra k F] [Algebra (Polynomial k) E]
  (φ:MvPolynomial Coord E →+* F)(δ₀:Derivation ℤ F F)(P Q:Polynomial F):Prop where
 old:bly δ₀ (af4 φ (algebraMap (Polynomial k) E Polynomial.X))
  (φ (MvPolynomial.X 0)) P Q
 scale:∀a:k,af4 φ (afd E a)=algebraMap k F a
 fixed:∀a:k,δ₀ (algebraMap k F a)=0
 jets:∀i:Coord,φ (MvPolynomial.X i)=δ₀^[i.val] (φ (MvPolynomial.X 0))
variable[Algebra E H][Algebra k F]
variable(h:blx k φ δ₀ P Q)(hf:atz k F E H)
include h hf in
theorem blx.specialize:
  RingHom.ker (awo E H P Q).toRingHom≤RingHom.ker φ:=by
 refine auS (v:=af4 φ (ν Polynomial.X)) (fun a=> ?_) (fun i=> ?_)
 · change atG _ _ (awo E H P Q (MvPolynomial.C a))
   rw[show awo E H P Q (MvPolynomial.C a)=algebraMap E H a from
    (awo E H P Q).commutes _]
   exact hf.auP (af4 φ) h.scale a
 · change atG _ _ (awo E H P Q (MvPolynomial.X i))
   rw[h.jets i,awp]
   exact h.old.awH i
include h hf in
theorem blx.lift(R:MvPolynomial Coord (Polynomial k))
  (hR:blB Fin.val N g R)(hs:φ (MvPolynomial.map ν R)=0)
  (hn:∀i<g+N*102332,(i+1:F)≠0):
  awo E H P Q (MvPolynomial.map ν R)=0:=by
 have hq:Q≠0:=fun hh=>h.old.akE (by rw[hh,eval_zero])
 refine avR.awe (blD (φ:=φ)
  (ψ:=(awo E H P Q).toRingHom) ?_ ?_ h.old.right h.old.den hR)
  h.old.deriv hq hn hs
 · intro p
   refine⟨p.map (algebraMap k F),atT _ h.fixed _,?_,?_,?_⟩
   · exact(natDegree_map_le ..).trans (by omega)
   · rw[pow_zero,mul_one,auQ (af4 φ) h.scale]
     rfl
   · rw[pow_zero,mul_one,←hf]
     exact((awo E H P Q).commutes _).symm
 · intro j
   change avR _ _ _ _ _ _ (awo E H P Q (MvPolynomial.X j))
   rw[h.jets j,awp]
   exact h.old.awj _
end
end aaa
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
variable{R:MvPolynomial Coord E}
variable[Algebra k F][Algebra E H]
theorem blx.orbit(h:blx k φ δ₀ P Q)
  (hf:atz k F E H)(he:afS k d)(hd:afS F δ)
  (hR:awo E H P Q R=0)(hs:φ (pderiv 3 R)≠0):
  Orbit (awo E H P Q).toRingHom (agF d R) d δ:=by
 let g:=awo E H P Q
 have hp:g (pderiv 3 R)≠0:=fun h'=>hs (h.specialize hf h')
 have hD:g (agF d R).D≠0:=by
  change g (pderiv 3 R*pderiv 3 R)≠0
  rw[map_mul]
  exact mul_ne_zero hp hp
 refine aws ?_ ?_ hR hp (avK ..) hD (agH ..)
 · intro c
   change δ (g (C c))=g (C (d c))
   have hc (a:E):g (C a)=algebraMap E H a:=g.commutes a
   rw[hc,hc,hf.deriv he hd]
 · intro i hi
   change g ((agF d R).v i)=g (agF d R).D*δ (g (MvPolynomial.X i))
   rw[awI _ _ i hi,map_mul]
   congr 1
   unfold g
   rw[awp,awp,h.old.awr hd,h.old.awr hd]
   exact Function.iterate_succ_apply' _ _ _
end
section
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
structure tMW(δ:Derivation ℤ H H) (b:f.Basis) (A B:Polynomial H) (y:ℕ):Prop where
 neA:A≠0
 neB:B≠0
 coprime:IsCoprime A B
 aj7:A.natDegree≤y+b.d
 aj8:B.natDegree+b.d≤y
 full:A.natDegree=y+b.d∨B.natDegree+b.d=y
 left:ab0 δ A=0
 right:ab0 δ B=0
theorem blA.awl(h:blA φ b ι u M d n s)
  (hd:afS F δ):
  tMW δ b (h.A.map (afd H)) (h.B.map (afd H)) h.size:=by
 let ρ:Polynomial F →+* Polynomial H:=mapRingHom (afd H)
 have ha:(h.A.map (afd H)).natDegree=h.blF.A.natDegree:=
  (natDegree_map_eq_of_injective (afd H (F:=F)).injective h.A).trans h.awt.1
 have hb:(h.B.map (afd H)).natDegree=h.blF.B.natDegree:=
  (natDegree_map_eq_of_injective (afd H (F:=F)).injective h.B).trans h.awt.2
 exact⟨(Polynomial.map_ne_zero h.neA),(Polynomial.map_ne_zero h.neB),
  h.coprime.map ρ,ha.trans_le h.blF.aj7,by rw[hb];exact h.blF.aj8,
  by rw[ha,hb];exact h.blF.full,
  atT _ hd.constant _,atT _ hd.constant _⟩
theorem tMW.av8(h:tMW δ b A B y)
  (r:Orbit ψ M d δ)
  (hc:∀a,d (ι a)=0)(hu:d u=1)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hf:∀i,ak0 ι u i≠0)
  (hm:∀a,ψ (MvPolynomial.X M.value)≠af4 ψ a)
  (hn:0<n)
  (he:eval (af4 ψ u) (b.akS ((af4 ψ).comp ι) A B) =
   ψ (MvPolynomial.X M.value)*eval (af4 ψ u) (b.akT ((af4 ψ).comp ι) A B)):
  ∃p:blz ψ b ι u (anG ψ M.D (M.flow d) n) y n,
   p.A=taylor (af4 ψ u) A∧p.B=taylor (af4 ψ u) B:=by
 let T:=taylorAlgHom (af4 ψ u)
 have hd:δ (af4 ψ u)=1:=by
  have h':δ (af4 ψ u)=af4 ψ (d u):=r.base _
  rw[h',hu,map_one]
 have hi:Function.Injective T:=(taylorEquiv _).injective
 have hT (P:Polynomial H):(T P).natDegree=P.natDegree:=natDegree_taylor ..
 refine⟨⟨T A,T B,(map_ne_zero_iff _ hi).mpr h.neA,(map_ne_zero_iff _ hi).mpr h.neB,
  h.coprime.map T.toRingHom,(hT _).trans_le h.aj7,
  by rw[hT];exact h.aj8,by rw[hT,hT];exact h.full,?_⟩,rfl,rfl⟩
 have horizontal (P:Polynomial H) (hP:ab0 δ P=0):
   atE δ (n-1) (T P):=by
  apply atE.of_zero
  change ai3 δ (taylor _ P)=0
  rw[ave hd,hP,map_zero]
 have hh:=((r.avu hc hu hchar b.P b.Q).mul (horizontal _ h.left)).add
  ((r.avu hc hu hchar b.R b.S).mul (horizontal _ h.right))
 have hl:∀i<n-1,(i+1:H)≠0:=by
  intro i hi
  simpa only[map_add,map_natCast,map_one] using
   (map_ne_zero_iff (af4 ψ) (af4 ψ).injective).mpr (hchar i (by omega))
 have h₀:=b.anu ι u hf (φ:=ψ) (ρ:=af4 ψ) (G:=M.flow d)
  (fun _=>rfl) r.denom (by rw[aeH.flow];exact hm) hn
 have hc':=hh.at9
 rw[Nat.sub_add_cancel hn] at hc'
 refine hc' ?_ hl
 unfold row
 rw[coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_mul,h₀.left,h₀.right]
 have ht (P:Polynomial H):eval 0 (T P)=eval (af4 ψ u) P:=by
  change eval _ (taylor _ _)=_
  rw[taylor_eval,zero_add]
 have hP:eval 0 ((b.shift ι u).P.map (af4 ψ)) =
   eval (af4 ψ u) (b.P.map ((af4 ψ).comp ι)):=awJ (af4 ψ) ι u b.P
 have hQ:eval 0 ((b.shift ι u).Q.map (af4 ψ)) =
   eval (af4 ψ u) (b.Q.map ((af4 ψ).comp ι)):=awJ (af4 ψ) ι u b.Q
 have hR:eval 0 ((b.shift ι u).R.map (af4 ψ)) =
   eval (af4 ψ u) (b.R.map ((af4 ψ).comp ι)):=awJ (af4 ψ) ι u b.R
 have hS:eval 0 ((b.shift ι u).S.map (af4 ψ)) =
   eval (af4 ψ u) (b.S.map ((af4 ψ).comp ι)):=awJ (af4 ψ) ι u b.S
 simp only[ht,aeH.flow,hP,hQ,hR,hS]
 simp only[Duo.akS,Duo.akT,eval_add,eval_mul] at he
 linear_combination he
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bjX}{W:Coord→ℕ}{l:ℕ}
structure tMV(ψ:MvPolynomial Coord E →+* H) (b:f.Basis)
  (ι:K →+* E)(u:E)(M:aeH E Coord)(d:Derivation ℤ E E)
  (A B:Polynomial H)(y n:ℕ):Prop where
 denom:ψ M.D≠0
 agu:∀a,ψ (MvPolynomial.X M.value)≠af4 ψ a
 ae6:∀i,ak0 ι u i≠0
 pair:∃p:blz ψ b ι u (anG ψ M.D (M.flow d) n) y n,
   p.A=taylor (af4 ψ u) A∧p.B=taylor (af4 ψ u) B
theorem tMV.block [Infinite E] (g : tMV ψ b ι u M d A B y n)
    (hr : r.Valid b.d) (hk : l = 1000000)
    (hx : y < r.x) (hn : 2*r.x+l ≤ n) (hs : M.Small W s) :
    ∃ v : H, v ≠ 0 ∧ ∀ (a : Fin l → Bool) (j : Fin l → ℕ),
      ajh ψ W (l*(51000*s)) (v * ∏ i,(if a i then A else B).coeff (j i)) := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd : b.d ≤ y := (Nat.le_add_left ..).trans p.aj8
  have hk' : 0 < l := by omega
  have hm : 2*y+l ≤ n := by omega
  let e : (Fin (2*y+l) ⊕ Fin l) ≃ Col (y+b.d+l) (y-b.d+l) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.anu ι u g.ae6 (φ:=ψ) (ρ:=af4 ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [aeH.flow];exact g.agu) (by omega : 0<n)
  let J := Classical.choice (p.common hh.coeff hh.ak6 hh.akF
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.ant (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := J.back hc hs.denom rfl (by omega) rfl hd hm u one_ne_zero
  refine ⟨v,hv,fun a j => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := he a j
  simp only [hA,hB,back,taylor_taylor,neg_add_cancel,taylor_zero,map_one,one_mul] at hq
  exact ⟨Q,hQ.mono (hr.block hk hd hx _),hq⟩
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bjX}{W:Coord→ℕ}{l:ℕ}
theorem tMV.singular (g : tMV ψ b ι u M d A B y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    ψ (M.bj4 d b ι u n s) = 0 := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd := p.aj8
  have hh := b.anu ι u g.ae6 (φ:=ψ) (ρ:=af4 ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [aeH.flow];exact g.agu) (by omega : 0<n)
  exact (hh.ak6.alG (by omega : s+b.d+(s-b.d) ≤ n)).mpr (p.singular hy hn)
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bjX}{W:Coord→ℕ}{l:ℕ}
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
theorem blA.awi
  (g:blA φ b ι (ν Polynomial.X) M d n s)
  (h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  eval (af4 θ.toRingHom (ν Polynomial.X))
   (b.akS ((af4 θ.toRingHom).comp ι) (g.A.map (afd H)) (g.B.map (afd H))) =
  θ.toRingHom (MvPolynomial.X M.value) *
   eval (af4 θ.toRingHom (ν Polynomial.X))
   (b.akT ((af4 θ.toRingHom).comp ι) (g.A.map (afd H)) (g.B.map (afd H))):=by
 rw[av1,Duo.akS,Duo.akT,h.mix _ (h.const_map hc hi),h.mix _ (h.const_map hc hi)]
 exact(div_mul_cancel₀ _ hQ).symm.trans (congrArg (· * κ g.den) hθ.symm)
theorem blA.awf
  (g:blA φ b ι (ν Polynomial.X) M d n s)
  (h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)
  (he:afS k d)(hd:afS F δ)
  (hf:∀i,ak0 ι (ν Polynomial.X) i≠0)(hn:0<n)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hor:Orbit θ.toRingHom M d δ)
  (hker:RingHom.ker θ.toRingHom≤RingHom.ker φ)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  tMV θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (afd H)) (g.B.map (afd H)) g.size n:=by
 have hm (a:E):θ.toRingHom (MvPolynomial.X M.value)≠af4 θ.toRingHom a:=by
  intro hh
  apply g.agu a
  have hr:MvPolynomial.X M.value-MvPolynomial.C a∈RingHom.ker θ.toRingHom:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr hh
  have hh':=RingHom.mem_ker.mp (hker hr)
  rw[map_sub] at hh'
  exact sub_eq_zero.mp hh'
 have hQ:κ g.den≠0:=
  (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hn (by rw[h',eval_zero])
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,he.constant]
 exact⟨hor.denom,hm,hf,(g.awl hd).av8 hor hι he.var hchar hf hm hn
  (g.awi h hc hi hQ hθ)⟩
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bjX}{W:Coord→ℕ}{l:ℕ}
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
local notation "β₀" => algebraMap E H
theorem blA.ratio(g:blA φ b ι (ν Polynomial.X) M d n s)
  (h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:tMV θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (afd H)) (g.B.map (afd H)) g.size n):
  ∃x y:H,Aff E (θ (MvPolynomial.X M.value)) x∧Aff E (θ (MvPolynomial.X M.value)) y ∧
   y*(κ g.A/κ g.B)=x∧y≠0:=by
 have hh:κ g.num=θ (MvPolynomial.X M.value)*κ g.den:=by
  rw[hθ,div_mul_cancel₀ _ hQ]
 have hm:=hg.agu
 rw[av1] at hm
 unfold num den Duo.akS Duo.akT at hh
 simp only[map_add,map_mul,h.axb _ (h.const_map hc hi)] at hh
 exact awO _ _ _ _ _ _ _ hm
  ((b.shift ι (ν Polynomial.X)).amb hg.ae6)
  ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB) hh
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bjX}{W:Coord→ℕ}{l:ℕ}
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
variable{e a:ℚ}
theorem blA.rank[Infinite E](g:blA φ b ι (ν Polynomial.X) M d n r.x)
  (h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:tMV θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (afd H)) (g.B.map (afd H)) g.size n)
  (hr:r.Valid b.d)(hk:l=1000000)(hn:2*r.x+l≤n)
  (hW:M.Small W s)(hw:∀j,j≠M.value→1≤W j)(hs:0<s)
  (hp:RingHom.ker θ.toRingHom=RingHom.ker φ)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (af9 k g.A g.B) (m+1) a:=by
 obtain⟨x,y,hx,hy,hxy,hy'⟩:=g.ratio h hc hi hQ hθ hg
 have hu:κ g.B*(κ g.A/κ g.B)=κ g.A:=
  mul_div_cancel₀ _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB)
 have h1:1∈avd k g.A g.B:=
  Submodule.subset_span (Or.inl ⟨_,g.normalized⟩)
 have hi':=h.upper (φ:=θ) h1 g.coprime g.neA g.neB hu hx hy hxy hy' hw
  (show 0<l by omega) (hg.block hr hk g.upper hn hW)
 rw[hp] at hi'
 have hh:Cap (MvPolynomial.affineHilbertFunction (RingHom.ker φ)) (m+1)
   (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff:=by
  rw[←hm]
  exact⟨_,le_rfl,le_rfl,(MvPolynomial.eventually_eval_affineHilbertPolynomial _).mono
   fun _ h=>h.ge⟩
 exact awV (k:=l) (D:=51000*s) (by positivity) hi' hh he ha
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bjX}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
def tJJ(k:Type)[Field k][Algebra (Polynomial k) E]
  (R:MvPolynomial Coord E):Prop:=
 ∃(S:MvPolynomial Coord (Polynomial k)) (N g:ℕ),
  blB Fin.val N g S∧g+N*102332<2130706433 ∧
  R=MvPolynomial.map (algebraMap (Polynomial k) E) S
variable[Algebra k F][Algebra E H]
theorem blx.extend(h:blx k φ δ₀ P Q)(hf:atz k F E H)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hR:R∈RingHom.ker φ)(hr:tJJ k R):
  R∈RingHom.ker (awo E H P Q).toRingHom:=by
 obtain⟨S,N',g',hs,hn,rfl⟩:=hr
 refine h.lift hf S hs hR ?_
 intro i hi
 have hh:=(map_ne_zero_iff (af4 φ) (af4 φ).injective).mpr
  (hchar i (by omega))
 rwa[map_add,map_natCast,map_one] at hh
end
end
end aaa
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
section
open ProximityPrize.Benchmark abk.Protocol MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{f:bhy}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}
structure tMX(f:bhy) (P:Ideal (MvPolynomial σ E)) (V:Submodule E (MvPolynomial σ E))
  (T:Finset K)(u:K→σ→E)(F:I→MvPolynomial σ E):Prop where
 aaR:T⊆f.aaR
 entry:∀i,F i∈V
 generate:∀z∈T,∀c:Finset I,102333≤c.card →
  awY V≤P⊔axK F c⊔afE (u z) 1*awY V
 axZ:∀z∈T,∀i∈f.akR z,F i∈P⊔afE (u z) 1*awY V
 point:∀z∈T,∃l U,U≤V ∧
  awN P (afE (u z) 1) (afE (u z) 1*awY V^(l+1)) (awY U*awY V^l)
theorem bhy.ayg(hz:z∈f.aaR)(hy:y∈f.aaR)(hn:y≠z)
  (b:Finset I)(hb:b⊆f.akt z)(he:b.card=159810):
  26635≤(b ∩ f.akR y).card:=by
 have hu:b ∩ f.akt y⊆f.akt z ∩ f.akt y:=inter_subset_inter hb (Subset.refl _)
 have hh:=(card_le_card hu).trans (f.ayl hz hy hn.symm)
 have ha:=card_inter_add_card_sdiff b (f.akt y)
 rw[bhy.akR,←sdiff_eq_inter_compl]
 omega
theorem bhy.ax8(f:bhy)(z:K)(c:Finset I)(hc:c⊆f.akt z)
  (hs:(f.akt z).card<c.card+159810):102333≤(c ∪ f.akR z).card:=by
 have hd:Disjoint c (f.akt z)ᶜ:=Finset.disjoint_left.mpr fun _ hi hi'=>
  mem_compl.mp hi' (hc hi)
 rw[bhy.akR,card_union_of_disjoint hd,card_compl,IRSProfile.card_index]
 omega
theorem tMX.separate(h:tMX f P V T u F):
  ∃L:ℕ,∀t n:ℕ,7*t+L≤n→anO P (awY V^n) (V^n) T u t:=by
 apply awM.separate
 intro z hz
 obtain⟨l,U,hu,hg⟩:=h.point z hz
 obtain⟨n,hn⟩:∃n:ℕ,n=159810:=⟨_,rfl⟩
 obtain⟨t,ht⟩:∃t:ℕ,t=26635:=⟨_,rfl⟩
 refine⟨l,U,axn F (f.akt z) n,hu,?_,hg,?_,?_⟩
 · rw[←hn]
   exact axq h.entry (f.akt z) n
 · rw[←hn]
   exact axo (n:=n) (s:=f.akt z) h.entry fun c hc hs=>
    axg (h.generate z hz _ (f.ax8 _ _ hc (by rwa[←hn]))) (h.axZ z hz)
 · intro y hy h'
   rw[←hn,←ht,aoi,anC]
   exact axr (n:=n) (s:=f.akt z) (t:=t) h.entry (h.axZ y hy)
    (fun b hb he=>by
     rw[ht]
     exact bhy.ayg (h.aaR hz) (h.aaR hy) h' b hb (he.trans hn))
end
section
open ProximityPrize.Benchmark abk.Protocol Polynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
section
variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{f:bhy}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}
variable{p q:Polynomial (MvPolynomial σ E)}{w:Polynomial E}
 {i:ℕ}{c:E}{φ:MvPolynomial σ E →+* E}{m:ℕ}
variable{L:MvPolynomial σ E}{H:ℕ→MvPolynomial σ E}
section
variable(h:axQ P x p q w L H n)
include h
end
variable{ρ:K →+* E}{v:E}
theorem tM0
  (h:axQ P x p q (translate ρ v (f.g z)) L H n)
  (i:I)(hi:i∈f.akR z)
  (hc:ax3 ρ v p i-ax3 ρ v q i*MvPolynomial.C (ρ (f.r i))∈P):
  ax3 ρ v q i∈P⊔afE x 1*awY (ayn p q):=by
 let a:=ρ (f.r i)-ρ (eval (P1.node i) (f.g z))
 have ha:a≠0:=sub_ne_zero.mpr fun h'=>
  f.ayh.mp hi (ρ.injective h'.symm)
 have he:=ax1 h.inside (ak0 ρ v i)
 rw[ayG,eval_sub,eval_mul,eval_map_apply,ak0,al3] at he
 have hh:ax3 ρ v q i*MvPolynomial.C a∈P⊔afE x 1*awY (ayn p q):=by
  have ht:=sub_mem he (Ideal.mem_sup_left hc)
  simp only[ax3,ak0] at ht ⊢
  unfold a
  rw[map_sub MvPolynomial.C (ρ (f.r i)),mul_sub]
  rwa[sub_sub_sub_cancel_left] at ht
 have hu:=Ideal.mul_mem_right (MvPolynomial.C (a⁻¹)) _ hh
 rwa[mul_assoc,←map_mul,mul_inv_cancel₀ ha,map_one,mul_one] at hu
theorem tM1(ht:T⊆f.aaR)
  (hh:∀z∈T,∃L H,axQ P (u z) p q (translate ρ v (f.g z)) L H n)
  (hc:∀i,ax3 ρ v p i-ax3 ρ v q i*MvPolynomial.C (ρ (f.r i))∈P):
  tMX f P (ayn p q) T u (ax3 ρ v q):=by
 refine⟨ht,fun i=>ax2 (ayr p q) _,?_,?_,?_⟩
 · intro z hz c hc
   obtain⟨L,H,h⟩:=hh z hz
   have hd:q.natDegree<c.card:=lt_of_le_of_lt h.small hc
   exact ayq h.inside (ax0 (ak1 ρ v) hd)
 · intro z hz i hi
   obtain⟨L,H,h⟩:=hh z hz
   exact tM0 h i hi (hc i)
 · intro z hz
   obtain⟨L,H,h⟩:=hh z hz
   exact h.point
variable[Fintype σ]{G:Type} [Field G]{π:MvPolynomial σ E →+* G}
 {M:aeH E σ}{d:Derivation ℤ E E}
theorem tMY(hM:M.Regular d x)(hd:π M.D≠0)
  (hw:∀i<n,MvPolynomial.eval x (M.flow d i) =
   (MvPolynomial.eval x M.D)^i*w.coeff i)
  (hc:axN (RingHom.ker π) x M d w n)
  (h:∀i<n,π (p.coeff i)=((q.map π)*anG π M.D (M.flow d) n).coeff i)
  (hp:p.natDegree≤233408)(hq:q.natDegree≤102332)(hw':w.natDegree≤131075)
  (hn:233408<n):
  axQ (RingHom.ker π) x p q w (M.D^n) (ayv M d w n) n:=by
 refine⟨hq,?_,by omega,?_,ayx hw,hc.amB,fun i hi=>
  axT hd w i hi (h i hi)⟩
 · have h':(w.map (MvPolynomial.C (σ:=σ))).natDegree≤131075:=(natDegree_map_le ..).trans hw'
   exact(natDegree_sub_le ..).trans_lt (max_lt (hp.trans_lt (show 233408<n by omega))
    ((natDegree_mul_le ..).trans_lt (by omega)))
 · rw[map_pow]
   exact pow_ne_zero _ hM.unit
end
section
variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}
variable{f:bhy}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}
variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}
variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}
variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:aeH E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}
variable{A₀ B₀:Polynomial G}{s:ℕ}{b:f.Basis}{c₀:G}
namespace blA
variable(r:blA π b ρ v M d n s)
def tp:=taylor (af4 π v) r.num
def tq:=taylor (af4 π v) r.den
theorem ayE:
  Polynomial.X^n∣r.tp-r.tq*anG π M.D (M.flow d) n:=by
 let U:=anG π M.D (M.flow d) n
 have hh:r.tp-r.tq*U=C r.blF.A.leadingCoeff⁻¹ *
   (row π ρ v U b.P b.Q*r.blF.A+row π ρ v U b.R b.S*r.blF.B):=by
  simp only[tp,tq,num,den,Duo.akS,Duo.akT,row,translate,A,B,back,
   map_add,taylor_mul,taylor_C,taylor_taylor,add_neg_cancel,taylor_zero,map_taylor,
   Polynomial.map_map]
  ring
 exact hh.symm ▸ dvd_mul_of_dvd_right r.blF.adO _
theorem ayF(i:I):
  eval (af4 π (ak0 ρ v i)) r.tp =
   eval (af4 π (ak0 ρ v i)) r.tq*af4 π (ρ (f.r i)):=by
 simp only[tp,tq,taylor_eval,ak0,map_sub,sub_add_cancel]
 change eval (((af4 π).comp ρ) (P1.node i)) _ =
  eval (((af4 π).comp ρ) (P1.node i)) _*((af4 π).comp ρ) (f.r i)
 simp only[num,den,Duo.akS,Duo.akT,eval_add,eval_mul,eval_map_apply,
  b.left i (mem_univ _),b.right i (mem_univ _),map_mul]
 ring
theorem aya(h:axP π p q r.tp r.tq c₀)(i:ℕ)(hi:i<n):
  π (p.coeff i)=((q.map π)*anG π M.D (M.flow d) n).coeff i:=by
 have he:=Polynomial.X_pow_dvd_iff.mp r.ayE i hi
 rw[coeff_sub,sub_eq_zero] at he
 rw[←coeff_map,h.left,h.right,mul_assoc,coeff_C_mul,coeff_C_mul,he]
theorem ayb(h:axP π p q r.tp r.tq c₀)(i:I):
  ax3 ρ v p i-ax3 ρ v q i*MvPolynomial.C (ρ (f.r i))∈RingHom.ker π:=by
 rw[RingHom.mem_ker,map_sub,map_mul,ax3,ax3,←eval_map_apply,←eval_map_apply,
  h.left,h.right,eval_mul,eval_mul,eval_C]
 change c₀*eval (af4 π (ak0 ρ v i)) r.tp -
  c₀*eval (af4 π (ak0 ρ v i)) r.tq*af4 π (ρ (f.r i))=0
 rw[r.ayF,mul_assoc,sub_self]
theorem agI{a₀:Fin 4}(h:axP π p q r.tp r.tq c₀)
  (hjet:bj1 f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,afX π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤36798)(hn:233408<n):
  tMX f (RingHom.ker π) (ayn p q) T u (ax3 ρ v q):=by
 have hphy:=r.awu hjet.constant hjet.unit hjet.ae6 (by omega:0<n) hs
 have hp:p.natDegree≤233408:=h.ayt.trans (by rw[tp,natDegree_taylor];exact hphy.num)
 have hq:q.natDegree≤102332:=h.ayu.trans (by rw[tq,natDegree_taylor];exact hphy.den)
 apply tM1 (n:=n) hjet.inside _ (r.ayb h)
 intro z hz
 have hw:=(hreg z hz).run (fun i=>(translate ρ v (f.g z)).coeff i)
  (by rw[hval];exact hjet.init _ hz)
  (aoQ hjet.constant hjet.unit (f.g z)) hjet.char
 have ho:=r.orbit.covers hjet.char (by omega:4≤n) (hx _ hz)
  (hreg z hz).unit hw (hsee _ hz)
 have hw':(translate ρ v (f.g z)).natDegree≤131075:=by
  rw[translate,natDegree_taylor]
  exact(natDegree_map_le ..).trans (f.degree (hjet.inside hz))
 exact⟨_,_,tMY (hreg z hz) r.orbit.denom hw ho (r.aya h) hp hq hw' hn⟩
end blA
end
section
variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}
variable{f:bhy}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}
variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}
variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}
variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:aeH E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}
variable{A₀ B₀:Polynomial G}{s:ℕ}{b:f.Basis}{c₀:G}
section
variable{k:Type} [Field k][Algebra k E][Algebra k G][Algebra E G]
 [IsScalarTower k E G]{θ:MvPolynomial (Fin 4) E →ₐ[E] G}
 {a₀:Fin 4}
theorem tMX.cover(h:tMX f (RingHom.ker θ.toRingHom) V T u F)
  (h0:∃p∈V,θ p≠0)
  (hc:c₀≠0)(hw:∀p∈V,c₀*θ p∈avd E A₀ B₀):
  anK (RingHom.ker θ.toRingHom) T u (af9 k A₀ B₀):=by
 obtain⟨l,hl⟩:=h.separate
 refine⟨l,fun t n hn=> ?_⟩
 let L:=(LinearMap.mul E G (c₀^n)).comp θ.toLinearMap
 have hk:LinearMap.ker L≤(RingHom.ker θ.toRingHom).restrictScalars E:=by
  intro p hp
  change c₀^n*θ p=0 at hp
  exact(mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hc)
 have hr:FiniteDimensional E ↥(avd E A₀ B₀^n:Submodule E G):=
  atz.awL _ _ _ _
 obtain⟨W,hW,hb,hh⟩:=(hl t n hn).smaller hk (ays θ c₀ hw n)
 refine⟨_,W,?_,hW,hb.trans (axV k E _ _ n),hh⟩
 obtain⟨p,hp,he⟩:=h0
 intro h'
 exact he ((RingHom.ker_isPrime θ.toRingHom).mem_of_pow_mem n
  (h' (Ideal.pow_mem_pow (aw1 hp) _)))
namespace blA
variable(r:blA θ.toRingHom b ρ v M d n s)
theorem ayc(h:axP θ.toRingHom p q r.tp r.tq c₀):
  ∀g∈ayn p q,c₀⁻¹*θ g∈avd E r.A r.B:=by
 let L:=(LinearMap.mul E G c₀⁻¹).comp θ.toLinearMap
 change ayn p q≤(avd E r.A r.B).comap L
 apply Submodule.span_le.mpr
 rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
 · change c₀⁻¹*θ.toRingHom (p.coeff i)∈avd E r.A r.B
   rw[←coeff_map,h.left,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tp,num,Duo.akS,av1]
   exact ayi _ _ _ _ _ _ _
 · change c₀⁻¹*θ.toRingHom (q.coeff i)∈avd E r.A r.B
   rw[←coeff_map,h.right,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tq,den,Duo.akT,av1]
   exact ayi _ _ _ _ _ _ _
theorem axY(hjet:bj1 f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,afX θ.toRingHom M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker θ.toRingHom))
  (hs:s≤36798)(hn:233408<n):
  anK (RingHom.ker θ.toRingHom) T u (af9 k r.A r.B):=by
 obtain⟨p,q,c,h⟩:=r.clear.ayd r.tp r.tq
 apply(r.agI h hjet hval hreg hsee hx hs hn).cover _ (inv_ne_zero h.unit) (r.ayc h)
 refine⟨q.coeff 0,ayr p q 0,?_⟩
 change θ.toRingHom (q.coeff 0)≠0
 rw[←coeff_map,h.right,coeff_C_mul,tq,taylor_coeff_zero]
 exact mul_ne_zero h.unit (r.unit hjet.ae6 (by omega))
end blA
end
section
variable{a₀:Fin 4}
variable{k₀:Type} [Field k₀][Algebra k₀ G]
theorem blA.covered(r:blA π b ρ v M d n s)
  (κ:k₀ →+* E)
  (hκ:∀c:k₀,af4 π (κ c)=algebraMap k₀ G c)
  (hjet:bj1 f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,afX π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤36798)(hn:233408<n):
  anK (RingHom.ker π) T u (af9 k₀ r.A r.B):=by
 letI:=κ.toAlgebra
 letI:=(af4 π).toAlgebra
 letI:IsScalarTower k₀ E G:=IsScalarTower.of_algebraMap_eq fun a=>(hκ a).symm
 let θ₀:MvPolynomial (Fin 4) E →ₐ[E] G:={π with commutes':=fun _=>rfl}
 exact blA.axY (θ:=θ₀) (k:=k₀) r hjet hval hreg hsee hx hs hn
end
end
end
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:aeH E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:bhy}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:bjX}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
namespace Graph
variable(G:Graph E)
theorem tMZ(h:bj1 f ι u d j T 3 n):bj1 f ι u d (G.point ∘ j) T 2 n:=by
 refine⟨h.constant,h.unit,h.char,h.ae6,h.inside,h.values,h.init,fun z hz i hi=> ?_⟩
 fin_cases i
 · exact h.aeW _ hz 0 (by decide)
 · exact h.aeW _ hz 1 (by decide)
 · contradiction
 · contradiction
end Graph
end
section
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bjX}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
theorem blA.ay1(g:blA φ b ι (ν Polynomial.X)
  (G.agt d) d n s)(he:afS k d)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤36798):
  blx k (Graph.jets φ g.deriv) g.deriv g.num g.den:=by
 have hb:af4 (Graph.jets φ g.deriv)=af4 φ:=
  RingHom.ext fun c=>Graph.ay5 c
 have hx:Graph.jets φ g.deriv (MvPolynomial.X 0)=φ (MvPolynomial.X 0):=
  Graph.ayY g.orbit (by decide)
 refine⟨?_,?_,?_,?_⟩
 · rw[hb,hx]
   exact g.awu hc' he.var hf hn hs
 · rwa[hb]
 · intro c
   have hd:g.deriv (af4 φ (afd E c)) =
     af4 φ (d (afd E c)):=g.orbit.base _
   rw[←hc,hd,he.constant,map_zero]
 · intro i
   rw[hx,Graph.ay6]
theorem blA.ay2
  (g:blA φ b ι (ν Polynomial.X) (G.agt d) d n r.x)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)(hd:afS k d)
  (hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(G.agt d).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:G.eqn∈RingHom.ker φ)(hR':tJJ k G.law)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.agt d).bj4 d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (af9 k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(auo k E F H).toAlgebra
 have h:atz k F E H:=fun p=>aup p
 obtain⟨δ,hδ⟩:=auD F H
 let θ₀:=awo E H g.num g.den
 let θ:=θ₀.comp G.ayK
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.ay1 hd hc hι hf hp hr.aay.2.2.1
 have hker:RingHom.ker θ.toRingHom≤RingHom.ker φ:=by
  intro R h'
  have hh:Graph.jets φ g.deriv (G.ayK R)=0:=ho.specialize h h'
  have eq:=RingHom.congr_fun (Graph.restore g.orbit hR) R
  exact eq.symm.trans hh
 have hgen:θ₀ G.law=0:=
  ho.extend h hchar (Graph.ay7 g.orbit) hR'
 have hsep:Graph.jets φ g.deriv (MvPolynomial.pderiv 3 G.law)≠0:=by
  rw[G.azc,Graph.lowers g.orbit G.lower]
  exact g.orbit.denom
 have hor:Orbit θ.toRingHom (G.agt d) d δ:=
  Graph.ayX (ho.orbit h hd hδ hgen hsep) hgen
 have hθ:θ (MvPolynomial.X (G.agt d).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change awo E H _ _ (G.ayK (MvPolynomial.X 0))=_
  rw[G.ayM,ite_eq_right (by decide),awp]
  change awn H g.num g.den 0=_
  rw[awn,aww,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.awf h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply axt (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 refine hcut _ (RingHom.ker_isPrime _) hker ?_ (hg.singular g.upper (by omega))
 change θ₀ (G.ayK G.eqn)=0
 rw[G.ayN,map_mul,hgen,mul_zero]
end
end aaa
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:aeH E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:bhy}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:bjX}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
namespace Graph
open Projection
variable{G:Graph E}{c:ℚ}
theorem Bounded.tM8[CharP E p][Infinite E](h:G.Bounded s v)
  (hB:B.S=four s)(hv:B.T=three v)(hs:s≤18)
  (h₀:2000000<p)
  (hh:afQ B P T j s v l c r.graph)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:bj1 f ι u d j T i n)
  (hm:∀z∈T,(G.agt d).Regular d (j z))
  (hG:G.eqn∈P)(hu:G.A∉P)
  (hf:∃I:Ideal (MvPolynomial Coord E),
   I.IsPrime∧I≤P∧G.eqn∈I∧(G.agt d).bj4 d basis ι u n r.x∉I):
  Tangent ((G.agt d).differential d) P ∧
   (G.agt d).bj4 d basis ι u n r.x∈P:=by
 have h₁:(G.agt d).Small B.S s:=by rw[hB];exact h.agv d
 have h₂:(G.agt d).Small B.T v:=by rw[hv];exact h.index d
 have ht:=hh.bj9 hr hn hJ hm rfl h₁ h₂
 refine⟨?_,ht 0 (by decide)⟩
 have hq:=aoV hh.prime hh.dim_eq hG (by rwa[G.azb])
 let _:=hh.prime
 have hp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨q,_,he⟩:=apw hp hq
 obtain⟨hd,hx,hx',_,_,_,hg,_⟩:=hr.aay
 by_cases hdeg:q.totalDegree≤31500
 · apply h.extend hh.prime hG hu he
   have hw:0<s:=(h.pos.trans_le h.wide)
   have hv':=h.pos
   have ad3:af2 B s v (Projection.lower E q) 63000:=by
    have hb:(Projection.lower E q).totalDegree≤31500:=(totalDegree_rename_le _ _).trans hdeg
    constructor
    · rw[hB]
      exact(agO (k:=s) (fun i=>by fin_cases i<;>simp[four]<;>omega) _).mono
       (Nat.mul_le_mul_right _ (by omega))
    · rw[hv]
      apply(agO (k:=2*v) (fun i=>by fin_cases i<;>simp[three]<;>omega) _).mono
      rw[←mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
   have hq':Projection.lower E q∈P:=
    show q∈Projection.base P from he.symm ▸ Ideal.mem_span_singleton_self _
   apply hh.contains ((aeH.aga h₁ h₂ hm).deriv ad3) (t:=1) (by decide) (by omega)
   intro z hz
   exact(aeH.aga h₁ h₂ hm).afs z hz _ (afF.mpr (hh.agI z hz _ hq'))
 have hy:basis.d≤r.x:=by omega
 apply h.acs hh.prime hG hu he ((h.agv d).bj4 _ basis ι u hy hn) ht (by omega) _ hf
 have hn':r.x*r.x+2*r.x-basis.d*basis.d≤36798*36798+2*36798:=
  (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul hx' hx') (Nat.mul_le_mul_left _ hx'))
 have hmax:=Nat.mul_le_mul hn' hs
 omega
end Graph
end
section
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bjX}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
theorem bj1.assemble
  (h:bj1 f ι u d j₀ T i₀ n)(hM:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hp:D.IsPrime)(ht:1<T.card)(hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E D)
  (htan:Tangent (M.differential d) D)
  (hsep:M.differential d M.D-M.D*M.R∈D)
  (hcheck:M.bj4 d b ι u n r.x∈D):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),D=RingHom.ker φ ∧
   Nonempty (blA φ b ι u M d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh D hp
 obtain⟨z,hz,y,hy,he⟩:=Finset.one_lt_card.mp ht
 have hD:φ M.D≠0:=by
  intro h'
  exact(hreg z hz).unit (by rw[←MvPolynomial.aeval_eq_eval];exact hs z hz _ h')
 rw[RingHom.mem_ker,map_sub,map_mul,sub_eq_zero] at hsep
 obtain⟨δ,hδ⟩:=Orbit.agf hh htan hD hsep
 have hm:∀a,φ (MvPolynomial.X M.value)≠af4 φ a:=by
  rw[hM]
  intro a ha
  have hx:MvPolynomial.X 0-MvPolynomial.C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub];exact sub_eq_zero.mpr ha
  have h' (x:K) (hx':x∈T):j₀ x 0=a:=by
   have hl:=hs _ hx' _ hx
   rwa[MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,
    sub_eq_zero] at hl
  exact he (h.values hz hy ((h' z hz).trans (h' y hy).symm))
 obtain⟨hd,hx,_⟩:=hr.aay
 obtain⟨a,ha,ha',q,hq,hq'⟩:=hδ.blF (b:=b) h.constant h.unit
  h.char h.ae6 hm (by omega:b.d<r.x) hn (RingHom.mem_ker.mp hcheck)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,a,ha,ha',q,hq,hq'⟩⟩⟩
theorem tM3(hb:afT k d ι n)
  (g:blA φ b ι (ν Polynomial.X) (G.agt d) d n r.x)
  (h:bj1 f ι (ν Polynomial.X) d j₀ T 2 n)
  (hreg:∀z∈T,(G.agt d).Regular d (j₀ z))
  (hr:r.Valid b.d)(hx:G.Bounded s v₀)(hv:v₀≤4)
  (hB:B₀.S=four s)(hV:B₀.T=three v₀)(ha:2*s≤B₀.a)(hb':2*v₀≤B₀.b)
  (hG:G.eqn∈RingHom.ker φ)(hG':tJJ k G.law)
  (hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E (RingHom.ker φ))
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.agt d).bj4 d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)(h₂:m=1∨m=2)
  {c:ℚ}(hc:95000/2*(64000/2:ℚ)^m≤c):
  Cap (load (RingHom.ker φ) T j₀ (fun _=>1)) (m+1)
   (c*coeff (B₀.aeX E) (RingHom.ker φ) (m+1)):=by
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hseen:∀z∈T,afX φ (G.agt d) g.deriv (j₀ z):=
  fun z hz=>Graph.azj g.orbit hG (hs z hz) (hreg z hz).unit
 have hn:=hb.length
 have hx':=hr.aay.2.2.1
 have hg:=g.covered (afd E) hbase h rfl hreg hseen hs hx' (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:=RingHom.ker_isPrime φ
 have hl:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hp.ne_top
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hv':=hx.pos
 have ht:=hx.wide
 have hw (i:Coord) (hi:i≠0):1≤three v₀ i:=by
  fin_cases i
  · contradiction
  · exact le_rfl
  · exact(by decide:1≤2)
  · exact hv'
 have hk:=g.ay2 hbase hι hb.deriv h.ae6 hb.char hr (by omega) hb.upper
  (hx.index d) hw hx.pos hG hG' hcut hm (e:=3/2*L) (by change L<3/2*L;linarith)
  (a:=(3/2*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m/((m+1:ℕ):ℚ))
  (by rw[mul_div_cancel₀ _ (by positivity)])
 apply hg.mass hp hm (by omega) _ hk
 · refine ay0 hx.pos hv hl h₂ ?_ hc
   refine Box.agk (by split<;>decide) ?_ ?_ hm
   · intro i
     apply le_trans _ ha
     rw[hB]
     exact Nat.mul_le_mul (by split<;>decide) (by fin_cases i<;>simp[four]<;>omega)
   · intro i
     apply le_trans _ hb'
     rw[hV]
     fin_cases i<;>simp[three]<;>split_ifs<;>omega
 intro z hz
 have hsep:MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 G.eqn)≠0:=by
  rw[G.azb];exact(hreg z hz).unit
 rcases h₂ with rfl | rfl
 · exact agC hp hm (hs z hz) hG hsep
 exact⟨0,apC (hs z hz) hG hsep⟩
end
section
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bjX}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
def tM7(r:bjX)(m:ℕ):=
 if m=2 then ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)*((↑(max 64000 r.agK:ℕ):ℚ)/2)
 else ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^m
theorem tM5(hr:r.Valid b.d)(m:ℕ):95000/2*(64000/2:ℚ)^m≤tM7 r m:=by
 have hc:(95000:ℚ)≤r.c:=by exact_mod_cast hr.aay.2.2.2.1
 have hg:(64000:ℚ)≤r.graph:=by exact_mod_cast hr.aay.2.2.2.2.2.2.1
 unfold tM7
 split
 · rename_i he
   rw[he,pow_two,←mul_assoc]
   have hs:(64000:ℚ)≤ ↑(max 64000 r.agK:ℕ):=by exact_mod_cast le_max_left _ _
   gcongr<;>first | assumption | linarith
 exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  (by positivity) (by positivity)
theorem tM4(hr:r.Valid b.d)(m:ℕ):1≤tM7 r m:=
 le_trans (one_le_mul_of_one_le_of_one_le (by norm_num)
  (one_le_pow₀ (by norm_num))) (tM5 hr m)
structure tM2(k:Type) [Field k] [Algebra (Polynomial k) E]
  {f:bhy}(b:f.Basis)(ι:K →+* E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(T:Finset K)(n:ℕ)(r:bjX)(G:Graph E)
  (B:Box Coord)(s v:ℕ)(R:MvPolynomial Coord E):Prop where
 awu:afT k d ι n
 jet:bj1 f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 n
 rate:r.Valid b.d
 aay:G.Bounded s v
 deg:s≤18
 index:v≤4
 azV:B.S=four s
 vert:B.T=three v
 left:2*s≤B.a
 right:2*v≤B.b
 regular:∀z∈T,(G.agt d).Regular d (j z)
 agI:∀z∈T,j z∈zeroLocus E (Ideal.span {R})
 prime:G.Component R
 short:tJJ k G.law
namespace tM2
variable(h:tM2 k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem first:(G.agt d).Small B₀.S s:=by rw[h.azV];exact h.aay.agv d
theorem second:(G.agt d).Small B₀.T v₀:=by rw[h.vert];exact h.aay.index d
theorem length:2*r.x≤n:=by
 have hn:=h.awu.length
 have hx:=h.rate.aay.2.2.1
 omega
theorem curve:
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/2):=by
 have hJ:=h.jet
 have H:=(G.agt d).bj6 h.regular hJ.init hJ.constant hJ.unit hJ.char hJ.ae6
  hJ.inside hJ.inj (by decide:0<2) h.first h.second h.left h.right
 have hh:=h.rate.aay
 have ht:=h.awu.length
 have hv:Set.InjOn (fun z=>eval (j₀ z) ((G.agt d).flow d 0)) (T:Set K):=
  by simpa only[aeH.flow,eval_X,agt] using hJ.values
 have hr:=H.all (I:=Ideal.span {R}) h.rate (by omega) (by omega) hv
 refine hr.mono ?_
 push_cast
 linarith
theorem singular{U:Finset K}(hu:U⊆T)
  (hD:Ideal.span {R}≤D)(hp:D.IsPrime)(hd:dim D=m+1)
  (hh:m=1∨m=2)(ht:1<U.card)
  (hs:∀z∈U,j₀ z∈zeroLocus E D)
  (htan:Tangent ((G.agt d).differential d) D)
  (hch:(G.agt d).bj4 d b ι (ν Polynomial.X) n r.x∈D)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤D →
   G.eqn∈I→(G.agt d).bj4 d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1):
  Cap (load D U j₀ (fun _=>1)) (m+1) (tM7 r m*coeff (B₀.aeX E) D (m+1)):=by
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 have hJ:=h.jet.sub hu (le_refl 2)
 have hr (z:K) (hz:z∈U):=h.regular z (hu hz)
 have hv:(G.agt d).differential d (G.agt d).D-
   (G.agt d).D*(G.agt d).R∈D:=by
  rw[G.ayT,sub_right_comm,sub_self,zero_sub]
  exact D.neg_mem hG
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=hJ.assemble (M:=G.agt d) rfl hr h.rate h.length hp ht hs htan hv hch
 exact tM3 h.awu g hJ hr h.rate h.aay h.index h.azV h.vert h.left h.right
  hG h.short hs hcut hd hh (tM5 h.rate m)
theorem agK[CharP E 2130706433]
  (hf:(G.agt d).bj4 d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (tM7 r 1):=by
 intro D hD hp hd
 rw[←agp]
 let U:=agn D T j₀
 have hu:U⊆T:=ago
 have hs (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(agr.mp hz).2
 by_cases ht:U.card≤1
 · exact agq hd (le_trans (by exact_mod_cast ht) (tM4 h.rate 1))
 obtain⟨z,hz⟩:=card_pos.mp (show 0<U.card by omega)
 have hA:G.A∉D:=by
  intro hA
  have he:=hs z hz _ hA
  rw[aeval_eq_eval] at he
  exact(h.regular z (hu hz)).unit he
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 by_contra hh
 have hb:afQ B₀ D U j₀ s v₀ 2 ((r.c+1:ℚ)/2) r.graph:=by
  refine⟨hp,hd,hs,by decide,h.left,h.right,by positivity,(h.curve.restrict hD).sub hu,?_⟩
  simpa[tM7,U] using hh
 obtain⟨htan,hch⟩:=h.aay.tM8 h.azV h.vert h.deg (p:=2130706433) (by decide)
  hb h.rate h.length (h.jet.sub hu (le_refl 2)) (fun z hz=>h.regular z (hu hz)) hG hA
  ⟨_,Ideal.isPrime_span_singleton_of_prime h.prime.prime,hD,Ideal.mem_span_singleton.mpr h.prime.factor,hf⟩
 apply hh
 apply h.singular (m:=1) hu hD hp hd (Or.inl rfl) (by omega) hs htan hch
 intro I hi hi' hg hF
 exact axv h.prime.prime (h.prime.minimal I hi (fun e=>hA (hi' e)) hg) hf hF
end tM2
end Graph
end
end aaa
end
namespace aaa.Graph
theorem tM6{d:ℕ}{r:bjX}(hr:r.Valid d):
  tM7 r 2≤524000000000000/8:=by
 have hh:(r.c+1:ℚ)*r.graph*↑(max 64000 r.agK:ℕ)≤524000000000000:=by
  exact_mod_cast hr.af7.2.2.2.1
 simp only[tM7,if_true]
 linarith only[hh]
end aaa.Graph
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bjX}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
namespace tM2
variable(h:tM2 k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem dim_eq:dim (Ideal.span {R})=3:=by
 have hd:=natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.prime.ne_zero
  (Ideal.isPrime_span_singleton_of_prime h.prime.prime).ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hd
 exact Nat.succ.inj hd
theorem volume[CharP E 2130706433]:
  Cap (load (Ideal.span {R}) T j₀ (fun _=>1)) 3
   (tM7 r 2*coeff (B₀.aeX E) (Ideal.span {R}) 3):=by
 have hp:=Ideal.isPrime_span_singleton_of_prime h.prime.prime
 by_cases ht:T.card≤1
 · exact agq h.dim_eq (le_trans (by exact_mod_cast ht) (tM4 h.rate 2))
 by_cases hf:(G.agt d).bj4 d b ι (ν Polynomial.X) n r.x∈Ideal.span {R}
 · apply h.singular (m:=2) (Subset.refl T) le_rfl hp h.dim_eq (Or.inr rfl)
    (by omega) h.agI (h.prime.fixed d) hf
   intro I hi _ he _
   have hh:G.eqn≠0:=by
    intro hh
    apply h.prime.unit
    rw[←G.azb,hh,map_zero];exact Ideal.zero_mem _
   exact axu hi hh he
 have hh:=h.agK hf
 obtain⟨hd,hx,_⟩:=h.rate.aay
 have h':b.d≤r.x:=hd.trans (le_trans (by decide) hx)
 have hfee:af2 B₀ s v₀ ((G.agt d).bj4 d b ι (ν Polynomial.X) n r.x) (r.wt b.d):=
  ⟨h.first.bj4 _ _ _ _ h' h.length,h.second.bj4 _ _ _ _ h' h.length⟩
 have hw:18334<r.x:=by omega
 have hc:=h.rate.af7.1.le.trans (Nat.mul_le_mul_right _ (le_max_right 64000 r.agK))
 generalize hδ:(18334:ℕ)=δ₁ at hw hc
 have hcheck:=h.jet.bj4 h.regular rfl b hδ hw.le h.length
 have hs:tM7 r 1*((r.wt b.d:ℚ)/2)≤ ↑(r.x-δ₁:ℕ)*tM7 r 2:=by
  have h₀:tM7 r 2=tM7 r 1*((↑(max 64000 r.agK:ℕ):ℚ)/2):=by norm_num[tM7]
  rw[h₀,mul_left_comm (↑(r.x-δ₁:ℕ):ℚ)]
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (tM4 h.rate 1))
  rw[←mul_div_assoc,←Nat.cast_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw[mul_comm];omega))
   (by norm_num)
 exact hh.uniform (d:=3) (l:=r.x-δ₁) (le_trans zero_le_one (tM4 h.rate 1)) (by decide)
  le_rfl hp h.dim_eq hf (hfee.allowed (by decide:0<2) h.left h.right)
  (fun z hz=>Ideal.mem_sup_right (hcheck _ hz)) (by omega) hs
theorem count[CharP E 2130706433]:
  (T.card:ℚ)≤524000000000000/8*coeff (B₀.aeX E) (Ideal.span {R}) 3*6:=by
 apply le_trans (apS (d:=3) (by simp) h.agI h.volume)
 rw[show Nat.factorial 3=6 by decide,Nat.cast_ofNat]
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (tM6 h.rate) (amq h.dim_eq.le)) (by norm_num)
end tM2
end Graph
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bjX}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
open aae
theorem tJL[CharP E 2130706433]
  (hp:afT k d ι n)
  (hj:bj1 f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hb:G.Bounded s v₀)(hs:s≤18)(hv:v₀≤4)
  (he:∀z∈T,eval (j₀ z) G.law=0)
  (ha:∀z∈T,eval (j₀ z) G.A≠0)
  (hshort:tJJ k G.law)
  (h₁:aBn s v₀≤e)
  (h₂:G.a≠0→3≤v₀→aBR s v₀≤e):
  (T.card:ℚ)≤524000000000000*e:=by
 rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
 · have h₀:(v₀:ℚ)≤ s:=by exact_mod_cast hb.wide
   have hn:0≤e:=le_trans (by
    unfold aBn
    linarith only[mul_le_mul_of_nonneg_right h₀ (sq_nonneg (v₀:ℚ)),
     (show(0:ℚ)≤(v₀:ℚ)^3 by positivity)]) h₁
   rw[ht,card_empty,Nat.cast_zero]
   positivity
 have hd:∀y∈T,eval (G.point (j₀ y)) G.A≠0:=by
  intro y hy
  rw[G.keep G.lower];exact ha y hy
 obtain⟨R,hR⟩:=component (G.ayW (he _ hz)) (hd _ hz)
 let B₀:=an9 s v₀ hb.pos hb.wide
 have hh:aBd B₀ s v₀:=⟨hb.wide,hb.pos,rfl,rfl,rfl,rfl⟩
 have hc:tM2 k b ι d (G.point ∘ j₀) T n r G B₀ s v₀ R:=
  ⟨hp,G.tMZ hj,hr,hb,hs,hv,rfl,rfl,le_rfl,le_rfl,
   fun y hy=>G.regular (hj.aeW _ hy) (he _ hy) (ha _ hy),
   fun y hy=>hR.agI (G.ayW (he _ hy)) (hd _ hy),hR,hshort⟩
 have hl:coeff (B₀.aeX E) (Ideal.span {R}) 3*6/8≤e:=by
  by_cases hx:G.a=0
  · exact(hh.aBp hR hx).trans h₁
  exact(hh.aBT hR hb (hb.high hx)).trans (h₂ hx (hb.high hx))
 linarith only[hc.count,hl]
end Graph
end
end aaa
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
open aaa aaa.aeP
noncomputable section
namespace aaa
section
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bjX}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
theorem blA.f3y(h:blA φ b ι (ν Polynomial.X)
  (f3u d R) d n s)(he:afS k d)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤36798)
  (hx:φ (MvPolynomial.X 3)=0):
  f3l k φ h.deriv h.num h.den:=by
 have hg:=h.awu hc' he.var hf hn hs
 refine⟨⟨hg.deriv,hg.left,hg.right,hg.akE,hg.value,
  hg.num.trans Dp,hg.den⟩,hc,?_,?_⟩
 · intro c
   have hd:h.deriv (af4 φ (afd E c)) =
     af4 φ (d (afd E c)):=h.orbit.base _
   rw[←hc,hd,he.constant,map_zero]
 intro i
 split
 · subst i
   exact hx
 exact h.orbit.f3x i (by omega)
theorem blA.f3z
  (g:blA φ b ι (ν Polynomial.X) (f3u d R) d n r.x)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)(hd:afS k d)
  (hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(f3u d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hz:φ (MvPolynomial.X 3)=0)
  (hR:R∈RingHom.ker φ)(hR':aeU k R)
  (hcut:afO k (RingHom.ker φ)
   ((f3u d R).bj4 d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (af9 k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(auo k E F H).toAlgebra
 have h:atz k F E H:=fun p=>aup p
 obtain⟨δ,hδ⟩:=auD F H
 let θ:=f3v E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.f3y hd hc hι hf hp hr.aay.2.2.1 hz
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,aeU k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 2 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 2 R*MvPolynomial.pderiv 2 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (f3u d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change f3v E H _ _ (MvPolynomial.X 0)=_
  rw[f3w,ite_eq_right (by decide:(0:Fin 4)≠3)]
  change awn H g.num g.den 0=_
  rw[awn,aww,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.awf h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply axt (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
end
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:bhy}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:bjX}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
structure tJr(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:bjX)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E)(p₀ p₁:ℕ):Prop where
 agl:afQ B P S j s v l ((p₁+1:ℚ)/l) p₀
 jets:bj1 f ι u d j S 2 n
 top:MvPolynomial.X 3∈P
 law:Q∈P
 sep:pderiv 2 Q∉P
 regular:∀z∈S,(f3u d Q).Regular d (j z)
 speed₁:(f3u d Q).Small B.S s
 speed₂:(f3u d Q).Small B.T v
 tangent:Tangent ((f3u d Q).differential d) P
 singular:(f3u d Q).bj4 d basis ι u n r.x∈P
variable{p₀ p₁:ℕ}
theorem tJr.agB(h:tJr P T basis ι u d j n r B l s v Q p₀ p₁)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤p₁)(ht:l≤p₀):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (blA φ basis ι u (f3u d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh P h.agl.prime
 have hD:φ (f3u d Q).D≠0:=by
  have h₀:φ (pderiv 2 Q)≠0:=h.sep
  simpa only[f3u,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh h.tangent hD (by rw[f3A,map_mul])
 have hl':=h.agl.scale
 have h₁:1≤(p₁+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤p₁+1 by omega)
 have h₂:1≤(p₀:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.agl.agu (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.blF (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.ae6 hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
variable{M:aeH E Coord}
theorem afQ.tJC(h:afQ B P T j s v l c r.agK)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:bj1 f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (hs:M.Small B.S s)(hv:M.Small B.T v):
  M.bj4 d basis ι u n r.x∈P:=by
 obtain⟨hd,hx,_⟩:=hr.aay
 have h':basis.d≤r.x:=hd.trans (le_trans Dp hx)
 have hfee:af2 B s v (M.bj4 d basis ι u n r.x) (r.wt basis.d):=
  ⟨hs.bj4 _ _ _ _ h' hn,hv.bj4 _ _ _ _ h' hn⟩
 have ht:=hr.af7.1
 have hw:18334<r.x:=by omega
 generalize hδ:(18334:ℕ)=δ at hw ht
 exact h.contains hfee (t:=r.x-δ) (by omega)
  (ht.le.trans_eq (mul_comm _ _)) (hJ.bj4 hm h₀ basis hδ hw.le hn)
theorem bjX.Valid.tJu{r:bjX}{d:ℕ}(h:r.Valid d):
  r.agK≤73340:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,last⟩:=h.good
 exact last
end
end aaa
end
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{E:Type} [Field E]{P:Ideal (MvPolynomial Coord E)}
 {F G:MvPolynomial Coord E}{s v l r:ℕ}{i:Coord}{w:Set Coord}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
theorem tJy [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : avf B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 25 ≤ s) (hv : 25 ≤ v) (hf : 72000 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.agd
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.boX.pos),one_mul]
      exact_mod_cast hl
    exact agq h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [dP5 h.prime (h.agI _ hx) (h.agI _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := dQl h.prime h.dim_eq (h.agI _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        dQn h.prime (h.agI _ hx) (h.agI _ hy) hm hwg hg hg₀ hdg
      have hd := h.avw hc hf' (k:=9600) (n:=2) (by omega) (by omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact dQi h.prime ih hi' hh hf' hfp (hd 1 Dp)
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg
end
section
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
/-- With a linear vertical equation the projection degree controls the
whole surface degree. One interval suffices for all the relevant curves. -/
theorem tJB{a b:ℚ}{m:ℕ}
  (ha:0<a)(ha':a≤229)(hm:a≤1*m)(hb:40000≤b)
  (hv:25≤v)(hr:72000≤r)(hx:b≤120000*a):
  ∃n c k j:ℕ,2*n≤k*v∧k+j≤r∧j≤37000∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/100∧(n:ℚ)*b+1<99*c*(n:ℚ)^2/200):=by
 refine⟨400000,min m 4000,32000,2500,by omega,by omega,by decide,
  min_le_left _ _,by omega,?_,?_⟩
 · push_cast;linarith
 right
 refine⟨by omega,?_⟩
 rcases le_total m 4000 with h|h
 · rw[min_eq_left h];push_cast;linarith
 rw[min_eq_right h];push_cast;linarith
theorem tJA[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:avf B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤1)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤229)
  (hz:40000≤affineDegree P)(hv:25≤v)(hfee:72000≤r)
  (hx:affineDegree P≤120000*affineDegree I)
  (hs:v≤ s):Tangent D P:=by
 have he:=Projection.aoV hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.apw hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤1*p.totalDegree:=by
  apply(pID hd hr hm (Projection.independent hp₁ (Projection.apj _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  tJB (affineDegree_pos hi.ne_top) ha hbound hz hv hfee hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.agd
  exact agq h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=dQs h.prime h.dim_eq (h.agI z hz) n
 have abw:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (hOX hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (pIC hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at abw
 norm_num[Nat.factorial] at abw
 rw[←hp'] at abw
 have hrank:=((Nat.cast_le.mpr (Projection.aoU P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt abw
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=hOZ hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have ad3:af2 B s v L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*v:=hn
  constructor
  · rw[h.boX.first]
    exact abo.acJ (by omega)
  rw[h.boX.second]
  have hcap:abo (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   agO (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*v by omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change abo Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact abo.const _
  intro i
  change abo Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact abo.var _
 have hc':af1 D P j₁ L:=h.agJ ad3 (t:=1) Dp (by omega)
  (fun z hz=>afF.mpr (h.agI z hz L hg)) hc.afs hc.deriv
 apply dQq hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'
end
end aaa.Trace
end
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bjX}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem tJz(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:45000≤r)(hl:0<l)
  (hs:l=3*q)(hv:0<v)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  30000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(45000:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(270000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*45000*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=270000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
variable{p₀ p₁:ℕ}
theorem tJr.tJv(h:tJr D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R p₀ p₁)
  (hc:95000≤p₁)(ht:45000≤p₀)(hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤45000)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((f3u d R).bj4 d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.agB hr (by omega) (by omega) (by omega)
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (f3u d R) g.deriv (j₀ z):=by
  intro z hz A hA _ he
  apply agw
  intro i
  by_cases hi:i=3
  · subst i
    have hx:j₀ z 3=0:=by
     simpa using (show MvPolynomial.aeval (j₀ z) (MvPolynomial.X 3)=(0:E) from
      h.agl.agI z hz _ h.top)
    rw[offset,hx,map_zero,sub_zero]
    exact hA h.top
  exact he i (g.orbit.f3x i (by omega))
 have hg:=g.covered (afd E) hbase h.jets rfl h.regular hs h.agl.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.agl.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 2 (204000*v₀*L):=by
  refine g.f3z hbase hι hd h.jets.ae6 hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) hv h.top h.law hR hcut h.agl.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 2 t:=by
  apply agC h.agl.prime h.agl.dim_eq (h.agl.agI z hz) h.top
  simp
 have hm:=hg.mass h.agl.prime h.agl.dim_eq Dp he hu
  (b:=30000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.agl.agd
 refine af5 hm (fun _=>le_rfl) ?_
 have hl':=h.agl.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply tJz _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.agk (by positivity) _ _ h.agl.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
theorem Trace.tJw{budget:ℕ}(h:Trace B₀ D T j₀ l s v₀ budget)(hfee:72000≤budget)
  (hjet:bj1 f ι (ν Polynomial.X) d j₀ T 2 n)
  (htop:MvPolynomial.X 3∈D)(hlaw:R∈D)(hsep:pderiv 2 R∉D)
  (hreg:∀z∈T,(f3u d R).Regular d (j₀ z))
  (hsp:(f3u d R).Small B₀.T v₀)
  (htan:Tangent ((f3u d R).differential d) D)
  (hsing:(f3u d R).bj4 d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((f3u d R).bj4 d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hl':=h.boX.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=agh D h.prime
 have hD:φ (f3u d R).D≠0:=by
  have h₀:φ (pderiv 2 R)≠0:=hsep
  simpa only[f3u,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh htan hD (by rw[f3A,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠af4 φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.agI z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.agd (agq h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤budget from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.blF (b:=b) hjet.constant hjet.unit
  hjet.char hjet.ae6 hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:blA φ b ι (ν Polynomial.X) (f3u d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (f3u d R) g.deriv (j₀ z):=by
  intro z hz A hA _ he
  apply agw
  intro i
  by_cases hi:i=3
  · subst i
    have hx:j₀ z 3=0:=by
     simpa using (show MvPolynomial.aeval (j₀ z) (MvPolynomial.X 3)=(0:E) from
      h.agI z hz _ htop)
    rw[offset,hx,map_zero,sub_zero]
    exact hA htop
  exact he i (g.orbit.f3x i (by omega))
 have hg:=g.covered (afd E) hbase hjet rfl hreg hs h.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 1 (4*L):=by
  refine g.f3z hbase hι hd hjet.ae6 hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) hv htop hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.dQo h.prime h.dim_eq (h.agI z hz) htop ?_ hS hA (hV z hz)
  simp
 have hm':=hg.mass h.prime h.dim_eq Dp he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.agd
 refine af5 hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.aeX E) (RingHom.ker φ) 1:=by
  apply Box.agk hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 have hc:(135:ℚ)≤budget:=by exact_mod_cast (show 135≤budget by omega)
 linarith only[mul_le_mul_of_nonneg_right hc (show 0≤L*(w:ℚ) by positivity)]
variable{U:MvPolynomial Coord E}
open Trace in
theorem Trace.tJx[CharP E 2130706433]{c₀:ℕ}(h:Trace B₀ D T j₀ l s v₀ c₀)
  {i:Coord}(hjet:bj1 f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.agK≤73340)
  (hs:v₀≤ s)(hv:25≤v₀)(hq:73690≤c₀∧c₀≤90000)
  (hs':73340*s≤(c₀-73340)*120000)
  (hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤229)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤1)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.bj4 d b ι u n r.x∉G):
  M.bj4 d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.bj4 d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.aay
 have h':b.d≤r.x:=by omega
 have hfee:af2 B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.bj4 _ _ _ _ h' hn,h₂.bj4 _ _ _ _ h' hn⟩
 have hc:=aeH.aga h₁ h₂ hreg
 have hc':=hr.af7.1
 generalize hδ:(18334:ℕ)=δ at hc' hb
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega
 have hlen:(c₀-73340)*t<2130706433:=by
  have ht₀:t≤36798:=by unfold t;omega
  exact lt_of_le_of_lt (Nat.mul_le_mul (show c₀-73340≤17000 by omega) ht₀) Dp
 have hw:r.wt b.d≤73340*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 have hstill:af1 (M.differential d) D ((c₀-73340)*t) H:=
  h.agJ hfee ht' (by
   have he:73340*t+(c₀-73340)*t=t*c₀:=by
    rw[←Nat.add_mul,Nat.add_sub_of_le (show 73340≤c₀ by omega),Nat.mul_comm]
   rw[←he]
   exact Nat.add_le_add_right hw _) (hjet.bj4 hreg h₀ b hδ (by omega) hn)
   (fun z hz=>Tangent.agM (hreg z hz).acz _) hc.deriv
 have htotal:0<(c₀-73340)*t:=Nat.mul_pos (by omega) ht'
 refine⟨by simpa using hstill 0 htotal,?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.tJy hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
 by_cases hmid:affineDegree D≤(120000:ℚ)*affineDegree G
 · exact h.tJA hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) hv (by omega) hmid hs
 refine dQq hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have ad3:H.totalDegree≤(c₀-73340)*t*120000:=by
  have hh:=hfee.first
  rw[h.boX.first] at hh
  exact(acP hh).trans ((Nat.mul_le_mul_right s hw).trans (by
   have hbudget:=Nat.mul_le_mul_right t hs'
   rw[Nat.mul_right_comm 73340 s,Nat.mul_right_comm (c₀-73340) (120000)] at hbudget
   exact hbudget))
 calc
  _≤(((c₀-73340)*t*120000:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ad3) (affineDegree_nonneg _)
  _=(((c₀-73340)*t:ℕ):ℚ)*((120000:ℚ)*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)
def Trace.tJt(_s _v:ℕ):ℕ:=73690
end aaa
end
namespace ce2.aeP
export aaa.aeP (aDc aCN aDR aD7 charge aC2 aDN ajQ aDT ajL aC5 aC6 Gauge gauge aCP aCM center density row aDE powers aaL aDI basic aDJ)
end ce2.aeP
noncomputable section
namespace ce2.aeP
section
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{N:ℕ}{h k c Z₀ d:ℚ}
def aav(h k c Z₀ d:ℚ)(N e:ℕ):=
 ∑i∈range N,row h k c Z₀ d N e i
def aru(B:Box Coord)(l b u a w r t z:ℕ)(ε f:ℚ)(X₀ N e:ℕ):=
 aav (aD7 B l b u) (charge B l b u b u) (charge B l b u r t)
  (center B l b u a w r t z ε) (density f X₀) N e
theorem rWu(h k c Z₀ d:ℚ)(N:ℕ)(S:Finset J)(e:J→ℕ):
  (∑j∈range N, ∑i∈range (j+1), ∑x∈S,cell h k c Z₀ d (e x) i (j+1)) ≤
   ∑x∈S,aav h k c Z₀ d N (e x):=by
 refine(triangle (fun i j=> ∑x∈S,cell h k c Z₀ d (e x) i j)
  (fun i j=>sum_nonneg fun _ _=>aCV ..) N).trans_eq ?_
 unfold aav row
 conv_rhs=>rw[sum_comm]
 exact sum_congr rfl (fun i _=>sum_comm)
end
section
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
section
theorem aCT(he:1≤e)(hc:0≤c)(hd:0<d)
  (hh:0<h)(hk:0<k+c)(z:ℚ)(N:ℕ):
  aav h k c z d N e ≤
   ((e:ℚ)-1)*aDI h z (k+c) N+basic h z (k+c) (c+d) N*(c+d)/(c+e*d):=by
 have hq:0<c+e*d:=by positivity
 refine(sum_le_sum (s:=range N) (fun i _=>aDS he hc hd h k z N i)).trans_eq ?_
 simp only[sum_add_distrib,←sum_div,mul_assoc ((e:ℚ)-1),←mul_sum]
 rw[moment hk]
 unfold basic aaL aDI
 rw[show(∑i∈range N,aum (z-(c+d)/2-i*(k+c)))=powers (z-(c+d)/2) (k+c) N 4 from rfl]
 generalize powers z (k+c) N 3=x₁
 generalize powers z (k+c) N 4=x₂
 generalize powers (z-(c+d)/2) (k+c) N 4=x₃
 have hq':0<c+d:=by positivity
 field_simp
theorem aCU(he:1≤e)(hc:0<c)(hd:0<d)
  (hh:0<h)(k z:ℚ)(N:ℕ):
  aav h k c z d N e ≤
   aaL h z (k+c) N/c-e*d*aaL h z (k+e*c) N/(c*(c+e*d)):=by
 have hq:0<c+e*d:=by positivity
 refine(sum_le_sum (s:=range N) (fun i _=>ahY he hc hd hh k z N i)).trans_eq ?_
 rw[sum_sub_distrib,←sum_div,←sum_div,←mul_sum]
 unfold aaL
 rw[show(∑i∈range N,aum (z-i*(k+c)))=powers z (k+c) N 4 from rfl,
   show(∑i∈range N,aum (z-i*(k+e*c)))=powers z (k+e*c) N 4 from rfl]
 generalize powers z (k+c) N 4=x₁
 generalize powers z (k+e*c) N 4=x₂
 field_simp
end
section
def Bound(h k c z d:ℚ)(N m:ℕ)(a t:ℚ):=
 0≤t∧ ∀e:ℕ,1≤e→e≤ m→aav h k c z d N e≤a+((e:ℚ)-1)*e*t
theorem aCW(hc:0≤c)(hd:0<d)(hh:0<h)(hk:0<k+c)
  (ht:0≤t)
  (hp:aDI h z (k+c) N≤t ∨
   (aDI h z (k+c) N)^2*(c+d)≤4*basic h z (k+c) (c+d) N*t*d)(m:ℕ):
  Bound h k c z d N m (basic h z (k+c) (c+d) N) t:=by
 refine⟨ht,fun e he _=> ?_⟩
 exact(aCT he hc hd hh hk z N).trans (aDg hc hd
  (by exact_mod_cast he) ht (div_nonneg (aDt ..) (by positivity)) hp)
end
section
theorem aD4{l:ℕ}(hc:0<c)(hd:0<d)(hh:0<h)
  (hm:2≤ m)(ht:0≤t)
  (hs:∀e:ℕ,2≤e→e< m →
   d*(aaL h z (k+c) N/(c+d)-e*aaL h z (k+e*c) N/(c+e*d))≤t*c*e*((e:ℚ)-1))
  (hb:m≤l →
   d*(aaL h z (k+c) N-aaL h z (k+m*c) N)≤t*c*(c+d)*m*((m:ℚ)-1)):
  Bound h k c z d N l (aaL h z (k+c) N/(c+d)) t:=by
 refine⟨ht,fun e he hl=>(aCU he hc hd hh k z N).trans
  (aD5 hc hd (by exact_mod_cast he) ?_)⟩
 rcases lt_or_ge e m with hem|hem
 · by_cases he':2≤e
   · exact hs e he' hem
   have he':e=1:=by omega
   simp[he']
 exact aDu hc hd (by exact_mod_cast (show 1< m from hm))
  (by exact_mod_cast hem) ht (hb (hem.trans hl))
end
section
variable{A κ σ:ℚ}
def Valid(h k c z d:ℚ)(N m:ℕ)(A κ σ:ℚ):Prop:=
 ∀{J:Type} (S:Finset J) (w:J→ℕ),S.Nonempty →
  (∀x∈S,1≤w x∧w x≤ m) →
  d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ →
  (S.card:ℚ)*A+(∑x∈S,aav h k c z d N (w x))<(S.card:ℚ)*σ
theorem Bound.valid(hb:Bound h k c z d N m a t)
  (hd:0<d)(ht:A+a+κ*t/d<σ):
  Valid h k c z d N m A κ σ:=by
 intro J S w hS hw hbudget
 have hl:=sum_le_sum (s:=S) (fun x hx=>hb.2 _ (hw x hx).1 (hw x hx).2)
 rw[sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul] at hl
 have h₀:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS)
 have hu:=mul_le_mul_of_nonneg_right hbudget hb.1
 have h₁:(∑x∈S,((w x:ℚ)-1)*w x)*t≤S.card*(κ*t/d):=by
  rw[←mul_div_assoc,le_div_iff₀ hd]
  linarith only[hu]
 linarith only[hl,h₁,mul_lt_mul_of_pos_left ht h₀]
theorem aD8(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hr:r<z)(ht:t<z):p*r+q*t<z:=by
 have he:=congrArg (fun y=>y*z) hs
 rcases hp.eq_or_lt with hh|hh
 · subst p
   simp only[zero_add] at hs
   simpa[hs] using ht
 linarith only[he,mul_lt_mul_of_pos_left hr hh,mul_le_mul_of_nonneg_left ht.le hq]
variable{h₁ k₁ c₁ z₁ A₁ h₂ k₂ c₂ z₂ A₂:ℚ}
theorem tJs(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hh:0<h)(ha:0<h₁)(hb:0<h₂)
  (eh:h=p*h₁+q*h₂)(ek:k=p*k₁+q*k₂)
  (ec:c=p*c₁+q*c₂)(ez:z=p*z₁+q*z₂)
  (d:ℚ)(N e:ℕ):
  aav h k c z d N e≤p*aav h₁ k₁ c₁ z₁ d N e+q*aav h₂ k₂ c₂ z₂ d N e:=by
 unfold aav row cell
 rw[mul_sum,mul_sum,←sum_add_distrib]
 refine sum_le_sum fun i _=> ?_
 rw[mul_sum,mul_sum,←sum_add_distrib]
 refine sum_le_sum fun j _=>aDV hp hq hh ha hb eh ?_
 rw[ez,ek,ec]
 linarith only[congrArg (fun y=>y*d*aDd (i+j+1) i e) hs]
theorem Valid.aax(h₀:Valid h₁ k₁ c₁ z₁ d N m A₁ κ σ)
  (h₃:Valid h₂ k₂ c₂ z₂ d N m A₂ κ σ)
  (hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hh:0<h)(ha:0<h₁)(hb:0<h₂)
  (eh:h=p*h₁+q*h₂)(ek:k=p*k₁+q*k₂)
  (ec:c=p*c₁+q*c₂)(ez:z=p*z₁+q*z₂)
  (eA:A≤p*A₁+q*A₂):
  Valid h k c z d N m A κ σ:=by
 intro J S w hS hw hbudget
 have h₄:=sum_le_sum (s:=S) (fun x _=>tJs hp hq hs hh ha hb eh ek ec ez d N (w x))
 rw[sum_add_distrib,←mul_sum,←mul_sum] at h₄
 have h₅:=aD8 hp hq hs (h₀ S w hS hw hbudget) (h₃ S w hS hw hbudget)
 linarith only[h₄,h₅,mul_le_mul_of_nonneg_left eA (Nat.cast_nonneg S.card)]
end
end
section
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{P:ℕ→MvPolynomial Coord E→ Prop}{N l:ℕ}{f κ ε σ:ℚ}
structure aCO(T:Finset J) (y:J→ Coord→E) (a w N:ℕ)
  (P:ℕ→MvPolynomial Coord E→ Prop)(σ:ℚ) where
 aDZ:ℕ→ Submodule E (MvPolynomial Coord E)
 proper:∀j<N,aCN T y a w (j+1) (aDZ j)
 rows:∀j<N,aDZ j≤Submodule.span E {F | P (j+1) F}
 lower:σ≤((∑j∈range N,finrank E (aDZ j):ℕ):ℚ)
namespace aCO
variable(h:aCO T y a w N P σ)
include h
theorem extra(hp:aB4 D T y a w r t z)
  (hH:TypeCap H b u)(hc:IsRelPrime D H)
  (hs:(aDE a w b u r t z N:ℚ)<σ):
  ∃j<N, ∃F,P (j+1) F∧ ¬H^(j+1)∣F:=by
 by_contra! ht
 have hh (j) (hj:j<N):∀F∈h.aDZ j,H^(j+1)∣F:=by
  have hm:Submodule.span E {F | P (j+1) F} ≤
    (Ideal.span {H^(j+1)}).restrictScalars E:=
   Submodule.span_le.mpr (fun F hF=>Ideal.mem_span_singleton.mpr (ht j hj F hF))
  exact fun F hF=>Ideal.mem_span_singleton.mp (hm (h.rows j hj hF))
 apply hs.not_ge
 refine h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj=> ?_))
 exact(h.proper j (mem_range.mp hj)).forced hp hH hc (hh _ (mem_range.mp hj))
theorem axa[Infinite E]
  (hd:aCP B H b u l S y e f κ)
  (hp:aB4 D T y a w r t z)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:aCM B b u l a w S.card f κ ε)
  (hh:0<aD7 B l b u)(hj:j<N):
  (S.card:ℚ)*finrank E (h.aDZ j) ≤
   (S.card:ℚ)*aDR a w b u r t z (j+1) +
   ∑i∈range (j+1), ∑x∈S,
    cell (aD7 B l b u) (charge B l b u b u) (charge B l b u r t)
     (center B l b u a w r t z ε) (density f S.card) (e x) i (j+1):=by
 have hH:TypeCap H b u:=by
  have h₁:=hd.model.degree
  have h₂:=hd.model.index
  rw[hd.model.agE.first,aCu] at h₁
  rw[hd.model.agE.second] at h₂
  exact⟨hd.model.prime,h₁,h₂⟩
 refine(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((h.proper j hj).rank hp hH))
  (Nat.cast_nonneg S.card:(0:ℚ)≤_)).trans ?_
 rw[Nat.cast_add,Nat.cast_sum,mul_add,mul_sum]
 exact add_le_add le_rfl (sum_le_sum fun i _=>
  hd.aCR hm hp (h.proper j hj) hS hD hh i)
theorem aCQ[Infinite E]
  (hd:aCP B H b u l S y e f κ)
  (hp:aB4 D T y a w r t z)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:aCM B b u l a w S.card f κ ε)
  (hh:0<aD7 B l b u):
  (S.card:ℚ)*σ≤(S.card:ℚ)*aDE a w b u r t z N +
   ∑x∈S,aru B l b u a w r t z ε f S.card N (e x):=by
 have h₀:=sum_le_sum (s:=range N) fun j hj=>
  h.axa hd hp hS hD hm hh (mem_range.mp hj)
 rw[sum_add_distrib,←mul_sum,←mul_sum,←Nat.cast_sum,←Nat.cast_sum] at h₀
 exact(mul_le_mul_of_nonneg_left h.lower (Nat.cast_nonneg _)).trans
  (h₀.trans (add_le_add le_rfl (rWu ..)))
end aCO
end
end ce2.aeP
end
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:bhy}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bjX}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
theorem Trace.agH[CharP E 2130706433]
  (hjet:bj1 f ι (ν Polynomial.X) d j₀ T 2 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤438)(hprice:73690≤Trace.tJt s v₀)
  (hp:G.IsPrime)(hd:dim G=2)(htop:MvPolynomial.X 3∈G)
  (ht:Tangent ((f3u d R).differential d) G)
  (h₁:(f3u d R).Small B₀.S s)(h₂:(f3u d R).Small B₀.T v₀)
  (hreg:∀z∈T,(f3u d R).Regular d (j₀ z))
  (hR:R∈G)(hpR:Prime R)(hdeg:R.totalDegree≤229)
  (hRk:aeU k R)(hact:active R 2)(hneq:∀z∈T,eval (j₀ z) (pderiv 2 R)≠0)
  (hcheck:(f3u d R).bj4 d b ι (ν Polynomial.X) n r.x∉G):
  aeR (B₀.aeX E) G T j₀ (fun _=>1) 1 ((Trace.tJt s v₀)/(l:ℚ)):=by
 have ho:MvPolynomial.X 3∉Ideal.span {R}:=aae.aCv hpR (hact.silent Dp)
 have hg:affineDegree G≤229:=by
  refine(Trace.bpu hd hpR hR ho htop).trans ?_
  rw[totalDegree_X,Nat.cast_one,mul_one]
  exact_mod_cast (show R.totalDegree≤229 by omega)
 intro D hle hprime hdim
 let U₁:=agn D T j₀
 have hY:U₁⊆T:=ago
 have hj:=hjet.sub hY (le_refl 2)
 rw[←agp]
 by_contra hex
 have h:Trace B₀ D U₁ j₀ l s v₀ (Trace.tJt s v₀):=
  ⟨hprime,hdim,he,hj.inj,fun z hz=>(agr.mp hz).2,by simpa using hex⟩
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (agq hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hrd:pderiv 2 R∉D:=fun h'=>hneq y (hY hy)
  (by rw[←aeval_eq_eval];exact h.agI y hy _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 have hpd:pderiv 3 (MvPolynomial.X (R:=E) 3:MvPolynomial Coord E)∉G:=by
  rw[pderiv_X_self]
  exact hp.one_notMem
 have ad3:73340*s≤(Trace.tJt s v₀-73340)*120000:=by
  unfold Trace.tJt
  omega
 obtain⟨hc,hc'⟩:=h.tJx hj rfl hreg' h₁ h₂ hr (by omega) hr.tJu hs hv
  (by unfold Trace.tJt;decide) ad3 hl hp hd hg hle
  ht MvPolynomial.prime_X htop (by simp) (by simp) htop hpd hcheck
 refine h.tJw (by omega) hj (hle htop) (hle hR) hrd hreg' h₂ hc' hc
  ⟨R,hle hR,hact,fun z hz=>hneq _ (hY hz)⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck'
 have hju:=hgen _ (hle hR) hRk
 have hjv:=hgen _ (hle htop) (Plane.f3B k)
 have hjdim:=axv hpR hju ho hjv
 by_contra! hdim'
 have hj2:dim J=2:=by omega
 have hjg:J≤G:=by
  intro F hF
  obtain⟨n',q,hq₂,he⟩:=Trace.pIv (A:=1) (Z₀:=0) (by simp[active]) (by simp[active]) F
  have hshift (I:Ideal (MvPolynomial Coord E)) (hI:MvPolynomial.X 3∈I):q-F∈I:=by
   apply Ideal.Quotient.eq.mp
   simpa using he I (by simpa using hI)
  have hm:=Plane.bpj hjp hj2 hjv hpR hju hact (show q∈J from by
   simpa using J.add_mem (hshift J hjv) hF) hq₂
  have hqg:q∈G:=(Ideal.span_singleton_le_iff_mem _).mpr hR hm
  simpa using G.sub_mem hqg (hshift G htop)
 exact hcheck (hjg hcheck')
end aaa
end
end
end
