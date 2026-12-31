import ProximityPrize.SubmissionLower.SurfaceOrbit
import Mathlib.RingTheory.Polynomial.Resultant.Basic
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
-- Last-coordinate chart and elimination identity adapted from Atlas71.Last.
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Shadow
open MvPolynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n i:ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable{P:Ideal (MvPolynomial (Fin (n+1)) k)}{F:MvPolynomial (Fin (n+1)) k}
def roll(k:Type)[Field k](n:ℕ):
  MvPolynomial (Fin (n+1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k):=
 (renameEquiv k (finRotate (n+1))).trans (finSuccEquiv k n)
theorem roll_eq(f:A):roll k n f=finSuccEquiv k n (rename (finRotate (n+1)) f):=rfl
theorem shift_rotate(i:Fin n):finRotate (n+1) i.castSucc=i.succ:=finRotate_of_lt i.isLt
theorem roll_degree(f:A):(roll k n f).natDegree=degreeOf (Fin.last n) f:=by
 rw[roll_eq,natDegree_finSuccEquiv,←finRotate_last,degreeOf_rename_of_injective
  (finRotate (n+1)).injective]
theorem roll_rename(f:B):roll k n (rename Fin.castSucc f)=Polynomial.C f:=by
 let h:B →ₐ[k] Polynomial B:=(roll k n).toAlgHom.comp (rename Fin.castSucc)
 let h':B →ₐ[k] Polynomial B:=Polynomial.CAlgHom
 have he:h=h':=by
  ext i:1
  change roll k n (rename Fin.castSucc (MvPolynomial.X i))=Polynomial.C (MvPolynomial.X i)
  rw[roll_eq,rename_X,rename_X,shift_rotate,finSuccEquiv_X_succ]
 exact AlgHom.congr_fun he f
theorem roll_support{d:Fin n →₀ ℕ}
  (h:d∈((roll k n F).coeff i).support):
  ∃m∈F.support, ∀j:Fin n,d j=m j.castSucc:=by
 rw[roll_eq,mem_support_coeff_finSuccEquiv,support_rename_of_injective
  (finRotate (n+1)).injective] at h
 obtain⟨m,hm,he⟩:=mem_image.mp h
 refine⟨m,hm,fun j=> ?_⟩
 have hv:=Finsupp.mapDomain_apply_of_injective (finRotate (n+1)).injective m j.castSucc
 rw[he,shift_rotate,Finsupp.cons_succ] at hv
 exact hv
theorem eliminate(hf:F∈P)(hg:0<degreeOf (Fin.last n) F){G:A}(h:G∈P):
  (roll k n F).resultant (roll k n G) (roll k n F).natDegree (roll k n G).natDegree ∈
   P.comap (rename Fin.castSucc:B →ₐ[k] A):=by
 have hn:(roll k n F).natDegree≠0:=by rw[roll_degree];exact hg.ne'
 obtain⟨p,q,_,_,he⟩:=Polynomial.exists_mul_add_mul_eq_C_resultant (roll k n F) (roll k n G)
  le_rfl le_rfl (.inl hn)
 rw[←roll_rename] at he
 have he':=congrArg (roll k n).symm he
 rw[map_add,map_mul,map_mul,AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply,
  AlgEquiv.symm_apply_apply] at he'
 rw[Ideal.mem_comap,←he']
 exact P.add_mem (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_right _ _ h)
open Koala73.Geometry
theorem exact_elim(hf:Prime F)(hg:0<degreeOf (Fin.last n) F){G:A}
  (hh:G∉Ideal.span {F}):
  (roll k n F).resultant (roll k n G)≠0:=by
 let ρ:=algebraMap B (FractionRing B)
 have inj:Function.Injective ρ:=IsFractionRing.injective _ _
 have hr:Irreducible (roll k n F):=(MulEquiv.irreducible_iff (roll k n).toMulEquiv).mpr hf.irreducible
 have hm:=hr.isPrimitive (by rw[roll_degree];exact hg.ne')
 have h₁:Irreducible (Polynomial.map ρ (roll k n F)):=
  hm.irreducible_iff_irreducible_map_fraction_map.mp hr
 have h₂:IsCoprime (Polynomial.map ρ (roll k n F)) (Polynomial.map ρ (roll k n G)):=by
  apply h₁.coprime_iff_not_dvd.mpr
  intro h
  have hv:=hm.dvd_of_fraction_map_dvd_fraction_map h
  apply hh
  rw[Ideal.mem_span_singleton]
  simpa using map_dvd (roll k n).symm hv
 have he:=Polynomial.resultant_ne_zero _ _ h₂
 rw[Polynomial.natDegree_map_eq_of_injective inj,Polynomial.natDegree_map_eq_of_injective inj,
  Polynomial.resultant_map_map] at he
 exact fun h=>he (by rw[h,map_zero])

theorem price{a b:ℕ}{w:Fin n→ℕ}{p q:Polynomial B}
  (hp:∀i,WeightCap w a (p.coeff i))(hq:∀i,WeightCap w b (q.coeff i)):
  WeightCap w (p.natDegree*b+q.natDegree*a) (p.resultant q):=by
 let d:=p.natDegree
 let e:=q.natDegree
 let t:Fin (d+e)→ℕ:=Fin.addCases (fun _:Fin d=>b) (fun _:Fin e=>a)
 have hb:p.natDegree*b+q.natDegree*a= ∑j,t j:=by
  rw[Fin.sum_univ_add t]
  simp[t,d,e]
 rw[hb,Polynomial.resultant,Matrix.det_apply]
 apply WeightCap.sum
 intro σ _
 have hu:WeightCap w (∑j,t j) (∏j,p.sylvester q d e (σ j) j):=by
  apply WeightCap.prod (g:=t)
  intro j _
  induction j using Fin.addCases with
  | left l=>
   simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,t]
   split
   · exact hq _
   exact WeightCap.zero
  | right l=>
   simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,t]
   split
   · exact hp _
   exact WeightCap.zero
 rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh|hh
 · simpa[hh] using hu
 simpa[hh] using hu.neg

theorem roll_cap{a:ℕ}{w:Fin (n+1)→ℕ}(h:WeightCap w a F)(j:ℕ):
  WeightCap (fun m:Fin n=>w m.castSucc) a ((roll k n F).coeff j):=by
 intro d hd
 obtain⟨m,hm,he⟩:=roll_support hd
 refine le_trans ?_ (h m hm)
 rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,Fin.sum_univ_castSucc]
 simp only[he]
 exact Nat.le_add_right ..

theorem order_cap{a:ℕ}{w:Fin (n+1)→ℕ}(h:WeightCap w a F):
  (roll k n F).natDegree*w (Fin.last n)≤a:=by
 rw[roll_degree]
 by_cases ht:w (Fin.last n)=0
 · simp[ht]
 rw[←Nat.le_div_iff_mul_le (by omega)]
 apply degreeOf_le_iff.mpr
 intro m hm
 rw[Nat.le_div_iff_mul_le (by omega)]
 refine le_trans ?_ (h m hm)
 rw[Finsupp.weight_eq_sum,Fin.sum_univ_castSucc]
 exact Nat.le_add_left ..
end Aster71.Shadow
end
end
end
noncomputable section
namespace Aster71.Shadow
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedSectionVars false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E}{B:Box Coord}
 {d:Derivation ℤ E E}{s v b w l:ℕ}
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
theorem plane_eq{I:Ideal (MvPolynomial (Fin 3) E)}{H:MvPolynomial (Fin 3) E}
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
 have hx:=(natDegree_affineHilbertPolynomial_le_of_le hu).trans (cut_drop hi hn)
 change dim I≤dim (Ideal.span {H})-1 at hx
 omega

theorem remove{I:Ideal (MvPolynomial (Fin 3) E)}(hi:I.IsPrime)(hd:dim I=2)
  {H:MvPolynomial (Fin 3) E}(hn:H≠0):
  ∃L,L∣H∧L∉I∧ ∀J:Ideal (MvPolynomial (Fin 3) E),J.IsPrime→dim J=2 →
   H∈J→ L∉J→I=J:=by
 induction H using WellFounded.induction (measure totalDegree).wf with
 | h H ih=>
  by_cases hh:H∈I
  · obtain⟨f,hf,hp,g,rfl⟩:=prime_at hi hh hn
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
    · exact(plane_eq hd hp hf).symm.trans (plane_eq hd' hp h)
    exact he _ hj hd' h hLJ
  exact⟨H,dvd_refl _,hh,fun _ _ _ h h'=>(h' h).elim⟩

theorem charge{w:Coord→ℕ}{a b k:ℕ}(hQ:WeightCap w a Q)(hF:WeightCap w b F)
  (hne:(roll E 3 Q).resultant (roll E 3 F)≠0)
  {L:MvPolynomial (Fin 3) E}(hl:L∣(roll E 3 Q).resultant (roll E 3 F))
  (ht:(roll E 3 Q).natDegree*b+(roll E 3 F).natDegree*a≤k):
  WeightCap w k (Projection.lower E L):=by
 have hc:=price (roll_cap hQ) (roll_cap hF)
 let u:=fun i:Fin 3=>w i.castSucc
 have hu:weightedTotalDegree u ((roll E 3 Q).resultant (roll E 3 F))≤k:=
  Finset.sup_le_iff.mpr (hc.mono ht)
 have h₁:WeightCap u k L:=Finset.sup_le_iff.mp
  ((weightedTotalDegree_le_of_dvd u hl hne).trans hu)
 refine h₁.substitute (Projection.lower E).toRingHom ?_ ?_
 · intro c
   change WeightCap w 0 (rename Fin.castSucc (C (σ:=Fin 3) c))
   rw[rename_C];exact WeightCap.const _
 intro i
 change WeightCap w (w i.castSucc) (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
 rw[rename_X];exact WeightCap.var _

theorem separate[Infinite E][CharP E 2130706433]
  (hp:P.IsPrime)(hd:dim P=2)(hm:R∈P)(hr:pderiv 3 R∉P)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (he:Speeds B l s v)(hs:96≤ s)(hmax:s≤420)(hv:96≤v)
  (hq:Prime Q)(ha:3∈Q.vars)(hl:Law Q 3 b w)
  (hb:2*(b-1)≤ s)(hb':b≤210)(hw:w≤90)(hws:33*v≤20*s+19)(hwv:2*(w-3)+1≤v)
  (hF:F∉Ideal.span {Q})(hF':F.totalDegree≤7652)(hfw:WeightCap Fin.val 3284 F)
  (hqp:Q∈P)(hfp:F∈P):
  ∃L∉P,Tariff B s v L 1380 ∧
   (∃g∈P,active g 2∧ ∀x,eval x L≠0→eval x (pderiv 2 g)≠0) ∧
   ∀J:Ideal (MvPolynomial Coord E),
   J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
   Tangent ((scalarMotion d R).differential d) J →
   Q∈J→F∈J→ L∉J→J≤P:=by
 have hu:0<Q.degreeOf (Fin.last 3):=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
 have hn:=exact_elim hq hu hF
 have pd:=Projection.base_dim hp hd hm hr
 have pp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨L,hL,hL',hsep⟩:=remove pp pd hn
 have hq':WeightCap Fin.val w Q:=hl.index
 have h₁:=order_cap hq'
 have h₂:=order_cap hfw
 change (roll E 3 Q).natDegree*3≤w at h₁
 change (roll E 3 F).natDegree*3≤3284 at h₂
 have hfull:Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 1380:=by
  refine⟨?_,?_⟩
  · rw[he.first]
    apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
    have:=Nat.mul_le_mul_right b (show(roll E 3 F).natDegree≤1094 by omega)
    omega
  · rw[he.second]
    apply charge hq' hfw hn (dvd_refl _)
    have:=Nat.mul_le_mul_right w (show(roll E 3 F).natDegree≤1094 by omega)
    omega
 have hm':(roll E 3 Q).resultant (roll E 3 F)∈Projection.base P:=eliminate hqp hu hfp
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
 have hd':=total_of_cap H
 have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤1380*v:=
  Finset.sup_le_iff.mpr K
 rw[totalDegree_mul_of_isDomain hne' hne] at hd'
 rw[weightedTotalDegree_mul _ _ _ hne' hne] at hw'
 obtain⟨g,hg,hU,hV,hj,hk⟩:=Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
  (by omega)
 refine⟨Projection.lower E L*pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
 · rw[he.first]
   exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
 · rw[he.second]
   exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
 · intro x hx
   rw[map_mul] at hx
   exact right_ne_zero_of_mul hx
 intro J hj hjd hjr hjr' hjt hjq hjf hjl
 have pj:(Projection.base J).IsPrime:=Ideal.comap_isPrime _ _
 have heq':=hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
  (fun h=>hjl (Ideal.mul_mem_right _ _ h))
 exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Aster71.Shadow
end
section
-- SweepShadow
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Shadow
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E}{B:Box Coord}
 {d:Derivation ℤ E E}{s v b w l:ℕ}

def tariffLimit(cut:Bool):=if cut then 40 else 1510

theorem split_wide[Infinite E][CharP E 2130706433]
    (hp: P.IsPrime)(hd: dim P= 2)(hm: R∈ P)(hr: pderiv 3 R ∉ P)
    (ht: Tangent ((scalarMotion d R).differential d) P)
    (he: Speeds B l s v)(hs: 25≤ s)(hmax: s≤ 456)(hv: 25≤ v)
    (hq: Prime Q)(ha: 3∈ Q.vars)(hl: Law Q 3 b w)
    (hb: 2*(b-1)≤ s)(hb': b≤ 229)(hw: w≤ 98)(hws: 33*v≤ 20*s+19)(hwv: 2*(w-3)+1≤ v)
    (hF: F ∉ Ideal.span {Q})(hF': F.totalDegree≤ 7652)(hfw: WeightCap Fin.val 3284 F)
    {cut: Bool}(hcut: cut→ 175≤ v∧ 400≤ s∧ F.totalDegree≤ 253∧ WeightCap Fin.val 110 F)
    (hqp: Q∈ P)(hfp: F∈ P):
    ∃L ∉ P, Tariff B s v L (tariffLimit cut) ∧
      (∃g∈ P, active g 2∧ ∀x, eval x L≠ 0→ eval x (pderiv 2 g)≠ 0) ∧
      ∀J: Ideal (MvPolynomial Coord E),
      J.IsPrime→ dim J= 2→ R∈ J→ pderiv 3 R ∉ J →
      Tangent ((scalarMotion d R).differential d) J →
      Q∈ J→ F∈ J→ L ∉ J→ J≤ P:= by
  have hu: 0 < Q.degreeOf (Fin.last 3):= Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
  have hn:= exact_elim hq hu hF
  have pd:= Projection.base_dim hp hd hm hr
  have pp: (Projection.base P).IsPrime:= Ideal.comap_isPrime _ _
  obtain⟨L,hL,hL',hsep⟩:= remove pp pd hn
  have hq': WeightCap Fin.val w Q:= hl.index
  have h₁:= order_cap hq'
  have h₂:= order_cap hfw
  change (roll E 3 Q).natDegree * 3≤ w at h₁
  change (roll E 3 F).natDegree * 3≤ 3284 at h₂
  have hfull: Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) (tariffLimit cut):= by
    unfold tariffLimit
    split
    · rename_i hz
      obtain⟨hv₁,hs₁,hF₁,hF₂⟩:= hcut hz
      have hf₃:= order_cap hF₂
      change (roll E 3 F).natDegree * 3≤ 110 at hf₃
      refine⟨?_,?_⟩
      · rw[he.first]
        apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF₁) hn (dvd_refl _)
        have:= Nat.mul_le_mul_right b (show(roll E 3 F).natDegree≤ 36 by omega)
        omega
      rw[he.second]
      apply charge hq' hF₂ hn (dvd_refl _)
      have:= Nat.mul_le_mul_right w (show(roll E 3 F).natDegree≤ 36 by omega)
      omega
    refine⟨?_,?_⟩
    · rw[he.first]
      apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
      have:= Nat.mul_le_mul_right b (show(roll E 3 F).natDegree≤ 1094 by omega)

      by_cases hs₀: s < 45
      · have: (roll E 3 Q).natDegree≤ 5:= by omega
        omega
      omega
    · rw[he.second]
      apply charge hq' hfw hn (dvd_refl _)
      have:= Nat.mul_le_mul_right w (show(roll E 3 F).natDegree≤ 1094 by omega)
      omega
  have hm': (roll E 3 Q).resultant (roll E 3 F)∈ Projection.base P:= eliminate hqp hu hfp
  obtain⟨a,heq⟩:= hL
  rw[heq] at hm' hn
  rw[heq,map_mul] at hfull
  have ha': Projection.lower E a∈ P:= (pp.mem_or_mem hm').resolve_left hL'
  have hne: Projection.lower E a≠ 0:=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
      (right_ne_zero_of_mul hn)
  have hne': Projection.lower E L≠ 0:= fun h=>hL' (show Projection.lower E L∈ P by
    rw[h];exact Ideal.zero_mem _)
  have H:= hfull.first
  have K:= hfull.second
  rw[he.first] at H
  rw[he.second] at K
  have hd':= total_of_cap H
  have hw': weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤ (tariffLimit cut)*v:=
    Finset.sup_le_iff.mpr K
  rw[totalDegree_mul_of_isDomain hne' hne] at hd'
  rw[weightedTotalDegree_mul _ _ _ hne' hne] at hw'
  obtain⟨g,hg,hU,hV,hj,hk⟩:= Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
    (by have hm: tariffLimit cut≤ 1510:= by unfold tariffLimit;split<;>omega
        have:= Nat.mul_le_mul hm hmax
        omega)
  refine⟨Projection.lower E L * pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
  · rw[he.first]
    exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
  · rw[he.second]
    exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
  · intro x hx
    rw[map_mul] at hx
    exact right_ne_zero_of_mul hx
  intro J hj hjd hjr hjr' hjt hjq hjf hjl
  have pj: (Projection.base J).IsPrime:= Ideal.comap_isPrime _ _
  have heq':= hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
    (fun h=>hjl (Ideal.mul_mem_right _ _ h))
  exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Aster71.Shadow
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E}{B:Box Coord}
 {d:Derivation ℤ E E}{s v b w l:ℕ}

variable{A:Ideal (MvPolynomial Coord E)}{x:Coord→E}

theorem linear_below(j:Coord)(h:∀i,i≤2→i≠j→ offset x i∈A)
  (h₂:(thick x 1)^2≤A)(p:MvPolynomial (Fin 3) E):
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
   exact Ideal.mul_mem_mul (offset_mem _ _) (offset_mem _ _)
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

theorem regular_pair(hx:x∈zeroLocus E P)
  (hR:R∈P)(hr:eval x (pderiv 3 R)≠0)
  (hf:F∈P)(ha:active F 2)(hs:eval x (pderiv 2 F)≠0)
  (hp:P≤A)(h₂:(thick x 1)^2≤A)
  (ho:∀i:Fin 2,offset x i.castSucc.castSucc∈A):thick x 1≤A:=by
 have hv:eval x F=0:=by rw[←aeval_eq_eval];exact hx F hf
 have he (i:Coord) (hi:i≤2) (hn:i≠2):offset x i∈A:=ho ⟨i.val,by omega⟩
 apply regular_point hx hR hr hp h₂
 intro i
 by_cases hi:i.castSucc=2
 · rw[hi]
   have hl:=linear_below 2 he h₂ (Projection.sectionAt 0 F)
   rw[Projection.back ha,hv,map_zero,sub_zero] at hl
   have hh:=Ideal.sub_mem _ (hp hf) hl
   rw[sub_sub_cancel] at hh
   have hd:=Ideal.mul_mem_left _ (C ((eval x (pderiv 2 F))⁻¹)) hh
   rwa[←mul_assoc,←map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at hd
 exact he i.castSucc (by fin_cases i<;>decide) hi

def lowShift(x:Fin 4→E):MvPolynomial (Fin 2) E →ₐ[E] MvPolynomial (Fin 4) E:=
 aeval (fun i:Fin 2=>offset x i.castSucc.castSucc)
theorem lowShift_X(x:Fin 4→E)(i:Fin 2):
  lowShift x (MvPolynomial.X i)= offset x i.castSucc.castSucc:=by simp[lowShift]
theorem low_nonzero(_hp:P.IsPrime)(hd:dim P=1)(hx:x∈zeroLocus E P):
  ∃p:MvPolynomial (Fin 2) E,p≠0∧p.coeff 0=0∧lowShift x p∈P:=by
 have he:dim (P.comap (lowShift x))≤dim P:=
  natDegree_affineHilbertPolynomial_le_of_injective (Ideal.quotientMapₐ P (lowShift x) le_rfl)
   Ideal.quotientMap_injective
 have hn:¬ P.comap (lowShift x)≤ ⊥ := by
  intro h
  rw[bot_unique h,dim,natDegree_affineHilbertPolynomial_bot] at he
  simp[hd] at he
 have hb:∃p:MvPolynomial (Fin 2) E,p≠0∧lowShift x p∈P:=by
  by_contra! h
  apply hn
  intro p hm
  rw[Ideal.mem_bot]
  exact by_contra fun hn'=>h p hn' hm
 obtain⟨p,hp',hm⟩:=hb
 refine⟨p,hp',?_,hm⟩
 have hh:(aeval x).comp (lowShift x)=aeval (0:Fin 2→E):=by
  ext i
  simp[lowShift,offset]
 rw[←constantCoeff_eq,←eval_zero,←aeval_eq_eval,←hh]
 exact hx _ hm

theorem regular_curve[Infinite E](hp:P.IsPrime)(hd:dim P=1)
  (hx:x∈zeroLocus E P)(hH:R∈P)
  (hs:eval x (pderiv 3 R)≠0)
  (hf:F∈P)(ha:active F 2)(ht:eval x (pderiv 2 F)≠0):∃e,ReducedBy P x 1 e:=by
 obtain⟨p,hp',h0,hm⟩:=low_nonzero hp hd hx
 obtain⟨e,v,hv,hv',hl,hr⟩:=Aster71.initial_form hp' h0 1
 let D:=thick x 1
 let z:=offset x 1*C ((v 1)⁻¹)
 have hz:z∈D:=Ideal.mul_mem_right _ _ (offset_mem _ _)
 let w (i:Fin 2):=offset x i.castSucc.castSucc-z*C (v i)
 let L:=[w 0]
 let B:=cutList L
 have hw (i:Fin 2):w i∈B:=by
  fin_cases i
  · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  · have hh:w 1=0:=by
     change offset x 1-offset x 1*C ((v 1)⁻¹)*C (v 1)=0
     rw[mul_assoc,←map_mul,inv_mul_cancel₀ hv,map_one,mul_one,sub_self]
    change w 1∈B
    rw[hh];exact Ideal.zero_mem _
 have hd' (i:Fin 2):w i∈D:=Ideal.sub_mem _ (offset_mem _ _)
  (Ideal.mul_mem_right _ _ hz)
 refine⟨e,L,rfl,?_,?_⟩
 · simp only[L,cutList,sup_le_iff,Ideal.span_singleton_le_iff_mem]
   exact⟨hd' _,bot_le⟩
 refine Aster71.remove_direction hz ?_ (Aster71.direction_force (fun i=>by
  rw[lowShift_X];exact offset_mem _ _) hm hz (fun i=>by
  rw[lowShift_X];exact hw i) hv' hl hr)
 apply regular_pair hx hH hs hf ha ht (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right
 intro i
 have hu:offset x i.castSucc.castSucc∈B⊔Ideal.span {z}:=by
  exact Submodule.mem_sup.mpr ⟨_,hw i,_,
   Ideal.mul_mem_right (C (v i)) _ (Ideal.mem_span_singleton_self _),sub_add_cancel _ _⟩
 exact Ideal.mem_sup_left ((sup_le_sup (le_sup_right:B≤P⊔B) le_rfl) hu)
end Aster71.Trace
end

set_option linter.all false
set_option Elab.async false
/- AsterScalarRank71 -/
section SurfaceRankProof
/-! The scalar coefficient bound at arbitrary dimension, assuming the
physical equations, plus the singular determinant, cut out a component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:Rate}{W:Coord→ℕ}{l:ℕ}

variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}

variable[Algebra k F][Infinite E]

def Trace.Cut(k:Type)[Field k][Algebra (Polynomial k) E]
  (D:Ideal (MvPolynomial Coord E))(U:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E))
  (R:MvPolynomial Coord E)(m:ℕ):Prop:=
 ∀G:Ideal (MvPolynomial Coord E),G.IsPrime→G≤D →
  (∀S∈D,ShortEq k S→ S∈G)→R∈G→Tangent U G→dim G≤ m+1

theorem Reconstruction.orbit_rank
  (g:Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(scalarMotion d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:R∈RingHom.ker φ)(hR':ShortEq k R)
  (hcut:Trace.Cut k (RingHom.ker φ) ((scalarMotion d R).differential d)
   ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ:=newPoint E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.old hd hc hι hf hp hr.bounds.2.2.1
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,ShortEq k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 3 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (scalarMotion d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change newPoint E H _ _ (MvPolynomial.X 0)=_
  rw[newPoint_var]
  change newJet H g.num g.den 0=_
  rw[newJet,rawJet,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.continued h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 apply hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
 intro p hp'
 rw[RingHom.mem_ker] at hp' ⊢
 rw[hor.coeff,hp',map_zero,mul_zero]

end Aster71
end
end SurfaceRankProof
end
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem Trace.closed(h:Trace B₀ D T j₀ l s v₀ 79284)
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D)(hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hsp:(scalarMotion d R).Small B₀.T v₀)
  (htan:Tangent ((scalarMotion d R).differential d) D)
  (hsing:(scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hl':=h.speeds.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D h.prime
 have hD:φ (scalarMotion d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD (by rw[scalar_rate,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠baseMap φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.sites z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.excess (load_unit h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤79284 from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.fresh hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase hjet rfl hreg hs h.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 1 (4*L):=by
  refine g.orbit_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) hv hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq (by decide) he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.excess
 refine cap_mono hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.chart E) (RingHom.ker φ) 1:=by
  apply Box.grow_coeff hw' _ _ h.dim_eq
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

end Aster71
end
