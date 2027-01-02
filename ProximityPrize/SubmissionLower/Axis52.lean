import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.PeakRule7114
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 26000000
set_option maxRecDepth 36000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
noncomputable section
namespace a6D.adI.a6G
open Finset Module
open scoped Classical
def support(B W S v:ℕ):Set (Fin 4 →₀ ℕ):=
 { e | e 0+e 1≤B∧e 3<S∧e 2<v∧W+e 1≤e 0+2*e 2 }
def space(K:Type*)[Field K](B W S v:ℕ):Submodule K (MvPolynomial (Fin 4) K):=
 MvPolynomial.restrictSupport K (support B W S v)
def fac(x:ℕ):=(1+x/2)*(1+x-x/2)
def total(B W S v:ℕ):=S * ∑j∈range v,fac (B-W+2*j)
variable{B W S v:ℕ}
instance a7D (K:Type*) [Field K] (B W S v:ℕ):
  Module.Finite K (space K B W S v):=by
 let idx:support B W S v→Fin (B+1)×Fin (B+1)×Fin v×Fin S:=fun e=>
  ⟨⟨e.val 0,by have:=e.property.1;omega⟩,
   ⟨e.val 1,by have:=e.property.1;omega⟩,
   ⟨_,e.property.2.2.1⟩,⟨_,e.property.2.1⟩⟩
 have hi:Function.Injective idx:=by
  intro a b h
  simp only[idx,Prod.mk.injEq,Fin.mk.injEq] at h
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2
 letI:=Fintype.ofInjective idx hi
 exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport K (support B W S v))
private abbrev Slice(x:ℕ):=Σ u:Fin (x/2+1),Fin (x+1-2*u.val)
private abbrev a6E(B W S v:ℕ):=
 Fin S×Σ j:Fin v,Slice (B-W+2*j.val)
private def encode(hle:W≤B)(hv:2*(v-1)≤W):
  support B W S v ≃ a6E B W S v where
 toFun e:=by
  have h₀:=e.property.1
  have h₃:=e.property.2.1
  have h₂:=e.property.2.2.1
  have h₁:=e.property.2.2.2
  exact⟨⟨_,h₃⟩,⟨_,h₂⟩,⟨e.val 1,by dsimp;omega⟩,
   ⟨e.val 0-(W+e.val 1-2*e.val 2),by dsimp;omega⟩⟩
 invFun p:=by
  let s:=p.1.val
  let j:=p.2.1.val
  let u:=p.2.2.1.val
  let r:=p.2.2.2.val
  refine⟨Finsupp.equivFunOnFinite.symm ![r+(W+u-2*j),u,j,s],?_⟩
  change r+(W+u-2*j)+u≤B∧s<S∧j<v∧W+u≤r+(W+u-2*j)+2*j
  have hr:r<B-W+2*j+1-2*u:=p.2.2.2.isLt
  have hj:j<v:=p.2.1.isLt
  exact⟨by omega,p.1.isLt,hj,by omega⟩
 left_inv e:=by
  apply Subtype.ext
  ext i
  fin_cases i
  · change e.val 0-(W+e.val 1-2*e.val 2)+(W+e.val 1-2*e.val 2)=e.val 0
    have:=e.property.2.2.2
    omega
  all_goals rfl
 right_inv p:=by
  rcases p with ⟨⟨s,hs⟩,⟨j,hj⟩,⟨u,hu⟩,⟨r,hr⟩⟩
  apply Prod.ext
  · rfl
  apply Sigma.ext
  · rfl
  apply heq_of_eq
  apply Sigma.ext
  · rfl
  apply heq_of_eq
  apply Fin.ext
  exact Nat.add_sub_cancel _ _
private theorem a6Y(x:ℕ):Fintype.card (Slice x)=fac x:=by
 simp only[Slice,Fintype.card_sigma,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun i=>x+1-2*i)]
 let m:=x/2+1
 have haux:(∑i∈range m,(x+1-2*i))+(∑i∈range m,i)*2=m*(x+1):=by
  rw[Finset.sum_mul,←sum_add_distrib]
  calc
   _= ∑_i∈range m,(x+1):=by
    apply sum_congr rfl
    intro i hi
    have:i<x/2+1:=mem_range.mp hi
    omega
   _=_:=by rw[sum_const,card_range,smul_eq_mul]
 rw[sum_range_id_mul_two,show m-1=x/2 by unfold m;omega] at haux
 rw[fac,add_comm 1 (x/2),add_comm 1 x,Nat.mul_sub]
 exact Nat.eq_sub_of_add_eq haux
theorem a7q(K:Type*)[Field K]{B W S v:ℕ}(hle:W≤B)(hv:2*(v-1)≤W):
  finrank K (space K B W S v)=total B W S v:=by
 letI:=Fintype.ofEquiv _ (encode (S:=S) hle hv).symm
 rw[space,finrank_eq_card_basis (MvPolynomial.basisRestrictSupport K _),
  Fintype.card_congr (encode hle hv)]
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma,total]
 simp only[a6Y]
 rw[Fin.sum_univ_eq_sum_range (fun j=>fac (B-W+2*j))]
end a6D.adI.a6G
end
namespace a6I.a6H.a6L
open MvPolynomial
theorem a7t{P:Panel}{R:Frame}{y m:ℕ}
  (hv:degreeOf 1 P≤y)(hh:a9b^m∣R.shift P)
  {e:Exp}(he:e∈(R.move P).support):
  m+e 1≤e 0+2*e 2+y:=by
 rw[R.a8O] at hh
 exact(a8N (R.a8h P) ((R.a8k P).trans hv) hh he).2
theorem a7u{P:Panel}{R:Frame}{B w S W m v:ℕ}
  (hp:P∈aha B w S)(hh:a9b^m∣R.shift P)(hm:W+w≤ m)
  {e:Exp}(he:e∈(R.move P).support)(hv:e 2<v):
  e 0+e 1≤B∧e 3<S+B∧e 2<v∧W+e 1≤e 0+2*e 2:=by
 obtain⟨hb,_,hs⟩:=a8c.mp (R.a8l hp) e he
 have hw:degreeOf 1 P≤w:=degreeOf_le_iff.mpr fun d hd=>(a8c.mp hp d hd).2.1
 have hc:=a7t hw hh he
 exact⟨hb,hs,hv,by omega⟩
end a6I.a6H.a6L
namespace a6I
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6C (L)
open MvPolynomial
namespace a6H.a6L.a6F
theorem a8g{R:Frame}{P Q:Panel}{v:ℕ}{F:Polynomial L}{z:L}
  (hz:sample F z P=0)(hd:∃T:Panel,a9b^v∣R.move Q-R.move P*T):
  (Polynomial.X-Polynomial.C R.α)^v∣sample F z Q:=by
 obtain⟨T,hT⟩:=hd
 have h:=map_dvd (sample (Germ.delta R F z) z) hT
 have hx:sample (Germ.delta R F z) z a9b=Polynomial.X:=a7O ..
 rw[map_sub,map_mul,Germ.aCr,Germ.aCr,hz,map_zero,zero_mul,sub_zero,
  map_pow,hx] at h
 exact avX.a8E h
theorem a8i{R:Frame}{P:Panel}(hi:Irreducible P)
  (hs:0<degreeOf 1 P):¬ a9b∣R.move P:=by
 intro hx
 obtain⟨e,he,hz⟩:=a6S R hi hs
 have h:=a7r.mp (show a9b^1∣R.move P by rwa[pow_one]) e he
 omega
open Finset
open scoped Classical
private theorem a7g{ι:Type} [Fintype ι](Q:ι→ Prop)[DecidablePred Q]
  (hn:Fintype.card ι=262144)(hc:178276≤(univ.filter Q).card):
  10570532≤ ∑i,if Q i then 56 else 7:=by
 have h:(∑i,if Q i then 56 else 7) =
   (∑i,if Q i then 49 else 0) + ∑_:ι,7:=by
  rw[←sum_add_distrib]
  exact sum_congr rfl fun i _=>by by_cases hh:Q i<;>simp[hh]
 rw[h, ←sum_filter,sum_const,sum_const,card_univ,hn,smul_eq_mul,smul_eq_mul]
 exact Nat.add_le_add_right (Nat.mul_le_mul_right 49 hc) (262144*7)
theorem a7f{A:I→Frame}{f:Polynomial L}{z:L}
  (hs:target≤ score A f z):
  10570532≤ ∑i,if (A i).hit f z then 56 else 7:=
 a7g (fun i=>(A i).hit f z) IRSProfile.card_index
  ((show 178276≤target by decide).trans hs)
end a6H.a6L.a6F
end a6I
noncomputable section
namespace a6I
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6C (L)
open MvPolynomial Finset
open Module (finrank)
open scoped Pointwise Classical
open a6D.adI.a6G (space total a7q)
namespace a6H.a6L.a6F
variable{P Q:Panel}{D q B W S E v:ℕ}
def a8d(P:Panel)(v:ℕ):
  Panel →ₗ[L] (Panel ⧸ Ideal.span {P,a9b^v}):=
 (Ideal.Quotient.mkₐ L (Ideal.span {P,a9b^v})).toLinearMap
theorem mod_zero(h:a8d P v Q=0):
  ∃T:Panel,a9b^v∣Q-P*T:=by
 change Ideal.Quotient.mk (Ideal.span {P,a9b^v}) Q=0 at h
 obtain⟨a,b,hab⟩:=Ideal.mem_span_pair.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
 refine⟨a,b,?_⟩
 rw[←hab]
 ring
theorem a8f(T:Panel)(h:a9b^v∣Q-P*T):
  a8d P v Q=0:=by
 change Ideal.Quotient.mk (Ideal.span {P,a9b^v}) Q=0
 obtain⟨b,hb⟩:=h
 apply Ideal.Quotient.eq_zero_iff_mem.mpr
 apply Ideal.mem_span_pair.mpr
 exact⟨T,b,by rw[mul_comm b,←hb];ring⟩
def keep(v:ℕ)(Q:Panel):Panel:=
 ∑e∈Q.support with e 2<v,monomial e (Q.coeff e)
theorem a7b(v:ℕ)(Q:Panel)(e:Exp):
  (keep v Q).coeff e=if e 2<v then Q.coeff e else 0:=by
 rw[keep,MvPolynomial.coeff_sum]
 simp only[coeff_monomial,Finset.sum_ite_eq',Finset.mem_filter]
 by_cases he:e∈Q.support
 · simp only[he,true_and]
 · rw[MvPolynomial.mem_support_iff,not_not] at he
   simp[he]
theorem a7T{e:Exp}(h:e∈(keep v Q).support):
  e∈Q.support∧e 2<v:=by
 rw[MvPolynomial.mem_support_iff,a7b] at h
 split at h
 · exact⟨MvPolynomial.mem_support_iff.mpr h,by assumption⟩
 · contradiction
def a7R(v:ℕ):Panel →ₗ[L] Panel where
 toFun:=keep v
 map_add' a b:=by
  ext e
  simp only[a7b,MvPolynomial.coeff_add]
  split<;>simp
 map_smul' a b:=by
  ext e
  simp only[a7b,coeff_smul,RingHom.id_apply]
  split<;>simp
theorem a7S(v:ℕ)(Q:Panel):a9b^v∣Q-keep v Q:=by
 apply a7r.mpr
 intro e he
 by_contra! h
 apply MvPolynomial.mem_support_iff.mp he
 rw[MvPolynomial.coeff_sub,a7b,if_pos h,sub_self]
theorem a8Z(h:∀e∈Q.support,e 2<v →
  e 0+e 1≤B∧e 3<S∧e 2<v∧W+e 1≤e 0+2*e 2):
  a8d P v Q∈(space L B W S v).map (a8d P v):=by
 refine⟨keep v Q,?_,?_⟩
 · apply(mem_restrictSupport_iff L).mpr
   exact fun {e} he=>h e (a7T he).1 (a7T he).2
 · apply Eq.symm
   rw[←sub_eq_zero,←map_sub]
   exact a8f 0 (by simpa using a7S v Q)
theorem a8C(hu:a7P P≤D)(hz:degreeOf 3 P≤E)
  (hc:∀e∈P.support,q+e 1≤e 0+2*e 2+2)
  (hB:D+2+W≤B)
  (hy:Q∈space L (B-D) (W+2-q) (S-E) v):
  keep v (P*Q)∈space L B W S v:=by
 apply(mem_restrictSupport_iff L).mpr
 intro e he
 obtain⟨he',ht⟩:=a7T he
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ he')
 have ha₁:=(a7Q ha).trans hu
 have ha₂:=degreeOf_le_iff.mp hz a ha
 have ha₃:=hc a ha
 obtain⟨hb₁,hb₂,hb₃,hb₄⟩:=(mem_restrictSupport_iff L).mp hy hb
 refine⟨?_,?_,ht,?_⟩<;>simp only[Finsupp.add_apply]<;>omega
theorem a7U(hp:¬a9b∣P)
  {Q R:Panel}(hQ:Q∈space L B W S v)(hR:R∈space L B W S v)
  (h:keep v (P*Q)=keep v (P*R)):Q=R:=by
 have hd:a9b^v∣P*(Q-R):=by
  have ha:=a7S v (P*Q)
  rw[h] at ha
  have hb:=dvd_sub ha (a7S v (P*R))
  rwa[sub_sub_sub_cancel_right,←mul_sub] at hb
 have hqr:a9b^v∣Q-R:=(prime_X (i:=(2:Fin 4))).pow_dvd_of_dvd_mul_left v hp hd
 have hmem:=(space L B W S v).sub_mem hQ hR
 apply sub_eq_zero.mp
 by_contra hn
 obtain⟨e,he⟩:=MvPolynomial.support_nonempty.mpr hn
 have hl:=((mem_restrictSupport_iff L).mp hmem he).2.2.1
 exact hl.not_ge (a7r.mp hqr e he)
theorem a8e(hu:a7P P≤D)(hz:degreeOf 3 P≤E)(hp:¬a9b∣P)
  (hc:∀e∈P.support,q+e 1≤e 0+2*e 2+2)
  (hq:q≤7)(hB:D+2+W≤B)(hw:2*(v-1)+5≤W):
  finrank L ((space L B W S v).map (a8d P v)) +
   total (B-D) (W+2-q) (S-E) v≤total B W S v:=by
 let A:=space L B W S v
 let shortSpace:=space L (B-D) (W+2-q) (S-E) v
 let f:=(a8d P v).domRestrict A
 let g:shortSpace →ₗ[L] A:=
  ((a7R v).comp ((LinearMap.mulLeft L P).comp shortSpace.subtype)).codRestrict A
   (fun z=>a8C hu hz hc hB z.property)
 have hker (z:shortSpace):g z∈LinearMap.ker f:=by
  change a8d P v (keep v (P*z.val))=0
  apply a8f z.val
  simpa using (dvd_neg.mpr (a7S v (P*z.val)))
 let u:=g.codRestrict (LinearMap.ker f) hker
 have hinj:Function.Injective u:=by
  intro z t h
  exact Subtype.ext (a7U hp z.property t.property (congrArg (fun x=>x.val.val) h))
 have hs:finrank L shortSpace≤finrank L (LinearMap.ker f):=LinearMap.finrank_le_finrank_of_injective hinj
 have hh:=f.finrank_range_add_finrank_ker
 dsimp only[f,A] at hh
 rw[LinearMap.range_domRestrict,a7q L (by omega) (by omega)] at hh
 dsimp only[shortSpace] at hs
 rw[a7q L (by omega) (by omega)] at hs
 exact(Nat.add_le_add_left hs _).trans_eq hh
end a6H.a6L.a6F
end
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial Module
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
open a6D.adI.a6G (space total)
namespace a6H.a6L.a6F
section
theorem a7v{B w S h:ℕ}{P:Panel}{M N ExtraCodomain:Type}
  [AddCommGroup M][Module L M][Module.Finite L M]
  [AddCommGroup N][Module L N][Module.Finite L N]
  [AddCommGroup ExtraCodomain][Module L ExtraCodomain][Module.Finite L ExtraCodomain]
  (T:(box B w S h)×M →ₗ[L] N)(U:T.ker →ₗ[L] ExtraCodomain)(hn:P≠0)
  (htest:∀f:M,T (0,f)=0→f=0)
  (hc:(S-degreeOf 3 P)*aAM (B-a7P P) (w-degreeOf 1 P) (h-ht P) +
   finrank L N+finrank L ExtraCodomain<S*aAM B w h+finrank L M):
  ∃x:T.ker,U x=0∧ ¬P∣x.val.1.val:=by
 obtain⟨V,hV⟩:=LinearMap.exists_extend U
 have htest' (f:M) (hf:(T.prod V) (0,f)=0):f=0:=
  htest f (congrArg Prod.fst hf)
 obtain⟨Q,f,he,hh⟩:=escape (B:=B) (w:=w) (S:=S) (h:=h) (M:=M)
  (N:=N×ExtraCodomain) (T.prod V) hn htest' (by rw[finrank_prod, ←add_assoc];exact hc)
 have hz:T (Q,f)=0:=congrArg Prod.fst he
 refine⟨⟨(Q,f),hz⟩,?_,hh⟩
 rw[←hV]
 exact congrArg Prod.snd he
def a6V:azl:=⟨5,2,80,16,fun _=>56⟩
theorem a6W:a6V.regular:=⟨by decide,by decide⟩
variable{P Q:Panel}{A:I→Frame}{q:I→ℕ}{S h E:ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}
abbrev fiber(P:Panel) (S:ℕ):=
 (space L 80 40 (S+80) 7).map (a8d P 7)
abbrev Second(A:I→Frame) (P:Panel) (S:ℕ):=
 (i:I)→fiber ((A i).move P) S
instance a7A (P:Panel) (S:ℕ):Module.Finite L (fiber P S):=
 Module.Finite.map _ _
instance a8H (A:I→Frame) (P:Panel) (S:ℕ):Module.Finite L (Second A P S):=by
 unfold Second
 infer_instance
abbrev a7E(hu:a7P P=5) (hv:degreeOf 1 P=2) (A:I→Frame)
  (q:I→ℕ)(S h:ℕ):=
 azl.a7L (P:=P) a6W hu.le hv.le A q S h
theorem enter(hu:a7P P=5)(hv:degreeOf 1 P=2)
  (x:(a7E hu hv A q S h).ker)(i:I):
  a8d ((A i).move P) 7 ((A i).move (a6V.aQI P A q S h i x.val)) ∈
   fiber ((A i).move P) S:=by
 have hz:=azl.a7K (hp:=a6W) (hu:=hu.le) (hv:=hv.le)
  (x:=x.val) (A:=A) (q:=q) (S:=S) (h:=h) (P:=P) x.property i
 rw[azl.a7J,trim_zero] at hz
 have hr:a6V.aQI P A q S h i x.val∈aha a6V.B a6V.w S:=
  Submodule.sub_mem _ (a6X x.val.1.property)
   ((A i).a8n hu.le hv.le a6W.1 a6W.2 (x.val.2 i))
 exact a8Z fun _ he hv'=>a7u hr hz (by change 40+16≤56;decide) he hv'
def second(hu:a7P P=5)(hv:degreeOf 1 P=2)(A:I→Frame)
  (q:I→ℕ)(S h:ℕ):
  (a7E hu hv A q S h).ker →ₗ[L] Second A P S:=
 LinearMap.pi fun i=>
  (((a8d ((A i).move P) 7).comp
    ((A i).move.toLinearMap.comp (a6V.aQI P A q S h i))).domRestrict
    (a7E hu hv A q S h).ker).codRestrict (fiber ((A i).move P) S) (fun x=>enter hu hv x i)
theorem a8X{p:azl}(hu:a7P P=p.d)(hv:degreeOf 1 P=p.y)
  (Zdim:ℕ)
  (hc:(S-degreeOf 3 P)*aAM (p.B-p.d) (p.w-p.y) (h-ht P)+(S+p.B)*p.a7H +
   Zdim<S*aAM p.B p.w h+(S-degreeOf 3 P-p.B)*p.a8R q):
  (S-degreeOf 3 P)*aAM (p.B-a7P P) (p.w-degreeOf 1 P) (h-ht P) +
   finrank L (p.Report S)+Zdim<S*aAM p.B p.w h+finrank L (p.Extra P q S):=by
 rw[hu,hv,p.a7z]
 exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (p.a8F S) _) _) hc
theorem a8W(hn:P≠0)(hu:a7P P=5)(hv:degreeOf 1 P=2)
  (hh:Exact A P q)
  (hc:(S-degreeOf 3 P)*aAM 75 14 (h-ht P)+(S+80)*a6V.a7H +
   finrank L (Second A P S) <
    S*aAM 80 16 h+(S-degreeOf 3 P-80)*a6V.a8R q):
  ∃x:(a7E hu hv A q S h).ker,second hu hv A q S h x=0∧ ¬P∣x.val.1.val:=by
 apply a7v (P:=P) (B:=a6V.B) (w:=a6V.w) (S:=S) (h:=h)
  (M:=a6V.Extra P q S) (N:=a6V.Report S) (ExtraCodomain:=Second A P S)
  (a7E hu hv A q S h) (second hu hv A q S h) hn
 · exact azl.a7I hh (hp:=a6W) (P:=P) (hu:=hu.le) (hv:=hv.le)
 · exact a8X (p:=a6V) (P:=P) (q:=q) (S:=S) (h:=h) hu hv
    (finrank L (Second A P S)) hc
theorem a8J(hu:a7P P=5)(hv:degreeOf 1 P=2)
  (x:(a7E hu hv A q S h).ker)(i:I):
  (second hu hv A q S h x i).val =
   a8d ((A i).move P) 7 ((A i).move (a6V.aQI P A q S h i x.val)):=rfl
theorem a8V(hn:P≠0)(hu:a7P P=5)(hv:degreeOf 1 P=2)
  (hh:Exact A P q)
  (hc:(S-degreeOf 3 P)*aAM 75 14 (h-ht P)+(S+80)*a6V.a7H +
   finrank L (Second A P S) <
    S*aAM 80 16 h+(S-degreeOf 3 P-80)*a6V.a8R q):
  ∃Q∈box 80 16 S h, ¬P∣Q ∧
   ∀i, ∃M:Panel,a9b^56∣(A i).shift (Q-P*M) ∧
    ∃T:Panel,a9b^7∣(A i).move (Q-P*M)-(A i).move P*T:=by
 obtain⟨x,hx,hnd⟩:=a8W (S:=S) (h:=h) hn hu hv hh hc
 refine⟨x.val.1.val,x.val.1.property,hnd,fun i=> ?_⟩
 have hz:=azl.a7K (hp:=a6W) (hu:=hu.le) (hv:=hv.le)
  (x:=x.val) (A:=A) (q:=q) (S:=S) (h:=h) (P:=P) x.property i
 rw[azl.a7J,trim_zero] at hz
 refine⟨(A i).a8m P 5 2 80 16 S 56 (q i) (x.val.2 i),hz,?_⟩
 have hy:=a8J (q:=q) (h:=h) (S:=S) hu hv x i
 rw[hx] at hy
 exact mod_zero hy.symm
end
section
variable{P Q:Panel}{A:I→Frame}{q:I→ℕ}{S h E:ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}
/-- Per-frame price, including both the exact hit constraints and seven
additional coefficients at a nonhit after reducing modulo the moved equation. -/
theorem a6P{j e R:ℕ}(hj:j≤7)(he:e≤E)(hE:2000000≤E)
  (hr:R+total 75 (42-j) (480*E+80-E) 7≤total 80 40 (480*E+80) 7):
  (480*E+80)*area 80 16 56+R ≤
   (1590616+241769*j)*E+(480*E-e-80)*area 75 14 (56-j):=by
 have h1:area 80 16 56=21012:=by decide+kernel
 have h2:total 80 40 (480*E+80) 7=(480*E+80)*4060:=by
  unfold total
  rfl
 rw[h1]
 rw[h2] at hr
 interval_cases j
 · have ha:area 75 14 (56-0)=19075:=by decide+kernel
   have hb:total 75 (42-0) (480*E+80-E) 7=(480*E+80-E)*2968:=by
    unfold total
    rfl
   rw[ha]
   rw[hb] at hr
   omega
 · have ha:area 75 14 (56-1)=18340:=by decide+kernel
   have hb:total 75 (42-1) (480*E+80-E) 7=(480*E+80-E)*3115:=by
    unfold total
    rfl
   rw[ha]
   rw[hb] at hr
   omega
 · have ha:area 75 14 (56-2)=17620:=by decide+kernel
   have hb:total 75 (42-2) (480*E+80-E) 7=(480*E+80-E)*3262:=by
    unfold total
    rfl
   rw[ha]
   rw[hb] at hr
   omega
 · have ha:area 75 14 (56-3)=16915:=by decide+kernel
   have hb:total 75 (42-3) (480*E+80-E) 7=(480*E+80-E)*3416:=by
    unfold total
    rfl
   rw[ha]
   rw[hb] at hr
   omega
 · have ha:area 75 14 (56-4)=16225:=by decide+kernel
   have hb:total 75 (42-4) (480*E+80-E) 7=(480*E+80-E)*3570:=by
    unfold total
    rfl
   rw[ha]
   rw[hb] at hr
   omega
 · have ha:area 75 14 (56-5)=15550:=by decide+kernel
   have hb:total 75 (42-5) (480*E+80-E) 7=(480*E+80-E)*3731:=by
    unfold total
    rfl
   rw[ha]
   rw[hb] at hr
   omega
 · have ha:area 75 14 (56-6)=14890:=by decide+kernel
   have hb:total 75 (42-6) (480*E+80-E) 7=(480*E+80-E)*3892:=by
    unfold total
    rfl
   rw[ha]
   rw[hb] at hr
   omega
 · have ha:area 75 14 (56-7)=14245:=by decide+kernel
   have hb:total 75 (42-7) (480*E+80-E) 7=(480*E+80-E)*4060:=by
    unfold total
    rfl
   rw[ha]
   rw[hb] at hr
   omega
theorem a8U{x:ℕ}(hx:x≤524288):
  480*aAM 75 14 (10570532-(5*d₀+x)) +
   (262144*1590616+241769*(3*262144+2*x))<480*aAM 80 16 10570532:=by
 have h:483538*x+480*aAM 75 14 (10570532-(5*d₀+x)) +
   (262144*1590616+241769*(3*262144))≤480*aAM 80 16 10570532-1:=by
  apply a8a 75 14 10570532 (5*d₀) (Nat.zero_le _) hx
  · decide+kernel
  · decide+kernel
 omega
theorem a7d{a:ℕ}(hu:a7P P=5)(ha:a+2≤5)(hq:∀i,q i≤7)
  (hk: ∑i,cost a 2 (q i)≤ht P-d₀*(a+2)):
  ∃x≤524288,5*d₀+x≤ht P∧ ∑i,q i≤3*262144+2*x:=by
 have hx:=a7M P
 rw[hu] at hx
 have hi:Fintype.card I=agI:=by rw[IRSProfile.card_index]
 have hq': ∑i,q i≤ ∑i,(a+2*cost a 2 (q i)):=
  sum_le_sum fun i _=>by unfold cost;omega
 rw[sum_add_distrib,a8S hi,←mul_sum] at hq'
 have hq7: ∑i,q i≤ ∑_:I,7:=sum_le_sum fun i _=>hq i
 rw[a8S hi] at hq7
 unfold agI d₀ at *
 exact⟨min (ht P-5*131071) 524288,by omega,by omega,by omega⟩
theorem a8I(hi:Irreducible P)(hu:a7P P=5)(hv:degreeOf 1 P=2)
  (he:degreeOf 3 P+5≤E)(hE:2000000≤E)
  (hh:Exact A P q)(hq:∀i,q i≤7):
  (480*E+80)*a6V.a7H+finrank L (Second A P (480*E)) ≤
   (262144*1590616+241769*(∑i,q i))*E+(480*E-degreeOf 3 P-80)*a6V.a8R q:=by
 have hlocal (i:I):
   (480*E+80)*area 80 16 56+finrank L (fiber ((A i).move P) (480*E)) ≤
    (1590616+241769*q i)*E+(480*E-degreeOf 3 P-80)*area 75 14 (56-q i):=by
  apply a6P (hq i) (by omega) hE
  have hu':=((A i).a8h P).trans hu.le
  have hz:degreeOf 3 ((A i).move P)≤E:=
   ((A i).a8j P).trans (by omega)
  exact a8e (S:=480*E+80) (B:=80) (W:=40) (v:=7)
   hu' hz (a8i hi (by omega)) (fun _ hi'=>a7t hv.le (hh.acv i) hi')
   (hq i) Dp Dp
 let _:∀i:I,Module.Free L (fiber ((A i).move P) (480*E)):=
  fun _=>by infer_instance
 have hr:=sum_le_sum (s:=univ) (fun i _=>hlocal i)
 have hcard:Fintype.card I=agI:=by rw[IRSProfile.card_index]
 rw[sum_add_distrib,←mul_sum,sum_add_distrib,←sum_mul,sum_add_distrib,
  a8S hcard 1590616,←mul_sum,←mul_sum] at hr
 unfold Second
 rw[finrank_pi_fintype]
 exact hr
theorem ready(hg:a6B A f Γ)(hi:Irreducible P)(hu:a7P P=5)
  (hv:degreeOf 1 P=2)(he:degreeOf 3 P+5≤E)(hE:2000000≤E)
  (hz:a6K f Γ P)(hs:10*E+30<Γ.card):
  ∃Q∈box 80 16 (480*E) 10570532, ¬P∣Q ∧
   ∀i, ∃M:Panel,a9b^56∣(A i).shift (Q-P*M) ∧
    ∃T:Panel,a9b^7∣(A i).move (Q-P*M)-(A i).move P*T:=by
 obtain⟨q,hq,hh⟩:=a7w A hi hu.le (by omega)
 rw[hv] at hq
 obtain⟨a,ha,hk⟩:=a8T hg hh hi.ne_zero hv (Nat.le_of_add_right_le he) hs
 rw[hu] at ha
 obtain⟨x,hx,hd,hc⟩:=a7d hu ha hq hk
 have ad3:=a8I hi hu hv he hE hh hq
 have htrade:480*aAM 75 14 (10570532-ht P)+(262144*1590616+241769*∑i,q i) <
   480*aAM 80 16 10570532:=
  lt_of_le_of_lt (Nat.add_le_add
   (Nat.mul_le_mul_left 480 (a7V (Nat.sub_le_sub_left hd 10570532)))
   (Nat.add_le_add_left (Nat.mul_le_mul_left 241769 hc) _)) (a8U hx)
 have hs':=Nat.mul_lt_mul_of_pos_right htrade (show 0<E by omega)
 rw[add_mul,mul_right_comm 480,mul_right_comm 480 (aAM 80 16 10570532)] at hs'
 have hmain:=Nat.mul_le_mul_right (aAM 75 14 (10570532-ht P))
  (Nat.sub_le (480*E) (degreeOf 3 P))
 exact a8V hi.ne_zero hu hv hh (by omega)
end
end a6H.a6L.a6F
end
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial Module
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H.a6L
variable{P:Panel}{A:I→Frame}{E:ℕ}{f:K→ Polynomial L}{Γ:Finset K}
theorem a8y(hg:a6B A f Γ)(hi:Irreducible P)(hu:a7P P=5)
  (hv:degreeOf 1 P=2)(he:degreeOf 3 P+5≤E)(hE:2000000≤E)
  (hz:a6K f Γ P):Γ.card≤1800000*E:=by
 by_cases hs:Γ.card≤10*E+30
 · omega
 obtain⟨Q,hQ,hnd,ht⟩:=a6F.ready hg hi hu hv he hE hz (not_le.mp hs)
 have hne:Q≠0:=fun hzero=>hnd (hzero ▸ dvd_zero _)
 obtain⟨h₀,h₁,hz',hH⟩:=aFA hQ hne
 have hv':degreeOf 1 Q≤16:=h₁
 have hu':a7P Q≤80:=h₀
 have heQ:degreeOf 3 Q≤480*E:=hz'.le
 have heP:degreeOf 3 P≤E:=by omega
 have hsol:a6K f Γ (Syl.mat P Q 16 2).det:=by
  intro z hz₀
  refine Syl.det_zero _ Dp hv.le hv' (hz z hz₀) ?_
  by_contra hn
  have hf:=a7o hg.injective (hg.degree z hz₀) hn
   (fun i=>if (A i).hit (f z) (label z) then 56 else 7) (by
    intro i
    obtain⟨M,hM,hT⟩:=ht i
    split
    · rename_i hit
      have hd:=(A i).a7c hit hM
      rw[map_sub,map_mul,hz z hz₀,zero_mul,sub_zero] at hd
      exact hd
    · have hd:=a6F.a8g (hz z hz₀) hT
      rw[map_sub,map_mul,hz z hz₀,zero_mul,sub_zero] at hd
      exact hd)
  exact hH.not_ge ((a6F.a7f (hg.akt z hz₀)).trans hf)
 have hb:=hg.values (Subset.refl _) (Syl.amA hi hv Dp hv' hnd)
  (Syl.a7m ..) (Syl.a7l hu hu' Dp) (Syl.a7n heP heQ)
  Dp Dp hsol
 omega
end a6H.a6L
end
end a6I
end
section
/- IrisLineReady -/
section
noncomputable section
namespace ahk.Line
open a6I Finset MvPolynomial
open scoped Classical
variable{H F J:Law}{i:Fin 4}{a b:a6N}{n:ℕ}
variable{T:Type} [Field T]{ρ:Law →+* T}{c d:T}
theorem a7y(hx:jetDegree H=5)(hy:degreeOf 1 H=2)
  (ht:jetDegree F≤9)(hu:degreeOf 1 F=9):¬ H∣F:=by
 have hn:F≠0:=by rintro rfl;simp at hu
 rintro ⟨Q,rfl⟩
 have hh:=left_ne_zero_of_mul hn
 have hq:=right_ne_zero_of_mul hn
 have he:jetDegree (H*Q)=jetDegree H+jetDegree Q:=
  weightedTotalDegree_mul _ H Q hh hq
 rw[degreeOf_mul_eq hh hq] at hu
 have hs:=a8P Q
 omega
/-- Multiplying the quadratic by the slope variable gives the cubic used by
the existing line test. Divisibility is excluded using the original law. -/
theorem a6Z(hi:H≠0)(hx:jetDegree H=5)(hy:degreeOf 1 H=2)
  (hh:degreeOf 2 H≤11000):
  ∃R:Law, ¬H∣R∧degreeOf 1 R≤20∧degreeOf 2 R≤1000000 ∧
   ∀{T:Type} [Field T] (ρ:Law →+* T),aTy H ρ→ρ R=0:=by
 let G:Law:=H*MvPolynomial.X 1
 have hg:G≠0:=mul_ne_zero hi (X_ne_zero _)
 have h₁:degreeOf 1 G=3:=by
  rw[show G=H*MvPolynomial.X 1 by rfl,degreeOf_mul_eq hi (X_ne_zero _),
   degreeOf_X_self,hy]
 have h₂:degreeOf 2 G≤11000:=by
  rw[show G=H*MvPolynomial.X 1 by rfl,degreeOf_mul_eq hi (X_ne_zero _),
   degreeOf_X_of_ne Dp,add_zero]
  exact hh
 obtain⟨a,b,hab,ha,hb⟩:=a9a hg h₁
 have hc:=a7p (a6T h₂ a b)
 rw[show Fintype.card Pair=9 by simp[Pair]] at hc
 have hd:=a6U h₂ ha hb hab
 refine⟨_,a7y hx hy hc.jet hd,hd.trans_le Dp,hc.tag.trans Dp,?_⟩
 intro T _ ρ h
 apply acv h₁ a b
 obtain⟨c,d,he,hc'⟩:=h
 refine⟨c,d,he,?_⟩
 intro u
 rw[show G=H*MvPolynomial.X 1 by rfl,map_mul,hc' u,zero_mul]
end ahk.Line
end
end
/- QuartzTinyObstruct -/
section
noncomputable section
namespace a6I
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
namespace a6L
variable{P Q:Panel}{A:I→Frame}{q:I→ℕ}{d y B w m u S E:ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}
variable{a b l r x z h k c e n lo hi:ℕ}
namespace Line
variable{H G:Law}{J:Switch}{n:ℕ}
variable{u v c b:a6A}
theorem a8q(hi:Irreducible H)
  (hx:jetDegree H=5)(hv:degreeOf 1 H=2)(ha:degreeOf 2 H≤11000)
  (hh:∀u,a8K u (c*u+b) H=0):False:=by
 obtain⟨R,hR,hvR,haR,hG⟩:=ahk.Line.a6Z hi.ne_zero hx hv ha
 obtain⟨D,hn,hd,he,hf⟩:=eliminated hi hv Dp ha hR hvR haR
 let ρ:=a8K (symbol 0) (c*symbol 0+b)
 exact a8M _ hn hd (he.trans_lt Dp) (hf ρ
  (hh (symbol 0)) (hG ρ (a6O hh)))
theorem a8p(hi:Irreducible H)
  (hx:jetDegree H=5)(hv:degreeOf 1 H=2)(ha:degreeOf 2 H≤11000)
  {b:a6N}(hb:b≠0)(he:embed P=MvPolynomial.C b*pack H)
  (hj:J.Base)(hn:P≠0)(hk:a7P P+degreeOf 1 P≤n):
  a7W (J.map2.lift n P):=by
 intro Q hq hu hv'
 let U:=J.rev.map2.lift (a7P Q+degreeOf 1 Q) Q
 have hd:=hj.a7Y hn hk
 obtain⟨W,hW⟩:=hq
 have hq':Q*W≠0:=hW ▸ hd
 have hm:=hj.a6R
 have hc:a7P (Q*W)+degreeOf 1 (Q*W)≤n:=by
  rw[←hW]
  exact(Nat.add_le_add (hm.jet _ _) (hm.slope _ _)).trans hk
 have h₁:U∣J.F^n*(J.B^n*P):=by
  rw[←recover hj hk,hW]
  exact product hj.a8G (left_ne_zero_of_mul hq') (right_ne_zero_of_mul hq') hc
 have h₂:degreeOf 1 U=1:=
  (a7x hj.a8G (left_ne_zero_of_mul hq') le_rfl).trans hv'
 obtain⟨c,t,hct⟩:=a8b ((hj.a8G.a6R.jet _ _).trans hu) h₂
 apply a8q (c:=c) (b:=t) hi hx hv ha
 intro u
 apply a8D hb he hj (n:=n)
 have hm:=map_dvd (a8A u (c*u+t)) h₁
 rwa[hct u,zero_dvd_iff] at hm
end Line
theorem a8z(hg:a6z A f Γ)(hn:P≠0)(hf:a6K f Γ P)
  (hv:degreeOf 1 P=2)(hu:a7P P≤5)(hl:Line.a7W P):
  Γ.card≤1800000*weight P+826400000000000:=by
 obtain⟨Q,⟨R,rfl⟩,hi,hQ⟩:=a7C (show 0<degreeOf 1 P by omega)
 have hR:=right_ne_zero_of_mul hn
 have hm:=a7h Q
 have hk:=a7h R
 rw[degreeOf_mul_eq hi.ne_zero hR] at hv
 rw[show a7P (Q*R)=a7P Q+a7P R from weightedTotalDegree_mul _ _ _ hi.ne_zero hR] at hu
 obtain⟨Δ,hΔ,Ω,hΩ,h₁,h₂,hΓ⟩:=a8Q hf
 rw[aia hi.ne_zero hR,mul_add]
 by_cases hz:degreeOf 1 Q=2
 · have hc:Δ.card≤1800000*weight Q:=by
    by_cases h5:a7P Q=5
    · exact a8y (hg.mono hΔ).aSW hi h5 hz (by unfold weight;omega) (by unfold weight;omega) h₁
    by_cases h:a7P Q=4
    · have h4:=a8x (E:=weight Q) (hg.mono hΔ).aSW hi h hz
       (by unfold weight;omega) (by unfold weight;omega) h₁
      omega
    exact avN (hg.mono hΔ) hi h₁ (by unfold Small;omega) Dp (by omega) (by omega)
   have hd:=scalar (hg.mono hΩ) hR h₂ (by omega) (by omega) (show 14356≤1800000 by decide)
   omega
 have hl₁:¬(a7P Q≤1∧degreeOf 1 Q=1):=fun he=>hl Q (dvd_mul_right ..) he.1 he.2
 have hl₂:¬(a7P R≤1∧degreeOf 1 R=1):=fun he=>hl R (dvd_mul_left ..) he.1 he.2
 have hc:=a8o (hg.mono hΔ) hi.ne_zero h₁ (by omega) (by omega)
 have hd:=a8o (hg.mono hΩ) hR h₂ (by omega) (by omega)
 split at hc<;>split at hd<;>omega
end a6L
end a6H
end a6I
end
noncomputable section
namespace a6I
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
namespace a6L
open avX
variable{P Q:Panel}{H:Law}{J:Switch}
variable{r:I→K}{g F f:a5j}{t Γ Δ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{E z d y n b e:ℕ}
theorem a7e(ht:Transfer J f g t)(hΓ:Γ⊆t)
  (hi:Irreducible H)(hx:jetDegree H=5)(hy:degreeOf 1 H=2)
  (ha:degreeOf 2 H≤11000)(hc:a6y g Γ H):
  ∃Q:Panel,Q≠0∧a6K (raw f) Γ Q∧degreeOf 1 Q=degreeOf 1 H ∧
   a7P Q≤jetDegree H∧degreeOf 3 Q≤a8L H+10∧Line.a7W Q:=by
 have hm:degreeOf 2 H<p:=ha.trans_lt Dp
 obtain⟨P,b,hb,h₀,h₁,h₂,h₃⟩:=a7a (pack H) (a8s H)
 have hp:P≠0:=by
  intro hz
  rw[hz,map_zero] at h₀
  exact mul_ne_zero (C_ne_zero.mpr hb) (a8w hm hi.ne_zero) h₀.symm
 have hv:=Line.a7Z hb h₀ hm hi.ne_zero h₂
 have hu:=h₁.trans (a8v H)
 have hjet:a7P P+degreeOf 1 P≤10:=by omega
 have hr:=ht.toBase.a8G
 let Q:=J.rev.map2.lift 10 P
 have he:degreeOf 3 Q≤degreeOf 3 P+10:=
  ht.toBase.a7N ht.a7i ht.a7j ht.a7k hjet
 refine⟨Q,hr.a7Y hp hjet,?_,(a7x hr hp hjet).trans hv,
  (hr.a6R.jet _ _).trans hu,
  he.trans (Nat.add_le_add_right (h₃.trans (a8t H)) _),
  Line.a8p hi hx hy ha hb h₀ hr hp hjet⟩
 intro z hz
 have hh:=ht.toBase.a7F (ht.fit z (hΓ hz))
 apply(hr.a7G hh).zero hjet
 apply RatFunc.algebraMap_injective L
 rw[raw,←a7s,map_zero,h₀,map_mul,afd,a8u]
 exact mul_eq_zero_of_right _ (hc z hz)
theorem a8B(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hi:Irreducible H)(hx:jetDegree H=5)(hy:degreeOf 1 H=2)
  (ha:degreeOf 2 H≤11000)(he:degreeOf 3 H≤b)
  (hc:a6y g Γ H):Γ.card≤1800000*(2130706433*b+4011010)+826400000000000:=by
 obtain⟨f,ho⟩:=a8r h
 obtain⟨Q,hq,hf,hv,hu,hd,hl⟩:=a7e (a6Q h ho) hΓ hi hx hy ha hc
 have hg:=(a7B ho h).mono hΓ
 have hw:=a8z hg hq hf (hv.trans hy) (hu.trans hx.le) hl
 unfold a8L a6J.a6M.p at hd
 unfold weight at hw
 omega
end a6L
end a6H
end a6I
end
end
end
