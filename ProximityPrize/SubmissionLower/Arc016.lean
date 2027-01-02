-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc015
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finsupp.Basic
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
section
section
/-! Rank losses in the two-cap filtration for principal and higher
powers of linear systems on a fixed affine hypersurface. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter Module abk.Geometry abk.agR
open scoped Classical Pointwise
variable{E σ:Type} [Field E][Fintype σ]{P I:Ideal (MvPolynomial σ E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial σ E}
 {u v:MvPolynomial σ E ⧸ P}
 {V:Submodule E (MvPolynomial σ E)}
 {U D:Submodule E (MvPolynomial σ E ⧸ P)}
namespace Box
variable(B:Box σ)
def aA8(hi:P≤I)(a b:ℕ):=
 B.view P a b⊓LinearMap.ker (Ideal.Quotient.factorₐ E hi).toLinearMap
instance aA9 (hi:P≤I):
  FiniteDimensional E (B.aA8 hi a b):=
 Submodule.finiteDimensional_of_le (show B.aA8 hi a b≤B.view P a b from inf_le_left)
theorem aA3(P:Ideal (MvPolynomial σ E))(ha:a≤c)(hb:b≤d):
  B.size P a b≤B.size P c d:=Submodule.finrank_mono (B.ah8 ha hb)
theorem aA7(hi:P≤I)(a b:ℕ):
  B.size I a b+finrank E (B.aA8 hi a b)=B.size P a b:=by
 let L:=(Ideal.Quotient.factorₐ E hi).toLinearMap
 have hh:(B.view P a b).map L=B.view I a b:=by
  rw[view,view,←Submodule.map_comp]
  rfl
 have h:=azM L (B.view P a b)
 rw[hh] at h
 exact h
theorem aA4(hp:P.IsPrime)(hf:F∉P)
  (h:F∈B.frame E c d)(a b:ℕ):
  B.size (P⊔Ideal.span {F}) a b+B.size P a b≤B.size P (a+c) (b+d):=by
 let _:=hp
 let y:=Ideal.Quotient.mk P F
 have hy:y≠0:=fun he=>hf (Ideal.Quotient.eq_zero_iff_mem.mp he)
 let hi:P≤P⊔Ideal.span {F}:=le_sup_left
 let f:=LinearMap.mul E _ y
 have h₀:(B.view P a b).map f≤B.aA8 hi (a+c) (b+d):=by
  rintro _ ⟨v,hv,rfl⟩
  obtain⟨G,hG,rfl⟩:=B.az0.mp hv
  change y*Ideal.Quotient.mk P G∈_
  rw[mul_comm]
  refine⟨B.aAs (B.az0.mpr ⟨G,hG,rfl⟩) (B.az0.mpr ⟨F,h,rfl⟩),?_⟩
  change Ideal.Quotient.factorₐ E hi (Ideal.Quotient.mk P G*y)=0
  rw[map_mul]
  change _*Ideal.Quotient.mk _ F=_
  rw[Ideal.Quotient.eq_zero_iff_mem.mpr
   (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)),mul_zero]
 have hi':Function.Injective f:=fun _ _ h=>mul_left_cancel₀ hy h
 have h₁:=Submodule.finrank_mono h₀
 rw[(Submodule.equivMapOfInjective f hi' _).finrank_eq.symm] at h₁
 exact(Nat.add_le_add (B.aA3 _ (Nat.le_add_right a c) (Nat.le_add_right b d)) h₁).trans_eq
  (B.aA7 hi _ _)
theorem aAX(P:Ideal (MvPolynomial σ E))
  (h:V≤B.frame E c d)(n:ℕ):
  ∀u∈((V.map (Ideal.Quotient.mkₐ E P).toLinearMap)^n:
    Submodule E (MvPolynomial σ E ⧸ P)),
   ∃F∈B.frame E (n*c) (n*d),F∈generated V^n∧Ideal.Quotient.mk P F=u:=by
 induction n with
 | zero=>
  intro u hu
  rw[pow_zero] at hu
  obtain⟨t,rfl⟩:=Submodule.mem_one.mp hu
  refine⟨C t,B.azZ.mpr ⟨(abo.const _).mono (by omega),
   (abo.const _).mono (by omega)⟩,?_,(Ideal.Quotient.mkₐ E P).commutes _⟩
  rw[pow_zero,Ideal.one_eq_top];trivial
 | succ n ih=>
  intro u hu
  rw[pow_succ] at hu
  refine Submodule.mul_induction_on hu (fun x hx y hy=> ?_) (fun x y hx hy=> ?_)
  · obtain⟨F,hF,hF',rfl⟩:=ih x hx
    obtain⟨G,hG,rfl⟩:=hy
    rw[Nat.succ_mul,Nat.succ_mul,pow_succ]
    exact⟨_,B.azS hF (h hG),Ideal.mul_mem_mul hF' (Ideal.subset_span hG),map_mul _ _ _⟩
  · obtain⟨F,hF,hF',rfl⟩:=hx
    obtain⟨G,hG,hG',rfl⟩:=hy
    exact⟨F+G,add_mem hF hG,add_mem hF' hG',map_add _ _ _⟩
end Box
end aaa
end
end
section
/-! Lowest terms in graded lexicographic order, with the fourth variable
last. They compute the local order and multiply without cancellation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {f g p q H:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{m n:ℕ}
 {a b c:Fin 4 →₀ ℕ}{t:E}
structure aAA(f:MvPolynomial (Fin 4) E) (a:Fin 4 →₀ ℕ):Prop where
 nonzero:f.coeff a≠0
 least:∀b,f.coeff b≠0→toDegLex a≤toDegLex b
namespace aAA
theorem aAQ(hf:f≠0):∃a,aAA f a:=by
 obtain⟨a,ha,h⟩:=exists_min_image f.support toDegLex (support_nonempty.mpr hf)
 exact⟨a,mem_support_iff.mp ha,fun b hb=>h b (mem_support_iff.mpr hb)⟩
theorem ne(hf:aAA f a):f≠0:=fun h=>hf.nonzero (by rw[h,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply])
theorem unique(hf:aAA f a)(hg:aAA f b):a=b:=
 toDegLex.injective (le_antisymm (hf.least b hg.nonzero) (hg.least a hf.nonzero))
theorem lower(hf:aAA f a)(h:toDegLex b<toDegLex a):f.coeff b=0:=by
 by_contra hh
 exact h.not_ge (hf.least _ hh)
theorem add(hf:aAA f a)(hg:aAA g b)(h:toDegLex a<toDegLex b):aAA (f+g) a:=by
 refine⟨by rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hg.lower h,add_zero];exact hf.nonzero,fun i hi=> ?_⟩
 by_contra! h'
 exact hi (by rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hf.lower h',hg.lower (h'.trans h),add_zero])
theorem sub(hf:aAA f a)(hg:aAA g b)(h:toDegLex a<toDegLex b):aAA (f-g) a:=by
 refine⟨by rw[coeff_sub,hg.lower h,sub_zero];exact hf.nonzero,fun i hi=> ?_⟩
 by_contra! h'
 exact hi (by rw[coeff_sub,hf.lower h',hg.lower (h'.trans h),sub_zero])
theorem mono(a:Fin 4 →₀ ℕ)(ht:t≠0):aAA (monomial a t) a:=by
 refine⟨by simpa using ht,fun i hi=> ?_⟩
 by_contra! h
 exact hi (by rw[coeff_monomial,ite_eq_right (fun e=>h.ne (congrArg _ e.symm))])
theorem mul_val(hf:aAA f a)(hg:aAA g b):
  (f*g).coeff (a+b)=f.coeff a*g.coeff b:=by
 rw[MvPolynomial.coeff_mul,sum_eq_single_of_mem (a,b) (mem_antidiagonal.mpr rfl)]
 intro i hi hi'
 have he:=mem_antidiagonal.mp hi
 by_contra hn
 have h₁:=hf.least _ (left_ne_zero_of_mul hn)
 have h₂:=hg.least _ (right_ne_zero_of_mul hn)
 have h₃:toDegLex i.1+toDegLex i.2=toDegLex a+toDegLex b:=
  congrArg toDegLex he
 have h₄:i.1=a:=by
  by_contra h
  have h₅:toDegLex a<toDegLex i.1:=
   lt_of_le_of_ne h₁ (fun e=>h (toDegLex.injective e.symm))
  exact(add_lt_add_of_lt_of_le h₅ h₂).ne h₃.symm
 exact hi' (Prod.ext h₄ (add_left_cancel (h₄ ▸ he)))
theorem mul(hf:aAA f a)(hg:aAA g b):aAA (f*g) (a+b):=by
 refine⟨by rw[hf.mul_val hg];exact mul_ne_zero hf.nonzero hg.nonzero,fun i hi=> ?_⟩
 rw[MvPolynomial.coeff_mul] at hi
 obtain⟨⟨r,s⟩,hrs,hn⟩:=exists_ne_zero_of_sum_ne_zero hi
 have he:r+s=i:=mem_antidiagonal.mp hrs
 rw[←he,toDegLex_add,toDegLex_add]
 exact add_le_add (hf.least r (left_ne_zero_of_mul hn))
  (hg.least s (right_ne_zero_of_mul hn))
theorem aAL(hf:aAA f a)(hg:aAA g a)
  (h:aAA (f-C (f.coeff a/g.coeff a)*g) b):
  toDegLex a<toDegLex b:=by
 by_contra! hh
 apply h.nonzero
 rw[coeff_sub,coeff_C_mul]
 rcases hh.eq_or_lt with e|e
 · cases toDegLex.injective e
   rw[div_mul_cancel₀ _ hg.nonzero,sub_self]
 rw[hf.lower e,hg.lower e,mul_zero,sub_zero]
end aAA
end aaa
end
end
section
/-! A finite order detects every nonzero germ, by an Artin-Rees
argument inside the polynomial ring. Consequently each germ has a
representative of maximal possible lowest term. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P I J:Ideal (MvPolynomial (Fin 4) E)}
 {f g p q H:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{m n:ℕ}
 {a b c:Fin 4 →₀ ℕ}{t:E}
theorem aA5(hP:P.IsPrime)(hx:P≤afE x 1)(hf:f∉P):
  ∃n,f∉P⊔afE x n:=by
 let A:=afE x 1
 obtain⟨k,hk⟩:=azo A (P⊔Ideal.span {f}) 1
 rw[pow_one,Ideal.mul_sup,Ideal.mul_comm A (Ideal.span {f})] at hk
 refine⟨k,fun h=> ?_⟩
 rw[anC] at h
 obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp h
 have hv':v∈P⊔Ideal.span {f}:=by
  rw[eq_sub_of_add_eq' he]
  exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
   (Ideal.mem_sup_left hu)
 obtain⟨r,hr,s,hs,he'⟩:=Submodule.mem_sup.mp (hk ⟨hv,hv'⟩)
 obtain⟨c,hc,rfl⟩:=Ideal.mem_span_singleton_mul.mp hs
 have ht:f*(1-c)∈P:=by
  have he'':u+r+f*c=f:=by rw[add_assoc,he',he]
  rw[mul_sub,mul_one,←eq_sub_of_add_eq he'']
  exact P.add_mem hu (Ideal.mul_le_right hr)
 have hc':1-c∈afE x 1:=hx ((hP.mem_or_mem ht).resolve_left hf)
 have h':=Ideal.add_mem _ hc' hc
 rw[sub_add_cancel,afF,map_one] at h'
 exact one_ne_zero h'
theorem aAA.afE(h:aAA (around x f) a):f∈abk.Geometry.afE x a.degree:=by
 apply aku.mpr
 intro b hb
 apply h.lower
 exact Finsupp.DegLex.lt_iff.mpr (Or.inl hb)
theorem aAD(x:Fin 4→E)(hf:f≠0):around x f≠0:=by
 intro h
 have he:=congrArg (around (-x)) h
 have he':around (-x) (around x f)=f:=by simpa using amj (-x) f
 exact hf (by rwa[he',map_zero] at he)
theorem aAE(hP:P.IsPrime)(hx:P≤afE x 1)(hf:f∉P):
  ∃p a,f-p∈P∧aAA (around x p) a ∧
   ∀q b,f-q∈P→aAA (around x q) b→toDegLex b≤toDegLex a:=by
 obtain⟨n,hn⟩:=aA5 hP hx hf
 let S:=(Finsupp.finite_of_degree_lt (σ:=Fin 4) n).toFinset.filter
  (fun a=> ∃p,f-p∈P∧aAA (around x p) a)
 have hm (q:MvPolynomial (Fin 4) E) (b:Fin 4 →₀ ℕ) (h:f-q∈P)
   (h':aAA (around x q) b):b∈S:=by
  refine mem_filter.mpr ⟨Set.Finite.mem_toFinset _ |>.mpr ?_,q,h,h'⟩
  change b.degree<n
  by_contra! hh
  exact hn (Submodule.mem_sup.mpr ⟨_,h,_,al0 _ hh h'.afE,sub_add_cancel _ _⟩)
 have hne:f≠0:=fun h=>hf (by rw[h];exact Ideal.zero_mem _)
 obtain⟨b,hb⟩:=aAA.aAQ (aAD x hne)
 obtain⟨a,ha,he⟩:=exists_max_image S toDegLex
  ⟨b,hm _ _ (by rw[sub_self];exact Ideal.zero_mem _) hb⟩
 obtain⟨p,hp,hp'⟩:=(mem_filter.mp ha).2
 exact⟨p,a,hp,hp',fun q b h h'=>he _ (hm _ _ h h')⟩
end aaa
end
end
section
/-! On a smooth hypersurface chart the first possible fourth exponent
always vanishes. The local leading exponents therefore live in dimension three. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P I J:Ideal (MvPolynomial (Fin 4) E)}
 {f g p q H:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{m n:ℕ}
 {a b c:Fin 4 →₀ ℕ}{t:E}
def aAR:Fin 4 →₀ ℕ:=Finsupp.single 3 1
structure aAx(P:Ideal (MvPolynomial (Fin 4) E)) (x:Fin 4→E):Prop where
 prime:P.IsPrime
 agn:P≤afE x 1
 equation:∃H,P=Ideal.span {H}∧aAA (around x H) aAR
theorem aAC(x:Fin 4→E)(p:MvPolynomial (Fin 4) E):
  (around x p).coeff 0=eval x p:=by
 have he:(aeval (0:Fin 4→E)).comp (around x)=aeval x:=by ext i;simp[around]
 rw[←constantCoeff_eq,←eval_zero,←aeval_eq_eval,←aeval_eq_eval]
 exact DFunLike.congr_fun he p
theorem aAN(hp:Prime H)(hx:eval x H=0)(hd:eval x (pderiv 3 H)≠0):
  aAx (Ideal.span {H}) x:=by
 have hm:H∈afE x 1:=by rw[afF,aeval_eq_eval];exact hx
 refine⟨Ideal.isPrime_span_singleton_of_prime hp,(Ideal.span_singleton_le_iff_mem _).mpr hm,
  H,rfl,⟨?_,?_⟩⟩
 · rw[←aAC,←aAV,coeff_pderiv] at hd
   simpa[aAR] using hd
 intro b hb
 have h:b≠0:=fun h=>hb (by rw[h,aAC,hx])
 obtain⟨i,hi⟩:=Finsupp.support_nonempty_iff.mpr h
 have hle:Finsupp.single i 1≤b:=
  Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
 exact(Finsupp.DegLex.single_antitone (show i≤3 by omega)).trans
  (MonomialOrder.degLex.toSyn_monotone hle)
theorem aAx.inside(h:aAx P x)(hp:p∈P)(hs:aAA (around x p) a):
  a 3≠0:=by
 obtain⟨H,he,hH⟩:=h.equation
 rw[he] at hp
 obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hp
 rw[map_mul] at hs
 obtain⟨b,hb⟩:=aAA.aAQ (right_ne_zero_of_mul hs.ne)
 rw[hs.unique (hH.mul hb)]
 simp[aAR]
theorem aAx.normal(h:aAx P x)(hf:f∉P):
  ∃p a,f-p∈P∧aAA (around x p) a∧a 3=0:=by
 obtain⟨p,a,hp,ha,hbest⟩:=aAE h.prime h.agn hf
 refine⟨p,a,hp,ha,?_⟩
 by_contra hne
 obtain⟨H,he,hH⟩:=h.equation
 have he':aAR≤a:=Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hne)
 let v:=monomial (a-aAR) (1:E)
 let q:=H*around (-x) v
 have hq:q∈P:=by
  rw[he]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
 have hq':aAA (around x q) a:=by
  rw[show q=H*around (-x) v from rfl,map_mul,amj]
  have hb:=hH.mul (aAA.mono (a-aAR) (one_ne_zero (α:=E)))
  rwa[add_tsub_cancel_of_le he'] at hb
 let c:=(around x p).coeff a/(around x q).coeff a
 have hr:f-(p-C c*q)∈P:=by
  rw[sub_sub_eq_add_sub,add_sub_right_comm]
  exact P.add_mem hp (Ideal.mul_mem_left _ _ hq)
 have hr':p-C c*q≠0:=fun h=>hf (by rwa[h,sub_zero] at hr)
 obtain⟨b,hb⟩:=aAA.aAQ (aAD x hr')
 have hle:=hbest _ _ hr hb
 rw[map_sub,map_mul] at hb
 have hc:around x (C c)=C c:=by simp[around]
 rw[hc] at hb
 exact(ha.aAL hq' hb).not_ge hle
end aaa
end
end
section
/-! Local exponents of elements of the coordinate ring. They add under
multiplication, and a scalar row operation eliminates a repeated exponent. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P I J:Ideal (MvPolynomial (Fin 4) E)}
 {f g p q H:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{m n:ℕ}
 {a b c:Fin 4 →₀ ℕ}{t:E}
variable{u v:MvPolynomial (Fin 4) E ⧸ P}
 {U V:Submodule E (MvPolynomial (Fin 4) E ⧸ P)}
def aAw(P:Ideal (MvPolynomial (Fin 4) E))(x:Fin 4→E)
  (u:MvPolynomial (Fin 4) E ⧸ P)(a:Fin 4 →₀ ℕ):Prop:=
 a 3=0∧ ∃p,Ideal.Quotient.mk P p=u∧aAA (around x p) a
theorem aAx.leaf(h:aAx P x)(hu:u≠0):∃a,aAw P x u a:=by
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective u
 obtain⟨p,a,hp,ha,h0⟩:=h.normal (fun hf=>hu (Ideal.Quotient.eq_zero_iff_mem.mpr hf))
 exact⟨a,h0,p,(Ideal.Quotient.eq.mpr hp).symm,ha⟩
namespace aAw
theorem ne(hl:aAw P x u a)(h:aAx P x):u≠0:=by
 obtain⟨h₀,p,hp,ha⟩:=hl
 intro hu
 exact h.inside (Ideal.Quotient.eq_zero_iff_mem.mp (hp.trans hu)) ha h₀
theorem bound(hl:aAw P x u a)(h:aAx P x)
  (hg:Ideal.Quotient.mk P g=u)(hb:aAA (around x g) b):
  toDegLex b≤toDegLex a:=by
 obtain⟨h₀,p,hp,ha⟩:=hl
 by_contra! he
 have ht:=Ideal.Quotient.eq.mp (hp.trans hg.symm)
 apply h.inside ht _ h₀
 rw[map_sub]
 exact ha.sub hb he
theorem unique(hl:aAw P x u a)(hk:aAw P x u b)(h:aAx P x):a=b:=by
 obtain⟨p,hp,hp'⟩:=hl.2
 obtain⟨q,hq,hq'⟩:=hk.2
 exact toDegLex.injective (le_antisymm (hk.bound h hp hp') (hl.bound h hq hq'))
theorem mul(hl:aAw P x u a)(hk:aAw P x v b):
  aAw P x (u*v) (a+b):=by
 obtain⟨he,p,rfl,hp⟩:=hl
 obtain⟨he',q,rfl,hq⟩:=hk
 refine⟨by rw[Finsupp.add_apply,he,he',zero_add],p*q,map_mul _ _ _,?_⟩
 rw[map_mul]
 exact hp.mul hq
theorem mono(x:Fin 4→E)(ha:a 3=0):
  aAw P x (Ideal.Quotient.mk P (around (-x) (monomial a 1))) a:=
 ⟨ha,_,rfl,by rw[amj];exact aAA.mono a one_ne_zero⟩
theorem one(x:Fin 4→E):aAw P x 1 0:=by
 refine⟨rfl,1,map_one _,?_⟩
 rw[map_one]
 simpa using (aAA.mono (0:Fin 4 →₀ ℕ) (one_ne_zero (α:=E)))
theorem power(hl:aAw P x u a)(n:ℕ):aAw P x (u^n) (n•a):=by
 induction n with
 | zero=>rw[pow_zero,zero_smul];exact one _
 | succ n ih=>rw[pow_succ,add_smul,one_smul];exact ih.mul hl
theorem aAL(hl:aAw P x u a)(hk:aAw P x v a)(h:aAx P x)
  (hne:∀t:E,u-t•v≠0):
  ∃t:E,∃b,aAw P x (u-t•v) b∧toDegLex a<toDegLex b:=by
 obtain⟨p,rfl,hp⟩:=hl.2
 obtain⟨q,rfl,hq⟩:=hk.2
 let t:=(around x p).coeff a/(around x q).coeff a
 obtain⟨b,hb⟩:=h.leaf (hne t)
 have he:Ideal.Quotient.mk P (p-C t*q) =
   Ideal.Quotient.mk P p-t•Ideal.Quotient.mk P q:=by
  change Ideal.Quotient.mk P (p-(algebraMap E _ t)*q)=_
  rw[←Algebra.smul_def,map_sub]
  exact congrArg (_ - ·) (map_smul (Ideal.Quotient.mkₐ E P) t q)
 have hq':p-C t*q≠0:=fun h'=>hne t (he.symm.trans (by rw[h',map_zero]))
 obtain⟨c,hc⟩:=aAA.aAQ (aAD x hq')
 have hle:=hb.bound h he hc
 rw[map_sub,map_mul,show around x (C t)=C t by simp[around]] at hc
 exact⟨t,b,hb,(hp.aAL hq hc).trans_le hle⟩
end aAw
end aaa
end
end
section
/-! Counting local exponents equals linear dimension. This uses one
pivot at a time and only finite subsets of attainable exponents. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P I J:Ideal (MvPolynomial (Fin 4) E)}
 {f g p q H:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{m n:ℕ}
 {a b c:Fin 4 →₀ ℕ}{t:E}
variable{u v:MvPolynomial (Fin 4) E ⧸ P}
 {U V:Submodule E (MvPolynomial (Fin 4) E ⧸ P)}
theorem aAx.independent(h:aAx P x){ι:Type} [Fintype ι]
  {a:ι→Fin 4 →₀ ℕ}{v:ι→MvPolynomial (Fin 4) E ⧸ P}
  (ha:Function.Injective a)(hv:∀i,aAw P x (v i) (a i)):
  LinearIndependent E v:=by
 choose p hp hs using fun i=>(hv i).2
 rw[Fintype.linearIndependent_iff]
 intro c hc i
 by_contra hn
 let S:=univ.filter (fun i=>c i≠0)
 obtain⟨j,hj,hmin⟩:=exists_min_image S (fun i=>toDegLex (a i))
  ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
 let F:= ∑i,c i•p i
 have hm:F∈P:=by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ E P (∑i,c i•p i)=0
  have hp' (i:ι):Ideal.Quotient.mkₐ E P (p i)=v i:=hp i
  simp only[map_sum,map_smul,hp',hc]
 have he (b:Fin 4 →₀ ℕ):
   (around x F).coeff b= ∑i,c i*(around x (p i)).coeff b:=by
  simp only[F,map_sum,map_smul,coeff_sum,coeff_smul,smul_eq_mul]
 apply h.inside hm _ (hv j).1
 constructor
 · rw[he,sum_eq_single_of_mem j (mem_univ _)]
   · exact mul_ne_zero (mem_filter.mp hj).2 (hs j).nonzero
   intro k _ hk
   by_cases hz:c k=0
   · rw[hz,zero_mul]
   have hl:=hmin k (mem_filter.mpr ⟨mem_univ _,hz⟩)
   have hlt:=lt_of_le_of_ne hl (fun e=>hk (ha (toDegLex.injective e.symm)))
   rw[(hs k).lower hlt,mul_zero]
 intro b hb
 rw[he] at hb
 obtain⟨k,_,hk⟩:=exists_ne_zero_of_sum_ne_zero hb
 exact(hmin k (mem_filter.mpr ⟨mem_univ _,left_ne_zero_of_mul hk⟩)).trans
  ((hs k).least b (right_ne_zero_of_mul hk))
def aAu(x:Fin 4→E)(U:Submodule E (MvPolynomial (Fin 4) E ⧸ P))
  (S:Finset (Fin 4 →₀ ℕ)):Prop:=
 ∀a∈S,∃u∈U,aAw P x u a
variable{S:Finset (Fin 4 →₀ ℕ)}
theorem aAu.last(hS:aAu x U S)(ha:a∈S):a 3=0:=by
 obtain⟨u,_,h⟩:=hS _ ha
 exact h.1
theorem aAu.upper[FiniteDimensional E U](hS:aAu x U S)(h:aAx P x):
  S.card≤Module.finrank E U:=by
 choose v hv hl using fun a:S=>hS a.val a.property
 have hi:=h.independent Subtype.val_injective hl
 have hu:Submodule.span E (Set.range v)≤U:=
  Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩;exact hv a)
 have h₀:=(Submodule.finrank_mono hu)
 rw[finrank_span_eq_card hi,Fintype.card_coe] at h₀
 exact h₀
theorem aAu.extend[FiniteDimensional E U](hS:aAu x U S)(h:aAx P x)
  (hcard:S.card<Module.finrank E U):
  ∃a,a∉S∧ ∃u∈U,aAw P x u a:=by
 choose v hv hl using fun a:S=>hS a.val a.property
 let W:=Submodule.span E (Set.range v)
 have hW:W≤U:=Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩;exact hv a)
 have hne:¬ U≤W:=by
  intro he
  have hh:Module.finrank E U≤Fintype.card S:=by
   rw[le_antisymm he hW]
   exact finrank_range_le_card v
  rw[Fintype.card_coe] at hh
  exact hcard.not_ge hh
 obtain⟨u,hu,hu'⟩:=Set.not_subset.mp hne
 obtain⟨b,hb⟩:=h.leaf (u:=u) (fun e=>hu' (by rw[e];exact W.zero_mem))
 by_contra! hn
 let D:=S.filter (fun a=> ∃u∈U,u∉W∧aAw P x u a)
 have hf (u) (hu:u∈U) (hn':u∉W) (a) (ha:aAw P x u a):a∈D:=by
  by_cases he:a∈S
  · exact mem_filter.mpr ⟨he,u,hu,hn',ha⟩
  exact(hn a he u hu ha).elim
 obtain⟨a,ha,hmax⟩:=exists_max_image D toDegLex ⟨b,hf u hu hu' b hb⟩
 obtain⟨ha',w,hw,hw',hlw⟩:=mem_filter.mp ha
 let i:S:=⟨a,ha'⟩
 have hwv:v i∈W:=Submodule.subset_span (Set.mem_range_self _)
 obtain⟨t,c,hc,hlt⟩:=hlw.aAL (hl i) h (fun t he=>
  hw' (by rw[sub_eq_zero.mp he];exact W.smul_mem _ hwv))
 have hc':=hf _ (U.sub_mem hw (U.smul_mem t (hv i))) (fun hm=>
  hw' (by simpa using W.add_mem hm (W.smul_mem t hwv))) _ hc
 exact hlt.not_ge (hmax c hc')
theorem aAx.aAK[FiniteDimensional E U](h:aAx P x)
  (n:ℕ)(hn:n≤Module.finrank E U):
  ∃S:Finset (Fin 4 →₀ ℕ),S.card=n∧aAu x U S:=by
 induction n with
 | zero=>exact⟨∅,rfl,fun _ ha=>(notMem_empty _ ha).elim⟩
 | succ n ih=>
  obtain⟨S,hS,hf⟩:=ih (by omega)
  obtain⟨a,ha,he⟩:=hf.extend h (by omega)
  refine⟨insert a S,by rw[card_insert_of_notMem ha,hS],fun b hb=> ?_⟩
  rcases mem_insert.mp hb with rfl|hb
  · exact he
  exact hf b hb
end aaa
end
end
section
/-! A monotone pairing of finite multisets. A selected collection of pairs
uses at least as many adjacent output indices as the total number of
distinct input indices on the two sides. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
namespace BM
open Finset
open scoped Classical
variable{ι X₀ Y₀:Type}{f g:ι→ℕ}{s:Finset ι}
 {a b c A B C:ℚ}{n m:ℕ}
theorem ordered[Fintype ι](f:ι→ℕ):
  ∃p:Fin (Fintype.card ι) ≃ ι,Monotone (f ∘ p):=
 let e:=(Fintype.equivFin ι).symm
 ⟨(Tuple.sort (f ∘ e)).trans e,Tuple.monotone_sort (f ∘ e)⟩
def aBb(f g:ι→ℕ)(s:Finset ι):=
 s.image (fun i=>f i+g i) ∪ s.image (fun i=>f i+g i+1)
theorem aAO{j:ℕ}:
  j∈aBb f g s↔ ∃i∈s,f i+g i=j∨f i+g i+1=j:=by
 simp only[aBb,mem_union,mem_image]
 grind
theorem aBc[DecidableEq ι](i:ι)(s:Finset ι):
  aBb f g (insert i s)=insert (f i+g i+1) (insert (f i+g i) (aBb f g s)):=by
 ext j
 simp only[aBb,image_insert,mem_union,mem_insert]
 tauto
theorem distinct[LinearOrder ι](hf:Monotone f)(hg:Monotone g)
  (s:Finset ι):
  (s.image f).card+(s.image g).card≤(aBb f g s).card:=by
 induction s using Finset.induction_on_max with
 | empty=>simp[aBb]
 | insert i s h ih=>
  have h₁ (hn:f i∉s.image f∨g i∉s.image g):
    f i+g i+1∉insert (f i+g i) (aBb f g s):=by
   rw[mem_insert,aAO]
   rintro (he|⟨j,hj,he⟩)
   · omega
   have h₁:=hf (h j hj).le
   have h₂:=hg (h j hj).le
   rcases hn with hn|hn
   · have h₃:f j≠f i:=fun he=>hn (mem_image.mpr ⟨j,hj,he⟩)
     omega
   have h₃:g j≠g i:=fun he=>hn (mem_image.mpr ⟨j,hj,he⟩)
   omega
  have h₂ (h₃:f i∉s.image f) (h₄:g i∉s.image g):
    f i+g i∉aBb f g s:=by
   rw[aAO]
   rintro ⟨j,hj,he⟩
   have h₁:=hf (h j hj).le
   have h₂:=hg (h j hj).le
   have hf':f j≠f i:=fun he=>h₃ (mem_image.mpr ⟨j,hj,he⟩)
   have hg':g j≠g i:=fun he=>h₄ (mem_image.mpr ⟨j,hj,he⟩)
   omega
  have h₃ (a:ℕ) (S:Finset ℕ):S.card≤(insert a S).card:=
   card_le_card (subset_insert _ _)
  rw[aBc,image_insert,image_insert]
  by_cases h₄:f i∈s.image f
  · rw[insert_eq_of_mem h₄]
    by_cases h₅:g i∈s.image g
    · rw[insert_eq_of_mem h₅]
      exact ih.trans ((h₃ _ _).trans (h₃ _ _))
    rw[card_insert_of_notMem h₅,card_insert_of_notMem (h₁ (Or.inr h₅)),←add_assoc]
    exact Nat.add_le_add_right (ih.trans (h₃ _ _)) _
  rw[card_insert_of_notMem h₄,card_insert_of_notMem (h₁ (Or.inl h₄))]
  by_cases h₅:g i∈s.image g
  · rw[insert_eq_of_mem h₅,add_right_comm]
    exact Nat.add_le_add_right (ih.trans (h₃ _ _)) _
  rw[card_insert_of_notMem h₅,card_insert_of_notMem (h₂ h₄ h₅)]
  omega
end BM
end aaa
end
end
section
/-! Thresholding capacities turns the unweighted path inequality into
a weighted sum estimate. Only the counts of the two fibers matter. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
namespace BM
open Finset
open scoped Classical
variable{ι X₀ Y₀:Type}{f g:ι→ℕ}{s:Finset ι}
 {a b c A B C:ℚ}{n m:ℕ}
variable[Fintype ι]
def agW(f:ι→ℕ)(i:ι):ℕ:=(univ.filter (fun j=>f j=f i)).card
theorem positive(f:ι→ℕ)(i:ι):0<agW f i:=
 card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
theorem average(f:ι→ℕ)(s:Finset ι):
  (∑i∈s,((agW f i:ℚ)⁻¹))≤(s.image f).card:=by
 have h₀:∀i∈s,f i∈s.image f:=fun _=>mem_image_of_mem _
 rw[←sum_fiberwise_of_maps_to h₀]
 calc
  _≤ ∑_∈s.image f,(1:ℚ):=by
   refine sum_le_sum fun j hj=> ?_
   let r:=(univ.filter (fun i=>f i=j)).card
   have hs:(s.filter (fun i=>f i=j)).card≤r:=
    card_le_card (filter_subset_filter _ (subset_univ s))
   have hr:0<r:=by
    obtain⟨i,_,rfl⟩:=mem_image.mp hj
    exact positive f i
   calc
    _= ∑_∈s.filter (fun i=>f i=j),(r:ℚ)⁻¹:=by
     refine sum_congr rfl fun i hi=> ?_
     rw[agW,(mem_filter.mp hi).2]
    _≤(1:ℚ):=by
     rw[sum_const,nsmul_eq_mul,←div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
     exact_mod_cast hs
  _=_:=by simp
theorem aAM(s:Finset X₀)(d:X₀→ℕ)(w:X₀→ℚ){M:ℕ}(hM:∀i∈s,d i≤M):
  (∑i∈s,d i*w i)= ∑k∈range M,∑i∈s.filter (fun i=>k<d i),w i:=by
 simp_rw [sum_filter]
 rw[sum_comm]
 refine sum_congr rfl fun i hi=> ?_
 rw[←sum_filter,show(range M).filter (fun k=>k<d i)=range (d i) by
  ext k;simp;have:=hM i hi;omega,sum_const,card_range,nsmul_eq_mul]
theorem threshold[LinearOrder ι](hf:Monotone f)(hg:Monotone g)
  (d:ι→ℕ)(t:Finset ℕ)(r:ℕ→ℕ)
  (ht:∀i,f i+g i∈t∧f i+g i+1∈t)
  (hr:∀i,d i≤r (f i+g i)∧d i≤r (f i+g i+1)):
  (∑i,(d i:ℚ)*((agW f i:ℚ)⁻¹+(agW g i:ℚ)⁻¹))≤ ∑j∈t,(r j:ℚ):=by
 let M:=t.sup r
 have hM:∀j∈t,r j≤M:=fun _ hj=>le_sup hj
 have hD:∀i∈univ,d i≤M:=fun i _=>(hr i).1.trans (hM _ (ht i).1)
 have he:=aAM t r (fun _=>1) hM
 simp only[mul_one] at he
 rw[aAM _ _ _ hD,he]
 refine sum_le_sum fun k _=> ?_
 let s:=univ.filter (fun i=>k<d i)
 have hh:aBb f g s⊆t.filter (fun j=>k<r j):=by
  intro j hj
  obtain⟨i,hi,he⟩:=aAO.mp hj
  have hk:=(mem_filter.mp hi).2
  rcases he with rfl|rfl
  · exact mem_filter.mpr ⟨(ht _).1,hk.trans_le (hr _).1⟩
  exact mem_filter.mpr ⟨(ht _).2,hk.trans_le (hr _).2⟩
 rw[sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
 refine(add_le_add (average f s) (average g s)).trans ?_
 exact_mod_cast (distinct hf hg s).trans (card_le_card hh)
theorem minimum[LinearOrder ι][Nonempty ι](hf:Monotone f)(hg:Monotone g)
  (d:ι→ℕ)(t:Finset ℕ)(r:ℕ→ℕ)
  (ht:∀i,f i+g i∈t∧f i+g i+1∈t)
  (hr:∀i,d i≤r (f i+g i)∧d i≤r (f i+g i+1)):
  ∃i,(d i:ℚ)*((Fintype.card ι:ℚ)/agW f i+(Fintype.card ι:ℚ)/agW g i) ≤
   ∑j∈t,(r j:ℚ):=by
 let w:=fun i=>(d i:ℚ)*((agW f i:ℚ)⁻¹+(agW g i:ℚ)⁻¹)
 obtain⟨i,_,hi⟩:=exists_min_image univ w univ_nonempty
 have he:=sum_le_sum (f:=fun _=>w i) hi
 rw[sum_const,card_univ,nsmul_eq_mul] at he
 refine⟨i,le_trans ?_ (he.trans (threshold hf hg d t r ht hr))⟩
 rw[div_eq_mul_inv,div_eq_mul_inv,←mul_add,mul_left_comm]
end BM
end aaa
end
end
section
/-! A pair of input fibers witnesses the lower bound for the output.
Their multiplicities are supplied by sorting both copies of the product. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
namespace BM
open Finset
open scoped Classical
variable{ι X₀ Y₀:Type}{f g:ι→ℕ}{s:Finset ι}
 {a b c A B C:ℚ}{n m:ℕ}
variable{S T U:Finset X₀}{r:X₀→ℕ}
def row(S:Finset X₀)(r:X₀→ℕ)(j:ℕ):=(S.filter (fun i=>r i=j)).card
theorem aA2{i:ℕ}(h:i∈S.image r):0<row S r i:=by
 obtain⟨x,hx,rfl⟩:=mem_image.mp h
 exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
theorem aA1[Fintype ι](p:ι ≃ S×T)(r:X₀→ℕ)(i:ι):
  agW (fun j=>r (p j).1.val) i=row S r (r (p i).1.val)*T.card:=by
 let a:=r (p i).1.val
 let d:=fun y=>if r y=a then (1:ℕ) else 0
 have h₁:agW (fun j=>r (p j).1.val) i= ∑j,d (p j).1.val:=by
  rw[agW,card_eq_sum_ones,sum_filter]
 have h₂:row S r a= ∑x:S,d x.val:=by
  have he:=sum_attach S d
  rw[row,card_eq_sum_ones,sum_filter]
  exact he.symm
 rw[h₁,p.sum_comp (fun v:S×T=>d v.1.val),Fintype.sum_prod_type]
 rw[show row S r (r (p i).1.val)=_ from h₂,sum_mul]
 simp[mul_comm]
theorem aA6(S:Finset X₀)(r:X₀→ℕ):
  (∑i∈S.image r,(row S r i:ℚ))=S.card:=by
 rw[←Nat.cast_sum]
 exact congrArg (Nat.cast (R:=ℚ)) (card_eq_sum_card_fiberwise
  (s:=S) (t:=S.image r) (f:=r) (fun _ h=>mem_image_of_mem _ h)).symm
theorem witness(hS:S.Nonempty)(hT:T.Nonempty)(r:X₀→ℕ)
  (hu:∀i∈S.image r,∀j∈T.image r,i+j∈U.image r∧i+j+1∈U.image r):
  ∃i∈S.image r,∃j∈T.image r,
   ((min (row U r (i+j)) (row U r (i+j+1)):ℕ):ℚ) *
    ((S.card:ℚ)/row S r i+(T.card:ℚ)/row T r j)≤U.card:=by
 let _:Nonempty S:=hS.to_subtype
 let _:Nonempty T:=hT.to_subtype
 let D:=Fin (Fintype.card (S×T))
 have hD:0<Fintype.card (S×T):=Fintype.card_pos
 let _:Nonempty D:=⟨⟨0,hD⟩⟩
 obtain⟨p,hp⟩:=ordered (fun x:S×T=>r x.1.val)
 obtain⟨q,hq⟩:=ordered (fun x:S×T=>r x.2.val)
 let f:D→ℕ:=fun i=>r (p i).1.val
 let g:D→ℕ:=fun i=>r (q i).2.val
 let d:=fun i=>min (row U r (f i+g i)) (row U r (f i+g i+1))
 have hf (i:D):f i∈S.image r:=mem_image_of_mem _ (p i).1.property
 have hg (i:D):g i∈T.image r:=mem_image_of_mem _ (q i).2.property
 obtain⟨i,hi⟩:=minimum (f:=f) (g:=g) hp hq d (U.image r) (row U r)
  (fun i=>hu _ (hf i) _ (hg i)) (fun _=>⟨min_le_left _ _,min_le_right _ _⟩)
 have h₁:agW f i=row S r (f i)*T.card:=aA1 p r i
 have h₂:agW g i=row T r (g i)*S.card:=aA1 (q.trans (Equiv.prodComm S T)) r i
 have h₃:Fintype.card D=S.card*T.card:=by simp[D]
 have h₄:0<(S.card:ℚ):=by exact_mod_cast card_pos.mpr hS
 have h₅:0<(T.card:ℚ):=by exact_mod_cast card_pos.mpr hT
 rw[h₁,h₂,aA6,h₃,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ h₅.ne',
  mul_comm (S.card:ℚ),mul_div_mul_right _ _ h₄.ne'] at hi
 exact⟨_,hf i,_,hg i,hi⟩
end BM
end aaa
end
end
section
/-! Slicing an integer sumset plus a coordinate cube. Select the
smaller of the two adjacent output fibers and apply the induction there. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
namespace BM
open Finset
open scoped Classical
variable{ι X₀ Y₀:Type}{f g:ι→ℕ}{s:Finset ι}
 {a b c A B C:ℚ}{n m:ℕ}
abbrev aAv:=Fin 4 →₀ ℕ
variable{S T U:Finset aAv}
def Cube(n r:ℕ)(a:aAv):Prop:=
 ∀i:Fin 4,if i.val<n then a i<r else a i=0
theorem aAJ(n:ℕ):Cube n 2 0:=by
 intro i
 split<;>simp
def aAB(n:ℕ)(S T U:Finset aAv):=
 ∀a∈S,∀b∈T,∀z:aAv,Cube n 2 z→a+b+z∈U
theorem aAB.select(h:aAB (n+1) S T U)(hn:n<4)
  (hs:S.Nonempty)(ht:T.Nonempty):
  ∃S' T' U':Finset aAv,S'.Nonempty∧T'.Nonempty∧aAB n S' T' U' ∧
   (U'.card:ℚ)*((S.card:ℚ)/S'.card+(T.card:ℚ)/T'.card)≤U.card:=by
 let k:Fin 4:=⟨n,hn⟩
 let r:=fun z:aAv=>z k
 let R:=fun s:Finset aAv=>fun i=>s.filter (fun z=>r z=i)
 let L:=fun i e=>(R S i).image (fun z=>z+Finsupp.single k e)
 have hl (i e:ℕ):(L i e).card=(R S i).card:=card_image_of_injective _ (add_left_injective _)
 have hh (i j:ℕ) (e:ℕ) (he:e≤1):
   aAB n (L i e) (R T j) (R U (i+j+e)):=by
  intro a ha b hb z hz
  obtain⟨a,ha',rfl⟩:=mem_image.mp ha
  obtain⟨ha,h₁⟩:=mem_filter.mp ha'
  obtain⟨hb,h₂⟩:=mem_filter.mp hb
  have h₃:z k=0:=by simpa[k] using hz k
  let w:=z+Finsupp.single k e
  have hw:Cube (n+1) 2 w:=by
   intro l
   have hl:=hz l
   unfold w
   rw[Finsupp.add_apply,Finsupp.single_apply]
   by_cases hlk:k=l
   · subst l
     simp[h₃,k]
     omega
   rw[ite_eq_right hlk,add_zero]
   have:l.val≠n:=fun e=>hlk (Fin.ext e.symm)
   split_ifs at hl ⊢<;>omega
  have h₄:a+b+w∈R U (i+j+e):=by
   refine mem_filter.mpr ⟨h _ ha _ hb _ hw,?_⟩
   change a k=i at h₁
   change b k=j at h₂
   simp[r,w,h₁,h₂,h₃]
  rw[show a+Finsupp.single k e+b+z=a+b+w by unfold w;ac_rfl]
  exact h₄
 have hu (i) (hi:i∈S.image r) (j) (hj:j∈T.image r):
   i+j∈U.image r∧i+j+1∈U.image r:=by
  obtain⟨a,ha⟩:=card_pos.mp (aA2 hi)
  obtain⟨b,hb⟩:=card_pos.mp (aA2 hj)
  have hv (e:ℕ) (he:e≤1):i+j+e∈U.image r:=by
   have h₀:=hh i j e he _ (mem_image_of_mem _ ha) _ hb 0 (aAJ _)
   exact mem_image.mpr ⟨_,mem_filter.mp h₀⟩
  exact⟨hv 0 (by decide),hv 1 le_rfl⟩
 obtain⟨i,hi,j,hj,hc⟩:=witness hs ht r hu
 have hs':(R S i).Nonempty:=card_pos.mp (aA2 hi)
 have ht':(R T j).Nonempty:=card_pos.mp (aA2 hj)
 have hs'' (e):(L i e).Nonempty:=hs'.image _
 rcases min_choice (row U r (i+j)) (row U r (i+j+1)) with h₀|h₀
 · rw[h₀] at hc
   refine⟨_,_,_,hs'' 0,ht',hh i j 0 (by decide),?_⟩
   rw[hl]
   exact hc
 rw[h₀] at hc
 refine⟨_,_,_,hs'' 1,ht',hh i j 1 le_rfl,?_⟩
 rw[hl]
 exact hc
end BM
end aaa
end
end
section
/-! The mixed term in the cubed Brunn-Minkowski bound. The two
arithmetic-geometric mean inequalities are polynomial identities. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
namespace BM
open Finset
open scoped Classical
variable{ι X₀ Y₀:Type}{f g:ι→ℕ}{s:Finset ι}
 {a b c A B C:ℚ}{n m:ℕ}
theorem line(ha:0<a)(hb:0<b)(hA:0<A)(hB:0<B)
  (h:c*(A/a+B/b)≤C)(h₁:a≤c)(h₂:b≤c):
  A+B≤C:=by
 rw[mul_add] at h
 have hx:a*(A/a)=A:=mul_div_cancel₀ _ ha.ne'
 have hy:b*(B/b)=B:=mul_div_cancel₀ _ hb.ne'
 exact(hx ▸ hy ▸ add_le_add
  (mul_le_mul_of_nonneg_right h₁ (by positivity:0≤A/a))
  (mul_le_mul_of_nonneg_right h₂ (by positivity:0≤B/b))).trans h
theorem aAP(ha:0<a)(hb:0<b)(hA:0<A)(hB:0<B)
  (h:c*(A/a+B/b)≤C)(h₁:a≤c):
  (c-a)*(A/a)+a*(B/b)≤C-A:=by
 have hx:a*(A/a)=A:=mul_div_cancel₀ _ ha.ne'
 have hy:=mul_le_mul_of_nonneg_right h₁ (by positivity:0≤B/b)
 rw[mul_add] at h
 linarith only[h,hx,hy]
theorem plane (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (h : c*(A/a+B/b) ≤ C) (h₁ : a+b ≤ c) :
    A ≤ C ∧ 4*A*B ≤ (C-A)^2 := by
  have hm := aAP ha hb hA hB h (by linarith)
  let u := b*(A/a)
  let v := a*(B/b)
  have hu : 0 ≤ u := by unfold u;positivity
  have hv : 0 ≤ v := by unfold v;positivity
  have hx : u+v ≤ C-A := (add_le_add_left
    (mul_le_mul_of_nonneg_right (show b ≤ c-a by linarith) (by positivity : 0 ≤ A/a)) v).trans hm
  have he : u*v=A*B := by unfold u v;field_simp
  refine ⟨by linarith only [hu,hv,hx],le_trans ?_ (pow_le_pow_left₀ (add_nonneg hu hv) hx 2)⟩
  nlinarith only [sq_nonneg (u-v),he]
theorem space(ha:0<a)(hb:0<b)(hA:0<A)(hB:0<B)
  (h:c*(A/a+B/b)≤C)(h₁:a≤c)(h₂:4*a*b≤(c-a)^2):
  A≤C∧27*A^2*B≤(C-A)^3:=by
 have hm:=aAP ha hb hA hB h h₁
 let u:=(c-a)*(A/a)
 let v:=a*(B/b)
 have hu:0≤u:=mul_nonneg (sub_nonneg.mpr h₁) (by positivity)
 have hv:0≤v:=by unfold v;positivity
 have he:4*A^2*B≤u^2*v:=by
  calc
   _=(4*a*b)*(A/a)^2*(a*(B/b)):=by field_simp
   _≤(c-a)^2*(A/a)^2*(a*(B/b)):=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity)
   _=_:=by unfold u v;rw[mul_pow]
 refine⟨by exact sub_nonneg.mp ((add_nonneg hu hv).trans hm),
  le_trans ?_ (pow_le_pow_left₀ (add_nonneg hu hv) hm 3)⟩
 have hs:=mul_nonneg (sq_nonneg (u-2*v)) (add_nonneg (mul_nonneg (by positivity:(0:ℚ)≤4) hu) hv)
 linarith only[hs,he]
end BM
end aaa
end
end
section
/-! A discrete Brunn-Minkowski estimate for the thickened sumset.
Only the first mixed term is required for the affine degree estimate. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
namespace BM
open Finset
open scoped Classical
variable{ι X₀ Y₀:Type}{f g:ι→ℕ}{s:Finset ι}
 {a b c A B C:ℚ}{n m:ℕ}
variable{S T U:Finset aAv}
theorem pos(h:S.Nonempty):0<(S.card:ℚ):=by exact_mod_cast card_pos.mpr h
theorem aAB.initial(h:aAB n S T U)
  (hs:S.Nonempty)(ht:T.Nonempty):
  (S.card:ℚ)≤U.card∧(T.card:ℚ)≤U.card:=by
 obtain⟨s,hs⟩:=hs
 obtain⟨t,ht⟩:=ht
 constructor
 · have hh:S.image (fun z=>z+t)⊆U:=by
    intro z hz
    obtain⟨u,hu,rfl⟩:=mem_image.mp hz
    simpa using h _ hu _ ht 0 (aAJ _)
   have hc:=card_le_card hh
   rw[card_image_of_injective _ (add_left_injective _)] at hc
   exact_mod_cast hc
 have hh:T.image (fun z=>s+z)⊆U:=by
  intro z hz
  obtain⟨u,hu,rfl⟩:=mem_image.mp hz
  simpa using h _ hs _ hu 0 (aAJ _)
 have hc:=card_le_card hh
 rw[card_image_of_injective _ (add_right_injective _)] at hc
 exact_mod_cast hc
theorem aAB.linear(h:aAB 1 S T U)(hs:S.Nonempty)(ht:T.Nonempty):
  (S.card:ℚ)+T.card≤U.card:=by
 obtain⟨s,t,u,hs',ht',h',he⟩:=h.select (by decide) hs ht
 exact line (pos hs') (pos ht') (pos hs) (pos ht) he (h'.initial hs' ht').1 (h'.initial hs' ht').2
theorem aAB.aAY(h:aAB 2 S T U)(hs:S.Nonempty)(ht:T.Nonempty):
  (S.card:ℚ)≤U.card∧4*(S.card:ℚ)*T.card≤((U.card:ℚ)-S.card)^2:=by
 obtain⟨s,t,u,hs',ht',h',he⟩:=h.select (by decide) hs ht
 exact plane (pos hs') (pos ht') (pos hs) (pos ht) he (h'.linear hs' ht')
theorem aAB.cubic(h:aAB 3 S T U)(hs:S.Nonempty)(ht:T.Nonempty):
  (S.card:ℚ)≤U.card∧27*(S.card:ℚ)^2*T.card≤((U.card:ℚ)-S.card)^3:=by
 obtain⟨s,t,u,hs',ht',h',he⟩:=h.select (by decide) hs ht
 exact space (pos hs') (pos ht') (pos hs) (pos ht) he
  (h'.aAY hs' ht').1 (h'.aAY hs' ht').2
end BM
end aaa
end
end
section
/-! Products of subspaces in a smooth affine hypersurface. Adding
the local cube of monomials gives a lower bound with the precise first
mixed term of the Brunn-Minkowski expansion. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P I J:Ideal (MvPolynomial (Fin 4) E)}
 {f g p q H:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{m n:ℕ}
 {a b c:Fin 4 →₀ ℕ}{t:E}
variable{u v:MvPolynomial (Fin 4) E ⧸ P}
 {U V:Submodule E (MvPolynomial (Fin 4) E ⧸ P)}
open BM
variable{S T W:Finset aAv}
 {D:Submodule E (MvPolynomial (Fin 4) E ⧸ P)}
theorem aAu.complete[FiniteDimensional E U](hS:aAu x U S)(h:aAx P x)
  (hc:S.card=Module.finrank E U)(hu:u∈U)(hl:aAw P x u a):a∈S:=by
 by_contra hn
 have h':aAu x U (insert a S):=by
  intro b hb
  rcases mem_insert.mp hb with rfl|hb
  · exact⟨_,hu,hl⟩
  exact hS _ hb
 have he:=h'.upper h
 rw[card_insert_of_notMem hn] at he
 omega
def aAF(P:Ideal (MvPolynomial (Fin 4) E))(x:Fin 4→E)(a:aAv):=
 Ideal.Quotient.mk P (around (-x) (monomial a 1))
theorem aAu.product[FiniteDimensional E D]
  (hS:aAu x U S)(hT:aAu x V T)(h:aAx P x)
  (hs:S.Nonempty)(ht:T.Nonempty)
  (hD:∀u∈U,∀v∈V,∀a:aAv,Cube 3 2 a→u*v*aAF P x a∈D):
  (S.card:ℚ)≤Module.finrank E D ∧
    27*(S.card:ℚ)^2*T.card≤((Module.finrank E D:ℚ)-S.card)^3:=by
 obtain⟨W,hW,hf⟩:=h.aAK (Module.finrank E D) le_rfl
 have htube:aAB 3 S T W:=by
  intro a ha b hb c hc
  obtain⟨u,hu,hl⟩:=hS _ ha
  obtain⟨v,hv,hl'⟩:=hT _ hb
  have h₀:c 3=0:=by simpa using hc 3
  exact hf.complete h hW (hD _ hu _ hv _ hc) ((hl.mul hl').mul (aAw.mono x h₀))
 simpa only[hW] using htube.cubic hs ht
theorem aAx.product[FiniteDimensional E D][FiniteDimensional E U][FiniteDimensional E V]
  (h:aAx P x)(hU:0<Module.finrank E U)(hV:0<Module.finrank E V)
  (hD:∀u∈U,∀v∈V,∀a:aAv,Cube 3 2 a→u*v*aAF P x a∈D):
  27*(Module.finrank E U:ℚ)^2*Module.finrank E V ≤
   ((Module.finrank E D:ℚ)-Module.finrank E U)^3:=by
 obtain⟨S,hS,hf⟩:=h.aAK (Module.finrank E U) le_rfl
 obtain⟨T,hT,hg⟩:=h.aAK (Module.finrank E V) le_rfl
 simpa only[hS,hT] using (hf.product hg h (card_pos.mp (hS ▸ hU))
  (card_pos.mp (hT ▸ hV)) hD).2
end aaa
end
end
section
/-! A grid of residues separates the powers of distinct local leading
terms. Three zero-one coordinate translations suffice at each multiplication. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P I J:Ideal (MvPolynomial (Fin 4) E)}
 {f g p q H:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{m n:ℕ}
 {a b c:Fin 4 →₀ ℕ}{t:E}
variable{u v:MvPolynomial (Fin 4) E ⧸ P}
 {U V:Submodule E (MvPolynomial (Fin 4) E ⧸ P)}
open BM
def residue(i:Fin 3→Fin n):aAv:=
 Finsupp.equivFunOnFinite.symm (fun j:Fin 4=>if h:j.val<3 then (i ⟨j.val,h⟩).val else 0)
theorem aA0(i:Fin 3→Fin n)(j:Fin 4):
  residue i j=if h:j.val<3 then (i ⟨j.val,h⟩).val else 0:=by
 simp[residue]
theorem aAZ(hn:0<n)(i:Fin 3→Fin n)(j:Fin 4):residue i j<n:=by
 rw[aA0]
 split
 · exact Fin.isLt _
 exact hn
def aAS(n:ℕ)(p:aAv×(Fin 3→Fin n)):aAv:=n•p.1+residue p.2
theorem aAT(hn:0<n):Function.Injective (aAS n):=by
 rintro ⟨a,i⟩ ⟨b,j⟩ h
 have h₀ (l:Fin 4):n*a l+residue i l=n*b l+residue j l:=by
  simpa[aAS,nsmul_eq_mul] using DFunLike.congr_fun h l
 have h₁ (l:Fin 4):residue i l=residue j l:=by
  have he:=congrArg (· % n) (h₀ l)
  simpa only[Nat.mul_add_mod,Nat.mod_eq_of_lt (aAZ hn _ _)] using he
 refine Prod.ext ?_ ?_
 · ext l
   have he:=h₀ l
   rw[h₁ l] at he
   exact Nat.eq_of_mul_eq_mul_left hn (Nat.add_right_cancel he)
 funext l
 apply Fin.ext
 simpa[aA0,l.isLt] using h₁ l.castSucc
theorem aAI(h:Cube 3 (n+2) a):
  ∃b c:aAv,Cube 3 (n+1) b∧Cube 3 2 c∧a=b+c:=by
 let b:aAv:=Finsupp.equivFunOnFinite.symm (fun i=>a i-1)
 have he (i):b i=a i-1:=by simp[b]
 have hb:b≤a:=fun i=>by rw[he];omega
 refine⟨b,a-b,?_,?_,(add_tsub_cancel_of_le hb).symm⟩
 · intro i
   have hi:=h i
   rw[he]
   split_ifs at hi ⊢<;>omega
 intro i
 have hi:=h i
 rw[Finsupp.tsub_apply,he]
 split_ifs at hi ⊢<;>omega
theorem aAG(P:Ideal (MvPolynomial (Fin 4) E))(x:Fin 4→E)(a b:aAv):
  aAF P x (a+b)=aAF P x a*aAF P x b:=by
 rw[aAF,aAF,aAF,←map_mul,←map_mul,monomial_mul_monomial,one_mul]
theorem aAH(h:∀a:aAv,Cube 3 2 a→u*aAF P x a∈V)
  (ha:Cube 3 (n+1) a):u^n*aAF P x a∈(V^n:Submodule E (MvPolynomial (Fin 4) E ⧸ P)):=by
 induction n generalizing a with
 | zero=>
  have he:a=0:=by
   ext i
   have hi:=ha i
   rw[Finsupp.zero_apply]
   split_ifs at hi<;>omega
  rw[pow_zero V]
  simp[he,aAF,Submodule.one_le.mp (le_refl (1:Submodule E (MvPolynomial (Fin 4) E ⧸ P)))]
 | succ n ih=>
  obtain⟨b,c,hb,hc,rfl⟩:=aAI ha
  rw[pow_succ,pow_succ V,aAG,mul_mul_mul_comm]
  exact Submodule.mul_mem_mul (ih hb) (h _ hc)
end aaa
end
end
section
/-! The first mixed term in the lower bound for the growth of
products, with the precise cubic gain from independent grid residues. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P I J:Ideal (MvPolynomial (Fin 4) E)}
 {f g p q H:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{m n:ℕ}
 {a b c:Fin 4 →₀ ℕ}{t:E}
variable{u v:MvPolynomial (Fin 4) E ⧸ P}
 {U V:Submodule E (MvPolynomial (Fin 4) E ⧸ P)}
open BM
variable{D R:Submodule E (MvPolynomial (Fin 4) E ⧸ P)}
theorem aAx.aAU[FiniteDimensional E U](h:aAx P x)
  (hn:0<n)(hv:∀u∈U,∀a:aAv,Cube 3 2 a→u*aAF P x a∈V):
  ∃S:Finset aAv,S.card=Module.finrank E U*n^3∧aAu x (V^n) S:=by
 obtain⟨T,hT,hf⟩:=h.aAK (Module.finrank E U) le_rfl
 let S:=T ×ˢ (univ:Finset (Fin 3→Fin n))
 refine⟨S.image (aAS n),?_,?_⟩
 · rw[card_image_of_injective _ (aAT hn)]
   simp[S,hT,Fintype.card_fun]
 intro a ha
 obtain⟨⟨b,i⟩,hb,rfl⟩:=mem_image.mp ha
 obtain⟨u,hu,hl⟩:=hf _ (mem_product.mp hb).1
 have hc:Cube 3 (n+1) (residue i):=by
  intro j
  rw[aA0]
  split_ifs
  · omega
  · rfl
 have hi:residue i 3=0:=by rw[aA0];simp
 exact⟨_,aAH (hv _ hu) hc,(hl.power n).mul (aAw.mono _ hi)⟩
theorem aAx.aaK[FiniteDimensional E U][FiniteDimensional E R][FiniteDimensional E D]
  (h:aAx P x)(hn:0<n)(hu:0<Module.finrank E U)
  (hr:0<Module.finrank E R)
  (hv:∀u∈U,∀a:aAv,Cube 3 2 a→u*aAF P x a∈V)
  (hd:∀r∈R,∀v∈(V^n:Submodule E (MvPolynomial (Fin 4) E ⧸ P)),
   ∀a:aAv,Cube 3 2 a→ r*v*aAF P x a∈D):
  27*(Module.finrank E R:ℚ)^2*Module.finrank E U*(n:ℚ)^3 ≤
   ((Module.finrank E D:ℚ)-Module.finrank E R)^3:=by
 obtain⟨S,hS,hf⟩:=h.aAK (Module.finrank E R) le_rfl
 obtain⟨T,hT,hg⟩:=h.aAU hn hv
 have hs:S.Nonempty:=card_pos.mp (by rwa[hS])
 have ht:T.Nonempty:=card_pos.mp (by rw[hT];positivity)
 have hh:=(hf.product hg h hs ht hd).2
 rw[hS,hT,Nat.cast_mul,Nat.cast_pow,←mul_assoc] at hh
 exact hh
end aaa
end
end
section
/-! Adjoin the eight local squarefree monomials without increasing
any loss of contact with the selected samples. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter Module abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Box
variable{B:Box Coord}{x:Coord→E}{s t:ℕ}
open BM
structure Standard(B:Box Coord):Prop where
 first:B.S=fun _=>1
 second:B.T=Fin.val
 horizontal:3≤B.a
 vertical:3≤B.b
theorem Standard.aqf(h:Standard B)(x:Coord→E){z:aAv}(hz:Cube 3 2 z):
  around (-x) (monomial z 1)∈B.frame E 3 3:=by
 have hw {w:Coord→ℕ} (he:Finsupp.weight w z≤3):
   abo w 3 (around (-x) (monomial z 1)):=by
  have hm:abo w 3 (monomial z (1:E)):=by
   intro i hi
   rw[support_monomial,ite_eq_right one_ne_zero,mem_singleton] at hi
   exact hi.symm ▸ he
  refine hm.substitute (around (-x)).toRingHom ?_ ?_
  · intro c
    change abo w 0 (around (-x) (C c))
    simpa[around] using abo.const (w:=w) (σ:=Coord) c
  intro i
  change abo w (w i) (around (-x) (MvPolynomial.X i))
  simp only[around,aeval_X]
  exact((abo.const _).mono (Nat.zero_le _)).add (abo.var _)
 have h₀:z 0≤1:=by simpa using (Nat.le_of_lt_succ (by simpa using hz 0:z 0<2))
 have h₁:z 1≤1:=by simpa using (Nat.le_of_lt_succ (by simpa using hz 1:z 1<2))
 have h₂:z 2≤1:=by simpa using (Nat.le_of_lt_succ (by simpa using hz 2:z 2<2))
 have h₃:z 3=0:=by simpa using hz 3
 rw[B.azZ,h.first,h.second]
 constructor<;>apply hw <;>
  simp[Finsupp.weight_eq_sum,Fin.sum_univ_succ,smul_eq_mul,h₃]<;>omega
def augment(B:Box Coord)(V:Submodule E (MvPolynomial Coord E))(a b:ℕ):=
 B.frame E (a+3) (b+3)⊓(generated V).restrictScalars E
theorem Standard.enlarge(h:Standard B)(hv:V≤B.frame E a b)(x:Coord→E)
  (hu:u∈V.map (Ideal.Quotient.mkₐ E P).toLinearMap)
  (z:aAv)(hz:Cube 3 2 z):
  u*aAF P x z∈(B.augment V a b).map (Ideal.Quotient.mkₐ E P).toLinearMap:=by
 obtain⟨F,hF,rfl⟩:=hu
 refine⟨_,⟨B.azS (hv hF) (h.aqf x hz),?_⟩,map_mul (Ideal.Quotient.mk P) _ _⟩
 exact Ideal.mul_mem_right _ _ (Ideal.subset_span hF)
theorem Standard.includes(h:Standard B)(hv:V≤B.frame E a b):
  V≤B.augment V a b:=
 le_inf (hv.trans (B.azR (by omega) (by omega))) (fun _ hg=>Ideal.subset_span hg)
theorem Standard.aBa(h:Standard B)
  (hr:u∈B.view P (B.a*m) (B.b*m))
  (hv:v∈(((B.augment V a b).map (Ideal.Quotient.mkₐ E P).toLinearMap)^n:
   Submodule E (MvPolynomial Coord E ⧸ P)))
  (x:Coord→E)(z:aAv)(hz:Cube 3 2 z):
  u*v*aAF P x z∈B.aA8 (le_sup_left:P≤P⊔generated (B.augment V a b)^n)
   (B.a*(m+1)+n*(a+3)) (B.b*(m+1)+n*(b+3)):=by
 obtain⟨G,hG,hG',rfl⟩:=B.aAX P
  (show B.augment V a b≤B.frame E (a+3) (b+3) from inf_le_left) n _ hv
 rw[mul_right_comm]
 have hw:aAF P x z∈B.view P B.a B.b:=
  B.az0.mpr ⟨_,B.azR h.horizontal h.vertical (h.aqf _ hz),rfl⟩
 constructor
 · rw[Nat.mul_succ,Nat.mul_succ]
   exact B.aAs (B.aAs hr hw) (B.az0.mpr ⟨G,hG,rfl⟩)
 change Ideal.Quotient.factorₐ E
  (le_sup_left:P≤P⊔generated (B.augment V a b)^n) (u*aAF P x z*Ideal.Quotient.mk P G)=0
 rw[map_mul]
 exact mul_eq_zero_of_right _ (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right hG'))
end Box
end aaa
end
end
section
/-! Leading coefficients of eventually polynomial functions, with exact
comparison and ordinary arithmetic in a common scale. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Filter
variable{a b c t:ℚ}{d e m n k:ℕ}{f g h:ℕ→ℚ}
def aAy(f:ℕ→ℚ)(d:ℕ)(a:ℚ):Prop:=
 ∃p:Polynomial ℚ,p.natDegree≤d∧p.coeff d=a ∧
  ∀ᶠ n:ℕ in atTop,p.eval (n:ℚ)=f n
namespace aAy
theorem compare(hf:aAy f d a)(hg:aAy g d b)
  (h:∀ᶠ n in atTop,f n≤g n):a≤b:=by
 obtain⟨p,hp,rfl,he⟩:=hf
 obtain⟨q,hq,rfl,he'⟩:=hg
 refine coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hp hq ?_
 filter_upwards [he,he',h] with n h₁ h₂ h₃
 rwa[h₁,h₂]
theorem replace(hf:aAy f d a)(h:∀ᶠ n in atTop,f n=g n):aAy g d a:=by
 obtain⟨p,hp,ha,he⟩:=hf
 exact⟨p,hp,ha,(he.and h).mono (fun _ h=>h.1.trans h.2)⟩
theorem eq(hf:aAy f d a)(hg:aAy g d b)(h:∀ᶠ n in atTop,f n=g n):
  a=b:=le_antisymm (hf.compare hg (h.mono fun _ h=>h.le))
   (hg.compare hf (h.mono fun _ h=>h.ge))
theorem pad(hf:aAy f d a)(h:d<e):aAy f e 0:=by
 obtain⟨p,hp,_,he⟩:=hf
 exact⟨p,hp.trans h.le,coeff_eq_zero_of_natDegree_lt (hp.trans_lt h),he⟩
theorem sum(hf:aAy f d a)(hg:aAy g d b):
  aAy (fun n=>f n+g n) d (a+b):=by
 obtain⟨p,hp,rfl,he⟩:=hf
 obtain⟨q,hq,rfl,he'⟩:=hg
 refine⟨p+q,natDegree_add_le _ _ |>.trans (max_le hp hq),coeff_add ..,?_⟩
 filter_upwards [he,he'] with n h₁ h₂
 rw[eval_add,h₁,h₂]
theorem sub(hf:aAy f d a)(hg:aAy g d b):
  aAy (fun n=>f n-g n) d (a-b):=by
 obtain⟨p,hp,rfl,he⟩:=hf
 obtain⟨q,hq,rfl,he'⟩:=hg
 refine⟨p-q,natDegree_sub_le _ _ |>.trans (max_le hp hq),coeff_sub ..,?_⟩
 filter_upwards [he,he'] with n h₁ h₂
 rw[eval_sub,h₁,h₂]
theorem mul(hf:aAy f d a)(hg:aAy g e b):
  aAy (fun n=>f n*g n) (d+e) (a*b):=by
 obtain⟨p,hp,rfl,he⟩:=hf
 obtain⟨q,hq,rfl,he'⟩:=hg
 refine⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),
  coeff_mul_add_eq_of_natDegree_le hp hq,?_⟩
 filter_upwards [he,he'] with n h₁ h₂
 rw[eval_mul,h₁,h₂]
theorem power(hf:aAy f d a)(m:ℕ):
  aAy (fun n=>f n^m) (m*d) (a^m):=by
 obtain⟨p,hp,rfl,he⟩:=hf
 refine⟨p^m,natDegree_pow_le.trans (Nat.mul_le_mul_left m hp),
  coeff_pow_of_natDegree_le hp,?_⟩
 filter_upwards [he] with n h₁
 rw[eval_pow,h₁]
theorem constant(c:ℚ):aAy (fun _=>c) 0 c:=
 ⟨C c,by simp,by simp,Eventually.of_forall (fun _=>eval_C)⟩
theorem linear:aAy (fun n=>(n:ℚ)) 1 1:=
 ⟨Polynomial.X,by simp,by simp,Eventually.of_forall (fun _=>eval_X)⟩
theorem line(a b:ℚ):aAy (fun n=>a*(n:ℚ)+b) 1 a:=by
 simpa only[Nat.zero_add,mul_one,add_zero] using
  ((constant a).mul linear).sum ((constant b).pad (by decide:0<1))
theorem alo(hf:aAy f d a)(c:ℚ):aAy (fun n=>c*f n) d (c*a):=by
 simpa only[Nat.zero_add] using (constant c).mul hf
theorem scale(hf:aAy f d a)(c:ℚ):aAy (fun n=>f n*c) d (a*c):=
 hf.mul (constant c)
theorem shift(hf:aAy f d a)(m:ℕ):aAy (fun n=>f (n+m)) d a:=by
 obtain⟨p,hp,rfl,he⟩:=hf
 refine⟨taylor (m:ℚ) p,by rwa[natDegree_taylor],?_,?_⟩
 · rcases hp.eq_or_lt with rfl|h
   · exact coeff_taylor_natDegree _ _
   rw[coeff_eq_zero_of_natDegree_lt h,coeff_eq_zero_of_natDegree_lt (by rwa[natDegree_taylor])]
 obtain⟨N,hN⟩:=eventually_atTop.mp he
 filter_upwards [eventually_ge_atTop N] with n hn
 rw[taylor_eval,←Nat.cast_add,hN _ (by omega)]
end aAy
end aaa
end
end
end
