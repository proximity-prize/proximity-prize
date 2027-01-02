-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart152
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace mh6
set_option autoImplicit true
set_option maxHeartbeats 800000
noncomputable section
open a6C dHs lEQ lNt Polynomial
open scoped Classical
private abbrev Variables:=Option (Option (Fin 2))
private abbrev Flat:=MvPolynomial Variables FX
private def unflatten:Flat ≃+* Jet:=
 (MvPolynomial.optionEquivLeft FX (Option (Fin 2))).toRingEquiv.trans
  (Polynomial.mapEquiv (MvPolynomial.optionEquivLeft FX (Fin 2)).toRingEquiv)
private theorem mit(q:Flat):
  unflatten q =
   (MvPolynomial.optionEquivLeft FX (Option (Fin 2)) q).map
    (MvPolynomial.optionEquivLeft FX (Fin 2)).toRingHom:=rfl
private theorem mic(P:Jet)(j i:ℕ)(d:Fin 2 →₀ ℕ):
  (unflatten.symm P).coeff ((d.optionElim i).optionElim j) =
   ((P.coeff j).coeff i).coeff d:=by
 have h:=congrArg (fun Q:Jet=>((Q.coeff j).coeff i).coeff d)
  (unflatten.apply_symm_apply P)
 rw[mit,coeff_map] at h
 change (((MvPolynomial.optionEquivLeft FX (Fin 2)
  ((MvPolynomial.optionEquivLeft FX (Option (Fin 2)) (unflatten.symm P)).coeff j)).coeff i).coeff d)
  = _ at h
 rw[MvPolynomial.optionEquivLeft_coeff_coeff,MvPolynomial.optionEquivLeft_coeff_coeff] at h
 exact h
private def mh9:Fin 4 ≃ Variables:=
 finSuccEquivLast.trans (Equiv.optionCongr finSuccEquivLast)
def mia:dJB ≃+* Jet:=
 (MvPolynomial.renameEquiv FX mh9).toRingEquiv.trans unflatten
theorem toJet_equiv:toJet=mia.symm.toRingHom:=by
 have h:toJet.comp mia.toRingHom=RingHom.id dJB:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    change toJet (unflatten (MvPolynomial.rename mh9 (MvPolynomial.C a)))=_
    simp[mit,toJet,toRoot,dLk,dLl]
  · intro k
    change toJet (unflatten (MvPolynomial.rename mh9 (MvPolynomial.X k)))=_
    have hseed (i:Fin 2):mh9 i.castSucc.castSucc=some (some i):=by
     unfold mh9
     rw[Equiv.trans_apply,finSuccEquivLast_castSucc]
     change some (finSuccEquivLast i.castSucc)=_
     rw[finSuccEquivLast_castSucc]
    have h0:mh9 0=some (some 0):=hseed 0
    have h1:mh9 1=some (some 1):=hseed 1
    have h2:mh9 2=some none:=by
     change mh9 (Fin.last 2).castSucc=_
     unfold mh9
     rw[Equiv.trans_apply,finSuccEquivLast_castSucc]
     change some (finSuccEquivLast (Fin.last 2))=_
     rw[finSuccEquivLast_last]
    have h3:mh9 3=none:=by
     change mh9 (Fin.last 3)=_
     unfold mh9
     rw[Equiv.trans_apply,finSuccEquivLast_last]
     rfl
    fin_cases k <;>
     simp[mit,h0,h1,h2,h3,toJet,toRoot,dLk,dLl]
 apply RingHom.ext
 intro P
 have hp:=DFunLike.congr_fun h (mia.symm P)
 change toJet (mia (mia.symm P))=mia.symm P at hp
 rwa[RingEquiv.apply_symm_apply] at hp
private def mif:Variables→ℕ:=fun o=>o.elim 1 (fun a=>a.elim 1 fun _=>0)
private def l67:Variables→ℕ:=fun o=>o.elim 0 (fun a=>a.elim 0 fun _=>1)
private theorem mig(j i:ℕ)(d:Fin 2 →₀ ℕ):
  ((d.optionElim i).optionElim j).weight mif=i+j:=by
 unfold mif
 rw[Finsupp.weight_optionElim,Finsupp.weight_elim_one_zero,
  Finsupp.optionElim_apply_none,one_mul,Nat.add_comm]
private theorem mir(j i:ℕ)(d:Fin 2 →₀ ℕ):
  ((d.optionElim i).optionElim j).weight l67=d.degree:=by
 unfold l67
 rw[Finsupp.weight_optionElim,Finsupp.weight_optionElim,
  zero_mul,zero_add,zero_mul,zero_add, ←Finsupp.degree_eq_weight_one]
private def mio(weight:Variables→ℕ)(P:Jet):ℕ:=
 (unflatten.symm P).weightedTotalDegree weight
private theorem miq(weight:Variables→ℕ){P Q:Jet}
  (hP:P≠0)(hQ:Q≠0):
  mio weight (P*Q)=mio weight P+mio weight Q:=by
 unfold mio
 rw[map_mul,MvPolynomial.weightedTotalDegree_mul]
 · simpa using hP
 · simpa using hQ
private theorem mip(weight:Variables→ℕ)(P:Jet)(n:ℕ):
  mio weight P≤n↔
   ∀j i (d:Fin 2 →₀ ℕ),((P.coeff j).coeff i).coeff d≠0 →
    ((d.optionElim i).optionElim j).weight weight≤n:=by
 rw[mio,MvPolynomial.weightedTotalDegree,Finset.sup_le_iff]
 constructor
 · intro h j i d hd
   apply h
   exact MvPolynomial.mem_support_iff.mpr (by rwa[mic])
 · intro h e he
   have heq:(e.some.some.optionElim (e.some none)).optionElim (e none)=e:=by
    rw[Finsupp.optionElim_some,Finsupp.optionElim_some]
   rw[←heq]
   exact h _ _ _ (by rw[←mic,heq];exact MvPolynomial.mem_support_iff.mp he)
private theorem mie(P:Jet)(b:ℕ):
  mio mif P≤b↔
   ∀j i,(P.coeff j).coeff i≠0→i+j≤b:=by
 rw[mip]
 simp only[mig]
 constructor
 · intro h j i hji
   obtain⟨d,hd⟩:=Finset.nonempty_iff_ne_empty.mpr
    (fun hz=>hji (MvPolynomial.support_eq_empty.mp hz))
   exact h j i d (MvPolynomial.mem_support_iff.mp hd)
 · intro h j i d hd
   exact h j i (fun hz=>hd (by simp[hz]))
private theorem mgH(P:Jet)(u:ℕ):
  mio l67 P≤u↔ ∀j i,((P.coeff j).coeff i).totalDegree≤u:=by
 rw[mip]
 simp only[mir,MvPolynomial.totalDegree,Finset.sup_le_iff,
  MvPolynomial.mem_support_iff]
 exact⟨fun h j i d hd=>h j i d hd,fun h j i d hd=>h j i d hd⟩
private theorem mii{H:Equation}(hH:H≠0):
  H.natDegree≤ mio mif (C H) ∧
   a8L H≤ mio l67 (C H):=by
 constructor
 · have htop:H.coeff H.natDegree≠0:=by
    rw[coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hH
   simpa using (mie _ _).mp le_rfl 0 H.natDegree (by simpa using htop)
 · apply Finset.sup_le
   intro i _
   simpa using (mgH (C H) _).mp le_rfl 0 i
theorem mfR{P D T:Jet}{H:Equation}{s:Shape}
  (hP:P≠0)(hH:H≠0)(hcap:lE5 P s)
  (hf:P=D*(C H*T)):
  a8L H≤ s.U∧H.natDegree≤ s.B ∧
   lE5 T (lND s (a8L H) H.natDegree):=by
 have hprod:D*(C H*T)≠0:=by rw[←hf];exact hP
 have hD:=left_ne_zero_of_mul hprod
 have hCT:=right_ne_zero_of_mul hprod
 have hC:=left_ne_zero_of_mul hCT
 have hT:=right_ne_zero_of_mul hCT
 have hB:mio mif P≤ s.B:=
  (mie _ _).mpr fun j i h=>(hcap j i h).1
 have hU:mio l67 P≤ s.U:=(mgH _ _).mpr fun j i=>by
  by_cases h:(P.coeff j).coeff i=0
  · simp[h]
  · exact(hcap j i h).2.2
 have hJ:P.natDegree≤ s.J:=by
  have hp:P.coeff P.natDegree≠0:=by
   rw[coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr hP
  obtain⟨i,hi⟩:=support_nonempty.mpr hp
  exact(hcap _ i (mem_support_iff.mp hi)).2.1
 rw[hf,miq _ hD hCT,miq _ hC hT] at hB hU
 rw[hf,natDegree_mul hD hCT,natDegree_mul hC hT] at hJ
 obtain⟨hOrd,hSeed⟩:=mii hH
 refine⟨by omega,by omega, ?_⟩
 have hbT:mio mif T≤ s.B-H.natDegree:=by omega
 have huT:mio l67 T≤ s.U-a8L H:=by omega
 intro j i hij
 have hb:=(mie T _).mp hbT j i hij
 have hu:=(mgH T _).mp huT j i
 have hjT:=le_natDegree_of_ne_zero (show T.coeff j≠0 from fun hz=>hij (by simp[hz]))
 exact⟨hb,Nat.le_min.mpr ⟨by omega,by omega⟩,hu⟩
theorem mih(D:Jet)
  (h:∀G:Jet,Irreducible G→G∣D→G.natDegree=0):D.natDegree=0:=by
 induction D using WfDvdMonoid.induction_on_irreducible with
 | zero=>exact natDegree_zero
 | unit D hD=>exact natDegree_eq_zero_of_isUnit hD
 | mul Q G hQ hG ih=>
  rw[natDegree_mul hG.ne_zero hQ,h G hG (dvd_mul_right _ _),
   ih (fun F hF hd=>h F hF (dvd_mul_of_dvd_right hd G)),zero_add]
theorem mib{P F:Jet}{s:Shape}(A:lEI P s)
  (h:F∣A.residual):F∣P:=
 calc
  F∣lFw A.equation*A.residual:=
   dvd_mul_of_dvd_right (α:=Jet) h (lFw A.equation)
  _=P:=A.factorization.symm
end
end mh6
namespace lY3
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
noncomputable section
open lYi (lPZ lYf lVn)
open lYk (lYw lYJ)
open lY2 (lZd)
open lY6 (lSL l0l l0D toFunction)
open lY7 (lYU lx5 lZL l0j l0F l0L l1M)
open scoped BigOperators Polynomial WithZero
def c1:Prop:=
 ∀(k F:Type) [Field k] [Field F] [Algebra k F] (x:F),
  Transcendental k x→Module.Finite (IntermediateField.adjoin k {x}) F →
   Module.Finite (Polynomial k) (l0j (k:=k) x)
def c2:Prop:=lY7.c2
def c3:Prop:=lY7.c4
def c4:Prop:=lY7.c5
section Poles
variable{k F:Type} [Field k][Field F][Algebra k F]
private theorem mik:Monotone (fun a:ℤᵐ⁰=>(WithZero.log a).toNat):=by
 intro a b hab
 by_cases ha:a=0
 · simp[ha]
 · exact Int.toNat_le_toNat ((WithZero.log_le_log ha
    (ne_of_gt ((WithZero.pos_iff_ne_zero.mpr ha).trans_le hab))).mpr hab)
private theorem l0Q(p:lYf k F)(a b:F):
  lVn p.value (a+b)≤ max (lVn p.value a) (lVn p.value b):=
 (mik (p.value.map_add a b)).trans mik.map_max.le
private theorem aID(p:lYf k F)(a b:F):
  lVn p.value (a*b)≤lVn p.value a+lVn p.value b:=by
 unfold lVn
 obtain rfl | ha:=eq_or_ne a 0
 · simp
 obtain rfl | hb:=eq_or_ne b 0
 · simp
 rw[map_mul,WithZero.log_mul (by simpa using ha) (by simpa using hb)]
 omega
private theorem l0U(p:lYf k F)(a:k):
  lVn p.value (algebraMap k F a)=0:=by
 obtain rfl | ha:=eq_or_ne a 0
 · simp[lVn]
 · simp[lVn,p.lYD a ha]
private theorem mij(p:lYf k F){x:F}(hx:IsAlgebraic k x):
  lVn p.value x=0:=by
 let:p.value.IsTrivialOn k:=⟨p.lYD⟩
 obtain rfl | hx0:=eq_or_ne x 0
 · simp[lVn]
 · have hv:p.value x=1:=by
    by_contra h
    exact(Valuation.transcendental_of_ne_one k x hx0 h) hx
   simp[lVn,hv]
private theorem l0W(h1:c1)(h2:c2)(hF:lPZ k F)(x:F):
  (fun p:lYf k F=>lVn p.value x).HasFiniteSupport ∧
   (∀p:lYf k F,lVn p.value x≠0 →
    FiniteDimensional k (lx5 p)) ∧
   l1M (k:=k) x=lSL k x:=by
 by_cases hx:IsAlgebraic k x
 · have hp:∀p:lYf k F,lVn p.value x=0:=
    fun p=>mij p hx
   refine⟨?_,fun p h=>(h (hp p)).elim, ?_⟩
   · simp[Function.HasFiniteSupport,Function.support,hp]
   · simp[l1M,lSL,hx,hp]
 · have hfinite:=lYw hF hx
   exact h2 k F x hx hfinite (h1 k F x hx hfinite)
private theorem l1k(h1:c1)(h2:c2)(hF:lPZ k F)(p:lYf k F):
  FiniteDimensional k (lx5 p):=by
 obtain⟨a,ha⟩:=p.normalized (WithZero.exp 1)
 have h:lVn p.value a≠0:=by simp[lVn,ha]
 exact(l0W h1 h2 hF a).2.1 p h
end Poles
section Pencil
variable{k F:Type} [Field k][Field F][Algebra k F]
local instance:Algebra (RatFunc k) (RatFunc F):=l0D k (F:=F)
private theorem lZ6{p:lYf k F}{q:lYf (RatFunc k) (RatFunc F)}
  (h:lYU p q)(x:F):q.value (RatFunc.C x)=p.value x:=by
 obtain rfl | hx:=eq_or_ne x 0
 · simp
 · simpa[Polynomial.support_C hx] using h (Polynomial.C x)
private theorem l0M{p q:lYf k F}(h:p.value=q.value):p=q:=by
 cases p
 cases q
 cases h
 rfl
private theorem lZ8{p:lYf k F}{q r:lYf (RatFunc k) (RatFunc F)}
  (hq:lYU p q)(hr:lYU p r):q=r:=by
 apply l0M
 apply Valuation.ext
 intro a
 induction a using RatFunc.induction_on with
 | _ P Q hQ=>rw[q.value.map_div,r.value.map_div,hq P,hq Q,hr P,hr Q]
private def a6w(x y:F):RatFunc F:=RatFunc.C x+RatFunc.X*RatFunc.C y
private theorem lZ7{p:lYf k F}{q:lYf (RatFunc k) (RatFunc F)}
  (h:lYU p q)(x y:F):
  lVn q.value (a6w x y)=max (lVn p.value x) (lVn p.value y):=by
 let P:(Polynomial F):=Polynomial.C x+Polynomial.X*Polynomial.C y
 have hP:algebraMap (Polynomial F) (RatFunc F) P=a6w x y:=by
  simp only[P,a6w,map_add,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
 have hc0:P.coeff 0=x:=by simp[P]
 have hc1:P.coeff 1=y:=by simp[P]
 have hrest (i:ℕ) (hi:2≤ i):P.coeff i=0:=by
  obtain⟨j,rfl⟩:=Nat.exists_eq_add_of_le hi
  simp[P,add_comm]
 have hmax:P.support.sup (fun i=>p.value (P.coeff i))=max (p.value x) (p.value y):=by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    by_cases h0:i=0
    · simp[h0,hc0]
    by_cases h1:i=1
    · simp[h1,hc1]
    · simp[hrest i (by omega)]
  · have hcoeff (i:ℕ):p.value (P.coeff i)≤P.support.sup (fun j=>p.value (P.coeff j)):=by
     by_cases hi:P.coeff i=0
     · simp[hi]
     · exact Finset.le_sup (f:=fun j=>p.value (P.coeff j))
        (Polynomial.mem_support_iff.mpr hi)
    exact max_le (hc0 ▸ hcoeff 0) (hc1 ▸ hcoeff 1)
 unfold lVn
 rw[←hP,h P,hmax,mik.map_max]
private theorem l0I(h1:c1)(h2:c2)(h3:c3)(h4:c4)
  (hF:lPZ k F)(x y:F):
  (∑ᶠ p:lYf k F,l0L p*max (lVn p.value x) (lVn p.value y)) =
   l0l k x y:=by
 classical
 let lift (p:lYf k F):=(lZL p).choose
 have hlift (p:lYf k F):lYU p (lift p):=(lZL p).choose_spec
 have hinj:Function.Injective lift:=by
  intro p r he
  apply l0M
  apply Valuation.ext
  intro a
  rw[←lZ6 (hlift p), ←lZ6 (hlift r),he]
 let g (q:lYf (RatFunc k) (RatFunc F)):=l0L q*lVn q.value (a6w x y)
 have hsupp:Function.support g⊆Set.range lift:=by
  intro q hq
  rcases h4 k F (l1k h1 h2 hF) q with htriv | ⟨p,hp⟩
  · have halg:algebraMap (RatFunc k) (RatFunc F) RatFunc.X=RatFunc.X:=by
     simpa only[Polynomial.map_X,RatFunc.algebraMap_X] using
      (l0F (k:=k) (F:=F) Polynomial.X)
    have hX:q.value (RatFunc.X:RatFunc F)=1:=by
     rw[←halg]
     exact q.lYD _ RatFunc.X_ne_zero
    have hle:q.value (a6w x y)≤1:=by
     unfold a6w
     apply(q.value.map_add _ _).trans
     rw[map_mul,hX,one_mul]
     exact max_le (htriv x) (htriv y)
    exact(hq (by simp[g,(lYJ _ _).2 hle])).elim
  · exact⟨p,lZ8 (hlift p) hp⟩
 have hsum:(∑ᶠ q,g q)= ∑ᶠ q∈Set.range lift,g q:=by
  rw[←finsum_mem_support g]
  apply finsum_mem_inter_support_eq'
  intro q hq
  simp[hq,hsupp hq]
 calc
  _= ∑ᶠ p,g (lift p):=by
   apply finsum_congr
   intro p
   simp only[g,lZ7 (hlift p),h3 k F p (l1k h1 h2 hF p) _ (hlift p)]
  _= ∑ᶠ q∈Set.range lift,g q:=(finsum_mem_range hinj).symm
  _=l1M (k:=RatFunc k) (a6w x y):=hsum.symm
  _=l0l k x y:=(l0W h1 h2 (l0G hF) _).2.2
end Pencil
theorem dIQ(h1:c1)(h2:c2)(h3:c3)(h4:c4):lY2.c1:=by
 classical
 intro k A _ _ _ _ hft hdim x y
 let F:=FractionRing A
 have hF:lPZ k F:=lZg hdim
 let order (p:lYf k F) (a:A):=lVn p.value (toFunction a)
 have hdegree (a:A):=l0W h1 h2 hF (toFunction a)
 obtain⟨T,hT⟩:=hft.out
 let E:Set (lYf k F):= ⋃ a: ↥T,Function.support (fun p=>order p a.1)
 have hE:E.Finite:=Set.finite_iUnion fun a: ↥T=>(hdegree a.1).1
 let S:=hE.toFinset
 have hz (p:lYf k F) (hp:p∉S) (a:A):order p a=0:=by
  have ha:a∈Algebra.adjoin k (↑T:Set A):=by rw[hT];trivial
  induction ha using Algebra.adjoin_induction with
  | mem b hb=>
   by_contra hne
   apply hp
   exact hE.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨⟨b,hb⟩,hne⟩)
  | algebraMap c=>
   simpa[order,toFunction,IsScalarTower.algebraMap_apply k A F] using
    l0U (F:=F) p c
  | add a b _ _ ha hb=>
   exact Nat.eq_zero_of_le_zero (by simpa[order,toFunction,ha,hb] using
    (l0Q p (toFunction a) (toFunction b)).trans (show
     max (order p a) (order p b)≤0 by simp[ha,hb]))
  | mul a b _ _ ha hb=>
   exact Nat.eq_zero_of_le_zero (by simpa[order,toFunction,ha,hb] using
    (aID p (toFunction a) (toFunction b)).trans (show
     order p a+order p b≤0 by simp[ha,hb]))
 let e:=S.equivFin.symm
 have hsum (g:lYf k F→ℕ) (hg:∀p∉S,g p=0):
   (∑i,g (e i))= ∑ᶠ p,g p:=by
  rw[e.sum_comp (fun p:S=>g p),Finset.sum_coe_sort]
  exact(finsum_eq_finsetSum_of_support_subset _ (fun p hp=>by
   by_contra h
   exact hp (hg p h))).symm
 refine⟨{
  l0N:=S.card
  order:=fun i=>order (e i)
  weight:=fun i=>l0L (e i:lYf k F)
  scalar:=fun i c=>by
   simpa[order,toFunction,IsScalarTower.algebraMap_apply k A F] using
    l0U (F:=F) (e i) c
  add:=fun i a b=>by simpa[order,toFunction] using l0Q (e i:lYf k F) (toFunction a) (toFunction b)
  mul:=fun i a b=>by simpa[order,toFunction] using aID (e i:lYf k F) (toFunction a) (toFunction b)
  degree_eq:=fun a=>(hsum (fun p=>l0L p*order p a)
   (fun p hp=>by simp[hz p hp a])).trans (hdegree a).2.2
  l0H:= ?_ }⟩
 exact(hsum (fun p=>l0L p*max (order p x) (order p y))
  (fun p hp=>by simp[hz p hp x,hz p hp y])).trans
   (l0I h1 h2 h3 h4 hF _ _)
end
end lY3
namespace mh7
set_option autoImplicit false
open lY7 (lZk)
open kXa (adjoin_inv kXs lZT lZS kXR)
open scoped Polynomial
theorem proof:lY3.c1:=by
 intro k F _ _ _ x hx hfinite
 have hxi:Transcendental k x⁻¹:=fun h=>hx (IsAlgebraic.inv_iff.mp h)
 let K:=IntermediateField.adjoin k ({x⁻¹}:Set F)
 let:Algebra (Polynomial k) F:=lZk x⁻¹
 let:Algebra (Polynomial k) K:=lZS x⁻¹ hxi
 have:IsFractionRing (Polynomial k) K:=(lZT hxi).1
 have:IsScalarTower (Polynomial k) K F:=(lZT hxi).2
 have:Module.Finite K F:=by
  change Module.Finite (IntermediateField.adjoin k ({x⁻¹}:Set F)) F
  rwa[adjoin_inv]
 exact kXs (Polynomial k) K F (kXR k)
end mh7
namespace mh8
set_option autoImplicit true
theorem proof:lY3.c3:=
 lY9.proof
end mh8
namespace lY8
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open lYi (lYf lVn)
open lY6 (lSL)
open lY7 (lx5 lZk l0J l0L l1M)
open scoped BigOperators Polynomial
section Residues
variable{k F:Type} [Field k][Field F][Algebra k F]
variable[Algebra (Polynomial k) F][IsScalarTower k (Polynomial k) F]
variable[IsDedekindDomain (Normalization k F)][IsFractionRing (Normalization k F) F]
variable[Algebra k (Normalization k F)][IsScalarTower k (Polynomial k) (Normalization k F)]
private def mim(x:F)(hx:x≠0)(hu:coordinate k F=x⁻¹)
  (P:lZb k F)[P.val.IsPrime]:
  P.val.ResidueField ≃ₐ[k] lx5 (l02 x hx hu P).val:=by
 let B:=Normalization k F
 let p:=(l02 x hx hu P).val
 let Q:=l0Z (hu.symm ▸ inv_ne_zero hx) P
 let T:=Q.valuationSubringAtPrime F
 have:IsLocalization P.val.primeCompl T:=by
  change IsLocalization Q.asIdeal.primeCompl (Q.valuationSubringAtPrime F)
  infer_instance
 let loc:Localization.AtPrime P.val ≃ₐ[B] T:=
  IsLocalization.algEquiv P.val.primeCompl _ _
 have hT:T.toSubring=p.value.valuationSubring.toSubring:=
  congrArg ValuationSubring.toSubring (Q.valuationSubringAtPrime_eq_valuationSubring (K:=F))
 let e:Localization.AtPrime P.val ≃+* p.value.valuationSubring:=
  loc.toRingEquiv.trans (RingEquiv.subringCongr hT)
 refine { IsLocalRing.ResidueField.mapEquiv e with commutes':=fun a=> ?_ }
 change IsLocalRing.ResidueField.mapEquiv e
   (IsLocalRing.residue _ (algebraMap k (Localization.AtPrime P.val) a)) =
  IsLocalRing.residue _ (l0J p a)
 rw[IsLocalRing.ResidueField.mapEquiv_apply,IsLocalRing.ResidueField.map_residue]
 congr 1
 apply Subtype.ext
 rw[IsScalarTower.algebraMap_apply k B (Localization.AtPrime P.val)]
 change (RingEquiv.subringCongr hT (loc (algebraMap B _ (algebraMap k B a)))).val=_
 rw[RingEquiv.coe_subringCongr_apply,loc.commutes]
 change algebraMap B F (algebraMap k B a)=algebraMap k F a
 rw[IsScalarTower.algebraMap_apply k (Polynomial k) B, ←IsScalarTower.algebraMap_apply (Polynomial k) B F,
  ←IsScalarTower.algebraMap_apply k (Polynomial k) F]
private theorem mil[Module.Finite (Polynomial k) (Normalization k F)]
  (x:F)(hx:x≠0)(hu:coordinate k F=x⁻¹)(P:lZb k F):
  FiniteDimensional k (lx5 (l02 x hx hu P).val) ∧
   l0L (l02 x hx hu P).val=P.val.inertiaDeg (Polynomial k):=by
 let B:=Normalization k F
 let p:=origin k
 let Q:=P.val
 let R:=(Polynomial k) ⧸ p
 let S:=B ⧸ Q
 have:Q.IsPrime:=P.property.1
 have:Q.LiesOver p:=P.property.2
 have:Q.IsMaximal:=Ideal.IsMaximal.of_liesOver_isMaximal Q p
 let:Field R:=Ideal.Quotient.field p
 let:Field S:=Ideal.Quotient.field Q
 let e:S ≃ₐ[k] lx5 (l02 x hx hu P).val:=
  (AlgEquiv.ofBijective (IsScalarTower.toAlgHom k S Q.ResidueField)
   Q.bijective_algebraMap_quotient_residueField).trans (mim x hx hu P)
 have:Module.Finite k R:=Module.Finite.of_surjective
  (l0z (k:=k)).symm.toLinearMap (l0z (k:=k)).symm.surjective
 have:Module.Finite (Polynomial k) S:=Module.Finite.of_surjective
  (IsScalarTower.toAlgHom (Polynomial k) B S).toLinearMap (Ideal.Quotient.mk_surjective (I:=Q))
 have:Module.Finite R S:=Module.Finite.of_restrictScalars_finite (Polynomial k) R S
 have:Module.Finite k S:=Module.Finite.trans R S
 refine⟨Module.Finite.of_surjective e.toLinearMap e.surjective, ?_⟩
 have hrank:Module.finrank k R=1:=
  (l0z (k:=k)).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)
 rw[l0L, ←e.toLinearEquiv.finrank_eq,Ideal.inertiaDeg_eq_of_isMaximal p Q,
  ←Module.finrank_mul_finrank k R S,hrank,one_mul]
end Residues
theorem proof:lY7.c2:=by
 classical
 intro k F _ _ _ x hx hfield hnorm
 let:Algebra (Polynomial k) F:=lZk (k:=k) x⁻¹
 have:IsScalarTower k (Polynomial k) F:=IsScalarTower.of_algebraMap_eq fun a=>by
  change algebraMap k F a=Polynomial.aeval x⁻¹ (Polynomial.C a)
  rw[Polynomial.aeval_C]
 have hu:coordinate k F=x⁻¹:=Polynomial.aeval_X _
 have htr:Transcendental k (coordinate k F):=by
  rw[hu]
  exact fun hi=>hx (IsAlgebraic.inv_iff.mp hi)
 have:FiniteDimensional (lZl (k:=k) (coordinate k F)) F:=by
  rw[hu,lZo]
  exact hfield
 let B:=Normalization k F
 have:Module.Finite (Polynomial k) B:=hnorm
 have:IsDedekindDomain B:=l0u htr
 have:IsFractionRing B F:=l0v htr
 let:Algebra k B:=Algebra.compHom B (algebraMap k (Polynomial k))
 have:IsScalarTower k (Polynomial k) B:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:Module.IsTorsionFree (Polynomial k) B:=l0x htr
 have:Module.Free (Polynomial k) B:=inferInstance
 let e:=Equiv.ofBijective (l02 x hx.ne_zero hu) (l03 x hx.ne_zero hu)
 have hres (P:lZb k F):=
  mil x hx.ne_zero hu P
 have:Fintype (lZc k F x):=Fintype.ofEquiv (lZb k F) e
 let f:=fun v:lYf k F=>l0L v*lVn v.value x
 have hf:Finite (Function.support (fun v:lYf k F=>lVn v.value x)):=by
  change Finite (lZc k F x)
  infer_instance
 refine⟨Set.finite_coe_iff.mp hf, ?_, ?_⟩
 · intro v hv
   obtain⟨P,hP⟩:=e.surjective ⟨v,hv⟩
   have hv':(l02 x hx.ne_zero hu P).val=v:=congrArg Subtype.val hP
   rw[←hv']
   exact(hres P).1
 change finsum f=lSL k x
 calc
  finsum f= ∑ᶠ v:lZc k F x,f v.val:=by
   rw[finsum_subtype_eq_finsum_cond, ←finsum_mem_univ f]
   exact finsum_mem_inter_support_eq' f Set.univ {v | lVn v.value x≠0}
    fun v hv=>iff_of_true (Set.mem_univ _) (fun h=>hv (by simp[f,h]))
  _= ∑ᶠ P:lZb k F,P.val.ramificationIdx (Polynomial k)*P.val.inertiaDeg (Polynomial k):=by
   symm
   apply finsum_eq_of_bijective e e.bijective
   intro P
   change _=l0L (l02 x hx.ne_zero hu P).val *
    lVn (l02 x hx.ne_zero hu P).val.value x
   rw[(hres P).2,l04,mul_comm]
  _=Module.finrank (Polynomial k) B:=by
   rw[finsum_eq_sum_of_fintype,Ideal.sum_ramification_inertia_eq_finrank]
  _=lSL k x:=by
   rw[l0w htr,hu,lZo,lSL,ite_eq_right hx]
end
end lY8
