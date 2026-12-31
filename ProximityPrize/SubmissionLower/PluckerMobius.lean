import ProximityPrize.SubmissionLower.LegacyPart144
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertPolynomial
import ArkLib.ToMathlib.RingTheory.MvPolynomial.MonomialMap
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_PortHighBase
section Merged_PortHighBase
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
section
namespace P0_10_1
noncomputable section
open P0 (K p)
open K1_14 (L liftPoly)
open K1_14_1 Polynomial
open scoped Polynomial
open K1_14_1_1 (blockContribution)
set_option maxHeartbeats 800000 in
theorem crt_lift{h:ℕ}(D:PoleData h):Nonempty (CRTLift D):=by
 choose d N hN using blockContribution D
 exact⟨⟨d,N,fun i=>(hN i).1,fun i=>(hN i).2.1,fun i=>(hN i).2.2.1,
  fun i=>(hN i).2.2.2.1,fun i=>(hN i).2.2.2.2⟩⟩
end
end P0_10_1
end
section
set_option maxSynthPendingDepth 16
namespace P0_10_1
noncomputable section
section
open K1 (I K node)
open K1_14 (L Shape Jet liftPoly jetAt shapeSum)
open K1_14_1 K1_14_1_5 Polynomial
open K1_14_1_2 (span_vanish composed composed_degree specialized_poles composed_contact)
open scoped Polynomial BigOperators
open K1_14_1_5 (finrank_ambient trueWidth trueWidth_eq_add)
private theorem zero_of_poles_and_hits{h A:ℕ}{D:PoleData h}
  (hnode:∀i k,(D.block i).eval (nodeL k)≠0)
  {s:Shape}{W:ℕ}{Q:(Polynomial L)}
  (hdeg:Q.natDegree≤W+(s.B+s.J)*(2*h))
  (hpole:poleProduct D^(s.B+s.J)∣Q)
  (hits:Finset I)(hcard:A≤hits.card)
  (hcontact:∀k∈hits,(Polynomial.X-C (nodeL k))^s.m∣Q)
  (hW:W<s.m*A):Q=0:=by
 by_contra hne
 obtain⟨T,hT⟩:=hpole
 have hTne:T≠0:=by intro he;simp[hT,he] at hne
 have hmonic:(poleProduct D).Monic:=(D.monic 0).mul (D.monic 1)
 have hDdeg:(poleProduct D).natDegree=2*h:=by
  rw[poleProduct,natDegree_mul (D.monic 0).ne_zero (D.monic 1).ne_zero,D.degree,D.degree]
  omega
 have hTdeg:T.natDegree≤W:=by
  rw[hT,natDegree_mul (pow_ne_zero _ hmonic.ne_zero) hTne,natDegree_pow,hDdeg] at hdeg
  omega
 have hroot (k:I):IsCoprime (Polynomial.X-C (nodeL k)) (poleProduct D):=by
  refine(irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
  rw[dvd_iff_isRoot]
  simpa[IsRoot,poleProduct] using mul_ne_zero (hnode 0 k) (hnode 1 k)
 have hcontacts (k:I) (hk:k∈hits):(Polynomial.X-C (nodeL k))^s.m∣T:=
  ((hroot k).pow.dvd_of_dvd_mul_left (hT ▸ hcontact k hk))
 have hinj:Function.Injective nodeL:=(algebraMap K L).injective.comp node.injective
 have hh:=K1_11.eq_zero_of_many_contacts hits nodeL hinj s.m T hcontacts
  (hTdeg.trans_lt (hW.trans_le (Nat.mul_le_mul_left _ hcard)))
 exact hTne hh
theorem contact_vanish{h A:ℕ}{D:PoleData h}(Crt:CRTLift D)(word:I→ L)
  (hnode:∀i k,(D.block i).eval (nodeL k)≠0)
  (z:K)(S:(Polynomial K))(hres:MarkResidues D z S)
  (hdeg:(liftPoly S).natDegree≤131071+h)
  (hits:Finset I)(hcard:A≤hits.card)
  (hhits:∀k∈hits,(liftPoly S).eval (nodeL k)=word k)
  (s:Shape)(W:ℕ)(hW:W<s.m*A)(P:Jet)
  (hP:P∈evaluated Crt word s W):jetAt P z S=0:=by
 apply span_vanish z S _ hP
 intro Q hQ
 obtain⟨⟨ha,hc⟩,hp⟩:=hQ
 exact zero_of_poles_and_hits hnode (composed_degree ha _ _ hdeg)
  (specialized_poles Crt hres hp) hits hcard
  (fun k hk=>composed_contact hc _ _ k (hhits k hk)) hW
theorem ambient_bound{h:ℕ}(hhi:h≤131071)(s:Shape)(W:ℕ)
  (hw:rawWidthCond h s W):
  rawVolumeAt h s W+poleCredit h s≤Module.finrank L (ambient h s W):=by
 rw[finrank_ambient]
 have hsum:shapeSum s (trueWidth h s W) =
   shapeSum s (fun q j=>W+1+j-q*(131071-h)) +
    2*h*shapeSum s (fun q _=>s.B+s.J-q):=by
  unfold shapeSum
  simp only[Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro j hj
  exact trueWidth_eq_add hhi hw (by simpa using hq) (by simpa using hj)
 simp only[hsum,rawVolumeAt,poleCredit,Nat.mul_add,Nat.mul_assoc,Nat.le_refl]
end
section
open K1 (I)
section
open K1_14 (L Shape Jet)
open K1_14_1 Polynomial
open K1_14_1_4 (Bounded forward_apply rawBlock_degree quotient_positions rawOrdinate rawVelocity substitute_C substitute_X)
open scoped Polynomial BigOperators
open K1_14_1_4 (bounded_mono bounded_add bounded_sum bounded_mul bounded_jetConstant bounded_y bounded_v bounded_pow crt_degree ambient_degree)
open K1_14_1_4 (rawPosition specialized_center specialized_leading specialized doubleMap)
private theorem forward_bounded{h}(hpos:0<h)(hh:h≤131070){D:PoleData h}(Crt:CRTLift D)
  {s W P}(hp:P∈ambient h s W):
  Bounded (131071-h) (131071-h-1) (W+(s.B+s.J)*(2*h)) (forward Crt P):=by
 let u:=131071-h
 let v:=u-1
 have huv:v+1=u:=by dsimp[u,v];omega
 have hd:131071+h=2*h+u:=by dsimp[u];omega
 have hy:Bounded u v (2*h+u) (rawOrdinate D Crt):=
  bounded_add (bounded_mul (bounded_jetConstant (rawBlock_degree D).le) (bounded_y u v))
   (bounded_jetConstant ((crt_degree D Crt).trans (by omega)))
 have hv:Bounded u v (2*h+v) (rawVelocity D Crt):=by
  have hh':(rawBlock D).derivative.natDegree≤2*h-1:=
   (natDegree_derivative_le _).trans (by rw[rawBlock_degree])
  refine bounded_add (bounded_add
   (bounded_mul (bounded_jetConstant (rawBlock_degree D).le) (bounded_v u v)) ?_) ?_
  · exact bounded_mono (bounded_mul (bounded_jetConstant hh') (bounded_y u v)) (by omega)
  · exact bounded_jetConstant (((natDegree_derivative_le _).trans
     (Nat.sub_le_sub_right (crt_degree D Crt) 1)).trans (by omega))
 change Bounded u v _ (forward Crt P)
 rw[forward_apply,P.as_sum_support_C_mul_X_pow,map_sum]
 apply bounded_sum
 intro j hj
 rw[map_mul,map_pow,(P.coeff j).as_sum_support_C_mul_X_pow]
 simp only[substitute_C,substitute_X]
 simp only[map_sum,map_mul,map_pow,Finset.sum_mul]
 simp only[coe_eval₂RingHom,eval₂_C,eval₂_X,RingHom.comp_apply]
 apply bounded_sum
 intro i hi
 have hdeg:=ambient_degree hp (mem_support_iff.mp hi)
 have hw:((P.coeff j).coeff i).natDegree+(2*h+u)*i+(2*h+v)*j ≤
   W+(s.B+s.J)*(2*h):=by
  have hjmul:j*(2*h+u)=(2*h+v)*j+j:=by
   rw[show 2*h+u=(2*h+v)+1 by omega,Nat.mul_add,Nat.mul_one,Nat.mul_comm j (2*h+v)]
  rw[hd,Nat.add_mul,hjmul,Nat.mul_comm i (2*h+u)] at hdeg
  omega
 apply bounded_mono (bounded_mul (bounded_mul ?_ (bounded_pow hy i)) (bounded_pow hv j)) hw
 exact bounded_jetConstant natDegree_map_le
theorem rawPosition_zero{h}(hpos:0<h)(hh:h≤131070){D:PoleData h}(Crt:CRTLift D)
  (word:I→ L) {s W P}(hP:P∈evaluated Crt word s W)(j i:ℕ)
  (hw:W<(131071-h)*i+(131071-h-1)*j):rawPosition Crt j i P=0:=by
 have hsub:evaluated Crt word s W≤LinearMap.ker (rawPosition Crt j i):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨A,hA,rfl⟩
  apply LinearMap.mem_ker.mpr
  rcases hA.2 with ⟨Q,hQ⟩
  have hz:=quotient_positions s W (forward_bounded hpos hh Crt hA.1.1) hQ j i hw
  change ((specialized Crt (centerEval A)).coeff j).coeff i=0
  rw[specialized_center,hQ]
  simp only[map_mul,doubleMap,coe_mapRingHom,Polynomial.map_C,jetConstant,
   RingHom.comp_apply,coeff_C_mul,coeff_map,hz,map_zero,mul_zero]
 exact LinearMap.mem_ker.mp (hsub hP)
theorem leading_bound{h:ℕ}(hl:0<h)(hh:h≤131070)
  {D:PoleData h}(Crt:CRTLift D)(word:I→ L)(s:Shape)(W:ℕ)
  (P:Jet)(hP:P∈evaluated Crt word s W)(hn:P≠0):
  (P.leadingCoeff.natDegree+P.natDegree)*(131071-h)≤W+P.natDegree:=by
 let j:=P.natDegree
 let i:=P.leadingCoeff.natDegree
 change (i+j)*(131071-h)≤W+j
 have huv:131071-h=(131071-h-1)+1:=by omega
 have he:(i+j)*(131071-h)=(131071-h)*i+(131071-h-1)*j+j:=by
  have hj:j*(131071-h)=(131071-h-1)*j+j:=by
   calc
    j*(131071-h)=j*((131071-h-1)+1):=congrArg (j*·) huv
    _=(131071-h-1)*j+j:=by ring
  rw[Nat.add_mul,hj,Nat.mul_comm i]
  omega
 rw[he]
 by_contra! hw
 have hz:=rawPosition_zero hl hh Crt word hP j i (by omega)
 obtain⟨hj,hi,hn'⟩:=specialized_leading Crt hn
 change ((specialized Crt P).coeff j).coeff i=0 at hz
 have hj':(specialized Crt P).natDegree=j:=hj
 have hi':(specialized Crt P).leadingCoeff.natDegree=i:=hi
 rw[←hj',coeff_natDegree, ←hi',coeff_natDegree] at hz
 exact(leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn')) hz
end
section
open K1_14 (L FX Shape Jet shapeSum triangle seedHasse)
open K1_14_1 K1_14_1_3 Polynomial
open scoped Polynomial BigOperators
open K1_14_1_6 (Low localSpan generators nodeMap localSpan_finrank)
open K1_14_1_3 (evaluatedHasse evaluatedHasse_eq centerEval_clear)
theorem physical_bound(h:ℕ)(word:I→ L)(s:Shape)(W:ℕ):
  Module.finrank L (ambient h s W) ≤
   physicalDebit s+Module.finrank L (contacted h word s W):=by
 classical
 by_cases hzero:Module.finrank L (ambient h s W)=0
 · simp[hzero]
 have:Module.Finite L (ambient h s W):=
  Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hzero)
 have:Module.Finite L (localSpan s):=
  Module.Finite.span_of_finite L (Set.finite_range (generators s))
 let f:ambient h s W →ₗ[L] (I→localSpan s):=
  LinearMap.pi (K1_14_1_6.nodeMap h word s W)
 let g:LinearMap.ker f →ₗ[L] contacted h word s W:=
  LinearMap.codRestrict (contacted h word s W)
   ((ambient h s W).subtype.comp (LinearMap.ker f).subtype) (by
    intro P
    refine⟨P.val.property, ?_⟩
    intro i a b j e hab
    have hz:=LinearMap.mem_ker.mp P.property
    exact congrArg (fun z:I→localSpan s=>(z i).val (Low.mk j b a e hab)) hz)
 have hg:Function.Injective g:=by
  intro P Q hPQ
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun R:contacted h word s W=>R.val) hPQ
 have hle:contacted h word s W≤ambient h s W:=inf_le_left
 have:Module.Finite L (contacted h word s W):=
  Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
 have hker:=LinearMap.finrank_le_finrank_of_injective hg
 have hnull:=f.finrank_range_add_finrank_ker
 have htarget:Module.finrank L (I→localSpan s)≤physicalDebit s:=by
  rw[Module.finrank_pi_fintype]
  calc
   (∑_:I,Module.finrank L (localSpan s)) ≤
     ∑_:I,(shapeSum s (fun q k=>s.m+min q s.J-(q+2*k)))*triangle s.U:=
    Finset.sum_le_sum (fun _ _=>localSpan_finrank s)
   _=physicalDebit s:=by
    rw[Finset.sum_const,Finset.card_univ,ProximityPrize.Benchmark.IRSProfile.card_index,
     smul_eq_mul,physicalDebit]
    ac_rfl
 have hrange:=(LinearMap.range f).finrank_le.trans htarget
 omega
theorem evaluated_shift{h:ℕ}{D:PoleData h}(Crt:CRTLift D)(word:I→ L)
  {s:Shape}{W:ℕ}{P:Jet}(hP:P∈evaluated Crt word s W)(i:Fin 2)(r:ℕ):
  seedHasse i r P∈evaluated Crt word s (W+2*h*r):=by
 let target:=evaluated Crt word s (W+2*h*r)
 have hsub:evaluated Crt word s W≤target.comap (evaluatedHasse i r):=
  Submodule.span_le.mpr (by
   rintro _ ⟨Q,hQ,rfl⟩
   change evaluatedHasse i r (centerEval Q)∈target
   have hmem:cleared D i r Q∈complete Crt word s (W+2*h*r):=
    ⟨⟨ambient_cleared D hQ.1.1 i r,K1_14_1_3_1.proof h D word s Q hQ.1.2 i r⟩,
     K1_14_1_3_2.proof h D Crt s Q hQ.2 i r⟩
   have he:centerEval (cleared D i r Q)∈target:=
    Submodule.subset_span ⟨cleared D i r Q,hmem,rfl⟩
   rw[centerEval_clear] at he
   have hn:algebraMap (Polynomial L) FX (D.block i^(2*r))≠0:=by
    rw[←map_zero (algebraMap (Polynomial L) FX)]
    exact(IsFractionRing.injective (Polynomial L) FX).ne (pow_ne_zero (2*r) (D.monic i).ne_zero)
   exact(target.smul_mem_iff hn).mp he)
 rw[←evaluatedHasse_eq]
 exact hsub hP
end
end
end
end P0_10_1
section
namespace P0_10_1_1
noncomputable section
open K1_14 K1_14_1 K1_14_1_7 K1_14_1_7_3 Polynomial
open scoped BigOperators Polynomial
open K1_14_1_7_3 (generic_den generic_centre)
theorem regular_deformation{h:ℕ}(hh:0<h)(hp:h<K1.p)
  (D:PoleData h)(Crt:CRTLift D):Nonempty (RegularDeformation D Crt):=by
 let B:∀i,BlockLift D Crt i:=blockLift hh D Crt
 let den:=(B 0).den*(B 1).den
 let num:=C (B 1).den*(B 0).num+C (B 0).den*(B 1).num
 have hden:specialSeed den≠0:=by
  dsimp only[den]
  rw[map_mul]
  exact mul_ne_zero (B 0).specialDen (B 1).specialDen
 have hmonic:(movingProduct D).Monic:=
  (movingBlock_degree hh D 0).monic.mul (movingBlock_degree hh D 1).monic
 refine⟨⟨movingProduct D,num,den,hmonic, ?_,hden, ?_,generic_den hden, ?_⟩⟩
 · rw[movingProduct,Polynomial.map_mul,movingBlock_spec,movingBlock_spec,poleProduct]
 · dsimp only[num,den]
   rw[liftAt_add _ _ _ _ _ (B 0).specialDen (B 1).specialDen,
    (B 0).specialLift,(B 1).specialLift,crtPolynomial,Fin.sum_univ_two]
 · apply simplePoles hh hp D _
   intro i α hr hb
   dsimp only[num,den]
   rw[liftAt_add _ _ _ _ _ (generic_den (B 0).specialDen) (generic_den (B 1).specialDen)]
   simpa only[Fin.sum_univ_two] using generic_centre B i α hr hb
end
end P0_10_1_1
end
end
end
section
namespace P0_10_5
open K1_14 (Shape slots triangle)
open Finset
open scoped BigOperators
structure Row where
 ok:Bool
 base:ℤ
 slope:ℤ
def Row.add(x y:Row):Row:=⟨x.ok && y.ok,x.base+y.base,x.slope+y.slope⟩
def scan(f:ℕ→Row)(a:ℕ):ℕ→Row
 | 0=>⟨true,0,0⟩
 | n+1=>(scan f a n).add (f (a+n))
theorem scan_sum(f:ℕ→Row)(a n:ℕ)(slope:Bool):
  (if slope then (scan f a n).slope else (scan f a n).base) =
   ∑i∈range n,if slope then (f (a+i)).slope else (f (a+i)).base:=by
 cases slope<;>induction n with
 | zero=>simp[scan]
 | succ n ih=>simp_all only[scan,Row.add,Bool.false_eq_true,ite_false,ite_true,
   sum_range_succ]
end P0_10_5
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 600000
namespace K1_14_2_2_2_5_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2_2_5
open K1_14_3_2 (ProperPair)
theorem properPair_height{P Q:Jet}(h:ProperPair P Q)
  (I:Ideal Jet)[I.IsPrime](hP:P∈I)(hQ:Q∈I):2≤I.height:=by
 have hne:I≠ ⊥ := fun e=>h.left_ne (by simpa[e] using hP)
 obtain⟨D,hD,hp⟩:=Ideal.IsPrime.exists_mem_prime_of_ne_bot ‹I.IsPrime› hne
 let J:Ideal Jet:=Ideal.span {D}
 have:J.IsPrime:=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
 have hJ₀:J≠ ⊥ := fun e=>hp.ne_zero (Ideal.span_singleton_eq_bot.mp e)
 have hJ₁:1≤J.height:=
  Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hJ₀)
 have hJI:J<I:=by
  refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem I).mpr hD) ?_
  intro e
  exact h.no_common D hp.irreducible
   (Ideal.mem_span_singleton.mp (e ▸ hP:P∈J))
   (Ideal.mem_span_singleton.mp (e ▸ hQ:Q∈J))
 calc
  2=1+1:=by decide
  _≤J.height+1:=add_le_add hJ₁ le_rfl
  _≤I.height:=Ideal.height_add_one_le_of_lt_of_isPrime hJI
end
end K1_14_2_2_2_5_1
end
end Merged_PortHighBase
end Merged_PortHighBase
end

section Merged_FrontBranch3
section Merged_PortLow4
set_option autoImplicit true
section
namespace P0_9_4
noncomputable section
open Polynomial K1 K1_13 FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators
set_option maxRecDepth 12000
def line(Q:Row 3)(T U:(Polynomial Geom)):Polynomial (Polynomial Geom):=
 MvPolynomial.eval₂ Polynomial.C
  (fun i=>Polynomial.C (jet T i)+Polynomial.C (jet U i)*Polynomial.X) Q
theorem eval_line(Q:Row 3)(T U:(Polynomial Geom))(c:Geom):
  (line Q T U).eval (Polynomial.C c)=atJet Q (T+c•U):=by
 change (evalRingHom (Polynomial.C c))
  (MvPolynomial.eval₂ Polynomial.C
   (fun i=>Polynomial.C (jet T i)+Polynomial.C (jet U i)*Polynomial.X) Q)=_
 rw[MvPolynomial.hom_eval₂]
 have hC:(evalRingHom (C c)).comp C=RingHom.id (Polynomial Geom):=RingHom.ext fun p=>by simp
 rw[hC]
 change MvPolynomial.eval _ Q=MvPolynomial.eval (jet (T+c•U)) Q
 have heq:(fun i:Fin 3=>(evalRingHom (C c))
   (Polynomial.C (jet T i)+Polynomial.C (jet U i)*Polynomial.X)) =
   jet (T+c•U):=by
  funext i
  simp only[coe_evalRingHom,eval_mul,eval_C,eval_X,jet,map_add]
  rw[(hasseDeriv i.val).map_smul,Algebra.smul_def,algebraMap_eq,mul_comm]
 rw[heq]
private theorem swapped_coeff(F:Polynomial (Polynomial Geom))(i j:ℕ):
  ((Bivariate.swap F).coeff i).coeff j=(F.coeff j).coeff i:=by
 induction F using Polynomial.induction_on' with
 | add P Q hp hq=>simp[hp,hq]
 | monomial n P=>
  induction P using Polynomial.induction_on' with
  | add P Q hp hq=>simp only[map_add,Polynomial.coeff_add,hp,hq]
  | monomial m c=>
   rw[Bivariate.swap_monomial_monomial]
   by_cases hi:m=i<;>by_cases hj:n=j<;>simp[Polynomial.coeff_monomial,hi,hj]
theorem coeff_contact(F:Polynomial (Polynomial Geom))(x:Geom)(r:ℕ)
  (h:∀c:Geom,(Polynomial.X-C x)^r∣F.eval (C c))(j:ℕ):
  (Polynomial.X-C x)^r∣F.coeff j:=by
 let f:(Polynomial Geom) →+* (Polynomial Geom):=(taylorAlgHom x).toRingHom
 let A:=F.map f
 have heval (c:Geom):A.eval (C c)=taylor x (F.eval (C c)):=by
  change (F.map f).eval (C c)=f (F.eval (C c))
  have hC:f (C c)=C c:=taylor_C _ _
  rw[←hC,eval_map,eval₂_at_apply]
  rw[hC]
 have hzero (i:ℕ) (hi:i<r):(Bivariate.swap A).coeff i=0:=by
  apply eq_zero_of_infinite_isRoot
  have hz (c:Geom):((Bivariate.swap A).coeff i).eval c=0:=by
   have hs:(Bivariate.swap A).map (evalRingHom c)=A.eval (C c):=by
    simpa[Polynomial.aeval_def] using (Bivariate.aveal_eq_map_swap c A).symm
   change evalRingHom c ((Bivariate.swap A).coeff i)=0
   rw[←Polynomial.coeff_map,hs,heval]
   exact X_pow_dvd_iff.mp ((X_pow_dvd_taylor_iff_X_sub_C_pow_dvd _ _ _).mpr (h c)) i hi
  simpa[IsRoot,hz] using (Set.infinite_univ:(Set.univ:Set Geom).Infinite)
 apply(X_pow_dvd_taylor_iff_X_sub_C_pow_dvd _ _ _).mp
 apply X_pow_dvd_iff.mpr
 intro i hi
 change (f (F.coeff j)).coeff i=0
 rw[←Polynomial.coeff_map, ←swapped_coeff,hzero i hi,Polynomial.coeff_zero]
private theorem exists_direction(L:(Polynomial Geom))(x:Geom)(hx:L.eval x≠0)
  (v:Fin 3→Geom):
  ∃V:(Polynomial Geom),V.natDegree≤2∧ ∀i:Fin 3,(jet (L*V) i).eval x=v i:=by
 classical
 let B:=(Polynomial.X-C x)^3
 have hB:B.Monic:=(monic_X_sub_C x).pow _
 have hdeg:B.natDegree=3:=by simp[B,natDegree_pow]
 have hcop:IsCoprime L B:=by
  apply(irreducible_X_sub_C x).coprime_pow_of_not_dvd
  simpa[dvd_iff_isRoot,IsRoot] using hx
 obtain⟨a,b,hab⟩:=hcop
 let F:=taylor (-x) (ofFn 3 v)
 let V:=(a*F) %ₘ B
 have hdiv:B∣L*V-F:=by
  refine⟨-(b*F+L*((a*F) /ₘ B)), ?_⟩
  dsimp only[V]
  rw[modByMonic_eq_sub_mul_div]
  linear_combination F*hab
 have hjet:=(X_sub_C_pow_dvd_iff_hasseDeriv_eval_eq_zero (L*V-F) x 3).mp hdiv
 refine⟨V, ?_,fun i=> ?_⟩
 · have hne:B≠1:=by
    intro h
    rw[h,natDegree_one] at hdeg
    omega
   have hsmall:=natDegree_modByMonic_lt (a*F) hB hne
   rw[hdeg] at hsmall
   exact Nat.le_of_lt_succ hsmall
 · have h:=hjet i.val i.isLt
   rw[map_sub,eval_sub,sub_eq_zero] at h
   change (hasseDeriv i.val (L*V)).eval x=v i
   rw[h, ←taylor_coeff,show F=taylor (-x) (ofFn 3 v) from rfl,taylor_taylor,
    add_neg_cancel,taylor_zero,ofFn_coeff_eq_val_of_lt v i.isLt]
private theorem coeff_line_through_zero(P:MvPolynomial (Fin 3) Geom)(v:Fin 3→Geom)(j:ℕ):
  (MvPolynomial.eval₂ Polynomial.C (fun i=>Polynomial.C (v i)*Polynomial.X) P).coeff j =
   MvPolynomial.eval v (MvPolynomial.homogeneousComponent j P):=by
 classical
 rw[MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff,MvPolynomial.homogeneousComponent_apply]
 change _=MvPolynomial.eval₂Hom (RingHom.id _) v _
 rw[map_sum,Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro m _
 rw[MvPolynomial.eval₂Hom_monomial]
 simp only[Finsupp.prod,mul_pow,Finset.prod_mul_distrib, ←map_pow (Polynomial.C (R:=Geom)),
  ←map_prod (Polynomial.C (R:=Geom)), ←map_mul (Polynomial.C (R:=Geom)), ←mul_assoc,Finset.prod_pow_eq_pow_sum,
  Polynomial.coeff_C_mul_X_pow,RingHom.id_apply,Finsupp.degree_apply]
 split_ifs<;>simp_all
private theorem line_at_abscissa(P:Row 3)(S U:(Polynomial Geom))(x:Geom):
  (line P S U).map (evalRingHom x) =
   MvPolynomial.eval₂ Polynomial.C (fun i:Fin 3=>Polynomial.C ((jet U i).eval x) *
    Polynomial.X) (MvPolynomial.map (evalRingHom x) (shiftJet P S)):=by
 let f:=evalRingHom x
 let g (i:Fin 3):(Polynomial Geom):=Polynomial.C (f (jet U i))*Polynomial.X
 change (mapRingHom f) (MvPolynomial.eval₂ Polynomial.C
  (fun i:Fin 3=>Polynomial.C (jet S i)+Polynomial.C (jet U i)*Polynomial.X) P) =
  MvPolynomial.eval₂Hom Polynomial.C g
   (MvPolynomial.map f (MvPolynomial.eval₂ MvPolynomial.C
    (fun i=>MvPolynomial.X i+MvPolynomial.C (jet S i)) P))
 rw[MvPolynomial.hom_eval₂,MvPolynomial.eval₂Hom_map_hom]
 change _=MvPolynomial.eval₂Hom (Polynomial.C.comp f) g
  (MvPolynomial.eval₂Hom MvPolynomial.C
   (fun i=>MvPolynomial.X i+MvPolynomial.C (jet S i)) P)
 rw[MvPolynomial.map_eval₂Hom]
 have hl:(mapRingHom f).comp Polynomial.C=Polynomial.C.comp f:=RingHom.ext fun p=>by simp
 have hr:(MvPolynomial.eval₂Hom (Polynomial.C.comp f) g).comp MvPolynomial.C =
   Polynomial.C.comp f:=RingHom.ext fun p=>by simp
 rw[hl,hr]
 congr 1
 funext i
 simp[g,add_comm]
theorem order_of_locator_lines(P:Row 3)(S L:(Polynomial Geom))(hL:L≠0)(d:ℕ)
  (h:∀(V:(Polynomial Geom)),V.natDegree≤2→ ∀j<d,(line P S (L*V)).coeff j=0):
  OrderAt P S d:=by
 intro m hm
 change d≤ m.degree
 by_contra! hlt
 have hz (x:Geom) (hx:L.eval x≠0):((shiftJet P S).coeff m).eval x=0:=by
  let A:=MvPolynomial.map (evalRingHom x) (shiftJet P S)
  let Q:=MvPolynomial.homogeneousComponent m.degree A
  have hQ:Q=0:=by
   apply(MvPolynomial.homogeneousComponent_isHomogeneous _ _).eq_zero_of_forall_eval_eq_zero
   intro v
   obtain⟨V,hV,hv⟩:=exists_direction L x hx v
   have heval:=congrArg (evalRingHom x) (h V hV m.degree hlt)
   rw[map_zero, ←Polynomial.coeff_map,line_at_abscissa] at heval
   let along (u:Fin 3→Geom):=
    (MvPolynomial.eval₂ Polynomial.C (fun i=>Polynomial.C (u i)*Polynomial.X) A).coeff
     m.degree
   have hdir:=congrArg along (funext hv)
   have hvanish:along v=0:=hdir.symm.trans heval
   simpa only[along,coeff_line_through_zero] using hvanish
  have hcoeff:=congrArg (fun F:MvPolynomial (Fin 3) Geom=>F.coeff m) hQ
  simpa[Q,MvPolynomial.coeff_homogeneousComponent,A,MvPolynomial.coeff_map]
   using hcoeff
 have hzero:(shiftJet P S).coeff m=0:=by
  apply eq_zero_of_infinite_isRoot
  refine(finite_setOfPred_isRoot hL).infinite_compl.mono ?_
  intro x hx
  exact hz x hx
 exact MvPolynomial.mem_support_iff.mp hm hzero
end
end P0_9_4
end
end Merged_PortLow4
end Merged_FrontBranch3
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
namespace Koala6971.Order2
noncomputable section
open K1 (I K p node)
open K1_14 (L FX Seeds Shape Jet Equation liftPoly triangle)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct crtPolynomial rawBlock seedWeight nodeL seedPair MarkResidues residueAt genericCoefficients otherBlock)
open Polynomial MvPolynomial
open scoped Polynomial BigOperators
abbrev Source2:=MvPolynomial (Fin 3) (Polynomial SeedPoly)
abbrev RawSource2:=MvPolynomial (Fin 3) (Polynomial SeedField)
abbrev TrueSource2(F:Type) [CommSemiring F]:=
 MvPolynomial (Fin 3) (Polynomial (K1_14_1_7.Seed F))
abbrev JetPolys2(R:Type) [CommSemiring R]:=MvPolynomial (Fin 3) (Polynomial R)
def hasse2{R:Type*} [CommSemiring R](f:Polynomial R):Polynomial R:=
 Polynomial.hasseDeriv 2 f
theorem hasse2_add{R:Type*} [CommSemiring R](f g:Polynomial R):
  hasse2 (f+g)=hasse2 f+hasse2 g:=
 map_add (Polynomial.hasseDeriv 2) f g
theorem hasse2_C{R:Type*} [CommSemiring R](a:R):
  hasse2 (Polynomial.C a)=0:=by
 unfold hasse2
 ext n
 rw[Polynomial.hasseDeriv_coeff,Polynomial.coeff_zero,Polynomial.coeff_C]
 have hne:n+2≠0:=by omega
 simp[hne]
theorem hasse2_X{R:Type*} [CommSemiring R]:
  hasse2 (Polynomial.X (R:=R))=0:=by
 unfold hasse2
 ext n
 rw[Polynomial.hasseDeriv_coeff,Polynomial.coeff_zero,Polynomial.coeff_X]
 have hne:n+2≠1:=by omega
 simp[hne]
theorem hasse2_mul{R:Type*} [CommSemiring R](f g:Polynomial R):
  hasse2 (f*g)=f*hasse2 g+f.derivative*g.derivative+hasse2 f*g:=by
 unfold hasse2
 rw[Polynomial.hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceSub,
  Polynomial.hasseDeriv_zero,Polynomial.hasseDeriv_one,LinearMap.id_apply]
theorem hasse2_map{R S:Type*} [CommSemiring R][CommSemiring S](φ:R →+* S)
  (f:Polynomial R):
  hasse2 (f.map φ)=(hasse2 f).map φ:=by
 unfold hasse2
 ext n
 simp[Polynomial.hasseDeriv_coeff,Polynomial.coeff_map]
def grade2(e:Fin 3 →₀ ℕ):ℕ:=e 0+e 1+e 2
def jetOrder2(e:Fin 3 →₀ ℕ):ℕ:=e 1+2*e 2
def coeffAt2(P:Source2)(e:Fin 3 →₀ ℕ)(a:ℕ)(u:Fin 2 →₀ ℕ):L:=
 ((P.coeff e).coeff a).coeff u
theorem coeffAt2_zero(e:Fin 3 →₀ ℕ)(a:ℕ)(u:Fin 2 →₀ ℕ):
  coeffAt2 0 e a u=0:=by
 simp[coeffAt2]
theorem coeffAt2_add(P Q:Source2)(e:Fin 3 →₀ ℕ)(a:ℕ)(u:Fin 2 →₀ ℕ):
  coeffAt2 (P+Q) e a u=coeffAt2 P e a u+coeffAt2 Q e a u:=by
 simp[coeffAt2]
theorem coeffAt2_smul(b:L)(P:Source2)(e:Fin 3 →₀ ℕ)(a:ℕ)(u:Fin 2 →₀ ℕ):
  coeffAt2 (b•P) e a u=b*coeffAt2 P e a u:=by
 simp[coeffAt2,smul_eq_mul]
def forward2Raw{R:Type*} [CommRing R](H lift:Polynomial R):
  MvPolynomial (Fin 3) (Polynomial R) →ₐ[Polynomial R] MvPolynomial (Fin 3) (Polynomial R):=
 MvPolynomial.aeval
  ![MvPolynomial.C H*MvPolynomial.X 0+MvPolynomial.C lift,
   MvPolynomial.C H*MvPolynomial.X 1+MvPolynomial.C H.derivative*MvPolynomial.X 0 +
    MvPolynomial.C lift.derivative,
   MvPolynomial.C H*MvPolynomial.X 2+MvPolynomial.C H.derivative*MvPolynomial.X 1 +
    MvPolynomial.C (hasse2 H)*MvPolynomial.X 0+MvPolynomial.C (hasse2 lift)]
def atPhysical2(x r:L):Source2 →ₐ[L] Source2:=
 let base:Polynomial SeedPoly →ₐ[L] Polynomial SeedPoly:=
  Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
   (Polynomial.X (R:=SeedPoly)+Polynomial.C (MvPolynomial.C x))
   (fun _=>Commute.all _ _)
 let ev:Source2 →ₐ[Polynomial SeedPoly] Source2:=
  MvPolynomial.aeval
   ![MvPolynomial.C (Polynomial.C (MvPolynomial.C r))+MvPolynomial.X 0 +
     MvPolynomial.C (Polynomial.X (R:=SeedPoly))*MvPolynomial.X 1 -
     MvPolynomial.C ((Polynomial.X (R:=SeedPoly))^2)*MvPolynomial.X 2,
    MvPolynomial.X 1,
    MvPolynomial.X 2]
 (ev.restrictScalars L).comp (MvPolynomial.mapAlgHom (R:=L) base)
def physical2(word:I→ L)(m:ℕ):Submodule L Source2 where
 carrier:={P | ∀i e a u,a+3*e 0< m →
  coeffAt2 (atPhysical2 (nodeL i) (word i) P) e a u=0}
 zero_mem':=by intro _ _ _ _ _;simp[coeffAt2]
 add_mem':=by
  intro P Q hP hQ i e a u hlt
  rw[map_add,coeffAt2_add,hP i e a u hlt,hQ i e a u hlt,add_zero]
 smul_mem':=by
  intro b P hP i e a u hlt
  rw[map_smul,coeffAt2_smul,hP i e a u hlt,mul_zero]
def evalSeedAt(z:K):SeedPoly →+* L:=
 (MvPolynomial.aeval (R:=L) (seedPair z)).toRingHom
def evalAt2(P:Source2)(z:K)(S:Polynomial K):Polynomial L:=
 let base:Polynomial SeedPoly →+* Polynomial L:=Polynomial.mapRingHom (evalSeedAt z)
 let sL:=liftPoly S
 MvPolynomial.eval₂Hom base ![sL,sL.derivative,hasse2 sL] P
theorem evalAt2_add(P Q:Source2)(z:K)(S:Polynomial K):
  evalAt2 (P+Q) z S=evalAt2 P z S+evalAt2 Q z S:=
 map_add _ P Q
theorem evalAt2_mul(P Q:Source2)(z:K)(S:Polynomial K):
  evalAt2 (P*Q) z S=evalAt2 P z S*evalAt2 Q z S:=
 map_mul _ P Q
theorem evalAt2_C(f:Polynomial SeedPoly)(z:K)(S:Polynomial K):
  evalAt2 (MvPolynomial.C f) z S=f.map (evalSeedAt z):=by
 simp[evalAt2]
theorem cubic_remainder_dvd(f:Polynomial L)(x r:L)(hval:f.eval x=r):
  (Polynomial.X-Polynomial.C x)^3 ∣
   f-Polynomial.C r-(Polynomial.X-Polynomial.C x)*f.derivative +
    (Polynomial.X-Polynomial.C x)^2*hasse2 f:=by
 let g:=f-Polynomial.C r-(Polynomial.X-Polynomial.C x)*f.derivative +
  (Polynomial.X-Polynomial.C x)^2*hasse2 f
 change (Polynomial.X-Polynomial.C x)^3∣g
 have hderiv:Polynomial.taylorAlgHom x f.derivative=(Polynomial.taylorAlgHom x f).derivative:=by
  ext n
  change (Polynomial.taylor x f.derivative).coeff n=(Polynomial.taylor x f).derivative.coeff n
  rw[Polynomial.taylor_coeff,Polynomial.coeff_derivative,Polynomial.taylor_coeff]
  have h1:Polynomial.hasseDeriv n f.derivative =
    ((n+1:ℕ):L)•Polynomial.hasseDeriv (n+1) f:=by
   ext k
   rw[Polynomial.hasseDeriv_coeff,AddMonoidAlgebra.coeff_smul_apply,Polynomial.hasseDeriv_coeff,
    Polynomial.coeff_derivative,smul_eq_mul]
   have hch:(k+n).choose n*(k+n+1)=(n+1)*(k+(n+1)).choose (n+1):=by
    have h:=Nat.choose_mul (n:=k+n+1) (k:=n+1) (s:=1) (by omega)
    simp only[Nat.choose_one_right,Nat.add_sub_cancel] at h
    have hadd:k+(n+1)=k+n+1:=by omega
    rw[hadd]
    linarith
   have hchL:(((k+n).choose n:L)*((k+n+1:ℕ):L)) =
     (((n+1:ℕ):L)*((k+(n+1)).choose (n+1):L)):=by
    rw[←Nat.cast_mul, ←Nat.cast_mul,hch]
   have hidx:k+(n+1)=k+n+1:=by omega
   rw[hidx] at hchL ⊢
   push_cast at hchL ⊢
   linear_combination hchL*f.coeff (k+n+1)
  rw[h1,Polynomial.eval_smul,smul_eq_mul]
  push_cast;ring
 have hh2:Polynomial.taylorAlgHom x (hasse2 f)=hasse2 (Polynomial.taylorAlgHom x f):=by
  ext n
  change (Polynomial.taylor x (hasse2 f)).coeff n=(hasse2 (Polynomial.taylor x f)).coeff n
  rw[Polynomial.taylor_coeff,hasse2,hasse2,Polynomial.hasseDeriv_coeff,Polynomial.taylor_coeff]
  have hcomp:Polynomial.hasseDeriv n (Polynomial.hasseDeriv 2 f) =
    (((n+2).choose 2:ℕ):L)•Polynomial.hasseDeriv (n+2) f:=by
   ext k
   simp only[Polynomial.hasseDeriv_coeff,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
   have hch:(k+n).choose n*(k+n+2).choose 2 =
     (n+2).choose 2*(k+(n+2)).choose (n+2):=by
    have hmul:=Nat.choose_mul (n:=k+n+2) (k:=n+2) (s:=2) (by omega)
    have hsub:k+n+2-2=k+n:=by omega
    have hsub2:n+2-2=n:=by omega
    rw[hsub,hsub2] at hmul
    have hadd:k+(n+2)=k+n+2:=by omega
    rw[hadd]
    linarith
   have hchL:(((k+n).choose n:L)*((k+n+2).choose 2:L)) =
     (((n+2).choose 2:L)*((k+(n+2)).choose (n+2):L)):=by
    rw[←Nat.cast_mul, ←Nat.cast_mul,hch]
   have hadd:k+n+2=k+(n+2):=by omega
   rw[hadd] at hchL ⊢
   linear_combination hchL*f.coeff (k+(n+2))
  rw[hcomp,Polynomial.eval_smul,smul_eq_mul]
 have hshift:Polynomial.taylorAlgHom x g =
   Polynomial.taylorAlgHom x f-Polynomial.C r -
    Polynomial.X*(Polynomial.taylorAlgHom x f).derivative +
    Polynomial.X^2*hasse2 (Polynomial.taylorAlgHom x f):=by
  simp only[g,map_add,map_sub,map_mul,map_pow,hderiv,hh2]
  have hC:Polynomial.taylorAlgHom x (Polynomial.C r)=Polynomial.C r:=Polynomial.taylor_C x r
  have hCx:Polynomial.taylorAlgHom x (Polynomial.C x)=Polynomial.C x:=Polynomial.taylor_C x x
  have hX:Polynomial.taylorAlgHom x Polynomial.X=Polynomial.X+Polynomial.C x:=Polynomial.taylor_X x
  rw[hC,hCx,hX,add_sub_cancel_right]
 have hX3:Polynomial.X^3∣Polynomial.taylorAlgHom x g:=by
  rw[Polynomial.X_pow_dvd_iff]
  intro d hd
  rw[hshift]
  let t:=Polynomial.taylorAlgHom x f
  have ht0:t.coeff 0=r:=by
   change (Polynomial.taylor x f).coeff 0=r
   rw[Polynomial.taylor_coeff_zero,hval]
  have hd_cases:d=0∨d=1∨d=2:=by omega
  rcases hd_cases with rfl | rfl | rfl
  · simp only[Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_zero,
     Polynomial.coeff_X_mul_zero]
    have hsq:(Polynomial.X^2*hasse2 t).coeff 0=0:=by
     rw[Polynomial.coeff_X_pow_mul'];simp
    change t.coeff 0-r-0+(Polynomial.X^2*hasse2 t).coeff 0=0
    rw[ht0,hsq];ring
  · simp only[Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C,
     Polynomial.coeff_X_mul,Polynomial.coeff_derivative]
    have hsq:(Polynomial.X^2*hasse2 t).coeff 1=0:=by
     rw[Polynomial.coeff_X_pow_mul']
     simp
    change t.coeff 1-0-(t.coeff (0+1)*((0:ℕ)+1:L))+(Polynomial.X^2*hasse2 t).coeff 1=0
    rw[hsq]
    simp
  · simp only[Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C,
     Polynomial.coeff_X_mul,Polynomial.coeff_derivative]
    have hsq:(Polynomial.X^2*hasse2 t).coeff 2=(hasse2 t).coeff 0:=by
     simpa using Polynomial.coeff_X_pow_mul (hasse2 t) 2 0
    change t.coeff 2-0-(t.coeff (1+1)*((1:ℕ)+1:L))+(Polynomial.X^2*hasse2 t).coeff 2=0
    rw[hsq,hasse2,Polynomial.hasseDeriv_coeff]
    norm_num
    ring
 obtain⟨q,hq⟩:=hX3
 refine⟨Polynomial.taylorAlgHom (-x) q, ?_⟩
 have hback:=congrArg (Polynomial.taylorAlgHom (-x)) hq
 have hcancel:Polynomial.taylorAlgHom (-x) (Polynomial.taylorAlgHom x g)=g:=by
  change Polynomial.taylor (-x) (Polynomial.taylor x g)=g
  rw[Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero]
 rw[hcancel,map_mul,map_pow] at hback
 have hXneg:Polynomial.taylorAlgHom (-x) Polynomial.X=Polynomial.X-Polynomial.C x:=by
  change Polynomial.taylor (-x) Polynomial.X=_
  rw[Polynomial.taylor_X,map_neg,sub_eq_add_neg]
 rw[hXneg] at hback
 exact hback
def mapPolyCoeffFun(f:SeedPoly →ₗ[L] SeedPoly)(p:Polynomial SeedPoly):Polynomial SeedPoly:=
 ∑a∈p.support,Polynomial.monomial a (f (p.coeff a))
theorem coeff_mapPolyCoeffFun(f:SeedPoly →ₗ[L] SeedPoly)(p:Polynomial SeedPoly)(a:ℕ):
  (mapPolyCoeffFun f p).coeff a=f (p.coeff a):=by
 unfold mapPolyCoeffFun
 rw[Polynomial.finsetSum_coeff]
 by_cases ha:a∈p.support
 · rw[Finset.sum_eq_single a]
   · simp
   · intro b _ hne;simp[Polynomial.coeff_monomial,hne]
   · intro h;exact(h ha).elim
 · rw[Finset.sum_eq_zero]
   · rw[Polynomial.notMem_support_iff.mp ha,map_zero]
   · intro b hb;simp[Polynomial.coeff_monomial,show b≠a from fun h=>ha (h ▸ hb)]
def mapPolyCoeff(f:SeedPoly →ₗ[L] SeedPoly):Polynomial SeedPoly →ₗ[L] Polynomial SeedPoly where
 toFun:=mapPolyCoeffFun f
 map_add' p q:=by
  apply Polynomial.ext;intro a
  rw[Polynomial.coeff_add,coeff_mapPolyCoeffFun,coeff_mapPolyCoeffFun,coeff_mapPolyCoeffFun,
   Polynomial.coeff_add,map_add]
 map_smul' c p:=by
  apply Polynomial.ext;intro a
  simp only[RingHom.id_apply,AddMonoidAlgebra.coeff_smul_apply,coeff_mapPolyCoeffFun,map_smul]
theorem coeff_mapPolyCoeff(f:SeedPoly →ₗ[L] SeedPoly)(p:Polynomial SeedPoly)(a:ℕ):
  (mapPolyCoeff f p).coeff a=f (p.coeff a):=coeff_mapPolyCoeffFun f p a
def mapSource2CoeffFun(f:Polynomial SeedPoly →ₗ[L] Polynomial SeedPoly)(P:Source2):Source2:=
 ∑e∈P.support,MvPolynomial.monomial e (f (P.coeff e))
theorem coeff_mapSource2CoeffFun(f:Polynomial SeedPoly →ₗ[L] Polynomial SeedPoly)
  (P:Source2)(e:Fin 3 →₀ ℕ):
  (mapSource2CoeffFun f P).coeff e=f (P.coeff e):=by
 unfold mapSource2CoeffFun
 rw[MvPolynomial.coeff_sum]
 by_cases he:e∈P.support
 · rw[Finset.sum_eq_single e]
   · simp
   · intro d _ hne;simp[MvPolynomial.coeff_monomial,hne]
   · intro h;exact(h he).elim
 · rw[Finset.sum_eq_zero]
   · rw[MvPolynomial.notMem_support_iff.mp he,map_zero]
   · intro d hd;simp[MvPolynomial.coeff_monomial,show d≠e from fun h=>he (h ▸ hd)]
def mapSource2Coeff(f:Polynomial SeedPoly →ₗ[L] Polynomial SeedPoly):Source2 →ₗ[L] Source2 where
 toFun:=mapSource2CoeffFun f
 map_add' P Q:=by
  apply MvPolynomial.ext;intro e
  rw[MvPolynomial.coeff_add,coeff_mapSource2CoeffFun,coeff_mapSource2CoeffFun,
   coeff_mapSource2CoeffFun,MvPolynomial.coeff_add,map_add]
 map_smul' c P:=by
  apply MvPolynomial.ext;intro e
  simp only[RingHom.id_apply,MvPolynomial.coeff_smul,coeff_mapSource2CoeffFun,map_smul]
theorem coeff_mapSource2Coeff(f:Polynomial SeedPoly →ₗ[L] Polynomial SeedPoly)
  (P:Source2)(e:Fin 3 →₀ ℕ):
  (mapSource2Coeff f P).coeff e=f (P.coeff e):=coeff_mapSource2CoeffFun f P e
def sourceHasse2(i:Fin 2)(r:ℕ):Source2 →ₗ[L] Source2:=
 mapSource2Coeff (mapPolyCoeff (K1_14_1_3.seedCoeff (R:=L) i r))
theorem coeffAt2_sourceHasse2(i:Fin 2)(r:ℕ)(P:Source2)(e:Fin 3 →₀ ℕ)(a:ℕ)
  (u:Fin 2 →₀ ℕ):
  coeffAt2 (sourceHasse2 i r P) e a u =
   ((K1_14_1_3.seedCoeff (R:=L) i r ((P.coeff e).coeff a))).coeff u:=by
 simp only[coeffAt2,sourceHasse2,coeff_mapSource2Coeff,coeff_mapPolyCoeff]
theorem seedCoeff_coeff_eq(i:Fin 2)(r:ℕ)(P:SeedPoly)(u:Fin 2 →₀ ℕ):
  (K1_14_1_3.seedCoeff (R:=L) i r P).coeff u =
   ((u i+r).choose r:L)*P.coeff (u+Finsupp.single i r):=by
 rw[K1_14_1_3.seedCoeff]
 change ((K1_14_1_3.translation i P).coeff r).coeff u=_
 rw[P.as_sum,map_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
 have hterm:∀v∈P.support,
   ((K1_14_1_3.translation i (MvPolynomial.monomial v (P.coeff v))).coeff r).coeff u =
    if v=u+Finsupp.single i r then ((u i+r).choose r:L)*P.coeff v else 0:=by
  intro v _
  have htr:K1_14_1_3.translation i (MvPolynomial.monomial v (P.coeff v)) =
    Polynomial.C (MvPolynomial.monomial (v-Finsupp.single i (v i)) (P.coeff v)) *
     (Polynomial.C (MvPolynomial.X i)+Polynomial.X)^(v i):=by
   rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro j;simp),
    Fin.prod_univ_two]
   have hC:K1_14_1_3.translation i (MvPolynomial.C (P.coeff v)) =
     Polynomial.C (MvPolynomial.C (P.coeff v)):=by
    simp[K1_14_1_3.translation]
   fin_cases i
   · have hsub:MvPolynomial.monomial (v-Finsupp.single (0:Fin 2) (v 0)) (P.coeff v) =
       MvPolynomial.C (P.coeff v)*MvPolynomial.X 1^(v 1):=by
      rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by intro j;simp),Fin.prod_univ_two]
      simp
     change K1_14_1_3.translation (0:Fin 2) (MvPolynomial.C (P.coeff v)) *
       K1_14_1_3.translation (0:Fin 2) (MvPolynomial.X 0^v 0*MvPolynomial.X 1^v 1) =
      Polynomial.C (MvPolynomial.monomial (v-Finsupp.single (0:Fin 2) (v 0)) (P.coeff v)) *
       (Polynomial.C (MvPolynomial.X 0)+Polynomial.X)^v 0
     rw[hsub,map_mul,map_pow,map_pow,map_mul,map_pow]
     simp only[K1_14_1_3.translation,MvPolynomial.aeval_C,MvPolynomial.aeval_X,ite_true]
     have h10:((1:Fin 2)=0)=False:=by decide
     simp only[h10,ite_false,add_zero]
     have halg:algebraMap L (Polynomial SeedPoly) (P.coeff v) =
       Polynomial.C (MvPolynomial.C (P.coeff v)):=rfl
     rw[halg];ring
   · have hsub:MvPolynomial.monomial (v-Finsupp.single (1:Fin 2) (v 1)) (P.coeff v) =
       MvPolynomial.C (P.coeff v)*MvPolynomial.X 0^(v 0):=by
      rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by intro j;simp),Fin.prod_univ_two]
      simp
     change K1_14_1_3.translation (1:Fin 2) (MvPolynomial.C (P.coeff v)) *
       K1_14_1_3.translation (1:Fin 2) (MvPolynomial.X 0^v 0*MvPolynomial.X 1^v 1) =
      Polynomial.C (MvPolynomial.monomial (v-Finsupp.single (1:Fin 2) (v 1)) (P.coeff v)) *
       (Polynomial.C (MvPolynomial.X 1)+Polynomial.X)^v 1
     rw[hsub,map_mul,map_pow,map_pow,map_mul,map_pow]
     simp only[K1_14_1_3.translation,MvPolynomial.aeval_C,MvPolynomial.aeval_X,ite_true]
     have h01:((0:Fin 2)=1)=False:=by decide
     simp only[h01,ite_false,add_zero]
     have halg:algebraMap L (Polynomial SeedPoly) (P.coeff v) =
       Polynomial.C (MvPolynomial.C (P.coeff v)):=rfl
     rw[halg];ring
  rw[htr,Polynomial.coeff_C_mul]
  rw[add_comm (Polynomial.C (MvPolynomial.X i)),add_pow,Polynomial.finsetSum_coeff]
  have hbin:(∑m∈Finset.range (v i+1),
    (Polynomial.X^m*Polynomial.C (MvPolynomial.X i)^(v i-m) *
     (((v i).choose m:ℕ):Polynomial SeedPoly)).coeff r) =
    if r≤v i then MvPolynomial.X i^(v i-r)*((v i).choose r:SeedPoly) else 0:=by
   split_ifs with hle
   · rw[Finset.sum_eq_single r]
     · rw[←map_pow Polynomial.C, ←Polynomial.C_eq_natCast,mul_assoc, ←map_mul Polynomial.C,
        Polynomial.coeff_X_pow_mul']
       rw[if_pos le_rfl,Nat.sub_self,Polynomial.coeff_C_zero]
     · intro m _ hne
       rw[←map_pow Polynomial.C, ←Polynomial.C_eq_natCast,mul_assoc, ←map_mul Polynomial.C,
        Polynomial.coeff_X_pow_mul']
       split_ifs with hmr
       · have h0:r-m≠0:=by omega
         rw[Polynomial.coeff_C,if_neg h0]
       · rfl
     · intro h;exact(h (Finset.mem_range.mpr (by omega))).elim
   · apply Finset.sum_eq_zero
     intro m hm
     have hlt:m<r:=by
      have:=Finset.mem_range.mp hm;omega
     rw[←map_pow Polynomial.C, ←Polynomial.C_eq_natCast,mul_assoc, ←map_mul Polynomial.C,
      Polynomial.coeff_X_pow_mul']
     have h0:r-m≠0:=by omega
     split_ifs
     · rw[Polynomial.coeff_C,if_neg h0]
     · rfl
  rw[hbin]
  split_ifs with hle hv hv
  · subst hv
    have hvi:(u+Finsupp.single i r) i=u i+r:=by simp
    rw[hvi,Nat.add_sub_cancel, ←mul_assoc]
    have hmon:MvPolynomial.monomial (u+Finsupp.single i r-Finsupp.single i (u i+r))
       (P.coeff (u+Finsupp.single i r))*MvPolynomial.X i^u i =
      MvPolynomial.monomial u (P.coeff (u+Finsupp.single i r)):=by
     rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,mul_one]
     apply congrArg (fun d=>MvPolynomial.monomial d (P.coeff (u+Finsupp.single i r)))
     ext j
     fin_cases i<;>fin_cases j<;>simp<;>omega
    rw[hmon, ←MvPolynomial.C_eq_natCast,mul_comm _ (MvPolynomial.C _),
     MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial]
    simp
  · rw[←mul_assoc,MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,
     mul_one, ←MvPolynomial.C_eq_natCast,mul_comm _ (MvPolynomial.C _),
     MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial]
    have hne:v-Finsupp.single i (v i)+Finsupp.single i (v i-r)≠u:=by
     intro heq
     apply hv
     ext j
     have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f j) heq
     fin_cases i<;>fin_cases j<;>dsimp at hle hj ⊢<;>simp at hj ⊢<;>omega
    rw[if_neg hne,mul_zero]
  · subst hv
    exfalso;apply hle;simp
  · simp
 rw[Finset.sum_congr rfl hterm]
 by_cases hmem:u+Finsupp.single i r∈P.support
 · rw[Finset.sum_ite_eq' P.support (u+Finsupp.single i r)]
   simp[hmem]
 · rw[Finset.sum_ite_eq' P.support (u+Finsupp.single i r)]
   have hz:P.coeff (u+Finsupp.single i r)=0:=MvPolynomial.notMem_support_iff.mp hmem
   simp[hmem,hz]
theorem atPhysical2_sourceHasse2(x rL:L)(i:Fin 2)(r:ℕ)(Q:Source2):
  atPhysical2 x rL (sourceHasse2 i r Q)=sourceHasse2 i r (atPhysical2 x rL Q):=by
 induction Q using MvPolynomial.induction_on' with
 | add P₁ P₂ h₁ h₂=>simp only[map_add,h₁,h₂]
 | monomial e f=>
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂=>simp only[map_add (MvPolynomial.monomial e),map_add,h₁,h₂]
  | monomial a c=>
   have hfac (s:SeedPoly):MvPolynomial.monomial e (Polynomial.monomial a s) =
     MvPolynomial.C (Polynomial.C s)*MvPolynomial.monomial e (Polynomial.monomial a (1:SeedPoly)):=by
    rw[MvPolynomial.C_mul_monomial,Polynomial.C_mul_monomial,mul_one]
   have hsh_mon (s:SeedPoly):
     sourceHasse2 i r (MvPolynomial.monomial e (Polynomial.monomial a s)) =
      MvPolynomial.monomial e (Polynomial.monomial a (K1_14_1_3.seedCoeff i r s)):=by
    apply MvPolynomial.ext;intro e'
    apply Polynomial.ext;intro a'
    rw[sourceHasse2,coeff_mapSource2Coeff,coeff_mapPolyCoeff,
     MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
    split_ifs
    · simp only[Polynomial.coeff_monomial,Finsupp.single_apply];split_ifs<;>simp
    · simp
   have hsh_mul_L (s:SeedPoly) (M:Source2)
     (hM:∀e' a', ∃c':L,(M.coeff e').coeff a'=MvPolynomial.C c'):
     sourceHasse2 i r (MvPolynomial.C (Polynomial.C s)*M) =
      MvPolynomial.C (Polynomial.C (K1_14_1_3.seedCoeff i r s))*M:=by
    apply MvPolynomial.ext;intro e'
    apply Polynomial.ext;intro a'
    rw[sourceHasse2,coeff_mapSource2Coeff,coeff_mapPolyCoeff,MvPolynomial.coeff_C_mul,
     MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
    obtain⟨c',hc'⟩:=hM e' a'
    rw[hc',mul_comm s, ←MvPolynomial.smul_eq_C_mul,map_smul,MvPolynomial.smul_eq_C_mul,mul_comm]
   have hat_C (s:SeedPoly):
     atPhysical2 x rL (MvPolynomial.C (Polynomial.C s))=MvPolynomial.C (Polynomial.C s):=by
    simp[atPhysical2]
   let M:=atPhysical2 x rL (MvPolynomial.monomial e (Polynomial.monomial a (1:SeedPoly)))
   have hM_const:∀e' a', ∃c':L,(M.coeff e').coeff a'=MvPolynomial.C c':=by
    let emb:MvPolynomial (Fin 3) (Polynomial L) →+* Source2:=
     MvPolynomial.map (Polynomial.mapRingHom MvPolynomial.C)
    have hM_mem:∃M0:MvPolynomial (Fin 3) (Polynomial L),emb M0=M:=by
     let baseL:Polynomial L →ₐ[L] Polynomial L:=
      Polynomial.eval₂AlgHom (Algebra.ofId L (Polynomial L)) (Polynomial.X+Polynomial.C x)
       (fun _=>Commute.all _ _)
     let evL:MvPolynomial (Fin 3) (Polynomial L) →ₐ[Polynomial L] MvPolynomial (Fin 3) (Polynomial L):=
      MvPolynomial.aeval
       ![MvPolynomial.C (Polynomial.C rL)+MvPolynomial.X 0 +
         MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
         MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2,
        MvPolynomial.X 1,MvPolynomial.X 2]
     let atL:=(evL.restrictScalars L).comp (MvPolynomial.mapAlgHom (R:=L) baseL)
     refine⟨atL (MvPolynomial.monomial e (Polynomial.monomial a (1:L))), ?_⟩
     have hcomm:emb.comp atL.toRingHom=(atPhysical2 x rL).toRingHom.comp emb:=by
      apply MvPolynomial.ringHom_ext
      · intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂=>simp only[map_add,h₁,h₂]
        | monomial k b=>
         simp[emb,atL,atPhysical2,baseL,evL,Polynomial.eval₂_monomial]
      · intro j;fin_cases j<;>simp[emb,atL,atPhysical2,evL]
     have h1:=RingHom.congr_fun hcomm (MvPolynomial.monomial e (Polynomial.monomial a (1:L)))
     simpa[emb,M] using h1
    obtain⟨M0,hM0⟩:=hM_mem
    intro e' a'
    refine⟨(M0.coeff e').coeff a', ?_⟩
    rw[←hM0]
    simp[emb,MvPolynomial.coeff_map,Polynomial.coeff_map]
   rw[hsh_mon,hfac (K1_14_1_3.seedCoeff i r c),hfac c,map_mul,map_mul,hat_C,hat_C,
    hsh_mul_L c M hM_const]
end
end Koala6971.Order2
end

section
namespace Koala7000.IsolatedJet22J
open Polynomial MvPolynomial
open K1 (K)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
abbrev p7000:ℕ:=2130706433
def Support3Cap(d t u a:ℕ):Set (Fin 4 →₀ ℕ):=
 {m | m 0+m 1+m 2≤d∧m 1+m 2≤t∧m 2≤u∧m 3≤a}
def Support3Cap3(d t u:ℕ):Set (Fin 3 →₀ ℕ):=
 {m | m 0+m 1+m 2≤d∧m 1+m 2≤t∧m 2≤u}
theorem support3Cap_finite(d t u a:ℕ):(Support3Cap d t u a).Finite:=by
 refine(Finsupp.finite_of_degree_le (d+a)).subset ?_
 intro m hm
 rw[Set.mem_ofPred_eq,Finsupp.degree_eq_sum,Fin.sum_univ_four]
 exact Nat.add_le_add hm.1 hm.2.2.2
instance instFiniteSupport3Cap (d t u a:ℕ):Finite (Support3Cap d t u a):=
 (support3Cap_finite d t u a).to_subtype
theorem support3Cap3_finite(d t u:ℕ):(Support3Cap3 d t u).Finite:=by
 refine(Finsupp.finite_of_degree_le d).subset ?_
 intro m hm
 rw[Set.mem_ofPred_eq,Finsupp.degree_eq_sum,Fin.sum_univ_three]
 exact hm.1
noncomputable section
abbrev BaseField:=FractionRing (Polynomial L)
abbrev Poly4:=MvPolynomial (Fin 4) BaseField
abbrev RatZ:=FractionRing (Polynomial BaseField)
abbrev Poly3Z:=MvPolynomial (Fin 3) RatZ
def toPoly3Z:Poly4 →+* Poly3Z:=
 MvPolynomial.eval₂Hom
  (MvPolynomial.C.comp ((algebraMap (Polynomial BaseField) RatZ).comp Polynomial.C))
  ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2,
   MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X)]
end
end Koala7000.IsolatedJet22J
end
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.TriNodeRank
open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L)
open K1_14_1 (SeedPoly nodeL)
open Koala6971.Order2 (Source2 JetPolys2 grade2 jetOrder2 coeffAt2 atPhysical2 physical2)
open scoped Polynomial BigOperators
def TriSupport(D w t u:ℕ)(e:Fin 3 →₀ ℕ):Prop:=
 e 0+e 1+e 2≤D∧e 1+e 2≤t∧e 2≤u∧e 1+2*e 2≤w
instance instDecidableTriSupport (D w t u:ℕ) (e:Fin 3 →₀ ℕ):
  Decidable (TriSupport D w t u e):=by
 unfold TriSupport;infer_instance
def RectParam(A₀ A₁:ℕ)(u:Fin 2 →₀ ℕ):Prop:=
 u 0≤A₀∧u 1≤A₁
instance instDecidableRectParam (A₀ A₁:ℕ) (u:Fin 2 →₀ ℕ):
  Decidable (RectParam A₀ A₁ u):=by
 unfold RectParam;infer_instance
def triLayerRank(S q w t u:ℕ):ℕ:=
 let q₀:=min q t
 ∑a∈Finset.range (min q₀ w+1),
  let r:=min a (min (w-a) u)
  ∑i∈Finset.range (r+1),
   ((S:ℤ)-q+w-2*a+r-2*i-max 0 ((w:ℤ)-q₀-r+i)).toNat
def triRank(S D w t u:ℕ):ℕ:=
 ∑q∈Finset.range (D+1),triLayerRank S q w t u
def triLayerCount(q w t u:ℕ):ℕ:=
 let e:=min q t
 ∑i∈Finset.range (min e (min (w/2) u)+1),(min (e-i) (w-2*i)+1)
def triLayerIndex(q w t u:ℕ):ℕ:=
 let e:=min q t
 ∑i∈Finset.range (min e (min (w/2) u)+1),
  let m:=min (e-i) (w-2*i)
  m*(m+1)/2+2*i*(m+1)
def triCount(D w t u:ℕ):ℕ:= ∑q∈Finset.range (D+1),triLayerCount q w t u
def triDegreeSum(D w t u:ℕ):ℕ:= ∑q∈Finset.range (D+1),q*triLayerCount q w t u
def triIndexSum(D w t u:ℕ):ℕ:= ∑q∈Finset.range (D+1),triLayerIndex q w t u
noncomputable section
section BasisInER
open Classical
variable(F:Type*)[Field F]
abbrev ERPoly(F:Type*) [CommRing F]:=MvPolynomial (Fin 2) F
def erWeight(m:Fin 2 →₀ ℕ):ℕ:=m 0+2*m 1
def erKey(m:Fin 2 →₀ ℕ):Lex (ℕ×ℤ):=toLex (erWeight m, -(m 1:ℤ))
def erMon(x y:ℕ):Fin 2 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![x,y]
@[simp] private lemma erMon_zero (x y:ℕ):erMon x y 0=x:=rfl
@[simp] private lemma erMon_one (x y:ℕ):erMon x y 1=y:=rfl
private lemma erWeight_erMon(x y:ℕ):erWeight (erMon x y)=x+2*y:=rfl
private lemma erKey_injective:Function.Injective erKey:=by
 intro m₁ m₂ h
 have hp:(erWeight m₁, -(m₁ 1:ℤ))=(erWeight m₂, -(m₂ 1:ℤ)):=ofLex_inj.mpr h
 have hw:m₁ 0+2*m₁ 1=m₂ 0+2*m₂ 1:=congrArg Prod.fst hp
 have hy: -(m₁ 1:ℤ)= -(m₂ 1:ℤ):=congrArg Prod.snd hp
 ext j;fin_cases j<;>simp<;>omega
def HasERLead(f:ERPoly F)(m:Fin 2 →₀ ℕ)(c:F):Prop:=
 c≠0∧f.coeff m=c∧ ∀m'∈f.support,m'≠m→erKey m<erKey m'
private lemma erKey_lt_iff(a b:Fin 2 →₀ ℕ):
  erKey a<erKey b↔erWeight a<erWeight b∨(erWeight a=erWeight b∧ -(a 1:ℤ) < -(b 1:ℤ)):=
 Prod.Lex.lt_iff
private lemma erKey_add_left{a b c:Fin 2 →₀ ℕ}(h:erKey a<erKey b):
  erKey (a+c)<erKey (b+c):=by
 rw[erKey_lt_iff] at h ⊢
 have hw1:erWeight (a+c)=erWeight a+erWeight c:=by unfold erWeight;simp;ring
 have hw2:erWeight (b+c)=erWeight b+erWeight c:=by unfold erWeight;simp;ring
 rcases h with hlt | ⟨heq,hlt⟩
 · left;omega
 · right;refine⟨by omega, ?_⟩;simp;omega
private lemma erKey_add_of_le{a₁ b₁ a₂ b₂:Fin 2 →₀ ℕ}
  (h₁:a₁=b₁∨erKey a₁<erKey b₁)
  (h₂:a₂=b₂∨erKey a₂<erKey b₂)
  (hne:a₁+a₂≠b₁+b₂):
  erKey (a₁+a₂)<erKey (b₁+b₂):=by
 rcases h₁ with rfl | h1<;>rcases h₂ with rfl | h2
 · exact(hne rfl).elim
 · simpa only[add_comm] using erKey_add_left (c:=a₁) h2
 · exact erKey_add_left (c:=a₂) h1
 · exact(erKey_add_left (c:=a₂) h1).trans (by simpa only[add_comm] using erKey_add_left (c:=b₁) h2)
private theorem hasERLead_one:HasERLead F (1:ERPoly F) 0 1:=by
 refine⟨one_ne_zero,by simp,fun m' hm' hne=> ?_⟩
 rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_one] at hm'
 split_ifs at hm' with h
 · exact(hne h.symm).elim
 · exact(hm' rfl).elim
private theorem hasERLead_mul{f g:ERPoly F}{mf mg:Fin 2 →₀ ℕ}{cf cg:F}
  (hf:HasERLead F f mf cf)(hg:HasERLead F g mg cg):
  HasERLead F (f*g) (mf+mg) (cf*cg):=by
 have hle_f:∀m∈f.support,m=mf∨erKey mf<erKey m:=
  fun m hm=>if h:m=mf then Or.inl h else Or.inr (hf.2.2 m hm h)
 have hle_g:∀m∈g.support,m=mg∨erKey mg<erKey m:=
  fun m hm=>if h:m=mg then Or.inl h else Or.inr (hg.2.2 m hm h)
 refine⟨mul_ne_zero hf.1 hg.1, ?_, ?_⟩
 · rw[MvPolynomial.coeff_mul,Finset.sum_eq_single (mf,mg)]
   · rw[hf.2.1,hg.2.1]
   · rintro ⟨a,b⟩ hab hne
     rw[Finset.mem_antidiagonal] at hab
     by_cases ha:a∈f.support
     · by_cases hb:b∈g.support
       · exfalso
         rcases hle_f a ha with rfl | h1
         · apply hne;exact Prod.ext rfl (add_left_cancel hab)
         · rcases hle_g b hb with rfl | h2
           · apply hne;exact Prod.ext (add_right_cancel hab) rfl
           · have hlt:=(erKey_add_left (c:=mg) h1).trans
              (by simpa only[add_comm] using erKey_add_left (c:=a) h2)
             rw[hab] at hlt
             exact lt_irrefl _ hlt
       · rw[MvPolynomial.notMem_support_iff.mp hb,mul_zero]
     · rw[MvPolynomial.notMem_support_iff.mp ha,zero_mul]
   · intro hnot;exact(hnot (Finset.mem_antidiagonal.mpr rfl)).elim
 · intro m' hm' hne
   rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_mul] at hm'
   obtain⟨⟨a,b⟩,hab,hnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hm'
   rw[Finset.mem_antidiagonal] at hab
   have ha:a∈f.support:=MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
   have hb:b∈g.support:=MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
   rw[←hab] at hne ⊢
   exact erKey_add_of_le ((hle_f a ha).imp Eq.symm id) ((hle_g b hb).imp Eq.symm id) hne.symm
private theorem hasERLead_pow{f:ERPoly F}{mf:Fin 2 →₀ ℕ}{cf:F}
  (hf:HasERLead F f mf cf)(k:ℕ):
  HasERLead F (f^k) (k•mf) (cf^k):=by
 induction k with
 | zero=>simpa using hasERLead_one F
 | succ k ih=>
  rw[pow_succ,pow_succ,succ_nsmul]
  exact hasERLead_mul F ih hf
def polyY:ERPoly F:=1-MvPolynomial.X 0+MvPolynomial.X 1
def polyB:ERPoly F:=polyY F*MvPolynomial.X 0
def polyA0:ERPoly F:=polyY F-1
def polyYA0B:ERPoly F:=polyY F*polyA0 F+polyB F
def polyA0B:ERPoly F:=polyA0 F+polyB F
private lemma erLead_X0:HasERLead F (MvPolynomial.X 0:ERPoly F) (erMon 1 0) 1:=by
 refine⟨one_ne_zero, ?_,fun m' hm' hne=> ?_⟩
 · have h:erMon 1 0=Finsupp.single (0:Fin 2) 1:=by ext j;fin_cases j<;>simp
   rw[h,MvPolynomial.coeff_X];simp
 · rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_X] at hm'
   split_ifs at hm' with h
   · exfalso;apply hne;rw[←h];ext j;fin_cases j<;>simp
   · exact(hm' rfl).elim
private lemma erLead_X1:HasERLead F (MvPolynomial.X 1:ERPoly F) (erMon 0 1) 1:=by
 refine⟨one_ne_zero, ?_,fun m' hm' hne=> ?_⟩
 · have h:erMon 0 1=Finsupp.single (1:Fin 2) 1:=by ext j;fin_cases j<;>simp
   rw[h,MvPolynomial.coeff_X];simp
 · rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_X] at hm'
   split_ifs at hm' with h
   · exfalso;apply hne;rw[←h];ext j;fin_cases j<;>simp
   · exact(hm' rfl).elim
private lemma erLead_polyY:HasERLead F (polyY F) (erMon 0 0) 1:=by
 have h0:erMon 0 0=0:=by ext j;fin_cases j<;>simp
 refine⟨one_ne_zero, ?_,fun m' hm' hne=> ?_⟩
 · rw[polyY,h0,MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_one,
    MvPolynomial.coeff_X,MvPolynomial.coeff_X]
   have h00:(0:Fin 2 →₀ ℕ)≠Finsupp.single 0 1:=by
    intro h;have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 0) h;simp at this
   have h01:(0:Fin 2 →₀ ℕ)≠Finsupp.single 1 1:=by
    intro h;have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 1) h;simp at this
   simp[h00.symm,h01.symm]
 · rw[erKey_lt_iff];left
   rw[h0];change 0<erWeight m'
   by_contra hle
   have hw:erWeight m'=0:=by omega
   apply hne;rw[h0];ext j;fin_cases j<;>unfold erWeight at hw<;>simp<;>omega
private lemma erLead_polyB:HasERLead F (polyB F) (erMon 1 0) 1:=by
 have h:=hasERLead_mul F (erLead_polyY F) (erLead_X0 F)
 have heq:erMon 0 0+erMon 1 0=erMon 1 0:=by ext j;fin_cases j<;>simp
 simpa only[polyB,heq,one_mul] using h
private lemma erLead_polyA0:HasERLead F (polyA0 F) (erMon 1 0) (-1):=by
 have hform:polyA0 F= -MvPolynomial.X 0+MvPolynomial.X 1:=by unfold polyA0 polyY;ring
 have hs0:erMon 1 0=Finsupp.single (0:Fin 2) 1:=by ext j;fin_cases j<;>simp
 refine⟨neg_ne_zero.mpr one_ne_zero, ?_,fun m' hm' hne=> ?_⟩
 · rw[hform,hs0,MvPolynomial.coeff_add,MvPolynomial.coeff_neg,MvPolynomial.coeff_X,
    MvPolynomial.coeff_X]
   have hne01:Finsupp.single (1:Fin 2) 1≠Finsupp.single (0:Fin 2) 1:=by
    intro h;have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 0) h;simp at this
   simp[hne01]
 · rw[MvPolynomial.mem_support_iff,hform,MvPolynomial.coeff_add,MvPolynomial.coeff_neg,
    MvPolynomial.coeff_X,MvPolynomial.coeff_X] at hm'
   by_cases h1:Finsupp.single (0:Fin 2) 1=m'
   · exact(hne (h1.symm.trans hs0.symm)).elim
   · by_cases h2:Finsupp.single (1:Fin 2) 1=m'
     · subst h2;rw[erKey_lt_iff];left;simp[erWeight]
     · simp[h1,h2] at hm'
private lemma erLead_polyYA0B:HasERLead F (polyYA0B F) (erMon 0 1) 1:=by
 have hform:polyYA0B F=polyY F*MvPolynomial.X 1:=by
  unfold polyYA0B polyA0 polyB polyY;ring
 have h:=hasERLead_mul F (erLead_polyY F) (erLead_X1 F)
 have heq:erMon 0 0+erMon 0 1=erMon 0 1:=by ext j;fin_cases j<;>simp
 simpa only[hform,heq,one_mul] using h
private lemma erLead_polyA0B:HasERLead F (polyA0B F) (erMon 0 1) 1:=by
 have hform:polyA0B F=MvPolynomial.X 1-MvPolynomial.X 0^2+MvPolynomial.X 0*MvPolynomial.X 1:=by
  unfold polyA0B polyA0 polyB polyY;ring
 have hs1:erMon 0 1=Finsupp.single (1:Fin 2) 1:=by ext j;fin_cases j<;>simp
 have hs2:erMon 2 0=Finsupp.single (0:Fin 2) 2:=by ext j;fin_cases j<;>simp
 have hs3:erMon 1 1=Finsupp.single (0:Fin 2) 1+Finsupp.single (1:Fin 2) 1:=by
  ext j;fin_cases j<;>simp
 have hX2:(MvPolynomial.X 0:ERPoly F)^2=MvPolynomial.monomial (erMon 2 0) 1:=by
  rw[MvPolynomial.X_pow_eq_monomial,hs2]
 have hX01:(MvPolynomial.X 0:ERPoly F)*MvPolynomial.X 1=MvPolynomial.monomial (erMon 1 1) 1:=by
  rw[MvPolynomial.X,MvPolynomial.X,MvPolynomial.monomial_mul_monomial,mul_one,hs3]
 have hX1:(MvPolynomial.X 1:ERPoly F)=MvPolynomial.monomial (erMon 0 1) 1:=by
  rw[MvPolynomial.X,hs1]
 have hform':polyA0B F=MvPolynomial.monomial (erMon 0 1) 1 -
   MvPolynomial.monomial (erMon 2 0) 1+MvPolynomial.monomial (erMon 1 1) 1:=by
  rw[hform,hX01,hX1,hX2]
 have hne12:erMon 0 1≠erMon 2 0:=by
  intro h;have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 1) h;simp at this
 have hne13:erMon 0 1≠erMon 1 1:=by
  intro h;have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 0) h;simp at this
 refine⟨one_ne_zero, ?_,fun m' hm' hne=> ?_⟩
 · rw[hform',MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
   simp[hne12.symm,hne13.symm]
 · rw[MvPolynomial.mem_support_iff,hform',MvPolynomial.coeff_add,MvPolynomial.coeff_sub,
    MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial] at hm'
   by_cases h1:erMon 0 1=m'
   · exact(hne h1.symm).elim
   · by_cases h2:erMon 2 0=m'
     · subst h2;rw[erKey_lt_iff];right;refine⟨by simp[erWeight],by simp⟩
     · by_cases h3:erMon 1 1=m'
       · subst h3;rw[erKey_lt_iff];left;simp[erWeight]
       · simp[h1,h2,h3] at hm'
def basisER(q₀ w u a i:ℕ):ERPoly F:=
 let p₀:=w-q₀
 let r:=min a (min (w-a) u)
 let j':=r-i
 let lam:=min i (p₀-j')
 polyY F^((p₀-j')-lam)*polyB F^j'*polyA0 F^(a-j'-i) *
  polyYA0B F^lam*polyA0B F^(i-lam)
theorem basisER_hasLead{q₀ w u a i:ℕ}(hi:i≤ min a (min (w-a) u)):
  HasERLead F (basisER F q₀ w u a i) (erMon (a-i) i)
   ((-1:F)^(a-(min a (min (w-a) u)-i)-i)):=by
 unfold basisER
 set p₀:=w-q₀
 set r:=min a (min (w-a) u)
 set j':=r-i
 set lam:=min i (p₀-j')
 have h1:=hasERLead_pow F (erLead_polyY F) ((p₀-j')-lam)
 have h2:=hasERLead_pow F (erLead_polyB F) j'
 have h3:=hasERLead_pow F (erLead_polyA0 F) (a-j'-i)
 have h4:=hasERLead_pow F (erLead_polyYA0B F) lam
 have h5:=hasERLead_pow F (erLead_polyA0B F) (i-lam)
 have hall:=hasERLead_mul F (hasERLead_mul F (hasERLead_mul F (hasERLead_mul F h1 h2) h3) h4) h5
 have hcoeff:(1:F)^((p₀-j')-lam)*(1:F)^j' *
   (-1:F)^(a-j'-i)*(1:F)^lam*(1:F)^(i-lam) =
   (-1:F)^(a-j'-i):=by simp
 have hmon:((p₀-j')-lam)•erMon 0 0+j'•erMon 1 0+(a-j'-i)•erMon 1 0 +
   lam•erMon 0 1+(i-lam)•erMon 0 1=erMon (a-i) i:=by
  ext k;fin_cases k<;>simp[erMon]<;>omega
 rw[hcoeff,hmon] at hall
 exact hall
def inputPairs(q₀ w u:ℕ)(h_var:ℤ):Finset (ℕ×ℕ):=
 ((Finset.range (w+1)) ×ˢ (Finset.range (u+1))).filter fun p=>
  let c:=p.1;let j':=p.2
  c+2*j'≤w∧w-q₀≤c+j'∧(c:ℤ)≤(w:ℤ)-h_var
def basisPairs(q₀ w u:ℕ)(h_var:ℤ):Finset (ℕ×ℕ):=
 ((Finset.range (min q₀ w+1)) ×ˢ (Finset.range (u+1))).filter fun p=>
  let a:=p.1;let i:=p.2
  let r:=min a (min (w-a) u)
  let j':=r-i
  i≤r∧h_var≤(w:ℤ)-a+j'-((w-q₀)-j':ℕ)
theorem card_basisPairs_eq_inputPairs(q₀ w u:ℕ)(h_var:ℤ):
  (basisPairs q₀ w u h_var).card=(inputPairs q₀ w u h_var).card:=by
 set p₀:=w-q₀
 refine Finset.card_bij (fun p _=>
  let a:=p.1;let i:=p.2;let r:=min a (min (w-a) u);let j':=r-i
  (a-j'+(p₀-j'),j')) ?_ ?_ ?_
 · intro p hp
   simp only[basisPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp
   obtain⟨⟨ha,_⟩,hir,hh⟩:=hp
   simp only[inputPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
   omega
 · intro p₁ hp₁ p₂ hp₂ heq
   simp only[basisPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp₁ hp₂
   have hj:(min p₁.1 (min (w-p₁.1) u)-p₁.2)=(min p₂.1 (min (w-p₂.1) u)-p₂.2):=
    congrArg Prod.snd heq
   have hc:p₁.1-(min p₁.1 (min (w-p₁.1) u)-p₁.2) +
     (p₀-(min p₁.1 (min (w-p₁.1) u)-p₁.2)) =
    p₂.1-(min p₂.1 (min (w-p₂.1) u)-p₂.2) +
     (p₀-(min p₂.1 (min (w-p₂.1) u)-p₂.2)):=congrArg Prod.fst heq
   ext<;>omega
 · intro q hq
   simp only[inputPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hq
   obtain⟨⟨hc,hj⟩,h2,hp0,hh⟩:=hq
   let a:=q.1+q.2-(p₀-q.2)
   let r:=min a (min (w-a) u)
   let i:=r-q.2
   refine⟨(a,i), ?_, ?_⟩
   · simp only[basisPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
     refine⟨⟨?_, ?_⟩, ?_, ?_⟩<;>omega
   · ext<;>dsimp only[a,r,i]<;>omega
def inputSpan(q₀ w u:ℕ)(h_var:ℤ):Submodule F (ERPoly F):=
 Submodule.span F ((inputPairs q₀ w u h_var).image fun p=>polyY F^p.1*polyB F^p.2)
private lemma polyA0_pow_mem_span(k:ℕ):
  polyA0 F^k∈Submodule.span F ((Finset.range (k+1)).image fun c=>polyY F^c):=by
 have h:polyA0 F^k= ∑c∈Finset.range (k+1),
   ((-1:F)^(k-c)*(k.choose c:F))•(polyY F^c):=by
  rw[polyA0,sub_eq_add_neg,add_pow]
  refine Finset.sum_congr rfl fun c _=> ?_
  rw[Algebra.smul_def,map_mul,map_pow,map_neg,map_one,map_natCast]
  ring
 rw[h]
 exact Submodule.sum_mem _ fun c hc=>Submodule.smul_mem _ _
  (Submodule.subset_span (Finset.mem_image.mpr ⟨c,hc,rfl⟩))
private lemma polyYA0B_pow_mem_span(k:ℕ):
  polyYA0B F^k∈Submodule.span F
   ((((Finset.range (k+1)) ×ˢ (Finset.range (2*k+1))).filter
    (fun p=>k-p.1≤p.2∧p.2≤2*(k-p.1))).image
    fun p=>polyY F^p.2*polyB F^p.1):=by
 have h:polyYA0B F^k= ∑b∈Finset.range (k+1),
   ((k.choose b:F)•((polyY F^(k-b)*polyA0 F^(k-b))*polyB F^b)):=by
  rw[polyYA0B,add_comm,add_pow]
  refine Finset.sum_congr rfl fun b _=> ?_
  rw[mul_pow,Algebra.smul_def,map_natCast];ring
 rw[h]
 refine Submodule.sum_mem _ fun b hb=>Submodule.smul_mem _ _ ?_
 rw[Finset.mem_range] at hb
 have ha0:polyA0 F^(k-b)∈Submodule.span F
   ((Finset.range (k-b+1)).image fun c=>polyY F^c):=polyA0_pow_mem_span F (k-b)
 let M:ERPoly F →ₗ[F] ERPoly F:=LinearMap.mulLeft F (polyY F^(k-b)*polyB F^b)
 have heq:polyY F^(k-b)*polyA0 F^(k-b)*polyB F^b=M (polyA0 F^(k-b)):=by
  change _=(polyY F^(k-b)*polyB F^b)*polyA0 F^(k-b);ring
 rw[heq]
 have hsub:Submodule.map M (Submodule.span F (((Finset.range (k-b+1)).image fun c=>polyY F^c):Set (ERPoly F))) ≤
   Submodule.span F
    ((((Finset.range (k+1)) ×ˢ (Finset.range (2*k+1))).filter
     (fun p=>k-p.1≤p.2∧p.2≤2*(k-p.1))).image
     fun p=>polyY F^p.2*polyB F^p.1:Set (ERPoly F)):=by
  rw[Submodule.map_span,Submodule.span_le]
  rintro _ ⟨_,hx,rfl⟩
  rw[Finset.mem_coe,Finset.mem_image] at hx
  obtain⟨c,hc,rfl⟩:=hx
  rw[Finset.mem_range] at hc
  change (polyY F^(k-b)*polyB F^b)*polyY F^c∈_
  have hmul:(polyY F^(k-b)*polyB F^b)*polyY F^c =
    polyY F^(k-b+c)*polyB F^b:=by rw[pow_add];ring
  rw[hmul]
  exact Submodule.subset_span (Finset.mem_image.mpr ⟨(b,k-b+c),by
   simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range];omega,rfl⟩)
 exact hsub (Submodule.mem_map_of_mem ha0)
private lemma polyA0B_pow_mem_span(k:ℕ):
  polyA0B F^k∈Submodule.span F
   ((((Finset.range (k+1)) ×ˢ (Finset.range (k+1))).filter
    (fun p=>p.2≤k-p.1)).image
    fun p=>polyY F^p.2*polyB F^p.1):=by
 have h:polyA0B F^k= ∑b∈Finset.range (k+1),
   ((k.choose b:F)•(polyA0 F^(k-b)*polyB F^b)):=by
  rw[polyA0B,add_comm,add_pow]
  refine Finset.sum_congr rfl fun b _=> ?_
  rw[Algebra.smul_def,map_natCast];ring
 rw[h]
 refine Submodule.sum_mem _ fun b hb=>Submodule.smul_mem _ _ ?_
 rw[Finset.mem_range] at hb
 have ha0:=polyA0_pow_mem_span F (k-b)
 let M:ERPoly F →ₗ[F] ERPoly F:=LinearMap.mulLeft F (polyB F^b)
 have heq:polyA0 F^(k-b)*polyB F^b=M (polyA0 F^(k-b)):=by
  change _=polyB F^b*polyA0 F^(k-b);ring
 rw[heq]
 have hsub:Submodule.map M (Submodule.span F (((Finset.range (k-b+1)).image fun c=>polyY F^c):Set (ERPoly F))) ≤
   Submodule.span F
    ((((Finset.range (k+1)) ×ˢ (Finset.range (k+1))).filter
     (fun p=>p.2≤k-p.1)).image
     fun p=>polyY F^p.2*polyB F^p.1:Set (ERPoly F)):=by
  rw[Submodule.map_span,Submodule.span_le]
  rintro _ ⟨_,hx,rfl⟩
  rw[Finset.mem_coe,Finset.mem_image] at hx
  obtain⟨c,hc,rfl⟩:=hx
  rw[Finset.mem_range] at hc
  change polyB F^b*polyY F^c∈_
  rw[mul_comm]
  exact Submodule.subset_span (Finset.mem_image.mpr ⟨(b,c),by
   simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range];omega,rfl⟩)
 exact hsub (Submodule.mem_map_of_mem ha0)
private lemma mul_mem_submodule_of_sets{S₁ S₂:Set (ERPoly F)}{W:Submodule F (ERPoly F)}
  (hmul:∀x∈S₁, ∀y∈S₂,x*y∈W)
  {a b:ERPoly F}(ha:a∈Submodule.span F S₁)(hb:b∈Submodule.span F S₂):
  a*b∈W:=by
 refine Submodule.span_induction (p:=fun x _=>x*b∈W) ?_ ?_ ?_ ?_ ha
 · intro x hx
   refine Submodule.span_induction (p:=fun y _=>x*y∈W) ?_ ?_ ?_ ?_ hb
   · exact fun y hy=>hmul x hx y hy
   · rw[mul_zero];exact Submodule.zero_mem _
   · intro y₁ y₂ _ _ h1 h2;rw[mul_add];exact Submodule.add_mem _ h1 h2
   · intro c y _ hy;rw[mul_smul_comm];exact Submodule.smul_mem _ c hy
 · rw[zero_mul];exact Submodule.zero_mem _
 · intro x₁ x₂ _ _ h1 h2;rw[add_mul];exact Submodule.add_mem _ h1 h2
 · intro c x _ hx;rw[smul_mul_assoc];exact Submodule.smul_mem _ c hx
theorem basisER_mem_inputSpan{q₀ w u:ℕ}{h_var:ℤ}{p:ℕ×ℕ}
  (hp:p∈basisPairs q₀ w u h_var):
  basisER F q₀ w u p.1 p.2∈inputSpan F q₀ w u h_var:=by
 simp only[basisPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp
 obtain⟨⟨ha,_⟩,hir,hh⟩:=hp
 set a:=p.1;set i:=p.2
 set p₀:=w-q₀
 set r:=min a (min (w-a) u)
 set j':=r-i
 set lam:=min i (p₀-j')
 unfold basisER

 set S_A:=((Finset.range (a-j'-i+1)).image fun c=>polyY F^c:Finset (ERPoly F))
 set S_Y:=((((Finset.range (lam+1)) ×ˢ (Finset.range (2*lam+1))).filter
  (fun q=>lam-q.1≤q.2∧q.2≤2*(lam-q.1))).image
  fun q=>polyY F^q.2*polyB F^q.1:Finset (ERPoly F))
 set S_B:=((((Finset.range (i-lam+1)) ×ˢ (Finset.range (i-lam+1))).filter
  (fun q=>q.2≤(i-lam)-q.1)).image
  fun q=>polyY F^q.2*polyB F^q.1:Finset (ERPoly F))
 have h1:polyA0 F^(a-j'-i)∈Submodule.span F (S_A:Set (ERPoly F)):=
  polyA0_pow_mem_span F (a-j'-i)
 have h2:polyYA0B F^lam∈Submodule.span F (S_Y:Set (ERPoly F)):=
  polyYA0B_pow_mem_span F lam
 have h3:polyA0B F^(i-lam)∈Submodule.span F (S_B:Set (ERPoly F)):=
  polyA0B_pow_mem_span F (i-lam)

 set S_AY:Set (ERPoly F):=
  {x | ∃c₀ b₁ c₁,c₀≤a-j'-i∧b₁≤lam∧lam-b₁≤c₁∧c₁≤2*(lam-b₁) ∧
   x=polyY F^(c₀+c₁)*polyB F^b₁}
 have h12:polyA0 F^(a-j'-i)*polyYA0B F^lam∈Submodule.span F S_AY:=by
  refine mul_mem_submodule_of_sets F ?_ h1 h2
  rintro _ hx _ hy
  rw[Finset.mem_coe,Finset.mem_image] at hx hy
  obtain⟨c₀,hc₀,rfl⟩:=hx
  obtain⟨⟨b₁,c₁⟩,hbc₁,rfl⟩:=hy
  rw[Finset.mem_range] at hc₀
  simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hbc₁
  refine Submodule.subset_span ⟨c₀,b₁,c₁,by omega,by omega,hbc₁.2.1,hbc₁.2.2, ?_⟩
  rw[pow_add];ring

 have hpre:polyY F^((p₀-j')-lam)*polyB F^j'*polyA0 F^(a-j'-i) *
   polyYA0B F^lam*polyA0B F^(i-lam) =
   (polyY F^((p₀-j')-lam)*polyB F^j') *
   ((polyA0 F^(a-j'-i)*polyYA0B F^lam)*polyA0B F^(i-lam)):=by ring
 rw[hpre]
 let M:ERPoly F →ₗ[F] ERPoly F:=LinearMap.mulLeft F (polyY F^((p₀-j')-lam)*polyB F^j')
 change M ((polyA0 F^(a-j'-i)*polyYA0B F^lam)*polyA0B F^(i-lam)) ∈
  inputSpan F q₀ w u h_var
 have h123:(polyA0 F^(a-j'-i)*polyYA0B F^lam)*polyA0B F^(i-lam) ∈
   (inputSpan F q₀ w u h_var).comap M:=by
  refine mul_mem_submodule_of_sets F ?_ h12 h3
  rintro _ ⟨c₀,b₁,c₁,hc₀,hb₁,hlo₁,hhi₁,rfl⟩ _ hy
  rw[Finset.mem_coe,Finset.mem_image] at hy
  obtain⟨⟨b₂,c₂⟩,hbc₂,rfl⟩:=hy
  simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hbc₂
  change (polyY F^((p₀-j')-lam)*polyB F^j') *
   ((polyY F^(c₀+c₁)*polyB F^b₁)*(polyY F^c₂*polyB F^b₂))∈inputSpan F q₀ w u h_var
  have hcomb:(polyY F^((p₀-j')-lam)*polyB F^j') *
    ((polyY F^(c₀+c₁)*polyB F^b₁)*(polyY F^c₂*polyB F^b₂)) =
    polyY F^(((p₀-j')-lam)+c₀+c₁+c₂)*polyB F^(j'+b₁+b₂):=by
   simp only[pow_add];ring
  rw[hcomb]
  refine Submodule.subset_span (Finset.mem_image.mpr ⟨(((p₀-j')-lam)+c₀+c₁+c₂,j'+b₁+b₂), ?_,rfl⟩)
  simp only[inputPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  refine⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩<;>omega
 exact h123
private lemma coeff_erTrunc_raw(M:ℕ)(h:ERPoly F)(m:Fin 2 →₀ ℕ):
  (∑k∈h.support.filter (fun k=>erWeight k<M),MvPolynomial.monomial k (h.coeff k)).coeff m =
   if erWeight m<M then h.coeff m else 0:=by
 rw[MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_monomial]
 by_cases hm:m∈h.support.filter (fun k=>erWeight k<M)
 · rw[Finset.sum_eq_single m]
   · simp[(Finset.mem_filter.mp hm).2]
   · intro b _ hbm;simp[hbm]
   · intro h';exact absurd hm h'
 · rw[Finset.sum_eq_zero]
   · simp only[Finset.mem_filter,MvPolynomial.mem_support_iff,not_and] at hm
     split_ifs with hw
     · by_contra hnz;exact hm (Ne.symm hnz) hw
     · rfl
   · intro b hb;have hbm:b≠m:=fun h=>hm (h ▸ hb);simp[hbm]
def erTrunc(M:ℕ):ERPoly F →ₗ[F] ERPoly F where
 toFun f:= ∑m∈f.support.filter (fun m=>erWeight m<M),MvPolynomial.monomial m (f.coeff m)
 map_add' f g:=by
  apply MvPolynomial.ext;intro m
  rw[MvPolynomial.coeff_add,coeff_erTrunc_raw,coeff_erTrunc_raw,coeff_erTrunc_raw,
   MvPolynomial.coeff_add]
  split_ifs<;>simp
 map_smul' c f:=by
  apply MvPolynomial.ext;intro m
  change (∑k∈(c•f).support.filter (fun k=>erWeight k<M),
    MvPolynomial.monomial k ((c•f).coeff k)).coeff m =
   (c • ∑k∈f.support.filter (fun k=>erWeight k<M),
    MvPolynomial.monomial k (f.coeff k)).coeff m
  rw[MvPolynomial.coeff_smul,coeff_erTrunc_raw,coeff_erTrunc_raw,MvPolynomial.coeff_smul,
   smul_eq_mul,smul_eq_mul]
  split_ifs<;>ring
theorem coeff_erTrunc(M:ℕ)(f:ERPoly F)(m:Fin 2 →₀ ℕ):
  (erTrunc F M f).coeff m=if erWeight m<M then f.coeff m else 0:=
 coeff_erTrunc_raw F M f m
theorem erTrunc_eq_zero_of_lead_ge{M:ℕ}{f:ERPoly F}{m:Fin 2 →₀ ℕ}{c:F}
  (hf:HasERLead F f m c)(hge:M≤erWeight m):
  erTrunc F M f=0:=by
 apply MvPolynomial.ext;intro m'
 rw[coeff_erTrunc,MvPolynomial.coeff_zero]
 split_ifs with hw
 · by_contra hnz
   have hmem:m'∈f.support:=MvPolynomial.mem_support_iff.mpr hnz
   by_cases heq:m'=m
   · subst heq;omega
   · have hlt:=hf.2.2 m' hmem heq
     rw[erKey_lt_iff] at hlt
     rcases hlt with h1 | ⟨h1,_⟩<;>omega
 · rfl
theorem hasERLead_erTrunc{M:ℕ}{f:ERPoly F}{m:Fin 2 →₀ ℕ}{c:F}
  (hf:HasERLead F f m c)(hlt:erWeight m<M):
  HasERLead F (erTrunc F M f) m c:=by
 refine⟨hf.1, ?_,fun m' hm' hne=> ?_⟩
 · rw[coeff_erTrunc,if_pos hlt,hf.2.1]
 · rw[MvPolynomial.mem_support_iff,coeff_erTrunc] at hm'
   split_ifs at hm' with hw
   · exact hf.2.2 m' (MvPolynomial.mem_support_iff.mpr hm') hne
   · exact(hm' rfl).elim
theorem linearIndependent_of_hasERLead{ι:Type*} [Fintype ι]
  (v:ι→ERPoly F)(m:ι→(Fin 2 →₀ ℕ))(c:ι→F)
  (hlead:∀i,HasERLead F (v i) (m i) (c i))(hinj:Function.Injective m):
  LinearIndependent F v:=by
 classical
 rw[Fintype.linearIndependent_iff]
 intro coeff hsum
 by_contra hne
 push Not at hne
 obtain⟨i₀,hi₀⟩:=hne
 let S:Finset ι:=Finset.univ.filter fun i=>coeff i≠0
 have hSne:S.Nonempty:=⟨i₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi₀⟩⟩
 obtain⟨im,himS,himMin⟩:=Finset.exists_min_image S (fun i=>erKey (m i)) hSne
 have him_nz:coeff im≠0:=(Finset.mem_filter.mp himS).2
 have hcoeff:=congrArg (fun p:ERPoly F=>p.coeff (m im)) hsum
 rw[MvPolynomial.coeff_zero,MvPolynomial.coeff_sum] at hcoeff
 have hother:∀i∈Finset.univ,i≠im→(coeff i•v i).coeff (m im)=0:=by
  intro i _ hne_i
  rw[MvPolynomial.coeff_smul,smul_eq_mul]
  by_cases hci:coeff i=0
  · rw[hci,zero_mul]
  · have hiS:i∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hci⟩
    have hle:erKey (m im)≤erKey (m i):=himMin i hiS
    have hlt:erKey (m im)<erKey (m i):=
     lt_of_le_of_ne hle (fun heq=>hne_i (hinj (erKey_injective heq)).symm)
    have hv0:(v i).coeff (m im)=0:=by
     by_contra hvnz
     have hmem:m im∈(v i).support:=MvPolynomial.mem_support_iff.mpr hvnz
     have hne_m:m im≠m i:=fun heq=>hne_i (hinj heq).symm
     exact not_lt_of_gt hlt ((hlead i).2.2 (m im) hmem hne_m)
    rw[hv0,mul_zero]
 rw[Finset.sum_eq_single im hother (fun h=>(h (Finset.mem_univ _)).elim),
  MvPolynomial.coeff_smul,smul_eq_mul,(hlead im).2.1] at hcoeff
 exact mul_ne_zero him_nz (hlead im).1 hcoeff
theorem finrank_erTrunc_inputSpan(q₀ w u:ℕ)(h_var:ℤ)(M:ℕ):
  Module.finrank F (Submodule.map (erTrunc F M) (inputSpan F q₀ w u h_var)) =
   ((basisPairs q₀ w u h_var).filter fun p=>p.1+p.2<M).card:=by
 classical
 set B:=basisPairs q₀ w u h_var
 set I:=inputPairs q₀ w u h_var

 let v:B→ERPoly F:=fun p=>basisER F q₀ w u p.1.1 p.1.2
 let m:B→(Fin 2 →₀ ℕ):=fun p=>erMon (p.1.1-p.1.2) p.1.2
 let c:B→F:=fun p=>(-1:F)^(p.1.1-(min p.1.1 (min (w-p.1.1) u)-p.1.2)-p.1.2)
 have hlead:∀p:B,HasERLead F (v p) (m p) (c p):=fun p=>by
  have hp:=p.2
  simp only[B,basisPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp
  exact basisER_hasLead F hp.2.1
 have hinj:Function.Injective m:=by
  intro p₁ p₂ heq
  have h1:p₁.1.2=p₂.1.2:=congrArg (fun f:Fin 2 →₀ ℕ=>f 1) heq
  have h0:p₁.1.1-p₁.1.2=p₂.1.1-p₂.1.2:=congrArg (fun f:Fin 2 →₀ ℕ=>f 0) heq
  have hp1:=p₁.2;have hp2:=p₂.2
  simp only[B,basisPairs,Finset.mem_filter] at hp1 hp2
  apply Subtype.ext;exact Prod.ext (by omega) h1
 have hli:LinearIndependent F v:=linearIndependent_of_hasERLead F v m c hlead hinj

 have hmem:∀p:B,v p∈inputSpan F q₀ w u h_var:=fun p=>basisER_mem_inputSpan F p.2
 let vSub:B→inputSpan F q₀ w u h_var:=fun p=>⟨v p,hmem p⟩
 have hliSub:LinearIndependent F vSub:=hli.of_comp (inputSpan F q₀ w u h_var).subtype
 have hfin:Module.Finite F (inputSpan F q₀ w u h_var):=
  Module.Finite.span_of_finite F (Finset.finite_toSet _)
 have hle_in:Module.finrank F (inputSpan F q₀ w u h_var)≤B.card:=by
  rw[card_basisPairs_eq_inputPairs]
  exact(finrank_span_le_card _).trans (by simpa using Finset.card_image_le)
 have hge_in:B.card≤Module.finrank F (inputSpan F q₀ w u h_var):=by
  simpa[Fintype.card_coe] using hliSub.fintype_card_le_finrank
 have hspan_eq:Submodule.span F (Set.range v)=inputSpan F q₀ w u h_var:=by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw[Submodule.span_le];rintro _ ⟨p,rfl⟩;exact hmem p
  · rw[finrank_span_eq_card hli,Fintype.card_coe];omega

 rw[←hspan_eq,Submodule.map_span, ←Set.range_comp]
 set B_lt:=B.filter fun p=>p.1+p.2<M
 have hrange_eq:Submodule.span F (Set.range (erTrunc F M ∘ v)) =
   Submodule.span F (Set.range fun p:B_lt=>erTrunc F M (v ⟨p.1,(Finset.mem_filter.mp p.2).1⟩)):=by
  apply le_antisymm
  · rw[Submodule.span_le]
    rintro _ ⟨p,rfl⟩
    by_cases hlt:p.1.1+p.1.2<M
    · exact Submodule.subset_span ⟨⟨p.1,Finset.mem_filter.mpr ⟨p.2,hlt⟩⟩,rfl⟩
    · have hw:erWeight (m p)=p.1.1+p.1.2:=by
       have hp:=p.2;simp only[B,basisPairs,Finset.mem_filter] at hp
       simp only[m,erWeight_erMon];omega
      change erTrunc F M (v p)∈_
      rw[erTrunc_eq_zero_of_lead_ge F (hlead p) (by omega)]
      exact Submodule.zero_mem _
  · rw[Submodule.span_le]
    rintro _ ⟨p,rfl⟩
    exact Submodule.subset_span ⟨⟨p.1,(Finset.mem_filter.mp p.2).1⟩,rfl⟩
 rw[hrange_eq]
 have hli_trunc:LinearIndependent F (fun p:B_lt=>erTrunc F M (v ⟨p.1,(Finset.mem_filter.mp p.2).1⟩)):=by
  refine linearIndependent_of_hasERLead F _ (fun p=>m ⟨p.1,(Finset.mem_filter.mp p.2).1⟩)
   (fun p=>c ⟨p.1,(Finset.mem_filter.mp p.2).1⟩) ?_ ?_
  · intro p
    have hp:=Finset.mem_filter.mp p.2
    have hbp:=hp.1;simp only[B,basisPairs,Finset.mem_filter] at hbp
    have hw:erWeight (m ⟨p.1,hp.1⟩)<M:=by simp only[m,erWeight_erMon];omega
    exact hasERLead_erTrunc F (hlead ⟨p.1,hp.1⟩) hw
  · intro p₁ p₂ heq
    have hsub:(⟨p₁.1,(Finset.mem_filter.mp p₁.2).1⟩:B)=⟨p₂.1,(Finset.mem_filter.mp p₂.2).1⟩:=
     hinj heq
    exact Subtype.ext (congrArg (fun x:B=>x.1) hsub)
 rw[finrank_span_eq_card hli_trunc,Fintype.card_coe]
private lemma erTrunc_mul_polyY_idem(M:ℕ)(f g:ERPoly F):
  erTrunc F M (f*g)=erTrunc F M (erTrunc F M f*erTrunc F M g):=by
 apply MvPolynomial.ext;intro m
 rw[coeff_erTrunc,coeff_erTrunc]
 split_ifs with hw
 · rw[MvPolynomial.coeff_mul,MvPolynomial.coeff_mul]
   apply Finset.sum_congr rfl
   rintro ⟨a,b⟩ hab
   rw[Finset.mem_antidiagonal] at hab
   have hwa:erWeight a+erWeight b=erWeight m:=by
    rw[←hab];unfold erWeight;simp;ring
   have ha:erWeight a<M:=by omega
   have hb:erWeight b<M:=by omega
   rw[coeff_erTrunc,coeff_erTrunc,if_pos ha,if_pos hb]
 · rfl
private lemma erTrunc_polyY_mul_inv(M:ℕ)(f:ERPoly F):
  erTrunc F M ((∑k∈Finset.range M,(MvPolynomial.X 0-MvPolynomial.X 1:ERPoly F)^k) *
   (polyY F*f))=erTrunc F M f:=by
 let t:ERPoly F:=MvPolynomial.X 0-MvPolynomial.X 1
 have hY:polyY F=1-t:=by unfold polyY t;ring
 have hgeom:(∑k∈Finset.range M,t^k)*(1-t)=1-t^M:=by
  induction M with
  | zero=>simp
  | succ k ih=>rw[Finset.sum_range_succ,add_mul,ih];ring
 rw[←mul_assoc,hY,hgeom,sub_mul,one_mul,map_sub]
 have hz:erTrunc F M (t^M*f)=0:=by
  apply MvPolynomial.ext;intro m
  rw[coeff_erTrunc,MvPolynomial.coeff_zero]
  split_ifs with hw
  · rw[MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hab
    rw[Finset.mem_antidiagonal] at hab
    by_cases ha:(t^M).coeff a=0
    · rw[ha,zero_mul]
    · exfalso

      have hwt_t:∀n (x:Fin 2 →₀ ℕ),(t^n).coeff x≠0→n≤erWeight x:=by
       intro n
       induction n with
       | zero=>intro _ _;exact Nat.zero_le _
       | succ n ihn=>
        intro x hx
        rw[pow_succ,MvPolynomial.coeff_mul] at hx
        obtain⟨⟨u,v⟩,huv,hnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hx
        rw[Finset.mem_antidiagonal] at huv
        have hu:=ihn u (left_ne_zero_of_mul hnz)
        have hv:1≤erWeight v:=by
         have hvnz:=right_ne_zero_of_mul hnz
         dsimp only[t] at hvnz
         rw[MvPolynomial.coeff_sub,MvPolynomial.coeff_X',MvPolynomial.coeff_X'] at hvnz
         by_cases h0:Finsupp.single (0:Fin 2) 1=v
         · subst h0;simp[erWeight]
         · by_cases h1:Finsupp.single (1:Fin 2) 1=v
           · subst h1;simp[erWeight]
           · simp[h0,h1] at hvnz
        have hadd:erWeight x=erWeight u+erWeight v:=by
         rw[←huv];unfold erWeight;simp;ring
        omega
      have haM:=hwt_t M a ha
      have hadd:erWeight m=erWeight a+erWeight b:=by
       rw[←hab];unfold erWeight;simp;ring
      omega
  · rfl
 rw[hz,sub_zero]
theorem finrank_erTrunc_mul_polyY_pow(M d:ℕ)(U:Submodule F (ERPoly F)):
  Module.finrank F (Submodule.map (erTrunc F M) (Submodule.map (LinearMap.mulLeft F (polyY F^d)) U)) =
   Module.finrank F (Submodule.map (erTrunc F M) U):=by
 induction d with
 | zero=>
  have h1:LinearMap.mulLeft F (polyY F^0)=LinearMap.id:=by
   ext x;simp
  rw[h1,Submodule.map_id]
 | succ d ih=>
  have hstep:Submodule.map (erTrunc F M) (Submodule.map (LinearMap.mulLeft F (polyY F^(d+1))) U) =
    Submodule.map (erTrunc F M) (Submodule.map (LinearMap.mulLeft F (polyY F))
     (Submodule.map (LinearMap.mulLeft F (polyY F^d)) U)):=by
   rw[←Submodule.map_comp, ←Submodule.map_comp, ←Submodule.map_comp]
   congr 1;apply LinearMap.ext;intro x
   change erTrunc F M (polyY F^(d+1)*x)=erTrunc F M (polyY F*(polyY F^d*x))
   rw[pow_succ];ring_nf
  rw[hstep, ←ih]
  set V:=Submodule.map (LinearMap.mulLeft F (polyY F^d)) U
  let T:ERPoly F →ₗ[F] ERPoly F:=(erTrunc F M).comp (LinearMap.mulLeft F (polyY F))
  let invP:ERPoly F:= ∑k∈Finset.range M,(MvPolynomial.X 0-MvPolynomial.X 1:ERPoly F)^k
  let S:ERPoly F →ₗ[F] ERPoly F:=(erTrunc F M).comp (LinearMap.mulLeft F invP)
  have hmap:Submodule.map (erTrunc F M) (Submodule.map (LinearMap.mulLeft F (polyY F)) V) =
    Submodule.map T (Submodule.map (erTrunc F M) V):=by
   ext y;simp only[Submodule.mem_map,LinearMap.comp_apply,LinearMap.mulLeft_apply,T]
   constructor
   · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
     refine⟨erTrunc F M x,⟨x,hx,rfl⟩, ?_⟩
     rw[erTrunc_mul_polyY_idem F M (polyY F) x,
      erTrunc_mul_polyY_idem F M (polyY F) (erTrunc F M x)]
     have hidem:erTrunc F M (erTrunc F M x)=erTrunc F M x:=by
      apply MvPolynomial.ext;intro m;rw[coeff_erTrunc,coeff_erTrunc];split_ifs<;>rfl
     rw[hidem]
   · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
     refine⟨polyY F*x,⟨x,hx,rfl⟩, ?_⟩
     rw[erTrunc_mul_polyY_idem F M (polyY F) x,
      erTrunc_mul_polyY_idem F M (polyY F) (erTrunc F M x)]
     have hidem:erTrunc F M (erTrunc F M x)=erTrunc F M x:=by
      apply MvPolynomial.ext;intro m;rw[coeff_erTrunc,coeff_erTrunc];split_ifs<;>rfl
     rw[hidem]
  rw[hmap]
  let W:=Submodule.map (erTrunc F M) V
  have hinjT:Function.Injective (T.domRestrict W):=by
   intro x y hxy
   apply Subtype.ext
   obtain⟨a,_,ha⟩:=x.2
   obtain⟨b,_,hb⟩:=y.2
   have hST (z:ERPoly F):S (T (erTrunc F M z))=erTrunc F M z:=by
    change erTrunc F M (invP*erTrunc F M (polyY F*erTrunc F M z))=erTrunc F M z
    have hidem (u:ERPoly F):erTrunc F M (erTrunc F M u)=erTrunc F M u:=by
     apply MvPolynomial.ext;intro m;rw[coeff_erTrunc,coeff_erTrunc];split_ifs<;>rfl
    rw[erTrunc_mul_polyY_idem F M invP (erTrunc F M (polyY F*erTrunc F M z)),
     hidem (polyY F*erTrunc F M z), ←erTrunc_mul_polyY_idem F M invP (polyY F*erTrunc F M z)]
    have h1:=erTrunc_polyY_mul_inv F M (erTrunc F M z)
    simpa[invP,hidem z] using h1
   have h1:=congrArg S hxy
   change S (T x.1)=S (T y.1) at h1
   rw[←ha, ←hb,hST a,hST b] at h1
   exact ha.symm.trans (h1.trans hb)
  have hrangeW:LinearMap.range (T.domRestrict W)=Submodule.map T W:=by
   ext y;simp[W]
  rw[←hrangeW]
  exact(LinearEquiv.ofInjective (T.domRestrict W) hinjT).finrank_eq.symm
end BasisInER
section LocalOrdContact
open Classical
variable(F:Type*)[Field F]
abbrev LocalJet(F:Type*) [CommRing F]:=MvPolynomial (Fin 3) (Polynomial F)
def LocalTri(S D w t u:ℕ):Submodule F (LocalJet F) where
 carrier:={P | ∀e a, ¬ (TriSupport D w t u e∧a<S)→(P.coeff e).coeff a=0}
 zero_mem':=by intro _ _ _;simp
 add_mem':=by
  intro P Q hP hQ e a hne
  rw[MvPolynomial.coeff_add,Polynomial.coeff_add,hP e a hne,hQ e a hne,add_zero]
 smul_mem':=by
  intro c P hP e a hne
  have h1:((c•P).coeff e).coeff a=c*(P.coeff e).coeff a:=by
   simp[MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
  rw[h1,hP e a hne,mul_zero]
def localShear:LocalJet F →ₐ[Polynomial F] LocalJet F:=
 MvPolynomial.aeval
  ![MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
    MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2 +
    MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0,
   MvPolynomial.X 1,
   MvPolynomial.X 2]
private lemma coeff_localTrunc_raw(S:ℕ)(H:LocalJet F)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((∑d∈H.support,MvPolynomial.monomial d
   (∑b∈(H.coeff d).support.filter (· < S),Polynomial.monomial b ((H.coeff d).coeff b))).coeff e).coeff a =
   if a<S then (H.coeff e).coeff a else 0:=by
 rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 simp_rw [MvPolynomial.coeff_monomial]
 by_cases he:e∈H.support
 · rw[Finset.sum_eq_single e]
   · rw[if_pos rfl,Polynomial.finsetSum_coeff]
     simp_rw [Polynomial.coeff_monomial]
     by_cases ha:a∈(H.coeff e).support.filter (· < S)
     · rw[Finset.sum_eq_single a]
       · simp[(Finset.mem_filter.mp ha).2]
       · intro b _ hba;simp[hba]
       · intro h';exact absurd ha h'
     · rw[Finset.sum_eq_zero]
       · simp only[Finset.mem_filter,Polynomial.mem_support_iff,not_and] at ha
         split_ifs with hlt
         · by_contra hnz;exact ha (Ne.symm hnz) hlt
         · rfl
       · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb);simp[hba]
   · intro d _ hde;simp[hde]
   · intro h';exact absurd he h'
 · rw[Finset.sum_eq_zero]
   · rw[MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero]
     split_ifs<;>rfl
   · intro d hd;have hde:d≠e:=fun h=>he (h ▸ hd);simp[hde]
def localTrunc(S:ℕ):LocalJet F →ₗ[F] LocalJet F where
 toFun P:= ∑e∈P.support,MvPolynomial.monomial e
  (∑a∈(P.coeff e).support.filter (· < S),Polynomial.monomial a ((P.coeff e).coeff a))
 map_add' P Q:=by
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  rw[MvPolynomial.coeff_add,Polynomial.coeff_add,coeff_localTrunc_raw,coeff_localTrunc_raw,
   coeff_localTrunc_raw,MvPolynomial.coeff_add,Polynomial.coeff_add]
  split_ifs<;>simp
 map_smul' c P:=by
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  change ((∑d∈(c•P).support,MvPolynomial.monomial d
    (∑b∈((c•P).coeff d).support.filter (· < S),Polynomial.monomial b (((c•P).coeff d).coeff b))).coeff e).coeff a =
   ((c • ∑d∈P.support,MvPolynomial.monomial d
    (∑b∈(P.coeff d).support.filter (· < S),Polynomial.monomial b ((P.coeff d).coeff b))).coeff e).coeff a
  rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,coeff_localTrunc_raw,coeff_localTrunc_raw,
   MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul,smul_eq_mul]
  split_ifs<;>ring
theorem coeff_localTrunc(S:ℕ)(P:LocalJet F)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((localTrunc F S P).coeff e).coeff a=if a<S then (P.coeff e).coeff a else 0:=
 coeff_localTrunc_raw F S P e a
def localOrdContact(S D w t u:ℕ):LocalTri F S D w t u →ₗ[F] LocalJet F:=
 ((localTrunc F S).comp ((localShear F).restrictScalars F).toLinearMap).domRestrict
  (LocalTri F S D w t u)
private def jetMon(e₀ e₁ e₂:ℕ):Fin 3 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![e₀,e₁,e₂]
@[simp] private lemma jetMon_zero (e₀ e₁ e₂:ℕ):jetMon e₀ e₁ e₂ 0=e₀:=rfl
@[simp] private lemma jetMon_one (e₀ e₁ e₂:ℕ):jetMon e₀ e₁ e₂ 1=e₁:=rfl
@[simp] private lemma jetMon_two (e₀ e₁ e₂:ℕ):jetMon e₀ e₁ e₂ 2=e₂:=rfl
private lemma coeff_erToBlock_raw(q:ℕ)(v:ℤ)(H:ERPoly F)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((∑m∈H.support.filter (fun m=>m 0+m 1≤q∧0≤(q:ℤ)+v+erWeight m),
   MvPolynomial.monomial (jetMon (m 1) (q-m 0-m 1) (m 0))
    (Polynomial.monomial ((q:ℤ)+v+erWeight m).toNat (H.coeff m))).coeff e).coeff a =
   if e 0+e 1+e 2=q∧(a:ℤ)=(q:ℤ)+v+(e 2+2*e 0) then
    H.coeff (erMon (e 2) (e 0))
   else 0:=by
 rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 simp_rw [MvPolynomial.coeff_monomial]
 set m0:=erMon (e 2) (e 0)
 by_cases hcond:e 0+e 1+e 2=q∧(a:ℤ)=(q:ℤ)+v+(e 2+2*e 0)
 · rw[if_pos hcond]
   have heq_e:jetMon (m0 1) (q-m0 0-m0 1) (m0 0)=e:=by
    ext j;fin_cases j<;>simp[m0]<;>omega
   have heq_a:((q:ℤ)+v+erWeight m0).toNat=a:=by
    have:erWeight m0=e 2+2*e 0:=by simp[erWeight,m0]
    omega
   by_cases hm0:m0∈H.support.filter (fun m=>m 0+m 1≤q∧0≤(q:ℤ)+v+erWeight m)
   · rw[Finset.sum_eq_single m0]
     · rw[if_pos heq_e,Polynomial.coeff_monomial,Finsupp.single_apply,if_pos heq_a]
     · intro m _ hmne
       by_cases hjm:jetMon (m 1) (q-m 0-m 1) (m 0)=e
       · exfalso;apply hmne;ext j
         have h0:m 0=e 2:=congrArg (fun x:Fin 3 →₀ ℕ=>x 2) hjm
         have h1:m 1=e 0:=congrArg (fun x:Fin 3 →₀ ℕ=>x 0) hjm
         fin_cases j<;>simp[m0,h0,h1]
       · rw[if_neg hjm,Polynomial.coeff_zero]
     · intro h';exact absurd hm0 h'
   · rw[Finset.sum_eq_zero]
     · simp only[Finset.mem_filter,MvPolynomial.mem_support_iff,not_and] at hm0
       by_contra hnz
       exact hm0 (Ne.symm hnz) (by simp[m0];omega) (by simp[erWeight,m0];omega)
     · intro m hm
       by_cases hjm:jetMon (m 1) (q-m 0-m 1) (m 0)=e
       · exfalso;apply hm0
         have hm_eq:m=m0:=by
          ext j
          have h0:m 0=e 2:=congrArg (fun x:Fin 3 →₀ ℕ=>x 2) hjm
          have h1:m 1=e 0:=congrArg (fun x:Fin 3 →₀ ℕ=>x 0) hjm
          fin_cases j<;>simp[m0,h0,h1]
         rwa[←hm_eq]
       · rw[if_neg hjm,Polynomial.coeff_zero]
 · rw[if_neg hcond]
   apply Finset.sum_eq_zero
   intro m hm
   have hmf:=(Finset.mem_filter.mp hm).2
   by_cases hjm:jetMon (m 1) (q-m 0-m 1) (m 0)=e
   · rw[if_pos hjm,Polynomial.coeff_monomial,Finsupp.single_apply]
     have h0:m 0=e 2:=congrArg (fun x:Fin 3 →₀ ℕ=>x 2) hjm
     have h1:m 1=e 0:=congrArg (fun x:Fin 3 →₀ ℕ=>x 0) hjm
     have h2:q-m 0-m 1=e 1:=congrArg (fun x:Fin 3 →₀ ℕ=>x 1) hjm
     have ha_ne:((q:ℤ)+v+erWeight m).toNat≠a:=by
      intro hae;apply hcond;refine⟨by omega, ?_⟩
      have hwm:erWeight m=e 2+2*e 0:=by unfold erWeight;omega
      omega
     rw[if_neg ha_ne]
   · rw[if_neg hjm,Polynomial.coeff_zero]
private def erToBlock(q:ℕ)(v:ℤ):ERPoly F →ₗ[F] LocalJet F where
 toFun f:= ∑m∈f.support.filter (fun m=>m 0+m 1≤q∧0≤(q:ℤ)+v+erWeight m),
  MvPolynomial.monomial (jetMon (m 1) (q-m 0-m 1) (m 0))
   (Polynomial.monomial ((q:ℤ)+v+erWeight m).toNat (f.coeff m))
 map_add' f g:=by
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  rw[MvPolynomial.coeff_add,Polynomial.coeff_add,coeff_erToBlock_raw,coeff_erToBlock_raw,
   coeff_erToBlock_raw,MvPolynomial.coeff_add]
  split_ifs<;>simp
 map_smul' c f:=by
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  change ((∑m∈(c•f).support.filter (fun m=>m 0+m 1≤q∧0≤(q:ℤ)+v+erWeight m),
    MvPolynomial.monomial (jetMon (m 1) (q-m 0-m 1) (m 0))
     (Polynomial.monomial ((q:ℤ)+v+erWeight m).toNat ((c•f).coeff m))).coeff e).coeff a =
   ((c • ∑m∈f.support.filter (fun m=>m 0+m 1≤q∧0≤(q:ℤ)+v+erWeight m),
    MvPolynomial.monomial (jetMon (m 1) (q-m 0-m 1) (m 0))
     (Polynomial.monomial ((q:ℤ)+v+erWeight m).toNat (f.coeff m))).coeff e).coeff a
  rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,coeff_erToBlock_raw,coeff_erToBlock_raw,
   MvPolynomial.coeff_smul,smul_eq_mul,smul_eq_mul]
  split_ifs<;>ring
private lemma coeff_erToBlock(q:ℕ)(v:ℤ)(f:ERPoly F)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((erToBlock F q v f).coeff e).coeff a =
   if e 0+e 1+e 2=q∧(a:ℤ)=(q:ℤ)+v+(e 2+2*e 0) then
    f.coeff (erMon (e 2) (e 0))
   else 0:=
 coeff_erToBlock_raw F q v f e a
private theorem localShear_monomial_eq_erToBlock{S q j i a:ℕ}{v:ℤ}
  (hj:j≤q)(hi:i≤j)(hv:(a:ℤ)=v+(j+i:ℕ)):
  localTrunc F S (localShear F (MvPolynomial.monomial (jetMon (q-j) (j-i) i)
   (Polynomial.monomial a (1:F)))) =
   erToBlock F q v (erTrunc F ((S:ℤ)-q-v).toNat (polyY F^(q-j)*MvPolynomial.X 0^i)):=by


 have hL:localShear F (MvPolynomial.monomial (jetMon (q-j) (j-i) i)
   (Polynomial.monomial a (1:F))) =
   MvPolynomial.C (Polynomial.monomial a (1:F)) *
    (MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
     MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2 +
     MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0)^(q-j) *
    MvPolynomial.X 1^(j-i)*MvPolynomial.X 2^i:=by
  rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro k;simp),
   Fin.prod_univ_three]
  simp only[localShear,jetMon_zero,jetMon_one,jetMon_two,
   Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
   Matrix.tail_cons,MvPolynomial.aeval_C,MvPolynomial.aeval_X,map_mul,map_pow,
   Algebra.algebraMap_eq_smul_one,MvPolynomial.smul_eq_C_mul,mul_one]
  ring


 have hYpow:∀k:ℕ,
   (MvPolynomial.C (Polynomial.X:Polynomial F)*MvPolynomial.X 1 -
    MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2 +
    MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0:LocalJet F)^k =
   ∑m∈(polyY F^k).support,
    MvPolynomial.monomial (jetMon (m 1) (k-m 0-m 1) (m 0))
     (Polynomial.monomial (k+erWeight m) ((polyY F^k).coeff m)):=by
  intro k
  induction k with
  | zero=>
   simp only[pow_zero,MvPolynomial.support_one,Finset.sum_singleton,MvPolynomial.coeff_one,
    ite_true,Finsupp.coe_zero,Pi.zero_apply,Nat.sub_zero,erWeight,mul_zero,add_zero]
   have h0:jetMon 0 0 0=0:=by ext s;fin_cases s<;>simp[jetMon]
   rw[h0,Polynomial.monomial_zero_left,MvPolynomial.monomial_zero',Polynomial.C_1,map_one]
  | succ k ih=>




   rw[pow_succ,ih]

   set P1:LocalJet F:=
    MvPolynomial.C (Polynomial.X:Polynomial F)*MvPolynomial.X 1 -
    MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2 +
    MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0

   have hP1:P1=MvPolynomial.monomial (jetMon 0 1 0) (Polynomial.monomial 1 (1:F)) -
     MvPolynomial.monomial (jetMon 0 0 1) (Polynomial.monomial 2 (1:F)) +
     MvPolynomial.monomial (jetMon 1 0 0) (Polynomial.monomial 3 (1:F)):=by
    have hm010:jetMon 0 1 0=Finsupp.single (1:Fin 3) 1:=by ext s;fin_cases s<;>simp
    have hm001:jetMon 0 0 1=Finsupp.single (2:Fin 3) 1:=by ext s;fin_cases s<;>simp
    have hm100:jetMon 1 0 0=Finsupp.single (0:Fin 3) 1:=by ext s;fin_cases s<;>simp
    simp only[P1,hm010,hm001,hm100,Polynomial.monomial_one_right_eq_X_pow,
     pow_one,MvPolynomial.X,MvPolynomial.C_mul_monomial,mul_one]
   have hsupp_le:∀n (m:Fin 2 →₀ ℕ),m∈(polyY F^n).support→m 0+m 1≤n:=by
    intro n
    induction n with
    | zero=>
     intro m hm;rw[pow_zero,MvPolynomial.support_one,Finset.mem_singleton] at hm
     subst hm;simp
    | succ n ihn=>
     intro m hm
     rw[pow_succ,MvPolynomial.mem_support_iff,MvPolynomial.coeff_mul] at hm
     obtain⟨⟨u,v⟩,huv,hnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hm
     rw[Finset.mem_antidiagonal] at huv
     have hu:=ihn u (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz))
     have hv:v 0+v 1≤1:=by
      have hvnz:=right_ne_zero_of_mul hnz
      unfold polyY at hvnz
      rw[MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_one,
       MvPolynomial.coeff_X',MvPolynomial.coeff_X'] at hvnz
      by_cases h0:(0:Fin 2 →₀ ℕ)=v
      · subst h0;simp
      · by_cases h1:Finsupp.single (0:Fin 2) 1=v
        · subst h1;simp
        · by_cases h2:Finsupp.single (1:Fin 2) 1=v
          · subst h2;simp
          · simp[h0,h1,h2] at hvnz
     rw[←huv];simp;omega

   have hsum_c:∀n (f:ERPoly F),(∀m∈f.support,m 0+m 1≤n) →
     ∀e d,((∑m∈f.support,MvPolynomial.monomial (jetMon (m 1) (n-m 0-m 1) (m 0))
      (Polynomial.monomial (n+erWeight m) (f.coeff m))).coeff e).coeff d =
      if e 0+e 1+e 2=n∧d=n+(e 2+2*e 0) then f.coeff (erMon (e 2) (e 0)) else 0:=by
    intro n f hf e d
    have:=coeff_erToBlock F n 0 f e d
    have hfilt:f.support.filter (fun m=>m 0+m 1≤n∧0≤(n:ℤ)+0+erWeight m)=f.support:=by
     ext m;simp only[Finset.mem_filter,and_iff_left_iff_imp]
     intro hm;exact⟨hf m hm,by positivity⟩
    have heq_f:erToBlock F n 0 f= ∑m∈f.support,
      MvPolynomial.monomial (jetMon (m 1) (n-m 0-m 1) (m 0))
       (Polynomial.monomial (n+erWeight m) (f.coeff m)):=by
     change ∑m∈f.support.filter (fun m=>m 0+m 1≤n∧0≤(n:ℤ)+0+erWeight m),_=_
     rw[hfilt]
     refine Finset.sum_congr rfl fun m _=> ?_
     congr 2
    rw[←heq_f,this]
    by_cases h1:e 0+e 1+e 2=n∧d=n+(e 2+2*e 0)
    · rw[if_pos h1,if_pos ⟨h1.1,by omega⟩]
    · rw[if_neg h1,if_neg (fun h2=>h1 ⟨h2.1,by omega⟩)]
   apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro d
   rw[hsum_c (k+1) (polyY F^(k+1)) (hsupp_le (k+1)) e d]
   rw[hP1,mul_add,mul_sub,MvPolynomial.coeff_add,MvPolynomial.coeff_sub,
    Polynomial.coeff_add,Polynomial.coeff_sub]

   have hshift (s:Fin 3 →₀ ℕ) (w0:ℕ) (H:LocalJet F):
     ((H*MvPolynomial.monomial s (Polynomial.monomial w0 (1:F))).coeff e).coeff d =
      if s≤e∧w0≤d then (H.coeff (e-s)).coeff (d-w0) else 0:=by
    rw[MvPolynomial.coeff_mul]
    by_cases hle:s≤e
    · rw[Finset.sum_eq_single (e-s,s)]
      · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.monomial_one_right_eq_X_pow,
         Polynomial.coeff_mul_X_pow']
        by_cases hd:w0≤d
        · rw[if_pos hd,if_pos ⟨hle,hd⟩]
        · rw[if_neg hd,if_neg (fun h=>hd h.2)]
      · rintro ⟨u,v'⟩ huv hne
        rw[MvPolynomial.coeff_monomial]
        split_ifs with hvs
        · exfalso;subst hvs;apply hne;exact Prod.ext (by
           rw[Finset.mem_antidiagonal] at huv;rw[←huv];exact(add_tsub_cancel_right u s).symm) rfl
        · rw[mul_zero]
      · intro hnot;exfalso;apply hnot
        rw[Finset.mem_antidiagonal];exact tsub_add_cancel_of_le hle
    · rw[Finset.sum_eq_zero]
      · simp[hle]
      · rintro ⟨u,v'⟩ huv
        rw[MvPolynomial.coeff_monomial]
        split_ifs with hvs
        · exfalso;subst hvs;apply hle
          rw[Finset.mem_antidiagonal] at huv;rw[←huv];exact le_add_self
        · rw[mul_zero]
   rw[hshift,hshift,hshift]
   have hS:=hsum_c k (polyY F^k) (hsupp_le k)
   rw[hS,hS,hS]

   have hpoly:(polyY F^(k+1)).coeff (erMon (e 2) (e 0)) =
     (polyY F^k).coeff (erMon (e 2) (e 0)) -
     (if 1≤e 2 then (polyY F^k).coeff (erMon (e 2-1) (e 0)) else 0) +
     (if 1≤e 0 then (polyY F^k).coeff (erMon (e 2) (e 0-1)) else 0):=by
    rw[pow_succ,polyY,mul_add,mul_sub,mul_one,MvPolynomial.coeff_add,MvPolynomial.coeff_sub]
    have hX0c (f:ERPoly F) (m:Fin 2 →₀ ℕ):
      (f*MvPolynomial.X 0).coeff m=if 1≤ m 0 then f.coeff (m-Finsupp.single 0 1) else 0:=by
     rw[MvPolynomial.X,MvPolynomial.coeff_mul_monomial']
     have hle:Finsupp.single (0:Fin 2) 1≤ m↔1≤ m 0:=by
      constructor
      · intro h;simpa using h 0
      · intro h j;fin_cases j<;>simp[h]
     by_cases h1:1≤ m 0
     · rw[if_pos (hle.mpr h1),if_pos h1,mul_one]
     · rw[if_neg (mt hle.mp h1),if_neg h1]
    have hX1c (f:ERPoly F) (m:Fin 2 →₀ ℕ):
      (f*MvPolynomial.X 1).coeff m=if 1≤ m 1 then f.coeff (m-Finsupp.single 1 1) else 0:=by
     rw[MvPolynomial.X,MvPolynomial.coeff_mul_monomial']
     have hle:Finsupp.single (1:Fin 2) 1≤ m↔1≤ m 1:=by
      constructor
      · intro h;simpa using h 1
      · intro h j;fin_cases j<;>simp[h]
     by_cases h1:1≤ m 1
     · rw[if_pos (hle.mpr h1),if_pos h1,mul_one]
     · rw[if_neg (mt hle.mp h1),if_neg h1]
    rw[hX0c,hX1c]
    have hs0:erMon (e 2) (e 0)-Finsupp.single 0 1=erMon (e 2-1) (e 0):=by
     ext j;fin_cases j<;>simp
    have hs1:erMon (e 2) (e 0)-Finsupp.single 1 1=erMon (e 2) (e 0-1):=by
     ext j;fin_cases j<;>simp
    simp only[erMon_zero,erMon_one,hs0,hs1]

   have hj010:jetMon 0 1 0≤e↔1≤e 1:=by
    constructor
    · intro h;simpa[jetMon] using h 1
    · intro h s;fin_cases s<;>simp[jetMon,h]
   have hj001:jetMon 0 0 1≤e↔1≤e 2:=by
    constructor
    · intro h;simpa[jetMon] using h 2
    · intro h s;fin_cases s<;>simp[jetMon,h]
   have hj100:jetMon 1 0 0≤e↔1≤e 0:=by
    constructor
    · intro h;simpa[jetMon] using h 0
    · intro h s;fin_cases s<;>simp[jetMon,h]
   have he010:∀s,(e-jetMon 0 1 0) s= ![e 0,e 1-1,e 2] s:=by
    intro s;fin_cases s<;>simp[jetMon]
   have he001:∀s,(e-jetMon 0 0 1) s= ![e 0,e 1,e 2-1] s:=by
    intro s;fin_cases s<;>simp[jetMon]
   have he100:∀s,(e-jetMon 1 0 0) s= ![e 0-1,e 1,e 2] s:=by
    intro s;fin_cases s<;>simp[jetMon]
   simp only[hj010,hj001,hj100,he010,he001,he100,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
   by_cases hcond:e 0+e 1+e 2=k+1∧d=k+1+(e 2+2*e 0)
   · rw[if_pos hcond,hpoly]
     have ht1:(if 1≤e 1∧1≤d then
       if e 0+(e 1-1)+e 2=k∧d-1=k+(e 2+2*e 0) then
        (polyY F^k).coeff (erMon (e 2) (e 0)) else 0 else 0) =
       (polyY F^k).coeff (erMon (e 2) (e 0)):=by
      by_cases h1:1≤e 1
      · rw[if_pos ⟨h1,by omega⟩,if_pos ⟨by omega,by omega⟩]
      · rw[if_neg (by omega)]
        symm;by_contra hnz
        have hle:=hsupp_le k (erMon (e 2) (e 0)) (MvPolynomial.mem_support_iff.mpr hnz)
        simp at hle;omega
     have ht2:(if 1≤e 2∧2≤d then
       if e 0+e 1+(e 2-1)=k∧d-2=k+(e 2-1+2*e 0) then
        (polyY F^k).coeff (erMon (e 2-1) (e 0)) else 0 else 0) =
       if 1≤e 2 then (polyY F^k).coeff (erMon (e 2-1) (e 0)) else 0:=by
      by_cases h2:1≤e 2
      · rw[if_pos ⟨h2,by omega⟩,if_pos ⟨by omega,by omega⟩,if_pos h2]
      · rw[if_neg (by omega),if_neg h2]
     have ht3:(if 1≤e 0∧3≤d then
       if e 0-1+e 1+e 2=k∧d-3=k+(e 2+2*(e 0-1)) then
        (polyY F^k).coeff (erMon (e 2) (e 0-1)) else 0 else 0) =
       if 1≤e 0 then (polyY F^k).coeff (erMon (e 2) (e 0-1)) else 0:=by
      by_cases h0:1≤e 0
      · rw[if_pos ⟨h0,by omega⟩,if_pos ⟨by omega,by omega⟩,if_pos h0]
      · rw[if_neg (by omega),if_neg h0]
     rw[ht1,ht2,ht3]
   · rw[if_neg hcond]
     have h1:(if 1≤e 1∧1≤d then
       if e 0+(e 1-1)+e 2=k∧d-1=k+(e 2+2*e 0) then
        (polyY F^k).coeff (erMon (e 2) (e 0)) else 0 else 0)=0:=by
      split_ifs with ha hb
      · exfalso;apply hcond;omega
      · rfl
      · rfl
     have h2:(if 1≤e 2∧2≤d then
       if e 0+e 1+(e 2-1)=k∧d-2=k+(e 2-1+2*e 0) then
        (polyY F^k).coeff (erMon (e 2-1) (e 0)) else 0 else 0)=0:=by
      split_ifs with ha hb
      · exfalso;apply hcond;omega
      · rfl
      · rfl
     have h3:(if 1≤e 0∧3≤d then
       if e 0-1+e 1+e 2=k∧d-3=k+(e 2+2*(e 0-1)) then
        (polyY F^k).coeff (erMon (e 2) (e 0-1)) else 0 else 0)=0:=by
      split_ifs with ha hb
      · exfalso;apply hcond;omega
      · rfl
      · rfl
     rw[h1,h2,h3,sub_zero,add_zero]

 apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro d
 rw[coeff_localTrunc,coeff_erToBlock,coeff_erTrunc,hL,hYpow (q-j)]

 have hmul_sum:(MvPolynomial.C (Polynomial.monomial a (1:F)) *
   (∑m∈(polyY F^(q-j)).support,
    MvPolynomial.monomial (jetMon (m 1) (q-j-m 0-m 1) (m 0))
     (Polynomial.monomial (q-j+erWeight m) ((polyY F^(q-j)).coeff m))) *
   MvPolynomial.X 1^(j-i)*MvPolynomial.X 2^i) =
   ∑m∈(polyY F^(q-j)).support,
    MvPolynomial.monomial (jetMon (m 1) (q-j-m 0-m 1+(j-i)) (m 0+i))
     (Polynomial.monomial (a+(q-j+erWeight m)) ((polyY F^(q-j)).coeff m)):=by
  rw[Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _=> ?_
  rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
   MvPolynomial.C_mul_monomial,MvPolynomial.monomial_mul_monomial,
   MvPolynomial.monomial_mul_monomial,Polynomial.monomial_mul_monomial,
   one_mul,mul_one,mul_one]
  apply congrArg (fun d=>MvPolynomial.monomial d _)
  ext s;fin_cases s<;>simp
 rw[hmul_sum,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 simp_rw [MvPolynomial.coeff_monomial]
 have hsupp_le:∀m∈(polyY F^(q-j)).support,m 0+m 1≤q-j:=by
  intro m hm
  have hstep:∀n (x:Fin 2 →₀ ℕ),x∈(polyY F^n).support→x 0+x 1≤n:=by
   intro n;induction n with
   | zero=>
    intro x hx;rw[pow_zero,MvPolynomial.support_one,Finset.mem_singleton] at hx
    subst hx;simp
   | succ n ihn=>
    intro x hx;rw[pow_succ,MvPolynomial.mem_support_iff,MvPolynomial.coeff_mul] at hx
    obtain⟨⟨u,v⟩,huv,hnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hx
    rw[Finset.mem_antidiagonal] at huv
    have hu:=ihn u (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz))
    have hv:v 0+v 1≤1:=by
     have hvnz:=right_ne_zero_of_mul hnz
     unfold polyY at hvnz
     rw[MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_one,
      MvPolynomial.coeff_X',MvPolynomial.coeff_X'] at hvnz
     by_cases h0:(0:Fin 2 →₀ ℕ)=v
     · subst h0;simp
     · by_cases h1:Finsupp.single (0:Fin 2) 1=v
       · subst h1;simp
       · by_cases h2:Finsupp.single (1:Fin 2) 1=v
         · subst h2;simp
         · simp[h0,h1,h2] at hvnz
    rw[←huv];simp;omega
  exact hstep (q-j) m hm
 have hmulX:(polyY F^(q-j)*MvPolynomial.X 0^i).coeff (erMon (e 2) (e 0)) =
   if i≤e 2 then (polyY F^(q-j)).coeff (erMon (e 2-i) (e 0)) else 0:=by
  rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.coeff_mul_monomial']
  have hle:Finsupp.single (0:Fin 2) i≤erMon (e 2) (e 0)↔i≤e 2:=by
   constructor
   · intro h;simpa[erMon] using h 0
   · intro h s;fin_cases s<;>simp[erMon,h]
  have hsub:erMon (e 2) (e 0)-Finsupp.single (0:Fin 2) i=erMon (e 2-i) (e 0):=by
   ext s;fin_cases s<;>simp[erMon]
  by_cases h1:i≤e 2
  · rw[if_pos (hle.mpr h1),if_pos h1,hsub,mul_one]
  · rw[if_neg (mt hle.mp h1),if_neg h1]
 rw[hmulX]
 by_cases hcond:e 0+e 1+e 2=q∧(d:ℤ)=(q:ℤ)+v+(e 2+2*e 0)
 · rw[if_pos hcond]
   by_cases hdS:d<S
   · have hwlt:erWeight (erMon (e 2) (e 0))<((S:ℤ)-q-v).toNat:=by
      rw[erWeight_erMon];omega
     rw[if_pos hdS,if_pos hwlt]
     by_cases hi2:i≤e 2
     · rw[if_pos hi2]
       set m0:=erMon (e 2-i) (e 0)
       by_cases hm0:m0∈(polyY F^(q-j)).support
       · have hle0:=hsupp_le m0 hm0
         have heq_e:jetMon (m0 1) (q-j-m0 0-m0 1+(j-i)) (m0 0+i)=e:=by
          ext s;fin_cases s<;>simp[m0] at hle0 ⊢<;>omega
         have heq_d:a+(q-j+erWeight m0)=d:=by
          have:erWeight m0=(e 2-i)+2*e 0:=by simp[erWeight,m0]
          omega
         rw[Finset.sum_eq_single m0]
         · rw[if_pos heq_e,Polynomial.coeff_monomial,Finsupp.single_apply,if_pos heq_d]
         · intro m _ hne
           by_cases hje:jetMon (m 1) (q-j-m 0-m 1+(j-i)) (m 0+i)=e
           · exfalso;apply hne
             have h0:m 0+i=e 2:=congrArg (fun x:Fin 3 →₀ ℕ=>x 2) hje
             have h1:m 1=e 0:=congrArg (fun x:Fin 3 →₀ ℕ=>x 0) hje
             ext s;fin_cases s<;>simp[m0]<;>omega
           · rw[if_neg hje,Polynomial.coeff_zero]
         · intro h';exact absurd hm0 h'
       · rw[MvPolynomial.notMem_support_iff.mp hm0]
         apply Finset.sum_eq_zero;intro m hm
         by_cases hje:jetMon (m 1) (q-j-m 0-m 1+(j-i)) (m 0+i)=e
         · exfalso;apply hm0
           have h0:m 0+i=e 2:=congrArg (fun x:Fin 3 →₀ ℕ=>x 2) hje
           have h1:m 1=e 0:=congrArg (fun x:Fin 3 →₀ ℕ=>x 0) hje
           have hmeq:m=m0:=by ext s;fin_cases s<;>simp[m0]<;>omega
           rwa[←hmeq]
         · rw[if_neg hje,Polynomial.coeff_zero]
     · rw[if_neg hi2]
       apply Finset.sum_eq_zero;intro m _
       by_cases hje:jetMon (m 1) (q-j-m 0-m 1+(j-i)) (m 0+i)=e
       · exfalso;apply hi2
         have h0:m 0+i=e 2:=congrArg (fun x:Fin 3 →₀ ℕ=>x 2) hje
         omega
       · rw[if_neg hje,Polynomial.coeff_zero]
   · have hwnot:¬ erWeight (erMon (e 2) (e 0))<((S:ℤ)-q-v).toNat:=by
      rw[erWeight_erMon];omega
     rw[if_neg hdS,if_neg hwnot]
 · rw[if_neg hcond]
   split_ifs with hdS
   · apply Finset.sum_eq_zero;intro m hm
     have hle:=hsupp_le m hm
     by_cases hje:jetMon (m 1) (q-j-m 0-m 1+(j-i)) (m 0+i)=e
     · rw[if_pos hje,Polynomial.coeff_monomial,Finsupp.single_apply]
       have h0:m 0+i=e 2:=congrArg (fun x:Fin 3 →₀ ℕ=>x 2) hje
       have h1:m 1=e 0:=congrArg (fun x:Fin 3 →₀ ℕ=>x 0) hje
       have h2:q-j-m 0-m 1+(j-i)=e 1:=congrArg (fun x:Fin 3 →₀ ℕ=>x 1) hje
       have hdne:a+(q-j+erWeight m)≠d:=by
        intro hde;apply hcond;refine⟨by omega, ?_⟩
        have:erWeight m=m 0+2*m 1:=rfl
        omega
       rw[if_neg hdne]
     · rw[if_neg hje,Polynomial.coeff_zero]
   · rfl
set_option maxSynthPendingDepth 16 in
theorem triOrdContact_finrank_eq(S D w t u:ℕ):
  Module.finrank F (LinearMap.range (localOrdContact F S D w t u))=triRank S D w t u:=by
 classical

 let BlockIdx:={p:ℕ×ℤ // p.1≤D∧ -(w:ℤ)≤p.2∧p.2<S}
 let finIdx:Finset (ℕ×ℤ):=
  (Finset.range (D+1)) ×ˢ ((Finset.range (w+S)).image fun k:ℕ=>(k:ℤ)-w)
 have hmemIdx (q:ℕ) (v:ℤ):(q,v)∈finIdx↔q≤D∧ -(w:ℤ)≤v∧v<S:=by
  simp only[finIdx,Finset.mem_product,Finset.mem_range,Finset.mem_image]
  constructor
  · rintro ⟨hq,k,hk,rfl⟩;omega
  · rintro ⟨hq,hlo,hhi⟩
    refine⟨by omega,(v+w).toNat,by omega,by omega⟩

 let Im (p:ℕ×ℤ):Submodule F (LocalJet F):=
  Submodule.span F
   ((((Finset.range (min p.1 t+1)) ×ˢ (Finset.range (u+1))).filter
    (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧0≤p.2+(ji.1+ji.2:ℕ) ∧
     p.2+(ji.1+ji.2:ℕ)<S)).image fun ji=>
    localTrunc F S (localShear F (MvPolynomial.monomial (jetMon (p.1-ji.1) (ji.1-ji.2) ji.2)
     (Polynomial.monomial (p.2+(ji.1+ji.2:ℕ)).toNat (1:F)))))

 have hrange_eq:LinearMap.range (localOrdContact F S D w t u)= ⨆ p∈finIdx,Im p:=by
  apply le_antisymm
  · rintro _ ⟨⟨P,hP⟩,rfl⟩

    have hPsum:P= ∑e∈P.support, ∑a∈(P.coeff e).support,
      ((P.coeff e).coeff a)•MvPolynomial.monomial e (Polynomial.monomial a (1:F)):=by
     apply MvPolynomial.ext;intro e
     rw[MvPolynomial.coeff_sum]
     by_cases he:e∈P.support
     · rw[Finset.sum_eq_single e]
       · rw[MvPolynomial.coeff_sum]
         apply Polynomial.ext;intro a
         rw[Polynomial.finsetSum_coeff]
         by_cases ha:a∈(P.coeff e).support
         · rw[Finset.sum_eq_single a]
           · simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,Polynomial.coeff_smul]
           · intro b _ hba
             simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,Polynomial.coeff_smul,
              Polynomial.coeff_monomial,hba]
           · intro h';exact absurd ha h'
         · rw[Finset.sum_eq_zero]
           · exact Polynomial.notMem_support_iff.mp ha
           · intro b hb
             have hba:b≠a:=fun h=>ha (h ▸ hb)
             simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,Polynomial.coeff_smul,
              Polynomial.coeff_monomial,hba]
       · intro d _ hde
         rw[MvPolynomial.coeff_sum]
         exact Finset.sum_eq_zero fun b _=>by
          simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hde]
       · intro h';exact absurd he h'
     · rw[Finset.sum_eq_zero]
       · exact MvPolynomial.notMem_support_iff.mp he
       · intro d hd
         have hde:d≠e:=fun h=>he (h ▸ hd)
         rw[MvPolynomial.coeff_sum]
         exact Finset.sum_eq_zero fun b _=>by
          simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hde]
    let shearF:LocalJet F →ₗ[F] LocalJet F:=((localShear F).restrictScalars F).toLinearMap
    change localTrunc F S (shearF P)∈_
    rw[hPsum,map_sum,map_sum]
    refine Submodule.sum_mem _ fun e he=> ?_
    rw[map_sum,map_sum]
    refine Submodule.sum_mem _ fun a ha=> ?_
    have hnz:(P.coeff e).coeff a≠0:=Polynomial.mem_support_iff.mp ha
    have htri:TriSupport D w t u e∧a<S:=by
     by_contra hnot;exact hnz (hP e a hnot)
    rw[map_smul,map_smul]
    refine Submodule.smul_mem _ _ ?_
    let q:=e 0+e 1+e 2
    let j:=e 1+e 2
    let i:=e 2
    let v:ℤ:=(a:ℤ)-(j+i:ℕ)
    have htri1:=htri.1
    unfold TriSupport at htri1
    have hp:(q,v)∈finIdx:=(hmemIdx q v).mpr ⟨htri1.1,by dsimp only[j,i,v];omega,by dsimp only[j,i,v];omega⟩
    refine Submodule.mem_iSup_of_mem (q,v) (Submodule.mem_iSup_of_mem hp ?_)
    have he_eq:e=jetMon (q-j) (j-i) i:=by
     ext s;fin_cases s<;>simp[q,j,i]<;>omega
    have ha_eq:a=(v+(j+i:ℕ)).toNat:=by dsimp only[j,i,v];omega
    rw[he_eq,ha_eq]
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨(j,i),by
     simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range]
     dsimp only[q,j,i,v]
     refine⟨⟨by omega,by omega⟩,by omega,by omega,by omega,by omega⟩,rfl⟩)
  · refine iSup₂_le fun p hp=> ?_
    rw[hmemIdx] at hp
    rw[Submodule.span_le]
    rintro _ hx
    rw[Finset.mem_coe,Finset.mem_image] at hx
    obtain⟨⟨j,i⟩,hji,rfl⟩:=hx
    simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
    let mon:LocalJet F:=MvPolynomial.monomial (jetMon (p.1-j) (j-i) i)
     (Polynomial.monomial (p.2+(j+i:ℕ)).toNat (1:F))
    have hmem:mon∈LocalTri F S D w t u:=by
     intro e a hnot
     by_cases he:jetMon (p.1-j) (j-i) i=e
     · subst he
       dsimp only[mon]
       rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.coeff_monomial,Finsupp.single_apply]
       split_ifs with ha
       · exfalso;apply hnot
         rcases hji with ⟨⟨h1,h2⟩,h3,h4,h5,h6⟩
         refine⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
         · simp only[jetMon_zero,jetMon_one,jetMon_two];omega
         · simp only[jetMon_one,jetMon_two];omega
         · simp only[jetMon_two];omega
         · simp only[jetMon_one,jetMon_two];omega
         · rw[←ha];omega
       · rfl
     · rw[MvPolynomial.coeff_monomial,if_neg he,Polynomial.coeff_zero]
    exact⟨⟨mon,hmem⟩,rfl⟩


 have hIm_supp (p:ℕ×ℤ) (H:LocalJet F) (hH:H∈Im p) (e:Fin 3 →₀ ℕ) (d:ℕ)
   (hnz:(H.coeff e).coeff d≠0):
   e 0+e 1+e 2=p.1∧(d:ℤ)=(p.1:ℤ)+p.2+(e 2+2*e 0):=by
  refine Submodule.span_induction (p:=fun P' _=>(P'.coeff e).coeff d≠0 →
   e 0+e 1+e 2=p.1∧(d:ℤ)=(p.1:ℤ)+p.2+(e 2+2*e 0)) ?_ ?_ ?_ ?_ hH hnz
  · rintro _ hx hnz'
    rw[Finset.mem_coe,Finset.mem_image] at hx
    obtain⟨⟨j,i⟩,hji,rfl⟩:=hx
    simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
    rw[localShear_monomial_eq_erToBlock F (by omega) hji.2.1 (Int.toNat_of_nonneg hji.2.2.2.1),
     coeff_erToBlock] at hnz'
    split_ifs at hnz' with hc
    · exact hc
    · exact(hnz' rfl).elim
  · intro h;simp at h
  · intro P₁ P₂ _ _ hX hY hXY
    rw[MvPolynomial.coeff_add,Polynomial.coeff_add] at hXY
    by_cases h1:(P₁.coeff e).coeff d≠0
    · exact hX h1
    · push Not at h1;rw[h1,zero_add] at hXY;exact hY hXY
  · intro c P₁ _ hX hcX
    rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul] at hcX
    exact hX (right_ne_zero_of_mul hcX)
 have hind:iSupIndep (fun p:finIdx=>Im p.1):=by
  rw[iSupIndep_def]
  intro p
  rw[Submodule.disjoint_def]
  intro H hHp hHrest
  by_contra hH0
  have hex:∃e d,(H.coeff e).coeff d≠0:=by
   by_contra hall;push Not at hall;apply hH0
   apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro d;exact hall e d
  obtain⟨e,d,hnz⟩:=hex
  have h1:=hIm_supp p.1 H hHp e d hnz
  have hrest_zero:∀P'∈(⨆ (q:finIdx) (_:q≠p),Im q.1),(P'.coeff e).coeff d=0:=by
   intro P' hP'
   have hle:(⨆ (q:finIdx) (_:q≠p),Im q.1) ≤
     { carrier:={Q' | (Q'.coeff e).coeff d=0}
       zero_mem':=by simp
       add_mem':=fun {a b} ha hb=>by
        change ((a+b).coeff e).coeff d=0
        rw[MvPolynomial.coeff_add,Polynomial.coeff_add,ha,hb,add_zero]
       smul_mem':=fun c {a} ha=>by
        change ((c•a).coeff e).coeff d=0
        rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul,ha,mul_zero] }:=by
    refine iSup₂_le fun q hqp=>fun Q' hQ'=> ?_
    by_contra hYnz
    have h2:=hIm_supp q.1 Q' hQ' e d hYnz
    apply hqp;apply Subtype.ext;exact Prod.ext (h2.1.symm.trans h1.1) (by have hq1:=h2.1.symm.trans h1.1;omega)
   exact hle hP'
  exact hnz (hrest_zero H hHrest)

 have hIm_finrank (p:ℕ×ℤ) (hp:p∈finIdx):
   Module.finrank F (Im p) =
    ((basisPairs (min p.1 t) w u (-p.2)).filter
     fun x=>x.1+x.2<((S:ℤ)-p.1-p.2).toNat).card:=by
  rw[hmemIdx] at hp
  set q:=p.1;set v:=p.2
  set q₀:=min q t
  set M:=((S:ℤ)-q-v).toNat






  let V_big:Submodule F (ERPoly F):=
   Submodule.span F
    ((((Finset.range (q₀+1)) ×ˢ (Finset.range (u+1))).filter
     (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧0≤v+(ji.1+ji.2:ℕ))).image fun ji=>
     polyY F^(q-ji.1)*MvPolynomial.X 0^ji.2)
  have hIm_eq:Im (q,v)=Submodule.map (erToBlock F q v) (Submodule.map (erTrunc F M) V_big):=by
   rw[Submodule.map_span,Submodule.map_span]
   apply le_antisymm
   · rw[Submodule.span_le]
     rintro _ hx
     rw[Finset.mem_coe,Finset.mem_image] at hx
     obtain⟨⟨j,i⟩,hji,rfl⟩:=hx
     simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
     rw[localShear_monomial_eq_erToBlock F (by omega) hji.2.1 (Int.toNat_of_nonneg hji.2.2.2.1)]
     exact Submodule.subset_span ⟨_,⟨_,Finset.mem_image.mpr ⟨(j,i),by
      simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range]
      exact⟨hji.1,hji.2.1,hji.2.2.1,hji.2.2.2.1⟩,rfl⟩,rfl⟩,rfl⟩
   · rw[Submodule.span_le]
     rintro _ ⟨_,⟨_,hx,rfl⟩,rfl⟩
     rw[Finset.mem_coe,Finset.mem_image] at hx
     obtain⟨⟨j,i⟩,hji,rfl⟩:=hx
     simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
     by_cases haS:v+(j+i:ℕ)<S
     · rw[←localShear_monomial_eq_erToBlock F (by omega) hji.2.1 (Int.toNat_of_nonneg hji.2.2.2)]
       exact Submodule.subset_span (Finset.mem_image.mpr ⟨(j,i),by
        simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range]
        exact⟨hji.1,hji.2.1,hji.2.2.1,hji.2.2.2,haS⟩,rfl⟩)
     ·
      have hz:erTrunc F M (polyY F^(q-j)*MvPolynomial.X 0^i)=0:=by
       have hlead:=hasERLead_mul F (hasERLead_pow F (erLead_polyY F) (q-j))
        (hasERLead_pow F (erLead_X0 F) i)
       have hm:(q-j)•erMon 0 0+i•erMon 1 0=erMon i 0:=by
        ext s;fin_cases s<;>simp
       rw[hm] at hlead
       exact erTrunc_eq_zero_of_lead_ge F hlead (by rw[erWeight_erMon];omega)
      rw[hz,map_zero];exact Submodule.zero_mem _
  rw[hIm_eq]
  have hV_supp (f:ERPoly F) (hf:f∈V_big) (m:Fin 2 →₀ ℕ) (hm:m∈f.support):
    m 0+m 1≤q∧0≤(q:ℤ)+v+erWeight m:=by
   refine Submodule.span_induction (p:=fun P' _=>m∈P'.support →
    m 0+m 1≤q∧0≤(q:ℤ)+v+erWeight m) ?_ ?_ ?_ ?_ hf hm
   · rintro _ hx hm'
     rw[Finset.mem_coe,Finset.mem_image] at hx
     obtain⟨⟨j,i⟩,hji,rfl⟩:=hx
     simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
     have hlead:=hasERLead_mul F (hasERLead_pow F (erLead_polyY F) (q-j))
      (hasERLead_pow F (erLead_X0 F) i)
     have hme:(q-j)•erMon 0 0+i•erMon 1 0=erMon i 0:=by
      ext s;fin_cases s<;>simp
     rw[hme] at hlead
     have hw_ge:i≤erWeight m:=by
      by_cases h1:m=erMon i 0
      · subst h1;simp[erWeight_erMon]
      · have hlt:=hlead.2.2 m hm' h1
        rw[erKey_lt_iff] at hlt
        rcases hlt with h | ⟨h,_⟩<;>simp[erWeight_erMon] at h<;>omega
     have hdeg_le:m 0+m 1≤q:=by
      rw[MvPolynomial.mem_support_iff,MvPolynomial.X_pow_eq_monomial,
       MvPolynomial.coeff_mul_monomial'] at hm'
      split_ifs at hm' with hle
      · have hle_y:∀n (x:Fin 2 →₀ ℕ),x∈(polyY F^n).support→x 0+x 1≤n:=by
         intro n;induction n with
         | zero=>
          intro x hx;rw[pow_zero,MvPolynomial.support_one,Finset.mem_singleton] at hx
          subst hx;simp
         | succ n ihn=>
          intro x hx;rw[pow_succ,MvPolynomial.mem_support_iff,MvPolynomial.coeff_mul] at hx
          obtain⟨⟨a',b'⟩,hab',hnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hx
          rw[Finset.mem_antidiagonal] at hab'
          have ha':=ihn a' (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz))
          have hb':b' 0+b' 1≤1:=by
           have hvnz:=right_ne_zero_of_mul hnz;unfold polyY at hvnz
           rw[MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_one,
            MvPolynomial.coeff_X,MvPolynomial.coeff_X] at hvnz
           by_cases h0:(0:Fin 2 →₀ ℕ)=b'
           · subst h0;simp
           · by_cases h1:Finsupp.single (0:Fin 2) 1=b'
             · subst h1;simp
             · by_cases h2:Finsupp.single (1:Fin 2) 1=b'
               · subst h2;simp
               · simp[h0,h1,h2] at hvnz
          rw[←hab'];simp;omega
        have hx:=hle_y (q-j) (m-Finsupp.single 0 i)
         (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm'))
        have h0:i≤ m 0:=by simpa using hle 0
        simp only[Finsupp.coe_tsub,Pi.sub_apply,Finsupp.single_eq_same,
         Finsupp.single_eq_of_ne (by decide:(1:Fin 2)≠0),Nat.sub_zero] at hx
        omega
      · exact(hm' rfl).elim
     exact⟨hdeg_le,by omega⟩
   · intro h;simp at h
   · intro P₁ P₂ _ _ hX hY hXY
     by_cases h1:m∈P₁.support
     · exact hX h1
     · exact hY (by
        rw[MvPolynomial.mem_support_iff] at h1 hXY ⊢
        push Not at h1;rw[MvPolynomial.coeff_add,h1,zero_add] at hXY;exact hXY)
   · intro c P₁ _ hX hcX
     exact hX (by
      rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_smul,smul_eq_mul] at hcX
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hcX))
  let W_big:=Submodule.map (erTrunc F M) V_big
  have hinj_block:Function.Injective ((erToBlock F q v).domRestrict W_big):=by
   intro x y hxy
   apply Subtype.ext
   obtain⟨f,hf,hx⟩:=x.2
   obtain⟨g,hg,hy⟩:=y.2
   change erToBlock F q v x.1=erToBlock F q v y.1 at hxy
   rw[←hx, ←hy] at hxy ⊢
   apply MvPolynomial.ext;intro m
   by_cases hm:m∈(erTrunc F M f).support ∪ (erTrunc F M g).support
   · have hcond:m 0+m 1≤q∧0≤(q:ℤ)+v+erWeight m:=by
      rcases Finset.mem_union.mp hm with h1 | h2
      · rw[MvPolynomial.mem_support_iff,coeff_erTrunc] at h1
        split_ifs at h1 with hw
        · exact hV_supp f hf m (MvPolynomial.mem_support_iff.mpr h1)
        · exact(h1 rfl).elim
      · rw[MvPolynomial.mem_support_iff,coeff_erTrunc] at h2
        split_ifs at h2 with hw
        · exact hV_supp g hg m (MvPolynomial.mem_support_iff.mpr h2)
        · exact(h2 rfl).elim
     have heval:=congrArg (fun H:LocalJet F=>
      (H.coeff (jetMon (m 1) (q-m 0-m 1) (m 0))).coeff ((q:ℤ)+v+erWeight m).toNat) hxy
     change ((erToBlock F q v (erTrunc F M f)).coeff _).coeff _ =
      ((erToBlock F q v (erTrunc F M g)).coeff _).coeff _ at heval
     rw[coeff_erToBlock,coeff_erToBlock] at heval
     have hc:jetMon (m 1) (q-m 0-m 1) (m 0) 0+jetMon (m 1) (q-m 0-m 1) (m 0) 1 +
       jetMon (m 1) (q-m 0-m 1) (m 0) 2=q ∧
       (((q:ℤ)+v+erWeight m).toNat:ℤ) =
       (q:ℤ)+v+(jetMon (m 1) (q-m 0-m 1) (m 0) 2 +
        2*jetMon (m 1) (q-m 0-m 1) (m 0) 0):=by
      simp only[jetMon_zero,jetMon_one,jetMon_two]
      refine⟨by omega, ?_⟩
      have:erWeight m=m 0+2*m 1:=rfl
      omega
     rw[if_pos hc,if_pos hc] at heval
     have hme:erMon (jetMon (m 1) (q-m 0-m 1) (m 0) 2)
       (jetMon (m 1) (q-m 0-m 1) (m 0) 0)=m:=by
      ext s;fin_cases s<;>simp
     rwa[hme] at heval
   · simp only[Finset.mem_union,MvPolynomial.mem_support_iff,not_or,not_not] at hm
     exact hm.1.trans hm.2.symm
  have hrangeB:LinearMap.range ((erToBlock F q v).domRestrict W_big) =
    Submodule.map (erToBlock F q v) W_big:=by
   ext y;simp[W_big]
  change Module.finrank F (Submodule.map (erToBlock F q v) W_big)=_
  rw[←hrangeB, ←(LinearEquiv.ofInjective ((erToBlock F q v).domRestrict W_big) hinj_block).finrank_eq]

  have hV_rel:
    Submodule.map (LinearMap.mulLeft F (polyY F^(w-q₀))) V_big =
    Submodule.map (LinearMap.mulLeft F (polyY F^(q-q₀+(q₀-w)))) (inputSpan F q₀ w u (-v)):=by
   unfold inputSpan
   rw[Submodule.map_span,Submodule.map_span]
   congr 1;ext f
   simp only[Set.mem_image,Finset.mem_coe,Finset.mem_image,exists_exists_and_eq_and]
   constructor
   · rintro ⟨⟨j,i⟩,hji,rfl⟩
     simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
     refine⟨(w-(j+i),i), ?_, ?_⟩
     · simp only[inputPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
       refine⟨⟨by omega,by omega⟩,by omega,by omega,by omega⟩
     · change polyY F^(q-q₀+(q₀-w))*(polyY F^(w-(j+i))*polyB F^i) =
        polyY F^(w-q₀)*(polyY F^(q-j)*MvPolynomial.X 0^i)
       rw[polyB,mul_pow]
       simp only[←mul_assoc, ←pow_add]
       congr 2;omega
   · rintro ⟨⟨c,i⟩,hci,rfl⟩
     simp only[inputPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hci
     refine⟨(w-c-i,i), ?_, ?_⟩
     · simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range]
       refine⟨⟨by omega,by omega⟩,by omega,by omega,by omega⟩
     · change polyY F^(w-q₀)*(polyY F^(q-(w-c-i))*MvPolynomial.X 0^i) =
        polyY F^(q-q₀+(q₀-w))*(polyY F^c*polyB F^i)
       rw[polyB,mul_pow]
       simp only[←mul_assoc, ←pow_add]
       congr 2;omega
  have hfin1:=finrank_erTrunc_mul_polyY_pow F M (w-q₀) V_big
  have hfin2:=finrank_erTrunc_mul_polyY_pow F M (q-q₀+(q₀-w)) (inputSpan F q₀ w u (-v))
  rw[←hfin1,hV_rel,hfin2]
  exact finrank_erTrunc_inputSpan F q₀ w u (-v) M

 haveI hfinite_Im (p:finIdx):Module.Finite F (Im p.1):=
  Module.Finite.span_of_finite F (Finset.finite_toSet _)
 rw[hrange_eq]
 have hsup_eq:(⨆ p∈finIdx,Im p)= ⨆ p:finIdx,Im p.1:=by
  rw[iSup_subtype']
 rw[hsup_eq]
 let sumMap:(∀p:finIdx,Im p.1) →ₗ[F] LocalJet F:=
  { toFun:=fun f=> ∑p:finIdx,(f p:LocalJet F)
    map_add':=fun f g=>by simp[Finset.sum_add_distrib]
    map_smul':=fun c f=>by simp[Finset.smul_sum] }
 have hsum_inj:Function.Injective sumMap:=by
  rw[injective_iff_map_eq_zero]
  intro f hf
  funext p
  apply Subtype.ext
  have hmem_p:(f p:LocalJet F)∈Im p.1:=(f p).2
  have hmem_rest:(f p:LocalJet F)∈ ⨆ (q:finIdx) (_:q≠p),Im q.1:=by
   have hsum0:(f p:LocalJet F) + ∑q∈Finset.univ.erase p,(f q:LocalJet F)=0:=by
    simpa[sumMap,Finset.add_sum_erase] using hf
   have hneg:(f p:LocalJet F)= - ∑q∈Finset.univ.erase p,(f q:LocalJet F):=
    eq_neg_of_add_eq_zero_left hsum0
   rw[hneg]
   refine Submodule.neg_mem _ (Submodule.sum_mem _ fun q hq=> ?_)
   have hne:q≠p:=(Finset.mem_erase.mp hq).1
   exact Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hne (f q).2)
  exact Submodule.disjoint_def.mp (iSupIndep_def.mp hind p) _ hmem_p hmem_rest
 have hsum_range:LinearMap.range sumMap= ⨆ p:finIdx,Im p.1:=by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    exact Submodule.sum_mem _ fun p _=>Submodule.mem_iSup_of_mem p (f p).2
  · refine iSup_le fun p x hx=> ?_
    refine⟨fun q=>if h:q=p then ⟨x,h.symm ▸ hx⟩ else 0, ?_⟩
    dsimp only[sumMap,LinearMap.coe_mk,AddHom.coe_mk]
    rw[Finset.sum_eq_single p]
    · simp
    · intro q _ hqp;simp[hqp]
    · intro h';exact(h' (Finset.mem_univ _)).elim
 rw[←hsum_range, ←(LinearEquiv.ofInjective sumMap hsum_inj).finrank_eq,Module.finrank_pi_fintype]
 rw[Finset.sum_coe_sort finIdx (fun p=>Module.finrank F (Im p))]
 rw[Finset.sum_congr rfl (fun p hp=>hIm_finrank p hp)]

 unfold triRank triLayerRank
 rw[Finset.sum_product]
 apply Finset.sum_congr rfl
 intro q hq
 rw[Finset.mem_range] at hq
 set q₀:=min q t

 have hswap:
   ∑v∈(Finset.range (w+S)).image (fun k:ℕ=>(k:ℤ)-w),
    ((basisPairs q₀ w u (-v)).filter fun x=>x.1+x.2<((S:ℤ)-q-v).toNat).card =
   ∑a∈Finset.range (min q₀ w+1),
    let r:=min a (min (w-a) u)
    ∑i∈Finset.range (r+1),
     ((Finset.range (w+S)).filter fun k:ℕ=>
      let v:ℤ:=(k:ℤ)-w
      (-v)≤(w:ℤ)-a+(r-i)-((w-q₀)-(r-i):ℕ) ∧
      a+i<((S:ℤ)-q-v).toNat).card:=by
  rw[Finset.sum_image (fun k₁ _ k₂ _ h=>by omega)]

  have hinner (k:ℕ):
    ((basisPairs q₀ w u (-((k:ℤ)-w))).filter
     fun x=>x.1+x.2<((S:ℤ)-q-((k:ℤ)-w)).toNat).card =
    ∑a∈Finset.range (min q₀ w+1),
     let r:=min a (min (w-a) u)
     ∑i∈Finset.range (r+1),
      if -((k:ℤ)-w)≤(w:ℤ)-a+(r-i)-((w-q₀)-(r-i):ℕ) ∧
        a+i<((S:ℤ)-q-((k:ℤ)-w)).toNat then 1 else 0:=by
   unfold basisPairs
   rw[Finset.filter_filter,Finset.card_filter,Finset.sum_product]
   apply Finset.sum_congr rfl;intro a ha
   rw[Finset.mem_range] at ha
   set r:=min a (min (w-a) u)
   have hsub:Finset.range (r+1)⊆Finset.range (u+1):=Finset.range_mono (by omega)
   rw[←Finset.sum_subset hsub]
   · apply Finset.sum_congr rfl;intro i hi
     rw[Finset.mem_range] at hi
     have hir:i≤r:=by omega
     simp only[hir,true_and,Nat.cast_sub hir,r]
   · intro i _ hnot
     rw[Finset.mem_range] at hnot
     have hir:¬ i≤r:=by omega
     simp only[hir,false_and, ↓reduceIte,r]
  simp_rw [hinner]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro a _
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  rw[Finset.card_filter]
 rw[hswap]
 apply Finset.sum_congr rfl;intro a ha
 rw[Finset.mem_range] at ha
 set r:=min a (min (w-a) u)
 apply Finset.sum_congr rfl;intro i hi
 rw[Finset.mem_range] at hi

 set lo:ℕ:=a-(r-i)+((w-q₀)-(r-i))
 set hi_bnd:ℕ:=(S+w-(q+a+i))
 have hfilt:(Finset.range (w+S)).filter (fun k:ℕ=>
   let v:ℤ:=(k:ℤ)-w
   (-v)≤(w:ℤ)-a+(r-i)-((w-q₀)-(r-i):ℕ) ∧
   a+i<((S:ℤ)-q-v).toNat)=Finset.Ico lo hi_bnd:=by
  ext k
  simp only[Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
  constructor
  · rintro ⟨hk,h1,h2⟩;refine⟨by omega,by omega⟩
  · rintro ⟨h1,h2⟩;refine⟨by omega,by omega,by omega⟩
 rw[hfilt,Nat.card_Ico]
 omega
def TriRectAmbient(D w t u A₀ A₁:ℕ):Submodule L Source2 where
 carrier:={P | ∀e a s, ¬ (TriSupport D w t u e∧RectParam A₀ A₁ s)→coeffAt2 P e a s=0}
 zero_mem':=by intro _ _ _ _;simp[coeffAt2]
 add_mem':=by
  intro P Q hP hQ e a s hne
  rw[Koala6971.Order2.coeffAt2_add,hP e a s hne,hQ e a s hne,add_zero]
 smul_mem':=by
  intro c P hP e a s hne
  rw[Koala6971.Order2.coeffAt2_smul,hP e a s hne,mul_zero]
private lemma coeff_seedSliceLocal_raw(s:Fin 2 →₀ ℕ)(H:Source2)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((∑d∈H.support,MvPolynomial.monomial d
   (∑b∈(H.coeff d).support,Polynomial.monomial b (((H.coeff d).coeff b).coeff s))).coeff e).coeff a =
   coeffAt2 H e a s:=by
 rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 simp_rw [MvPolynomial.coeff_monomial]
 by_cases he:e∈H.support
 · rw[Finset.sum_eq_single e]
   · rw[if_pos rfl,Polynomial.finsetSum_coeff]
     simp_rw [Polynomial.coeff_monomial]
     by_cases ha:a∈(H.coeff e).support
     · rw[Finset.sum_eq_single a]
       · simp[coeffAt2]
       · intro b _ hba;simp[hba]
       · intro h';exact absurd ha h'
     · rw[Finset.sum_eq_zero]
       · simp[coeffAt2,Polynomial.notMem_support_iff.mp ha]
       · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb);simp[hba]
   · intro d _ hde;simp[hde]
   · intro h';exact absurd he h'
 · rw[Finset.sum_eq_zero]
   · simp[coeffAt2,MvPolynomial.notMem_support_iff.mp he]
   · intro d hd;have hde:d≠e:=fun h=>he (h ▸ hd);simp[hde]
private def seedSliceLocal(s:Fin 2 →₀ ℕ):Source2 →ₗ[L] LocalJet L where
 toFun P:= ∑e∈P.support,MvPolynomial.monomial e
  (∑a∈(P.coeff e).support,Polynomial.monomial a (((P.coeff e).coeff a).coeff s))
 map_add' P Q:=by
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  rw[MvPolynomial.coeff_add,Polynomial.coeff_add,coeff_seedSliceLocal_raw,
   coeff_seedSliceLocal_raw,coeff_seedSliceLocal_raw,Koala6971.Order2.coeffAt2_add]
 map_smul' c P:=by
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  change ((∑d∈(c•P).support,MvPolynomial.monomial d
    (∑b∈((c•P).coeff d).support,Polynomial.monomial b ((((c•P).coeff d).coeff b).coeff s))).coeff e).coeff a =
   ((c • ∑d∈P.support,MvPolynomial.monomial d
    (∑b∈(P.coeff d).support,Polynomial.monomial b (((P.coeff d).coeff b).coeff s))).coeff e).coeff a
  rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,coeff_seedSliceLocal_raw,
   coeff_seedSliceLocal_raw,Koala6971.Order2.coeffAt2_smul,smul_eq_mul]
private lemma coeff_seedSliceLocal(s:Fin 2 →₀ ℕ)(P:Source2)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((seedSliceLocal s P).coeff e).coeff a=coeffAt2 P e a s:=
 coeff_seedSliceLocal_raw s P e a
def localCenter{F:Type*} [Field F](x r:F):LocalJet F →ₐ[F] LocalJet F:=
 let base:Polynomial F →ₐ[F] Polynomial F:=
  Polynomial.aeval (Polynomial.X+Polynomial.C x)
 let ev:LocalJet F →ₐ[Polynomial F] LocalJet F:=
  MvPolynomial.aeval ![MvPolynomial.X 0+MvPolynomial.C (Polynomial.C r),MvPolynomial.X 1,MvPolynomial.X 2]
 (ev.restrictScalars F).comp (MvPolynomial.mapAlgHom (R:=F) base)
private def scaleR3{F:Type*} [Field F]:LocalJet F →ₐ[Polynomial F] LocalJet F:=
 MvPolynomial.aeval ![MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2]
private lemma coeff_scaleR3{F: Type*} [Field F](P: LocalJet F)(e: Fin 3 →₀ ℕ)(a: ℕ):
    ((scaleR3 P).coeff e).coeff a =
      if 3 * e 0≤ a then (P.coeff e).coeff (a - 3 * e 0) else 0:= by
  classical
  have hmon (d: Fin 3 →₀ ℕ) (p: Polynomial F):
      scaleR3 (MvPolynomial.monomial d p) =
        MvPolynomial.monomial d (Polynomial.X ^ (3 * d 0) * p):= by
    rw[MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j;simp),
      Fin.prod_univ_three]
    simp only[scaleR3, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_pow, map_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, MvPolynomial.algebraMap_eq, mul_pow, ←pow_mul]
    calc MvPolynomial.C p *
            ((MvPolynomial.C Polynomial.X ^ (3 * d 0) * MvPolynomial.X 0 ^ d 0) *
              MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2)
        = MvPolynomial.C (Polynomial.X ^ (3 * d 0) * p) *
            (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2):= by
          rw[map_mul MvPolynomial.C, map_pow MvPolynomial.C];ring
      _= MvPolynomial.monomial d (Polynomial.X ^ (3 * d 0) * p):= by
          rw[MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one, mul_one]
          apply congrArg (fun m=>MvPolynomial.monomial m _)
          ext j;fin_cases j<;>simp
  conv_lhs=>rw[P.as_sum, map_sum, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  simp_rw [hmon, MvPolynomial.coeff_monomial]
  by_cases he: e∈ P.support
  · rw[Finset.sum_eq_single e]
    · rw[if_pos rfl, Polynomial.coeff_X_pow_mul']
    · intro d _ hde;simp[hde]
    · intro h';exact absurd he h'
  · rw[Finset.sum_eq_zero]
    · rw[MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero]
      split_ifs<;>rfl
    · intro d hd;have hde: d≠ e:= fun h=>he (h ▸ hd);simp[hde]
private lemma scaleR3_atPhysical_eq_localShear(s:Fin 2 →₀ ℕ)(x r:L)(P:Source2):
  scaleR3 (seedSliceLocal s (atPhysical2 x r P)) =
   localShear L (localCenter x r (seedSliceLocal s P)):=by
 let scaleR3L:LocalJet L →ₗ[L] LocalJet L:=(scaleR3.restrictScalars L).toLinearMap
 let shearL:LocalJet L →ₗ[L] LocalJet L:=((localShear L).restrictScalars L).toLinearMap
 change scaleR3L (seedSliceLocal s (atPhysical2 x r P)) =
  shearL (localCenter x r (seedSliceLocal s P))

 let inc:LocalJet L →+* Source2:=
  MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R:=L)))
 let atPhysLoc:LocalJet L →ₐ[L] LocalJet L:=
  let base:Polynomial L →ₐ[L] Polynomial L:=Polynomial.aeval (Polynomial.X+Polynomial.C x)
  let ev:LocalJet L →ₐ[Polynomial L] LocalJet L:=
   MvPolynomial.aeval
    ![MvPolynomial.C (Polynomial.C r)+MvPolynomial.X 0 +
      MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
      MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2,
     MvPolynomial.X 1,
     MvPolynomial.X 2]
  (ev.restrictScalars L).comp (MvPolynomial.mapAlgHom (R:=L) base)
 have hcomm_hom:(atPhysical2 x r).toRingHom.comp inc=inc.comp atPhysLoc.toRingHom:=by
  apply MvPolynomial.ringHom_ext
  · intro p
    have hatC:∀q:Polynomial SeedPoly,atPhysical2 x r (MvPolynomial.C q) =
      MvPolynomial.C (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
       (Polynomial.X (R:=SeedPoly)+Polynomial.C (MvPolynomial.C x))
       (fun _=>Commute.all _ _) q):=fun q=>by
     simp only[atPhysical2,AlgHom.coe_comp,Function.comp_apply,MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_C,AlgHom.coe_restrictScalars',MvPolynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one,MvPolynomial.smul_eq_C_mul,mul_one]
     rfl
    have hlocC:atPhysLoc (MvPolynomial.C p) =
      MvPolynomial.C (Polynomial.aeval (Polynomial.X+Polynomial.C x) p):=by
     simp only[atPhysLoc,AlgHom.coe_comp,Function.comp_apply,MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_C,AlgHom.coe_restrictScalars',AlgHom.coe_toRingHom,MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
    simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
    rw[show inc (MvPolynomial.C p)=MvPolynomial.C (p.map (MvPolynomial.C (R:=L))) from by
     simp only[inc,MvPolynomial.map_C,Polynomial.coe_mapRingHom]]
    rw[hatC,hlocC]
    dsimp only[inc]
    rw[MvPolynomial.map_C,Polynomial.coe_mapRingHom]
    apply congrArg MvPolynomial.C
    clear hlocC hatC
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂=>
     simp only[Polynomial.map_add,map_add]
     rw[h₁,h₂]
    | monomial k c=>
     rw[Polynomial.map_monomial,Polynomial.eval₂AlgHom_apply,
      Polynomial.eval₂_monomial,Polynomial.aeval_monomial,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
     simp only[IsScalarTower.toAlgHom_apply,Polynomial.algebraMap_eq,Algebra.smul_def,
      map_mul,Polynomial.map_C]
     rfl
  · intro j
    fin_cases j
    · have hL:atPhysical2 x r (MvPolynomial.X 0) =
        MvPolynomial.C (Polynomial.C (MvPolynomial.C r))+MvPolynomial.X 0 +
         MvPolynomial.C (Polynomial.X (R:=SeedPoly))*MvPolynomial.X 1 -
         MvPolynomial.C ((Polynomial.X (R:=SeedPoly))^2)*MvPolynomial.X 2:=by
       simp[atPhysical2]
      have hR:atPhysLoc (MvPolynomial.X 0) =
        MvPolynomial.C (Polynomial.C r)+MvPolynomial.X 0 +
         MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
         MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:=by
       simp[atPhysLoc]
      simp only[Fin.zero_eta,Fin.isValue,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
       AlgHom.coe_toRingHom]
      rw[show inc (MvPolynomial.X 0)=MvPolynomial.X 0 from by simp only[inc,MvPolynomial.map_X],
       hL,hR]
      simp only[inc,map_sub,map_add,map_mul,map_pow,MvPolynomial.map_C,MvPolynomial.map_X,
       Polynomial.coe_mapRingHom,Polynomial.map_C,Polynomial.map_X]
    · have hL:atPhysical2 x r (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[atPhysical2]
      have hR:atPhysLoc (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[atPhysLoc]
      simp only[Fin.mk_one,Fin.isValue,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
       AlgHom.coe_toRingHom]
      rw[show inc (MvPolynomial.X 1)=MvPolynomial.X 1 from by simp only[inc,MvPolynomial.map_X],
       hL,hR];simp only[inc,MvPolynomial.map_X]
    · have hL:atPhysical2 x r (MvPolynomial.X 2)=MvPolynomial.X 2:=by simp[atPhysical2]
      have hR:atPhysLoc (MvPolynomial.X 2)=MvPolynomial.X 2:=by simp[atPhysLoc]
      change atPhysical2 x r (inc (MvPolynomial.X 2))=inc (atPhysLoc (MvPolynomial.X 2))
      rw[show inc (MvPolynomial.X 2)=MvPolynomial.X 2 from by simp only[inc,MvPolynomial.map_X],
       hL,hR];simp only[inc,MvPolynomial.map_X]
 have heq_loc:scaleR3.toRingHom.comp atPhysLoc.toRingHom =
   (localShear L).toRingHom.comp (localCenter x r).toRingHom:=by
  apply MvPolynomial.ringHom_ext
  · intro p
    simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
     scaleR3,atPhysLoc,localShear,localCenter,AlgHom.coe_comp,Function.comp_apply,
     MvPolynomial.mapAlgHom_apply,MvPolynomial.map_C,AlgHom.coe_restrictScalars',
     MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
  · intro j
    fin_cases j
    · change scaleR3 (atPhysLoc (MvPolynomial.X 0))=localShear L (localCenter x r (MvPolynomial.X 0))
      simp only[scaleR3,atPhysLoc,localShear,localCenter,AlgHom.coe_comp,Function.comp_apply,
       MvPolynomial.mapAlgHom_apply,MvPolynomial.map_X,AlgHom.coe_restrictScalars',
       MvPolynomial.aeval_X,Matrix.cons_val_zero,map_sub,map_add,map_mul,map_pow,
       MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq,Matrix.cons_val_one,Matrix.head_cons,
       Matrix.cons_val_two,Matrix.tail_cons]
      ring
    · change scaleR3 (atPhysLoc (MvPolynomial.X 1))=localShear L (localCenter x r (MvPolynomial.X 1))
      simp only[scaleR3,atPhysLoc,localShear,localCenter,AlgHom.coe_comp,Function.comp_apply,
       MvPolynomial.mapAlgHom_apply,MvPolynomial.map_X,AlgHom.coe_restrictScalars',
       MvPolynomial.aeval_X,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.head_cons]
    · change scaleR3 (atPhysLoc (MvPolynomial.X 2))=localShear L (localCenter x r (MvPolynomial.X 2))
      simp only[scaleR3,atPhysLoc,localShear,localCenter,AlgHom.coe_comp,Function.comp_apply,
       MvPolynomial.mapAlgHom_apply,MvPolynomial.map_X,AlgHom.coe_restrictScalars',
       MvPolynomial.aeval_X,Matrix.cons_val_two,Matrix.cons_val_one,Matrix.cons_val_zero,
       Matrix.head_cons,Matrix.tail_cons]
 have hcomm_slice (u:Fin 2 →₀ ℕ) (c:L) (Q:LocalJet L):
   seedSliceLocal s (MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u c))*inc Q) =
    if u=s then c•Q else 0:=by
  apply MvPolynomial.ext;intro d;apply Polynomial.ext;intro b
  rw[coeff_seedSliceLocal,coeffAt2,MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul]
  dsimp only[inc]
  rw[MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_map,
   mul_comm,MvPolynomial.C_mul',MvPolynomial.coeff_smul,smul_eq_mul,
   MvPolynomial.coeff_monomial]
  split_ifs with hus
  · simp[MvPolynomial.coeff_smul,Polynomial.coeff_smul,mul_comm]
  · simp[hus]
 induction P using MvPolynomial.induction_on' with
 | add P₁ P₂ h₁ h₂=>simp only[map_add,h₁,h₂]
 | monomial e f=>
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂=>simp only[map_add (MvPolynomial.monomial e),map_add,h₁,h₂]
  | monomial a p=>
   induction p using MvPolynomial.induction_on' with
   | add p₁ p₂ h₁ h₂=>
    simp only[map_add (Polynomial.monomial a),map_add (MvPolynomial.monomial e),map_add,h₁,h₂]
   | monomial u c=>
    let Q0:LocalJet L:=MvPolynomial.monomial e (Polynomial.monomial a (1:L))
    have hsrc:MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial u c)) =
      MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u c))*inc Q0:=by
     apply MvPolynomial.ext;intro d;apply Polynomial.ext;intro b
     rw[MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul]
     dsimp only[inc]
     rw[MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_map,
      MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
     split_ifs with hde
     · rw[Polynomial.coeff_monomial,Polynomial.coeff_monomial,Finsupp.single_apply,
        Finsupp.single_apply]
       split_ifs with hba<;>simp
     · simp
    have hfix:atPhysical2 x r (MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u c))) =
      MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u c)):=by
     simp only[atPhysical2,AlgHom.coe_comp,Function.comp_apply,MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_C,AlgHom.coe_restrictScalars',AlgHom.coe_toRingHom,MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq,Polynomial.eval₂AlgHom_apply,Polynomial.eval₂_C]
     rfl
    have hcommQ:atPhysical2 x r (inc Q0)=inc (atPhysLoc Q0):=
     RingHom.congr_fun hcomm_hom Q0
    rw[hsrc,map_mul,hfix,hcommQ,hcomm_slice,hcomm_slice]
    split_ifs with hus
    · simp only[map_smul]
      exact congrArg (c • ·) (RingHom.congr_fun heq_loc Q0)
    · simp only[map_zero]
private lemma localCenter_preserves_tri{F:Type*} [Field F]{D w t u:ℕ}(x r:F)
  {P:LocalJet F}(hP:∀e a, ¬ TriSupport D w t u e→(P.coeff e).coeff a=0):
  ∀e a, ¬ TriSupport D w t u e→((localCenter x r P).coeff e).coeff a=0:=by
 classical

 have hmon (d:Fin 3 →₀ ℕ) (p:Polynomial F) (hd:TriSupport D w t u d):
   ∀e a, ¬ TriSupport D w t u e →
    ((localCenter x r (MvPolynomial.monomial d p)).coeff e).coeff a=0:=by
  intro e a hne
  have hexp:localCenter x r (MvPolynomial.monomial d p) =
    MvPolynomial.C (Polynomial.aeval (Polynomial.X+Polynomial.C x) p) *
     (MvPolynomial.X 0+MvPolynomial.C (Polynomial.C r))^d 0 *
     MvPolynomial.X 1^d 1*MvPolynomial.X 2^d 2:=by
   rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro j;simp),
    Fin.prod_univ_three]
   simp only[localCenter,AlgHom.coe_comp,Function.comp_apply,MvPolynomial.mapAlgHom_apply,
    MvPolynomial.map_C,MvPolynomial.map_X,
    AlgHom.coe_restrictScalars',AlgHom.coe_toRingHom,MvPolynomial.aeval_C,MvPolynomial.aeval_X,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons,MvPolynomial.algebraMap_eq,map_mul,map_pow]
   ring
  rw[hexp,add_pow,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,MvPolynomial.coeff_sum,
   Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero;intro k hk
  rw[Finset.mem_range] at hk
  have hm:MvPolynomial.C (Polynomial.aeval (Polynomial.X+Polynomial.C x) p) *
    (MvPolynomial.X 0^k*MvPolynomial.C (Polynomial.C r)^(d 0-k)*((d 0).choose k:LocalJet F)) *
    MvPolynomial.X 1^d 1*MvPolynomial.X 2^d 2 =
    MvPolynomial.monomial (jetMon k (d 1) (d 2))
     (Polynomial.aeval (Polynomial.X+Polynomial.C x) p *
      Polynomial.C r^(d 0-k)*((d 0).choose k:Polynomial F)):=by
   have hrearr:MvPolynomial.C (Polynomial.aeval (Polynomial.X+Polynomial.C x) p) *
     (MvPolynomial.X 0^k*MvPolynomial.C (Polynomial.C r)^(d 0-k)*((d 0).choose k:LocalJet F)) *
     MvPolynomial.X 1^d 1*MvPolynomial.X 2^d 2 =
     MvPolynomial.C (Polynomial.aeval (Polynomial.X+Polynomial.C x) p *
      Polynomial.C r^(d 0-k)*((d 0).choose k:Polynomial F)) *
     (MvPolynomial.X 0^k*MvPolynomial.X 1^d 1*MvPolynomial.X 2^d 2):=by
    simp only[map_mul,map_pow,map_natCast];ring
   rw[hrearr,MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial,MvPolynomial.C_mul_monomial,mul_one,mul_one,mul_one]
   apply congrArg (fun m=>MvPolynomial.monomial m _)
   ext s;fin_cases s<;>simp
  rw[hm,MvPolynomial.coeff_monomial]
  split_ifs with hje
  · exfalso;subst hje;apply hne
    unfold TriSupport at hd ⊢;simp only[jetMon_zero,jetMon_one,jetMon_two]
    omega
  · simp
 intro e a hne
 rw[P.as_sum,map_sum,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 apply Finset.sum_eq_zero;intro d hd
 have hdtri:TriSupport D w t u d:=by
  by_contra hnot
  have hp0:P.coeff d=0:=Polynomial.ext fun b=>hP d b hnot
  exact MvPolynomial.mem_support_iff.mp hd hp0
 exact hmon d (P.coeff d) hdtri e a hne
private lemma localShear_localTrunc_eq{F:Type*} [Field F](S:ℕ)(P:LocalJet F):
  localTrunc F S (localShear F P)=localTrunc F S (localShear F (localTrunc F S P)):=by

 have hhi:∀Q:LocalJet F,(∀e a,a<S→(Q.coeff e).coeff a=0) →
   localTrunc F S (localShear F Q)=0:=by
  intro Q hQ
  have hmon (d:Fin 3 →₀ ℕ) (a:ℕ) (ha:S≤a):
    localTrunc F S (localShear F (MvPolynomial.monomial d (Polynomial.monomial a (1:F))))=0:=by
   have hfactor:MvPolynomial.monomial d (Polynomial.monomial a (1:F)) =
     MvPolynomial.C (Polynomial.monomial a (1:F))*MvPolynomial.monomial d 1:=by
    rw[MvPolynomial.C_mul_monomial,mul_one]
   have hC:localShear F (MvPolynomial.C (Polynomial.monomial a (1:F))) =
     MvPolynomial.C (Polynomial.monomial a (1:F)):=by
    simp[localShear]
   rw[hfactor,map_mul,hC]
   apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro b
   rw[coeff_localTrunc]
   split_ifs with hb
   · rw[MvPolynomial.coeff_C_mul,Polynomial.monomial_one_right_eq_X_pow,
      Polynomial.coeff_X_pow_mul',if_neg (by omega)]
     simp
   · simp
  let shearF:LocalJet F →ₗ[F] LocalJet F:=((localShear F).restrictScalars F).toLinearMap
  change localTrunc F S (shearF Q)=0
  have hQsum:Q= ∑d∈Q.support, ∑a∈(Q.coeff d).support,
    ((Q.coeff d).coeff a)•MvPolynomial.monomial d (Polynomial.monomial a (1:F)):=by
   apply MvPolynomial.ext;intro d
   rw[MvPolynomial.coeff_sum]
   by_cases hd:d∈Q.support
   · rw[Finset.sum_eq_single d]
     · apply Polynomial.ext;intro a
       rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
       by_cases ha:a∈(Q.coeff d).support
       · rw[Finset.sum_eq_single a]
         · simp[MvPolynomial.coeff_monomial]
         · intro b _ hba
           simp[MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,hba]
         · intro h';exact absurd ha h'
       · rw[Finset.sum_eq_zero]
         · exact Polynomial.notMem_support_iff.mp ha
         · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb)
           simp[MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,hba]
     · intro d' _ hd'
       rw[MvPolynomial.coeff_sum]
       exact Finset.sum_eq_zero fun b _=>by simp[MvPolynomial.coeff_monomial,hd']
     · intro h';exact absurd hd h'
   · rw[Finset.sum_eq_zero]
     · exact MvPolynomial.notMem_support_iff.mp hd
     · intro d' hd';have hde:d'≠d:=fun h=>hd (h ▸ hd')
       rw[MvPolynomial.coeff_sum]
       exact Finset.sum_eq_zero fun b _=>by simp[MvPolynomial.coeff_monomial,hde]
  rw[hQsum,map_sum,map_sum]
  apply Finset.sum_eq_zero;intro d _
  rw[map_sum,map_sum]
  apply Finset.sum_eq_zero;intro a ha
  have hge:S≤a:=by
   by_contra hlt;push Not at hlt
   exact Polynomial.mem_support_iff.mp ha (hQ d a hlt)
  rw[map_smul,map_smul,show localTrunc F S (shearF (MvPolynomial.monomial d (Polynomial.monomial a 1)))=0 from hmon d a hge,smul_zero]
 have hdiff:=hhi (P-localTrunc F S P) (fun e a ha=>by
  rw[MvPolynomial.coeff_sub,Polynomial.coeff_sub,coeff_localTrunc,if_pos ha,sub_self])
 rw[map_sub,map_sub,sub_eq_zero] at hdiff
 exact hdiff
set_option maxSynthPendingDepth 16 in
theorem triPhysical_codim_le{D w t u A₀ A₁ S:ℕ}{U:Submodule L Source2}
  [Module.Finite L U](hU:U≤TriRectAmbient D w t u A₀ A₁)(word:I→ L):
  Module.finrank L U ≤
   Fintype.card I*((A₀+1)*(A₁+1)*triRank S D w t u) +
    Module.finrank L (U⊓physical2 word S:Submodule L Source2):=by
 classical
 let RectSet:Finset (Fin 2 →₀ ℕ):=
  ((Finset.range (A₀+1)) ×ˢ (Finset.range (A₁+1))).map
   ⟨fun p=>Finsupp.equivFunOnFinite.symm ![p.1,p.2],by
    intro p₁ p₂ h
    have h0:=congrArg (fun f:Fin 2 →₀ ℕ=>f 0) h
    have h1:=congrArg (fun f:Fin 2 →₀ ℕ=>f 1) h
    ext<;>simpa using (by first | exact h0 | exact h1)⟩
 have hRect_card:RectSet.card=(A₀+1)*(A₁+1):=by
  simp[RectSet]
 have hRect_mem (s:Fin 2 →₀ ℕ):s∈RectSet↔RectParam A₀ A₁ s:=by
  simp only[RectSet,Finset.mem_map,Finset.mem_product,Finset.mem_range,
   Function.Embedding.coeFn_mk,RectParam]
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩;simp;omega
  · rintro ⟨h0,h1⟩;refine⟨(s 0,s 1),⟨by omega,by omega⟩, ?_⟩
    ext j;fin_cases j<;>simp

 let ImType:=LinearMap.range (localOrdContact L S D w t u)
 let φ_single (i:I) (s:RectSet):U →ₗ[L] ImType:=
  { toFun:=fun P=>
     let Qloc:LocalJet L:=localTrunc L S (localCenter (nodeL i) (word i) (seedSliceLocal s.1 P.1))
     have hQmem:Qloc∈LocalTri L S D w t u:=by
      intro e a hnot
      rw[coeff_localTrunc]
      split_ifs with ha
      · exact localCenter_preserves_tri (nodeL i) (word i)
         (fun e' a' hnt=>by
          rw[coeff_seedSliceLocal]
          exact hU P.2 e' a' s.1 (fun hc=>hnt hc.1)) e a (fun ht=>hnot ⟨ht,ha⟩)
      · rfl
     ⟨localOrdContact L S D w t u ⟨Qloc,hQmem⟩,⟨⟨Qloc,hQmem⟩,rfl⟩⟩
    map_add':=fun P Q=>by
     apply Subtype.ext
     change localTrunc L S (localShear L (localTrunc L S (localCenter (nodeL i) (word i)
       (seedSliceLocal s.1 (P.1+Q.1))))) =
      localTrunc L S (localShear L (localTrunc L S (localCenter (nodeL i) (word i)
       (seedSliceLocal s.1 P.1)))) +
      localTrunc L S (localShear L (localTrunc L S (localCenter (nodeL i) (word i)
       (seedSliceLocal s.1 Q.1))))
     simp only[map_add]
    map_smul':=fun c P=>by
     apply Subtype.ext
     let shearL:LocalJet L →ₗ[L] LocalJet L:=((localShear L).restrictScalars L).toLinearMap
     change localTrunc L S (shearL (localTrunc L S (localCenter (nodeL i) (word i)
       (seedSliceLocal s.1 (c•P.1))))) =
      c•localTrunc L S (shearL (localTrunc L S (localCenter (nodeL i) (word i)
       (seedSliceLocal s.1 P.1))))
     simp only[map_smul] }
 let Φ:U →ₗ[L] (I→RectSet→ImType):=
  LinearMap.pi fun i=>LinearMap.pi fun s=>φ_single i s
 have hker_le:Module.finrank L (LinearMap.ker Φ) ≤
   Module.finrank L (U⊓physical2 word S:Submodule L Source2):=by
  let incl:LinearMap.ker Φ →ₗ[L] (U⊓physical2 word S:Submodule L Source2):=
   { toFun:=fun x=>⟨x.1.1,x.1.2,by
      intro i e a s hlt
      by_cases hs:RectParam A₀ A₁ s
      · have hzero:=congrFun (congrFun (LinearMap.mem_ker.mp x.2) i) ⟨s,(hRect_mem s).mpr hs⟩
        have hval:localTrunc L S (localShear L (localCenter (nodeL i) (word i)
          (seedSliceLocal s x.1.1)))=0:=by
         have h1:=congrArg Subtype.val hzero
         change localTrunc L S (localShear L (localTrunc L S (localCenter (nodeL i) (word i)
          (seedSliceLocal s x.1.1))))=0 at h1
         rwa[←localShear_localTrunc_eq] at h1
        rw[←scaleR3_atPhysical_eq_localShear] at hval
        have hc:=congrArg (fun H:LocalJet L=>(H.coeff e).coeff (a+3*e 0)) hval
        rw[coeff_localTrunc,if_pos hlt,coeff_scaleR3,if_pos (by omega),
         Nat.add_sub_cancel,coeff_seedSliceLocal] at hc
        simpa using hc
      · have hslice0:seedSliceLocal s x.1.1=0:=by
         apply MvPolynomial.ext;intro d;apply Polynomial.ext;intro b
         rw[coeff_seedSliceLocal]
         simpa using hU x.1.2 d b s (fun hc=>hs hc.2)
        have hsc:=scaleR3_atPhysical_eq_localShear s (nodeL i) (word i) x.1.1
        rw[hslice0,map_zero,map_zero] at hsc
        have hc:=congrArg (fun H:LocalJet L=>(H.coeff e).coeff (a+3*e 0)) hsc
        rw[coeff_scaleR3,if_pos (by omega),Nat.add_sub_cancel,coeff_seedSliceLocal] at hc
        simpa using hc⟩
     map_add':=fun x y=>rfl
     map_smul':=fun c x=>rfl }
  have hinj:Function.Injective incl:=fun x y h=>by
   apply Subtype.ext;apply Subtype.ext
   exact congrArg (fun z:(U⊓physical2 word S:Submodule L Source2)=>(z:Source2)) h
  haveI:Module.Finite L (U⊓physical2 word S:Submodule L Source2):=
   Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  exact LinearMap.finrank_le_finrank_of_injective hinj
 have hfin_im:Module.Finite L ImType:=by
  have hfin_loc:Module.Finite L (LocalTri L S D w t u):=by
   let idxSet:=((Finset.range (D+1)) ×ˢ ((Finset.range (D+1)) ×ˢ
    ((Finset.range (D+1)) ×ˢ (Finset.range S)))).image fun p=>
    MvPolynomial.monomial (jetMon p.1 p.2.1 p.2.2.1) (Polynomial.monomial p.2.2.2 (1:L))
   have hle:LocalTri L S D w t u≤Submodule.span L (idxSet:Set (LocalJet L)):=by
    intro P hP
    have hPsum:P= ∑e∈P.support, ∑a∈(P.coeff e).support,
      ((P.coeff e).coeff a)•MvPolynomial.monomial e (Polynomial.monomial a (1:L)):=by
     apply MvPolynomial.ext;intro e
     rw[MvPolynomial.coeff_sum]
     by_cases he:e∈P.support
     · rw[Finset.sum_eq_single e]
       · apply Polynomial.ext;intro a
         rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
         by_cases ha:a∈(P.coeff e).support
         · rw[Finset.sum_eq_single a]
           · simp[MvPolynomial.coeff_monomial]
           · intro b _ hba
             simp[MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,hba]
           · intro h';exact absurd ha h'
         · rw[Finset.sum_eq_zero]
           · exact Polynomial.notMem_support_iff.mp ha
           · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb)
             simp[MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,hba]
       · intro d _ hde
         rw[MvPolynomial.coeff_sum]
         exact Finset.sum_eq_zero fun b _=>by simp[MvPolynomial.coeff_monomial,hde]
       · intro h';exact absurd he h'
     · rw[Finset.sum_eq_zero]
       · exact MvPolynomial.notMem_support_iff.mp he
       · intro d hd;have hde:d≠e:=fun h=>he (h ▸ hd)
         rw[MvPolynomial.coeff_sum]
         exact Finset.sum_eq_zero fun b _=>by simp[MvPolynomial.coeff_monomial,hde]
    rw[hPsum]
    refine Submodule.sum_mem _ fun e _=>Submodule.sum_mem _ fun a ha=>
     Submodule.smul_mem _ _ ?_
    have hc:TriSupport D w t u e∧a<S:=by
     by_contra hnot;exact Polynomial.mem_support_iff.mp ha (hP e a hnot)
    refine Submodule.subset_span (Finset.mem_image.mpr ⟨(e 0,e 1,e 2,a), ?_, ?_⟩)
    · simp only[Finset.mem_product,Finset.mem_range];unfold TriSupport at hc;omega
    · apply congrArg (fun d=>MvPolynomial.monomial d _);ext s;fin_cases s<;>simp
   haveI:Module.Finite L (Submodule.span L (idxSet:Set (LocalJet L))):=
    Module.Finite.span_of_finite L (Finset.finite_toSet _)
   exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact LinearMap.finiteDimensional_range (localOrdContact L S D w t u)
 have htarget:Module.finrank L (I→RectSet→ImType) =
   Fintype.card I*((A₀+1)*(A₁+1)*triRank S D w t u):=by
  rw[Module.finrank_pi_fintype]
  simp only[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
   smul_eq_mul,hRect_card]
  dsimp only[ImType]
  rw[triOrdContact_finrank_eq L S D w t u]
 have hnull:=Φ.finrank_range_add_finrank_ker
 have hrange_le:Module.finrank L (LinearMap.range Φ) ≤
   Fintype.card I*((A₀+1)*(A₁+1)*triRank S D w t u):=
  (LinearMap.range Φ).finrank_le.trans_eq htarget
 omega
end LocalOrdContact
end
end Koala7000.TriNodeRank
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.Plucker
open Polynomial Finset
open Koala7000.TriNodeRank (TriSupport triLayerCount triLayerIndex triCount triDegreeSum triIndexSum)
open scoped Polynomial BigOperators
noncomputable def jetMon3(a b c:ℕ):Fin 3 →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm ![a,b,c]
@[simp] lemma jetMon3_zero (a b c:ℕ):jetMon3 a b c 0=a:=rfl
@[simp] lemma jetMon3_one (a b c:ℕ):jetMon3 a b c 1=b:=rfl
@[simp] lemma jetMon3_two (a b c:ℕ):jetMon3 a b c 2=c:=rfl
noncomputable def triSupportFinset(D w t u:ℕ):Finset (Fin 3 →₀ ℕ):=
 (Finset.range (D+1)).biUnion fun q=>
  let e:=min q t
  (Finset.range (min e (min (w/2) u)+1)).biUnion fun i=>
   (Finset.range (min (e-i) (w-2*i)+1)).image fun e1=>
    jetMon3 (q-e1-i) e1 i
theorem mem_triSupportFinset{D w t u:ℕ}{e:Fin 3 →₀ ℕ}:
  e∈triSupportFinset D w t u↔TriSupport D w t u e:=by
 simp only[triSupportFinset,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,TriSupport]
 constructor
 · rintro ⟨q,hq,i,hi,e1,he1,rfl⟩
   simp only[jetMon3_zero,jetMon3_one,jetMon3_two]
   omega
 · rintro ⟨hD,ht,hu,hw⟩
   refine⟨e 0+e 1+e 2,by omega,e 2,by omega,e 1,by omega, ?_⟩
   ext s;fin_cases s<;>simp[jetMon3]<;>omega
private theorem triSupportFinset_sum{α:Type*} [AddCommMonoid α]
  (D w t u:ℕ)(f:(Fin 3 →₀ ℕ)→α):
  ∑e∈triSupportFinset D w t u,f e =
   ∑q∈Finset.range (D+1),
    let m0:=min q t
    ∑i∈Finset.range (min m0 (min (w/2) u)+1),
     ∑e1∈Finset.range (min (m0-i) (w-2*i)+1),
      f (jetMon3 (q-e1-i) e1 i):=by
 unfold triSupportFinset
 rw[Finset.sum_biUnion]
 · apply Finset.sum_congr rfl;intro q _
   rw[Finset.sum_biUnion]
   · apply Finset.sum_congr rfl;intro i _
     rw[Finset.sum_image]
     intro a _ b _ h
     have h1:=congrArg (fun g:Fin 3 →₀ ℕ=>g 1) h
     simpa only[jetMon3_one] using h1
   · intro i1 _ i2 _ hne
     change Disjoint _ _;rw[Finset.disjoint_left]
     intro e h1 h2
     simp only[Finset.mem_image] at h1 h2
     obtain⟨_,_,rfl⟩:=h1;obtain⟨_,_,heq⟩:=h2
     have h2':=congrArg (fun g:Fin 3 →₀ ℕ=>g 2) heq
     simp only[jetMon3_two] at h2'
     exact hne h2'.symm
 · intro q1 _ q2 _ hne
   change Disjoint _ _;rw[Finset.disjoint_left]
   intro e h1 h2
   simp only[Finset.mem_biUnion,Finset.mem_image,Finset.mem_range] at h1 h2
   obtain⟨i1,hi1,e1,he1,rfl⟩:=h1
   obtain⟨i2,hi2,e2,he2,heq⟩:=h2
   have h0:=congrArg (fun g:Fin 3 →₀ ℕ=>g 0) heq
   have h1':=congrArg (fun g:Fin 3 →₀ ℕ=>g 1) heq
   have h2':=congrArg (fun g:Fin 3 →₀ ℕ=>g 2) heq
   simp only[jetMon3_zero,jetMon3_one,jetMon3_two] at h0 h1' h2'
   omega
theorem card_triSupportFinset(D w t u:ℕ):
  (triSupportFinset D w t u).card=triCount D w t u:=by
 rw[Finset.card_eq_sum_ones,triSupportFinset_sum]
 unfold triCount triLayerCount
 apply Finset.sum_congr rfl;intro q _
 apply Finset.sum_congr rfl;intro i _
 simp
theorem sum_deg_triSupportFinset(D w t u:ℕ):
  ∑e∈triSupportFinset D w t u,(e 0+e 1+e 2)=triDegreeSum D w t u:=by
 rw[triSupportFinset_sum]
 unfold triDegreeSum triLayerCount
 apply Finset.sum_congr rfl;intro q _
 rw[Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i hi
 rw[Finset.mem_range] at hi
 have hterm:∀e1∈Finset.range (min (min q t-i) (w-2*i)+1),
   jetMon3 (q-e1-i) e1 i 0+jetMon3 (q-e1-i) e1 i 1+jetMon3 (q-e1-i) e1 i 2=q:=by
  intro e1 he1;rw[Finset.mem_range] at he1
  simp only[jetMon3_zero,jetMon3_one,jetMon3_two];omega
 rw[Finset.sum_congr rfl hterm,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_comm]
theorem sum_idx_triSupportFinset(D w t u:ℕ):
  ∑e∈triSupportFinset D w t u,(e 1+2*e 2)=triIndexSum D w t u:=by
 rw[triSupportFinset_sum]
 unfold triIndexSum triLayerIndex
 apply Finset.sum_congr rfl;intro q _
 apply Finset.sum_congr rfl;intro i _
 set m:=min (min q t-i) (w-2*i)
 have hterm:∀e1∈Finset.range (m+1),
   jetMon3 (q-e1-i) e1 i 1+2*jetMon3 (q-e1-i) e1 i 2=e1+2*i:=by
  intro e1 _;simp only[jetMon3_one,jetMon3_two]
 rw[Finset.sum_congr rfl hterm,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
  smul_eq_mul]
 have hsum: ∑e1∈Finset.range (m+1),e1=m*(m+1)/2:=by
  have h2:=Finset.sum_range_id_mul_two (m+1)
  simp only[Nat.add_sub_cancel] at h2
  rw[mul_comm (m+1) m] at h2
  omega
 rw[hsum];ring
def cCount(w t u L q k:ℕ):ℕ:=
 (((Finset.range (min q t+1)) ×ˢ (Finset.range (u+1))).filter
  (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧w≤k+ji.1+ji.2∧k+ji.1+ji.2<w+L)).card
def rCount(w L g q k:ℕ):ℕ:=
 (((Finset.range (q+1)) ×ˢ (Finset.range (q+1))).filter
  (fun yh=>yh.1+yh.2≤q∧yh.1+q+k+2*yh.2<w+L+3*min yh.2 g)).card
def uCount(w t u L g q k:ℕ):ℕ:=
 cCount w t u L q k-rCount w L g q k
def greedyFillGo(c:ℕ→ℕ):ℕ→ℕ→ℕ→ℕ
 | 0,_,_=>0
 | rem+1,q,z=>
  let take:=min z (c q)
  q*take+greedyFillGo c rem (q+1) (z-take)
def greedyFill(c:ℕ→ℕ)(D z:ℕ):ℕ:=
 greedyFillGo c (D+1) 0 z
def gradeU(D w t u L g k:ℕ):ℕ:=
 ∑q∈Finset.range (D+1),uCount w t u L g q k
def gradeNum(D w t u L g k:ℕ):ℕ:=
 ∑q∈Finset.range (D+1),q*uCount w t u L g q k
def gradeG(D w t u L g k:ℕ):ℕ:=
 gradeNum D w t u L g k-greedyFill (fun q=>cCount w t u L q k) D (gradeU D w t u L g k)
def pluckerU(D w t u L g:ℕ):ℕ:=
 ∑k∈Finset.range (w+L),gradeU D w t u L g k
def pluckerG(D w t u L g:ℕ):ℕ:=
 ∑k∈Finset.range (w+L),gradeG D w t u L g k
private lemma exists_sub_trim(m:ℕ→ℕ)(rem q Δ:ℕ)
  (hΔ:Δ≤ ∑i∈Finset.range rem,m (q+i)):
  ∃m':ℕ→ℕ,
   (∀i<rem,m' (q+i)≤ m (q+i)) ∧
   (∑i∈Finset.range rem,m' (q+i))+Δ= ∑i∈Finset.range rem,m (q+i):=by
 induction rem generalizing q Δ with
 | zero=>
  simp at hΔ
  exact⟨m,fun _ hi=>(Nat.not_lt_zero _ hi).elim,by simp[hΔ]⟩
 | succ rem ih=>
  rw[Finset.sum_range_succ',add_zero] at hΔ
  let d0:=min Δ (m q)
  have hrem:Δ-d0≤ ∑i∈Finset.range rem,m (q+1+i):=by
   have: ∑i∈Finset.range rem,m (q+1+i)= ∑i∈Finset.range rem,m (q+(i+1)):=
    Finset.sum_congr rfl fun i _=>by congr 1;omega
   rw[this];dsimp only[d0];omega
  obtain⟨m1,hm1_le,hm1_sum⟩:=ih (q+1) (Δ-d0) hrem
  refine⟨fun x=>if x=q then m q-d0 else m1 x, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero=>simp[d0]
    | succ i=>
     have hne:q+(i+1)≠q:=by omega
     dsimp only
     rw[if_neg hne]
     have:=hm1_le i (by omega)
     simpa[Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using this
  · rw[Finset.sum_range_succ',Finset.sum_range_succ']
    simp only[add_zero, ↓reduceIte]
    have hcongr: ∑i∈Finset.range rem,(if q+(i+1)=q then m q-d0 else m1 (q+(i+1))) =
      ∑i∈Finset.range rem,m1 (q+1+i):=by
     apply Finset.sum_congr rfl;intro i _
     rw[if_neg (by omega)];congr 1;omega
    have hcongr2: ∑i∈Finset.range rem,m (q+(i+1)) =
      ∑i∈Finset.range rem,m (q+1+i):=by
     apply Finset.sum_congr rfl;intro i _;congr 1;omega
    rw[hcongr,hcongr2]
    omega
theorem greedyFillGo_le(c:ℕ→ℕ)(rem:ℕ):
  ∀(m:ℕ→ℕ) q z,(∀i<rem,m (q+i)≤c (q+i)) →
   (∑i∈Finset.range rem,m (q+i))=z →
   greedyFillGo c rem q z≤ ∑i∈Finset.range rem,(q+i)*m (q+i):=by
 induction rem with
 | zero=>intro _ _ _ _ _;simp[greedyFillGo]
 | succ rem ih=>
  intro m q z hle hsum
  rw[Finset.sum_range_succ'] at hsum ⊢
  simp only[add_zero] at hsum ⊢
  unfold greedyFillGo
  set take:=min z (c q)
  have hm0:m q≤take:=le_min (by omega) (by simpa using hle 0 (Nat.zero_lt_succ _))
  set Δ:=take-m q
  have hshift_sum: ∑i∈Finset.range rem,m (q+1+i)= ∑i∈Finset.range rem,m (q+(i+1)):=
   Finset.sum_congr rfl fun i _=>by congr 1;omega
  have hΔ:Δ≤ ∑i∈Finset.range rem,m (q+1+i):=by dsimp only[Δ,take];omega
  obtain⟨m',hm'_le,hm'_sum⟩:=exists_sub_trim m rem (q+1) Δ hΔ
  have hih:=ih m' (q+1) (z-take)
   (fun i hi=>(hm'_le i hi).trans (by
    have h1:=hle (i+1) (by omega)
    have heq:q+1+i=q+(i+1):=by omega
    rwa[heq]))
   (by dsimp only[Δ,take] at *;omega)
  have hdiff: ∑i∈Finset.range rem,(q+1+i)*m' (q+1+i)+q*Δ ≤
    ∑i∈Finset.range rem,(q+1+i)*m (q+1+i):=by
   have h1:q*Δ= ∑i∈Finset.range rem,q*(m (q+1+i)-m' (q+1+i)):=by
    rw[←Finset.mul_sum]
    congr 1
    have hadd:(∑i∈Finset.range rem,(m (q+1+i)-m' (q+1+i))) +
      (∑i∈Finset.range rem,m' (q+1+i)) =
      ∑i∈Finset.range rem,m (q+1+i):=by
     rw[←Finset.sum_add_distrib]
     exact Finset.sum_congr rfl fun i hi=>Nat.sub_add_cancel (hm'_le i (Finset.mem_range.mp hi))
    omega
   rw[h1, ←Finset.sum_add_distrib]
   apply Finset.sum_le_sum;intro i hi
   have hle_i:=hm'_le i (Finset.mem_range.mp hi)
   have hmul:(q+1+i)*m' (q+1+i)+q*(m (q+1+i)-m' (q+1+i)) ≤
     (q+1+i)*m' (q+1+i)+(q+1+i)*(m (q+1+i)-m' (q+1+i)):=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
   calc (q+1+i)*m' (q+1+i)+q*(m (q+1+i)-m' (q+1+i))
     ≤ (q+1+i)*m' (q+1+i)+(q+1+i)*(m (q+1+i)-m' (q+1+i)):=hmul
    _=(q+1+i)*(m' (q+1+i)+(m (q+1+i)-m' (q+1+i))):=by rw[Nat.mul_add]
    _=(q+1+i)*m (q+1+i):=by rw[Nat.add_sub_cancel' hle_i]
  have hcongr: ∑i∈Finset.range rem,(q+1+i)*m (q+1+i) =
    ∑i∈Finset.range rem,(q+(i+1))*m (q+(i+1)):=
   Finset.sum_congr rfl fun i _=>by
    have:q+1+i=q+(i+1):=by omega
    rw[this]
  have hqtake:q*take=q*m q+q*Δ:=by
   rw[←Nat.mul_add,Nat.add_sub_cancel' hm0]
  dsimp only
  rw[←hcongr]
  change q*take+greedyFillGo c rem (q+1) (z-take)≤_
  omega
theorem greedyFill_le_inj{R:Type*} [Fintype R][DecidableEq R]
  (D:ℕ)(degR:R→ℕ)(hdeg:∀r:R,degR r≤D)(c:ℕ→ℕ)
  (hc:∀q≤D,(Finset.univ.filter (fun r:R=>degR r=q)).card≤c q)
  {j:ℕ}(σ:Fin j ↪ R):
  greedyFill c D j≤ ∑k:Fin j,degR (σ k):=by
 let m (q:ℕ):ℕ:=(Finset.univ.filter (fun k:Fin j=>degR (σ k)=q)).card
 have hm_le (q:ℕ) (hq:q<D+1):m q≤c q:=by
  have hinj:(Finset.univ.filter (fun k:Fin j=>degR (σ k)=q)).card ≤
    (Finset.univ.filter (fun r:R=>degR r=q)).card:=by
   have hsub:(Finset.univ.filter (fun k:Fin j=>degR (σ k)=q)).image σ ⊆
     Finset.univ.filter (fun r:R=>degR r=q):=by
    intro r hr
    simp only[Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and] at hr ⊢
    obtain⟨k,hk,rfl⟩:=hr;exact hk
   calc (Finset.univ.filter (fun k:Fin j=>degR (σ k)=q)).card
     = ((Finset.univ.filter (fun k:Fin j=>degR (σ k)=q)).image σ).card:=
      (Finset.card_image_of_injective _ σ.injective).symm
    _≤(Finset.univ.filter (fun r:R=>degR r=q)).card:=Finset.card_le_card hsub
  exact hinj.trans (hc q (by omega))
 have hm_sum: ∑q∈Finset.range (D+1),m q=j:=by
  have hpart:=Finset.card_eq_sum_card_fiberwise
   (s:=(Finset.univ:Finset (Fin j))) (t:=Finset.range (D+1))
   (f:=fun k=>degR (σ k)) (fun k _=>Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg (σ k))))
  simpa[m] using hpart.symm
 have hm_wsum: ∑q∈Finset.range (D+1),q*m q= ∑k:Fin j,degR (σ k):=by
  have hf:=Finset.sum_fiberwise_of_maps_to
   (s:=(Finset.univ:Finset (Fin j))) (t:=Finset.range (D+1))
   (g:=fun k=>degR (σ k)) (fun k _=>Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg (σ k))))
   (f:=fun k=>degR (σ k))
  rw[←hf]
  apply Finset.sum_congr rfl;intro q _
  have hc': ∑k∈Finset.univ.filter (fun k:Fin j=>degR (σ k)=q),degR (σ k) =
    ∑_k∈Finset.univ.filter (fun k:Fin j=>degR (σ k)=q),q:=
   Finset.sum_congr rfl fun k hk=>(Finset.mem_filter.mp hk).2
  rw[hc',Finset.sum_const,smul_eq_mul,mul_comm]
 unfold greedyFill
 have h0:=greedyFillGo_le c (D+1) m 0 j
  (fun i hi=>by simpa using hm_le i hi)
  (by simpa using hm_sum)
 simpa[hm_wsum] using h0
theorem greedyFill_le_gradeNum(D w t u L g k:ℕ):
  greedyFill (fun q=>cCount w t u L q k) D (gradeU D w t u L g k)≤gradeNum D w t u L g k:=by
 unfold greedyFill gradeNum gradeU
 have h0:=greedyFillGo_le (fun q=>cCount w t u L q k) (D+1) (fun q=>uCount w t u L g q k) 0
  (∑q∈Finset.range (D+1),uCount w t u L g q k)
  (fun i _=>by simp only[zero_add,uCount];omega)
  (by simp only[zero_add])
 simpa only[zero_add] using h0
section PolyColumnReduction
variable{F:Type*} [Field F]
noncomputable def colDeg{R:Type*} [Fintype R](v:R→ Polynomial F):ℕ:=
 Finset.univ.sup fun r=>(v r).natDegree
noncomputable def leadVec{R:Type*} [Fintype R](v:R→ Polynomial F):R→F:=
 fun r=>(v r).coeff (colDeg v)
lemma natDegree_le_colDeg{R:Type*} [Fintype R](v:R→ Polynomial F)(r:R):
  (v r).natDegree≤colDeg v:=
 Finset.le_sup (f:=fun r=>(v r).natDegree) (Finset.mem_univ r)
theorem exists_det_ne_zero_of_linearIndependent{R:Type*} [Fintype R][DecidableEq R]
  {j:ℕ}(L:Fin j→R→F)(hL:LinearIndependent F L):
  ∃σ:Fin j ↪ R,(Matrix.of fun k i=>L k (σ i)).det≠0:=by
 classical




 let cols:R→(Fin j→F):=fun r k=>L k r
 have hspan:Submodule.span F (Set.range cols)= ⊤ := by
  by_contra hne

  let S:=Submodule.span F (Set.range cols)
  have hlt:Module.finrank F S<Module.finrank F (Fin j→F):=by
   have hle:=S.finrank_le
   have hne_fin:Module.finrank F S≠Module.finrank F (Fin j→F):=fun heq=>
    hne (Submodule.eq_top_of_finrank_eq heq)
   omega
  have hquot_pos:0<Module.finrank F ((Fin j→F) ⧸ S):=by
   have h:=Submodule.finrank_quotient_add_finrank S
   omega
  have hnt:Nontrivial ((Fin j→F) ⧸ S):=Module.nontrivial_of_finrank_pos hquot_pos
  obtain⟨q0,hq0⟩:=exists_ne (0:(Fin j→F) ⧸ S)
  let bQ:=Module.Basis.ofVectorSpace F ((Fin j→F) ⧸ S)
  obtain⟨idx,hidx⟩:∃idx,bQ.repr q0 idx≠0:=by
   by_contra! h0;exact hq0 (bQ.repr.injective (by ext i;simp[h0 i]))
  let φ:((Fin j→F) ⧸ S) →ₗ[F] F:=(bQ.repr q0 idx)⁻¹•bQ.coord idx
  have hφ:φ q0=1:=by
   change (bQ.repr q0 idx)⁻¹*(bQ.repr q0 idx)=1
   exact inv_mul_cancel₀ hidx
  let ψ:(Fin j→F) →ₗ[F] F:=φ.comp S.mkQ
  let c:Fin j→F:=fun k=>ψ (Pi.single k 1)
  have hc_sum: ∑k:Fin j,c k•L k=0:=by
   ext r
   simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
   have hr:ψ (cols r)=0:=by
    change φ (Submodule.Quotient.mk (cols r))=0
    rw[(Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨r,rfl⟩),map_zero]
   have hdecomp:cols r= ∑k:Fin j,L k r•Pi.single k (1:F):=by
    ext k;simp[cols,Finset.sum_apply,Pi.single_apply]
   rw[hdecomp,map_sum] at hr
   simpa only[map_smul,smul_eq_mul,c,mul_comm] using hr
  have hc0:=Fintype.linearIndependent_iff.mp hL c hc_sum

  obtain⟨x0,hx0⟩:=Submodule.Quotient.mk_surjective S q0
  have hψ0:ψ x0=0:=by
   have hx:x0= ∑k:Fin j,x0 k•Pi.single k (1:F):=by
    ext k;simp[Finset.sum_apply,Pi.single_apply]
   rw[hx,map_sum]
   apply Finset.sum_eq_zero;intro k _
   rw[map_smul,smul_eq_mul,show ψ (Pi.single k 1)=c k from rfl,hc0 k,mul_zero]
  have hψ1:ψ x0=1:=by change φ (Submodule.Quotient.mk x0)=1;rw[hx0];exact hφ
  exact one_ne_zero (hψ1.symm.trans hψ0)
 obtain⟨s,hs_sub,hs_basis⟩:=exists_linearIndependent F (Set.range cols)

 have hs_fin:s.Finite:=(Set.finite_range cols).subset hs_sub
 let sFin:Finset (Fin j→F):=hs_fin.toFinset
 have hli_sFin:LinearIndependent F (fun x:sFin=>(x:Fin j→F)):=by
  let e:sFin ≃ s:=
   ⟨fun x=>⟨x.1,hs_fin.mem_toFinset.mp x.2⟩,
    fun x=>⟨x.1,hs_fin.mem_toFinset.mpr x.2⟩,
    fun _=>rfl,fun _=>rfl⟩
  have hcomp:=hs_basis.2.comp e e.injective
  exact hcomp
 have hcard:sFin.card=j:=by
  have hsp:Submodule.span F (sFin:Set (Fin j→F))= ⊤ := by
   simpa[sFin,hspan] using hs_basis.1
  have hfr:=finrank_span_eq_card hli_sFin
  have hsp':Submodule.span F (Set.range fun x:sFin=>(x:Fin j→F))= ⊤ := by
   simpa[Subtype.range_coe_subtype] using hsp
  rw[hsp',finrank_top,Module.finrank_pi,Fintype.card_fin] at hfr
  simpa[Fintype.card_coe] using hfr.symm
 let eqv:Fin j ≃ sFin:=(Fintype.equivFinOfCardEq (by simpa[Fintype.card_coe] using hcard)).symm
 have hchoose (i:Fin j):∃r:R,cols r=(eqv i:Fin j→F):=by
  have hmem:(eqv i:Fin j→F)∈s:=hs_fin.mem_toFinset.mp (eqv i).2
  exact hs_sub hmem
 choose f hf using hchoose
 have hfinj:Function.Injective f:=by
  intro i1 i2 h
  have h1:(eqv i1:Fin j→F)=(eqv i2:Fin j→F):=by rw[←hf i1, ←hf i2,h]
  exact eqv.injective (Subtype.ext h1)
 refine⟨⟨f,hfinj⟩, ?_⟩
 let A:Matrix (Fin j) (Fin j) F:=Matrix.of fun k i=>L k (f i)
 have hcol_li:LinearIndependent F (fun i:Fin j=>fun k:Fin j=>A k i):=by
  have hli2:LinearIndependent F (fun i:Fin j=>(eqv i:Fin j→F)):=
   hli_sFin.comp eqv eqv.injective
  convert hli2 using 1
  ext i k;exact congrFun (hf i) k
 have hA_unit:IsUnit A.det:=by
  rw[←Matrix.isUnit_iff_isUnit_det]
  exact(Matrix.linearIndependent_col_iff_isUnit (A:=A)).mp hcol_li
 exact hA_unit.ne_zero
private lemma coeff_mul_of_natDegree_le_aux(p q:Polynomial F){dp dq:ℕ}
  (hp:p.natDegree≤dp)(hq:q.natDegree≤dq):
  (p*q).coeff (dp+dq)=p.coeff dp*q.coeff dq:=by
 rw[Polynomial.coeff_mul,Finset.sum_eq_single (dp,dq)]
 · intro x hx hne
   rw[Finset.mem_antidiagonal] at hx
   by_cases h1:dp<x.1
   · rw[Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1),zero_mul]
   · have h2:dq<x.2:=by
      by_contra hle;apply hne;ext<;>dsimp only<;>omega
     rw[Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2),mul_zero]
 · intro h';exact(h' (Finset.mem_antidiagonal.mpr rfl)).elim
private lemma coeff_prod_of_natDegree_le_aux{α:Type*} [DecidableEq α](s:Finset α)
  (f:α→ Polynomial F)(d:α→ℕ)(hd:∀i∈s,(f i).natDegree≤d i):
  (∏i∈s,f i).coeff (∑i∈s,d i)= ∏i∈s,(f i).coeff (d i):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih=>
  rw[Finset.prod_insert ha,Finset.sum_insert ha,Finset.prod_insert ha]
  have hprod_deg:(∏i∈s,f i).natDegree≤ ∑i∈s,d i:=
   (Polynomial.natDegree_prod_le s f).trans (Finset.sum_le_sum fun i hi=>
    hd i (Finset.mem_insert_of_mem hi))
  rw[coeff_mul_of_natDegree_le_aux (f a) (∏i∈s,f i) (hd a (Finset.mem_insert_self _ _)) hprod_deg,
   ih (fun i hi=>hd i (Finset.mem_insert_of_mem hi))]
private lemma coeff_det_sum_colDeg{R:Type*} [Fintype R][DecidableEq R]{j:ℕ}
  (M:Fin j→R→ Polynomial F)(σ:Fin j ↪ R):
  (Matrix.of fun k i=>M k (σ i)).det.coeff (∑k:Fin j,colDeg (M k)) =
   (Matrix.of fun k i=>leadVec (M k) (σ i)).det:=by
 rw[Matrix.det_apply,Matrix.det_apply,Polynomial.finsetSum_coeff]
 apply Finset.sum_congr rfl;intro π _
 rw[Units.smul_def,Units.smul_def,zsmul_eq_mul,zsmul_eq_mul,
  show((π.sign:ℤ):Polynomial F)=Polynomial.C ((π.sign:ℤ):F) from by simp,
  Polynomial.coeff_C_mul]
 congr 1
 have hsum_perm: ∑k:Fin j,colDeg (M k)= ∑i:Fin j,colDeg (M (π i)):=
  (Equiv.sum_comp π (fun k=>colDeg (M k))).symm
 rw[hsum_perm]
 exact coeff_prod_of_natDegree_le_aux Finset.univ (fun i=>M (π i) (σ i))
  (fun i=>colDeg (M (π i))) (fun i _=>natDegree_le_colDeg (M (π i)) (σ i))
theorem poly_column_reduction{R: Type*} [Fintype R][DecidableEq R]{j Δ: ℕ}
    (M: Fin j→ R→ Polynomial F)
    (hnz:∃σ: Fin j ↪ R, (Matrix.of fun k i=>M k (σ i)).det≠ 0)
    (hdeg:∀σ: Fin j ↪ R, (Matrix.of fun k i=>M k (σ i)).det.natDegree≤ Δ):
    ∃N: Fin j→ R→ Polynomial F,
      (∀k, ∃c: Fin j→ Polynomial F, ∀r, N k r= ∑m, c m * M m r) ∧
      LinearIndependent F (fun k=>leadVec (N k)) ∧
      (∑k: Fin j, colDeg (N k))≤ Δ:= by
  classical

  suffices hmain:∀S: ℕ, ∀M: Fin j→ R→ Polynomial F,
      (∑k: Fin j, colDeg (M k))= S →
      (∃σ: Fin j ↪ R, (Matrix.of fun k i=>M k (σ i)).det≠ 0) →
      (∀σ: Fin j ↪ R, (Matrix.of fun k i=>M k (σ i)).det.natDegree≤ Δ) →
      ∃N: Fin j→ R→ Polynomial F,
        (∀k, ∃c: Fin j→ Polynomial F, ∀r, N k r= ∑m, c m * M m r) ∧
        LinearIndependent F (fun k=>leadVec (N k)) ∧
        (∑k: Fin j, colDeg (N k))≤ Δ from
    hmain (∑k, colDeg (M k)) M rfl hnz hdeg
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih=>
    intro M hS hnzM hdegM
    by_cases hli: LinearIndependent F (fun k=>leadVec (M k))
    · refine⟨M, fun k=>⟨fun m=>if m= k then 1 else 0, fun r=>by simp⟩, hli, ?_⟩
      obtain⟨σ, hσ⟩:= exists_det_ne_zero_of_linearIndependent (fun k=>leadVec (M k)) hli
      have hcoeff: (Matrix.of fun k i=>M k (σ i)).det.coeff (∑k, colDeg (M k))≠ 0:= by
        rw[coeff_det_sum_colDeg];exact hσ
      exact(Polynomial.le_natDegree_of_ne_zero hcoeff).trans (hdegM σ)
    ·
      rw[Fintype.linearIndependent_iff] at hli
      push Not at hli
      obtain⟨c, hcsum, k1, hk1⟩:= hli
      let Snz: Finset (Fin j):= Finset.univ.filter (fun k=>c k≠ 0)
      have hSnz: Snz.Nonempty:= ⟨k1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩⟩
      obtain⟨k0, hk0_mem, hk0_max⟩:= Finset.exists_max_image Snz (fun k=>colDeg (M k)) hSnz
      have hck0: c k0≠ 0:= (Finset.mem_filter.mp hk0_mem).2

      let coeffP (k: Fin j): Polynomial F:=
        if k= k0 then 1
        else Polynomial.C ((c k0)⁻¹ * c k) * Polynomial.X ^ (colDeg (M k0) - colDeg (M k))
      let M': Fin j→ R→ Polynomial F:= fun k r=>
        if k= k0 then ∑m: Fin j, coeffP m * M m r else M k r

      have hspan' (k: Fin j):∃u: Fin j→ Polynomial F, ∀r, M' k r= ∑m, u m * M m r:= by
        by_cases hk: k= k0
        · exact⟨coeffP, fun r=>by simp[M', hk]⟩
        · exact⟨fun m=>if m= k then 1 else 0, fun r=>by simp[M', hk]⟩

      have hdet_eq (σ: Fin j ↪ R):
          (Matrix.of fun k i=>M' k (σ i)).det= (Matrix.of fun k i=>M k (σ i)).det:= by
        let E: Matrix (Fin j) (Fin j) (Polynomial F):= Matrix.of fun k m=>
          if k= k0 then coeffP m else if k= m then 1 else 0
        have hmul: Matrix.of (fun k i=>M' k (σ i))= E * Matrix.of (fun k i=>M k (σ i)):= by
          ext k i
          simp only[Matrix.mul_apply, Matrix.of_apply, E, M']
          by_cases hk: k= k0
          · simp[hk]
          · simp[hk]
        have hEdet: E.det= 1:= by

          rw[Matrix.det_apply]
          rw[Finset.sum_eq_single (1: Equiv.Perm (Fin j))]
          · simp only[Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
            apply Finset.prod_eq_one;intro k _
            simp only[Matrix.of_apply, E]
            by_cases hk: k= k0<;>simp[hk, coeffP]
          · intro π _ hπ

            have hex:∃i: Fin j, π i≠ k0∧ π i≠ i:= by
              by_contra! hall
              apply hπ;apply Equiv.ext;intro i
              change π i= i
              by_cases hi: π i= k0
              · by_contra hne
                have hk0_ne: π k0≠ k0:= fun heq=>
                  hne (hi.trans (π.injective (hi.trans heq.symm)).symm)
                exact hk0_ne (hall k0 hk0_ne)
              · exact hall i hi
            obtain⟨i, hπi_k0, hπi_i⟩:= hex
            have h0: E (π i) i= 0:= by
              simp only[Matrix.of_apply, E, hπi_k0, hπi_i, ↓reduceIte]
            have hprod0: ∏x: Fin j, E (π x) x= 0:= Finset.prod_eq_zero (Finset.mem_univ i) h0
            rw[hprod0, smul_zero]
          · intro h';exact(h' (Finset.mem_univ _)).elim
        rw[hmul, Matrix.det_mul, hEdet, one_mul]



      have hdeg_pos: 0 < colDeg (M k0):= by
        by_contra h0;push Not at h0
        have hdk0: colDeg (M k0)= 0:= Nat.le_zero.mp h0
        have hM'0:∀r, M' k0 r= 0:= by
          intro r
          have hterm (m: Fin j): coeffP m * M m r= Polynomial.C ((c k0)⁻¹ * c m * leadVec (M m) r):= by
            by_cases hm: c m= 0
            · have hne: m≠ k0:= fun h=>hck0 (h ▸ hm)
              simp[coeffP, hne, hm]
            · have hdm: colDeg (M m)= 0:= by
                have hle:= hk0_max m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
                omega
              have hMmr: M m r= Polynomial.C (leadVec (M m) r):= by
                have hnd: (M m r).natDegree= 0:= Nat.le_zero.mp ((natDegree_le_colDeg (M m) r).trans_eq hdm)
                rw[Polynomial.eq_C_of_natDegree_eq_zero hnd];simp[leadVec, hdm]
              by_cases hmk: m= k0
              · subst hmk;simp[coeffP, hMmr, inv_mul_cancel₀ hck0]
              · simp[coeffP, hmk, hdk0, hdm, hMmr, ←map_mul]
          simp only[M', ↓reduceIte]
          simp_rw [hterm, ←map_sum]
          have hsumr: ∑m: Fin j, (c k0)⁻¹ * c m * leadVec (M m) r= 0:= by
            have:= congrFun hcsum r
            simp only[Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
            calc ∑m: Fin j, (c k0)⁻¹ * c m * leadVec (M m) r
                = (c k0)⁻¹ * ∑m: Fin j, c m * leadVec (M m) r:= by
                  rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _;ring
              _= (c k0)⁻¹ * 0:= by rw[this]
              _= 0:= mul_zero _
          rw[hsumr, map_zero]
        obtain⟨σ, hσ⟩:= hnzM
        rw[←hdet_eq σ] at hσ
        apply hσ
        apply Matrix.det_eq_zero_of_row_eq_zero k0
        intro i;simp[hM'0]
      have hdrop: colDeg (M' k0) < colDeg (M k0):= by
        rw[colDeg, Finset.sup_lt_iff hdeg_pos]
        intro r _
        have hle_deg: (M' k0 r).natDegree≤ colDeg (M k0):= by
          simp only[M', ↓reduceIte]
          refine(Polynomial.natDegree_sum_le _ _).trans ?_
          rw[Finset.fold_max_le]
          refine⟨Nat.zero_le _, fun m _=> ?_⟩
          by_cases hmk: m= k0
          · subst hmk;simp[coeffP];exact natDegree_le_colDeg (M m) r
          · by_cases hcm: c m= 0
            · simp[coeffP, hmk, hcm]
            · have hdm: colDeg (M m)≤ colDeg (M k0):=
                hk0_max m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcm⟩)
              have h1:= Polynomial.natDegree_mul_le (p:= coeffP m) (q:= M m r)
              have h2: (coeffP m).natDegree≤ colDeg (M k0) - colDeg (M m):= by
                simp only[coeffP, hmk, ↓reduceIte]
                exact(Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
              have h3:= natDegree_le_colDeg (M m) r
              dsimp only[Function.comp_apply]
              omega
        have htop0: (M' k0 r).coeff (colDeg (M k0))= 0:= by
          simp only[M', ↓reduceIte, Polynomial.finsetSum_coeff]
          have hterm (m: Fin j):
              (coeffP m * M m r).coeff (colDeg (M k0))= (c k0)⁻¹ * c m * leadVec (M m) r:= by
            by_cases hmk: m= k0
            · subst hmk;simp[coeffP, leadVec, inv_mul_cancel₀ hck0]
            · by_cases hcm: c m= 0
              · simp[coeffP, hmk, hcm]
              · have hdm: colDeg (M m)≤ colDeg (M k0):=
                  hk0_max m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcm⟩)
                simp only[coeffP, hmk, ↓reduceIte, mul_assoc, Polynomial.coeff_C_mul,
                  Polynomial.coeff_X_pow_mul']
                rw[if_pos (by omega: colDeg (M k0) - colDeg (M m)≤ colDeg (M k0)),
                  Nat.sub_sub_self hdm];rfl
          simp_rw [hterm]
          have:= congrFun hcsum r
          simp only[Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
          calc ∑m: Fin j, (c k0)⁻¹ * c m * leadVec (M m) r
              = (c k0)⁻¹ * ∑m: Fin j, c m * leadVec (M m) r:= by
                rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _;ring
            _= 0:= by rw[this, mul_zero]
        by_contra hge;push Not at hge
        have heq: (M' k0 r).natDegree= colDeg (M k0):= le_antisymm hle_deg hge
        have hnzr: M' k0 r≠ 0:= by
          intro hz;rw[hz, Polynomial.natDegree_zero] at heq;omega
        exact Polynomial.leadingCoeff_ne_zero.mpr hnzr (by rw[Polynomial.leadingCoeff, heq];exact htop0)
      have hS': ∑k: Fin j, colDeg (M' k) < S:= by
        rw[←hS]
        apply Finset.sum_lt_sum
        · intro k _;by_cases hk: k= k0
          · subst hk;exact le_of_lt hdrop
          · simp[M', hk]
        · exact⟨k0, Finset.mem_univ _, hdrop⟩
      obtain⟨N, hNspan, hNli, hNdeg⟩:= ih (∑k, colDeg (M' k)) hS' M' rfl
        (let⟨σ, hσ⟩:= hnzM;⟨σ, by rwa[hdet_eq σ]⟩)
        (fun σ=>by rw[hdet_eq σ];exact hdegM σ)
      refine⟨N, ?_, hNli, hNdeg⟩
      intro k
      obtain⟨u, hu⟩:= hNspan k
      choose v hv using hspan'
      refine⟨fun n=> ∑m: Fin j, u m * v m n, fun r=> ?_⟩
      rw[hu r]
      simp_rw [hv, Finset.mul_sum, Finset.sum_mul]
      rw[Finset.sum_comm]
      apply Finset.sum_congr rfl;intro n _
      apply Finset.sum_congr rfl;intro m _;ring
theorem reduced_shifts_linearIndependent{R:Type*} [Fintype R]{j B:ℕ}
  (N:Fin j→R→ Polynomial F)(hli:LinearIndependent F (fun k=>leadVec (N k))):
  LinearIndependent F
   (fun p:(Σ k:Fin j,Fin (B+1-colDeg (N k)))=>
    fun r:R=>Polynomial.X^(p.2:ℕ)*N p.1 r):=by
 classical
 rw[Fintype.linearIndependent_iff]
 intro g hsum

 let P (k:Fin j):Polynomial F:=
  ∑m:Fin (B+1-colDeg (N k)),Polynomial.C (g ⟨k,m⟩)*Polynomial.X^(m:ℕ)
 have hPsum (r:R): ∑k:Fin j,P k*N k r=0:=by
  have h0:=congrFun hsum r
  simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at h0
  rw[Fintype.sum_sigma] at h0
  convert h0 using 1
  apply Finset.sum_congr rfl;intro k _
  simp only[P,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro m _
  rw[Polynomial.smul_eq_C_mul];ring
 have hP0:∀k,P k=0:=by
  by_contra! hne
  let T:Finset (Fin j):=Finset.univ.filter (fun k=>P k≠0)
  have hT:T.Nonempty:=let⟨k,hk⟩:=hne;⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  obtain⟨k0,hk0,hk0_max⟩:=Finset.exists_max_image T (fun k=>(P k).natDegree+colDeg (N k)) hT
  set Dmax:=(P k0).natDegree+colDeg (N k0)
  let c (k:Fin j):F:=
   if P k≠0∧(P k).natDegree+colDeg (N k)=Dmax then (P k).leadingCoeff else 0
  have hcrel: ∑k:Fin j,c k•leadVec (N k)=0:=by
   ext r
   simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
   have hcoeff:=congrArg (fun q:Polynomial F=>q.coeff Dmax) (hPsum r)
   rw[Polynomial.finsetSum_coeff,Polynomial.coeff_zero] at hcoeff
   rw[←hcoeff]
   apply Finset.sum_congr rfl;intro k _
   by_cases hPk:P k=0
   · simp[c,hPk]
   · have hle:(P k).natDegree+colDeg (N k)≤Dmax:=
      hk0_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hPk⟩)
     by_cases heq:(P k).natDegree+colDeg (N k)=Dmax
     · simp only[c,hPk,heq,ne_eq,not_false_eq_true,and_self, ↓reduceIte]
       rw[←heq]
       exact(coeff_mul_of_natDegree_le_aux (P k) (N k r) (le_refl _) (natDegree_le_colDeg (N k) r)).symm
     · simp only[c,hPk,heq,ne_eq,not_false_eq_true,and_false, ↓reduceIte,zero_mul]
       have hnd:(P k*N k r).natDegree<Dmax:=by
        have h1:=Polynomial.natDegree_mul_le (p:=P k) (q:=N k r)
        have h2:=natDegree_le_colDeg (N k) r
        omega
       exact(Polynomial.coeff_eq_zero_of_natDegree_lt hnd).symm
  have hc0:=Fintype.linearIndependent_iff.mp hli c hcrel k0
  have hPk0:P k0≠0:=(Finset.mem_filter.mp hk0).2
  have hck0_eq:c k0=(P k0).leadingCoeff:=by simp[c,hPk0,Dmax]
  rw[hck0_eq] at hc0
  exact Polynomial.leadingCoeff_ne_zero.mpr hPk0 hc0
 intro ⟨k,m⟩
 have hcoeff:=congrArg (fun q:Polynomial F=>q.coeff (m:ℕ)) (hP0 k)
 simp only[P,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
  Polynomial.coeff_zero] at hcoeff
 rw[Finset.sum_eq_single m] at hcoeff
 · simpa using hcoeff
 · intro m' _ hne
   have hval:(m:ℕ)≠(m':ℕ):=fun h=>hne (Fin.ext h.symm)
   simp[hval]
 · intro h';exact(h' (Finset.mem_univ _)).elim
theorem nat_sub_sum_ge{j:ℕ}(B:ℕ)(δ:Fin j→ℕ):
  j*(B+1)≤(∑k:Fin j,(B+1-δ k)) + ∑k:Fin j,δ k:=by
 rw[←Finset.sum_add_distrib]
 calc j*(B+1)= ∑_k:Fin j,(B+1):=by simp
  _≤ ∑k:Fin j,(B+1-δ k+δ k):=Finset.sum_le_sum fun k _=>by omega
noncomputable def mobiusHomog(B:ℕ)(a b c':F)(p:Polynomial F):Polynomial F:=
 ∑k∈Finset.range (B+1),
  Polynomial.C (p.coeff k)*(Polynomial.C a*Polynomial.X)^k *
   (Polynomial.C b+Polynomial.C c'*Polynomial.X)^(B-k)
private lemma natDegree_pow_le_of_le_one(q:Polynomial F)(d:ℕ)(hq:q.natDegree≤1):
  (q^d).natDegree≤d:=
 (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left d hq)
theorem mobiusHomog_natDegree_le(B:ℕ)(a b c':F)(p:Polynomial F):
  (mobiusHomog B a b c' p).natDegree≤B:=by
 unfold mobiusHomog
 refine(Polynomial.natDegree_sum_le _ _).trans ?_
 rw[Finset.fold_max_le]
 refine⟨Nat.zero_le _,fun k hk=> ?_⟩
 rw[Finset.mem_range] at hk
 have h1:=Polynomial.natDegree_mul_le (p:=Polynomial.C (p.coeff k)*(Polynomial.C a*Polynomial.X)^k)
  (q:=(Polynomial.C b+Polynomial.C c'*Polynomial.X)^(B-k))
 have h2:(Polynomial.C (p.coeff k)*(Polynomial.C a*Polynomial.X)^k).natDegree≤k:=
  (Polynomial.natDegree_C_mul_le _ _).trans
   (natDegree_pow_le_of_le_one _ k ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
 have h3:((Polynomial.C b+Polynomial.C c'*Polynomial.X)^(B-k)).natDegree≤B-k:=
  natDegree_pow_le_of_le_one _ (B-k)
   ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
    ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)))
 dsimp only[Function.comp_apply]
 omega
theorem mobiusHomog_add(B:ℕ)(a b c':F)(p q:Polynomial F):
  mobiusHomog B a b c' (p+q)=mobiusHomog B a b c' p+mobiusHomog B a b c' q:=by
 unfold mobiusHomog
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro k _
 rw[Polynomial.coeff_add,map_add];ring
theorem mobiusHomog_smul(B:ℕ)(a b c':F)(s:F)(p:Polynomial F):
  mobiusHomog B a b c' (s•p)=s•mobiusHomog B a b c' p:=by
 unfold mobiusHomog
 rw[Finset.smul_sum]
 apply Finset.sum_congr rfl;intro k _
 rw[Polynomial.coeff_smul,smul_eq_mul,map_mul,Polynomial.smul_eq_C_mul];ring
theorem mobiusHomog_inv(B: ℕ)(a b c': F)(p: Polynomial F)(hp: p.natDegree≤ B):
    mobiusHomog B b a (-c') (mobiusHomog B a b c' p)= (a * b) ^ B • p:= by





  let z1: Polynomial F:= Polynomial.C b * Polynomial.X
  let z0: Polynomial F:= Polynomial.C a + Polynomial.C (-c') * Polynomial.X
  have hhom (q: Polynomial F) (hq: q.natDegree≤ B):
      mobiusHomog B b a (-c') q =
        ∑m∈ Finset.range (B + 1), Polynomial.C (q.coeff m) * z1 ^ m * z0 ^ (B - m):= rfl

  have hmul_hom (q₁ q₂: Polynomial F) (d₁ d₂: ℕ) (h1: q₁.natDegree≤ d₁) (h2: q₂.natDegree≤ d₂):
      (∑m∈ Finset.range (d₁ + d₂ + 1), Polynomial.C ((q₁ * q₂).coeff m) * z1 ^ m * z0 ^ (d₁ + d₂ - m)) =
      (∑m₁∈ Finset.range (d₁ + 1), Polynomial.C (q₁.coeff m₁) * z1 ^ m₁ * z0 ^ (d₁ - m₁)) *
      (∑m₂∈ Finset.range (d₂ + 1), Polynomial.C (q₂.coeff m₂) * z1 ^ m₂ * z0 ^ (d₂ - m₂)):= by
    rw[Finset.sum_mul]
    simp_rw [Finset.mul_sum]

    have hcoeff (m: ℕ) (hm: m < d₁ + d₂ + 1):
        Polynomial.C ((q₁ * q₂).coeff m) * z1 ^ m * z0 ^ (d₁ + d₂ - m) =
        ∑m₁∈ Finset.range (d₁ + 1), ∑m₂∈ Finset.range (d₂ + 1),
          if m₁ + m₂= m then
            Polynomial.C (q₁.coeff m₁) * z1 ^ m₁ * z0 ^ (d₁ - m₁) *
              (Polynomial.C (q₂.coeff m₂) * z1 ^ m₂ * z0 ^ (d₂ - m₂))
          else 0:= by
      rw[Polynomial.coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
      rw[Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>
        Polynomial.C (q₁.coeff i * q₂.coeff j) * z1 ^ m * z0 ^ (d₁ + d₂ - m))]
      symm
      calc ∑m₁∈ Finset.range (d₁ + 1), ∑m₂∈ Finset.range (d₂ + 1),
              (if m₁ + m₂= m then
                Polynomial.C (q₁.coeff m₁) * z1 ^ m₁ * z0 ^ (d₁ - m₁) *
                  (Polynomial.C (q₂.coeff m₂) * z1 ^ m₂ * z0 ^ (d₂ - m₂)) else 0)
          = ∑m₁∈ Finset.range (d₁ + 1),
              if m₁≤ m∧ m - m₁≤ d₂ then
                Polynomial.C (q₁.coeff m₁ * q₂.coeff (m - m₁)) * z1 ^ m * z0 ^ (d₁ + d₂ - m)
              else 0:= by
            apply Finset.sum_congr rfl;intro m₁ hm₁
            rw[Finset.mem_range] at hm₁
            by_cases hcond: m₁≤ m∧ m - m₁≤ d₂
            · rw[if_pos hcond, Finset.sum_eq_single (m - m₁)]
              · rw[if_pos (by omega), map_mul]
                have hp1: z1 ^ m₁ * z1 ^ (m - m₁)= z1 ^ m:= by rw[←pow_add];congr 1;omega
                have hp2: z0 ^ (d₁ - m₁) * z0 ^ (d₂ - (m - m₁))= z0 ^ (d₁ + d₂ - m):= by
                  rw[←pow_add];congr 1;omega
                calc Polynomial.C (q₁.coeff m₁) * z1 ^ m₁ * z0 ^ (d₁ - m₁) *
                        (Polynomial.C (q₂.coeff (m - m₁)) * z1 ^ (m - m₁) * z0 ^ (d₂ - (m - m₁)))
                    = Polynomial.C (q₁.coeff m₁) * Polynomial.C (q₂.coeff (m - m₁)) *
                        (z1 ^ m₁ * z1 ^ (m - m₁)) * (z0 ^ (d₁ - m₁) * z0 ^ (d₂ - (m - m₁))):= by ring
                  _= Polynomial.C (q₁.coeff m₁) * Polynomial.C (q₂.coeff (m - m₁)) * z1 ^ m * z0 ^ (d₁ + d₂ - m):= by
                      rw[hp1, hp2]
              · intro m₂ _ hne;rw[if_neg (by omega)]
              · intro h';exact(h' (Finset.mem_range.mpr (by omega))).elim
            · rw[if_neg hcond]
              apply Finset.sum_eq_zero;intro m₂ hm₂
              rw[Finset.mem_range] at hm₂;rw[if_neg (by omega)]
        _= ∑m₁∈ Finset.range (m + 1),
              Polynomial.C (q₁.coeff m₁ * q₂.coeff (m - m₁)) * z1 ^ m * z0 ^ (d₁ + d₂ - m):= by

            have h1:∀m₁, m₁ > d₁→ q₁.coeff m₁= 0:= fun m₁ hm₁=>
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 hm₁)
            have h2:∀m₁, m - m₁ > d₂→ q₂.coeff (m - m₁)= 0:= fun m₁ hm₁=>
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h2 hm₁)
            have hs1: ∑m₁∈ Finset.range (d₁ + 1),
                (if m₁≤ m∧ m - m₁≤ d₂ then
                  Polynomial.C (q₁.coeff m₁ * q₂.coeff (m - m₁)) * z1 ^ m * z0 ^ (d₁ + d₂ - m) else 0) =
                ∑m₁∈ Finset.range (max (d₁ + 1) (m + 1)),
                  (if m₁≤ m∧ m - m₁≤ d₂∧ m₁≤ d₁ then
                    Polynomial.C (q₁.coeff m₁ * q₂.coeff (m - m₁)) * z1 ^ m * z0 ^ (d₁ + d₂ - m) else 0):= by
              rw[←Finset.sum_subset (Finset.range_mono (le_max_left _ _))]
              · apply Finset.sum_congr rfl;intro m₁ hm₁;rw[Finset.mem_range] at hm₁
                by_cases hc: m₁≤ m∧ m - m₁≤ d₂
                · rw[if_pos hc, if_pos ⟨hc.1, hc.2, by omega⟩]
                · rw[if_neg hc, if_neg (fun h=>hc ⟨h.1, h.2.1⟩)]
              · intro m₁ _ hnot;rw[Finset.mem_range] at hnot
                rw[if_neg (by omega)]
            have hs2: ∑m₁∈ Finset.range (m + 1),
                Polynomial.C (q₁.coeff m₁ * q₂.coeff (m - m₁)) * z1 ^ m * z0 ^ (d₁ + d₂ - m) =
                ∑m₁∈ Finset.range (max (d₁ + 1) (m + 1)),
                  (if m₁≤ m∧ m - m₁≤ d₂∧ m₁≤ d₁ then
                    Polynomial.C (q₁.coeff m₁ * q₂.coeff (m - m₁)) * z1 ^ m * z0 ^ (d₁ + d₂ - m) else 0):= by
              rw[←Finset.sum_subset (Finset.range_mono (le_max_right _ _))]
              · apply Finset.sum_congr rfl;intro m₁ hm₁;rw[Finset.mem_range] at hm₁
                by_cases hc: m - m₁≤ d₂∧ m₁≤ d₁
                · rw[if_pos ⟨by omega, hc.1, hc.2⟩]
                · rw[if_neg (fun h=>hc ⟨h.2.1, h.2.2⟩)]
                  by_cases hA: m₁≤ d₁
                  · rw[h2 m₁ (by omega), mul_zero, map_zero, zero_mul, zero_mul]
                  · rw[h1 m₁ (by omega), zero_mul, map_zero, zero_mul, zero_mul]
              · intro m₁ _ hnot;rw[Finset.mem_range] at hnot
                rw[if_neg (by omega)]
            rw[hs1, ←hs2]
    rw[Finset.sum_congr rfl (fun m hm=>hcoeff m (Finset.mem_range.mp hm)), Finset.sum_comm]
    apply Finset.sum_congr rfl;intro m₁ hm₁
    rw[Finset.mem_range] at hm₁
    rw[Finset.sum_comm]
    apply Finset.sum_congr rfl;intro m₂ hm₂
    rw[Finset.mem_range] at hm₂
    rw[Finset.sum_eq_single (m₁ + m₂)]
    · rw[if_pos rfl]
    · intro m _ hne;rw[if_neg (Ne.symm hne)]
    · intro h';exact(h' (Finset.mem_range.mpr (by omega))).elim
  have hpow_hom (q: Polynomial F) (d: ℕ) (hq: q.natDegree≤ 1):
      (∑m∈ Finset.range (d + 1), Polynomial.C ((q ^ d).coeff m) * z1 ^ m * z0 ^ (d - m)) =
      (Polynomial.C (q.coeff 0) * z0 + Polynomial.C (q.coeff 1) * z1) ^ d:= by
    induction d with
    | zero=>simp
    | succ d ih=>
      rw[pow_succ, hmul_hom (q ^ d) q d 1 (natDegree_pow_le_of_le_one q d hq) hq,
        ih, pow_succ]
      congr 1
      rw[Finset.sum_range_succ, Finset.sum_range_one]
      simp

  have hlin: mobiusHomog B b a (-c') (mobiusHomog B a b c' p) =
      ∑k∈ Finset.range (B + 1),
        Polynomial.C (p.coeff k) *
          mobiusHomog B b a (-c') ((Polynomial.C a * Polynomial.X) ^ k *
            (Polynomial.C b + Polynomial.C c' * Polynomial.X) ^ (B - k)):= by
    unfold mobiusHomog
    simp_rw [Polynomial.finsetSum_coeff, map_sum, Finset.sum_mul]
    rw[Finset.sum_comm]
    apply Finset.sum_congr rfl;intro k _
    rw[Finset.mul_sum]
    apply Finset.sum_congr rfl;intro m _
    rw[mul_assoc (Polynomial.C (p.coeff k)), Polynomial.coeff_C_mul, map_mul];ring
  rw[hlin]
  have hterm (k: ℕ) (hk: k∈ Finset.range (B + 1)):
      mobiusHomog B b a (-c') ((Polynomial.C a * Polynomial.X) ^ k *
        (Polynomial.C b + Polynomial.C c' * Polynomial.X) ^ (B - k)) =
      Polynomial.C ((a * b) ^ B) * Polynomial.X ^ k:= by
    rw[Finset.mem_range] at hk
    set d2:= B - k
    have hBk: k + d2= B:= Nat.add_sub_cancel' (by omega)
    have hlin1: (Polynomial.C a * Polynomial.X).natDegree≤ 1:=
      (Polynomial.natDegree_C_mul_le a Polynomial.X).trans Polynomial.natDegree_X_le
    have hlin2: (Polynomial.C b + Polynomial.C c' * Polynomial.X).natDegree≤ 1:=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    have h1: ((Polynomial.C a * Polynomial.X) ^ k).natDegree≤ k:=
      natDegree_pow_le_of_le_one _ k hlin1
    have h2: ((Polynomial.C b + Polynomial.C c' * Polynomial.X) ^ d2).natDegree≤ d2:=
      natDegree_pow_le_of_le_one _ d2 hlin2
    change ∑m∈ Finset.range (B + 1),
      Polynomial.C (((Polynomial.C a * Polynomial.X) ^ k *
        (Polynomial.C b + Polynomial.C c' * Polynomial.X) ^ d2).coeff m) * z1 ^ m * z0 ^ (B - m)= _
    rw[←hBk, hmul_hom _ _ k d2 h1 h2, hpow_hom _ k hlin1, hpow_hom _ d2 hlin2]
    have hc1: Polynomial.C ((Polynomial.C a * Polynomial.X).coeff 0) * z0 +
        Polynomial.C ((Polynomial.C a * Polynomial.X).coeff 1) * z1 =
        Polynomial.C (a * b) * Polynomial.X:= by
      simp[z1, map_mul];ring
    have hc2: Polynomial.C ((Polynomial.C b + Polynomial.C c' * Polynomial.X).coeff 0) * z0 +
        Polynomial.C ((Polynomial.C b + Polynomial.C c' * Polynomial.X).coeff 1) * z1 =
        Polynomial.C (a * b):= by
      simp[z0, z1, map_mul, map_neg];ring
    rw[hc1, hc2, mul_pow, ←map_pow, ←map_pow]
    calc Polynomial.C ((a * b) ^ k) * Polynomial.X ^ k * Polynomial.C ((a * b) ^ d2)
        = (Polynomial.C ((a * b) ^ k) * Polynomial.C ((a * b) ^ d2)) * Polynomial.X ^ k:= by ring
      _= Polynomial.C ((a * b) ^ (k + d2)) * Polynomial.X ^ k:= by rw[←map_mul, ←pow_add]
  have hsum_eq: ∑k∈ Finset.range (B + 1),
      Polynomial.C (p.coeff k) *
        mobiusHomog B b a (-c') ((Polynomial.C a * Polynomial.X) ^ k *
          (Polynomial.C b + Polynomial.C c' * Polynomial.X) ^ (B - k)) =
      ∑k∈ Finset.range (B + 1), Polynomial.C (p.coeff k) * (Polynomial.C ((a * b) ^ B) * Polynomial.X ^ k):=
    Finset.sum_congr rfl fun k hk=>by rw[hterm k hk]
  rw[hsum_eq, Polynomial.smul_eq_C_mul]
  conv_rhs=>rw[Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
  rw[Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _;ring
theorem mobiusHomog_injective(B:ℕ){a b:F}(ha:a≠0)(hb:b≠0)(c':F)
  {p q:Polynomial F}(hp:p.natDegree≤B)(hq:q.natDegree≤B)
  (heq:mobiusHomog B a b c' p=mobiusHomog B a b c' q):p=q:=by
 have h1:=congrArg (mobiusHomog B b a (-c')) heq
 rw[mobiusHomog_inv B a b c' p hp,mobiusHomog_inv B a b c' q hq] at h1
 have hab:(a*b)^B≠0:=pow_ne_zero B (mul_ne_zero ha hb)
 exact smul_right_injective (Polynomial F) hab h1
end PolyColumnReduction
end Koala7000.Plucker
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.Plucker
noncomputable section
open Polynomial MvPolynomial Finset
open Koala7000.TriNodeRank (TriSupport triCount LocalJet localShear localTrunc coeff_localTrunc)
open Koala6971.Order2 (TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul)
open K1_14_1 (otherBlock)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open scoped Polynomial BigOperators
def sourceCoeff2{R:Type} [CommSemiring R](P:TrueSource2 R)
  (e:Fin 3 →₀ ℕ)(a:ℕ)(u:Exponent):R:=
 ((P.coeff e).coeff a).coeff u
def forward2Gen{F:Type} [Field F](H:Polynomial F)(lift:Polynomial (SeedFrac F)):
  TrueSource2 F →ₐ[F] JetPolys2 (SeedFrac F):=
 let h:Polynomial (SeedFrac F):=H.map (algebraMap F (SeedFrac F))
 { toRingHom:=MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))))
    (fun j:Fin 3=>
     ![MvPolynomial.C h*MvPolynomial.X 0+MvPolynomial.C lift,
      MvPolynomial.C h*MvPolynomial.X 1+MvPolynomial.C h.derivative*MvPolynomial.X 0 +
       MvPolynomial.C lift.derivative,
      MvPolynomial.C h*MvPolynomial.X 2+MvPolynomial.C h.derivative*MvPolynomial.X 1 +
       MvPolynomial.C (hasse2 h)*MvPolynomial.X 0+MvPolynomial.C (hasse2 lift)] j)
   commutes':=fun c=>by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (Polynomial.C (MvPolynomial.C c)))=_
    rw[MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_C]
    change MvPolynomial.C (Polynomial.C (algebraMap (Seed F) (SeedFrac F) (MvPolynomial.C c))) =
     MvPolynomial.C (Polynomial.C (algebraMap F (SeedFrac F) c))
    rw[IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F),MvPolynomial.algebraMap_eq] }
section LocalHasseY
variable{F:Type} [Field F]
def hasseY(r:ℕ):LocalJet F →ₗ[F] LocalJet F where
 toFun P:= ∑e∈P.support,
  if r≤e 0 then
   ((e 0).choose r:F)•MvPolynomial.monomial (e-Finsupp.single 0 r) (P.coeff e)
  else 0
 map_add' P Q:=by
  classical
  let f (X0:LocalJet F) (e:Fin 3 →₀ ℕ):LocalJet F:=
   if r≤e 0 then ((e 0).choose r:F)•MvPolynomial.monomial (e-Finsupp.single 0 r) (X0.coeff e) else 0
  have h0 (X0:LocalJet F) (e:Fin 3 →₀ ℕ) (he:e∉X0.support):f X0 e=0:=by
   simp[f,MvPolynomial.notMem_support_iff.mp he]
  have hsub1:(P+Q).support⊆P.support ∪ Q.support:=MvPolynomial.support_add
  change ∑e∈(P+Q).support,f (P+Q) e=(∑e∈P.support,f P e) + ∑e∈Q.support,f Q e
  rw[Finset.sum_subset hsub1 (fun e _ hnot=>h0 _ e hnot),
   Finset.sum_subset Finset.subset_union_left (fun e _ hnot=>h0 _ e hnot),
   Finset.sum_subset Finset.subset_union_right (fun e _ hnot=>h0 _ e hnot),
   ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro e _
  simp only[f]
  split_ifs<;>simp[MvPolynomial.coeff_add,map_add,smul_add]
 map_smul' c P:=by
  classical
  let f (X0:LocalJet F) (e:Fin 3 →₀ ℕ):LocalJet F:=
   if r≤e 0 then ((e 0).choose r:F)•MvPolynomial.monomial (e-Finsupp.single 0 r) (X0.coeff e) else 0
  have hsub:(c•P).support⊆P.support:=MvPolynomial.support_smul
  change ∑e∈(c•P).support,f (c•P) e=c • ∑e∈P.support,f P e
  rw[Finset.sum_subset hsub (fun e _ hnot=>by
     have h0:(c•P).coeff e=0:=MvPolynomial.notMem_support_iff.mp hnot
     simp only[f,h0,map_zero,smul_zero,ite_self]),
   Finset.smul_sum]
  apply Finset.sum_congr rfl;intro e _
  simp only[f]
  split_ifs
  · rw[MvPolynomial.coeff_smul, ←MvPolynomial.smul_monomial,smul_comm]
  · simp
lemma hasseY_monomial(r:ℕ)(e:Fin 3 →₀ ℕ)(p:Polynomial F):
  hasseY r (MvPolynomial.monomial e p) =
   if r≤e 0 then ((e 0).choose r:F)•MvPolynomial.monomial (e-Finsupp.single 0 r) p else 0:=by
 classical
 by_cases hp:p=0
 · subst hp;simp[hasseY]
 · change ∑d∈(MvPolynomial.monomial e p).support,_=_
   rw[MvPolynomial.support_monomial,if_neg hp,Finset.sum_singleton,MvPolynomial.coeff_monomial,
    if_pos rfl]
theorem eval₂_add_hasseY{R:Type*} [CommRing R][Algebra F R]
  (base:Polynomial F →+* R)(hbase:∀c:F,base (Polynomial.C c)=algebraMap F R c)
  (y Δ z v:R)(D:ℕ)(P:LocalJet F)(hP:∀e∈P.support,e 0≤D):
  MvPolynomial.eval₂Hom base ![y+Δ,z,v] P =
   ∑r∈Finset.range (D+1),
    Δ^r*MvPolynomial.eval₂Hom base ![y,z,v] (hasseY r P):=by
 classical
 conv_lhs=>rw[P.as_sum,map_sum]
 have hterm (e:Fin 3 →₀ ℕ) (he:e∈P.support):
   MvPolynomial.eval₂Hom base ![y+Δ,z,v] (MvPolynomial.monomial e (P.coeff e)) =
    ∑r∈Finset.range (D+1),
     Δ^r*MvPolynomial.eval₂Hom base ![y,z,v] (hasseY r (MvPolynomial.monomial e (P.coeff e))):=by
  have heD:e 0≤D:=hP e he
  have heval (y':R) (d:Fin 3 →₀ ℕ) (p:Polynomial F):
    MvPolynomial.eval₂Hom base ![y',z,v] (MvPolynomial.monomial d p) =
     base p*y'^d 0*z^d 1*v^d 2:=by
   rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro j;simp),
    Fin.prod_univ_three]
   simp only[map_mul,map_pow,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons]
   ring
  rw[heval (y+Δ) e (P.coeff e),add_comm y Δ,add_pow,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  rw[←Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ heD))]
  · apply Finset.sum_congr rfl;intro r hr
    rw[Finset.mem_range] at hr
    have hre:r≤e 0:=by omega
    rw[hasseY_monomial,if_pos hre]
    have hsmul:((e 0).choose r:F)•MvPolynomial.monomial (e-Finsupp.single 0 r) (P.coeff e) =
      MvPolynomial.monomial (e-Finsupp.single 0 r) (Polynomial.C ((e 0).choose r:F)*P.coeff e):=by
     rw[MvPolynomial.smul_monomial,Polynomial.smul_eq_C_mul]
    rw[hsmul,heval y (e-Finsupp.single 0 r),map_mul,hbase]
    have h0:(e-Finsupp.single (0:Fin 3) r) 0=e 0-r:=by simp
    have h1:(e-Finsupp.single (0:Fin 3) r) 1=e 1:=by simp
    have h2:(e-Finsupp.single (0:Fin 3) r) 2=e 2:=by simp
    rw[h0,h1,h2,map_natCast]
    ring
  · intro r _ hnot
    rw[Finset.mem_range] at hnot
    rw[hasseY_monomial,if_neg (by omega),map_zero,mul_zero]
 rw[Finset.sum_congr rfl hterm,Finset.sum_comm]
 apply Finset.sum_congr rfl;intro r _
 rw[←Finset.mul_sum, ←map_sum, ←map_sum, ←P.as_sum]
end LocalHasseY
section SimplePoleKerSec
variable{F:Type} [Field F]
def sourceHasse2Gen(i:Fin 2)(r:ℕ):TrueSource2 F →ₗ[F] TrueSource2 F where
 toFun P:= ∑e∈P.support,MvPolynomial.monomial e
  (∑a∈(P.coeff e).support,Polynomial.monomial a (K1_14_1_3.seedCoeff (R:=F) i r ((P.coeff e).coeff a)))
 map_add' P Q:=by
  classical
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  have hcoeff (X0:TrueSource2 F):
    ((∑d∈X0.support,MvPolynomial.monomial d
     (∑b∈(X0.coeff d).support,Polynomial.monomial b
      (K1_14_1_3.seedCoeff (R:=F) i r ((X0.coeff d).coeff b)))).coeff e).coeff a =
    K1_14_1_3.seedCoeff (R:=F) i r ((X0.coeff e).coeff a):=by
   rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
   by_cases he:e∈X0.support
   · rw[Finset.sum_eq_single e]
     · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.finsetSum_coeff]
       by_cases ha:a∈(X0.coeff e).support
       · rw[Finset.sum_eq_single a]
         · simp
         · intro b _ hba;simp[Polynomial.coeff_monomial,hba]
         · intro h';exact(h' ha).elim
       · rw[Finset.sum_eq_zero]
         · rw[Polynomial.notMem_support_iff.mp ha,map_zero]
         · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb)
           simp[Polynomial.coeff_monomial,hba]
     · intro d _ hde;simp[MvPolynomial.coeff_monomial,hde]
     · intro h';exact(h' he).elim
   · rw[Finset.sum_eq_zero]
     · rw[MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero,map_zero]
     · intro d hd;have hde:d≠e:=fun h=>he (h ▸ hd)
       simp[MvPolynomial.coeff_monomial,hde]
  rw[MvPolynomial.coeff_add,Polynomial.coeff_add,hcoeff,hcoeff,hcoeff,MvPolynomial.coeff_add,
   Polynomial.coeff_add,map_add]
 map_smul' c P:=by
  classical
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  have hcoeff (X0:TrueSource2 F):
    ((∑d∈X0.support,MvPolynomial.monomial d
     (∑b∈(X0.coeff d).support,Polynomial.monomial b
      (K1_14_1_3.seedCoeff (R:=F) i r ((X0.coeff d).coeff b)))).coeff e).coeff a =
    K1_14_1_3.seedCoeff (R:=F) i r ((X0.coeff e).coeff a):=by
   rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
   by_cases he:e∈X0.support
   · rw[Finset.sum_eq_single e]
     · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.finsetSum_coeff]
       by_cases ha:a∈(X0.coeff e).support
       · rw[Finset.sum_eq_single a]
         · simp
         · intro b _ hba;simp[Polynomial.coeff_monomial,hba]
         · intro h';exact(h' ha).elim
       · rw[Finset.sum_eq_zero]
         · rw[Polynomial.notMem_support_iff.mp ha,map_zero]
         · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb)
           simp[Polynomial.coeff_monomial,hba]
     · intro d _ hde;simp[MvPolynomial.coeff_monomial,hde]
     · intro h';exact(h' he).elim
   · rw[Finset.sum_eq_zero]
     · rw[MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero,map_zero]
     · intro d hd;have hde:d≠e:=fun h=>he (h ▸ hd)
       simp[MvPolynomial.coeff_monomial,hde]
  rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,hcoeff (c•P),hcoeff P,
   MvPolynomial.coeff_smul,Polynomial.coeff_smul,map_smul]
  rfl
lemma coeff_sourceHasse2Gen(i:Fin 2)(r:ℕ)(P:TrueSource2 F)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((sourceHasse2Gen i r P).coeff e).coeff a =
   K1_14_1_3.seedCoeff (R:=F) i r ((P.coeff e).coeff a):=by
 classical
 change ((∑d∈P.support,MvPolynomial.monomial d
  (∑b∈(P.coeff d).support,Polynomial.monomial b
   (K1_14_1_3.seedCoeff (R:=F) i r ((P.coeff d).coeff b)))).coeff e).coeff a=_
 rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 by_cases he:e∈P.support
 · rw[Finset.sum_eq_single e]
   · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.finsetSum_coeff]
     by_cases ha:a∈(P.coeff e).support
     · rw[Finset.sum_eq_single a]
       · simp
       · intro b _ hba;simp[Polynomial.coeff_monomial,hba]
       · intro h';exact(h' ha).elim
     · rw[Finset.sum_eq_zero]
       · rw[Polynomial.notMem_support_iff.mp ha,map_zero]
       · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb)
         simp[Polynomial.coeff_monomial,hba]
   · intro d _ hde;simp[MvPolynomial.coeff_monomial,hde]
   · intro h';exact(h' he).elim
 · rw[Finset.sum_eq_zero]
   · rw[MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero,map_zero]
   · intro d hd;have hde:d≠e:=fun h=>he (h ▸ hd)
     simp[MvPolynomial.coeff_monomial,hde]
end SimplePoleKerSec
end
end Koala7000.Plucker
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.Plucker
noncomputable section
open Polynomial MvPolynomial Finset
open Koala7000.TriNodeRank (TriSupport triCount LocalJet localShear localTrunc coeff_localTrunc)
open Koala6971.Order2 (TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul)
open K1_14_1 (otherBlock)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open scoped Polynomial BigOperators
section SimplePoleKerSec
variable{F:Type} [Field F]
def shearToFwd(R:Type*)[CommRing R]:
  MvPolynomial (Fin 3) (Polynomial R) →ₐ[Polynomial R] MvPolynomial (Fin 3) (Polynomial R):=
 MvPolynomial.aeval
  ![MvPolynomial.X 2,
   MvPolynomial.X 0+MvPolynomial.C Polynomial.X*MvPolynomial.X 1,
   MvPolynomial.X 1+MvPolynomial.C Polynomial.X*MvPolynomial.X 2]
lemma fwdX_C_dvd_of_localTrunc_zero{R:Type*} [CommRing R](φ:F →+* R)(L:ℕ)
  (Q:LocalJet F)(hQ:localTrunc F L (localShear F Q)=0):
  (MvPolynomial.C (Polynomial.X^L):MvPolynomial (Fin 3) (Polynomial R)) ∣
   MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom φ))
    ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,
     MvPolynomial.X 0+MvPolynomial.C Polynomial.X*MvPolynomial.X 1,
     MvPolynomial.X 1+MvPolynomial.C Polynomial.X*MvPolynomial.X 2] Q:=by

 have hdvd_loc:(MvPolynomial.C (Polynomial.X^L):LocalJet F)∣localShear F Q:=by
  rw[MvPolynomial.C_dvd_iff_dvd_coeff]
  intro e
  rw[Polynomial.X_pow_dvd_iff]
  intro d hd
  have hc:=congrArg (fun H:LocalJet F=>(H.coeff e).coeff d) hQ
  rw[coeff_localTrunc,if_pos hd] at hc
  simpa using hc

 let mapφ:LocalJet F →+* MvPolynomial (Fin 3) (Polynomial R):=
  MvPolynomial.map (Polynomial.mapRingHom φ)
 have hdvd_map:(MvPolynomial.C (Polynomial.X^L):MvPolynomial (Fin 3) (Polynomial R)) ∣
   shearToFwd R (mapφ (localShear F Q)):=by
  obtain⟨U,hU⟩:=hdvd_loc
  refine⟨shearToFwd R (mapφ U), ?_⟩
  rw[hU,map_mul,map_mul]
  congr 1
  simp[mapφ,shearToFwd]

 have hcomp:(shearToFwd R).toRingHom.comp (mapφ.comp (localShear F).toRingHom) =
   MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom φ))
    ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,
     MvPolynomial.X 0+MvPolynomial.C Polynomial.X*MvPolynomial.X 1,
     MvPolynomial.X 1+MvPolynomial.C Polynomial.X*MvPolynomial.X 2]:=by
  apply MvPolynomial.ringHom_ext
  · intro p
    simp[shearToFwd,mapφ,localShear]
  · intro j
    fin_cases j
    · simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
       MvPolynomial.eval₂Hom_X',Fin.zero_eta,Fin.isValue,Matrix.cons_val_zero,
       localShear,mapφ,shearToFwd,MvPolynomial.aeval_X,
       map_add,map_sub,map_mul,map_pow,MvPolynomial.map_C,MvPolynomial.map_X,
       Polynomial.coe_mapRingHom,Polynomial.map_X,Polynomial.map_pow,
       MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq,Matrix.cons_val_one,
       Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
      ring
    · simp[localShear,mapφ,shearToFwd]
    · simp[localShear,mapφ,shearToFwd]
 rw[←RingHom.congr_fun hcomp Q]
 exact hdvd_map
def embedUnivarSeed(i:Fin 2)(p:Polynomial F):Seed F:=
 Polynomial.aeval (MvPolynomial.X i) p
lemma embedUnivarSeed_coeff(i:Fin 2)(p:Polynomial F)(s:Fin 2 →₀ ℕ):
  (embedUnivarSeed i p).coeff s=if s (otherBlock i)=0 then p.coeff (s i) else 0:=by
 classical
 have hoth_ne:otherBlock i≠i:=by fin_cases i<;>decide
 have hfin2_cases:∀j:Fin 2,j≠i→j= otherBlock i:=by
  intro j hj;fin_cases i<;>fin_cases j<;>simp_all[otherBlock]
 induction p using Polynomial.induction_on' with
 | add p1 p2 h1 h2=>
  simp only[embedUnivarSeed,map_add,MvPolynomial.coeff_add,Polynomial.coeff_add]
  rw[←embedUnivarSeed, ←embedUnivarSeed,h1,h2]
  split_ifs<;>simp
 | monomial k c=>
  rw[embedUnivarSeed,Polynomial.aeval_monomial,MvPolynomial.algebraMap_eq,
   MvPolynomial.X_pow_eq_monomial,MvPolynomial.C_mul_monomial,mul_one,
   MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,Finsupp.single_apply]
  by_cases ho:s (otherBlock i)=0
  · rw[if_pos ho]
    by_cases hk:k=s i
    · have hseq:Finsupp.single i k=s:=by
       ext j;by_cases hji:j=i
       · rw[hji,Finsupp.single_eq_same,hk]
       · rw[hfin2_cases j hji,Finsupp.single_eq_of_ne hoth_ne,ho]
      rw[if_pos hseq,if_pos hk]
    · have hsne:Finsupp.single i k≠s:=fun h=>hk (by simpa using congrArg (fun f=>f i) h)
      rw[if_neg hsne,if_neg hk]
  · rw[if_neg ho]
    have hsne:Finsupp.single i k≠s:=by
     intro h;apply ho
     have:=congrArg (fun f:Fin 2 →₀ ℕ=>f (otherBlock i)) h
     rw[Finsupp.single_eq_of_ne hoth_ne] at this;exact this.symm
    rw[if_neg hsne]
lemma embedUnivarSeed_injective(i:Fin 2):Function.Injective (embedUnivarSeed (F:=F) i):=by
 intro p q h
 apply Polynomial.ext;intro k
 have hc:=congrArg (fun f:Seed F=>f.coeff (Finsupp.single i k)) h
 rw[embedUnivarSeed_coeff,embedUnivarSeed_coeff] at hc
 have hne:otherBlock i≠i:=by fin_cases i<;>decide
 simpa[Finsupp.single_eq_of_ne hne] using hc

/-- Factor the monomial calculation before applying the coefficient expansion. -/
theorem forward_constant_monomial(t:SeedFrac F)(e:Fin 3 →₀ ℕ)
  (p:Polynomial (Seed F)):
  forward2Gen Polynomial.X (Polynomial.C t) (MvPolynomial.monomial e p) =
   MvPolynomial.C (p.map (algebraMap (Seed F) (SeedFrac F))) *
    (MvPolynomial.C Polynomial.X*MvPolynomial.X 0+MvPolynomial.C (Polynomial.C t))^e 0 *
    (MvPolynomial.C Polynomial.X*MvPolynomial.X 1+MvPolynomial.X 0)^e 1 *
    (MvPolynomial.C Polynomial.X*MvPolynomial.X 2+MvPolynomial.X 1)^e 2:=by
 rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro j;simp),Fin.prod_univ_three]
 simp only[map_mul,map_pow]
 have hC:forward2Gen Polynomial.X (Polynomial.C t) (MvPolynomial.C p) =
   MvPolynomial.C (p.map (algebraMap (Seed F) (SeedFrac F))):=by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p)=_
  rw[MvPolynomial.eval₂Hom_C]
  rfl
 let h:=Polynomial.X.map (algebraMap F (SeedFrac F))
 have hx:h=Polynomial.X:=Polynomial.map_X _
 have hX0:forward2Gen Polynomial.X (Polynomial.C t) (MvPolynomial.X 0) =
   MvPolynomial.C Polynomial.X*MvPolynomial.X 0+MvPolynomial.C (Polynomial.C t):=by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)=_
  rw[MvPolynomial.eval₂Hom_X']
  change MvPolynomial.C h*MvPolynomial.X 0+MvPolynomial.C (Polynomial.C t)=_
  rw[hx]
 have hX1:forward2Gen Polynomial.X (Polynomial.C t) (MvPolynomial.X 1) =
   MvPolynomial.C Polynomial.X*MvPolynomial.X 1+MvPolynomial.X 0:=by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1)=_
  rw[MvPolynomial.eval₂Hom_X']
  change MvPolynomial.C h*MvPolynomial.X 1 +
   MvPolynomial.C h.derivative*MvPolynomial.X 0+MvPolynomial.C (Polynomial.C t).derivative=_
  rw[hx,Polynomial.derivative_X,Polynomial.derivative_C,map_one,map_zero,one_mul,add_zero]
 have hX2:forward2Gen Polynomial.X (Polynomial.C t) (MvPolynomial.X 2) =
   MvPolynomial.C Polynomial.X*MvPolynomial.X 2+MvPolynomial.X 1:=by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2)=_
  rw[MvPolynomial.eval₂Hom_X']
  change MvPolynomial.C h*MvPolynomial.X 2 +
   MvPolynomial.C h.derivative*MvPolynomial.X 1 +
   MvPolynomial.C (hasse2 h)*MvPolynomial.X 0+MvPolynomial.C (hasse2 (Polynomial.C t))=_
  rw[hx,Polynomial.derivative_X,hasse2_X,hasse2_C,map_one,map_zero,
   one_mul,zero_mul,add_zero,add_zero]
 rw[hC,hX0,hX1,hX2]
 simp only[mul_assoc]

end SimplePoleKerSec
end
end Koala7000.Plucker
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.Plucker
noncomputable section
open Polynomial MvPolynomial Finset
open Koala7000.TriNodeRank (TriSupport triCount LocalJet localShear localTrunc coeff_localTrunc)
open Koala6971.Order2 (TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul)
open K1_14_1 (otherBlock)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open scoped Polynomial BigOperators
section LocalHasseY
variable{F:Type} [Field F]
def shearCoeff(q j i y h:ℕ):F:=
 if i≤y then (-1:F)^(y-i)*((q-j).choose h:F)*((q-j-h).choose (y-i):F) else 0
theorem coeff_localShear_hasseY_monomial(q j i a r:ℕ)(hij:i≤j)(hjq:j≤q)
  (e:Fin 3 →₀ ℕ)(d:ℕ):
  ((localShear F (hasseY r (MvPolynomial.monomial (jetMon3 (q-j) (j-i) i)
    (Polynomial.monomial a (1:F))))).coeff e).coeff d =
   if e 0+e 1+e 2+r=q∧d=a+(q-j-r)+2*e 0+(e 2-i)∧i≤e 2 then
    ((e 0+r).choose r:F)*shearCoeff (F:=F) q j i (e 2) (e 0+r)
   else 0:=by
 classical
 rw[hasseY_monomial]
 simp only[jetMon3_zero]
 by_cases hr:r≤q-j
 · rw[if_pos hr]
   set n:=q-j-r
   have hsub_eq:jetMon3 (q-j) (j-i) i-Finsupp.single (0:Fin 3) r=jetMon3 n (j-i) i:=by
    ext s;fin_cases s<;>simp[jetMon3,n]
   have hsmul_shear (s:F) (Q:LocalJet F):localShear F (s•Q)=s•localShear F Q:=
    map_smul ((localShear F).restrictScalars F) s Q
   rw[hsub_eq,hsmul_shear,MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]

   have hexp:localShear F (MvPolynomial.monomial (jetMon3 n (j-i) i) (Polynomial.monomial a (1:F))) =
     ∑m∈Finset.range (n+1), ∑k∈Finset.range (n-m+1),
      ((-1:F)^k*(n.choose m:F)*((n-m).choose k:F)) •
       MvPolynomial.monomial (jetMon3 m (n-m-k+(j-i)) (k+i))
        (Polynomial.monomial (a+n+2*m+k) (1:F)):=by
    have hX0:localShear F (MvPolynomial.X 0) =
      MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
      MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2 +
      MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0:=by
     simp[localShear]
    have hX1:localShear F (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[localShear]
    have hX2:localShear F (MvPolynomial.X 2)=MvPolynomial.X 2:=by simp[localShear]
    have hC:localShear F (MvPolynomial.C (Polynomial.monomial a (1:F))) =
      MvPolynomial.C (Polynomial.monomial a (1:F)):=by simp[localShear]
    rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro s;simp),
     Fin.prod_univ_three]
    simp only[jetMon3_zero,jetMon3_one,jetMon3_two,map_mul,map_pow]
    rw[hC,hX0,hX1,hX2]
    have hbin1:(MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
       MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2 +
       MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0)^n =
      ∑m∈Finset.range (n+1),
       ((MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0)^m *
        (MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
         MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2)^(n-m)*(n.choose m:LocalJet F)):=by
     rw[add_comm,add_pow]
    rw[hbin1,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro m hm
    rw[Finset.mem_range] at hm
    have hbin2:(MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
       MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2)^(n-m) =
      ∑k∈Finset.range (n-m+1),
       ((-MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2)^k *
        (MvPolynomial.C Polynomial.X*MvPolynomial.X 1)^(n-m-k)*((n-m).choose k:LocalJet F)):=by
     rw[sub_eq_add_neg,add_comm,add_pow]
     apply Finset.sum_congr rfl;intro k _
     have: -(MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:LocalJet F) =
       -MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:=by ring
     rw[this]
    rw[hbin2]
    simp only[Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro k hk
    rw[Finset.mem_range] at hk

    rw[MvPolynomial.smul_monomial,Polynomial.smul_monomial,smul_eq_mul,mul_one,
     MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by intro s;simp),Fin.prod_univ_three]
    simp only[jetMon3_zero,jetMon3_one,jetMon3_two]
    have hneg:(-MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:LocalJet F)^k =
      MvPolynomial.C (Polynomial.C ((-1:F)^k))*MvPolynomial.C (Polynomial.X^(2*k))*MvPolynomial.X 2^k:=by
     have hbase:(-MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:LocalJet F) =
       MvPolynomial.C (Polynomial.C (-1:F))*MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:=by
      rw[Polynomial.C_neg,Polynomial.C_1,map_neg,map_one];ring
     rw[hbase,mul_pow,mul_pow, ←map_pow MvPolynomial.C, ←map_pow Polynomial.C, ←map_pow MvPolynomial.C, ←pow_mul]
    have hX3:(MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0:LocalJet F)^m =
      MvPolynomial.C (Polynomial.X^(3*m))*MvPolynomial.X 0^m:=by
     rw[mul_pow, ←map_pow MvPolynomial.C, ←pow_mul]
    have hX1:(MvPolynomial.C Polynomial.X*MvPolynomial.X 1:LocalJet F)^(n-m-k) =
      MvPolynomial.C (Polynomial.X^(n-m-k))*MvPolynomial.X 1^(n-m-k):=by
     rw[mul_pow, ←map_pow MvPolynomial.C]
    have hnat1:(n.choose m:LocalJet F)=MvPolynomial.C (Polynomial.C (n.choose m:F)):=by simp
    have hnat2:((n-m).choose k:LocalJet F)=MvPolynomial.C (Polynomial.C ((n-m).choose k:F)):=by simp
    rw[hneg,hX3,hX1,hnat1,hnat2]
    have hCprod:
      (MvPolynomial.C (Polynomial.monomial a (1:F)):LocalJet F) *
       MvPolynomial.C (Polynomial.X^(3*m)) *
       MvPolynomial.C (Polynomial.C ((-1:F)^k)) *
       MvPolynomial.C (Polynomial.X^(2*k)) *
       MvPolynomial.C (Polynomial.X^(n-m-k)) *
       MvPolynomial.C (Polynomial.C ((n-m).choose k:F)) *
       MvPolynomial.C (Polynomial.C (n.choose m:F)) =
      (MvPolynomial.C (Polynomial.monomial (a+n+2*m+k)
       ((-1:F)^k*(n.choose m:F)*((n-m).choose k:F))):LocalJet F):=by
     simp only[←map_mul MvPolynomial.C]
     apply congrArg MvPolynomial.C
     rw[Polynomial.monomial_one_right_eq_X_pow, ←Polynomial.C_mul_X_pow_eq_monomial]
     have hpowX:(Polynomial.X:Polynomial F)^a*Polynomial.X^(3*m) *
       Polynomial.X^(2*k)*Polynomial.X^(n-m-k) =
       Polynomial.X^(a+n+2*m+k):=by
      simp only[←pow_add];congr 1;omega
     rw[←hpowX,map_mul,map_mul];ring
    have hZpow:(MvPolynomial.X 1:LocalJet F)^(n-m-k)*MvPolynomial.X 1^(j-i) =
      (MvPolynomial.X 1:LocalJet F)^(n-m-k+(j-i)):=(pow_add _ _ _).symm
    have hEpow:(MvPolynomial.X 2:LocalJet F)^k*MvPolynomial.X 2^i =
      (MvPolynomial.X 2:LocalJet F)^(k+i):=(pow_add _ _ _).symm
    rw[←hCprod, ←hZpow, ←hEpow];ring
   rw[hexp,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
   by_cases hcond:e 0+e 1+e 2+r=q∧d=a+(q-j-r)+2*e 0+(e 2-i)∧i≤e 2
   · rw[if_pos hcond]
     by_cases hbound:e 0≤n∧e 2-i≤n-e 0
     · rw[Finset.sum_eq_single (e 0)]
       · rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,Finset.sum_eq_single (e 2-i)]
         · have hje:jetMon3 (e 0) (n-e 0-(e 2-i)+(j-i)) ((e 2-i)+i)=e:=by
            ext s;fin_cases s<;>simp[jetMon3]<;>omega
           rw[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,if_pos hje,
            Polynomial.coeff_smul,Polynomial.coeff_monomial,Finsupp.single_apply,
            if_pos (by omega),smul_eq_mul,mul_one]
           simp only[shearCoeff,if_pos hcond.2.2]
           have hchoose_nat:(q-j).choose r*(q-j-r).choose (e 0) =
             (q-j).choose (e 0+r)*(e 0+r).choose r:=by
            have h1:=Nat.choose_mul (n:=q-j) (k:=e 0+r) (s:=r) (by omega)
            have h2:e 0+r-r=e 0:=by omega
            rw[h2] at h1;exact h1.symm
           have hchooseF:((q-j).choose r:F)*((q-j-r).choose (e 0):F) =
             ((q-j).choose (e 0+r):F)*((e 0+r).choose r:F):=by
            have h:=congrArg (Nat.cast (R:=F)) hchoose_nat
            push_cast at h;exact h
           have hsub2:n-e 0=q-j-(e 0+r):=by omega
           rw[hsub2]
           calc ((q-j).choose r:F) *
               ((-1:F)^(e 2-i)*((q-j-r).choose (e 0):F) *
                ((q-j-(e 0+r)).choose (e 2-i):F))
             = (((q-j).choose r:F)*((q-j-r).choose (e 0):F)) *
               ((-1:F)^(e 2-i)*((q-j-(e 0+r)).choose (e 2-i):F)):=by ring
            _=(((q-j).choose (e 0+r):F)*((e 0+r).choose r:F)) *
               ((-1:F)^(e 2-i)*((q-j-(e 0+r)).choose (e 2-i):F)):=by rw[hchooseF]
            _=((e 0+r).choose r:F) *
               ((-1:F)^(e 2-i)*((q-j).choose (e 0+r):F) *
                ((q-j-(e 0+r)).choose (e 2-i):F)):=by ring
         · intro k _ hkne
           have hne:jetMon3 (e 0) (n-e 0-k+(j-i)) (k+i)≠e:=by
            intro h;have:=congrArg (fun g:Fin 3 →₀ ℕ=>g 2) h
            simp only[jetMon3_two] at this;omega
           simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hne]
         · intro h';exact(h' (Finset.mem_range.mpr (by omega))).elim
       · intro m _ hmne
         rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
         apply Finset.sum_eq_zero;intro k _
         have hne:jetMon3 m (n-m-k+(j-i)) (k+i)≠e:=by
          intro h;have:=congrArg (fun g:Fin 3 →₀ ℕ=>g 0) h
          simp only[jetMon3_zero] at this;exact hmne this
         simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hne]
       · intro h';exact(h' (Finset.mem_range.mpr (by omega))).elim
     ·
      have hLHS0: ∑m∈Finset.range (n+1),
        ((∑k∈Finset.range (n-m+1),
         ((-1:F)^k*(n.choose m:F)*((n-m).choose k:F)) •
          MvPolynomial.monomial (jetMon3 m (n-m-k+(j-i)) (k+i))
           (Polynomial.monomial (a+n+2*m+k) (1:F))).coeff e).coeff d=0:=by
       apply Finset.sum_eq_zero;intro m hm
       rw[Finset.mem_range] at hm
       rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
       apply Finset.sum_eq_zero;intro k hk
       rw[Finset.mem_range] at hk
       have hne:jetMon3 m (n-m-k+(j-i)) (k+i)≠e:=by
        intro h
        have h0:=congrArg (fun g:Fin 3 →₀ ℕ=>g 0) h
        have h2:=congrArg (fun g:Fin 3 →₀ ℕ=>g 2) h
        simp only[jetMon3_zero,jetMon3_two] at h0 h2
        omega
       simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hne]
      rw[hLHS0,mul_zero]
      simp only[shearCoeff,if_pos hcond.2.2]
      by_cases h1:e 0≤n
      · have h2:q-j-(e 0+r)<e 2-i:=by omega
        rw[Nat.choose_eq_zero_of_lt h2];simp
      · have h2:q-j<e 0+r:=by omega
        rw[Nat.choose_eq_zero_of_lt h2];simp
   · rw[if_neg hcond]
     rw[show(∑m∈Finset.range (n+1),
       ((∑k∈Finset.range (n-m+1),
        ((-1:F)^k*(n.choose m:F)*((n-m).choose k:F)) •
         MvPolynomial.monomial (jetMon3 m (n-m-k+(j-i)) (k+i))
          (Polynomial.monomial (a+n+2*m+k) (1:F))).coeff e).coeff d)=0 from by
      apply Finset.sum_eq_zero;intro m hm
      rw[Finset.mem_range] at hm
      rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero;intro k hk
      rw[Finset.mem_range] at hk
      by_cases hje:jetMon3 m (n-m-k+(j-i)) (k+i)=e
      · have h0:=congrArg (fun g:Fin 3 →₀ ℕ=>g 0) hje
        have h1:=congrArg (fun g:Fin 3 →₀ ℕ=>g 1) hje
        have h2:=congrArg (fun g:Fin 3 →₀ ℕ=>g 2) hje
        simp only[jetMon3_zero,jetMon3_one,jetMon3_two] at h0 h1 h2
        have hdne:a+n+2*m+k≠d:=by intro hd;apply hcond;refine⟨by omega,by omega,by omega⟩
        simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hje,Polynomial.coeff_smul,
         Polynomial.coeff_monomial,hdne]
      · simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hje],mul_zero]
 · rw[if_neg hr,map_zero]
   simp only[MvPolynomial.coeff_zero,Pi.zero_apply,Polynomial.coeff_zero]
   split_ifs with hcond
   · simp only[shearCoeff,if_pos hcond.2.2]
     rw[Nat.choose_eq_zero_of_lt (by omega:q-j<e 0+r)];simp
   · rfl
theorem exists_block_centered_kernel(w t u L g q k:ℕ):
  let cols:=((Finset.range (min q t+1)) ×ˢ (Finset.range (u+1))).filter
   (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧w≤k+ji.1+ji.2∧k+ji.1+ji.2<w+L)
  ∃v:Fin (uCount w t u L g q k)→(cols→F),
   LinearIndependent F v ∧
   ∀idx:Fin (uCount w t u L g q k), ∀r≤g,
    localTrunc F L (localShear F (hasseY r
     (∑ji:cols,v idx ji •
      MvPolynomial.monomial (jetMon3 (q-ji.1.1) (ji.1.1-ji.1.2) ji.1.2)
       (Polynomial.monomial (k+ji.1.1+ji.1.2-w) (1:F)))))=0:=by
 classical
 set cols:=((Finset.range (min q t+1)) ×ˢ (Finset.range (u+1))).filter
  (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧w≤k+ji.1+ji.2∧k+ji.1+ji.2<w+L)
 set rows:=((Finset.range (q+1)) ×ˢ (Finset.range (q+1))).filter
  (fun yh=>yh.1+yh.2≤q∧yh.1+q+k+2*yh.2<w+L+3*min yh.2 g)
 let Φ:(cols→F) →ₗ[F] (rows→F):=
  { toFun:=fun c yh=> ∑ji:cols,c ji*shearCoeff (F:=F) q ji.1.1 ji.1.2 yh.1.1 yh.1.2
    map_add':=fun c1 c2=>by ext yh;simp[add_mul,Finset.sum_add_distrib]
    map_smul':=fun s c=>by ext yh;simp[mul_assoc,Finset.mul_sum] }
 have hker_dim:uCount w t u L g q k≤Module.finrank F (LinearMap.ker Φ):=by
  have hnull:=Φ.finrank_range_add_finrank_ker
  rw[Module.finrank_pi,Fintype.card_coe] at hnull
  have hrg:Module.finrank F (LinearMap.range Φ)≤rows.card:=by
   refine(LinearMap.range Φ).finrank_le.trans ?_
   rw[Module.finrank_pi,Fintype.card_coe]
  change cols.card-rows.card≤Module.finrank F (LinearMap.ker Φ)
  omega
 let b:=Module.finBasis F (LinearMap.ker Φ)
 let emb:Fin (uCount w t u L g q k)→Fin (Module.finrank F (LinearMap.ker Φ)):=Fin.castLE hker_dim
 let v:Fin (uCount w t u L g q k)→(cols→F):=fun idx=>(b (emb idx)).1
 refine⟨v, ?_, ?_⟩
 · have hli1:LinearIndependent F (fun idx:Fin (uCount w t u L g q k)=>b (emb idx)):=
    b.linearIndependent.comp emb (Fin.castLE_injective hker_dim)
   exact hli1.map' (LinearMap.ker Φ).subtype (Submodule.ker_subtype _)
 · intro idx r hrg
   have hmem:v idx∈LinearMap.ker Φ:=(b (emb idx)).2
   have hΦ0:∀yh:rows, ∑ji:cols,v idx ji*shearCoeff (F:=F) q ji.1.1 ji.1.2 yh.1.1 yh.1.2=0:=
    fun yh=>congrFun (LinearMap.mem_ker.mp hmem) yh
   apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro d
   rw[coeff_localTrunc]
   simp only[MvPolynomial.coeff_zero,Pi.zero_apply,Polynomial.coeff_zero]
   split_ifs with hdL
   · let shearL:LocalJet F →ₗ[F] LocalJet F:=((localShear F).restrictScalars F).toLinearMap
     change ((shearL (hasseY r (∑ji:cols,_))).coeff e).coeff d=0
     rw[map_sum,map_sum,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
     by_cases hact:e 0+e 1+e 2+r=q∧d+w+3*r=q+k+e 2+2*(e 0+r)
     · have hyh:(e 2,e 0+r)∈rows:=by
        simp only[rows,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
        refine⟨⟨by omega,by omega⟩,by omega,by omega⟩
       have hterm (ji:cols):
         ((shearL (hasseY r (v idx ji •
          MvPolynomial.monomial (jetMon3 (q-ji.1.1) (ji.1.1-ji.1.2) ji.1.2)
           (Polynomial.monomial (k+ji.1.1+ji.1.2-w) (1:F))))).coeff e).coeff d =
         ((e 0+r).choose r:F)*(v idx ji*shearCoeff (F:=F) q ji.1.1 ji.1.2 (e 2) (e 0+r)):=by
        have hji:=ji.2
        simp only[cols,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
        rw[map_smul,map_smul,MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
        change v idx ji*((localShear F (hasseY r _)).coeff e).coeff d=_
        rw[coeff_localShear_hasseY_monomial q ji.1.1 ji.1.2 (k+ji.1.1+ji.1.2-w) r
          hji.2.1 (by omega) e d]
        by_cases hrj:r≤q-ji.1.1
        · by_cases hie:ji.1.2≤e 2
          · rw[if_pos ⟨hact.1,by omega,hie⟩];ring
          · rw[if_neg (fun h=>hie h.2.2),mul_zero]
            simp only[shearCoeff,if_neg hie,mul_zero]
        · have hsc0:shearCoeff (F:=F) q ji.1.1 ji.1.2 (e 2) (e 0+r)=0:=by
           simp only[shearCoeff]
           split_ifs
           · rw[Nat.choose_eq_zero_of_lt (by omega:q-ji.1.1<e 0+r)];simp
           · rfl
          rw[hsc0,mul_zero,mul_zero,mul_zero,ite_self,mul_zero]
       simp_rw [hterm, ←Finset.mul_sum]
       rw[hΦ0 ⟨(e 2,e 0+r),hyh⟩,mul_zero]
     · apply Finset.sum_eq_zero;intro ji _
       have hji:=ji.2
       simp only[cols,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
       rw[map_smul,map_smul,MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
       change v idx ji*((localShear F (hasseY r _)).coeff e).coeff d=0
       rw[coeff_localShear_hasseY_monomial q ji.1.1 ji.1.2 (k+ji.1.1+ji.1.2-w) r
         hji.2.1 (by omega) e d]
       by_cases hrj:r≤q-ji.1.1
       · rw[if_neg (fun hc=>hact ⟨hc.1,by omega⟩),mul_zero]
       · have hsc0:shearCoeff (F:=F) q ji.1.1 ji.1.2 (e 2) (e 0+r)=0:=by
          simp only[shearCoeff]
          split_ifs
          · rw[Nat.choose_eq_zero_of_lt (by omega:q-ji.1.1<e 0+r)];simp
          · rfl
         rw[hsc0,mul_zero,ite_self,mul_zero]
   · rfl
end LocalHasseY
section SimplePoleKerSec
variable{F:Type} [Field F]
def SingleSeedSlice(F:Type)[Field F](i:Fin 2)(B L D w t u:ℕ):
  Submodule F (TrueSource2 F) where
 carrier:={P | ∀e a s,sourceCoeff2 P e a s≠0 →
  TriSupport D w t u e∧a<L∧s i≤B∧s (otherBlock i)=0}
 zero_mem':=by intro _ _ _ h;exact(h (by simp[sourceCoeff2])).elim
 add_mem':=fun {P Q} hP hQ e a s hne=>by
  by_contra hnot;apply hne
  have h1:sourceCoeff2 P e a s=0:=by by_contra h;exact hnot (hP e a s h)
  have h2:sourceCoeff2 Q e a s=0:=by by_contra h;exact hnot (hQ e a s h)
  simp only[sourceCoeff2,MvPolynomial.coeff_add,Polynomial.coeff_add] at h1 h2 ⊢
  rw[h1,h2,add_zero]
 smul_mem':=fun c {P} hP e a s hne=>by
  by_contra hnot;apply hne
  have h1:sourceCoeff2 P e a s=0:=by by_contra h;exact hnot (hP e a s h)
  simp only[sourceCoeff2,MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul] at h1 ⊢
  rw[h1,mul_zero]
set_option maxSynthPendingDepth 16 in
theorem singleSeedSlice_finite_and_finrank(F:Type)[Field F](i:Fin 2)(B L D w t u:ℕ):
  Module.Finite F (SingleSeedSlice F i B L D w t u) ∧
   Module.finrank F (SingleSeedSlice F i B L D w t u)=(B+1)*L*triCount D w t u:=by
 classical
 have hoth_ne:otherBlock i≠i:=by fin_cases i<;>decide
 have hfin2_cases:∀j:Fin 2,j≠i→j= otherBlock i:=by
  intro j hj;fin_cases i<;>fin_cases j<;>simp_all[otherBlock]
 let idx:=(triSupportFinset D w t u) ×ˢ ((Finset.range L) ×ˢ (Finset.range (B+1)))
 let basisFun:idx→ SingleSeedSlice F i B L D w t u:=fun x=>
  ⟨MvPolynomial.monomial x.1.1 (Polynomial.monomial x.1.2.1 (MvPolynomial.monomial (Finsupp.single i x.1.2.2) (1:F))),
   fun e a s hne=>by
    have hx:=x.2
    simp only[idx,Finset.mem_product,mem_triSupportFinset,Finset.mem_range] at hx
    simp only[sourceCoeff2,MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with h1
    · subst h1
      rw[Polynomial.coeff_monomial,Finsupp.single_apply] at hne
      split_ifs at hne with h2
      · subst h2
        rw[MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with h3
        · subst h3
          refine⟨hx.1,hx.2.1,by simp;omega,Finsupp.single_eq_of_ne hoth_ne⟩
        · exact(hne rfl).elim
      · simp at hne
    · simp at hne⟩
 have hli:LinearIndependent F basisFun:=by
  rw[Fintype.linearIndependent_iff]
  intro c hc x
  have hval:=congrArg (fun P:SingleSeedSlice F i B L D w t u=>
   sourceCoeff2 P.1 x.1.1 x.1.2.1 (Finsupp.single i x.1.2.2)) hc
  simp only[Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero,sourceCoeff2,
   MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,Polynomial.finsetSum_coeff,
   Polynomial.coeff_smul,smul_eq_mul,MvPolynomial.coeff_zero,Polynomial.coeff_zero] at hval
  rw[Finset.sum_eq_single x] at hval
  · simpa[basisFun] using hval
  · intro y _ hyx
    by_cases h1:y.1.1=x.1.1
    · by_cases h2:y.1.2.1=x.1.2.1
      · have h3:Finsupp.single i y.1.2.2≠Finsupp.single i x.1.2.2:=by
         intro h
         have h3':=congrArg (fun f:Fin 2 →₀ ℕ=>f i) h
         simp only[Finsupp.single_eq_same] at h3'
         exact hyx (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3')))
        simp[basisFun,h1,h2,h3]
      · simp[basisFun,h1,h2]
    · simp[basisFun,h1]
  · intro h';exact(h' (Finset.mem_univ _)).elim
 have hsp:Submodule.span F (Set.range basisFun)= ⊤ := by
  rw[eq_top_iff];intro P _
  have hPsum:P= ∑e∈P.1.support, ∑a∈(P.1.coeff e).support, ∑s∈((P.1.coeff e).coeff a).support,
    if h:(e,a,s i)∈idx then (sourceCoeff2 P.1 e a s)•basisFun ⟨(e,a,s i),h⟩ else 0:=by
   apply Subtype.ext
   apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a;apply MvPolynomial.ext;intro s
   change sourceCoeff2 P.1 e a s=_
   simp only[Submodule.coe_sum]
   rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
   by_cases hnz:sourceCoeff2 P.1 e a s≠0
   · have hcond:=P.2 e a s hnz
     have he:e∈P.1.support:=MvPolynomial.mem_support_iff.mpr fun h=>hnz (by simp[sourceCoeff2,h])
     have ha:a∈(P.1.coeff e).support:=Polynomial.mem_support_iff.mpr fun h=>hnz (by simp[sourceCoeff2,h])
     have hs:s∈((P.1.coeff e).coeff a).support:=MvPolynomial.mem_support_iff.mpr hnz
     have hs_eq:Finsupp.single i (s i)=s:=by
      ext j;by_cases hji:j=i
      · rw[hji,Finsupp.single_eq_same]
      · rw[hfin2_cases j hji,Finsupp.single_eq_of_ne hoth_ne,hcond.2.2.2]
     have hmem:(e,a,s i)∈idx:=by
      simp only[idx,Finset.mem_product,mem_triSupportFinset,Finset.mem_range]
      exact⟨hcond.1,hcond.2.1,by omega⟩
     rw[Finset.sum_eq_single e]
     · rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum,
        Finset.sum_eq_single a]
       · rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum,
          Finset.sum_eq_single s]
         · rw[dif_pos hmem]
           simp[basisFun,hs_eq,sourceCoeff2]
         · intro s' hs' hsne
           split_ifs with hm
           · have hs'c:=P.2 e a s' (MvPolynomial.mem_support_iff.mp hs')
             have hs'ne:Finsupp.single i (s' i)≠s:=by
              intro h;apply hsne
              ext j;by_cases hji:j=i
              · rw[hji];simpa using congrArg (fun f:Fin 2 →₀ ℕ=>f i) h
              · rw[hfin2_cases j hji,hs'c.2.2.2,hcond.2.2.2]
             simp[basisFun,hs'ne]
           · simp
         · intro h';exact(h' hs).elim
       · intro a' _ hane
         rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
         apply Finset.sum_eq_zero;intro s' _
         split_ifs<;>simp[basisFun,hane]
       · intro h';exact(h' ha).elim
     · intro e' _ hene
       rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
       apply Finset.sum_eq_zero;intro a' _
       rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
       apply Finset.sum_eq_zero;intro s' _
       split_ifs<;>simp[basisFun,hene]
     · intro h';exact(h' he).elim
   · push Not at hnz;rw[hnz]
     symm;apply Finset.sum_eq_zero;intro e' _
     rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
     apply Finset.sum_eq_zero;intro a' _
     rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
     apply Finset.sum_eq_zero;intro s' hs'
     split_ifs with hm
     · by_cases he':e'=e
       · subst he'
         by_cases ha':a'=a
         · subst ha'
           have hs'c:=P.2 e' a' s' (MvPolynomial.mem_support_iff.mp hs')
           have hs'eq:Finsupp.single i (s' i)=s':=by
            ext j;by_cases hji:j=i
            · rw[hji,Finsupp.single_eq_same]
            · rw[hfin2_cases j hji,Finsupp.single_eq_of_ne hoth_ne,hs'c.2.2.2]
           by_cases hss:s'=s
           · subst hss;simp[basisFun,hs'eq,hnz]
           · simp[basisFun,hs'eq,hss]
         · simp[basisFun,ha']
       · simp[basisFun,he']
     · simp
  rw[hPsum]
  refine Submodule.sum_mem _ fun e _=>Submodule.sum_mem _ fun a _=>
   Submodule.sum_mem _ fun s _=> ?_
  split_ifs with hm
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(e,a,s i),hm⟩,rfl⟩)
  · exact Submodule.zero_mem _
 refine⟨Module.Finite.of_basis (Module.Basis.mk hli hsp.ge), ?_⟩
 have hfr:=finrank_span_eq_card hli
 rw[hsp,finrank_top,Fintype.card_coe] at hfr
 rw[hfr]
 simp only[idx,Finset.card_product,Finset.card_range,card_triSupportFinset]
 ring
theorem finite_singleSeedSlice(F:Type)[Field F](i:Fin 2)(B L D w t u:ℕ):
  Module.Finite F (SingleSeedSlice F i B L D w t u):=
 (singleSeedSlice_finite_and_finrank F i B L D w t u).1
def SimplePoleKer(F:Type)[Field F](i:Fin 2)(B L D w t u g:ℕ)(a b c':F):
  Submodule F (SingleSeedSlice F i B L D w t u) where
 carrier:={P | ∀r≤g,
  (MvPolynomial.C (Polynomial.X^L):JetPolys2 (SeedFrac F)) ∣
   forward2Gen Polynomial.X (Polynomial.C (residue i a b c')) (sourceHasse2Gen i r P.1)}
 zero_mem':=fun r _=>by simp
 add_mem':=fun {P Q} hP hQ r hr=>by
  change _∣forward2Gen _ _ (sourceHasse2Gen i r (P.1+Q.1))
  rw[map_add,map_add]
  exact dvd_add (hP r hr) (hQ r hr)
 smul_mem':=fun s {P} hP r hr=>by
  change _∣forward2Gen _ _ (sourceHasse2Gen i r (s•P.1))
  rw[map_smul,map_smul,Algebra.smul_def]
  exact dvd_mul_of_dvd_right (hP r hr) _
def translateYNegCoeff(V:LocalJet F)(e:Fin 3 →₀ ℕ)(a:ℕ):Polynomial F:=
 ∑d∈V.support,
  if d 1=e 1∧d 2=e 2∧e 0≤d 0 then
   Polynomial.C (((V.coeff d).coeff a)*(-1:F)^(d 0-e 0)*((d 0).choose (e 0):F)) *
    Polynomial.X^(d 0-e 0)
  else 0
lemma translateYNegCoeff_eval_zero(V:LocalJet F)(e:Fin 3 →₀ ℕ)(a:ℕ):
  (translateYNegCoeff V e a).eval 0=(V.coeff e).coeff a:=by
 classical
 unfold translateYNegCoeff
 change (Polynomial.evalRingHom 0) (∑d∈V.support,_)=_
 rw[map_sum]
 by_cases he:e∈V.support
 · rw[Finset.sum_eq_single e]
   · simp
   · intro d _ hde
     split_ifs with h
     · have hpos:0<d 0-e 0:=by
        by_contra h0;apply hde;ext s;fin_cases s<;>simp_all<;>omega
       simp[zero_pow (Nat.ne_of_gt hpos)]
     · simp
   · intro h';exact(h' he).elim
 · rw[MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero]
   apply Finset.sum_eq_zero;intro d hd
   have hde:d≠e:=fun h=>he (h ▸ hd)
   split_ifs with h
   · have hpos:0<d 0-e 0:=by
      by_contra h0;apply hde;ext s;fin_cases s<;>simp_all<;>omega
     simp[zero_pow (Nat.ne_of_gt hpos)]
   · simp
lemma translateYNegCoeff_eval_identity{R:Type*} [CommRing R][Algebra F R]
  (V:LocalJet F)(S:Finset ((Fin 3 →₀ ℕ)×ℕ))
  (hS:∀d∈V.support, ∀a∈(V.coeff d).support, ∀m≤d 0,(jetMon3 m (d 1) (d 2),a)∈S)
  (u y z v:R)(base:Polynomial F →+* R)(hbase:∀s:F,base (Polynomial.C s)=algebraMap F R s):
  ∑ea∈S,
   Polynomial.aeval u (translateYNegCoeff V ea.1 ea.2) *
    base (Polynomial.monomial ea.2 1)*y^ea.1 0*z^ea.1 1*v^ea.1 2 =
   MvPolynomial.eval₂Hom base ![y-u,z,v] V:=by
 classical
 conv_rhs=>rw[V.as_sum,map_sum]
 have hRHS (d:Fin 3 →₀ ℕ) (hd:d∈V.support):
   MvPolynomial.eval₂Hom base ![y-u,z,v] (MvPolynomial.monomial d (V.coeff d)) =
    ∑a∈(V.coeff d).support, ∑m∈Finset.range (d 0+1),
     algebraMap F R (((V.coeff d).coeff a)*(-1:F)^(d 0-m)*((d 0).choose m:F)) *
      u^(d 0-m)*base (Polynomial.monomial a 1)*y^m*z^d 1*v^d 2:=by
  rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro j;simp),Fin.prod_univ_three]
  simp only[map_mul,map_pow,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',
   Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
   Matrix.tail_cons]
  conv_lhs=>rw[(V.coeff d).as_sum_support,map_sum]
  rw[Finset.sum_mul]
  apply Finset.sum_congr rfl;intro a _
  have hmon:Polynomial.monomial a ((V.coeff d).coeff a) =
    Polynomial.C ((V.coeff d).coeff a)*Polynomial.monomial a 1:=by
   rw[Polynomial.C_mul_monomial,mul_one]
  rw[hmon,map_mul,hbase,sub_eq_add_neg,add_pow]
  simp only[Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro m _
  rw[show(-u:R)=algebraMap F R (-1:F)*u from by simp]
  rw[mul_pow, ←map_pow (algebraMap F R),map_natCast]
  ring
 rw[Finset.sum_congr rfl hRHS]

 have hLHS:
   ∑ea∈S,
    Polynomial.aeval u (translateYNegCoeff V ea.1 ea.2) *
     base (Polynomial.monomial ea.2 1)*y^ea.1 0*z^ea.1 1*v^ea.1 2 =
   ∑d∈V.support, ∑ea∈S,
    if d 1=ea.1 1∧d 2=ea.1 2∧ea.1 0≤d 0 then
     algebraMap F R (((V.coeff d).coeff ea.2)*(-1:F)^(d 0-ea.1 0)*((d 0).choose (ea.1 0):F)) *
      u^(d 0-ea.1 0)*base (Polynomial.monomial ea.2 1)*y^ea.1 0*z^ea.1 1*v^ea.1 2
    else 0:=by
  simp_rw [translateYNegCoeff,map_sum,Finset.sum_mul]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro d _
  apply Finset.sum_congr rfl;intro ea _
  split_ifs<;>simp[Polynomial.aeval_C,Polynomial.aeval_X]
 rw[hLHS]
 apply Finset.sum_congr rfl;intro d hd

 let T:=((V.coeff d).support) ×ˢ (Finset.range (d 0+1))
 let emb:(ℕ×ℕ) ↪ ((Fin 3 →₀ ℕ)×ℕ):=
  ⟨fun am=>(jetMon3 am.2 (d 1) (d 2),am.1),by
   intro x1 x2 h
   have h1:=congrArg (fun p:(Fin 3 →₀ ℕ)×ℕ=>p.1 0) h
   have h2:=congrArg Prod.snd h
   simp only[jetMon3_zero] at h1
   exact Prod.ext h2 h1⟩
 have hsub:T.map emb⊆S:=by
  intro ea hea
  rw[Finset.mem_map] at hea
  obtain⟨⟨a,m⟩,ham,rfl⟩:=hea
  simp only[T,Finset.mem_product,Finset.mem_range] at ham
  exact hS d hd a ham.1 m (by omega)
 rw[←Finset.sum_subset hsub]
 · rw[Finset.sum_map,Finset.sum_product]
   apply Finset.sum_congr rfl;intro a _
   apply Finset.sum_congr rfl;intro m hm
   rw[Finset.mem_range] at hm
   simp only[emb,Function.Embedding.coeFn_mk,jetMon3_zero,jetMon3_one,jetMon3_two]
   rw[if_pos ⟨trivial,trivial,by omega⟩]
 · intro ea _ hnot
   split_ifs with h
   · by_cases ha:ea.2∈(V.coeff d).support
     · exfalso;apply hnot
       rw[Finset.mem_map]
       refine⟨(ea.2,ea.1 0),by simp[T,ha];omega, ?_⟩
       apply Prod.ext
       · ext s;fin_cases s<;>simp[emb,jetMon3]<;>omega
       · rfl
     · rw[Polynomial.notMem_support_iff.mp ha];simp
   · rfl
lemma forward2Gen_zero_map_localJet(V:LocalJet F):
  forward2Gen Polynomial.X (0:Polynomial (SeedFrac F))
    (MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R:=F))) V) =
   MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap F (SeedFrac F))))
    ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,
     MvPolynomial.X 0+MvPolynomial.C Polynomial.X*MvPolynomial.X 1,
     MvPolynomial.X 1+MvPolynomial.C Polynomial.X*MvPolynomial.X 2] V:=by
 have hcomp:(forward2Gen Polynomial.X (0:Polynomial (SeedFrac F))).toRingHom.comp
   (MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R:=F)))) =
   MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap F (SeedFrac F))))
    ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,
     MvPolynomial.X 0+MvPolynomial.C Polynomial.X*MvPolynomial.X 1,
     MvPolynomial.X 1+MvPolynomial.C Polynomial.X*MvPolynomial.X 2]:=by
  apply MvPolynomial.ringHom_ext
  · intro q
    simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
     MvPolynomial.map_C,Polynomial.coe_mapRingHom,MvPolynomial.eval₂Hom_C]
    change MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F)))) _
     (MvPolynomial.C (q.map MvPolynomial.C))=_
    rw[MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_map]
    congr 1
  · intro j
    fin_cases j
    · simp[forward2Gen]
    · simp[forward2Gen];ring
    · have hz:hasse2 (0:Polynomial (SeedFrac F))=0:=by simpa using hasse2_C (0:SeedFrac F)
      simp[forward2Gen,hasse2_X,hz];exact add_comm _ _
 exact RingHom.congr_fun hcomp V
end SimplePoleKerSec
end
end Koala7000.Plucker
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.Plucker
noncomputable section
open Polynomial MvPolynomial Finset
open Koala7000.TriNodeRank (TriSupport triCount LocalJet localShear localTrunc coeff_localTrunc)
open Koala6971.Order2 (TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul)
open K1_14_1 (otherBlock)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open scoped Polynomial BigOperators
section SimplePoleKerSec
variable{F:Type} [Field F]
theorem mobius_centered_mem_ker(i:Fin 2)(B L D g:ℕ)(a b c':F)(hb:b≠0)
  {ι:Type*} [Fintype ι](V:ι→ LocalJet F)
  (hVD:∀m, ∀e∈(V m).support,e 0≤D)
  (hVker:∀m, ∀r≤g,localTrunc F L (localShear F (hasseY r (V m)))=0)
  (q:ι→ Polynomial F)

  (polyEntry:(Fin 3 →₀ ℕ)→ℕ→ Polynomial F)
  (hdeg:∀e a,(polyEntry e a).natDegree≤B)
  (Q:TrueSource2 F)
  (hQ_coeff:∀e aX,((Q.coeff e).coeff aX)=embedUnivarSeed i (mobiusHomog B a b c' (polyEntry e aX)))
  (hQ_eval:∀(R:Type)[CommRing R][Algebra F R](u:R)(y z v:R)(base:Polynomial F →+* R),
   (∀s:F,base (Polynomial.C s)=algebraMap F R s) →
   (∑e∈Q.support, ∑k∈(Q.coeff e).support,
    Polynomial.aeval u (polyEntry e k)*base (Polynomial.monomial k 1)*y^e 0*z^e 1*v^e 2) =
   ∑m:ι,Polynomial.aeval u (q m)*MvPolynomial.eval₂Hom base ![y-u,z,v] (V m)):
  ∀r≤g,
   (MvPolynomial.C (Polynomial.X^L):JetPolys2 (SeedFrac F)) ∣
    forward2Gen Polynomial.X (Polynomial.C (residue i a b c')) (sourceHasse2Gen i r Q):=by
 classical

 let SF:=SeedFrac F
 letI:Field SF:=inferInstanceAs (Field (SeedFrac F))
 let JR:=JetPolys2 SF
 letI:CommRing JR:=inferInstanceAs (CommRing (JetPolys2 (SeedFrac F)))
 let inc:F →+* SF:=algebraMap F SF
 let zi:SF:=algebraMap (Seed F) SF (MvPolynomial.X i)
 let u0:SF:=inc b+inc c'*zi
 have hu0:u0≠0:=by
  have hpoly:(MvPolynomial.C b+MvPolynomial.C c'*MvPolynomial.X i:Seed F)≠0:=by
   intro h
   have hv:=congrArg (MvPolynomial.eval (fun _:Fin 2=>(0:F))) h
   simp at hv;exact hb hv
  intro hz
  apply hpoly
  apply IsFractionRing.injective (Seed F) SF
  rw[map_zero];convert hz using 1
  simp only[u0,inc,zi,map_add,map_mul,IsScalarTower.algebraMap_apply F (Seed F) SF,
   MvPolynomial.algebraMap_eq]

 let ratio:SF:= -(inc c')*u0⁻¹
 let invPoly:Polynomial SF:=
  ∑k∈Finset.range (g+1),Polynomial.C (u0⁻¹*ratio^k)*Polynomial.X^k
 have hinv_mod:
   (Polynomial.C u0+Polynomial.C (inc c')*Polynomial.X)*invPoly =
    1-Polynomial.C (ratio^(g+1))*Polynomial.X^(g+1):=by
  have h1:Polynomial.C u0+Polynomial.C (inc c')*Polynomial.X =
    Polynomial.C u0*(1-Polynomial.C ratio*Polynomial.X):=by
   have hmul_u0:Polynomial.C u0*Polynomial.C ratio= -Polynomial.C (inc c'):=by
    rw[←map_mul,show u0*ratio= -(inc c') from by
     dsimp only[ratio];rw[mul_left_comm,mul_inv_cancel₀ hu0,mul_one]]
    rw[map_neg]
   calc Polynomial.C u0+Polynomial.C (inc c')*Polynomial.X
     = Polynomial.C u0-(-Polynomial.C (inc c'))*Polynomial.X:=by ring
    _=Polynomial.C u0-(Polynomial.C u0*Polynomial.C ratio)*Polynomial.X:=by rw[hmul_u0]
    _=Polynomial.C u0*(1-Polynomial.C ratio*Polynomial.X):=by ring
  have h2:invPoly=Polynomial.C u0⁻¹ * ∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k:=by
   unfold invPoly
   rw[Finset.mul_sum]
   apply Finset.sum_congr rfl;intro k _
   rw[map_mul,map_pow,mul_pow];ring
  rw[h1,h2]
  have hgeom:(1-Polynomial.C ratio*Polynomial.X) *
    (∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k) =
    1-(Polynomial.C ratio*Polynomial.X)^(g+1):=by
   calc (1-Polynomial.C ratio*Polynomial.X) * ∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k
     = (∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k) *
       (1-Polynomial.C ratio*Polynomial.X):=mul_comm _ _
    _=1-(Polynomial.C ratio*Polynomial.X)^(g+1):=geom_sum_mul_neg _ _
  calc Polynomial.C u0*(1-Polynomial.C ratio*Polynomial.X) *
      (Polynomial.C u0⁻¹ * ∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k)
    = (Polynomial.C u0*Polynomial.C u0⁻¹) *
      ((1-Polynomial.C ratio*Polynomial.X) * ∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k):=by ring
   _=1*(1-(Polynomial.C ratio*Polynomial.X)^(g+1)):=by
     rw[←map_mul,mul_inv_cancel₀ hu0,map_one,hgeom]
   _=1-Polynomial.C (ratio^(g+1))*Polynomial.X^(g+1):=by
     rw[one_mul,mul_pow, ←map_pow]

 let c0:SF:=residue i a b c'
 have hc0_eq:c0=inc a*zi*u0⁻¹:=by
  unfold c0 residue
  simp only[inc,zi,u0,div_eq_mul_inv]
  rfl
 let cEps:Polynomial SF:=
  (Polynomial.C (inc a*zi)+Polynomial.C (inc a)*Polynomial.X)*invPoly
 have hcEps0:cEps.coeff 0=c0:=by
  simp only[cEps,invPoly,Polynomial.coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton,
   Polynomial.coeff_add,Polynomial.coeff_C_zero,Polynomial.coeff_X_zero,
   mul_zero,add_zero,Polynomial.finsetSum_coeff]
  rw[Finset.sum_eq_single 0]
  · simp[hc0_eq,mul_assoc]
  · intro k _ hk;simp[Ne.symm hk]
  · intro h';exact(h' (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

 let Δ:Polynomial SF:=Polynomial.C c0-cEps
 have hX_dvd_Δ:Polynomial.X∣Δ:=by
  rw[Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.coeff_C_zero,hcEps0,sub_self]

 let sfToJR:SF →+* JR:=(MvPolynomial.C (R:=Polynomial SF)).comp Polynomial.C
 let liftJR:Polynomial SF →+* Polynomial JR:=Polynomial.mapRingHom sfToJR

 let Y0:JR:=MvPolynomial.C Polynomial.X*MvPolynomial.X 0+MvPolynomial.C (Polynomial.C c0)
 let Y1:JR:=MvPolynomial.C Polynomial.X*MvPolynomial.X 1+MvPolynomial.X 0
 let Y2:JR:=MvPolynomial.C Polynomial.X*MvPolynomial.X 2+MvPolynomial.X 1

 let seedShift:Seed F →+* Polynomial SF:=
  MvPolynomial.eval₂Hom (Polynomial.C.comp inc)
   (fun j=>if j=i then Polynomial.C zi+Polynomial.X else Polynomial.C (algebraMap (Seed F) SF (MvPolynomial.X j)))
 have hseedShift_coeff (s:Seed F) (r:ℕ):
   (seedShift s).coeff r=algebraMap (Seed F) SF (K1_14_1_3.seedCoeff (R:=F) i r s):=by

  have hcomp:seedShift=(Polynomial.mapRingHom (algebraMap (Seed F) SF)).comp (K1_14_1_3.translation i).toRingHom:=by
   apply MvPolynomial.ringHom_ext
   · intro c
     simp[seedShift,K1_14_1_3.translation,inc,IsScalarTower.algebraMap_apply F (Seed F) SF,
      MvPolynomial.algebraMap_eq]
   · intro j
     simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      seedShift,K1_14_1_3.translation,MvPolynomial.eval₂Hom_X',MvPolynomial.aeval_X,
      Polynomial.coe_mapRingHom]
     split_ifs with hji
     · subst hji;simp[zi]
     · simp
  rw[hcomp,RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.coeff_map]
  rfl

 let FQ:Polynomial JR:=
  ∑e∈Q.support, ∑k∈(Q.coeff e).support,
   liftJR (seedShift ((Q.coeff e).coeff k)) *
    Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1:SF))*Y0^e 0*Y1^e 1*Y2^e 2)

 have hFQ_coeff (r:ℕ):
   FQ.coeff r=forward2Gen Polynomial.X (Polynomial.C c0) (sourceHasse2Gen i r Q):=by
  rw[show FQ.coeff r= ∑e∈Q.support, ∑k∈(Q.coeff e).support,
    sfToJR ((seedShift ((Q.coeff e).coeff k)).coeff r) *
     (MvPolynomial.C (Polynomial.monomial k (1:SF))*Y0^e 0*Y1^e 1*Y2^e 2) from by
   simp only[FQ,Polynomial.finsetSum_coeff,liftJR,Polynomial.coe_mapRingHom]
   apply Finset.sum_congr rfl;intro e _
   apply Finset.sum_congr rfl;intro k _
   rw[Polynomial.coeff_mul_C,Polynomial.coeff_map]]

  conv_rhs=>
   rw[show sourceHasse2Gen i r Q= ∑e∈Q.support,MvPolynomial.monomial e
    (∑k∈(Q.coeff e).support,Polynomial.monomial k (K1_14_1_3.seedCoeff (R:=F) i r ((Q.coeff e).coeff k))) from rfl]
   rw[map_sum]
  apply Finset.sum_congr rfl;intro e _
  rw[forward_constant_monomial,Polynomial.map_sum,map_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro k _
  rw[hseedShift_coeff,Polynomial.map_monomial]
  change MvPolynomial.C (Polynomial.C ((algebraMap (Seed F) SF) ((K1_14_1_3.seedCoeff i r) ((Q.coeff e).coeff k)))) *
    (MvPolynomial.C (Polynomial.monomial k (1:SF))*Y0^e 0*Y1^e 1*Y2^e 2)=_
  rw[←mul_assoc, ←mul_assoc, ←mul_assoc, ←map_mul MvPolynomial.C,Polynomial.C_mul_monomial,mul_one]

 let linDen:Polynomial SF:=Polynomial.C u0+Polynomial.C (inc c')*Polynomial.X
 have hmod_entry (p:Polynomial F) (hp:p.natDegree≤B):
   Polynomial.X^(g+1) ∣
    seedShift (embedUnivarSeed i (mobiusHomog B a b c' p)) -
     linDen^B*Polynomial.aeval cEps (p.map (Polynomial.C.comp inc)):=by

  have hshift_eval (q:Polynomial F):
    seedShift (embedUnivarSeed i q)=Polynomial.aeval (Polynomial.C zi+Polynomial.X) (q.map (Polynomial.C.comp inc)):=by
   induction q using Polynomial.induction_on' with
   | add q1 q2 h1 h2=>
    rw[show embedUnivarSeed i (q1+q2)=embedUnivarSeed i q1+embedUnivarSeed i q2 from map_add _ _ _,
     map_add,Polynomial.map_add,map_add,h1,h2]
   | monomial k s=>
    simp[embedUnivarSeed,seedShift,Polynomial.aeval_monomial,Polynomial.map_monomial]
  rw[hshift_eval,mobiusHomog]
  have hlin_cEps:Polynomial.X^(g+1) ∣
    (Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))-linDen*cEps:=by
   have heq:(Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))-linDen*cEps =
     (Polynomial.C (inc a*zi)+Polynomial.C (inc a)*Polynomial.X) *
      (Polynomial.C (ratio^(g+1))*Polynomial.X^(g+1)):=by
    have hmul:linDen*cEps=(Polynomial.C (inc a*zi)+Polynomial.C (inc a)*Polynomial.X) *
      (linDen*invPoly):=by dsimp only[cEps];ring
    rw[hmul,hinv_mod]
    simp only[map_mul];ring
   rw[heq]
   exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hpow_dvd (k:ℕ):
    Polynomial.X^(g+1) ∣
     (Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))^k-(linDen*cEps)^k:=
   dvd_trans hlin_cEps (sub_dvd_pow_sub_pow _ _ k)

  have hidSF (x:Polynomial SF):algebraMap (Polynomial SF) (Polynomial SF) x=x:=rfl
  have hL:Polynomial.aeval (Polynomial.C zi+Polynomial.X) ((mobiusHomog B a b c' p).map (Polynomial.C.comp inc)) =
    ∑k∈Finset.range (B+1),
     Polynomial.C (inc (p.coeff k))*(Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))^k *
      linDen^(B-k):=by
   unfold mobiusHomog
   rw[Polynomial.map_sum,map_sum]
   apply Finset.sum_congr rfl;intro k _
   simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,
    Polynomial.map_X,map_mul,map_pow,map_add,Polynomial.aeval_C,Polynomial.aeval_X,
    RingHom.comp_apply,hidSF]
   have hlin_eq:Polynomial.C (inc b)+Polynomial.C (inc c')*(Polynomial.C zi+Polynomial.X)=linDen:=by
    simp only[linDen,u0,map_add,map_mul];ring
   rw[hlin_eq]
  have hR:linDen^B*Polynomial.aeval cEps (p.map (Polynomial.C.comp inc)) =
    ∑k∈Finset.range (B+1),
     Polynomial.C (inc (p.coeff k))*(linDen*cEps)^k*linDen^(B-k):=by
   conv_lhs=>rw[Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
   rw[Polynomial.map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro k hk
   rw[Finset.mem_range] at hk
   simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
    map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,RingHom.comp_apply,hidSF]
   have hBk:linDen^k*linDen^(B-k)=linDen^B:=by rw[←pow_add,Nat.add_sub_cancel' (by omega)]
   have hcEps_pow:cEps^k =
     (Polynomial.C (inc a*zi)+Polynomial.C (inc a)*Polynomial.X)^k*invPoly^k:=mul_pow _ _ k
   rw[←hBk,mul_pow linDen cEps,hcEps_pow];ring
  rw[←mobiusHomog,hL,hR, ←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _=> ?_
  have:Polynomial.C (inc (p.coeff k))*(Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))^k*linDen^(B-k) -
    Polynomial.C (inc (p.coeff k))*(linDen*cEps)^k*linDen^(B-k) =
    Polynomial.C (inc (p.coeff k))*linDen^(B-k) *
     ((Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))^k-(linDen*cEps)^k):=by ring
  rw[this]
  exact dvd_mul_of_dvd_right (hpow_dvd k) _

 let baseJR:Polynomial F →+* Polynomial JR:=
  Polynomial.C.comp (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
 let F_model:Polynomial JR:=
  liftJR (linDen^B) *
   ∑m:ι,Polynomial.aeval (liftJR cEps) ((q m).map (Polynomial.C.comp (sfToJR.comp inc))) *
    MvPolynomial.eval₂Hom baseJR ![Polynomial.C Y0-liftJR cEps,Polynomial.C Y1,Polynomial.C Y2] (V m)
 have hFQ_mod:Polynomial.X^(g+1)∣FQ-F_model:=by

  let algJR:Algebra F (Polynomial JR):=(Polynomial.C.comp (sfToJR.comp inc)).toAlgebra
  letI:Algebra F (Polynomial JR):=algJR
  have hidJR (x:Polynomial JR):algebraMap (Polynomial JR) (Polynomial JR) x=x:=rfl
  have hbaseF:∀s:F,baseJR (Polynomial.C s)=algebraMap F (Polynomial JR) s:=fun s=>by
   change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.C s))) =
    Polynomial.C (MvPolynomial.C (Polynomial.C (inc s)))
   rw[Polynomial.map_C]
  have heval:=hQ_eval (Polynomial JR) (liftJR cEps) (Polynomial.C Y0) (Polynomial.C Y1) (Polynomial.C Y2) baseJR hbaseF
  have hFmodel_eq:F_model =
    ∑e∈Q.support, ∑k∈(Q.coeff e).support,
     liftJR (linDen^B*Polynomial.aeval cEps ((polyEntry e k).map (Polynomial.C.comp inc))) *
      Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1:SF))*Y0^e 0*Y1^e 1*Y2^e 2):=by
   have hidSF (x:Polynomial SF):algebraMap (Polynomial SF) (Polynomial SF) x=x:=rfl
   have haeval_lift (p:Polynomial F):
     Polynomial.aeval (liftJR cEps) p=liftJR (Polynomial.aeval cEps (p.map (Polynomial.C.comp inc))):=by
    induction p using Polynomial.induction_on' with
    | add p1 p2 h1 h2=>simp[h1,h2]
    | monomial k s=>
     simp only[Polynomial.aeval_monomial,Polynomial.map_monomial,map_mul,map_pow,
      Polynomial.aeval_C,Polynomial.aeval_X,RingHom.comp_apply,hidSF]
     have:algebraMap F (Polynomial JR) s=liftJR (Polynomial.C (inc s)):=by
      change Polynomial.C (MvPolynomial.C (Polynomial.C (inc s)))=Polynomial.map sfToJR (Polynomial.C (inc s))
      rw[Polynomial.map_C];rfl
     rw[this]
   have haeval_q (m:ι):
     Polynomial.aeval (liftJR cEps) ((q m).map (Polynomial.C.comp (sfToJR.comp inc))) =
      Polynomial.aeval (liftJR cEps) (q m):=by
    induction q m using Polynomial.induction_on' with
    | add p1 p2 h1 h2=>rw[Polynomial.map_add,map_add,map_add,h1,h2]
    | monomial k s=>
     simp only[Polynomial.map_monomial,Polynomial.aeval_monomial,map_mul,map_pow,
      Polynomial.aeval_C,Polynomial.aeval_X,RingHom.comp_apply,hidJR]
     rfl
   dsimp only[F_model]
   simp_rw [haeval_q, ←heval,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro e _
   apply Finset.sum_congr rfl;intro k _
   rw[haeval_lift,map_mul]
   have hmonk:baseJR (Polynomial.monomial k (1:F)) =
     Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1:SF))):=by
    change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.monomial k (1:F))))=_
    rw[Polynomial.map_monomial,map_one]
   rw[hmonk]
   simp only[←map_pow Polynomial.C,map_mul Polynomial.C]
   ring
  rw[hFmodel_eq]
  dsimp only[FQ]
  rw[←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun e _=> ?_
  rw[←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _=> ?_
  rw[←sub_mul, ←map_sub,hQ_coeff e k]
  have hdvd1:=map_dvd liftJR (hmod_entry (polyEntry e k) (hdeg e k))
  have hXmap:liftJR (Polynomial.X^(g+1))=Polynomial.X^(g+1):=by
   simp[liftJR]
  rw[hXmap] at hdvd1
  exact dvd_mul_of_dvd_left hdvd1 _

 have hY0_sub:Polynomial.C Y0-liftJR cEps =
   Polynomial.C (MvPolynomial.C Polynomial.X*MvPolynomial.X 0)+liftJR Δ:=by
  have hC0:liftJR (Polynomial.C c0)=Polynomial.C (MvPolynomial.C (Polynomial.C c0)):=by
   change Polynomial.map sfToJR (Polynomial.C c0)=_
   rw[Polynomial.map_C];rfl
  have hΔ:liftJR Δ=Polynomial.C (MvPolynomial.C (Polynomial.C c0))-liftJR cEps:=by
   dsimp only[Δ];rw[map_sub,hC0]
  rw[hΔ];dsimp only[Y0];rw[map_add];ring
 have hFmodel_coeff (r:ℕ) (hr:r≤g):
   (MvPolynomial.C (Polynomial.X^L):JR)∣F_model.coeff r:=by

  have hdvd_mul (d0:JR) (A P:Polynomial JR) (hP:∀t≤g,d0∣P.coeff t):
    ∀t≤g,d0∣(A*P).coeff t:=by
   intro t ht
   rw[Polynomial.coeff_mul]
   refine Finset.dvd_sum fun x hx=> ?_
   rw[Finset.mem_antidiagonal] at hx
   exact dvd_mul_of_dvd_right (hP x.2 (by omega)) _
  dsimp only[F_model]
  refine hdvd_mul _ _ _ (fun t ht=> ?_) r hr
  rw[Polynomial.finsetSum_coeff]
  refine Finset.dvd_sum fun m _=> ?_
  refine hdvd_mul _ _ _ (fun s hs=> ?_) t ht

  let algJR:Algebra F (Polynomial JR):=(Polynomial.C.comp (sfToJR.comp inc)).toAlgebra
  letI:Algebra F (Polynomial JR):=algJR
  have hbaseF2:∀x:F,baseJR (Polynomial.C x)=algebraMap F (Polynomial JR) x:=fun x=>by
   change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.C x))) =
    Polynomial.C (MvPolynomial.C (Polynomial.C (inc x)))
   rw[Polynomial.map_C]
  rw[hY0_sub,eval₂_add_hasseY baseJR hbaseF2
   (Polynomial.C (MvPolynomial.C Polynomial.X*MvPolynomial.X 0)) (liftJR Δ)
   (Polynomial.C Y1) (Polynomial.C Y2) D (V m) (hVD m)]
  rw[Polynomial.finsetSum_coeff]
  refine Finset.dvd_sum fun j _=> ?_
  by_cases hj:j≤g
  · have hevalC:
      MvPolynomial.eval₂Hom baseJR
       ![Polynomial.C (MvPolynomial.C Polynomial.X*MvPolynomial.X 0),Polynomial.C Y1,Polynomial.C Y2]
       (hasseY j (V m)) =
      Polynomial.C (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
       ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,Y1,Y2] (hasseY j (V m))):=by
     have hcomp:MvPolynomial.eval₂Hom baseJR
       ![Polynomial.C (MvPolynomial.C Polynomial.X*MvPolynomial.X 0),Polynomial.C Y1,Polynomial.C Y2] =
       Polynomial.C.comp (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
        ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,Y1,Y2]):=by
      apply MvPolynomial.ringHom_ext
      · intro p
        rw[MvPolynomial.eval₂Hom_C]
        change Polynomial.C _=Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p))
        rw[MvPolynomial.eval₂Hom_C]
      · intro k
        fin_cases k
        · rw[MvPolynomial.eval₂Hom_X']
          change Polynomial.C _=Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0))
          rw[MvPolynomial.eval₂Hom_X'];rfl
        · rw[MvPolynomial.eval₂Hom_X']
          change Polynomial.C _=Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1))
          rw[MvPolynomial.eval₂Hom_X'];rfl
        · rw[MvPolynomial.eval₂Hom_X']
          change Polynomial.C _=Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2))
          rw[MvPolynomial.eval₂Hom_X'];rfl
     exact RingHom.congr_fun hcomp (hasseY j (V m))
    have hY1:Y1=MvPolynomial.X 0+MvPolynomial.C Polynomial.X*MvPolynomial.X 1:=add_comm _ _
    have hY2:Y2=MvPolynomial.X 1+MvPolynomial.C Polynomial.X*MvPolynomial.X 2:=add_comm _ _
    rw[hevalC,hY1,hY2,Polynomial.coeff_mul_C]
    exact dvd_mul_of_dvd_right (fwdX_C_dvd_of_localTrunc_zero inc L (hasseY j (V m)) (hVker m j hj)) _
  ·
   have hdvd_X:Polynomial.X^(g+1)∣(liftJR Δ)^j:=by
    have h1:Polynomial.X∣liftJR Δ:=by
     have:=map_dvd liftJR hX_dvd_Δ
     simpa[liftJR] using this
    exact dvd_trans (pow_dvd_pow Polynomial.X (by omega:g+1≤j)) (pow_dvd_pow_of_dvd h1 j)
   obtain⟨U,hU⟩:=dvd_mul_of_dvd_left hdvd_X
    (MvPolynomial.eval₂Hom baseJR
     ![Polynomial.C (MvPolynomial.C Polynomial.X*MvPolynomial.X 0),Polynomial.C Y1,Polynomial.C Y2]
     (hasseY j (V m)))
   rw[hU,Polynomial.coeff_X_pow_mul',if_neg (by omega)]
   exact dvd_zero _

 intro r hr
 rw[←hFQ_coeff r]
 have hdiff0:(FQ-F_model).coeff r=0:=by
  obtain⟨U,hU⟩:=hFQ_mod
  rw[hU,Polynomial.coeff_X_pow_mul',if_neg (by omega)]
 have heq:FQ.coeff r=F_model.coeff r:=sub_eq_zero.mp (by rwa[←Polynomial.coeff_sub])
 rw[heq]
 exact hFmodel_coeff r hr
end SimplePoleKerSec
end
end Koala7000.Plucker
end
end
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
