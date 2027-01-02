-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart144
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
namespace mi0
noncomputable section
open P0 (K p)
open a6C (L a7X)
open dZW Polynomial
open scoped Polynomial
open l2A (l28)
set_option maxHeartbeats 800000 in
theorem mi6{h:ℕ}(D:dZ0 h):Nonempty (dZR D):=by
 choose d N hN using l28 D
 exact⟨⟨d,N,fun i=>(hN i).1,fun i=>(hN i).2.1,fun i=>(hN i).2.2.1,
  fun i=>(hN i).2.2.2.1,fun i=>(hN i).2.2.2.2⟩⟩
end
end mi0
end
section
set_option maxSynthPendingDepth 16
namespace mi0
noncomputable section
section
open K1 (I K node)
open a6C (L Shape Jet a7X gbv lGd)
open dZW l2F Polynomial
open l2B (l7B l3M l3P l7I l3O)
open scoped Polynomial BigOperators
open l2F (l4I l76 l77)
private theorem mjh{h A:ℕ}{D:dZ0 h}
  (hnode:∀i k,(D.block i).eval (d0b k)≠0)
  {s:Shape}{W:ℕ}{Q:(Polynomial L)}
  (hdeg:Q.natDegree≤W+(s.B+s.J)*(2*h))
  (hpole:kfk D^(s.B+s.J)∣Q)
  (akt:Finset I)(hcard:A≤akt.card)
  (hcontact:∀k∈akt,(Polynomial.X-C (d0b k))^s.m∣Q)
  (hW:W<s.m*A):Q=0:=by
 by_contra hne
 obtain⟨T,hT⟩:=hpole
 have hTne:T≠0:=by intro he;simp[hT,he] at hne
 have hmonic:(kfk D).Monic:=(D.monic 0).mul (D.monic 1)
 have hDdeg:(kfk D).natDegree=2*h:=by
  rw[kfk,natDegree_mul (D.monic 0).ne_zero (D.monic 1).ne_zero,D.degree,D.degree]
  omega
 have hTdeg:T.natDegree≤W:=by
  rw[hT,natDegree_mul (pow_ne_zero _ hmonic.ne_zero) hTne,natDegree_pow,hDdeg] at hdeg
  omega
 have hroot (k:I):IsCoprime (Polynomial.X-C (d0b k)) (kfk D):=by
  refine(irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
  rw[dvd_iff_isRoot]
  simpa[IsRoot,kfk] using mul_ne_zero (hnode 0 k) (hnode 1 k)
 have hcontacts (k:I) (hk:k∈akt):(Polynomial.X-C (d0b k))^s.m∣T:=
  ((hroot k).pow.dvd_of_dvd_mul_left (hT ▸ hcontact k hk))
 have hinj:Function.Injective d0b:=(algebraMap K L).injective.comp node.injective
 have hh:=kW4.kXm akt d0b hinj s.m T hcontacts
  (hTdeg.trans_lt (hW.trans_le (Nat.mul_le_mul_left _ hcard)))
 exact hTne hh
theorem mi5{h A:ℕ}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  (hnode:∀i k,(D.block i).eval (d0b k)≠0)
  (z:K)(S:(Polynomial K))(hres:kbG D z S)
  (hdeg:(a7X S).natDegree≤131071+h)
  (akt:Finset I)(hcard:A≤akt.card)
  (hhits:∀k∈akt,(a7X S).eval (d0b k)=word k)
  (s:Shape)(W:ℕ)(hW:W<s.m*A)(P:Jet)
  (hP:P∈l4p Crt word s W):gbv P z S=0:=by
 apply l7B z S _ hP
 intro Q hQ
 obtain⟨⟨ha,hc⟩,hp⟩:=hQ
 exact mjh hnode (l3P ha _ _ hdeg)
  (l7I Crt hres hp) akt hcard
  (fun k hk=>l3O hc _ _ k (hhits k hk)) hW
theorem mi3{h:ℕ}(hhi:h≤131071)(s:Shape)(W:ℕ)
  (hw:l6z h s W):
  l6y h s W+l6e h s≤Module.finrank L (aB9 h s W):=by
 rw[l4I]
 have hsum:lGd s (l76 h s W) =
   lGd s (fun q j=>W+1+j-q*(131071-h)) +
    2*h*lGd s (fun q _=>s.B+s.J-q):=by
  unfold lGd
  simp only[Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro j hj
  exact l77 hhi hw (by simpa using hq) (by simpa using hj)
 simp only[hsum,l6y,l6e,Nat.mul_add,Nat.mul_assoc,Nat.le_refl]
end
section
open K1 (I)
section
open a6C (L Shape Jet)
open dZW Polynomial
open l2E (Bounded l4K l6l l6j l6q l6x l7L l7M)
open scoped Polynomial BigOperators
open l2E (l3e l3c l3h l3f l3d dT8 l3i l3g l34 l24)
open l2E (l6r l7G l7H lDU l37)
private theorem mi9{h}(hpos:0<h)(hh:h≤131070){D:dZ0 h}(Crt:dZR D)
  {s W P}(hp:P∈aB9 h s W):
  Bounded (131071-h) (131071-h-1) (W+(s.B+s.J)*(2*h)) (forward Crt P):=by
 let u:=131071-h
 let v:=u-1
 have huv:v+1=u:=by dsimp[u,v];omega
 have hd:131071+h=2*h+u:=by dsimp[u];omega
 have hy:Bounded u v (2*h+u) (l6q D Crt):=
  l3c (l3f (l3d (l6l D).le) (dT8 u v))
   (l3d ((l34 D Crt).trans (by omega)))
 have hv:Bounded u v (2*h+v) (l6x D Crt):=by
  have hh':(l6k D).derivative.natDegree≤2*h-1:=
   (natDegree_derivative_le _).trans (by rw[l6l])
  refine l3c (l3c
   (l3f (l3d (l6l D).le) (l3i u v)) ?_) ?_
  · exact l3e (l3f (l3d hh') (dT8 u v)) (by omega)
  · exact l3d (((natDegree_derivative_le _).trans
     (Nat.sub_le_sub_right (l34 D Crt) 1)).trans (by omega))
 change Bounded u v _ (forward Crt P)
 rw[l4K,P.as_sum_support_C_mul_X_pow,map_sum]
 apply l3h
 intro j hj
 rw[map_mul,map_pow,(P.coeff j).as_sum_support_C_mul_X_pow]
 simp only[l7L,l7M]
 simp only[map_sum,map_mul,map_pow,Finset.sum_mul]
 simp only[coe_eval₂RingHom,eval₂_C,eval₂_X,RingHom.comp_apply]
 apply l3h
 intro i hi
 have hdeg:=l24 hp (mem_support_iff.mp hi)
 have hw:((P.coeff j).coeff i).natDegree+(2*h+u)*i+(2*h+v)*j ≤
   W+(s.B+s.J)*(2*h):=by
  have hjmul:j*(2*h+u)=(2*h+v)*j+j:=by
   rw[show 2*h+u=(2*h+v)+1 by omega,Nat.mul_add,Nat.mul_one,Nat.mul_comm j (2*h+v)]
  rw[hd,Nat.add_mul,hjmul,Nat.mul_comm i (2*h+u)] at hdeg
  omega
 apply l3e (l3f (l3f ?_ (l3g hy i)) (l3g hv j)) hw
 exact l3d natDegree_map_le
theorem mjd{h}(hpos:0<h)(hh:h≤131070){D:dZ0 h}(Crt:dZR D)
  (word:I→ L) {s W P}(hP:P∈l4p Crt word s W)(j i:ℕ)
  (hw:W<(131071-h)*i+(131071-h-1)*j):l6r Crt j i P=0:=by
 have hsub:l4p Crt word s W≤LinearMap.ker (l6r Crt j i):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨A,hA,rfl⟩
  apply LinearMap.mem_ker.mpr
  rcases hA.2 with ⟨Q,hQ⟩
  have hz:=l6j s W (mi9 hpos hh Crt hA.1.1) hQ j i hw
  change ((lDU Crt (l3t A)).coeff j).coeff i=0
  rw[l7G,hQ]
  simp only[map_mul,l37,coe_mapRingHom,Polynomial.map_C,l5f,
   RingHom.comp_apply,coeff_C_mul,coeff_map,hz,map_zero,mul_zero]
 exact LinearMap.mem_ker.mp (hsub hP)
theorem mja{h:ℕ}(hl:0<h)(hh:h≤131070)
  {D:dZ0 h}(Crt:dZR D)(word:I→ L)(s:Shape)(W:ℕ)
  (P:Jet)(hP:P∈l4p Crt word s W)(hn:P≠0):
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
 have hz:=mjd hl hh Crt word hP j i (by omega)
 obtain⟨hj,hi,hn'⟩:=l7H Crt hn
 change ((lDU Crt P).coeff j).coeff i=0 at hz
 have hj':(lDU Crt P).natDegree=j:=hj
 have hi':(lDU Crt P).leadingCoeff.natDegree=i:=hi
 rw[←hj',coeff_natDegree, ←hi',coeff_natDegree] at hz
 exact(leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn')) hz
end
section
open a6C (L FX Shape Jet lGd triangle lF7)
open dZW kbD Polynomial
open scoped Polynomial BigOperators
open l2G (Low l5y generators fC8 l5z)
open kbD (l4r l4s l3v)
theorem dXE(h:ℕ)(word:I→ L)(s:Shape)(W:ℕ):
  Module.finrank L (aB9 h s W) ≤
   l56 s+Module.finrank L (l3R h word s W):=by
 classical
 by_cases hzero:Module.finrank L (aB9 h s W)=0
 · simp[hzero]
 have:Module.Finite L (aB9 h s W):=
  Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hzero)
 have:Module.Finite L (l5y s):=
  Module.Finite.span_of_finite L (Set.finite_range (generators s))
 let f:aB9 h s W →ₗ[L] (I→l5y s):=
  LinearMap.pi (l2G.fC8 h word s W)
 let g:LinearMap.ker f →ₗ[L] l3R h word s W:=
  LinearMap.codRestrict (l3R h word s W)
   ((aB9 h s W).subtype.comp (LinearMap.ker f).subtype) (by
    intro P
    refine⟨P.val.property, ?_⟩
    intro i a b j e hab
    have hz:=LinearMap.mem_ker.mp P.property
    exact congrArg (fun z:I→l5y s=>(z i).val (Low.mk j b a e hab)) hz)
 have hg:Function.Injective g:=by
  intro P Q hPQ
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun R:l3R h word s W=>R.val) hPQ
 have hle:l3R h word s W≤aB9 h s W:=inf_le_left
 have:Module.Finite L (l3R h word s W):=
  Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
 have hker:=LinearMap.finrank_le_finrank_of_injective hg
 have hnull:=f.finrank_range_add_finrank_ker
 have htarget:Module.finrank L (I→l5y s)≤l56 s:=by
  rw[Module.finrank_pi_fintype]
  calc
   (∑_:I,Module.finrank L (l5y s)) ≤
     ∑_:I,(lGd s (fun q k=>s.m+min q s.J-(q+2*k)))*triangle s.U:=
    Finset.sum_le_sum (fun _ _=>l5z s)
   _=l56 s:=by
    rw[Finset.sum_const,Finset.card_univ,ProximityPrize.Benchmark.IRSProfile.card_index,
     smul_eq_mul,l56]
    ac_rfl
 have hrange:=(LinearMap.range f).finrank_le.trans htarget
 omega
theorem mi7{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  {s:Shape}{W:ℕ}{P:Jet}(hP:P∈l4p Crt word s W)(i:Fin 2)(r:ℕ):
  lF7 i r P∈l4p Crt word s (W+2*h*r):=by
 let target:=l4p Crt word s (W+2*h*r)
 have hsub:l4p Crt word s W≤target.comap (l4r i r):=
  Submodule.span_le.mpr (by
   rintro _ ⟨Q,hQ,rfl⟩
   change l4r i r (l3t Q)∈target
   have hmem:asp D i r Q∈complete Crt word s (W+2*h*r):=
    ⟨⟨l23 D hQ.1.1 i r,l2C.proof h D word s Q hQ.1.2 i r⟩,
     l2D.proof h D Crt s Q hQ.2 i r⟩
   have he:l3t (asp D i r Q)∈target:=
    Submodule.subset_span ⟨asp D i r Q,hmem,rfl⟩
   rw[l3v] at he
   have hn:algebraMap (Polynomial L) FX (D.block i^(2*r))≠0:=by
    rw[←map_zero (algebraMap (Polynomial L) FX)]
    exact(IsFractionRing.injective (Polynomial L) FX).ne (pow_ne_zero (2*r) (D.monic i).ne_zero)
   exact(target.smul_mem_iff hn).mp he)
 rw[←l4s]
 exact hsub hP
end
end
end
end mi0
section
namespace mi1
noncomputable section
open a6C dZW kbE kbF Polynomial
open scoped BigOperators Polynomial
open kbF (kdz kdx)
theorem mje{h:ℕ}(hh:0<h)(hp:h<K1.p)
  (D:dZ0 h)(Crt:dZR D):Nonempty (l2R D Crt):=by
 let B:∀i,kbA D Crt i:=kb6 hh D Crt
 let den:=(B 0).den*(B 1).den
 let num:=C (B 1).den*(B 0).num+C (B 0).den*(B 1).num
 have hden:kgo den≠0:=by
  dsimp only[den]
  rw[map_mul]
  exact mul_ne_zero (B 0).kgl (B 1).kgl
 have hmonic:(l5R D).Monic:=
  (keR hh D 0).monic.mul (keR hh D 1).monic
 refine⟨⟨l5R D,num,den,hmonic, ?_,hden, ?_,kdz hden, ?_⟩⟩
 · rw[l5R,Polynomial.map_mul,keS,keS,kfk]
 · dsimp only[num,den]
   rw[l5r _ _ _ _ _ (B 0).kgl (B 1).kgl,
    (B 0).kgm,(B 1).kgm,l3Y,Fin.sum_univ_two]
 · apply l7q hh hp D _
   intro i α hr hb
   dsimp only[num,den]
   rw[l5r _ _ _ _ _ (kdz (B 0).kgl) (kdz (B 1).kgl)]
   simpa only[Fin.sum_univ_two] using kdx B i α hr hb
end
end mi1
end
end
end
section
namespace mi2
open a6C (Shape slots triangle)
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
theorem mjf(f:ℕ→Row)(a n:ℕ)(slope:Bool):
  (if slope then (scan f a n).slope else (scan f a n).base) =
   ∑i∈range n,if slope then (f (a+i)).slope else (f (a+i)).base:=by
 cases slope<;>induction n with
 | zero=>simp[scan]
 | succ n ih=>simp_all only[scan,Row.add,Bool.false_eq_true,ite_false,ite_true,
   sum_range_succ]
end mi2
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 600000
namespace miZ
noncomputable section
open a6C dHs lNQ
open lES (lE3)
theorem mjc{P Q:Jet}(h:lE3 P Q)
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
  exact h.lFT D hp.irreducible
   (Ideal.mem_span_singleton.mp (e ▸ hP:P∈J))
   (Ideal.mem_span_singleton.mp (e ▸ hQ:Q∈J))
 calc
  2=1+1:=by decide
  _≤J.height+1:=add_le_add hJ₁ le_rfl
  _≤I.height:=Ideal.height_add_one_le_of_lt_of_isPrime hJI
end
end miZ
end
end Merged_PortHighBase
end Merged_PortHighBase
end
section Merged_FrontBranch3
section Merged_PortLow4
set_option autoImplicit true
section
namespace kbI
noncomputable section
open Polynomial K1 dZV ieG ProximityPrize.Benchmark
open scoped BigOperators
set_option maxRecDepth 12000
def line(Q:Row 3)(T U:(Polynomial lEy)):Polynomial (Polynomial lEy):=
 MvPolynomial.eval₂ Polynomial.C
  (fun i=>Polynomial.C (jet T i)+Polynomial.C (jet U i)*Polynomial.X) Q
theorem hOl(Q:Row 3)(T U:(Polynomial lEy))(c:lEy):
  (line Q T U).eval (Polynomial.C c)=j4k Q (T+c•U):=by
 change (evalRingHom (Polynomial.C c))
  (MvPolynomial.eval₂ Polynomial.C
   (fun i=>Polynomial.C (jet T i)+Polynomial.C (jet U i)*Polynomial.X) Q)=_
 rw[MvPolynomial.hom_eval₂]
 have hC:(evalRingHom (C c)).comp C=RingHom.id (Polynomial lEy):=RingHom.ext fun p=>by simp
 rw[hC]
 change MvPolynomial.eval _ Q=MvPolynomial.eval (jet (T+c•U)) Q
 have heq:(fun i:Fin 3=>(evalRingHom (C c))
   (Polynomial.C (jet T i)+Polynomial.C (jet U i)*Polynomial.X)) =
   jet (T+c•U):=by
  funext i
  simp only[coe_evalRingHom,eval_mul,eval_C,eval_X,jet,map_add]
  rw[(hasseDeriv i.val).map_smul,Algebra.smul_def,algebraMap_eq,mul_comm]
 rw[heq]
private theorem mjg(F:Polynomial (Polynomial lEy))(i j:ℕ):
  ((Bivariate.swap F).coeff i).coeff j=(F.coeff j).coeff i:=by
 induction F using Polynomial.induction_on' with
 | add P Q hp hq=>simp[hp,hq]
 | monomial n P=>
  induction P using Polynomial.induction_on' with
  | add P Q hp hq=>simp only[map_add,Polynomial.coeff_add,hp,hq]
  | monomial m c=>
   rw[Bivariate.swap_monomial_monomial]
   by_cases hi:m=i<;>by_cases hj:n=j<;>simp[Polynomial.coeff_monomial,hi,hj]
theorem kcp(F:Polynomial (Polynomial lEy))(x:lEy)(r:ℕ)
  (h:∀c:lEy,(Polynomial.X-C x)^r∣F.eval (C c))(j:ℕ):
  (Polynomial.X-C x)^r∣F.coeff j:=by
 let f:(Polynomial lEy) →+* (Polynomial lEy):=(taylorAlgHom x).toRingHom
 let A:=F.map f
 have heval (c:lEy):A.eval (C c)=taylor x (F.eval (C c)):=by
  change (F.map f).eval (C c)=f (F.eval (C c))
  have hC:f (C c)=C c:=taylor_C _ _
  rw[←hC,eval_map,eval₂_at_apply]
  rw[hC]
 have hzero (i:ℕ) (hi:i<r):(Bivariate.swap A).coeff i=0:=by
  apply eq_zero_of_infinite_isRoot
  have hz (c:lEy):((Bivariate.swap A).coeff i).eval c=0:=by
   have hs:(Bivariate.swap A).map (evalRingHom c)=A.eval (C c):=by
    simpa[Polynomial.aeval_def] using (Bivariate.aveal_eq_map_swap c A).symm
   change evalRingHom c ((Bivariate.swap A).coeff i)=0
   rw[←Polynomial.coeff_map,hs,heval]
   exact X_pow_dvd_iff.mp ((X_pow_dvd_taylor_iff_X_sub_C_pow_dvd _ _ _).mpr (h c)) i hi
  simpa[IsRoot,hz] using (Set.infinite_univ:(Set.univ:Set lEy).Infinite)
 apply(X_pow_dvd_taylor_iff_X_sub_C_pow_dvd _ _ _).mp
 apply X_pow_dvd_iff.mpr
 intro i hi
 change (f (F.coeff j)).coeff i=0
 rw[←Polynomial.coeff_map, ←mjg,hzero i hi,Polynomial.coeff_zero]
private theorem mi8(L:(Polynomial lEy))(x:lEy)(hx:L.eval x≠0)
  (v:Fin 3→lEy):
  ∃V:(Polynomial lEy),V.natDegree≤2∧ ∀i:Fin 3,(jet (L*V) i).eval x=v i:=by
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
private theorem mi4(P:MvPolynomial (Fin 3) lEy)(v:Fin 3→lEy)(j:ℕ):
  (MvPolynomial.eval₂ Polynomial.C (fun i=>Polynomial.C (v i)*Polynomial.X) P).coeff j =
   MvPolynomial.eval v (MvPolynomial.homogeneousComponent j P):=by
 classical
 rw[MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff,MvPolynomial.homogeneousComponent_apply]
 change _=MvPolynomial.eval₂Hom (RingHom.id _) v _
 rw[map_sum,Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro m _
 rw[MvPolynomial.eval₂Hom_monomial]
 simp only[Finsupp.prod,mul_pow,Finset.prod_mul_distrib, ←map_pow (Polynomial.C (R:=lEy)),
  ←map_prod (Polynomial.C (R:=lEy)), ←map_mul (Polynomial.C (R:=lEy)), ←mul_assoc,Finset.prod_pow_eq_pow_sum,
  Polynomial.coeff_C_mul_X_pow,RingHom.id_apply,Finsupp.degree_apply]
 split_ifs<;>simp_all
private theorem mjb(P:Row 3)(S U:(Polynomial lEy))(x:lEy):
  (line P S U).map (evalRingHom x) =
   MvPolynomial.eval₂ Polynomial.C (fun i:Fin 3=>Polynomial.C ((jet U i).eval x) *
    Polynomial.X) (MvPolynomial.map (evalRingHom x) (lEA P S)):=by
 let f:=evalRingHom x
 let g (i:Fin 3):(Polynomial lEy):=Polynomial.C (f (jet U i))*Polynomial.X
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
theorem ke6(P:Row 3)(S L:(Polynomial lEy))(hL:L≠0)(d:ℕ)
  (h:∀(V:(Polynomial lEy)),V.natDegree≤2→ ∀j<d,(line P S (L*V)).coeff j=0):
  dZZ P S d:=by
 intro m hm
 change d≤ m.degree
 by_contra! hlt
 have hz (x:lEy) (hx:L.eval x≠0):((lEA P S).coeff m).eval x=0:=by
  let A:=MvPolynomial.map (evalRingHom x) (lEA P S)
  let Q:=MvPolynomial.homogeneousComponent m.degree A
  have hQ:Q=0:=by
   apply(MvPolynomial.homogeneousComponent_isHomogeneous _ _).eq_zero_of_forall_eval_eq_zero
   intro v
   obtain⟨V,hV,hv⟩:=mi8 L x hx v
   have heval:=congrArg (evalRingHom x) (h V hV m.degree hlt)
   rw[map_zero, ←Polynomial.coeff_map,mjb] at heval
   let a6O (u:Fin 3→lEy):=
    (MvPolynomial.eval₂ Polynomial.C (fun i=>Polynomial.C (u i)*Polynomial.X) A).coeff
     m.degree
   have hdir:=congrArg a6O (funext hv)
   have hvanish:a6O v=0:=hdir.symm.trans heval
   simpa only[a6O,mi4] using hvanish
  have hcoeff:=congrArg (fun F:MvPolynomial (Fin 3) lEy=>F.coeff m) hQ
  simpa[Q,MvPolynomial.coeff_homogeneousComponent,A,MvPolynomial.coeff_map]
   using hcoeff
 have hzero:(lEA P S).coeff m=0:=by
  apply eq_zero_of_infinite_isRoot
  refine(finite_setOfPred_isRoot hL).infinite_compl.mono ?_
  intro x hx
  exact hz x hx
 exact MvPolynomial.mem_support_iff.mp hm hzero
end
end kbI
end
end Merged_PortLow4
end Merged_FrontBranch3
