import ProximityPrize.SubmissionLower.ContactOrders
import ProximityPrize.SubmissionLower.WideSupply
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.Interp
open baw baw.baA Finset a6D.adI
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open MvPolynomial (aeval eval degreeOf)
open scoped Classical
variable{P:Ideal R}{F:R}{d:ℕ}{g:a5j}{w:K}{Δ:Finset K}
def dV3:Polynomial L →+* Ω:=
 (algebraMap dVZ Ω).comp (algebraMap (Polynomial L) dVZ)
theorem dV4:Function.Injective dV3:=
 (algebraMap dVZ Ω).injective.comp (IsFractionRing.injective (Polynomial L) dVZ)
def abZ(w z:K):=algebraMap K L (z-w)
theorem aiC(g:a5j)(w z:K):
  pair g w z= ![dV3 (Polynomial.C (abZ w z)),dV3 (a7X (g z))]:=rfl
theorem dV0{j:ℕ}(hi:j≤1336):dV9 j*256≤1/50:=by
 have hq:bee j≤1336:=by
  unfold bee
  split_ifs<;>omega
 have hq':(bee j:ℚ)≤1336:=by exact_mod_cast hq
 norm_num[dV9,bb9]
 linarith
def dV5(n:ℕ)(g:a5j)(w z:K):Fin 5→Ω:=
 let ι:=algebraMap (Polynomial L) dVZ
 let U:=a7X (g z)
 let s:=ι (Polynomial.C (algebraMap K L (z-w)))
 fun i=>algebraMap dVZ Ω
  (![ι U,ι U.derivative,ι (Polynomial.hasseDeriv 2 U),s,s^n] i)
theorem dV2(n:ℕ)(g:a5j)(w z:K)(f:dTU L):
  aeval (dV5 n g w z) (transfer dV3 f) =
   dV3 (sample (a7X (g z)) (abZ w z) (abZ w z^n) f):=by
 rw[MvPolynomial.aeval_eq_eval,←dV8 _ _ _ _ (dV5 n g w z 2)]
 have h:dV5 n g w z =
   ![dV3 (a7X (g z)),dV3 (a7X (g z)).derivative,
   dV5 n g w z 2,dV3 (Polynomial.C (abZ w z)),
   dV3 (Polynomial.C (abZ w z^n))]:=by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  let c:=Polynomial.C (abZ w z)
  have hc:=map_pow (algebraMap dVZ Ω) (algebraMap (Polynomial L) dVZ c) n
  have hd:=map_pow dV3 c n
  have he:=congrArg dV3 (map_pow (Polynomial.C (R:=L)) (abZ w z) n)
  exact hc.trans (hd.symm.trans he.symm)
 exact congrArg (fun x=>eval x (transfer dV3 f)) h
theorem dV1(g:a5j)(w z:K)(f:dTU L):
  aeval (point g w z) (transfer dV3 f) =
   dV3 (sample (a7X (g z)) (abZ w z) (abZ w z^bb9) f):=
 dV2 bb9 g w z f
theorem descend(law:baC P F d)(hy:bbi F=1)
  (on₀:On g w P Δ){H:MvPolynomial (Fin 5) dVZ}{u:Ω}
  (hu:u≠0)(he:MvPolynomial.map (algebraMap dVZ Ω) H=MvPolynomial.C u*F):
  ∃f:dTU L,Prime f∧(∃c:Ω,c≠0∧transfer dV3 f=MvPolynomial.C c*F) ∧
   degreeOf 2 f=1∧degreeOf 3 f=bbf F ∧
   degreeOf 4 f=bbg F∧f.support.sup a6D.adI.jet=bbh F ∧
   ∀z∈Δ,sample (a7X (g z)) (abZ w z) (abZ w z^bb9) f=0:=by
 obtain⟨f,hf,hdiv,hprop,hz,ha,hb,hq⟩:=
  primitive (K:=L) (algebraMap dVZ Ω) hu he law.prime law.free
 refine⟨f,hf,hprop,hz.trans hy,ha,hb,hq.trans ?_,?_⟩
 · refine Finset.sup_congr rfl ?_
   intro i hi
   have h₂:=Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 2 hi).trans law.free.le)
   change i 0+i 1=i 0+i 1+i 2
   rw[h₂,add_zero]
 intro z hz
 apply dV4
 rw[map_zero,←dV1]
 obtain⟨D,hD⟩:=hdiv
 change transfer dV3 f=F*D at hD
 rw[hD,map_mul,on₀ z hz F law.mem,zero_mul]
theorem dV6{r:I→K}{Γ:Finset K}
  {B V:Polynomial K}{G₀:a5j}{a j:ℕ}
  (h:Chord r g Γ B V G₀ a w)
  (akt:∀z∈Γ,178276≤(marks r (g z)).card)
  (hsize:B.natDegree≤a+j)(hlower:a+891≤B.natDegree∧1145≤B.natDegree+a)(hup:j≤B.natDegree+a)(lo:970≤j)(hi:j≤1336)(hs:Δ⊆Γ):
  Quote Δ (fun z=> ![dV3 (Polynomial.C (abZ w z)),
   dV3 (a7X (g z))]) (dV9 j):=by
 intro f hf hw hv
 refine dV7 (h:=j) h akt (by omega) (by omega) (by omega) hs hf hw ?_
 intro z hz
 rw[MvPolynomial.aeval_eq_eval,aiC]
 exact hv z hz
end ahk.Geo.ahm.Interp
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.Interp
open baw baw.baA Finset a6D.adI
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open dZW (dZ0 d0b kbG)
open scoped Classical
variable{h:ℕ}{r:K1.I→K}{g:a5j}{t:Finset K}{w:K}
def ubc(D:dZ0 h)(hh:h<K1.p)(i:Fin 2):
  Side L (dYH (D.block i)) h:=
 Side.dYY (D.block i) (D.constant i) (D.slope i) (D.offset i)
  (IsAlgClosed.splits _) (D.degree i) (D.determinant i)
  (fun n hn he hz=>(not_le_of_gt (he.trans_lt hh))
   (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff L K1.p n).mp hz)))
def nfj(D:dZ0 h)(hh:h<K1.p)
  (hn:∀j i,(D.block j).eval (d0b i)≠0)(r:K1.I→K):
  Sites L K1.I (dYH (D.block 0)) (dYH (D.block 1)) h:=
 Sites.dYZ d0b (fun i=>algebraMap K L (r i)) (ubc D hh 0) (ubc D hh 1)
  (Fintype.card_fin _) ((algebraMap K L).injective.comp K1.node.injective)
  Subtype.val_injective Subtype.val_injective D.coprime (hn 0) (hn 1)
theorem ubd(D:dZ0 h)(hh:h<K1.p)
  (hn:∀j i,(D.block j).eval (d0b i)≠0)
  {T:ℕ}{z:K}(hr:kbG D (z-w) (g z))
  (hc:T≤(marks r (g z)).card):
  (nfj D hh hn r).aAN T (abZ w z) ((abZ w z)^2130706433) (a7X (g z)):=by
 refine⟨⟨marks r (g z),hc,?_⟩,hr 0,hr 1⟩
 intro i hi
 change (a7X (g z)).eval (d0b i)=algebraMap K L (r i)
 have h:=(Finset.mem_filter.mp hi).2
 dsimp only[a7X,d0b]
 rw[Polynomial.eval_map_apply,h]
theorem nfl{B V:Polynomial K}{F:a5j}{a T:ℕ}
  (ch:Chord r g t B V F a w)(agree:∀z∈t,T≤(marks r (g z)).card)
  (hh:h<K1.p)(lo:h≤B.natDegree)(hi:B.natDegree≤a+h):
  ∃(D:dZ0 h) (hn:∀j i,(D.block j).eval (d0b i)≠0),
   (∀z∈t,(a7X (g z)).natDegree≤131071+h) ∧
   ∀z∈t,(nfj D hh hn r).aAN T (abZ w z) ((abZ w z)^2130706433)
    (a7X (g z)):=by
 obtain⟨D,_,hn,hr,_⟩:=baw.Lift.d3g.mV3 ch lo
 refine⟨D,hn,?_,fun z hz=>ubd D hh hn (hr z hz) (agree z hz)⟩
 intro z hz
 rw[a7X,Polynomial.natDegree_map]
 have:=ch.degree z hz
 omega
end ahk.Geo.ahm.Interp
end
end
section
noncomputable section
namespace ahk.Geo.ahm
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial abk.Geometry baw.baA Flow baE
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace ahl
variable{F:R}{H:Raw}{G:Root F}{a b:ℕ}
theorem nmz[Fact (Irreducible (plane F))]
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(hf:F∣bb4 H)(hh:Flow.ajh H 5 1 a b):
  ∃L T den num:V₃,Data F H G a b L T den num ∧
   bb4 H=rename kb3 L*MvPolynomial.X 1+rename kb3 (-T) ∧
   L∣den*T^2*pderiv 0 L:=by
 obtain⟨L,T,h,hl,ht⟩:=kgs (kcT hh)
 have h':Flow.ajh (kff H) 5 1 a b:=fun e he=>hh e (kgD _ he)
 obtain⟨U,W,hs,hu,hw⟩:=kgs (kcT h')
 have hr:=kc5 hf h
 have hn:=keZ h hs hr
 have hb:=kb7 h
 have hd:=law.kb8
 rw[hb,kfM] at hd
 have hm:(2:V₃)*L≠0:=by intro hz;rw[hz,map_zero] at hd;contradiction
 have hL:=right_ne_zero_of_mul hm
 have ad4:=keY hl ht hu hw
 obtain⟨den,num,g,hcop,hden,hN⟩:=
  UniqueFactorizationMonoid.exists_reduced_factors _ hm (abE L T U W)
 have hgd:g*den≠0:=by rwa[hden]
 have hg:=left_ne_zero_of_mul hgd
 have hde:=right_ne_zero_of_mul hgd
 have hhg (x:Fin 3):degreeOf x g+degreeOf x den=degreeOf x L:=by
  rw[←degreeOf_mul_eq hg hde,hden,degreeOf_mul_eq (left_ne_zero_of_mul hm) hL,
   show(2:V₃)=C (2:Ω) by rw[map_ofNat],degreeOf_C,zero_add]
 refine⟨L,-T,den,num,?_,by rw[neg_neg];exact h,dVU L T U W g den num hden hN⟩
 refine⟨hL,hde,hcop,hr,?_,?_,hl,fun x=>by rw[degreeOf_neg];exact ht x,?_,?_⟩
 · have hbal:=law.balance.equation
   rw[hb,kfM] at hbal
   have h₀:kdP F L≠0:=kdQ hL
   have h₁:kdP F den≠0:=kdQ hde
   have h₂:kdP F g≠0:=kdQ hg
   rw[map_div₀]
   change (kdP F L^2)⁻¹*(kdP F num/kdP F den)=G
   apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
   rw[mul_inv_cancel_left₀ (pow_ne_zero _ h₀),div_eq_iff h₁]
   apply mul_left_cancel₀ h₂
   rw[←map_mul,hN,hn,neg_mul_eq_mul_neg,←hbal,←hden,map_mul]
   ring
 · intro z hz
   have hactive:=hz.active
   rw[hb,aCd,←hden,map_mul] at hactive
   exact right_ne_zero_of_mul hactive
 · intro x
   have:=hhg x
   have:=hl x
   omega
 intro x
 by_cases he:num=0
 · simp[he]
 have hh':=ad4 x
 rw[←hN,degreeOf_mul_eq hg he] at hh'
 have:=hhg x
 omega
end ahl
end ahk.Geo.ahm
end
noncomputable section
namespace ahk.Geo.ahm.ahl
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial abk.Geometry baw.baA Flow
open a6D.adI a6D.adI.Rational
section
open scoped Polynomial Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable{P:Ideal R}{F:R}{H:Flow.Raw}{G:Root F}
 [Fact (Irreducible (plane F))]
theorem Data.classify{L T den num:V₃}{a b:ℕ}{k:Type} [Field k]{φ:Polynomial k →+* Ω}
  {f:a6D.adI.dTU k}{w:Ω}
  (g:Data F H G a b L T den num)
  (hlin:bb4 H=rename kb3 L*MvPolynomial.X 1+rename kb3 (-T))
  (hdv:L∣den*T^2*pderiv 0 L)
  (hsmall:degreeOf 0 den≤2)
  (graph:bay P F H)
  (hφ:Function.Injective φ)
  (hprime:Prime f)(hz:degreeOf 2 f=1)
  (hw:w≠0)(htr:transfer φ f=MvPolynomial.C w*F):
  dVK (bi k (a6D.adI.axa 1 f)):=by
 obtain⟨u,hu,he⟩:=graph.lift.dS9 graph.dS9
 exact dVT (dVz φ hφ)
  (fun n hn hn'=>Flow.nmx hn (by unfold bb9;omega))
  hw hu htr he hlin (dVw φ hz) (relation hprime hz)
  g.aGe g.akE hdv (g.d4v 0) hsmall
end
section
open scoped Classical
variable{P:Ideal R}{F:R}{H:Flow.Raw}{d:ℕ}
theorem nfh{k:Type} [Field k]{φ:Polynomial k →+* Ω}
  {f:a6D.adI.dTU k}{w:Ω}
  (hor:¬ d5j.Orthogonal F H)(l:baC P F d)(graph:bay P F H)
  (hx:bbh F=5)(hy:bbi F=1)
  (hφ:Function.Injective φ)(hprime:Prime f)(hz:degreeOf 2 f=1)
  (hw:w≠0)(htr:transfer φ f=MvPolynomial.C w*F):
  dVK (bi k (a6D.adI.axa 1 f)):=by
 obtain⟨G,law⟩:=bbb l graph (by omega)
 letI:Fact (Irreducible (plane F)):=⟨law.dZ7⟩
 have h:=graph.lift.fits law.free
 rw[hx,hy] at h
 obtain⟨L,T,den,num,g,hlin,hdv⟩:=nmz law graph.dS9 h
 have hsmall:degreeOf 0 den≤2:=by
  by_contra! hbad
  exact hor ⟨G,law,L,T,den,num,g,hbad⟩
 exact g.classify hlin hdv hsmall graph hφ hprime hz hw htr
end
end ahk.Geo.ahm.ahl
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.d5j.dQA
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open ahk.Geo.ahm.Interp a6D.adI
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
variable{d h:ℕ}{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
theorem d5m(hor:¬ Orthogonal F H)(ahw:981≤h)(hu:h≤1336)
  (hx:bbh F=5)(hy:bbi F=1)
  (ha':bbf F≤11000)(hb':bbg F≤16)(on₀:On g s P Γ)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)
  (agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (law:baC P F d)(graph:bay P F H)(asH:dQI P):
  Γ.card<730*100000000000000:=by
 obtain⟨c,hc,hprop⟩:=graph.lift.dS9 graph.dS9
 obtain⟨f₀,hprime,⟨w,hw,htr⟩,hz,h₃,h₄,hq,hon⟩:=
  Interp.descend (H:=H) law hy on₀ hc hprop
 have hsmall:=nfh hor law graph hx hy dV4 hprime hz hw htr
 rw[hx] at hq
 let m:=max 970 (B₀.natDegree-a)
 have hl:968≤ m:=by unfold m;omega
 have hu':m≤1336:=by unfold m;omega
 have heq:B₀.natDegree≤a+m:=by unfold m;omega
 have hm:m<K1.p:=hu'.trans_lt (show 1336<K1.p by decide)
 obtain⟨D,hn,hg,hh⟩:=nfl (h:=m) ch agree hm (by omega) heq
 let z:=nfj D hm hn r
 let k:=131071+m
 have hf:=dXN hz hq k (by unfold k;omega)
 let x:=altitude k f₀-(5*k-1)
 have hX:altitude (131071+m) f₀=5*(131071+m)-1+x:=(Nat.add_sub_of_le hf).symm
 letI:NeZero (2:a6C.L):=⟨by
  intro h2
  have h2':=(CharP.cast_eq_zero_iff a6C.L K1.p 2).mp (by simpa using h2)
  exact(show ¬ K1.p∣2 by decide) h2'⟩
 have order:=z.dW4 hl hu' hprime hz hq hX hsmall
 have bound:=Q5.dY4 z hl hu' hprime hz hq (h₃.trans_le ha') (h₄.trans_le hb')
  hX.ge order dV3 dV4 Γ (fun t=>a6C.a7X (g t))
  (abZ s) (fun t ht=>hg t (hs ht)) hon (fun t ht=>hh t (hs ht))
  (dV6 ch agree heq he.1 (by unfold m;omega) (by unfold m;omega) hu' hs) (dRl m) (dV0 hu')
 exact lt_of_le_of_lt (Nat.le_add_right _ _) bound
end ahk.Geo.ahm.ahl.d5j.dQA
end
section
noncomputable section
namespace a6D.adI
open Finset MvPolynomial
open scoped Classical
variable{K I J R E τ:Type} [Field K][Infinite K][Field E][Fintype I][Fintype J][Fintype R]
variable{F:dTU K}{h x:ℕ}
namespace Q5
theorem h5I{a b:ℕ}(ha:a≤11000)(hb:b≤2):
  1065353215+33*a<2130706433 ∧
  2305*(1065353215+33*a+2130706433*(12122+33*b))+256+2130706433*2900*b <
   600*100000000000000:=by omega
theorem rbW(z:Sites K I J R h)
  (hl:968≤h)(hu:h≤1336)(hF:Prime F)
  (hz:degreeOf 2 F=1)(hq:F.support.sup jet=5)
  (ha:degreeOf 3 F≤11000)(hb:degreeOf 4 F≤2)
  (hx:5*(131071+h)-1+x≤altitude (131071+h) F)
  (hs:∀r:I→ℕ,z.dWt F 6 r→50*(∑i,r i)+71*z.dWK F≤50*(2*262144+3*(131071+h)+800)+71*x)
  (φ:Polynomial K →+* E)(hφ:Function.Injective φ)
  (Δ:Finset τ)(g:τ→ Polynomial K)(s:τ→K)
  (hg:∀t∈Δ,(g t).natDegree≤(131071+h))
  (hon:∀t∈Δ,sample (g t) (s t) (s t^2130706433) F=0)
  (akt:∀t∈Δ,z.aAN 178276 (s t) (s t^2130706433) (g t))
  {w:ℚ}(hquote:Quote Δ (fun t=> ![φ (Polynomial.C (s t)),φ (g t)]) w)
  (hw:0≤w)(hmax:w*256≤1/50):
  Δ.card+2130706433*2900*degreeOf 4 F<600*100000000000000:=by
 have hh:=dYX hl hu
 have u:=aj0.of_prime (q:=4) (A:=1065353216) (B:=12123)
  (k:=(131071+h)) (U:=(16223115+244*h)) (m:=33) hF hz hq (by omega) (by omega) (by omega)
 have ad3:=dYQ z u hl hu ha (hb.trans (by decide)) hx (hs _ (z.dY5 u))
 obtain⟨hwide,hfee⟩:=h5I ha hb
 have hh':(16223115+244*h)/(131071+h)+33*4=256:=by omega
 have hc:=z.dZi (q:=4) u hF hz hq ad3 (by omega) (by decide)
  (by decide) (by decide) hwide φ hφ Δ g s hg hon akt (by omega)
  hquote hw (by rw[hh'];norm_num;exact hmax)
 rw[hh'] at hc
 omega
end Q5
end a6D.adI
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.d5j.dQA
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open ahk.Geo.ahm.Interp a6D.adI
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
variable{d h:ℕ}{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
theorem rbX(hor:¬ Orthogonal F H)(ahw:981≤h)(hu:h≤1336)
  (hx:bbh F=5)(hy:bbi F=1)
  (ha':bbf F≤11000)(hb':bbg F≤2)(on₀:On g s P Γ)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)
  (agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (law:baC P F d)(graph:bay P F H)(asH:dQI P):
  Γ.card<600*100000000000000:=by
 obtain⟨c,hc,hprop⟩:=graph.lift.dS9 graph.dS9
 obtain⟨f₀,hprime,⟨w,hw,htr⟩,hz,h₃,h₄,hq,hon⟩:=
  Interp.descend (H:=H) law hy on₀ hc hprop
 have hsmall:=nfh hor law graph hx hy dV4 hprime hz hw htr
 rw[hx] at hq
 let m:=max 970 (B₀.natDegree-a)
 have hl:968≤ m:=by unfold m;omega
 have hu':m≤1336:=by unfold m;omega
 have heq:B₀.natDegree≤a+m:=by unfold m;omega
 have hm:m<K1.p:=hu'.trans_lt (show 1336<K1.p by decide)
 obtain⟨D,hn,hg,hh⟩:=nfl (h:=m) ch agree hm (by omega) heq
 let z:=nfj D hm hn r
 let k:=131071+m
 have hf:=dXN hz hq k (by unfold k;omega)
 let x:=altitude k f₀-(5*k-1)
 have hX:altitude (131071+m) f₀=5*(131071+m)-1+x:=(Nat.add_sub_of_le hf).symm
 letI:NeZero (2:a6C.L):=⟨by
  intro h2
  have h2':=(CharP.cast_eq_zero_iff a6C.L K1.p 2).mp (by simpa using h2)
  exact(show ¬ K1.p∣2 by decide) h2'⟩
 have order:=z.dW4 hl hu' hprime hz hq hX hsmall
 have bound:=Q5.rbW z hl hu' hprime hz hq (h₃.trans_le ha') (h₄.trans_le hb')
  hX.ge order dV3 dV4 Γ (fun t=>a6C.a7X (g t))
  (abZ s) (fun t ht=>hg t (hs ht)) hon (fun t ht=>hh t (hs ht))
  (dV6 ch agree heq he.1 (by unfold m;omega) (by unfold m;omega) hu' hs) (dRl m) (dV0 hu')
 exact lt_of_le_of_lt (Nat.le_add_right _ _) bound
end ahk.Geo.ahm.ahl.d5j.dQA
end
end
end
