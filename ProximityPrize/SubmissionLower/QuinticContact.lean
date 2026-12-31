import ProximityPrize.SubmissionLower.ContactSites
import ProximityPrize.SubmissionLower.QuinticSupply
import ProximityPrize.SubmissionLower.QuinticVertical
import Mathlib.Algebra.BigOperators.Intervals
import ProximityPrize.SubmissionLower.ContactOrders
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Iris71.Geo.Radial.Interp
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Finset Koala29.Contact
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
section
open MvPolynomial (aeval eval degreeOf)
open scoped Classical
variable{P:Ideal R}{F:R}{d:ℕ}{g:Decoders}{w:K}{Δ:Finset K}
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
def includePoly:Polynomial L →+* Ω:=
 (algebraMap BaseField Ω).comp (algebraMap (Polynomial L) BaseField)

theorem includePoly_injective:Function.Injective includePoly:=
 (algebraMap BaseField Ω).injective.comp (IsFractionRing.injective (Polynomial L) BaseField)

def centered(w z:K):=algebraMap K L (z-w)

theorem pair_eq(g:Decoders)(w z:K):
  pair g w z= ![includePoly (Polynomial.C (centered w z)),includePoly (liftPoly (g z))]:=rfl

theorem cap_weight{j:ℕ}(hi:j≤1211):n5As j*256≤1/50:=by
 have hq:n4bZ j≤1211:=by
  unfold n4bZ
  split_ifs<;>omega
 have hq':(n4bZ j:ℚ)≤1211:=by exact_mod_cast hq
 norm_num[n5As,p7000]
 linarith

def parametrized(n:ℕ)(g:Decoders)(w z:K):Fin 5→Ω:=
 let ι:=algebraMap (Polynomial L) BaseField
 let U:=liftPoly (g z)
 let s:=ι (Polynomial.C (algebraMap K L (z-w)))
 fun i=>algebraMap BaseField Ω
  (![ι U,ι U.derivative,ι (Polynomial.hasseDeriv 2 U),s,s^n] i)

theorem eval_transfer_aux(n:ℕ)(g:Decoders)(w z:K)(f:Global L):
  aeval (parametrized n g w z) (transfer includePoly f) =
   includePoly (sample (liftPoly (g z)) (centered w z) (centered w z^n) f):=by
 rw[MvPolynomial.aeval_eq_eval,←transfer_eval _ _ _ _ (parametrized n g w z 2)]
 have h:parametrized n g w z =
   ![includePoly (liftPoly (g z)),includePoly (liftPoly (g z)).derivative,
   parametrized n g w z 2,includePoly (Polynomial.C (centered w z)),
   includePoly (Polynomial.C (centered w z^n))]:=by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  let c:=Polynomial.C (centered w z)
  have hc:=map_pow (algebraMap BaseField Ω) (algebraMap (Polynomial L) BaseField c) n
  have hd:=map_pow includePoly c n
  have he:=congrArg includePoly (map_pow (Polynomial.C (R:=L)) (centered w z) n)
  exact hc.trans (hd.symm.trans he.symm)
 exact congrArg (fun x=>eval x (transfer includePoly f)) h

theorem eval_transfer(g:Decoders)(w z:K)(f:Global L):
  aeval (point g w z) (transfer includePoly f) =
   includePoly (sample (liftPoly (g z)) (centered w z) (centered w z^p7000) f):=
 eval_transfer_aux p7000 g w z f

theorem descend(law:PlaneLaw P F d)(hy:planeY F=1)
  (on₀:On g w P Δ){H:MvPolynomial (Fin 5) BaseField}{u:Ω}
  (hu:u≠0)(he:MvPolynomial.map (algebraMap BaseField Ω) H=MvPolynomial.C u*F):
  ∃f:Global L,Prime f∧(∃c:Ω,c≠0∧transfer includePoly f=MvPolynomial.C c*F) ∧
   degreeOf 2 f=1∧degreeOf 3 f=planeA F ∧
   degreeOf 4 f=planeB F∧f.support.sup Koala29.Contact.jet=planeX F ∧
   ∀z∈Δ,sample (liftPoly (g z)) (centered w z) (centered w z^p7000) f=0:=by
 obtain⟨f,hf,hdiv,hprop,hz,ha,hb,hq⟩:=
  primitive (K:=L) (algebraMap BaseField Ω) hu he law.prime law.free
 refine⟨f,hf,hprop,hz.trans hy,ha,hb,hq.trans ?_,?_⟩
 · refine Finset.sup_congr rfl ?_
   intro i hi
   have h₂:=Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 2 hi).trans law.free.le)
   change i 0+i 1=i 0+i 1+i 2
   rw[h₂,add_zero]
 intro z hz
 apply includePoly_injective
 rw[map_zero,←eval_transfer]
 obtain⟨D,hD⟩:=hdiv
 change transfer includePoly f=F*D at hD
 rw[hD,map_mul,on₀ z hz F law.mem,zero_mul]


theorem quote_from_chord{r:I→K}{Γ:Finset K}
  {B V:Polynomial K}{G₀:Decoders}{a j:ℕ}
  (h:Chord r g Γ B V G₀ a w)
  (hits:∀z∈Γ,178305≤(marks r (g z)).card)
  (hsize:a+j=B.natDegree)(lo:968≤j)(hi:j≤1211)(hs:Δ⊆Γ):
  Quote Δ (fun z=> ![includePoly (Polynomial.C (centered w z)),
   includePoly (liftPoly (g z))]) (n5As j):=by
 intro f hf hw hv
 refine n4Tq (h:=j) h hits (by omega) (by omega) (by omega) hs hf hw ?_
 intro z hz
 rw[MvPolynomial.aeval_eq_eval,pair_eq]
 exact hv z hz

end
section
open K1_14_1 (PoleData nodeL MarkResidues)
open scoped Classical
variable{h:ℕ}{r:K1.I→K}{g:Decoders}{t:Finset K}{w:K}
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
def poleSide(D:PoleData h)(hh:h<K1.p)(i:Fin 2):
  Side L (RootsOf (D.block i)) h:=
 Side.fromRoots (D.block i) (D.constant i) (D.slope i) (D.offset i)
  (IsAlgClosed.splits _) (D.degree i) (D.determinant i)
  (fun n hn he hz=>(not_le_of_gt (he.trans_lt hh))
   (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff L K1.p n).mp hz)))

def poleSites(D:PoleData h)(hh:h<K1.p)
  (hn:∀j i,(D.block j).eval (nodeL i)≠0)(r:K1.I→K):
  Sites L K1.I (RootsOf (D.block 0)) (RootsOf (D.block 1)) h:=
 Sites.fromSides nodeL (fun i=>algebraMap K L (r i)) (poleSide D hh 0) (poleSide D hh 1)
  (Fintype.card_fin _) ((algebraMap K L).injective.comp K1.node.injective)
  Subtype.val_injective Subtype.val_injective D.coprime (hn 0) (hn 1)

theorem poleSites_marked(D:PoleData h)(hh:h<K1.p)
  (hn:∀j i,(D.block j).eval (nodeL i)≠0)
  {T:ℕ}{z:K}(hr:MarkResidues D (z-w) (g z))
  (hc:T≤(marks r (g z)).card):
  (poleSites D hh hn r).marked T (centered w z) ((centered w z)^2130706433) (liftPoly (g z)):=by
 refine⟨⟨marks r (g z),hc,?_⟩,hr 0,hr 1⟩
 intro i hi
 change (liftPoly (g z)).eval (nodeL i)=algebraMap K L (r i)
 have h:=(Finset.mem_filter.mp hi).2
 dsimp only[liftPoly,nodeL]
 rw[Polynomial.eval_map_apply,h]

theorem sites_available{B V:Polynomial K}{F:Decoders}{a T:ℕ}
  (ch:Chord r g t B V F a w)(agree:∀z∈t,T≤(marks r (g z)).card)
  (hh:h<K1.p)(lo:h≤B.natDegree)(hi:B.natDegree≤a+h):
  ∃(D:PoleData h) (hn:∀j i,(D.block j).eval (nodeL i)≠0),
   (∀z∈t,(liftPoly (g z)).natDegree≤131071+h) ∧
   ∀z∈t,(poleSites D hh hn r).marked T (centered w z) ((centered w z)^2130706433)
    (liftPoly (g z)):=by
 obtain⟨D,_,hn,hr,_⟩:=Atlas71.Lift.Mixed7112.lift_charts ch lo
 refine⟨D,hn,?_,fun z hz=>poleSites_marked D hh hn (hr z hz) (agree z hz)⟩
 intro z hz
 rw[liftPoly,Polynomial.natDegree_map]
 have:=ch.degree z hz
 omega
end
end Iris71.Geo.Radial.Interp
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
section
open Finset
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000
namespace SecantCost
open Finset

def quad(a b n:ℕ):=
 n*(6*a*(a+1)+3*b*(2*a+1)*(n-1)+b*b*(n-1)*(2*n-1))

theorem quad_eq(a b n:ℕ):
  quad a b n=6*∑k∈range n,(a+b*k)*(a+b*k+1):=by
 induction n with
 | zero=>simp[quad,mul_assoc]
 | succ n ih=>
  rw[sum_range_succ,mul_add,←ih]
  cases n with
  | zero=>simp[quad,mul_assoc]
  | succ n=>
   unfold quad
   rw[show n+1+1-1=n+1 by omega,show n+1-1=n by omega,
    show 2*(n+1)-1=2*n+1 by omega,show 2*(n+1+1)-1=2*(n+1)+1 by omega]
   ring

theorem sum_min(k v:ℕ):
  2*(∑j∈range k,min (j+1) v)+(k-v)*((k-v)+1)=k*(k+1):=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[sum_range_succ,mul_add]
  by_cases hv:k<v
  · rw[min_eq_left (by omega:k+1≤v),show k+1-v=0 by omega]
    rw[show k-v=0 by omega] at ih
    nlinarith
  · rw[min_eq_right (by omega:v≤k+1),show k+1-v=k-v+1 by omega]
    have hm:k-v+v=k:=by omega
    nlinarith

def unit(d w j k:ℕ):ℕ:=
 if j≤k∧w-2*k+4≤d-k then min (4*j) (d-k+4*(w-2*k)+1) else 0

theorem one(d w L k:ℕ)(hl:k≤L)(hd:k≤d)(hw:2*k≤w)
  (ha:w+4-d≤k):
  4*(k*(k+1))≤2*(∑j∈range L,unit d w (j+1) k) +
   4*((4*k-(d+4*w+1)/4)*((4*k-(d+4*w+1)/4)+1)):=by
 let v:=(d+4*w+1)/4-3*k
 have h:4*(∑j∈range k,min (j+1) v)≤ ∑j∈range L,unit d w (j+1) k:=by
  rw[mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset (range_mono hl))
  apply sum_le_sum
  intro j hj
  rw[mem_range] at hj
  unfold unit v
  rw[if_pos (by omega)]
  omega
 have hv:k-v≤4*k-(d+4*w+1)/4:=by unfold v;omega
 have hp:=Nat.mul_le_mul hv (Nat.add_le_add_right hv 1)
 have hs:=sum_min k v
 omega

def lower(d w:ℕ):ℕ:=
 let a:=w+4-d
 let T:=(d+4*w+1)/4
 let b:=max a (T/4+1)
 let U:=min d (w/2)+1
 quad a 1 (U-a)-quad (4*b-T) 4 (U-b)

theorem lower_le(d w L:ℕ)(hl:min d (w/2)≤L):
  lower d w≤3*(∑k∈range (min d (w/2)+1), ∑j∈range L,unit d w (j+1) k):=by
 let a:=w+4-d
 let T:=(d+4*w+1)/4
 let b:=max a (T/4+1)
 let U:=min d (w/2)+1
 let g (k:ℕ):= ∑j∈range L,unit d w (j+1) k
 have hq:quad a 1 (U-a)=6*(∑k∈Ico a U,k*(k+1)):=by
  simp[quad_eq,sum_Ico_eq_sum_range]
 have hb:quad (4*b-T) 4 (U-b)=6*(∑k∈Ico a U,(4*k-T)*((4*k-T)+1)):=by
  have he: ∑k∈Ico b U,(4*k-T)*((4*k-T)+1) =
    ∑k∈Ico a U,(4*k-T)*((4*k-T)+1):=by
   apply sum_subset
   · intro k hk
     simp only[mem_Ico] at *
     unfold b at *
     omega
   · intro k hk hn
     have h:4*k-T=0:=by
      simp only[mem_Ico] at hk hn
      unfold b at hn
      omega
     rw[h,zero_mul]
  rw[←he,quad_eq,sum_Ico_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro k _
  rw[show 4*(b+k)-T=4*b-T+4*k by unfold b;omega]
 have hSum:4*(∑k∈Ico a U,k*(k+1))≤2*(∑k∈Ico a U,g k)
   + 4*(∑k∈Ico a U,(4*k-T)*((4*k-T)+1)):=by
  rw[mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro k hk
  rw[mem_Ico] at hk
  unfold U at hk
  exact one d w L k (by omega) (by omega) (by omega) hk.1
 have ht: ∑k∈Ico a U,g k≤ ∑k∈range U,g k:=by
  apply sum_le_sum_of_subset
  exact fun i hi=>mem_range.mpr (mem_Ico.mp hi).2
 change quad a 1 (U-a)-quad (4*b-T) 4 (U-b)≤3*(∑k∈range U,g k)
 rw[hq,hb]
 omega

theorem lower_discount(q:Tray)(i:ℕ):
  lower (q.depth i) (q.room i)*(q.A-q.a*i)*(q.B-q.b*i) ≤
   3*(∑j∈range (limit q 0),discount q i (j+1)):=by
 have hL:min (q.depth i) (q.room i/2)≤limit q 0:=by
  unfold limit Tray.depth Tray.room
  omega
 have h:=lower_le (q.depth i) (q.room i) (limit q 0) hL
 have he (j k:ℕ):cutWeight q i j k =
   unit (q.depth i) (q.room i) j k*(q.A-q.a*i)*(q.B-q.b*i):=by
  unfold cutWeight unit
  split<;>simp
 simp_rw [discount,he,←Finset.sum_mul]
 rw[Finset.sum_comm,←mul_assoc,←mul_assoc]
 exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

end SecantCost

namespace SecantCost

def tally(D W A B a b n:ℕ):ℕ:=
 blocks (fun i=>lower (D-5*i) (W-i)*(A-a*i)*(B-b*i)) n

theorem tally_le{D W A B a b ahi bhi n:ℕ}(ha:a≤ahi)(hb:b≤bhi)(hb₀:0<b):
  tally D W A B ahi bhi n ≤
   3*saving ⟨5,1,a,b,A,B,D,W⟩ (min n ((B-1)/b+1)):=by
 let f (i:ℕ):=lower (D-5*i) (W-i)*(A-ahi*i)*(B-bhi*i)
 have he: ∑i∈range (min n ((B-1)/b+1)),f i= ∑i∈range n,f i:=by
  apply sum_subset (range_mono (min_le_left _ _))
  intro i hi hno
  simp only[mem_range] at hi hno
  have hlt:B-1< i*b:=(Nat.div_lt_iff_lt_mul hb₀).mp (by omega)
  have:=Nat.mul_le_mul_right i hb
  rw[mul_comm i b] at hlt
  simp only[f,show B-bhi*i=0 by omega,mul_zero]
 rw[tally,blocks_eq,←he,saving,mul_sum]
 apply sum_le_sum
 intro i _
 refine le_trans ?_ (lower_discount ⟨5,1,a,b,A,B,D,W⟩ i)
 simp only[f,Tray.depth,Tray.room,one_mul]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _
   (Nat.sub_le_sub_left (Nat.mul_le_mul_right i ha) A))
   (Nat.sub_le_sub_left (Nat.mul_le_mul_right i hb) B)

end SecantCost

end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{i j k τ t c cut p M m n R₀ d e:ℕ}{μ:ℚ}{q:Tray}
set_option maxHeartbeats 1350000
set_option maxRecDepth 17000
theorem Table.wide{τ₀:ℕ}{b:ℕ→ℕ→ℚ}(tab:Table q i τ₀ 1 cut p7000 M R₀ μ b)(hlarge:q.capW<τ₀)
  (hc:0<c)(hu:0<τ)(hw:q.capW<p7000)(t:ℕ):
  WidePricing q i τ t c cut p7000 M R₀ μ b:=by
 refine⟨tab.nonneg,?_⟩
 intro n hn
 let k:=min (limit q i) ((n-start i τ t cut)/c)
 let m:=fun j=>(n-(start i τ t cut+c*j))/τ
 have hk:k≤limit q i:=min_le_left _ _
 have hh (j:ℕ) (hj:j≤k):=pricing_time (q:=q) hc hu hn hj
 have hp (j:ℕ) (hj:j≤k):=tab.price j (limit q i) (m j)
  (hj.trans hk) le_rfl (by
   have hlim:limit q i≤q.capW:=by unfold limit Tray.room;omega
   rw[one_mul,Nat.mul_succ]
   omega)
 have hprice (j:ℕ) (hj:j≤k):=(hp j hj).2
 unfold PriceAt at hprice
 choose! u s hs using hprice
 have hkd:k≤q.depth i:=hk.trans (min_le_left _ _)
 have hkw:2*k≤q.room i:=by unfold limit at hk;omega
 let row:WideRow q i τ t c (n+1) p7000 M μ:=
  ⟨k,fun j=>cut+m j+1,u,s,hkd,hkw,fun j hj=>factorial_ne
   (by unfold Tray.room at hkw;omega),fun j hj=>(hh j hj).2.2.2,
   fun j hj=>(hp j hj).1,fun _ _=>Nat.succ_pos _,fun j hj=>(hs j hj).1,
   fun j hj=>(hs j hj).2.1,fun j hj=>(hs j hj).2.2.1,fun j hj=>(hs j hj).2.2.2.1⟩
 refine⟨row,rfl,?_⟩
 unfold WideRow.pay wideCharge residual
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
  (fun j hj _=>course_nn (tab.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _))
 apply sum_le_sum
 intro j hj
 have hj':j≤k:=Nat.le_of_lt_succ (mem_range.mp hj)
 refine(hs j hj').2.2.2.2.trans ?_
 have hn':=tab.nonneg j (hj'.trans hk)
 split
 next h=>exact course_le hn' h (hh j hj').1 (hh j hj').2.1
 exact course_nn hn' _ _ _
end
end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
section
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ:Finset K}
variable{d A B τ t c d₀ w₀ cut R₀ I₀ M:ℕ}{μ:ℚ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
def Orthogonal(F:R)(H:Raw):Prop:=
 ∃G:Root F, ∃law:Law F (jetH H) (topH H) (botH H) G,
  letI:Fact (Irreducible (plane F)):=⟨law.irred⟩
  ∃L T den num:MvPolynomial (Fin 3) Ω,Data F H G (planeA F) (planeB F) L T den num ∧
   3≤degreeOf 0 den

def Orthogonal4(F:R)(H:Raw):Prop:=
 ∃G:Root F, ∃law:Law F (jetH H) (topH H) (botH H) G,
  letI:Fact (Irreducible (plane F)):=⟨law.irred⟩
  ∃L T den num:MvPolynomial (Fin 3) Ω,Data F H G (planeA F) (planeB F) L T den num ∧
   4≤degreeOf 0 den

/-- A rank surplus excludes any system with at least M regular labels. The
exceptional labels pay a separate term linear in the second tag degree. -/
theorem bound(hor:Orthogonal4 F H)(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (tray F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Γ,WOrd (jetWeights τ t c) (point g s z) v (n+1))
  (hend:bin (tray F A B d₀ w₀) I₀ 0= ⊥)(b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,WidePricing (tray F A B d₀ w₀) i τ t c cut p7000 M R₀ μ (b i))(H₀:ℕ)
  (hsurplus:bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b-(c:ℚ)*saving (tray F A B d₀ w₀) I₀ < ∑n∈range H₀,(finrank Ω (U n):ℚ)):
  Γ.card<M+2900*p7000*planeB F:=by
 obtain⟨G,law,Hg⟩:=hor
 letI:Fact (Irreducible (plane F)):=⟨law.irred⟩
 let ok (z:K):=Smooth F (jetH H) (botH H) (point g s z)
 let good:=Γ.filter ok
 let bad:=Γ.filter fun z=> ¬ok z
 have hbad':=nonsmooth_price hprice hμ hr (show bad⊆Γ from filter_subset _ _) l graph
  law light (fun z hz=>on₀ z (mem_filter.mp hz).1) (fun z hz=>(mem_filter.mp hz).2) hx hy ha ha' hb
 have hbad:bad.card≤2900*p7000*planeB F:=by exact_mod_cast hbad'
 have hcount:good.card+bad.card=Γ.card:=card_filter_add_card_filter_not ok
 by_contra! hh
 obtain⟨Δ,hsub,hcard⟩:=exists_subset_card_eq (show M≤good.card by omega)
 have hΓ:Δ⊆Γ:=hsub.trans (filter_subset _ _)
 have hok (z:K) (hz:z∈Δ):Smooth F (jetH H) (botH H) (point g s z):=
  (mem_filter.mp (hsub hz)).2
 apply hsurplus.not_ge
 obtain⟨L,T,den,num,gdata,hden⟩:=Hg
 exact total_orthogonal (Z₅:=point g s) (Y₂:=pair g s) (p:=p7000) law l gdata hx hy hden
  (fun z hz=>(hok z hz).1) (fun z hz=>(hok z hz).2) hc₀ ht hc (fun z _=>seeds_eq g s z)
  (fun z _=>rfl) (pair_injective g s).injOn (restrict_price hprice hΓ) hμ U hU
  (fun n v hv z hz=>hon n v hv z (hΓ hz)) hend b (by rw[hcard];exact hpay) H₀
end
section
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
/-- A single mixed lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count_subset(hor:Orthogonal4 F H)(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<5*I₀∨w₀<I₀∨A≤planeA F*I₀∨B≤planeB F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,WidePricing (tray F A B d₀ w₀) i τ (2*h) c cut p7000 M R₀ μ (b i))
  (hsurplus:36*(bill (tray F A B d₀ w₀) τ (2*h) c cut I₀ R₀ b-(c:ℚ)*saving (tray F A B d₀ w₀) I₀) <
   (income S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+2900*p7000*planeB F:=by
 obtain⟨nh,U,u⟩:=obtain_mixed (A-1) (B-1) ch agree he hlift fit ht
 have hh:=fit.low
 refine bound hor l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) ht u.cap
  (bundle g s U₀ A B d₀ w₀ τ (2*h) c) (fun _=>bundle_box F hA hB)
  (fun _ _ hv _ hz=>bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
 · apply bin_empty
   simpa only[tray,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end
end Iris71.Geo.Radial.Quintic.Wide
end
namespace Iris71.Geo.Radial.Quintic.Wide
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
variable{q:Tray}{τ t c cut p I₀ R₀:ℕ}
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000
lemma surplus{R:ℤ}{b:ℕ→ℕ→ℕ→ℕ}
  (h:36*(spending q τ t c cut p I₀ R₀ b:ℤ) <
   6*1024^2*R+36*6*1024^2*c*saving q I₀):
  36*(bill q τ t c cut I₀ R₀ (fun i j m=>quoteUnits p (b i j m)) -
   (c:ℚ)*saving q I₀)<(R:ℚ):=by
 have hh:36*(spending q τ t c cut p I₀ R₀ b:ℚ) <
   6*1024^2*(R:ℚ)+36*6*1024^2*c*saving q I₀:=by exact_mod_cast h
 rw[spending_eq] at hh
 linarith only[hh]
end Iris71.Geo.Radial.Quintic.Wide
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
variable{τ₀ c₀ lo hi top fee:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
structure Receipt(q:Tray) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee:ℕ)
  (b:ℕ→ℕ→ℕ→ℕ):Prop where
 tag:0<q.A
 span:0<q.B
 char:q.capW<p7000
 budget:q.A+q.a*(q.capW+q.capW/2)≤p7000
 low:lo≤q.b
 high:q.b≤hi
 active:∀i<I₀,q.b*i<q.B
 endBox:q.capD<5*I₀∨q.capW<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<c₀
 motion:0<c
 ceiling:τ*c₀≤τ₀*c
 cost:p7000*M+2900*p7000*q.b≤fee*100000000000000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut p7000 M top i j m
  (if m<R₀ then b i j m else 0)
 surplus:36*(spending q τ t c cut p7000 I₀ R₀ b:ℤ) <
  6*1024^2*income S q.capD q.capW J (q.A-1) (q.B-1) h+36*6*1024^2*c*saving q I₀
 fringe:c₀=1∧q.capW<τ₀

theorem subset_of_receipt(hor:Orthogonal4 F H)(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate p7000 top)
  (rc:Receipt (tray F A B d₀ w₀) τ (2*h) c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*100000000000000:=by
 have hc:=rc.motion
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine count_subset hor l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
  rc.tag rc.span rc.endBox (fun i j m=>quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
 intro i hi'
 have w:=rc.fringe
 have tab:=of_cells (τ:=τ₀) (c:=1) rc.low rc.high rc.tag rc.budget (rc.active i hi')
   rc.steps (by decide) (by rw[w.1]) hμ hprice' (b i) (rc.cover i hi')
 exact tab.wide w.2 hc hτ rc.char (2*h)
end Iris71.Geo.Radial.Quintic.Wide
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Page
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
open Finset
open scoped Classical
variable{a:Page}{q:Tray}{i j k u v I₀:ℕ}
open Atlas71.Physical.Mixed Atlas71.Physical ProximityPrize.Benchmark
variable{h J S τ c fee:ℕ}
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000
theorem Audit.wideReceipt(ok:a.Audit 0 a.stop v)(hv:v<reject)(fit:a.Within q τ c I₀ fee)
  (hwide:a.c=1∧a.W<a.τ)
  (hs:36*(a.totalSix q τ (2*h) c I₀ v:ℤ) <
   6*1024^2*Atlas71.Physical.Mixed.income S q.capD q.capW J (q.A-1) (q.B-1) h+36*6*1024^2*c*saving q I₀):
  ∃b,Wide.Receipt q τ (2*h) c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b:=by
 obtain⟨b,hb,hc⟩:=ok.afford hv fit.matchesTray fit.bound
 refine⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.endBox,
  fit.steps,fit.motion,fit.ceiling,fit.cost,hc,?_,hwide.1,?_⟩
 swap
 · rw[fit.matchesTray.room];exact hwide.2
 have hh:spending q τ (2*h) c a.cut p7000 I₀ a.length b≤a.totalSix q τ (2*h) c I₀ v:=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end Iris71.Geo.Radial.Quintic.Page
end
namespace Iris71.Geo.Radial.Quintic.Wide
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
structure Book where
 p:Page
 x:Stock
 J:ℕ
 A:ℕ
 al:ℕ
 ah:ℕ
 lo:ℕ
 simple:ℕ
 save:ℕ
 fee:ℕ
 F:ℕ
 tailCount:ℕ
 V:ℕ
 base:ℕ
 rebate:ℕ

namespace Book
def rail(r:Book)(b:ℕ):=min r.p.stop ((r.p.B-1)/b+1)
def panel(r:Book)(a b:ℕ):Tray:=⟨5,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent(h m:ℕ):=47236+h-2*m
def breadth(r:Book)(h:ℕ):=3*(h-r.save)
def full(r:Book):=jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail(r:Book):=r.tailCount*r.A*r.p.B
def margin(r:Book)(h:ℤ):ℤ:=
 let y:ℤ:=r.p.τ+h-r.lo
 let z:ℤ:=r.base+3*(h-r.lo)
 6*1024^2*r.x.bank r.J r.A r.p.B h -
  36*(1024^2*(2*h*r.F+y*r.p.cut*r.full+z*r.tail-6*z*r.rebate)+6*y*p7000*r.V)

def Ready(r:Book):Prop:=
 r.x.D=r.p.D∧r.x.W=r.p.W∧0<r.A∧0<r.p.B∧0<r.p.lo ∧
 r.p.W<p7000∧r.A+r.ah*(r.p.W+r.p.W/2)≤p7000 ∧
 (r.p.D<5*r.p.stop∨r.p.W<r.p.stop∨r.p.B≤r.p.lo*r.p.stop) ∧
 r.base=3*(r.lo-r.save)∧r.p.τ=47236+r.lo-2*r.simple ∧
 0<r.base∧r.base≤3*r.p.τ∧2*r.lo≤r.base ∧
 p7000*r.p.M+2900*p7000*r.p.hi≤r.fee*100000000000000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5526∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178305+r.p.W ∧
 r.V<Page.reject∧0<r.margin (max r.lo (981:ℕ):ℕ)∧0<r.margin r.p.top∧(981:ℕ)<r.p.top
instance (r:Book):Decidable r.Ready:=by unfold Ready;infer_instance

structure Checked(r:Book):Prop where
 stock:r.x.Verified
 audit:r.p.Audit 0 r.p.stop r.V
 drift:Quintic.drift r.p.D r.p.W r.A r.p.B 5 r.al r.p.lo r.p.stop=r.F
 tails:depthTail r.p.D r.p.W=r.tailCount
 ready:r.Ready
 wide:r.p.c=1∧r.p.W<r.p.τ
 paid:3*r.rebate≤SecantCost.tally r.p.D r.p.W r.A r.p.B r.ah r.p.hi r.p.stop

variable{r:Book}{a b h m:ℕ}

theorem interpolate(r:Book)(l t h:ℤ):
  (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t:=by
 unfold margin Stock.bank
 ring

theorem profit(ok:r.Checked)(low:r.lo≤h)(cut:(981:ℕ)≤h)(high:h≤r.p.top):0<r.margin h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩:=ok.ready
 have hl:((max r.lo (981:ℕ):ℕ):ℤ)≤h:=by exact_mod_cast (max_le low cut)
 have ht:(h:ℤ)≤r.p.top:=by exact_mod_cast high
 have hl':((max r.lo (981:ℕ):ℕ):ℤ)<r.p.top:=by omega
 have hm:=interpolate r (max r.lo (981:ℕ):ℕ) r.p.top h
 have hh:0<((r.p.top:ℤ)-((max r.lo (981:ℕ):ℕ):ℤ))*r.margin h:=by
  rw[hm]
  rcases lt_or_eq_of_le hl with h'|h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
     (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
 exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)

theorem drift_le(ok:r.Checked)(ha:r.al≤a)(hb:r.p.lo≤b):
  driftSix (r.panel a b) (r.rail b)≤r.F:=by
 rw[←ok.drift,drift,blocks_eq]
 refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
 unfold driftSix
 apply sum_le_sum
 intro i _
 simp only[boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)

theorem tail_eq(ok:r.Checked)(a b:ℕ):
  tailSix (r.panel a b)=r.tail:=by
 rw[tail,←ok.tails,depthTail,blocks_eq]
 simp only[tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]

end Book
end Iris71.Geo.Radial.Quintic.Wide
namespace Iris71.Geo.Radial.Quintic.Wide.Book
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable{r:Book}{a b h m:ℕ}
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
structure Window(r:Book) (a b h m:ℕ):Prop where
 low:r.lo≤h
 cutoff:(981:ℕ)≤h
 high:h≤r.p.top
 simple:r.simple≤ m
 cap:m≤h
 tags:r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi

theorem fits(ok:r.Checked)(w:r.Window a b h m):Mixed.Fits r.x.S r.p.D r.p.W r.J h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩:=ok.ready
 have low:=w.low
 have high:=w.high
 refine⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
 · apply le_trans _ hh
   unfold Mixed.altitude
   gcongr
 · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase

theorem height(ok:r.Checked)(w:r.Window a b h m):
  2*h≤r.breadth h∧tangent h m≤r.p.τ+(h-r.lo)∧r.breadth h=r.base+3*(h-r.lo) ∧
  tangent h m*r.base≤r.p.τ*r.breadth h:=by
 obtain⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩:=ok.ready
 have low:=w.low
 have hn:=w.simple
 have hy:tangent h m≤r.p.τ+(h-r.lo):=by unfold tangent;omega
 have hz:r.breadth h=r.base+3*(h-r.lo):=by unfold breadth;omega
 refine⟨by omega,hy,hz,?_⟩
 rw[hz]
 linarith only[Nat.mul_le_mul_right r.base hy,Nat.mul_le_mul_right (h-r.lo) hs]

theorem within(ok:r.Checked)(w:r.Window a b h m):
  r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee:=by
 obtain⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩:=ok.ready
 obtain⟨_,ha',hb,hb'⟩:=w.tags
 have hp:0<b:=hlo.trans_le hb
 have hz:=height ok w
 refine⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,by rw[ok.wide.1];decide,
  (by omega),le_trans (Nat.mul_le_mul_left _ (show r.p.c≤r.base from by rw[ok.wide.1];omega)) hz.2.2.2,?_⟩
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
 · intro i hi
   change b*i<r.p.B
   have hu:i≤(r.p.B-1)/b:=by unfold rail at hi;omega
   rw[mul_comm]
   have:=(Nat.le_div_iff_mul_le hp).mp hu
   omega
 · simp only[panel]
   have hh:=Nat.mul_le_mul_right r.p.stop hb
   have he:r.p.B-1<((r.p.B-1)/b+1)*b:=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
   rw[mul_comm _ b] at he
   unfold rail
   rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
   · rw[min_eq_left h];omega
   · rw[min_eq_right h];omega
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2900*p7000) hb') (p7000*r.p.M)) hfee

end
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
theorem cash(ok:r.Checked)(w:r.Window a b h m):
  36*(r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V:ℤ) <
   6*1024^2*Mixed.income r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h +
    36*6*1024^2*r.breadth h*saving (r.panel a b) (r.rail b):=by
 obtain⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=ok.ready
 have hx:=profit ok w.low w.cutoff w.high
 have hs:=Stock.bank_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
 rw[hd,hw] at hs
 have hy:=height ok w
 have low:=w.low
 have hh:(r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V:ℤ) ≤
   1024^2*(2*(h:ℤ)*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
    (r.base+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V:=by
  have h₁:(tangent h m:ℤ)≤r.p.τ+h-(r.lo:ℤ):=by omega
  have h₂:(r.breadth h:ℤ)=r.base+3*((h:ℤ)-r.lo):=by omega
  have h₃:=drift_le ok w.tags.1 w.tags.2.2.1
  have h₄:boxSix (r.panel a b) 0 0=r.full:=by simp[panel,boxSix,full]
  rw[Page.totalSix,h₄,tail_eq ok]
  push_cast
  rw[h₂]
  gcongr
 unfold margin at hx
 dsimp only at hx
 have hb:0<b:=lt_of_lt_of_le ok.ready.2.2.2.2.1 w.tags.2.2.1
 have hsav:3*r.rebate≤3*saving (r.panel a b) (r.rail b):=
  ok.paid.trans (SecantCost.tally_le w.tags.2.1 w.tags.2.2.2 hb)
 have hsav':(r.rebate:ℤ)≤ saving (r.panel a b) (r.rail b):=by omega
 have hsav'':=mul_le_mul_of_nonneg_left hsav' (show(0:ℤ)≤r.breadth h by omega)
 have h₂:(r.breadth h:ℤ)=r.base+3*((h:ℤ)-r.lo):=by omega
 rw[h₂] at hsav'' ⊢
 linarith only[hh,hx,hs,hsav'']

theorem produce(ok:r.Checked)(w:r.Window a b h m):
  ∃f,Receipt (r.panel a b) (tangent h m) (2*h) (r.breadth h) r.x.S r.J h r.p.cut (r.rail b)
   r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩:=ok.ready
 exact ok.audit.wideReceipt hv (within ok w) ok.wide (cash ok w)

end
end Iris71.Geo.Radial.Quintic.Wide.Book
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
/-- A row of the price table, on an inclusive range of tags. -/
def Row(l t s k f A B x y:ℕ):Prop:=
 ∀a b,A≤a→a≤B→x≤b→ b≤y →
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=f∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi

theorem Row.single{r:Book}(ok:r.Checked):
  Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi:=
 fun _ _ ha ha' hb hb'=>⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩

variable{l t s k f A B x y:ℕ}

theorem Row.extend(m:ℕ)(u:Row l t s k f A B x m)(v:Row l t s k f A B (m+1) y):
  Row l t s k f A B x y:=by
 intro a b ha ha' hb hb'
 rcases le_or_gt b m with h|h
 · exact u a b ha ha' hb h
 · exact v a b ha ha' h hb'


def Column(l t s k f g A B:ℕ):Prop:=
 Row l t s k f A B 1 16

def Lane(l t s k:ℕ)(peak:Bool):Prop:=
 Column l t s k (if peak then 730 else 785) (if peak then 980 else 1050) 1 900 ∧
 Column l t s k (if peak then 770 else 830) (if peak then 980 else 1050) 901 3000 ∧
 Column l t s k (if peak then 830 else 870) (if peak then 980 else 1050) 3001 6000 ∧
 Column l t s k (if peak then 919 else 960) (if peak then 980 else 1050) 6001 11000

theorem Column.find{g:ℕ}(c:Column l t s k f g A B){a b:ℕ}(ha:A≤a)(ha':a≤B)
  (hb:0<b)(hb':b≤16):
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=(if 80<b then g else f)∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 rw[if_neg (show ¬ 80<b by omega)]
 exact c a b ha ha' hb hb'

theorem Lane.find{peak:Bool}(u:Lane l t s k peak){a b:ℕ}
  (ha:0<a)(ha':a≤11000)(hb:0<b)(hb':b≤16):
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=Quintic.Catalog.charge peak a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold Quintic.Catalog.charge
 by_cases h:a≤900
 · simp only[if_pos h]
   exact Column.find u.1 ha h hb hb'
 simp only[if_neg h]
 by_cases j:a≤3000
 · simp only[if_pos j]
   exact Column.find u.2.1 (by omega) j hb hb'
 simp only[if_neg j]
 by_cases k':a≤6000
 · simp only[if_pos k']
   exact Column.find u.2.2.1 (by omega) k' hb hb'
 simp only[if_neg k']
 exact Column.find u.2.2.2 (by omega) ha' hb hb'

end Iris71.Geo.Radial.Quintic.Wide.Catalog
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
variable{book:Book}{m:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem Book.label_bound(hor:Orthogonal4 F H)(ok:book.Checked)(win:book.Window (planeA F) (planeB F) h m)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
  (l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hprice':μ≤rate p7000 book.p.top):
  Γ.card<book.fee*100000000000000:=by
 obtain⟨b,hb'⟩:=Book.produce ok win
 have hf:tray F book.A book.p.B book.p.D book.p.W=book.panel (planeA F) (planeB F):=by
  simp only[tray,hx,hy,Book.panel]
 rw[←hf] at hb'
 exact subset_of_receipt hor l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
  (Book.fits ok win) (Book.height ok win).1 b hprice' hb'
end Iris71.Geo.Radial.Quintic.Wide
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}{peak:Bool}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
theorem Lane.price(hor:Orthogonal4 F H)(u:Lane l t j k peak)(cutoff:(981:ℕ)≤h)
  (hl:l≤h)(hu:h≤t)(hm:j≤ m)(hm':m≤h)(hk:3*k+m≤h)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(hb':planeB F≤16)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47236+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<Quintic.Catalog.charge peak (planeA F) (planeB F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=u.find ha ha' hb hb'
 have win:b.Window (planeA F) (planeB F) h m:=⟨by omega,cutoff,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h):=by
  unfold Book.tangent Book.breadth
  apply lif<;>omega
 rw[←h₄]
 apply Book.label_bound hor hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
 apply hw.trans
 have hprice:=n4b1 hi
 unfold rate
 gcongr


end Iris71.Geo.Radial.Quintic.Wide.Catalog
end
noncomputable section
namespace Iris71.Geo.Radial
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Flow Ruling
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
namespace Quintic
variable{F:R}{H:Raw}{G:Root F}{a b:ℕ}
theorem rational_graph_witness[Fact (Irreducible (plane F))]
  (law:Law F (jetH H) (topH H) (botH H) G)(hf:F∣includeRaw H)(hh:Flow.Fits H 5 1 a b):
  ∃L T den num:V₃,Data F H G a b L T den num ∧
   includeRaw H=rename baseSlots L*MvPolynomial.X 1+rename baseSlots (-T) ∧
   L∣den*T^2*pderiv 0 L:=by
 obtain⟨L,T,h,hl,ht⟩:=split_linear (dims_raw hh)
 have h':Flow.Fits (pderivX H) 5 1 a b:=fun e he=>hh e (support_pderivX_subset _ he)
 obtain⟨U,W,hs,hu,hw⟩:=split_linear (dims_raw h')
 have hr:=eq_root hf h
 have hn:=numerator_eval h hs hr
 have hb:=bottom_eq h
 have hd:=law.bottom_ne
 rw[hb,residue_base] at hd
 have hm:(2:V₃)*L≠0:=by intro hz;rw[hz,map_zero] at hd;contradiction
 have hL:=right_ne_zero_of_mul hm
 have hnum:=numerator_bound hl ht hu hw
 obtain⟨den,num,g,hcop,hden,hN⟩:=
  UniqueFactorizationMonoid.exists_reduced_factors _ hm (numerator L T U W)
 have hgd:g*den≠0:=by rwa[hden]
 have hg:=left_ne_zero_of_mul hgd
 have hde:=right_ne_zero_of_mul hgd
 have hhg (x:Fin 3):degreeOf x g+degreeOf x den=degreeOf x L:=by
  rw[←degreeOf_mul_eq hg hde,hden,degreeOf_mul_eq (left_ne_zero_of_mul hm) hL,
   show(2:V₃)=C (2:Ω) by rw[map_ofNat],degreeOf_C,zero_add]
 refine⟨L,-T,den,num,?_,by rw[neg_neg];exact h,cleared_derivative L T U W g den num hden hN⟩
 refine⟨hL,hde,hcop,hr,?_,?_,hl,fun x=>by rw[degreeOf_neg];exact ht x,?_,?_⟩
 · have hbal:=law.balance.equation
   rw[hb,residue_base] at hbal
   have h₀:inject F L≠0:=inject_ne hL
   have h₁:inject F den≠0:=inject_ne hde
   have h₂:inject F g≠0:=inject_ne hg
   rw[map_div₀]
   change (inject F L^2)⁻¹*(inject F num/inject F den)=G
   apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
   rw[mul_inv_cancel_left₀ (pow_ne_zero _ h₀),div_eq_iff h₁]
   apply mul_left_cancel₀ h₂
   rw[←map_mul,hN,hn,neg_mul_eq_mul_neg,←hbal,←hden,map_mul]
   ring
 · intro z hz
   have hactive:=hz.active
   rw[hb,eval_base,←hden,map_mul] at hactive
   exact right_ne_zero_of_mul hactive
 · intro x
   have:=hhg x
   have:=hl x
   omega
 intro x
 by_cases he:num=0
 · simp[he]
 have hh':=hnum x
 rw[←hN,degreeOf_mul_eq hg he] at hh'
 have:=hhg x
 omega

end Quintic
end Iris71.Geo.Radial
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Flow
open Koala29.Contact Koala29.Contact.Rational
section
open scoped Polynomial Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable{P:Ideal R}{F:R}{H:Flow.Raw}{G:Root F}
 [Fact (Irreducible (plane F))]
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
theorem Data.classify{L T den num:V₃}{a b:ℕ}{k:Type} [Field k]{φ:Polynomial k →+* Ω}
  {f:Koala29.Contact.Global k}{w:Ω}
  (g:Data F H G a b L T den num)
  (hlin:includeRaw H=rename baseSlots L*MvPolynomial.X 1+rename baseSlots (-T))
  (hdv:L∣den*T^2*pderiv 0 L)
  (hsmall:degreeOf 0 den≤2)
  (graph:InGraph P F H)
  (hφ:Function.Injective φ)
  (hprime:Prime f)(hz:degreeOf 2 f=1)
  (hw:w≠0)(htr:transfer φ f=MvPolynomial.C w*F):
  SmallFactors (bi k (Koala29.Contact.layer 1 f)):=by
 obtain⟨u,hu,he⟩:=graph.lift.proportional graph.proportional
 exact classify_linear (coeffEmbed_inj φ hφ)
  (fun n hn hn'=>Flow.nat_ne hn (by unfold p7000;omega))
  hw hu htr he hlin (bi_transfer φ hz) (relation hprime hz)
  g.lead g.live hdv (g.lead_bound 0) hsmall
end
section
open scoped Classical
variable{P:Ideal R}{F:R}{H:Flow.Raw}{d:ℕ}
set_option maxHeartbeats 1700000
theorem factors_of_narrow{k:Type} [Field k]{φ:Polynomial k →+* Ω}
  {f:Koala29.Contact.Global k}{w:Ω}
  (hor:¬ Wide.Orthogonal F H)(l:PlaneLaw P F d)(graph:InGraph P F H)
  (hx:planeX F=5)(hy:planeY F=1)
  (hφ:Function.Injective φ)(hprime:Prime f)(hz:degreeOf 2 f=1)
  (hw:w≠0)(htr:transfer φ f=MvPolynomial.C w*F):
  SmallFactors (bi k (Koala29.Contact.layer 1 f)):=by
 obtain⟨G,law⟩:=make_law l graph (by omega)
 letI:Fact (Irreducible (plane F)):=⟨law.irred⟩
 have h:=graph.lift.fits law.free
 rw[hx,hy] at h
 obtain⟨L,T,den,num,g,hlin,hdv⟩:=rational_graph_witness law graph.proportional h
 have hsmall:degreeOf 0 den≤2:=by
  by_contra! hbad
  exact hor ⟨G,law,L,T,den,num,g,hbad⟩
 exact g.classify hlin hdv hsmall graph hφ hprime hz hw htr
end
end Iris71.Geo.Radial.Quintic
end

set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open Iris71.Geo.Radial.Interp Koala29.Contact
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h:ℕ}{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}

theorem small_price(hor:¬ Orthogonal F H)(cutoff:981≤h)(hu:h≤1211)
  (hx:planeX F=5)(hy:planeY F=1)
  (ha':planeA F≤11000)(hb':planeB F≤80)(on₀:On g s P Γ)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)
  (agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P):
  Γ.card<730*100000000000000:=by
 obtain⟨c,hc,hprop⟩:=graph.lift.proportional graph.proportional
 obtain⟨f₀,hprime,⟨w,hw,htr⟩,hz,h₃,h₄,hq,hon⟩:=
  Interp.descend (H:=H) law hy on₀ hc hprop
 have hsmall:=factors_of_narrow hor law graph hx hy includePoly_injective hprime hz hw htr
 rw[hx] at hq
 let m:=B₀.natDegree-a
 have hl:968≤ m:=by unfold m;omega
 have hu':m≤1211:=by unfold m;omega
 have heq:a+m=B₀.natDegree:=by unfold m;omega
 have hm:m<K1.p:=hu'.trans_lt (show 1211<K1.p by decide)
 obtain⟨D,hn,hg,hh⟩:=sites_available (h:=m) ch agree hm (by omega) heq.ge
 let z:=poleSites D hm hn r
 let k:=131071+m
 have hf:=altitude_floor hz hq k (by unfold k;omega)
 let x:=altitude k f₀-(5*k-1)
 have hX:altitude (131071+m) f₀=5*(131071+m)-1+x:=(Nat.add_sub_of_le hf).symm
 letI:NeZero (2:K1_14.L):=⟨by
  intro h2
  have h2':=(CharP.cast_eq_zero_iff K1_14.L K1.p 2).mp (by simpa using h2)
  exact(show ¬ K1.p∣2 by decide) h2'⟩
 have order:=z.quintic hl hu' hprime hz hq hX hsmall
 have bound:=Q5.n2rz z hl hu' hprime hz hq (h₃.trans_le ha') (h₄.trans_le hb')
  hX.ge order includePoly includePoly_injective Γ (fun t=>K1_14.liftPoly (g t))
  (centered s) (fun t ht=>hg t (hs ht)) hon (fun t ht=>hh t (hs ht))
  (quote_from_chord ch agree heq hl hu' hs) (weight_nn72 m) (cap_weight hu')
 exact lt_of_le_of_lt (Nat.le_add_right _ _) bound

end Iris71.Geo.Radial.Quintic.Wide.Catalog
end

section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
noncomputable section
namespace Koala29.Contact
open Finset MvPolynomial
open scoped Classical
variable{K I J R E τ:Type} [Field K][Infinite K][Field E][Fintype I][Fintype J][Fintype R]
variable{F:Global K}{h x:ℕ}

namespace Q5

theorem bill1{a b:ℕ}(ha:a≤11000)(hb:b≤2):
  1065353215+33*a<2130706433 ∧
  2305*(1065353215+33*a+2130706433*(12122+33*b))+256+2130706433*2900*b <
   600*100000000000000:=by omega


end Q5
end Koala29.Contact
end

set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open Iris71.Geo.Radial.Interp Koala29.Contact
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h:ℕ}{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}


end Iris71.Geo.Radial.Quintic.Wide.Catalog
end
end
