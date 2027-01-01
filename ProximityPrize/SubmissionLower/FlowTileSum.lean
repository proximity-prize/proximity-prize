import ProximityPrize.SubmissionLower.Sky022
import ProximityPrize.SubmissionLower.Sky028
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasSchedule71 -/
noncomputable section
namespace Atlas71.Physical
set_option backward.isDefEq.respectTransparency false
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7054.Contact (specialize mixed seed_comm src)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_13 (OrderAt)
open K1_14 (L liftPoly)
open K1 (K)
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
section
open Iris71.Geo (physicalPoint slots point Ω)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{h i m a b:ℕ}{U:Submodule L Source2}{P:Source2}
variable{g:Decoders}{t:Finset K}{w z:K}{d:Fin 5 →₀ ℕ}
open Module
def limits:Fin 2→ℕ:= ![3611999,277199]
def marks5(g:Decoders)(w:K)(t:Finset K):=point g w '' (t:Set K)
structure Scale(h a b:ℕ):Prop where
 low:980≤h
 high:h≤5433
 pos:0<b
 heavy:b<a
 cover:b*(45478+h)≤3*h*a
theorem scale_first(lo:980≤h)(hi:h≤5433):Scale h 15803 1000:=
 ⟨lo,hi,by decide,by decide,by omega⟩
theorem scale_second(lo:1515≤h)(hi:h≤5433):Scale h 404 27:=
 ⟨by omega,hi,by decide,by decide,by omega⟩
def weights(h a b:ℕ):=loadWeights (3*h*a) (3*h*b)
theorem Scale.dominates(s:Scale h a b)(j:Fin 5):
  b*loadWeights (45478+h) (3*h) j≤weights h a b j:=by
 fin_cases j<;>simp[weights,loadWeights]<;>first | exact s.cover | exact(mul_comm _ _).le
theorem Scale.le(s:Scale h a b)(j:Fin 5):3*h*b≤weights h a b j:=by
 fin_cases j<;>simp[weights,loadWeights]<;>exact Nat.mul_le_mul_left _ s.heavy.le
theorem Scale.positive(s:Scale h a b)(j:Fin 5):0<weights h a b j:=by
 have:=s.pos
 have:=s.low
 exact lt_of_lt_of_le (by positivity) (s.le j)
def Scale.net(s:Scale h a b)(g:Decoders)(w:K)(t:Finset K):Net Ω (Fin 5):=
 filtration slots limits (marks5 g w t) (b*horizon h) s.positive
theorem Scale.valid(s:Scale h a b):(s.net g w t).Valid p7000:=by
 intro j
 have hq:horizon h≤p7000*(3*h):=by
  have:=s.low
  unfold horizon
  change _≤2130706433*(3*h)
  omega
 refine le_trans ?_ (Nat.mul_le_mul_left p7000 (s.le j))
 change b*horizon h≤_
 rw[mul_comm b,mul_assoc p7000 _ b |>.symm]
 exact Nat.mul_le_mul_right b hq
theorem Scale.sample(s:Scale h a b)(hz:z∈t):
  (s.net g w t).top (RingHom.ker (aeval (R:=Ω) (point g w z)))=0:=
 sample_top slots limits (marks5 g w t) ⟨z,hz,rfl⟩ (b*horizon h) s.positive
theorem Supply.rank_at(s:Supply g w t h U)(r:Scale h a b)
  (hi:i<horizon h):
  drop U h i≤finrank Ω ((r.net g w t).V (b*(i+1))):=by
 obtain⟨p,hp,li⟩:=choose_layer (U:=U) hi
 refine sections_rank slots limits (marks5 g w t) MonomialOrder.lex _ (entry ∘ p)
  (entry_independent li) (fun j=>entry_box (hp j)) ?_
 rintro j _ ⟨z,hz,rfl⟩
 exact⟨physicalPoint g w z,rfl,(s.level_order hi (hp j) hz).raise b r.dominates⟩
end
/- AtlasFrames71 -/
section
open Iris71.Geo (physicalPoint slots point Ω slotsT slotsS System R Generic)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{h i m a b:ℕ}{U:Submodule L Source2}{P:Source2}
variable{g:Decoders}{t:Finset K}{w z:K}{d:Fin 5 →₀ ℕ}
open Module
def threeSlots:(Fin 3 ⊕ Fin 0) ≃ Fin 3:=finSumFinEquiv
def fourSlots:(Fin 3 ⊕ Fin 1) ≃ Fin 4:=finSumFinEquiv
def orderBoth:(Fin 0 ⊕ Fin 2) ≃ Fin 2:=finSumFinEquiv
def orderT:(Fin 1 ⊕ Fin 1) ≃ Fin 2:=finSumFinEquiv
def orderS:(Fin 1 ⊕ Fin 1) ≃ Fin 2:=orderT.trans (Equiv.swap 0 1)
theorem alignBoth:Aligned slots threeSlots slots orderBoth:=
 ⟨by intro j;fin_cases j<;>rfl,fun j=>Fin.elim0 j,by intro j;fin_cases j<;>rfl⟩
theorem alignT:Aligned slots fourSlots slotsT orderT:=
 ⟨by intro j;fin_cases j<;>rfl,by intro j;fin_cases j;rfl,by intro j;fin_cases j;rfl⟩
theorem alignS:Aligned slots fourSlots slotsS orderS:=
 ⟨by intro j;fin_cases j<;>rfl,by intro j;fin_cases j;rfl,by intro j;fin_cases j;rfl⟩
abbrev full(r:Scale h a b) (g:Decoders) (w:K) (t:Finset K) (i:ℕ):=
 sections slots limits (marks5 g w t) (weights h a b) (b*(i+1))
theorem Supply.bound_at(s:Supply g w t h U)(r:Scale h a b)(hi:i<horizon h):
  levelRank U h i≤6*(finrank Ω (full r g w t i):ℚ) /
   (92151602049024 * ∏j,((limits j:ℚ)+1)):=by
 have hx:(92151602049024 * ∏j,((limits j:ℚ)+1))=(denominator:ℚ):=by
  norm_num[limits,Fin.prod_univ_two,denominator]
 rw[hx,levelRank]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.rank_at r hi)) (by norm_num)
theorem Supply.five(s:Supply g w t h U)(r:Scale h a b)(hi:i<horizon h)
  (hr:0<levelRank U h i):
  ∃d,LayerData slots limits (full r g w t i) 5 (levelRank U h i) d:=by
 have hv:=s.bound_at r hi
 refine data_exists MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) ?_ hv
 intro hz
 rw[hz,finrank_bot,Nat.cast_zero,mul_zero,zero_div] at hv
 exact not_lt_of_ge hv hr
theorem Supply.three(s:Supply g w t h U)(r:Scale h a b)(hi:i<horizon h)
  (hr:0<levelRank U h i):
  ∃d,LayerData threeSlots (rest orderBoth limits)
   (liftSystem (Generic 2) (generic slots Ω) (full r g w t i)) 3 (levelRank U h i) d:=
 alignBoth.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (s.bound_at r hi)
theorem Supply.fourS(s:Supply g w t h U)(r:Scale h a b)(hi:i<horizon h)
  (hr:0<levelRank U h i):
  ∃d,LayerData fourSlots (rest orderS limits)
   (liftSystem (Generic 1) (generic slotsS Ω) (full r g w t i)) 4 (levelRank U h i) d:=
 alignS.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (s.bound_at r hi)
theorem Supply.fourT(s:Supply g w t h U)(r:Scale h a b)(hi:i<horizon h)
  (hr:0<levelRank U h i):
  ∃d,LayerData fourSlots (rest orderT limits)
   (liftSystem (Generic 1) (generic slotsT Ω) (full r g w t i)) 4 (levelRank U h i) d:=
 alignT.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (s.bound_at r hi)
end
end Atlas71.Physical
end
noncomputable section
namespace Atlas71.Multi
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
/- AtlasPay71 -/
section
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable[Fintype σ]{N:Net K σ}
variable[Finite τ]{n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
variable{D:Submodule F (MvPolynomial τ F)}{S:List (Ideal (MvPolynomial τ F))} [Infinite F]
variable{ι:Type}{U:Finset ι}{J':ι→Ideal (MvPolynomial τ F)}{m:ι→ℕ}{v:ι→ℚ}
theorem Probe.prime(P:Probe N π J n b):J.IsPrime:=P.center ▸ P.T.prime
theorem Probe.squared(P:Probe N π J (n+2) b)(hd:dim J=n)
  (hS:Removed (discount (enlarge (liftSystem F π (N.V t))) x) n S)
  (ht:t≤N.T)(hf:f≠0)(he:π f=x*y):
  ((t-N.top (J.comap π)-van N (J.comap π) f:ℕ):ℚ)^2 ≤
   (S.map (P.T.mass n)).sum:=by
 let l:=t-N.top (J.comap π)-van N (J.comap π) f
 have ho:=P.removed t ht x y f he hf
 by_cases hl:0<l
 · have h:=hS.localTest P.T (by rw[P.center,hd])
    (by rw[P.center];exact Ideal.span_le.mpr fun g hg=>P.vanish _ _ (ho g hg) hl) l ho
   rwa[P.initial,mul_one] at h
 · change ((l:ℚ)^2)≤_
   rw[Nat.eq_zero_of_not_pos hl,Nat.cast_zero,zero_pow (by decide)]
   apply List.sum_nonneg
   intro q hq
   obtain⟨Q,hh,rfl⟩:=List.mem_map.mp hq
   exact P.T.nonneg (hS.has Q hh).2.2.le
theorem paid_squares
  (hD:Good D)(hd:∀i∈U,dim (J' i)=n)
  (hj:Set.InjOn J' U)
  (P:∀i,Probe N π (J' i) (n+2) (m i))
  (hw:∀i∈U,0≤v i)(hm:∀i∈U,v i*m i≤deg (J' i) D)
  (hS:Removed (discount (enlarge (liftSystem F π (N.V t))) x) n S)
  (ht:t≤N.T)(hf:f≠0)(he:π f=x*y):
  (∑i∈U,v i*((t-N.top ((J' i).comap π)-van N ((J' i).comap π) f:ℕ):ℚ)^2) ≤
   fee D S:=by
 refine collect (T:=fun i=>(P i).T) (v:=v) (n:=n) hD
  (fun Q hQ=>⟨(hS.has Q hQ).1,(hS.has Q hQ).2.2⟩) ?_ ?_ ?_ ?_
 · intro i hi;rw[(P i).center,hd i hi]
 · intro i hi j hk he
   change (P i).T.center=(P j).T.center at he
   rw[(P i).center,(P j).center] at he
   exact hj hi hk he
 · intro i hi
   rw[(P i).center]
   have hb:=(P i).bound
   rw[hd i hi] at hb
   exact(mul_le_mul_of_nonneg_left hb (hw i hi)).trans (hm i hi)
 · exact fun i hi=>mul_le_mul_of_nonneg_left
    ((P i).squared (hd i hi) hS ht hf he) (hw i hi)
end
section
open Finset Koala73.Geometry
open scoped Classical
variable{σ K ι:Type} [Field K][Finite σ][Infinite K]
local notation "A" => MvPolynomial σ K
variable{I J P:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}
variable{n m r j t:ℕ}{S:List (Ideal (MvPolynomial σ K))}
variable{U:Finset ι}{T:ι→JetTest σ K}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
/- AtlasCascade71 -/
section
def spreadCost(U:Finset ι)(T:ι→JetTest σ K)(v:ℕ→ι→ℚ)(j:ℕ)(P:Ideal A):=
 ∑i∈U,v j i*(T i).mass j P
structure Cascade(D:Submodule K A) (U:Finset ι) (T:ι→JetTest σ K)
  (v:ℕ→ι→ℚ)(n:ℕ):Prop where
 good:Good D
 nonneg:∀j≤n, ∀i∈U,0≤v j i
 nested:∀i∈U, ∀k∈U,(T i).center≤(T k).center→i=k
 single:∀i∈U,let j:=dim (T i).center
  v j i*(T i).mass j (T i).center≤deg (T i).center D
 choose:∀j<n, ∀P:Ideal A,P.IsPrime→dim P=j+1→(∃i∈U,P<(T i).center) →
  ∃x∈D,x∉P∧ ∀i∈U,P<(T i).center →
   ∃t:ℕ,(T i).order x t∧v (j+1) i≤v j i*t
omit [Infinite K] in
theorem Cascade.list(_h:Cascade D U T v n)
  (hS:∀Q∈S,Q.IsPrime∧dim Q=j)(_hj:j≤n)
  (h₀:∀Q:Ideal A,Q.IsPrime→dim Q=j→spreadCost U T v j Q≤deg Q D):
  (∑i∈U,v j i*(S.map ((T i).mass j)).sum)≤fee D S:=
 list_bound (g:=fun P=>deg P D) (m:=fun i=>(T i).mass j) fun Q hQ=>
  h₀ Q (hS Q hQ).1 (hS Q hQ).2
theorem Cascade.bound(h:Cascade D U T v n)(hj:j≤n)
  (hp:P.IsPrime)(hd:dim P=j):spreadCost U T v j P≤deg P D:=by
 induction j generalizing P
 all_goals
  by_cases hx:∃i∈U,(T i).center=P
  · obtain⟨i,hi,rfl⟩:=hx
    rw[spreadCost,sum_eq_single_of_mem i hi]
    · simpa[hd] using h.single i hi
    intro k hk hn
    have he:¬ (T i).center≤(T k).center:=fun ht=>hn (h.nested i hi k hk ht).symm
    rw[(T k).away he,mul_zero]
  by_cases hi:∃i∈U,P<(T i).center
  rotate_left
  · rw[spreadCost,sum_eq_zero]
    · exact deg_nonneg h.good _
    intro i hu
    have he:¬ P≤(T i).center:=by
     intro hl
     rcases hl.eq_or_lt with he|he
     · exact hx ⟨i,hu,he.symm⟩
     exact hi ⟨i,hu,he⟩
    rw[(T i).away he,mul_zero]
 next=>
  obtain⟨i,_,hi⟩:=hi
  have:=dim_strict hp hi (T i).prime.ne_top
  omega
 next j ih=>
  obtain⟨x,hx',hx₀,hs⟩:=h.choose j hj P hp hd hi
  obtain⟨S,hS⟩:=proper_cut hp hx₀ hd
  have hu:=hS.globals (List.replicate j D) D (ProperList.replicate h.good j)
   (by simp) h.good hx'
  rw[←fee_eq (fun Q hQ=>(hS.has Q hQ).2.2.2)] at hu
  have hh:fee D S≤deg P D:=by rw[deg,hd,List.replicate_succ];exact hu
  have hc:=h.list (S:=S) (fun Q hQ=>⟨(hS.has Q hQ).1,(hS.has Q hQ).2.2.2⟩)
   (by omega) (fun Q hQ hQ'=>ih (by omega) hQ hQ')
  apply le_trans _ (hc.trans hh)
  apply sum_le_sum
  intro i hU
  by_cases he:P≤(T i).center
  · obtain⟨t,ht,hv⟩:=hs i hU (lt_of_le_of_ne he (fun h=>hx ⟨i,hU,h.symm⟩))
    calc
     _≤v j i*t*(T i).mass (j+1) P:=
      mul_le_mul_of_nonneg_right hv ((T i).nonneg hd.le)
     _≤_:=by
      rw[mul_assoc]
      exact mul_le_mul_of_nonneg_left (hS.germs _ _ ht) (h.nonneg _ (by omega) i hU)
  rw[(T i).away he,mul_zero]
  apply mul_nonneg (h.nonneg _ (by omega) i hU)
  apply List.sum_nonneg
  intro q hq
  obtain⟨Q,hQ,rfl⟩:=List.mem_map.mp hq
  exact(T i).nonneg (hS.has Q hQ).2.2.2.le
end
/- AtlasFlow71 -/
section
def reserve(b:ℕ→ℚ):ℕ→(ℕ→ℕ)→ℚ
| 0,_=>0
| n+1,d=>b n*((d 0:ℚ)-(d 1:ℚ))+reserve b n (fun i=>d (i+1))
structure Flow(D E:Submodule K A) (U:Finset ι) (T:ι→JetTest σ K)
  (v:ℕ→ι→ℚ)(c b:ℕ→ℚ)(n:ℕ):Prop extends Cascade D U T v n where
 sub:E≤D
 scale:∀j≤n,0≤c j
 price:∀j<n,0≤b j
 through:∀i∈U, ∀x∈E,x∈(T i).center
 level:∀j<n, ∀i∈U,dim (T i).center≤j →
  ∃t:ℕ,(∀x∈E,(T i).order x t)∧c (j+1)*v (j+1) i≤c j*v j i*t
 incident:∀j<n, ∀P:Ideal A,P.IsPrime→dim P=j→hull E≤P →
  (∃i∈U,P≤(T i).center)→c j≤b j
theorem Flow.fee_le(h:Flow D E U T v c b n)(hj:j<n)
  (hs:∀P∈S,P.IsPrime∧dim P=j∧hull E≤P):
  (∑i∈U,c j*v j i*(S.map ((T i).mass j)).sum)≤b j*fee D S:=by
 have he:b j*fee D S=(S.map (fun P=>b j*deg P D)).sum:=by
  simp[fee,List.sum_map_mul_left]
 rw[he]
 apply list_bound (m:=fun i=>(T i).mass j)
 intro P hP
 obtain⟨hp,hd,hx⟩:=hs P hP
 by_cases hi:∃i∈U,P≤(T i).center
 · have hu:=h.toCascade.bound hj.le hp hd
   have hl:=h.incident _ hj P hp hd hx hi
   calc
    _=c j*spreadCost U T v j P:=by simp only[spreadCost,mul_sum,mul_assoc]
    _≤c j*deg P D:=mul_le_mul_of_nonneg_left hu (h.scale j hj.le)
    _≤_:=mul_le_mul_of_nonneg_right hl (deg_nonneg h.good _)
 rw[sum_eq_zero]
 · exact mul_nonneg (h.price j hj) (deg_nonneg h.good _)
 intro i hi'
 rw[(T i).away (fun h=>hi ⟨i,hi',h⟩),mul_zero]
theorem Flow.zero(h:Flow D E U T v c b n)(p:Stage D E I j d)
  (i:ι)(hi:i∈U)(hd:j≤dim (T i).center):(T i).mass j I=0:=by
 obtain⟨x,hx,hn⟩:=p.free
 exact hn.mass_zero _ (h.through i hi _ hx) p.dim_le hd
theorem Flow.piece(h:Flow D E U T v c b n)(p:Stage D E I (j+1) d)
  (hj:j<n)(s:OrbitStep D E I J j S)(i:ι)(hi:i∈U):
  c (j+1)*v (j+1) i*(T i).mass (j+1) I ≤
  c j*v j i*(S.map ((T i).mass j)).sum+c j*v j i*(T i).mass j J:=by
 have hv:=mul_nonneg (h.scale j hj.le) (h.nonneg j hj.le i hi)
 rw[←mul_add]
 rcases lt_or_ge j (dim (T i).center) with hd|hd
 · rw[h.zero p i hi hd,mul_zero]
   apply mul_nonneg hv
   refine add_nonneg (List.sum_nonneg ?_) ((T i).nonneg s.dim_le)
   intro q hq
   obtain⟨Q,hQ,rfl⟩:=List.mem_map.mp hq
   exact(T i).nonneg (s.has Q hQ).2.2.2.le
 obtain⟨t,ht,hv'⟩:=h.level j hj i hi hd
 apply le_trans (mul_le_mul_of_nonneg_right hv' ((T i).nonneg p.dim_le))
 rw[mul_assoc]
 exact mul_le_mul_of_nonneg_left (s.germs _ _ ht) hv
theorem Flow.bound(h:Flow D E U T v c b n)(p:Stage D E I j d)(hj:j≤n):
  c j*spreadCost U T v j I≤reserve b j d:=by
 induction j generalizing I d with
 | zero=>
  rw[spreadCost,sum_eq_zero,mul_zero,reserve]
  intro i hi;rw[h.zero p i hi (Nat.zero_le _),mul_zero]
 | succ j ih=>
  obtain⟨J,S,hs,p'⟩:=p.next
  have h₁:=h.fee_le (S:=S) hj (fun P hP=>
   ⟨(hs.has _ hP).1,(hs.has _ hP).2.2.2,(hs.has _ hP).2.2.1⟩)
  have h₂:=h₁.trans (mul_le_mul_of_nonneg_left (p.budget hs h.sub) (h.price _ hj))
  have h₃:=ih p' (by omega)
  have hu:=sum_le_sum (h.piece p hj hs)
  rw[sum_add_distrib] at hu
  rw[reserve]
  simp only[spreadCost,mul_sum,←mul_assoc] at h₃ ⊢
  exact hu.trans (add_le_add h₂ h₃)
end
/- AtlasStream71 -/
section
variable{Λ W:ℚ}
def stream(b:ℕ→ℚ):ℕ→(ℕ→ℚ)→ℚ
| 0,_=>0
| n+1,d=>b n*(d 0-d 1)+stream b n (fun i=>d (i+1))
theorem reserve_div(b:ℕ→ℚ)(n:ℕ)(d:ℕ→ℕ)(w:ℚ):
  reserve b n d/w=stream b n (fun i=>(d i:ℚ)/w):=by
 induction n generalizing d with
 | zero=>rw[reserve,stream,zero_div]
 | succ n ih=>
  rw[reserve,stream,add_div,ih,mul_div_assoc,sub_div]
def scaledCash(n:ℕ)(Λ W:ℚ)(v:ℕ→ι→ℚ)(j:ℕ)(i:ι):=
 v j i*W/Λ^(n-j)
theorem scaled_transfer(hΛ:0<Λ)(hW:0≤W)
  (hj:j<n){a z:ℚ}{i:ι}
  (hc:z*v (j+1) i≤a*v j i*(t/Λ)):
  z*scaledCash n Λ W v (j+1) i≤a*scaledCash n Λ W v j i*t:=by
 rw[scaledCash,scaledCash,show n-j=(n-(j+1))+1 by omega,pow_succ]
 have ht:=mul_le_mul_of_nonneg_right hc (div_nonneg hW (pow_pos hΛ (n-(j+1))).le)
 convert ht using 1<;>ring
theorem Flow.stream_cost(h:Flow D E U T (scaledCash n Λ (d 0) v) c b n)
  (p:Stage D E ⊥ n d)(hc:c n=1)(ht:∀i∈U,(T i).mass n ⊥ = 1):
  ∑i∈U,v n i≤ stream b n (ratio d):=by
 have hh:=h.bound p le_rfl
 rw[hc,one_mul,spreadCost] at hh
 simp only[scaledCash,Nat.sub_self,pow_zero,div_one] at hh
 unfold ratio
 rw[←reserve_div]
 apply(le_div_iff₀ (by exact_mod_cast p.positive 0 (Nat.zero_le _))).mpr
 rw[sum_mul]
 apply le_trans _ hh
 apply sum_le_sum
 intro i hi
 rw[ht _ hi,mul_one]
end
end
/- AtlasClip71 -/
section
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable[Fintype σ]{N:Net K σ}
variable[Finite τ]{n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
def Net.clip(N:Net K σ)(c:ℕ)(hc:0<c):Net K σ where
 T:=0
 w i:=min (N.w i) c
 V _:= ⊤
 initial:=Submodule.mem_top
 nested:=fun _ _ _=>le_rfl
 derive:=fun _ _ _ _=>Submodule.mem_top
 bound:=fun i=>lt_min (N.bound i) hc
theorem Net.clipped(N:Net K σ)(hc:0<c)(hf:f≠0):
  min (van N I f) c≤van (N.clip c hc) I f:=by
 by_cases hi:I.IsPrime
 case neg=>simp[van,hi]
 rw[van_eq _ hi,van_eq _ hi,orderAt_iff hf]
 intro d hd
 have hh:=((orderAt_iff (δ:=geomPoint I) (w:=N.w) hf).mp le_rfl) _ hd
 by_cases h:∃i∈d.support,c≤N.w i
 · obtain⟨i,hi,he⟩:=h
   refine(min_le_right _ _).trans ?_
   rw[Finsupp.weight_eq_sum]
   refine le_trans ?_ (single_le_sum (f:=fun j=>d j•(N.clip c hc).w j)
    (fun _ _=>Nat.zero_le _) (mem_univ i))
   rw[smul_eq_mul,show(N.clip c hc).w i=c from min_eq_right he]
   exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
 push Not at h
 have he:Finsupp.weight (N.clip c hc).w d=Finsupp.weight N.w d:=by
  simp only[Finsupp.weight_apply,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw[show(N.clip c hc).w i=N.w i from min_eq_left (h _ hi).le]
 rw[he]
 exact(min_le_left _ _).trans hh
theorem probe_one[IsAlgClosed K][Fact p.Prime][CharP K p]
  (hπ:Restriction π)(hj:J.IsPrime)(ha:N.Valid p)
  (hf:f∈J.comap π){i:σ}(hi:pderiv i f∉J.comap π)
  (hb:∀j,N.w j≤c)(hd:dim (J.comap π)+2=Fintype.card σ)
  (hn:dim J+r=dim (J.comap π))(hn':Fintype.card σ=n+r):
  Nonempty (Probe N π J n (N.w i*c)):=by
 have he:(univ.erase i).card=Fintype.card σ-1:=by simp
 refine get_probe (u:=univ.erase i) hπ hj ha ?_ (fun j _=>hb j) (by omega) hn hn' ?_
 · letI:=hj.comap π
   apply solves_one (f:=f) N.bound
   · rwa[ker_geomPoint]
   · rwa[ker_geomPoint]
 · rw[normalProduct_erase _ (mem_univ i),show normalProduct N.w univ=1 by
    simp[normalProduct],one_mul,show(univ.erase i).card-dim (J.comap π)=1 by omega,pow_one]
theorem probe_two[IsAlgClosed K][Fact p.Prime][CharP K p]
  (hπ:Restriction π)(hj:J.IsPrime)(ha:N.Valid p)
  (hf:f∈J.comap π)(hg:g∈J.comap π){i j:σ}(hij:i≠j)
  (hi:pderiv i f*pderiv j g-pderiv j f*pderiv i g∉J.comap π)
  (hb:∀j,N.w j≤c)(hd:dim (J.comap π)+2+b=Fintype.card σ)
  (hn:dim J+r=dim (J.comap π))(hn':Fintype.card σ=n+r):
  Nonempty (Probe N π J n (N.w i*N.w j*c^b)):=by
 have hm:j∈(univ.erase i):=mem_erase.mpr ⟨hij.symm,mem_univ _⟩
 have he:((univ.erase i).erase j).card=Fintype.card σ-1-1:=by
  rw[card_erase_of_mem hm,card_erase_of_mem (mem_univ _),card_univ]
 refine get_probe (u:=(univ.erase i).erase j) hπ hj ha ?_ (fun k _=>hb k) (by omega) hn hn' ?_
 · letI:=hj.comap π
   apply solves_two (f:=f) (g:=g) N.bound _ _ hij
   all_goals rwa[ker_geomPoint]
 · rw[normalProduct_erase _ hm,normalProduct_erase _ (mem_univ i),
    show normalProduct N.w univ=1 by simp[normalProduct],one_mul,
    show((univ.erase i).erase j).card-dim (J.comap π)=b by omega]
end
/- AtlasCopies71 -/
section
open Finset Koala73.Geometry
open scoped Classical
variable{σ k ι:Type} [Field k][Finite σ]
local notation "R" => MvPolynomial σ k
variable{I P:Ideal (MvPolynomial σ k)}
variable{D:Submodule k (MvPolynomial σ k)}
variable{n:ℕ}{S:List (Ideal (MvPolynomial σ k))}
variable{U:Finset ι}{T:ι→JetTest σ k}
variable{v b:ι→ℚ}{g:Ideal (MvPolynomial σ k)→ℚ}
variable[Infinite k]{J:ι→Ideal (MvPolynomial σ k)}{x y:MvPolynomial σ k}
variable{E:Submodule k (MvPolynomial σ k)}
def copies(S:List (Ideal R))(P:Ideal R):=
 (S.map (fun Q=>if Q=P then (1:ℚ) else 0)).sum
theorem copies_nonneg(S:List (Ideal R))(P:Ideal R):0≤copies S P:=by
 induction S with
 | nil=>simp[copies]
 | cons Q S ih=>
  simp only[copies,List.map_cons,List.sum_cons] at *
  exact add_nonneg (by split<;>norm_num) ih
theorem copies_tally(T:JetTest σ k)(hd:dim T.center=n)
  (hs:∀P∈S,P.IsPrime∧dim P=n):
  (S.map (T.mass n)).sum=copies S T.center*T.mass n T.center:=by
 induction S with
 | nil=>simp[copies]
 | cons Q S ih=>
  have ht:=hs Q (by simp)
  have hq:T.mass n Q=(if Q=T.center then (1:ℚ) else 0)*T.mass n T.center:=by
   split
   · next he=>rw[he,one_mul]
   next he=>
    rw[zero_mul];exact T.away fun h=>he
     (prime_eq_of_dim ht.1 T.prime.ne_top h (by rw[hd,ht.2]))
  rw[List.map_cons,List.sum_cons,ih (fun P hp=>hs _ (by simp[hp])),hq]
  simp[copies,add_mul]
theorem Joint.tally(H:Joint I n S)(T:JetTest σ k)(hd:dim T.center=n):
  T.mass n I≤copies S T.center*T.mass n T.center:=
 (H.germs T).trans_eq (copies_tally T hd fun P hP=>⟨(H.has P hP).1,(H.has P hP).2.2⟩)
theorem copies_collect(hD:Good D)
  (hinj:Set.InjOn J U):
  (∑i∈U,copies S (J i)*deg (J i) D)≤fee D S:=by
 induction S with
 | nil=>simp[copies,fee]
 | cons P S ih=>
  have h:(∑i∈U,(if P=J i then (1:ℚ) else 0)*deg (J i) D)≤deg P D:=by
   by_cases he:∃i∈U,P=J i
   · obtain⟨i,hi,rfl⟩:=he
     rw[sum_eq_single_of_mem i hi]
     · simp
     intro j hj hne
     rw[if_neg (fun he=>hne (hinj hj hi he.symm)),zero_mul]
   push Not at he
   rw[sum_eq_zero fun i hi=>by rw[if_neg (he i hi),zero_mul]]
   exact deg_nonneg hD _
  simp only[copies,fee,List.map_cons,List.sum_cons,add_mul,sum_add_distrib] at *
  exact add_le_add h ih
theorem Joint.total(H:Joint I n S)(hD:Good D):
  fee D S≤ mixed I (List.replicate n D):=by
 rw[fee_eq (n:=n) (fun P hp=>(H.has P hp).2.2),mixed_list,mixed]
 exact Int.cast_le.mpr (H.budget _ (ProperList.replicate hD n) (by simp))
def pairIdeal(x y:R):=Ideal.span {x}⊔Ideal.span {y}
theorem pair_total(hD:Good D)(hE:Good E)
  (hd:dim (⊥ : Ideal R)≤n+2)(hx:x≠0)(hy:NZ (Ideal.span {x}) y)
  (hx':x∈E)(hy':y∈E):
  ∃S,Joint (pairIdeal x y) n S ∧
   fee D S≤ mixed ⊥ (E :: E :: List.replicate n D):=by
 have h₁:=(NZ.bot hx).cut_dim hd
 rw[bot_sup_eq] at h₁
 obtain⟨S,hs⟩:=weighted_cycle _ (hy.cut_dim h₁)
 refine⟨S,hs,(hs.total hD).trans ?_⟩
 have hl:=ProperList.replicate hD n
 refine(hy.mixed_cut hl (by simpa using h₁) hE hy').trans ?_
 have hf:=(NZ.bot hx).mixed_cut (hl.cons hE) (by simpa using hd) hE hx'
 rwa[bot_sup_eq] at hf
theorem Joint.pair_local(H:Joint (pairIdeal x y) n S)
  (hd:dim (⊥ : Ideal R)≤n+2)(hx:x≠0)(hy:NZ (Ideal.span {x}) y)
  (T:JetTest σ k)(ht:dim T.center=n)(hi:T.mass (n+2) ⊥ = 1)
  {a b:ℕ}(ha:T.order x a)(hb:T.order y b):
  (a:ℚ)*b≤copies S T.center*T.mass n T.center:=by
 have h₁:=(NZ.bot hx).cut_dim hd
 have hu:=T.cut_mass ha hd h₁
 rw[bot_sup_eq] at h₁ hu
 rw[hi,mul_one] at hu
 rw[mul_comm]
 exact(mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans
  ((T.cut_mass hb h₁ (hy.cut_dim h₁)).trans (H.tally T ht))
end
/- AtlasLight71 -/
section
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable[Fintype σ]{N:Net K σ}
variable[Finite τ]{n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
variable[Infinite F]{S:List (Ideal (MvPolynomial τ F))}{i:σ}
theorem Probe.pair(P:Probe N π J (n+2) b)
  (hp:Restriction π)(hd:dim J=n)(hd':dim (⊥ : Ideal B)≤n+2)
  (H:Joint (pairIdeal (π f) (π (pderiv i f))) n S)
  (hf:f≠0)(hi:pderiv i f≠0)(hy:NZ (Ideal.span {π f}) (π (pderiv i f))):
  (van N (J.comap π) f:ℚ)*((van N (J.comap π) f-N.w i:ℕ):ℚ) ≤
   copies S J*b:=by
 have h₁:=(map_ne_zero_iff π hp.1).mpr hf
 have ht:=H.pair_local hd' h₁ hy P.T (by rw[P.center,hd]) P.initial
  (P.direct _ hf) (P.direct _ hi)
 rw[P.center] at ht
 have hm:=P.bound
 rw[hd] at hm
 have hv:=van_partial N ((P.center ▸ P.T.prime:J.IsPrime).comap π) hf hi
 exact(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) (Nat.cast_nonneg _)).trans
  (ht.trans (mul_le_mul_of_nonneg_left hm (copies_nonneg _ _)))
theorem light_pair(p:ℕ)[IsAlgClosed K][Fact p.Prime][CharP K p]
  (hp:Restriction π)(hj:J.IsPrime)(hd:dim J=n)(hd':dim (⊥ : Ideal B)≤n+2)
  (H:Joint (pairIdeal (π f) (π (pderiv i f))) n S)
  (hf:f≠0)(hi:pderiv i f≠0)(hy:NZ (Ideal.span {π f}) (π (pderiv i f)))
  (hg:g∈J.comap π){j:σ}(hjg:pderiv j g∉J.comap π)(he:N.w j=N.w i)
  (hc:dim (J.comap π)+2=Fintype.card σ)
  (hn:dim J+r=dim (J.comap π)):
  (van N (J.comap π) f:ℚ)-N.w i≤copies S J*N.w i:=by
 let a:=van N (J.comap π) f
 by_cases ha:0<a
 case neg=>
  change (a:ℚ)-_≤_
  rw[Nat.eq_zero_of_not_pos ha,Nat.cast_zero]
  exact(sub_nonpos.mpr (Nat.cast_nonneg _)).trans (mul_nonneg (copies_nonneg _ _) (Nat.cast_nonneg _))
 let N':=N.clip a ha
 obtain⟨P⟩:=probe_one (p:=p) (n:=n+2) (N:=N') (c:=a) hp hj
  (fun _=>Nat.zero_le _) hg hjg (fun k=>min_le_right _ _) hc hn (by omega)
 have h:=P.pair hp hd hd' H hf hi hy
 have hx:a≤van N' (J.comap π) f:=by
  have hh:=N.clipped (I:=J.comap π) ha hf
  exact(min_eq_right (le_refl a)).symm.le.trans hh
 have hw:N'.w i≤N.w i:=min_le_left _ _
 have h':a-N.w i≤van N' (J.comap π) f-N'.w i:=by omega
 have hk:N'.w j≤N.w i:=(min_le_left _ _).trans_eq he
 apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ha:(0:ℚ)<a)
 have hh:(a:ℚ)-N.w i≤((a-N.w i:ℕ):ℚ):=by
  rw[sub_le_iff_le_add];exact_mod_cast (show a≤a-N.w i+N.w i by omega)
 refine(mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans
  ((mul_le_mul (Nat.cast_le.mpr hx) (Nat.cast_le.mpr h') (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)).trans (h.trans ?_))
 rw[Nat.cast_mul]
 change _≤(a:ℚ)*_
 rw[mul_comm (a:ℚ),mul_assoc]
 exact mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg _)) (copies_nonneg _ _)
end
/- AtlasIncident71 -/
section
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable{σ τ ι K:Type} [Field K][Fintype τ][Fintype ι]
variable(e:(τ ⊕ ι) ≃ σ)
variable{A:ι→ℕ}{F:Set (σ →₀ ℕ)}{H:Set (τ →₀ ℕ)}
variable{V:Submodule K (MvPolynomial σ K)}{f:MvPolynomial σ K}
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ (Param K ι)
local notation "π" => generic e K
variable{J:Ideal (MvPolynomial τ (Param K ι))}{g:MvPolynomial σ K}{i:σ}
theorem incident_independent(hj:J≠ ⊤)(hf:π f∈J):
  independent e (Ideal.span {f}):=by
 unfold independent
 apply bot_unique
 intro a ha
 have hinc:Ideal.span {f}≤J.comap π:=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show f∈J.comap π from hf))
 have hx:aeval (R:=K) (seedPoly e K) a∈J.comap π:=
  hinc (show aeval (R:=K) (seedPoly e K) a∈Ideal.span {f} from ha)
 rw[Ideal.mem_comap] at hx
 have he:π (aeval (R:=K) (seedPoly e K) a) =
   C (σ:=τ) (coeffMap K ι a):=by
  change MvPolynomial.map (coeffMap K ι).toRingHom (splitEquiv e K
   (aeval (R:=K) (seedPoly e K) a))=_
  rw[split_coeff,map_C]<;>rfl
 rw[he] at hx
 apply Ideal.mem_bot.mpr
 by_contra hh
 have hn:=(map_ne_zero_iff (coeffMap K ι) (IsFractionRing.injective _ _)).mpr hh
 exact hj (Ideal.eq_top_of_isUnit_mem _ hx ((isUnit_iff_ne_zero.mpr hn).map C))
theorem incident_prime(hp:Prime f)(hj:J≠ ⊤)(hf:π f∈J):
  (Ideal.span {π f}).IsPrime∧(Ideal.span {π f}).comap π=Ideal.span {f}:=by
 have h:=generic_prime e (Ideal.isPrime_span_singleton_of_prime hp)
  (incident_independent e hj hf)
 rw[Ideal.map_span,Set.image_singleton] at h
 exact h
theorem incident_dvd(hp:Prime f)(hj:J≠ ⊤)(hf:π f∈J)(h:π f∣π g):
  f∣g:=by
 rw[←Ideal.mem_span_singleton,←(incident_prime e hp hj hf).2,Ideal.mem_comap,
  Ideal.mem_span_singleton]
 exact h
theorem incident_nz(hp:Prime f)(hj:J≠ ⊤)(hf:π f∈J)(hi:pderiv i f≠0):
  NZ (Ideal.span {π f}) (π (pderiv i f)):=by
 intro a ha
 refine((incident_prime e hp hj hf).1.mem_or_mem ha).resolve_left ?_
 intro he
 have h:=incident_dvd e hp hj hf (Ideal.mem_span_singleton.mp he)
 exact(partial_smaller hi).not_ge (totalDegree_le_of_dvd_of_isDomain h hi)
theorem change_enlarged(F:Type)[Field F][Algebra K F]{π':A →ₐ[K] MvPolynomial τ F}
  (hf:f∈V):π' f∈enlarge (liftSystem F π' V):=by
 have h:=enlarged (change_mem F π' hf) (e:=0) (by simp)
 simpa using h
theorem incident_factor(hv:V≠ ⊥)(hp:Prime f)(hj:J≠ ⊤)(hf:π f∈J)
  (hi:∀g∈enlarge (liftSystem (Param K ι) π V),π f∣g):
  ∃g∈V,g≠0∧f∣g:=by
 obtain⟨g,hg,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hv
 exact⟨g,hg,hn,incident_dvd e hp hj hf (hi _ (change_enlarged _ hg))⟩
end
section
open Finset Koala73.Geometry
open scoped Classical
section
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
/- AtlasRoute71 -/
section
def panel(N:Net K σ)(π:A →ₐ[K] B)(t:ℕ):=enlarge (liftSystem F π (N.V t))
def height(N:Net K σ)(π:A →ₐ[K] B)(Λ:ℚ)(P:Ideal B):ℚ:=
 (N.top (P.comap π):ℚ)/Λ
structure Route(N:Net K σ) (π:A →ₐ[K] B) (U:Finset ι) (T:ι→JetTest τ F)
  (D:Submodule F B)(Λ W:ℚ)(n:ℕ)(z:ι→ℚ)(low:ι→ℕ→ℚ):Prop where
 unit:0<Λ
 vol:0<W
 good:Good D
 cap:∀j≤N.T,panel N π j≤D
 nested:∀i∈U, ∀k∈U,(T i).center≤(T k).center→i=k
 initial:∀i∈U,(T i).mass n ⊥ = 1
 ceiling:∀i∈U,height N π Λ (T i).center≤z i
 depth:∀i∈U, ∀P:Ideal B,P.IsPrime→ P<(T i).center→dim P≤n →
  low i (dim P)≤height N π Λ P
 order:∀i∈U, ∀t≤N.T, ∀x∈panel N π t,(T i).order x (t-N.top ((T i).center.comap π))
 vanish:∀i∈U, ∀t≤N.T,z i<(t:ℚ)/Λ→ ∀x∈panel N π t,x∈(T i).center
structure Rates(U:Finset ι) (T:ι→JetTest τ F) (D:Submodule F B)
  (Λ W:ℚ)(n:ℕ)(z:ι→ℚ)(low:ι→ℕ→ℚ)(v:ℕ→ι→ℚ):Prop where
 nonneg:∀j≤n, ∀i∈U,0≤v j i
 base:∀i∈U,let k:=dim (T i).center
  scaledCash n Λ W v k i*(T i).mass k (T i).center≤deg (T i).center D
 rise:∀i∈U, ∀j<n,dim (T i).center≤j→v (j+1) i≤v j i*(low i (j+1)-z i)
structure Shift(U:Finset ι) (T:ι→JetTest τ F) (n:ℕ) (z:ι→ℚ)
  (low:ι→ℕ→ℚ)(v:ℕ→ι→ℚ)(a:ℚ)(c b:ℕ→ℚ):Prop where
 one:c n=1
 scale:∀j≤n,0≤c j
 price:∀j<n,0≤b j
 active:∀i∈U,z i<a
 shift:∀i∈U, ∀j<n,dim (T i).center≤j →
  c (j+1)*v (j+1) i≤c j*v j i*(a-z i)
 post:∀i∈U, ∀j<n,dim (T i).center≤j→(dim (T i).center=j∨low i j<a)→c j≤b j
theorem division_gap{a b:ℚ}{k m:ℕ}(hΛ:0<Λ)
  (hk:a≤(k:ℚ)/Λ)(hm:(m:ℚ)/Λ≤b):a-b≤((k-m:ℕ):ℚ)/Λ:=by
 refine(sub_le_sub hk hm).trans ?_
 rw[←sub_div]
 apply div_le_div_of_nonneg_right _ hΛ.le
 rcases le_total m k with h|h
 · rw[Nat.cast_sub h]
 rw[Nat.sub_eq_zero_of_le h,Nat.cast_zero]
 exact sub_nonpos.mpr (Nat.cast_le.mpr h)
theorem Route.cascade(h:Route N π U T D Λ W n z low)
  (q:Rates U T D Λ W n z low v):
  Cascade D U T (scaledCash n Λ W v) n:=by
 refine⟨h.good,?_,h.nested,q.base,?_⟩
 · intro j hj i hi
   exact div_nonneg (mul_nonneg (q.nonneg _ hj i hi) h.vol.le) (pow_pos h.unit _).le
 intro j hj P hp hd _
 let s:=N.top (P.comap π)
 have hs:=N.top_le (P.comap π)
 obtain⟨f,hf,h₀⟩:=N.witness hp le_rfl
 have he:π f∈panel N π s:=change_enlarged F hf
 refine⟨π f,h.cap s hs he,h₀,?_⟩
 intro i hi hP
 have hu:=h.depth i hi P hp hP (by omega)
 rw[hd] at hu
 have hv:=q.rise i hi j hj (by have:=dim_strict hp hP (T i).prime.ne_top;omega)
 refine⟨_,h.order i hi _ hs _ he,?_⟩
 have hx:=hv.trans (mul_le_mul_of_nonneg_left
  (division_gap h.unit hu (h.ceiling i hi)) (q.nonneg _ hj.le i hi))
 have ho:=scaled_transfer (a:=1) (z:=1) (v:=v) (i:=i) (t:=s-N.top ((T i).center.comap π))
  h.unit h.vol.le hj (by simpa only[one_mul] using hx)
 simpa only[one_mul] using ho
end
/- AtlasCircuit71 -/
section
theorem panel_before(hp:P.IsPrime)(he:hull (panel N π t)≤P):
  N.top (P.comap π)<t:=by
 by_contra! hn
 obtain⟨f,hf,hg⟩:=N.witness hp hn
 exact hg (he (Ideal.subset_span (show π f∈panel N π t from change_enlarged F hf)))
theorem Route.flow(h:Route N π U T D Λ W n z low)(ht:t≤N.T)
  (q:Rates U T D Λ W n z low v)(s:Shift U T n z low v (t/Λ) c b):
  Flow D (panel N π t) U T (scaledCash n Λ W v) c b n:=by
 refine⟨h.cascade q,h.cap _ ht,s.scale,s.price,fun i hi=>h.vanish i hi _ ht (s.active i hi),?_,?_⟩
 · intro j hj i hi hd
   have hu:=s.shift i hi j hj hd
   have hx:=hu.trans (mul_le_mul_of_nonneg_left
    (division_gap h.unit le_rfl (h.ceiling i hi))
    (mul_nonneg (s.scale j hj.le) (q.nonneg _ hj.le _ hi)))
   exact⟨_,h.order i hi t ht,scaled_transfer h.unit h.vol.le hj hx⟩
 intro j hj P hp hd he hh
 obtain⟨i,hi,hP⟩:=hh
 refine s.post i hi j hj ((dim_anti hP).trans hd.le) ?_
 rcases hP.eq_or_lt with rfl|hP
 · exact .inl hd
 right
 rw[←hd]
 apply lt_of_le_of_lt (h.depth i hi P hp hP (by omega))
 exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (panel_before hp he)) h.unit
theorem Route.bound[Infinite F](h:Route N π U T D Λ (d 0) n z low)
  (ht:t≤N.T)(p:Stage D (panel N π t) ⊥ n d)
  (q:Rates U T D Λ (d 0) n z low v)(s:Shift U T n z low v (t/Λ) c b):
  (∑i∈U,v n i)≤ stream b n (ratio d):=
 (h.flow ht q s).stream_cost p s.one h.initial
theorem Route.cut[Infinite F](h:Route N π U T D Λ W n z low)
  (hp:P.IsPrime)(hd:dim P=j)(hj:j≤n)
  (q:Rates U T D Λ W n z low v):
  (∑i∈U,scaledCash n Λ W v j i*(T i).mass j P)≤deg P D:=
 (h.cascade q).bound hj hp hd
variable{m₀:ι→ℕ}{J':ι→Ideal (MvPolynomial τ F)}
theorem make_route(P:∀i,Probe N π (J' i) n (m₀ i))
  (hu:0<Λ)(hv:0<W)(hD:Good D)
  (hcap:∀j≤N.T,panel N π j≤D)
  (hn:∀i∈U, ∀k∈U,J' i≤J' k→i=k)
  (hc:∀i∈U,height N π Λ (J' i)≤z i)
  (hd:∀i∈U, ∀Q:Ideal B,Q.IsPrime→Q<J' i→dim Q≤n →
   low i (dim Q)≤height N π Λ Q):
  Route N π U (fun i=>(P i).T) D Λ W n z low:=by
 refine⟨hu,hv,hD,hcap,?_,fun i _=>(P i).initial,?_,?_,?_,?_⟩
 · intro i hi k hk;rw[(P i).center,(P k).center];exact hn _ hi _ hk
 · intro i hi;rw[(P i).center];exact hc _ hi
 · intro i hi Q hq;rw[(P i).center];exact hd _ hi Q hq
 · intro i hi j hj x hx;rw[(P i).center];exact(P i).level j hj x hx
 intro i hi j hj hz x hx
 rw[(P i).center]
 have hv':=(hc i hi).trans_lt hz
 have hs:=(Nat.cast_lt (α:=ℚ)).mp ((div_lt_div_iff_of_pos_right hu).mp hv')
 exact(P i).vanish _ _ ((P i).level j hj x hx) (Nat.sub_pos_of_lt hs)
end
/- AtlasBalances71 -/
section
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
def rise(a x:ℚ)(y:ℕ→ℚ)(q:ℚ)(l:ℕ):ℕ→ℚ
| 0=>q
| j+1=>if l≤j then rise a x y q l j*(min a (y (j+1))-x) else q
def gains(a:ℚ)(z:ι→ℚ)(low:ι→ℕ→ℚ)(q:ι→ℚ)(k:ι→ℕ)(j:ℕ)(i:ι):=
 rise a (z i) (low i) (q i) (k i) j
structure BaseRates(U:Finset ι) (T:ι→JetTest τ F) (D:Submodule F B)
  (Λ W:ℚ)(n:ℕ)(z:ι→ℚ)(low:ι→ℕ→ℚ)(q:ι→ℚ)(k:ι→ℕ):Prop where
 nonneg:∀i∈U,0≤q i
 size:∀i∈U,dim (T i).center=k i
 base:∀i∈U,q i*W/Λ^(n-k i)*(T i).mass (k i) (T i).center≤deg (T i).center D
 deep:∀i∈U, ∀j<n,k i≤j→z i≤low i (j+1)
structure Balance(n:ℕ) (a x:ℚ) (y:ℕ→ℚ) (l:ℕ) (c b:ℕ→ℚ):Prop where
 active:x<a
 shift:∀j<n,l≤j→c (j+1)*(min a (y (j+1))-x)≤c j*(a-x)
 post:∀j<n,l≤j→(l=j∨y j<a)→c j≤b j
structure Factors(n:ℕ) (c b:ℕ→ℚ):Prop where
 one:c n=1
 scale:∀j≤n,0≤c j
 price:∀j<n,0≤b j
theorem rise_init(a x:ℚ)(y:ℕ→ℚ)(w:ℚ)(l:ℕ):rise a x y w l l=w:=by
 cases l with
 | zero=>rfl
 | succ l=>rw[rise,ite_eq_right (by omega)]
theorem BaseRates.gain_nonneg(s:BaseRates U T D Λ W n z low q k)
  {i:ι}(hi:i∈U)(ha:z i≤a)(hj:j≤n):0≤gains a z low q k j i:=by
 unfold gains
 induction j with
 | zero=>exact s.nonneg i hi
 | succ j ih=>
  rw[rise]
  split
  next hk=>exact mul_nonneg (ih (by omega)) (sub_nonneg.mpr (le_min ha (s.deep i hi j hj hk)))
  exact s.nonneg i hi
theorem BaseRates.rates(s:BaseRates U T D Λ W n z low q k)
  (ha:∀i∈U,z i≤a):Rates U T D Λ W n z low (gains a z low q k):=by
 refine⟨fun j hj i hi=>s.gain_nonneg hi (ha i hi) hj,?_,?_⟩
 · intro i hi;dsimp only
   rw[s.size _ hi,scaledCash,gains,rise_init]
   exact s.base _ hi
 intro i hi j hj hk
 rw[s.size _ hi] at hk
 rw[gains,rise,ite_eq_left hk]
 exact mul_le_mul_of_nonneg_left (sub_le_sub (min_le_right _ _) le_rfl) (s.gain_nonneg hi (ha i hi) hj.le)
theorem BaseRates.shift(s:BaseRates U T D Λ W n z low q k)
  (h:Factors n c b)(ha:∀i∈U,Balance n a (z i) (low i) (k i) c b):
  Shift U T n z low (gains a z low q k) a c b:=by
 refine⟨h.one,h.scale,h.price,fun i hi=>(ha i hi).active,?_,?_⟩
 · intro i hi j hj hk
   rw[s.size _ hi] at hk
   rw[gains,rise,ite_eq_left hk]
   have hu:=mul_le_mul_of_nonneg_right ((ha i hi).shift j hj hk)
    (s.gain_nonneg hi (ha i hi).active.le hj.le)
   unfold gains at hu ⊢
   linarith only[hu]
 intro i hi j hj hk hu
 rw[s.size _ hi] at hk hu
 exact(ha i hi).post j hj hk hu
theorem Route.sum_bound[Infinite F](h:Route N π U T D Λ (d 0) n z low)
  (ht:t≤N.T)(p:Stage D (panel N π t) ⊥ n d)(he:(t:ℚ)/Λ=a)
  (s:BaseRates U T D Λ (d 0) n z low q k)
  (hc:Factors n c b)(ha:∀i∈U,Balance n a (z i) (low i) (k i) c b):
  (∑i∈U,rise a (z i) (low i) (q i) (k i) n)≤ stream b n (ratio d):=by
 have hh:=s.shift hc ha
 rw[←he] at hh
 subst a
 exact h.bound ht p (s.rates (fun i hi=>(ha i hi).active.le)) hh
end
end
/- AtlasQuad71 -/
section
variable{a b s r z x u y q l m:ℚ}{j:ℕ}{d:ℕ→ℕ}
def run4(a b c:ℚ):ℕ→ℚ
| 0=>c
| 1=>b
| 2=>a
| _=>1
def fee4(a b c u s:ℚ):ℕ→ℚ
| 3=>if u≤ s then 0 else 1
| j=>run4 a b c j
theorem run4_pos{c:ℚ}(ha:0≤a)(hb:0≤b)(hc:0≤c)(u s:ℚ):
  Factors 4 (run4 a b c) (fee4 a b c u s):=by
 refine⟨rfl,?_,?_⟩
 · intro j hj
   interval_cases j<;>simp[run4,ha,hb,hc]
 intro j hj
 interval_cases j<;>simp[fee4,run4,ha,hb,hc]
 split<;>norm_num
theorem run4_post{c:ℚ}{L:ℕ→ℚ}{k:ℕ}
  (hk:k≤2)(hl:z+s≤L 3)
  (hj:j<4)(h:k=j∨L j<z+u):
  run4 a b c j≤fee4 a b c u s j:=by
 interval_cases j<;>try exact le_rfl
 rcases h with h|h
 · omega
 rw[fee4,ite_eq_right (by linarith)]
 exact le_rfl
def clip(u s:ℚ):=min u s/u
theorem clip_eq(hu:0<u)(hs:u≤ s):clip u s=1:=by
 rw[clip,min_eq_left hs,div_self hu.ne']
theorem clip_pos(hu:0<u)(hs:0<s):0<clip u s:=
 div_pos (lt_min hu hs) hu
theorem clip_shift(hu:0<u)(hb:0≤b):
  clip u s≤clip (u+b) (s+b):=by
 rw[clip,clip,min_add_add_right,div_le_div_iff₀ hu (by positivity)]
 linarith only[mul_le_mul_of_nonneg_right (min_le_left u s) hb]
theorem clip_scale(hu:0<u)(hs:0≤x):
  min u s-x≤clip u s*(u-x):=by
 rw[clip,div_mul_eq_mul_div]
 apply(le_div_iff₀ hu).mpr
 linarith only[mul_le_mul_of_nonneg_right (min_le_left u s) hs]
theorem clip_mul(hu:0<u)(s:ℚ):clip u s*u=min u s:=by
 rw[clip,div_mul_cancel₀ _ hu.ne']
def parentFloor(a z s:ℚ):ℕ→ℚ
| 3=>z+s
| _=>a
theorem parent_shift(hu:0<u)(hx:z≤x)(ha:x<z+u)(s:ℚ):
  Balance 4 (z+u) x (parentFloor (z+u) z s) 2
   (run4 (clip u s) 0 0) (fee4 (clip u s) 0 0 u s):=by
 refine⟨ha,?_,fun _ hj _ hh=>run4_post (by decide:2≤2) le_rfl hj hh⟩
 intro j hj hk
 interval_cases j
 · simp only[run4,parentFloor,one_mul]
   rw[min_add_add_left]
   linarith only[clip_scale (x:=x-z) (s:=s) hu (by linarith)]
 simp[run4,parentFloor]
theorem parent_rise(a x z s q:ℚ):
  rise a x (parentFloor a z s) q 2 4=q*((a-x)*(min a (z+s)-x)):=by
 simp[rise,parentFloor];ring
end
section
variable{a b s r z x u y q m:ℚ}{j l:ℕ}{d:ℕ→ℕ}
/- AtlasTerminal71 -/
section
def childFloor(a z s r:ℚ):ℕ→ℚ
| 3=>z+s
| 2=>z+r
| 1=>z
| _=>a
def band(u s b:ℚ):=clip (u+b) (s+b)
def childBand(u s b:ℚ):=
 band u (if u≤ s then s else Iris71.childCap s) b
def endRun(u s b:ℚ):=run4 (band u s b) (band u s b*childBand u s b) (band u s b*childBand u s b*(b/(u+b)))
def endFee(u s b:ℚ):=fee4 (band u s b) (band u s b*childBand u s b) (band u s b*childBand u s b*(b/(u+b))) u s
theorem band_pos(hu:0<u)(hs:0<s)(hb:0≤b):0<band u s b:=
 clip_pos (by positivity) (by positivity)
theorem childBand_pos(hu:0<u)(hs:0<s)(hb:0≤b):0<childBand u s b:=
 band_pos hu (by split;exact hs;exact Iris71.childCap_pos hs) hb
theorem end_factors(hu:0<u)(hs:0<s)(hb:0≤b):
  Factors 4 (endRun u s b) (endFee u s b):=by
 have:=band_pos hu hs hb
 have hd:=childBand_pos hu hs hb
 exact run4_pos this.le (mul_pos this hd).le (by positivity) _ _
theorem band_bound(hu:0<u)(hs:r≤ s)(hx:z-b≤x)(hz:x≤z):
  min (z+u) (z+r)-x≤band u s b*(z+u-x):=by
 have hb:0≤b:=by linarith only[hx,hz]
 have h:=clip_scale (s:=s+b) (x:=x-(z-b)) (add_pos_of_pos_of_nonneg hu hb) (by linarith only[hx])
 rw[min_add_add_right] at h
 rw[band,min_add_add_left]
 linarith only[h,min_le_min_left u hs]
theorem end_bound(hu:0<u)(hx:z-b≤x)(hz:x≤z):
  z-x≤b/(u+b)*(z+u-x):=by
 have hb:0≤b:=by linarith only[hx,hz]
 rw[div_mul_eq_mul_div]
 apply(le_div_iff₀ (by positivity)).mpr
 linarith only[mul_le_mul_of_nonneg_left hx hu.le]
theorem child_shift(hu:0<u)(hs:0<s)
  (hx:z-b≤x)(hz:x≤z)(hl:l≤1)(hr:r≤Iris71.childCap s):
  Balance 4 (z+u) x (childFloor (z+u) z s r) l (endRun u s b) (endFee u s b):=by
 have hb:0≤b:=by linarith
 have ha:=band_pos hu hs hb
 have hd:=childBand_pos hu hs hb
 have hrc:r≤(if u≤ s then s else Iris71.childCap s):=by
  split
  · exact hr.trans (Iris71.childCap_le s)
  exact hr
 refine⟨by linarith,?_,fun _ hj _ hh=>run4_post (by omega:l≤2) le_rfl hj hh⟩
 intro j hj _
 interval_cases j
 · simp only[endRun,run4,childFloor,min_eq_right (show z≤z+u by linarith)]
   rw[mul_assoc (band u s b*childBand u s b) (b/(u+b))]
   exact mul_le_mul_of_nonneg_left (end_bound hu hx hz) (mul_pos ha hd).le
 · simp only[endRun,run4,childFloor,mul_assoc]
   exact mul_le_mul_of_nonneg_left (band_bound hu hrc hx hz) ha.le
 · simp only[endRun,run4,childFloor,one_mul]
   exact band_bound hu le_rfl hx hz
 simp[endRun,run4,childFloor]
theorem surface_rise(z u s r q:ℚ):
  rise (z+u) z (childFloor (z+u) z s r) q 1 4=q*u*min u s*min u r:=by
 simp[rise,childFloor,min_add_add_left]
 ring
theorem curve_rise(hu:0<u)(z s b r q:ℚ):
  rise (z+u) (z-b) (childFloor (z+u) z s r) q 0 4 =
   q*(u+b)*min (u+b) (s+b)*b*min (u+b) (r+b):=by
 have hl:z≤z+u:=by linarith only[hu]
 simp only[rise,childFloor,Nat.zero_le,↓reduceIte,min_self,min_add_add_left,min_add_add_right,
  min_eq_right hl]
 ring
end
/- AtlasStreamFour71 -/
section
variable{σ κ K:Type} [Fintype σ][Fintype κ][Field K]
variable{E:(Fin 3 ⊕ κ) ≃ σ}{A:κ→ℕ}{V:Submodule K (MvPolynomial σ K)}
variable{R:ℚ}
theorem stream_four(a b c u s:ℚ)(f:ℕ→ℚ):
  stream (fee4 a b c u s) 4 f =
  (if u≤ s then 0 else 1)*(f 0-f 1)+a*(f 1-f 2) +
   b*(f 2-f 3)+c*(f 3-f 4):=by
 simp[stream,fee4,run4,add_assoc]
theorem LayerData.stream_terminal(p:LayerData E A V 4 R d)(hu:0<u)(hb:0≤b)(s:ℚ):
  stream (endFee u s b) 4 (ratio d) =
  if u≤ s then p.four.pre (b/(u+b)) else p.four.post ((s+b)/(u+b)) ((Iris71.childCap s+b)/(u+b)) (b/(u+b)):=by
 rw[endFee,stream_four,p.unit]
 simp only[Iris71.Residual4.pre,Iris71.Residual4.post,LayerData.four,LayerData.three]
 split
 next hs=>
  rw[childBand,if_pos hs,band,clip_eq (show 0<u+b by positivity) (by linarith only[hs])]
  ring
 next hs=>
  have hcs:=Iris71.childCap_le s
  simp only[childBand,if_neg hs,band,clip,
   min_eq_right (by linarith only[hs]:s+b≤u+b),
   min_eq_right (by linarith only[hs,hcs]:Iris71.childCap s+b≤u+b)]
  ring
theorem LayerData.stream_parents(p:LayerData E A V 4 R d)(hu:0<u)(s:ℚ):
  stream (fee4 (clip u s) 0 0 u s) 4 (ratio d) =
  if u≤ s then p.four.r₁-p.four.r₂ else (1-p.four.r₁)+(s/u)*(p.four.r₁-p.four.r₂):=by
 rw[stream_four,p.unit]
 simp only[LayerData.four,LayerData.three]
 split
 next hs=>rw[clip_eq hu hs];ring
 next hs=>rw[clip,min_eq_right (le_of_not_ge hs)];ring
end
end
/- AtlasSite71 -/
section
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
structure Site(N:Net K σ) (π:A →ₐ[K] B) (D:Submodule F B)
  (Λ W:ℚ)(n:ℕ)(P:Ideal B)(x q:ℚ)(k:ℕ)(y:ℕ→ℚ):Prop where
 size:dim P=k
 nonneg:0≤q
 probe:∃m:ℕ,Nonempty (Probe N π P n m)∧q*W/Λ^(n-k)*m≤deg P D
 ceiling:height N π Λ P≤x
 depth:∀Q:Ideal B,Q.IsPrime→Q<P→dim Q<n→y (dim Q)≤height N π Λ Q
structure Clocked(N:Net K σ) (π:A →ₐ[K] B) (D:Submodule F B) (Λ:ℚ):Prop where
 unit:0<Λ
 cap:∀j≤N.T,panel N π j≤D
variable[Infinite F]
theorem Site.prime(h:Site N π D Λ W n P x a l y):P.IsPrime:=by
 obtain⟨_,⟨p⟩,_⟩:=h.probe
 exact p.prime
theorem Stage.high(p:Stage D (panel N π t) ⊥ n d)(ht:t≤N.T):
  t≤N.top ((⊥ : Ideal B).comap π):=by
 by_contra! hh
 obtain⟨x,hx,hn⟩:=p.free
 have he:x∈(⊥ : Ideal B):=N.avoids (show(⊥ : Ideal B).IsPrime from inferInstance) hh ht (Ideal.subset_span hx)
 have hv:=hn.dim_lt (le_refl (⊥ : Ideal B)) he (show(⊥ : Ideal B).IsPrime from inferInstance).ne_top
 exact lt_irrefl _ hv
theorem Site.ready(h:Site N π D Λ W n P x a l y)(hu:0<Λ)
  (p:Stage D (panel N π t) ⊥ n d)(ht:t≤N.T)(hy:y n≤(t:ℚ)/Λ)
  (Q:Ideal B)(hp:Q.IsPrime)(hq:Q<P)(hd:dim Q≤n):
  y (dim Q)≤height N π Λ Q:=by
 rcases hd.lt_or_eq with hd|hd
 · exact h.depth Q hp hq hd
 have he:=prime_eq_of_dim (show(⊥ : Ideal B).IsPrime from inferInstance) hp.ne_top bot_le (p.dim_le.trans hd.ge)
 rw[hd,←he]
 exact hy.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (p.high ht)) hu.le)
theorem Clocked.sum(H:Clocked N π D Λ)(ht:t≤N.T)
  (p:Stage D (panel N π t) ⊥ n d)(he:(t:ℚ)/Λ=a)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh:∀i∈U,Site N π D Λ (d 0) n (L i) (z i) (q i) (k i) (low i))
  (hd:∀i∈U, ∀j<n,k i≤j→z i≤low i (j+1))
  (hy:∀i∈U,low i n≤a)
  (hc:Factors n c b)(ha:∀i∈U,Balance n a (z i) (low i) (k i) c b):
  (∑i∈U,rise a (z i) (low i) (q i) (k i) n)≤ stream b n (ratio d):=by
 choose m hp hm using fun i:U=>(hh i i.property).probe
 let P:=fun i:U=>(hp i).some
 have hW:(0:ℚ)<d 0:=Nat.cast_pos.mpr (p.positive _ (Nat.zero_le _))
 have hr:=make_route (U:=U.attach) (z:=fun i=>z i) (low:=fun i=>low i)
  P H.unit hW p.good H.cap
  (fun i _ j _ h=>Subtype.ext (hn i i.property j j.property h))
  (fun i _=>(hh i i.property).ceiling)
  (fun i _=>(hh i i.property).ready H.unit p ht (he.symm ▸ hy i i.property))
 have hs:BaseRates U.attach (fun i=>(P i).T) D Λ (d 0) n
   (fun i=>z i) (fun i=>low i) (fun i=>q i) (fun i=>k i):=by
  refine⟨fun i _=>(hh i i.property).nonneg,?_,?_,fun i _=>hd i i.property⟩
  · intro i _;rw[(P i).center];exact(hh i i.property).size
  intro i _
  rw[(P i).center]
  have hu:=(P i).bound
  rw[(hh i i.property).size] at hu
  refine le_trans (mul_le_mul_of_nonneg_left hu ?_) (hm i)
  exact div_nonneg (mul_nonneg (hh i i.property).nonneg hW.le) (pow_pos H.unit _).le
 rw[←Finset.sum_attach]
 exact hr.sum_bound ht p he hs hc (fun i _=>ha i i.property)
end
end
end Atlas71.Multi
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 21000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical Pointwise
def cutReserve(ρ:ℚ)(b:ℕ→ℚ):ℕ→(ℕ→ℕ)→ℚ
| 0,_=>0
| n+1,d=>b n*(ρ*d 0-d 1)+cutReserve ρ b n (fun i=>d (i+1))
def cutStream(ρ:ℚ)(b:ℕ→ℚ):ℕ→(ℕ→ℚ)→ℚ
| 0,_=>0
| n+1,d=>b n*(ρ*d 0-d 1)+cutStream ρ b n (fun i=>d (i+1))
theorem cutReserve_div(ρ:ℚ)(b:ℕ→ℚ)(n:ℕ)(d:ℕ→ℕ)(w:ℚ):
  cutReserve ρ b n d/w=cutStream ρ b n (fun i=>(d i:ℚ)/w):=by
 induction n generalizing d with
 | zero=>rw[cutReserve,cutStream,zero_div]
 | succ n ih=>
  rw[cutReserve,cutStream,add_div,ih,mul_div_assoc,sub_div,mul_div_assoc]
variable{σ K ι:Type} [Field K]
variable{D E:Submodule K (MvPolynomial σ K)}{ρ:ℚ}
def CutInside(D E:Submodule K (MvPolynomial σ K))(ρ:ℚ):Prop:=
 0≤ρ∧E≤D∧ ∃M,Good M∧E≤M∧M^ρ.den≤D^ρ.num.toNat
private theorem cut_exact(hρ:0≤ρ):(ρ.den:ℚ)*ρ=(ρ.num.toNat:ℚ):=by
 rw[Rat.den_mul_eq_num,←Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hρ)]
theorem cut_box{κ:Type} [Fintype κ][Fintype σ](e:(Fin 3 ⊕ κ) ≃ σ)(lim:κ→ℕ)
  (hr₀:0≤ρ)(hr₁:ρ≤1)
  (hfit:∀f∈E,
     (wt (jetF e) f:ℚ)≤ρ*88024∧(wt (idxF e) f:ℚ)≤ρ*28896 ∧
     ∀i,(wt (seedF e i) f:ℚ)≤ρ*((lim i:ℚ)+1)):
  CutInside (paddedBox e K lim) E ρ:=by
 let width (n:ℕ):=ρ.num.toNat*n/ρ.den
 have hden:=ρ.den_pos
 have hle (n:ℕ):ρ.den*width n≤ρ.num.toNat*n:=by
  rw[mul_comm]
  exact Nat.div_mul_le_self _ _
 have le (n:ℕ):width n≤n:=by
  have h₀:ρ.num.toNat≤ρ.den:=by
   have hh:(ρ.num.toNat:ℚ)≤ρ.den:=by
    rw[←cut_exact hr₀]
    exact mul_le_of_le_one_right (by positivity) hr₁
   exact_mod_cast hh
  exact le_of_mul_le_mul_left ((hle n).trans (Nat.mul_le_mul_right n h₀)) hden
 have fit {m n:ℕ} (hh:(m:ℚ)≤ρ*n):m≤width n:=by
  have h:=mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg ρ.den)
  rw[←mul_assoc,cut_exact hr₀] at h
  apply(Nat.le_div_iff_mul_le hden).mpr
  rw[Nat.mul_comm]
  exact_mod_cast h
 let M:=boxSpace e K (width 88024) (width 28896) (fun i=>width (lim i+1))
 have hs:E≤M:=by
  intro f hf
  obtain⟨hj,hi,ha⟩:=hfit f hf
  exact(box_mem e).mpr ⟨fit (by simpa using hj),fit (by simpa using hi),
   fun i=>fit (by simpa using ha i)⟩
 refine⟨hr₀,hs.trans (box_incl e (le 88024) (le 28896) (fun i=>le (lim i+1))),
  M,box_good e K _ _ _,hs,?_⟩
 change _≤(boxSpace e K 88024 (2*14448) (fun i=>lim i+1))^ρ.num.toNat
 rw[box_power_eq e (by decide)]
 intro f hf
 exact box_incl e (hle 88024) (hle 28896) (fun i=>hle (lim i+1)) (box_pow e hf)
variable[Finite σ][Infinite K]
variable{I J:Ideal (MvPolynomial σ K)}{S:List (Ideal (MvPolynomial σ K))}
variable{n j:ℕ}{d:ℕ→ℕ}
theorem Stage.cut_budget(p:Stage D E I (n+1) d)
  (q:OrbitStep D E I J n S)(hc:CutInside D E ρ):
  fee D S≤ρ*d 0-d 1:=by
 rcases hc with ⟨hρ,_,M,hM,hE,he⟩
 obtain⟨hd,hu⟩:=p.dim_deg
 rw[deg,hd,List.replicate_succ] at hu
 have hl:=ProperList.replicate p.good n
 have ha:dim I≤(List.replicate n D).length+1:=by simp[hd]
 have hb:=mixed_mono hl ha (hM.pow ρ.den) (p.good.pow ρ.num.toNat) he
 rw[mixed_pow hl ha hM,mixed_pow hl ha p.good,hu,←cut_exact hρ,mul_assoc] at hb
 exact le_sub_iff_add_le.mpr ((p.bill q hM hE).trans
  (le_of_mul_le_mul_left hb (Nat.cast_pos.mpr ρ.den_pos)))
variable{U:Finset ι}{T:ι→JetTest σ K}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{Λ:ℚ}
theorem Flow.cut_bound(h:Flow D E U T v c b n)(p:Stage D E I j d)
  (hj:j≤n)(hc:CutInside D E ρ):
  c j*spreadCost U T v j I≤cutReserve ρ b j d:=by
 induction j generalizing I d with
 | zero=>
  rw[spreadCost,sum_eq_zero,mul_zero,cutReserve]
  intro i hi;rw[h.zero p i hi (Nat.zero_le _),mul_zero]
 | succ j ih=>
  obtain⟨J,S,hs,p'⟩:=p.next
  have h₁:=h.fee_le (S:=S) hj (fun P hP=>
   ⟨(hs.has _ hP).1,(hs.has _ hP).2.2.2,(hs.has _ hP).2.2.1⟩)
  have h₂:=h₁.trans (mul_le_mul_of_nonneg_left (p.cut_budget hs hc) (h.price _ hj))
  have h₃:=ih p' (by omega)
  have hu:=sum_le_sum (h.piece p hj hs)
  rw[sum_add_distrib] at hu
  rw[cutReserve]
  simp only[spreadCost,mul_sum,←mul_assoc] at h₃ ⊢
  exact hu.trans (add_le_add h₂ h₃)
theorem Flow.cut_cost(h:Flow D E U T (scaledCash n Λ (d 0) v) c b n)
  (p:Stage D E ⊥ n d)(hc:c n=1)(ht:∀i∈U,(T i).mass n ⊥ = 1)
  (hc₀:CutInside D E ρ): ∑i∈U,v n i≤cutStream ρ b n (ratio d):=by
 have hh:=h.cut_bound p le_rfl hc₀
 rw[hc,one_mul,spreadCost] at hh
 simp only[scaledCash,Nat.sub_self,pow_zero,div_one] at hh
 unfold ratio
 rw[←cutReserve_div]
 apply(le_div_iff₀ (by exact_mod_cast p.positive 0 (Nat.zero_le _))).mpr
 rw[sum_mul]
 apply le_trans _ hh
 apply sum_le_sum
 intro i hi
 rw[ht _ hi,mul_one]
end Atlas71.Multi
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 21000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n t:ℕ}{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W ρ:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a:ℚ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable{V:Submodule K (MvPolynomial σ K)}{g:MvPolynomial σ K}
variable[Infinite F]
theorem cut_panel(π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F)
  (hsub:V≤discount (N.V t) g):
  enlarge (liftSystem F π V)≤discount (panel N π t) (π g):=by
 have hl:liftSystem F π V≤discount (liftSystem F π (N.V t)) (π g):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,rfl⟩
  change π g*π u∈liftSystem F π (N.V t)
  rw[←_root_.map_mul]
  exact change_mem F π (show g*u∈N.V t from hsub hu)
 apply enlarge_le
 intro u hu e he
 change π g*(u*MvPolynomial.monomial e 1)∈enlarge (liftSystem F π (N.V t))
 rw[←mul_assoc]
 exact enlarged (show π g*u∈liftSystem F π (N.V t) from hl hu) he
theorem Site.cut_ready{P:Ideal (MvPolynomial τ F)}{x w:ℚ}{l:ℕ}{y:ℕ→ℚ}
  (h:Site N π D Λ W n P x w l y)(hu:0<Λ)
  (p:Stage D E ⊥ n d)(ht:t≤N.T)(hy:y n≤(t:ℚ)/Λ)
  (hE:E≤discount (panel N π t) (π g))(ho:g∉P.comap π)
  (Q:Ideal (MvPolynomial τ F))(hp:Q.IsPrime)(hq:Q<P)(hd:dim Q≤n):
  y (dim Q)≤height N π Λ Q:=by
 rcases hd.lt_or_eq with hd|hd
 · exact h.depth Q hp hq hd
 have h₀:(⊥ : Ideal (MvPolynomial τ F)).IsPrime:=inferInstance
 have he:=prime_eq_of_dim h₀ hp.ne_top bot_le (p.dim_le.trans hd.ge)
 rw[hd,←he]
 have high:t≤N.top ((⊥ : Ideal (MvPolynomial τ F)).comap π):=by
  by_contra! hh
  obtain⟨f,hf,hf'⟩:=p.free
  have hz:π g*f∈(⊥ : Ideal (MvPolynomial τ F)):=
   N.avoids h₀ hh ht (Ideal.subset_span (show π g*f∈panel N π t from hE hf))
  have hn:π g≠0:=by
   intro hπ
   apply ho
   change π g∈P
   rw[hπ]
   exact P.zero_mem
  have hz':=(h₀.mem_or_mem hz).resolve_left (fun h=>hn (Ideal.mem_bot.mp h))
  exact lt_irrefl _ (hf'.dim_lt (le_refl _) hz' h₀.ne_top)
 exact hy.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr high) hu.le)
theorem Route.cut_flow(h:Route N π U T D Λ W n z low)
  (hs:E≤D)(q:Rates U T D Λ W n z low v)(s:Shift U T n z low v (t/Λ) c b)
  (ho:∀i∈U, ∀x∈E,(T i).order x (t-N.top ((T i).center.comap π)))
  (hz:∀i∈U, ∀x∈E,x∈(T i).center):
  Flow D E U T (scaledCash n Λ W v) c c n:=by
 refine⟨h.cascade q,hs,s.scale,fun i hi=>s.scale i hi.le,hz,?_,fun _ _ _ _ _ _ _=>le_rfl⟩
 intro j hj i hi hd
 have hu:=s.shift i hi j hj hd
 have hx:=hu.trans (mul_le_mul_of_nonneg_left
  (division_gap h.unit le_rfl (h.ceiling i hi))
  (mul_nonneg (s.scale j hj.le) (q.nonneg _ hj.le _ hi)))
 exact⟨_,ho i hi,scaled_transfer h.unit h.vol.le hj hx⟩
theorem Clocked.cut_sum(H:Clocked N π D Λ)(ht:t≤N.T)
  (p:Stage D E ⊥ n d)(he:(t:ℚ)/Λ=a)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh:∀i∈U,Site N π D Λ (d 0) n (L i) (z i) (q i) (k i) (low i))
  (hd:∀i∈U, ∀j<n,k i≤j→z i≤low i (j+1))
  (hy:∀i∈U,low i n≤a)
  (hc:Factors n c b)(ha:∀i∈U,Balance n a (z i) (low i) (k i) c b)
  (hg:g≠0)(hE:E≤discount (panel N π t) (π g))
  (hout:∀i∈U,g∉(L i).comap π)(hcut:CutInside D E ρ):
  (∑i∈U,rise a (z i) (low i) (q i) (k i) n)≤cutStream ρ c n (ratio d):=by
 choose m hp hm using fun i:U=>(hh i i.property).probe
 let P:=fun i:U=>(hp i).some
 have hW:(0:ℚ)<d 0:=Nat.cast_pos.mpr (p.positive _ (Nat.zero_le _))
 have hr:=make_route (U:=U.attach) (z:=fun i=>z i) (low:=fun i=>low i)
  P H.unit hW p.good H.cap
  (fun i _ j _ h=>Subtype.ext (hn i i.property j j.property h))
  (fun i _=>(hh i i.property).ceiling)
  (fun i _=>(hh i i.property).cut_ready H.unit p ht (he.symm ▸ hy i i.property)
    hE (hout i i.property))
 have hs:BaseRates U.attach (fun i=>(P i).T) D Λ (d 0) n
   (fun i=>z i) (fun i=>low i) (fun i=>q i) (fun i=>k i):=by
  refine⟨fun i _=>(hh i i.property).nonneg,?_,?_,fun i _=>hd i i.property⟩
  · intro i _;rw[(P i).center];exact(hh i i.property).size
  intro i _
  rw[(P i).center]
  have hu:=(P i).bound
  rw[(hh i i.property).size] at hu
  refine le_trans (mul_le_mul_of_nonneg_left hu ?_) (hm i)
  exact div_nonneg (mul_nonneg (hh i i.property).nonneg hW.le) (pow_pos H.unit _).le
 have hh₀:=hs.shift hc (fun i _=>ha i i.property)
 have hq:=hs.rates (a:=a) (fun i _=>(ha i i.property).active.le)
 subst a
 have level (i:U):∀x∈E,(P i).T.order x (t-N.top ((P i).T.center.comap π)):=by
  have hv:van N ((L i).comap π) g=0:=
   Nat.eq_zero_of_not_pos (mt (van_pos N ((P i).prime.comap π) hg).mp (hout i i.property))
  have hx:=(P i).removed t ht (π g) 1 g (mul_one _).symm hg
  rw[hv,Nat.sub_zero] at hx
  rw[(P i).center]
  exact fun x hx'=>hx x (hE hx')
 have through (i:U):∀x∈E,x∈(P i).T.center:=by
  have hv:=((hh i i.property).ceiling).trans_lt (ha i i.property).active
  have hx:=(Nat.cast_lt (α:=ℚ)).mp ((div_lt_div_iff_of_pos_right H.unit).mp hv)
  intro f hf
  have hf':=level i f hf
  rw[(P i).center] at hf' ⊢
  exact(P i).vanish _ _ hf' (Nat.sub_pos_of_lt hx)
 have hf:=hr.cut_flow hcut.2.1 hq hh₀ (fun i _=>level i) (fun i _=>through i)
 rw[←Finset.sum_attach]
 exact hf.cut_cost p hc.one hr.initial hcut
end Atlas71.Multi
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace Iris71
def ClockStep(u s δ b Q r x y z:ℚ):Prop:=
 let α:=min 1 ((s+b)/(u+b))
 let β:=if u≤ s then 1 else (δ+b)/(u+b)
 let γ:=b/(u+b)
 0≤x∧0≤y∧0≤z∧z≤y∧y≤x^2∧x*z≤y^2 ∧
  Q*u*min u s*min u δ/δ ≤
   r-(1-α*r)*x-α*(1-β*r)*y-α*β*(1-γ*r)*z
def ClockSlices(R u s δ b Q:ℚ):Prop:=
 ∃L:ℕ→ℚ,L 0=R∧L 672=0 ∧
  ∀i<672,L i≤L (i+1)∨ ∃x y z:ℚ,
   L i≤L (i+1)+4*(103/69200)*z ∧
   ClockStep u s δ b Q (1-(i:ℚ)/672) x y z
end Iris71
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
namespace Iris71
def JointStep(u s δ b Q r v t a T Δ:ℚ):Prop:=
 Δ≤0∨ ∃X₀ Y₀ Z₀ U V D:ℚ,
  ClockStep u s δ b Q r X₀ Y₀ Z₀ ∧
  0<U∧U≤r∧0<V∧V≤U^2∧0≤D∧U*D≤V^2 ∧
  0≤4*X₀-3*U∧4*X₀-3*U≤r ∧
  Δ≤4*(103/69200)*Z₀∧Δ≤(103/69200)*(3*(4*X₀-3*U)*V+D) ∧
  (max 0 (v-t-a*(r-U)))^2≤T^2*(U^2-V)
def JointSlices(R u s δ b Q v t a T:ℚ):Prop:=
 ∃L:ℕ→ℚ,L 0=R∧L 672=0 ∧
  ∀i<(672:ℕ),JointStep u s δ b Q (1-(i:ℚ)/672) v t a T (L i-L (i+1))
end Iris71
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
namespace Iris71.JointStep
private theorem cancel_positive{c a b:ℚ}(hc:0<c)(h:c*a≤c*b):a≤b:=
 le_of_not_gt fun h'=>(not_lt_of_ge h) (mul_lt_mul_of_pos_left h' hc)
def plane(r lam η x A B C ρ w U:ℚ):ℚ:=
 A*U+(B+C)*((1+w^2-2*lam*w)*U+2*w*(lam*r-η))+3*C*(ρ*(4*x-3*U)+(1-ρ)*r)
def gate(u s δ b Q r t x y:ℚ):Prop:=
 let α:=min 1 ((s+b)/(u+b))
 let β:=if u≤ s then 1 else (δ+b)/(u+b)
 let γ:=b/(u+b)
 r-(1-α*r)*x-α*(1-β*r)*y-α*β*(1-γ*r)*t≤Q*u*min u s*min u δ/δ
structure SupportAt(u s δ b Q r v z a T t x y A B C ρ w d:ℚ):Prop where
 tpos:0≤t
 xpos:0≤x
 ybound:y^2≤x*t
 cut:r≤x∨gate u s δ b Q r t x y
 left:0<A
 middle:0<B
 right:0<C
 lo:0≤ρ
 hi:ρ≤1
 slope:0≤w
 start:plane r (a/T) ((v-z)/T) x A B C ρ w 0≤d
 finish:plane r (a/T) ((v-z)/T) x A B C ρ w r≤d
 price:d^3≤108*A*B*C*t
private theorem clock_cut{α β γ r x y Z₀ X₀ Y₀ t K:ℚ}
  (ha:0<α)(ha':α≤1)(hb:0<β)(hb':β≤1)
  (hg:0≤γ)(hg':γ<1)(hr:0≤r)(hr':r≤1)
  (hc:K≤r-(1-α*r)*X₀-α*(1-β*r)*Y₀-α*β*(1-γ*r)*Z₀)
  (hg0:r-(1-α*r)*x-α*(1-β*r)*y-α*β*(1-γ*r)*t≤K)
  (hx:0≤x)(hy:0≤Y₀)(hZ:t<Z₀)(hZ0:0≤Z₀)
  (hyb:y^2≤x*t)(hyB:X₀*Z₀≤Y₀^2):X₀≤x:=by
 by_contra! h
 have hyy:y≤Y₀:=by
  have h2:=hyb.trans ((mul_le_mul_of_nonneg_left hZ.le hx).trans
   ((mul_le_mul_of_nonneg_right h.le hZ0).trans hyB))
  nlinarith
 have h1:0≤1-α*r:=sub_nonneg.mpr (by nlinarith only[mul_le_mul_of_nonneg_left hr' ha.le,ha'])
 have h2:0≤1-β*r:=sub_nonneg.mpr (by nlinarith only[mul_le_mul_of_nonneg_left hr' hb.le,hb'])
 have h3:0<1-γ*r:=sub_pos.mpr (by nlinarith only[mul_le_mul_of_nonneg_left hr' hg,hg'])
 linarith only[hc,hg0,mul_le_mul_of_nonneg_left h.le h1,
  mul_le_mul_of_nonneg_left hyy (mul_nonneg ha.le h2),
  mul_lt_mul_of_pos_left hZ (mul_pos (mul_pos ha hb) h3)]
theorem gate_le{u s δ b Q r X₀ Y₀ Z₀ x y t:ℚ}
  (hc:ClockStep u s δ b Q r X₀ Y₀ Z₀)
  (hu:0<u)(hs:0<s)(hd:0<δ)(hds:δ≤ s)
  (hb:0≤b)(hr:0≤r)(hR:r≤1)
  (hgate:gate u s δ b Q r t x y)
  (hx:0≤x)(hy:y^2≤x*t)(hZ:t<Z₀):X₀≤x:=by
 obtain⟨_,hY,hZ0,_,_,hyB,hc⟩:=hc
 have hβ:(if u≤ s then (1:ℚ) else (δ+b)/(u+b))≤1:=by
  split
  · exact le_rfl
  · apply(div_le_iff₀ (by positivity:0<u+b)).mpr
    linarith
 have hγ:b/(u+b)<1:=by
  apply(div_lt_iff₀ (by positivity:0<u+b)).mpr
  linarith
 exact clock_cut (α:=min 1 ((s+b)/(u+b))) (by positivity) (min_le_left _ _)
  (by split<;>positivity) hβ (by positivity) hγ hr hR hc hgate hx hY hZ hZ0 hy hyB
private theorem tangent{v z a r U T V w:ℚ}
  (hU:0<U)(hT:0<T)(hw:0≤w)
  (hm:(max 0 (v-z-a*(r-U)))^2≤T^2*(U^2-V)):
  V/U≤(1+w^2-2*(a/T)*w)*U+2*w*((a/T)*r-(v-z)/T):=by
 apply(div_le_iff₀ hU).mpr
 apply cancel_positive (pow_pos hT 2)
 have hmul:T^2*(((1+w^2-2*(a/T)*w)*U+2*w*((a/T)*r-(v-z)/T))*U) =
   T^2*U^2+(w*T*U)^2-2*w*T*U*(v-z-a*(r-U)):=by
  field_simp
  ring
 rw[hmul]
 have hl:=mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) (v-z-a*(r-U)))
  (show 0≤w*T*U by positivity)
 linarith only[hm,hl,sq_nonneg (max 0 (v-z-a*(r-U))-w*T*U)]
private theorem amgm{i j k:ℚ}(hi:0≤ i)(hj:0≤j)(hk:0≤k):
  27*i*j*k≤(i+j+k)^3:=by
 linarith only[mul_nonneg hi (sq_nonneg (j-k)),mul_nonneg hj (sq_nonneg (i-k)),
  mul_nonneg hk (sq_nonneg (i-j)),
  mul_nonneg (add_nonneg (add_nonneg hi hj) hk)
   (add_nonneg (add_nonneg (sq_nonneg (i-j)) (sq_nonneg (j-k))) (sq_nonneg (k-i)))]
private theorem plane_bound{lam η r U x A B C ρ w d:ℚ}
  (hU:0<U)(hUr:U≤r)
  (hs:plane r lam η x A B C ρ w 0≤d)
  (he:plane r lam η x A B C ρ w r≤d):
  plane r lam η x A B C ρ w U≤d:=by
 apply cancel_positive (hU.trans_le hUr)
 have h0:=mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hUr)
 have h1:=mul_le_mul_of_nonneg_left he hU.le
 unfold plane at h0 h1 ⊢
 linarith only[h0,h1]
private theorem combine{A B C U q e d t:ℚ}
  (ha:0<A)(hb:0<B)(hc:0<C)
  (hU:0<U)(hq:0<q)(he:0≤e)
  (hs:A*U+B*q+C*(q+3*e)≤d)
  (hd:d^3≤108*A*B*C*t):
  U*q*(q+3*e)≤4*t:=by
 have h:=amgm (mul_pos ha hU).le (mul_pos hb hq).le
  (show 0≤C*(q+3*e) by positivity)
 have h':=h.trans (pow_le_pow_left₀ (by positivity) hs 3)
 apply cancel_positive (show 0<27*A*B*C by positivity)
 linarith only[h',hd]
private theorem lower{U V D e:ℚ}
  (hU:0<U)(hd:U*D≤V^2):
  3*e*V+D≤U*(V/U)*(V/U+3*e):=by
 have hv:U*(V/U)=V:=by field_simp
 have hD:D≤U*(V/U)^2:=by
  apply cancel_positive hU
  calc
   U*D≤V^2:=hd
   _=(U*(V/U))^2:=by rw[hv]
   _=U*(U*(V/U)^2):=by ring
 calc
  _=3*e*(U*(V/U))+D:=by rw[hv]
  _≤3*e*(U*(V/U))+U*(V/U)^2:=by linarith only[hD]
  _=_:=by ring
theorem bound_at{u s δ b Q r v z a T Δ t x y A B C ρ w d:ℚ}
  (hc:JointStep u s δ b Q r v z a T Δ)
  (hu:0<u)(hs:0<s)(hd:0<δ)(hds:δ≤ s)
  (hb:0≤b)(hr:0≤r)(hR:r≤1)(hT:0<T)
  (h:SupportAt u s δ b Q r v z a T t x y A B C ρ w d):
  Δ≤4*(103/69200)*t:=by
 have ht:=h.tpos
 rcases hc with hΔ | ⟨X₀,Y₀,Z₀,U,V,D,hc,hU,hUr,hV,_,_,hD,he,hEr,hZ,hΔ,hm⟩
 · exact hΔ.trans (by positivity)
 by_contra! hgt
 have hx:X₀≤x:=by
  rcases h.cut with hx | hg
  · linarith only[hUr,hEr,hx]
  · exact gate_le hc hu hs hd hds hb hr hR hg h.xpos h.ybound (by linarith only[hZ,hgt])
 have he':4*X₀-3*U≤ρ*(4*x-3*U)+(1-ρ)*r:=by
  linarith only[mul_le_mul_of_nonneg_left hx h.lo,
   mul_le_mul_of_nonneg_left hEr (sub_nonneg.mpr h.hi)]
 have hq:=tangent hU hT h.slope hm
 have hplane:=plane_bound hU hUr h.start h.finish
 unfold plane at hplane
 have hs':A*U+B*(V/U)+C*(V/U+3*(4*X₀-3*U))≤d:=by
  linarith only[hplane,mul_le_mul_of_nonneg_left hq (add_pos h.middle h.right).le,
   mul_le_mul_of_nonneg_left he' h.right.le]
 have hfinal:=(lower (e:=4*X₀-3*U) hU hD).trans
  (combine h.left h.middle h.right hU (div_pos hV hU) he hs' h.price)
 linarith only[hgt,hΔ,hfinal]
abbrev Support(u s δ b Q r v z a T t x y A B C ρ w d:ℚ):=
 SupportAt u s δ b Q r v z a T (t^3) x y A B C ρ w d
theorem bound{u s δ b Q r v z a T Δ t x y A B C ρ w d:ℚ}
  (hc:JointStep u s δ b Q r v z a T Δ)
  (hu:0<u)(hs:0<s)(hd:0<δ)(hds:δ≤ s)
  (hb:0≤b)(hr:0≤r)(hR:r≤1)(hT:0<T)
  (h:Support u s δ b Q r v z a T t x y A B C ρ w d):
  Δ≤4*(103/69200)*t^3:=bound_at hc hu hs hd hds hb hr hR hT h
end Iris71.JointStep
namespace Iris71.JointSlices
open Finset
theorem bound{R u s δ b Q v z a T:ℚ}
  (hc:JointSlices R u s δ b Q v z a T)
  (hu:0<u)(hs:0<s)(hd:0<δ)(hds:δ≤ s)
  (hb:0≤b)(hT:0<T)
  (t:ℕ→ℚ)
  (h:∀i<(672:ℕ), ∃x y A B C ρ w d:ℚ,
   JointStep.Support u s δ b Q (1-(i:ℚ)/672) v z a T (t i) x y A B C ρ w d):
  R≤4*(103/69200)*∑i∈range 672,(t i)^3:=by
 obtain⟨L,l0,lend,step⟩:=hc
 have tel (n:ℕ):(∑i∈range n,(L i-L (i+1)))=L 0-L n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[sum_range_succ,ih]
   ring
 rw[mul_sum,←l0,←sub_zero (L 0),←lend,←tel 672]
 refine sum_le_sum fun i hi=> ?_
 have hi0:=mem_range.mp hi
 have hir:(i:ℚ)<672:=by exact_mod_cast hi0
 have hi':(0:ℚ)≤ i:=by positivity
 obtain⟨x,y,A,B,C,ρ,w,d,H⟩:=h i hi0
 exact JointStep.bound (step i hi0) hu hs hd hds hb
  (by linarith only[hir]) (by linarith only[hi']) hT H
end Iris71.JointSlices
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
namespace Iris71.JointStep
def mix(p x y:ℚ):=(1-p)*x+p*y
structure Span(u s δ b Q v z a T r₀ r₁ D₀ D₁ x₀ x₁ y₀ y₁ d₀ d₁ A B C ρ w:ℚ):Prop where
 fst:SupportAt u s δ b Q r₀ v z a T D₀ x₀ y₀ A B C ρ w d₀
 snd:SupportAt u s δ b Q r₁ v z a T D₁ x₁ y₁ A B C ρ w d₁
 order:r₀≤r₁
 lo:0≤d₀
 hi:0≤d₁
 branch:(r₀≤x₀∧r₁≤x₁) ∨
  (gate u s δ b Q r₀ D₀ x₀ y₀∧gate u s δ b Q r₁ D₁ x₁ y₁ ∧
   let β:=if u≤ s then (1:ℚ) else (δ+b)/(u+b)
   let γ:=b/(u+b)
   x₀+β*y₀+β*γ*D₀≤x₁+β*y₁+β*γ*D₁)
variable{p:ℚ}
theorem mix_nonneg{x y:ℚ}(hp:0≤p)(hp':p≤1)(hx:0≤x)
  (hy:0≤y):0≤ mix p x y:=
 add_nonneg (mul_nonneg (sub_nonneg.mpr hp') hx) (mul_nonneg hp hy)
theorem mix_le{x y z t:ℚ}(hp:0≤p)(hp':p≤1)(hx:x≤z)
  (hy:y≤t):mix p x y≤ mix p z t:=
 add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hp'))
  (mul_le_mul_of_nonneg_left hy hp)
theorem mix_sq{x₀ x₁ y₀ y₁ D₀ D₁:ℚ}
  (hp:0≤p)(hp':p≤1)(hx:0≤x₀)(hx':0≤x₁)
  (hd:0≤D₀)(hd':0≤D₁)
  (h:y₀^2≤x₀*D₀)(h':y₁^2≤x₁*D₁):
  (mix p y₀ y₁)^2≤ mix p x₀ x₁*mix p D₀ D₁:=by
 have h4:=mul_le_mul h h' (sq_nonneg _) (mul_nonneg hx hd)
 have h2:(2*y₀*y₁)^2≤(x₀*D₁+x₁*D₀)^2:=by
  linarith only[h4,sq_nonneg (x₀*D₁-x₁*D₀)]
 have h3:2*y₀*y₁≤x₀*D₁+x₁*D₀:=by
  nlinarith only[h2,add_nonneg (mul_nonneg hx hd') (mul_nonneg hx' hd)]
 unfold mix
 linarith only[mul_le_mul_of_nonneg_left h (sq_nonneg (1-p)),
  mul_le_mul_of_nonneg_left h' (sq_nonneg p),
  mul_le_mul_of_nonneg_left h3 (mul_nonneg hp (sub_nonneg.mpr hp'))]
theorem mix_price{d₀ d₁ D₀ D₁ c:ℚ}
  (hp:0≤p)(hp':p≤1)(h₀:0≤d₀)(h₁:0≤d₁)
  (hx:d₀^3≤c*D₀)(hy:d₁^3≤c*D₁):
  (mix p d₀ d₁)^3≤c*mix p D₀ D₁:=by
 have h2:0≤2-p:=by linarith
 have h3:0≤p*(1-p)*(d₁-d₀)^2*((2-p)*d₀+(1+p)*d₁):=
  mul_nonneg (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp')) (sq_nonneg _))
   (add_nonneg (mul_nonneg h2 h₀) (by positivity))
 have h4:=mix_le hp hp' hx hy
 unfold mix at h4 ⊢
 linarith only[h3,h4]
private theorem mix_plane{r₀ r₁ x₀ x₁ d₀ d₁ U₀ U₁ A B C ρ w lam η:ℚ}
  (hp:0≤p)(hp':p≤1)
  (hs:plane r₀ lam η x₀ A B C ρ w U₀≤d₀)
  (he:plane r₁ lam η x₁ A B C ρ w U₁≤d₁):
  plane (mix p r₀ r₁) lam η (mix p x₀ x₁) A B C ρ w (mix p U₀ U₁)≤ mix p d₀ d₁:=by
 have h:=mix_le hp hp' hs he
 unfold mix plane at h ⊢
 linarith only[h]
private theorem mix_gate{r₀ r₁ x₀ x₁ y₀ y₁ D₀ D₁ α β γ P:ℚ}
  (hp:0≤p)(hp':p≤1)(ha:0≤α)(hr:r₀≤r₁)
  (h:r₀-(1-α*r₀)*x₀-α*(1-β*r₀)*y₀-α*β*(1-γ*r₀)*D₀≤P)
  (h':r₁-(1-α*r₁)*x₁-α*(1-β*r₁)*y₁-α*β*(1-γ*r₁)*D₁≤P)
  (hm:x₀+β*y₀+β*γ*D₀≤x₁+β*y₁+β*γ*D₁):
  mix p r₀ r₁-(1-α*mix p r₀ r₁)*mix p x₀ x₁
   - α*(1-β*mix p r₀ r₁)*mix p y₀ y₁
   - α*β*(1-γ*mix p r₀ r₁)*mix p D₀ D₁≤P:=by
 have hsum:=mix_le hp hp' h h'
 have hmul:=mul_le_mul_of_nonneg_left hm
  (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hr))
   (mul_nonneg hp (sub_nonneg.mpr hp')))
 unfold mix at hsum ⊢
 linarith only[hsum,hmul]
variable{u s δ b Q v z a T r₀ r₁ D₀ D₁ x₀ x₁ y₀ y₁ d₀ d₁ A B C ρ w:ℚ}
theorem Span.interp(h:Span u s δ b Q v z a T r₀ r₁ D₀ D₁ x₀ x₁ y₀ y₁ d₀ d₁ A B C ρ w)
  (hu:0<u)(hs:0<s)(hb:0≤b)(hp:0≤p)(hp':p≤1):
  SupportAt u s δ b Q (mix p r₀ r₁) v z a T (mix p D₀ D₁)
   (mix p x₀ x₁) (mix p y₀ y₁) A B C ρ w (mix p d₀ d₁):=by
 have h0:=h.fst
 have h1:=h.snd
 refine⟨mix_nonneg hp hp' h0.tpos h1.tpos,mix_nonneg hp hp' h0.xpos h1.xpos,
  mix_sq hp hp' h0.xpos h1.xpos h0.tpos h1.tpos h0.ybound h1.ybound, ?_,
  h0.left,h0.middle,h0.right,h0.lo,h0.hi,h0.slope,?_,
  mix_plane hp hp' h0.finish h1.finish,mix_price hp hp' h.lo h.hi h0.price h1.price⟩
 · rcases h.branch with ⟨hx,hx'⟩|⟨g₀,g₁,hg⟩
   · exact Or.inl (mix_le hp hp' hx hx')
   exact Or.inr (mix_gate hp hp' (by positivity) h.order g₀ g₁ hg)
 simpa only[mix,mul_zero,add_zero] using mix_plane hp hp' h0.start h1.start
theorem Span.bound{r Δ:ℚ}
  (h:Span u s δ b Q v z a T r₀ r₁ D₀ D₁ x₀ x₁ y₀ y₁ d₀ d₁ A B C ρ w)
  (hc:JointStep u s δ b Q r v z a T Δ)
  (hu:0<u)(hs:0<s)(hd:0<δ)(hds:δ≤ s)
  (hb:0≤b)(hr:0≤r)(hR:r≤1)(hT:0<T)
  (hp:0≤p)(hp':p≤1)(eq:r=(1-p)*r₀+p*r₁):
  Δ≤4*(103/69200)*((1-p)*D₀+p*D₁):=by
 subst r
 exact bound_at hc hu hs hd hds hb hr hR hT (h.interp hu hs hb hp hp')
private theorem pair_sum(F:ℕ→ℚ){l m:ℕ}(h:l< m)(D:ℚ)
  (step:∀n< m-l,F (l+n+1)-F (l+n)+F (m-n)-F (m-n-1)≤D):
  F m≤F l+((m:ℚ)-l)*D/2:=by
 have partial_sum (n:ℕ) (hn:n≤ m-l):F (l+n)-F l+F m-F (m-n)≤(n:ℚ)*D:=by
  induction n with
  | zero=>simp
  | succ n ih=>
   have it:=ih (by omega)
   have ht:=step n (by omega)
   rw[Nat.add_succ,Nat.cast_succ,show m-(n+1)=m-n-1 by omega]
   linarith only[it,ht]
 have hf:=partial_sum (m-l) le_rfl
 rw[show l+(m-l)=m by omega,show m-(m-l)=l by omega,Nat.cast_sub h.le] at hf
 linarith only[hf]
private theorem pair_weight{l m n:ℕ}(hn:n< m-l):
  ∃p:ℚ,0≤p∧p≤1 ∧
   (l:ℚ)+n+1=(1-p)*(l+1)+p*m∧(m:ℚ)-n=(1-(1-p))*(l+1)+(1-p)*m:=by
 have hn':(l:ℚ)+n+1≤ m:=by exact_mod_cast (show l+n+1≤ m by omega)
 by_cases he:l+1=m
 · have hm:(l:ℚ)+1=m:=by exact_mod_cast he
   have hz:n=0:=by omega
   refine⟨1/2,by norm_num,by norm_num,?_,?_⟩<;>rw[hz,Nat.cast_zero]<;>linarith
 have hg:(l:ℚ)+1< m:=by exact_mod_cast (show l+1< m by omega)
 have hd:0<(m:ℚ)-(l+1):=sub_pos.mpr hg
 let p:=(n:ℚ)/((m:ℚ)-(l+1))
 have hv:p*((m:ℚ)-(l+1))=n:=div_mul_cancel₀ _ hd.ne'
 refine⟨p,by unfold p;positivity,(div_le_iff₀ hd).2 (by linarith),?_,?_⟩ <;>
  linarith only[hv]
theorem Span.sum{L:ℕ→ℚ}{l m:ℕ}
  (h:Span u s δ b Q v z a T r₀ r₁ D₀ D₁ x₀ x₁ y₀ y₁ d₀ d₁ A B C ρ w)
  (sl:∀i<(672:ℕ),
   JointStep u s δ b Q (1-(i:ℚ)/672) v z a T (L i-L (i+1)))
  (hu:0<u)(hs:0<s)(hd:0<δ)(hds:δ≤ s)
  (hb:0≤b)(hT:0<T)(hl:l< m)(hm:m≤672)
  (hr₀:r₀=((l:ℚ)+1)/672)(hr₁:r₁=(m:ℚ)/672):
  L (672-m)≤L (672-l)+4*(103/69200)*((m:ℚ)-l)*(D₀+D₁)/2:=by
 have aux (k:ℕ) (hk:0<k) (hk':k≤672)
   (p:ℚ)(hp:0≤p)(hp':p≤1)
   (he:(k:ℚ)=(1-p)*(l+1)+p*m):
   L (672-k)-L (672-(k-1))≤4*(103/69200)*((1-p)*D₀+p*D₁):=by
  have sp:=sl (672-k) (by omega)
  rw[show 672-k+1=672-(k-1) by omega,Nat.cast_sub hk'] at sp
  have hkq:(0:ℚ)<k:=by positivity
  have hkq':(k:ℚ)≤672:=by exact_mod_cast hk'
  apply h.bound sp hu hs hd hds hb _ _ hT hp hp'
  · rw[hr₀,hr₁]
    norm_num
    linarith only[he]
  · norm_num;linarith
  · norm_num;linarith
 rw[show 4*(103/69200)*((m:ℚ)-l)*(D₀+D₁)/2 =
  ((m:ℚ)-l)*(4*(103/69200)*(D₀+D₁))/2 by ring]
 apply pair_sum (fun k=>L (672-k)) hl
 intro n hn
 obtain⟨p,hp,hp',hf,hg⟩:=pair_weight hn
 have h1:=aux (l+n+1) (by omega) (by omega) p hp hp' (by push_cast;exact hf)
 have h2:=aux (m-n) (by omega) (by omega) (1-p) (by linarith) (by linarith)
  (by rw[Nat.cast_sub (by omega:n≤ m)];exact hg)
 rw[Nat.add_sub_cancel] at h1
 linarith only[h1,h2]
end Iris71.JointStep
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
namespace Iris71.ClockSlices
def den:ℕ:=200*100000000^2*5165000
def mass(u:ℕ):=7507*u*min u 7100000*min u 5165000
def reach(u:ℕ):=min u 7100000+170000
def reach₂(u:ℕ):=(if u≤7100000 then u else 5165000)+170000
def tall(u:ℕ):=u+170000
structure Stamp where
 a:ℕ
 b:ℕ
 c:ℕ
 d:ℕ
 e:ℕ
 f:ℕ
 g:ℕ
 h:ℕ
def stamp(u:ℕ):Stamp:=
 let A:=reach u
 let B:=reach₂ u
 let D:=tall u
 let W:=65536
 ⟨den*D^3*W^3,den*A*D^2*W^2,den*A*B*D*W,den*A*B*170000,
  mass u*D^3*W^3,D^3*W^2*den,A*D^2*W*den,A*B*D*den⟩
def Stamp.good(p:Stamp)(i q:ℕ):Prop:=
 i*(p.a+q*(p.b+q*(p.c+q*p.d)))≤672*(p.e+q*(p.f+q*(p.g+q*p.h)))
instance (p:Stamp) (i q:ℕ):Decidable (p.good i q):=by unfold Stamp.good;infer_instance
def Stamp.test(p:Stamp):ℕ→ℕ→ℕ→Bool
 | 0,_,_=>true
 | n+1,w,b=>
  if w=0 then decide (p.good (n+1) 0)
  else
   let q:=w%65536
   decide (p.good (n+1) q∧q*672≤(n+1)*65536∧q^3≤b) &&
    p.test n (w/65536) (b-q^3)
end Iris71.ClockSlices
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
namespace Iris71.ClockSlices
def envelope(a d c r q:ℚ):ℚ:=
 (r-q)*(1+a*q+a*d*q^2)+a*d*c*r*q^3
theorem envelope_mono{a b c d e f q r:ℚ}
  (ha:0<a)(hb:0<b)(hc:0<c)(h₁:a≤d)(h₂:b≤e)(h₃:c≤f)
  (hq:0≤q)(hr:q≤r):envelope a b c r q≤envelope d e f r q:=by
 have h:=sub_nonneg.mpr hr
 have h₄:=hq.trans hr
 have h₅:=ha.trans_le h₁
 have h₆:=hb.trans_le h₂
 have h₇:=hc.trans_le h₃
 unfold envelope
 gcongr
theorem cube{a d c r x y z q:ℚ}
  (ha:0<a)(ha':a≤1)(hd:0<d)(hd':d≤1)
  (hc:0<c)(hc':c<1)(hr:r≤1)(hq:0≤q)
  (hx:0≤x)(hy:0≤y)(hz:z≤y)(hyx:y≤x^2)(hxy:x*z≤y^2)
  (he:envelope a d c r q≤r-(1-a*r)*x-a*(1-d*r)*y-a*d*(1-c*r)*z):
  z≤q^3:=by
 by_contra! h
 have hzp:0<z:=lt_of_le_of_lt (by positivity) h
 have hxp:0<x:=by
  rcases hx.eq_or_lt with h₀|h₀
  · rw[←h₀,zero_pow (by decide:2≠(0:ℕ))] at hyx
    exact False.elim ((hzp.trans_le (hz.trans hyx)).false)
  exact h₀
 have hzx:z≤x^3:=by
  apply le_of_mul_le_mul_left _ hxp
  calc
   x*z≤y^2:=hxy
   _≤(x^2)^2:=pow_le_pow_left₀ hy hyx _
   _=x*x^3:=by ring
 have hqx:q≤x:=
  le_of_pow_le_pow_left₀ (by decide:3≠(0:ℕ)) hx (h.le.trans hzx)
 have hqy:q^2≤y:=by
  apply le_of_pow_le_pow_left₀ (by decide:2≠(0:ℕ)) hy
  calc
   (q^2)^2=q*q^3:=by ring
   _≤x*z:=mul_le_mul hqx h.le (by positivity) hx
   _≤y^2:=hxy
 have h₁:=mul_le_mul_of_nonneg_left hqx (sub_nonneg.mpr
  ((mul_le_of_le_one_right ha.le hr).trans ha'))
 have h₂:=mul_le_mul_of_nonneg_left hqy (mul_nonneg ha.le (sub_nonneg.mpr
  ((mul_le_of_le_one_right hd.le hr).trans hd')))
 have h₃:=mul_lt_mul_of_pos_left h (mul_pos (mul_pos ha hd) (sub_pos.mpr
  ((mul_le_of_le_one_right hc.le hr).trans_lt hc')))
 unfold envelope at he
 linarith only[he,h₁,h₂,h₃]
private theorem good_upper(u j q:ℕ)(h:(stamp u).good j q):
  envelope ((reach u:ℚ)/tall u) ((reach₂ u:ℚ)/tall u) (170000/(tall u:ℚ))
   ((j:ℚ)/672) ((q:ℚ)/65536)≤(mass u:ℚ)/den:=by
 have ht:0<(tall u:ℚ):=by unfold tall;positivity
 have hd:0<(den:ℚ):=by unfold den;positivity
 have hh:(j:ℚ)*((den:ℚ)*(tall u:ℚ)^3*65536^3 +
   (q:ℚ)*((den:ℚ)*reach u*(tall u:ℚ)^2*65536^2 +
    (q:ℚ)*((den:ℚ)*reach u*reach₂ u*tall u*65536 +
     (q:ℚ)*((den:ℚ)*reach u*reach₂ u*170000)))) ≤
  672*((mass u:ℚ)*(tall u:ℚ)^3*65536^3 +
   (q:ℚ)*((tall u:ℚ)^3*65536^2*den +
    (q:ℚ)*((reach u:ℚ)*(tall u:ℚ)^2*65536*den +
     (q:ℚ)*((reach u:ℚ)*reach₂ u*tall u*den)))):=by
  dsimp only[Stamp.good,stamp] at h
  exact_mod_cast h
 unfold envelope
 field_simp
 linarith only[hh]
structure Frame(n:ℕ) (u s δ b Q:ℚ):Prop where
 α₀:0< min 1 ((s+b)/(u+b))
 α:min 1 ((s+b)/(u+b))≤(reach n:ℚ)/tall n
 β₀:0< if u≤ s then (1:ℚ) else (δ+b)/(u+b)
 β₁:(if u≤ s then (1:ℚ) else (δ+b)/(u+b))≤1
 β:(if u≤ s then (1:ℚ) else (δ+b)/(u+b))≤(reach₂ n:ℚ)/tall n
 γ₀:0<b/(u+b)
 γ₁:b/(u+b)<1
 γ:b/(u+b)≤170000/(tall n:ℚ)
 k:(mass n:ℚ)/den≤Q*u*min u s*min u δ/δ
variable{n j q:ℕ}{u s δ b Q R x y z:ℚ}
theorem Frame.limit(h:Frame n u s δ b Q)
  (hs:ClockStep u s δ b Q ((j:ℚ)/672) x y z)
  (hj:j≤672)(hq:q*672≤j*65536)(hg:(stamp n).good j q):
  z≤((q:ℚ)/65536)^3:=by
 obtain⟨hx,hy,_,hz,hyx,hxy,he⟩:=hs
 have h₀:(q:ℚ)/65536≤(j:ℚ)/672:=by
  rw[div_le_div_iff₀ (by norm_num) (by norm_num)]
  exact_mod_cast hq
 have h₁:(j:ℚ)/672≤1:=by
  rw[div_le_one (by norm_num)]
  exact_mod_cast hj
 refine cube h.α₀ (min_le_left _ _) h.β₀ h.β₁ h.γ₀ h.γ₁ h₁ (by positivity)
  hx hy hz hyx hxy (le_trans ?_ ((good_upper n j q hg).trans (h.k.trans he)))
 exact envelope_mono h.α₀ h.β₀ h.γ₀ h.α h.β h.γ (by positivity) h₀
end Iris71.ClockSlices
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Iris71.ClockSlices
def endCoeff(a A B C D:ℕ):=A+a*(B+a*(C+a*D))
def midCoeff(a b A B C D:ℕ):=3*A+(2*a+b)*B+a*(a+2*b)*C+3*a*a*b*D
def Stamp.tile(p:Stamp)(l h a b:ℕ):Bool:=
 let p₀:=endCoeff a p.a p.b p.c p.d
 let p₁:=midCoeff a b p.a p.b p.c p.d
 let p₂:=midCoeff b a p.a p.b p.c p.d
 let p₃:=endCoeff b p.a p.b p.c p.d
 let q₀:=endCoeff a p.e p.f p.g p.h
 let q₁:=midCoeff a b p.e p.f p.g p.h
 let q₂:=midCoeff b a p.e p.f p.g p.h
 let q₃:=endCoeff b p.e p.f p.g p.h
 decide (l*p₀≤672*q₀∧l*p₁+h*p₀≤672*(q₀+q₁) ∧
  l*p₂+h*p₁≤672*(q₁+q₂)∧l*p₃+h*p₂≤672*(q₂+q₃)∧h*p₃≤672*q₃)
def cubic(A B C D:ℕ)(q:ℚ):=
 (A:ℚ)+q*((B:ℚ)+q*((C:ℚ)+q*(D:ℚ)))
def Stamp.fit(p:Stamp)(j:ℕ)(q:ℚ):Prop:=
 (j:ℚ)*cubic p.a p.b p.c p.d q≤672*cubic p.e p.f p.g p.h q
private theorem cubic_mix(a b A B C D:ℕ)(x y:ℚ)(h:x+y=1):
  cubic A B C D (a*x+b*y) =
   (endCoeff a A B C D:ℚ)*x^3+(midCoeff a b A B C D:ℚ)*x^2*y+
   (midCoeff b a A B C D:ℚ)*x*y^2+(endCoeff b A B C D:ℚ)*y^3:=by
 have hy:y=1-x:=by linarith
 rw[hy]
 unfold cubic endCoeff midCoeff
 push_cast
 ring
private theorem pieces{p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ l h:ℕ}{x y:ℚ}
  (h₀:l*p₀≤672*q₀)(h₁:l*p₁+h*p₀≤672*(q₀+q₁))
  (h₂:l*p₂+h*p₁≤672*(q₁+q₂))(h₃:l*p₃+h*p₂≤672*(q₂+q₃))
  (h₄:h*p₃≤672*q₃)(hx:0≤x)(hy:0≤y)(hxy:x+y=1):
  (l*x+h*y)*(p₀*x^3+p₁*x^2*y+p₂*x*y^2+p₃*y^3) ≤
   672*(q₀*x^3+q₁*x^2*y+q₂*x*y^2+q₃*y^3):=by
 have a:=mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr h₀) (by positivity:0≤x^4)
 have b:=mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr h₁) (by positivity:0≤x^3*y)
 have c:=mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr h₂) (by positivity:0≤x^2*y^2)
 have d:=mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr h₃) (by positivity:0≤x*y^3)
 have e:=mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr h₄) (by positivity:0≤y^4)
 push_cast at a b c d e
 have f:=congrArg (fun t:ℚ=>672*t*(q₀*x^3+q₁*x^2*y+q₂*x*y^2+q₃*y^3)) hxy
 linarith only[a,b,c,d,e,f]
theorem Stamp.tile_fit{p:Stamp}{l h a b j:ℕ}{x y:ℚ}
  (g:p.tile l h a b=true)(hx:0≤x)(hy:0≤y)
  (hxy:x+y=1)(hj:(j:ℚ)=l*x+h*y):
  p.fit j (a*x+b*y):=by
 simp only[Stamp.tile,decide_eq_true_eq] at g
 obtain⟨h₀,h₁,h₂,h₃,h₄⟩:=g
 rw[Stamp.fit,hj,cubic_mix _ _ _ _ _ _ _ _ hxy,cubic_mix _ _ _ _ _ _ _ _ hxy]
 exact pieces h₀ h₁ h₂ h₃ h₄ hx hy hxy
def primitive(a d j:ℚ):=
 let q:=a+j*d
 (j*(q+a)*(q^2+a^2)+2*(q^3-a^3)+d*(q^2-a^2))/4
theorem primitive_zero(a d:ℚ):primitive a d 0=0:=by
 unfold primitive
 ring
theorem primitive_next(a d j:ℚ):
  primitive a d (j+1)=primitive a d j+(a+(j+1)*d)^3:=by
 unfold primitive
 ring
def tilePrice(n a b:ℕ):=
 ((n-1)^2*a^3+(n+1)^2*b^3+(n*n-1)*a*b*(a+b)+(4*n-1))/(4*n)
theorem primitive_price{n:ℕ}(hn:0<n)(a b:ℕ):
  primitive a (((b:ℚ)-a)/n) n≤(tilePrice n a b:ℚ):=by
 let z:=(n-1)^2*a^3+(n+1)^2*b^3+(n*n-1)*a*b*(a+b)
 have h₀:z≤tilePrice n a b*(4*n):=by
  have h₁:=Nat.mod_lt (z+(4*n-1)) (by omega:0<4*n)
  have h₂:=Nat.mod_add_div (z+(4*n-1)) (4*n)
  change z≤((z+(4*n-1))/(4*n))*(4*n)
  rw[Nat.mul_comm]
  omega
 have hg:0<(n:ℚ):=by positivity
 have hnn:1≤n*n:=Nat.one_le_iff_ne_zero.mpr (by positivity)
 have he:primitive a (((b:ℚ)-a)/n) n*(4*n)=(z:ℚ):=by
  unfold primitive z
  push_cast [Nat.cast_sub hnn,Nat.cast_sub (by omega:1≤n)]
  field_simp
  ring
 apply le_of_mul_le_mul_right _ (by positivity:0<4*(n:ℚ))
 rw[he]
 exact_mod_cast h₀
end Iris71.ClockSlices
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
namespace Iris71.ClockSlices
def Path(p:Stamp)(V:ℕ→ℚ):=
 ∀j:ℕ,0<j→j≤672→ ∀q:ℚ,0≤q→ q*672≤j*65536 →
  p.fit j q→V j≤V (j-1)+q^3
variable{p:Stamp}{V:ℕ→ℚ}{a b l h n:ℕ}
private theorem Path.tile(f:Path p V)
  (hl:l<h)(hh:h≤672)(ha:a*672≤l*65536)(hb:b*672≤h*65536)
  (g:p.tile l h a b=true):
  V h≤V l+(tilePrice (h-l) a b:ℚ):=by
 let n:=h-l
 let d:=((b:ℚ)-a)/n
 have hn:0<n:=Nat.sub_pos_of_lt hl
 have hn':0<(n:ℚ):=by positivity
 have he:h=l+n:=(Nat.add_sub_of_le hl.le).symm
 have hf:(h:ℚ)=(l:ℚ)+n:=by exact_mod_cast he
 suffices H:∀j≤n,V (l+j)≤V l+primitive a d j by
  have H':=H n le_rfl
  rw[←he] at H'
  exact H'.trans (add_le_add le_rfl (primitive_price hn _ _))
 intro j hj
 induction j with
 | zero=>simp[primitive_zero]
 | succ j ih=>
  let x:=((n:ℚ)-(↑(j+1:ℕ):ℚ))/n
  let y:=(↑(j+1:ℕ):ℚ)/n
  have hx:0≤x:=div_nonneg (sub_nonneg.mpr (by exact_mod_cast hj)) hn'.le
  have hy:0≤y:=by unfold y;positivity
  have hxy:x+y=1:=by
   unfold x y
   rw[←add_div,sub_add_cancel,div_self hn'.ne']
  have hw:((l+(j+1):ℕ):ℚ)=(l:ℚ)*x+h*y:=by
   unfold x y
   rw[hf,Nat.cast_add l]
   field_simp
   ring
  have hq:((a:ℚ)*x+b*y)*672≤((l+(j+1):ℕ):ℚ)*65536:=by
   have h₁:(a:ℚ)*672≤l*65536:=by exact_mod_cast ha
   have h₂:(b:ℚ)*672≤h*65536:=by exact_mod_cast hb
   rw[hw]
   linarith only[mul_le_mul_of_nonneg_right h₁ hx,mul_le_mul_of_nonneg_right h₂ hy]
  have hs:=f (l+(j+1)) (by omega) (by omega) _ (by positivity) hq
   (Stamp.tile_fit g hx hy hxy hw)
  have heq:(a:ℚ)*x+b*y=a+(↑(j+1:ℕ):ℚ)*d:=by
   unfold x y d
   field_simp
   ring
  rw[heq,show l+(j+1)-1=l+j by omega] at hs
  rw[Nat.cast_add j,Nat.cast_one,primitive_next]
  rw[Nat.cast_add j,Nat.cast_one] at hs
  linarith only[hs,ih (by omega)]
private theorem Path.zero(f:Path p V)(hh:h≤672)(hg:p.good h 0):V h≤V 0:=by
 induction h with
 | zero=>exact le_rfl
 | succ h ih=>
  simp only[Stamp.good,zero_mul,add_zero] at hg
  have g:p.fit (h+1) 0:=by
   simp only[Stamp.fit,cubic,zero_mul,add_zero]
   exact_mod_cast hg
  have hc:=f _ (by omega) hh 0 le_rfl (by simp<;>positivity) g
  rw[Nat.add_sub_cancel,zero_pow (by decide:3≠(0:ℕ)),add_zero] at hc
  refine hc.trans (ih (by omega) ?_)
  simp only[Stamp.good,zero_mul,add_zero]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hg
def Stamp.run(p:Stamp):ℕ→ℕ→ℕ→ℕ→Bool
 | 0,i,_,_=>decide (p.good i 0)
 | k+1,i,w,z=>
  let j:=w%1024
  let a:=w/1024%65536
  let b:=w/67108864%65536
  let t:=tilePrice (i-j) a b
  decide (j< i∧a*672≤j*65536∧b*672≤ i*65536∧t≤z) &&
   p.tile j i a b && p.run k j (w/4398046511104) (z-t)
theorem Path.total{k w z:ℕ}(f:Path p V)
  (hh:h≤672)(hg:p.run k h w z=true):V h≤V 0+(z:ℚ):=by
 induction k generalizing h w z with
 | zero=>
  rw[Stamp.run,decide_eq_true_eq] at hg
  exact(f.zero hh hg).trans (le_add_of_nonneg_right (by positivity))
 | succ k ih=>
  rw[Stamp.run] at hg
  simp only[Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain⟨⟨⟨hl,ha,hb,ht⟩,he⟩,hk⟩:=hg
  have h₁:=f.tile hl hh ha hb he
  have h₂:=ih (hl.le.trans hh) hk
  rw[Nat.cast_sub ht] at h₂
  linarith only[h₁,h₂]
end Iris71.ClockSlices
end
