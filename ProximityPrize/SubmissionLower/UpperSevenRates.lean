import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.OddSamples107
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
section
variable{k:Type} [Field k]{n d T A D R i j:ℕ}{F G:k[X][X]}{w:Rate}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
theorem scalar7[CharP k 2130706433](h:n<17):(n+1:k[X])≠0:=by
 have h₀:((n+1:ℕ):k)≠0:=mt (CharP.cast_eq_zero_iff k 2130706433 _).mp
  (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
 simpa using C_ne_zero.mpr h₀

theorem regular_prime7[CharP k 2130706433](hp:Irreducible F)(h:0<F.natDegree)
  (hu:F.natDegree≤17):Regular F:=by
 obtain⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
 have hd:=(top_derivative hn (scalar7 (by omega))).1
 refine⟨hp.isPrimitive h.ne',(separable_iff_derivative_ne_zero (base_irreducible hp h.ne')).mpr ?_⟩
 rw[derivative_map]
 exact(map_ne_zero_iff (mapRingHom (baseMap k))
  (map_injective _ (IsFractionRing.injective k[X] (FractionRing k[X])))).mpr hd

structure Paid7(w:Rate) (R A D:ℕ):Prop where
 cap:R≤17
 content:2*w.x+w.y+3*w.z≤w.tax
 test:∀n,n<R→ ∃u:Row,u.test w n A D=true
 step:∀i t,0< i→i+t≤R→w.one i+w.many 0 t≤w.many 0 (i+t)
 final:∀i,i≤R→w.many 0 i+w.tax*(D*(R-i))≤w.cash

def Rate.check7(w:Rate)(R A D:ℕ)(rows:List Row):=
 decide (R≤17∧2*w.x+w.y+3*w.z≤w.tax) &&
 ((List.range R).all fun n=>((rows[n]?).getD ⟨0,0,0⟩).test w n A D) &&
 ((List.range (R+1)).all fun i=>
  decide (w.many 0 i+w.tax*(D*(R-i))≤w.cash) &&
  ((List.range (R+1-i)).all fun t=>decide
   (0< i→w.one i+w.many 0 t≤w.many 0 (i+t))))

theorem checked7{rows:List Row}(hc:w.check7 R A D rows=true):Paid7 w R A D:=by
 simp only[Rate.check7,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
 obtain⟨⟨⟨hR,hc⟩,ht⟩,hs⟩:=hc
 refine⟨hR,hc,fun n hn=>⟨_,ht n hn⟩,?_,?_⟩
 · intro i t hi h
   exact(hs i (by omega)).2 t (by omega) hi
 intro i hi
 exact(hs i (by omega)).1

variable[CharP k 2130706433]

theorem entry_regular7(g:Samples pin msg d A)(hd:d≤D)
  (hw:Paid7 w R A D)(hp:Regular F)(h:F.natDegree≤R)(hl:0<F.natDegree):
  Entry pin msg d w F (w.one F.natDegree):=by
 obtain⟨n,he⟩:=Nat.exists_eq_succ_of_ne_zero hl.ne'
 have hr:=hw.cap
 obtain⟨u,hu⟩:=hw.test n (by omega)
 have hh:=height_floor d hp.1.ne_zero
 rw[he] at hh
 have hs:=single g hd hp he (scalar7 (by omega)) (Nat.add_sub_of_le hh).symm hu
 unfold Entry
 rw[he]
 apply(Nat.add_le_add_right hs _).trans
 rw[Nat.add_assoc,←Nat.mul_add,Nat.sub_add_cancel hh]

theorem entry_zero7(g:Samples pin msg d A)(hw:Paid7 w R A D)
  (hf:F≠0)(he:F.natDegree=0)(i:ℕ):Entry pin msg d w F i:=by
 have:=vertical g hw.content hf he
 unfold Entry
 rw[he,mul_zero,mul_zero,add_zero]
 omega

theorem entry7(g:Samples pin msg d A)(hd:d≤D)(hw:Paid7 w R A D)
  (hf:F≠0)(h:F.natDegree≤R):
  Entry pin msg d w F (w.many 0 F.natDegree):=by
 induction F using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit u hu=>exact entry_zero7 g hw hf (natDegree_eq_zero_of_isUnit hu) _
 | mul G P hg hp ih=>
  have he:=natDegree_mul hp.ne_zero hg
  rw[he] at h ⊢
  have hh:=ih hg (by omega)
  by_cases hz:P.natDegree=0
  · exact Entry.mul hp.ne_zero hg (entry_zero7 g hw hp.ne_zero hz 0) hh (by simp[hz])
  have hc:=regular_prime7 hp (by omega) (by have:=hw.cap;omega)
  have h₁:=entry_regular7 g hd hw hc (by omega) (by omega)
  exact Entry.mul hp.ne_zero hg h₁ hh (hw.step _ _ (by omega) h)

theorem budget7(g:Samples pin msg d A)(hd:d≤D)(hw:Paid7 w R A D)
  (hf:F≠0)(h:F.natDegree≤R):
  ∑x,w.cost F (pin x) (msg x)+w.tax*(d*R)≤w.cash+w.tax*height d F:=
 Entry.finish hd h (entry7 g hd hw hf h) (hw.final _ h)

variable{α β:k}{M S l c:ℕ}{due:ℕ→ℕ→ℕ}{μ:ι→ℕ}

def lowest7(v:ℕ→ℕ)(e s:ℕ):ℕ→ℕ
 | 0=>e*v 0
 | r+1=>min (e*v (r+1)+s*(r+1)) (lowest7 v e s r)

theorem minimum7(v:ℕ→ℕ)(e s:ℕ)(hj:j≤R):
  lowest7 v e s R≤e*v j+s*j:=by
 induction R with
 | zero=>rw[Nat.eq_zero_of_le_zero hj];simp[lowest7]
 | succ r ih=>
  rw[lowest7]
  rcases hj.eq_or_lt with he|hl
  · rw[he];exact min_le_left ..
  exact(min_le_right ..).trans (ih (by omega))

theorem dueTag7(hf:F≠0)(hr:F.natDegree≤R)(v:ℕ→ℕ)
  (hv:∀j,j≤R→(Polynomial.X-Polynomial.C α)^(v j)∣(taylor (C β) F).coeff j)(e s:ℕ):
  lowest7 v e s R≤tag α β e s F:=by
 obtain⟨i,hi,h₁⟩:=tag_best α β e s hf
 have hu:=(le_natDegree_of_ne_zero hi).trans (show(taylor (C β) F).natDegree≤R from by rwa[natDegree_taylor])
 rw[←h₁]
 exact(minimum7 v _ _ hu).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
  ((le_rootMultiplicity_iff hi).mpr (hv _ hu))) _)

def Rate.cover7(w:Rate)(v:ℕ→ℕ→ℕ)(R c M S:ℕ):Bool:=
 (List.range (M+1)).all fun m=>
  decide (S≤w.value (lowest7 (v m) 1 1 R) (lowest7 (v m) 2 1 R)
   (lowest7 (v m) 3 2 R)+c*(M-m))

theorem paid_at7(hf:F≠0)(hr:F.natDegree≤R)(h:w.cover7 due R c M S=true)
  (hv:∀j,j≤R→(Polynomial.X-Polynomial.C α)^(due (min M n) j)∣(taylor (C β) F).coeff j):
  S≤w.cost F α β+c*(M-n):=by
 simp only[Rate.cover7,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
 have hh:=h (min M n) (by omega)
 rw[show M-min M n=M-n by omega] at hh
 refine hh.trans (Nat.add_le_add_right ?_ _)
 exact Nat.add_le_add (Nat.add_le_add
  (Nat.mul_le_mul_left w.x (dueTag7 hf hr _ hv 2 1))
  (Nat.mul_le_mul_left w.y (dueTag7 hf hr _ hv 1 1)))
  (Nat.mul_le_mul_left w.z (dueTag7 hf hr _ hv 3 2))

theorem barrier7(g:Samples pin msg d A)(hd:d≤D)(hw:Paid7 w R A D)
  (hf:F≠0)(hr:F.natDegree≤R)(h:w.cover7 due R c M S=true)
  (hv:∀i j,j≤R→(Polynomial.X-Polynomial.C (pin i))^(due (min M (μ i)) j)∣(taylor (C (msg i)) F).coeff j)
  (hm:height d F+d*l≤n):
  262144*S+w.tax*(d*(R+l))≤w.cash+w.tax*n+c*∑i,(M-μ i):=by
 have ha:=sum_le_sum fun i (_:i∈univ)=>paid_at7 hf hr h (hv i)
 simp only[sum_const,card_univ,g.size,smul_eq_mul,sum_add_distrib,←mul_sum] at ha
 have hb:=budget7 g hd hw hf hr
 have hc:=Nat.mul_le_mul_left w.tax hm
 rw[Nat.mul_add] at hc
 rw[Nat.mul_add d,Nat.mul_add w.tax]
 omega

local notation "Fmt" => MvPolynomial (Fin 4) k[X]
local notation "yc" => MvPolynomial.C (σ:=Fin 4) (R:=k[X])
local notation "y0" => MvPolynomial.X (σ:=Fin 4) (R:=k[X]) 0
local notation "pd" => MvPolynomial.pderiv (σ:=Fin 4) (R:=k[X]) 0
variable{tubeAt:MvPolynomial (Fin 4) (Polynomial k) →ₐ[Polynomial k] MvPolynomial (Fin 4) (Polynomial k)}
theorem nonzeroFactorial7(r:ℕ)(hr:r≤17):(r.factorial:k)≠0:=by
 apply(CharP.cast_eq_zero_iff k 2130706433 _).not.mpr
 interval_cases r<;>decide+kernel

set_option maxHeartbeats 110000 in
theorem iter_coeff7(F:k[X][X])(j:ℕ)(β:k):
  ((derivative^[j]) F).eval (C β)=(j.factorial:k[X])*(taylor (C β) F).coeff j:=by
 rw[←factorial_smul_hasseDeriv,LinearMap.smul_apply,nsmul_eq_mul,eval_mul,eval_natCast,taylor_coeff]

set_option maxHeartbeats 130000 in
theorem evalLift7(hx:MvPolynomial.eval (0:Fin 4→k[X]) (tubeAt y0)=C β)
  (F:k[X][X])(j:ℕ):
  MvPolynomial.eval (0:Fin 4→k[X]) (tubeAt ((pd)^[j] (lift F))) =
   (j.factorial:k[X])*(taylor (C β) F).coeff j:=by
 exact(congrArg (fun z=>MvPolynomial.eval (0:Fin 4→k[X]) (tubeAt z)) (lift_iter F j)).trans
  ((lift_point (k:=k) (tubeAt:=tubeAt) (β:=β) hx ((derivative^[j]) F)).trans (iter_coeff7 F j β))

set_option maxHeartbeats 130000 in
theorem unitFactorial7(hj:j≤17):IsUnit (j.factorial:k[X]):=by
 have he:=(isUnit_iff_ne_zero.mpr (nonzeroFactorial7 (k:=k) j hj)).map (C:k →+* k[X])
 rwa[map_natCast] at he

set_option maxHeartbeats 130000 in
theorem lift_divides7
  (hx:MvPolynomial.eval (0:Fin 4→k[X]) (tubeAt y0)=C β)(hj:j≤17)
  (h:yc (Polynomial.X-Polynomial.C α)^n∣tubeAt ((pd)^[j] (lift F))):
  (Polynomial.X-Polynomial.C α)^n∣(taylor (C β) F).coeff j:=by
 have hv:=map_dvd (MvPolynomial.eval (0:Fin 4→k[X])) h
 rw[map_pow,MvPolynomial.eval_C,evalLift7 (tubeAt:=tubeAt) (β:=β) hx] at hv
 exact((unitFactorial7 (k:=k) hj).dvd_mul_left).mp hv
end
section
set_option maxHeartbeats 700000
def dues7(l m j:ℕ):=
 let t:=l+j
 max (m-t) (max ((m+(if 6≤l then 6 else 5)-t)/2) (if l=5 then (2*m+7-2*t)/3 else 0))

theorem bill_at7{t d D c b r n G S a z:ℕ}
  (hh:d≤D)(hr:r≤b)(hb:b≤17)(hn:d*b≤n)
  (ht:t≤2*c)(hc:0<c)(hz:c*G+a+t*(D*(b-r))≤262144*S)
  (ha:262144*S+t*(d*r)≤a+t*n+c*z):
  G+2*D*b≤z+2*n+34*(D-d):=by
 have h₁:t*(d*b)≤t*(D*(b-r))+t*(d*r):=by
  rw[←Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hv:=Nat.add_le_add_right (Nat.mul_le_mul_right (b-r) hh) (d*r)
  rwa[←Nat.mul_add,Nat.sub_add_cancel hr] at hv
 have h₂:t*n+c*(2*(d*b))≤t*(d*b)+c*(2*n):=by
  have hh:=Nat.mul_le_mul_right (n-d*b) ht
  calc
   _=t*(n-d*b)+t*(d*b)+c*(2*(d*b)):=by
    rw[←Nat.mul_add,Nat.sub_add_cancel hn]
   _≤2*c*(n-d*b)+t*(d*b)+c*(2*(d*b)):=by gcongr
   _=t*(d*b)+c*(2*((n-d*b)+d*b)):=by ring
   _=_:=by rw[Nat.sub_add_cancel hn]
 have h₃:c*(G+2*(d*b))≤c*(z+2*n):=by rw[Nat.mul_add c G,Nat.mul_add c z];omega
 have h₄:=Nat.le_of_mul_le_mul_left h₃ hc
 have h₅:=Nat.mul_le_mul_left (D-d) hb
 rw[Nat.sub_mul] at h₅
 rw[Nat.mul_assoc 2 D]
 omega

variable{k ι:Type} [Field k][Fintype ι][CharP k 2130706433]
 {pin msg:ι→k}{μ:ι→ℕ}{P:k[X][X]}{h R l b c S n G:ℕ}{w:Rate}

theorem bill7(hw:Paid7 w R 178305 132130)(hv₀:w.cover7 (dues7 l) R c b S=true)
  (hc:0<c)(hb:b≤17)(hr₀:R+l≤b)(ht:w.tax≤2*c)
  (hz:c*G+w.cash+w.tax*(132130*(b-(R+l)))≤262144*S)
  (g:Samples pin msg (131071+h) 178305)(hh:h≤1059)(hf:P≠0)(hr:P.natDegree≤R)
  (hv:∀i j,j≤R→(Polynomial.X-Polynomial.C (pin i))^(dues7 l (min b (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*l≤n)(hn:(131071+h)*b≤n):
  G+2*132130*b≤(∑i,(b-μ i))+2*n+34*(1059-h):=by
 have hd:131071+h≤132130:=by omega
 have he:=bill_at7 hd hr₀ hb hn ht hc hz (barrier7 g hd hw hf hr hv₀ hv hm)
 rwa[show 132130-(131071+h)=1059-h by omega] at he

end
end Aster71.Odd
end
noncomputable section
namespace Aster71.Contact.Triple.LineEight
variable{k:Type} [Field k][CharP k 2130706433]{F:Form k}{α β:k}{j m:ℕ}
set_option maxHeartbeats 700000
theorem mapCut7{P:Polynomial (Polynomial k)}(hp:Odd.lift P=F)(hj:j≤17)
  (h:lineX α^m∣tube α β (iter 0 j F)):
  (Polynomial.X-Polynomial.C α)^m∣(Polynomial.taylor (Polynomial.C β) P).coeff j:=by
 rw[←hp] at h
 exact Odd.lift_divides7 (tubeAt:=tube α β) (α:=α) (β:=β) (F:=P) (atTube α β) hj h
end Aster71.Contact.Triple.LineEight
end
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 840000
theorem billLinear7{t d D c b r n G S a z γ:ℕ}
  (hh:d≤D)(hr:r≤b)(hn:d*b≤n)(ht:100*t≤γ*c)(hc:0<c)
  (hz:c*G+a+t*(D*(b-r))≤262144*S)
  (ha:262144*S+t*(d*r)≤a+t*n+c*z):
  100*G+γ*D*b≤100*z+γ*n+γ*b*(D-d):=by
 have h₁:t*(d*b)≤t*(D*(b-r))+t*(d*r):=by
  rw[←Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hv:=Nat.add_le_add_right (Nat.mul_le_mul_right (b-r) hh) (d*r)
  rwa[←Nat.mul_add,Nat.sub_add_cancel hr] at hv
 have h₂:c*G+t*(d*b)≤t*n+c*z:=by omega
 have h₃:100*t*n+γ*c*(d*b)≤100*t*(d*b)+γ*c*n:=by
  have he:=Nat.mul_le_mul_right (n-d*b) ht
  calc
   _=100*t*(n-d*b)+100*t*(d*b)+γ*c*(d*b):=by
    rw[←Nat.mul_add,Nat.sub_add_cancel hn]
   _≤γ*c*(n-d*b)+100*t*(d*b)+γ*c*(d*b):=by gcongr
   _=100*t*(d*b)+γ*c*((n-d*b)+d*b):=by ring
   _=_:=by rw[Nat.sub_add_cancel hn]
 have h₄:c*(100*G+γ*(d*b))+100*t*(d*b)≤c*(100*z+γ*n)+100*t*(d*b):=by
  calc
   _=100*(c*G+t*(d*b))+γ*c*(d*b):=by ring
   _≤100*(t*n+c*z)+γ*c*(d*b):=by gcongr
   _=100*t*n+γ*c*(d*b)+100*c*z:=by ring
   _≤100*t*(d*b)+γ*c*n+100*c*z:=Nat.add_le_add_right h₃ _
   _=_:=by ring
 have h₅:=Nat.le_of_mul_le_mul_left (Nat.add_le_add_iff_right.mp h₄) hc
 have he:γ*D*b=γ*(d*b)+γ*b*(D-d):=by
  calc
   _=γ*((D-d)+d)*b:=by rw[Nat.sub_add_cancel hh]
   _=_:=by ring
 rw[he,←Nat.add_assoc]
 exact Nat.add_le_add_right h₅ _

theorem dues7_mono{l j u v:ℕ}(h:u≤v):dues7 l u j≤dues7 l v j:=by
 simp only[dues7]
 split_ifs<;>omega


variable{k ι:Type} [Field k][Fintype ι][CharP k 2130706433]
 {pin msg:ι→k}{μ:ι→ℕ}{P:k[X][X]}{h R l b c S n G M γ:ℕ}{w:Rate}

theorem billSlope7(hw:Paid7 w R 178305 132130)(hv₀:w.cover7 (dues7 l) R c M S=true)
  (hc:0<c)(hb:M≤b)(hr₀:R+l≤b)(ht:100*w.tax≤γ*c)
  (hz:c*G+w.cash+w.tax*(132130*(b-(R+l)))≤262144*S)
  (g:Samples pin msg (131071+h) 178305)(hh:h≤1059)(hf:P≠0)(hr:P.natDegree≤R)
  (hv:∀i j,j≤R→(Polynomial.X-Polynomial.C (pin i))^(dues7 l (min b (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*l≤n)(hn:(131071+h)*b≤n):
  100*G+γ*132130*b≤100*(∑i,(M-μ i))+γ*n+γ*b*(1059-h):=by
 have hd:131071+h≤132130:=by omega
 have hv' (i:ι) (j:ℕ) (hj:j≤R):
   (Polynomial.X-Polynomial.C (pin i))^(dues7 l (min M (μ i)) j)∣(taylor (C (msg i)) P).coeff j:=
  (pow_dvd_pow _ (dues7_mono (by omega))).trans (hv i j hj)
 have he:=billLinear7 hd hr₀ hn ht hc hz (barrier7 g hd hw hf hr hv₀ hv' hm)
 rwa[show 132130-(131071+h)=1059-h by omega] at he

end Aster71.Odd
end
set_option maxHeartbeats 840000
noncomputable section
namespace Aster71.Odd.Upper
open Polynomial Finset
open scoped Classical
variable{k ι:Type} [Field k][Fintype ι][CharP k 2130706433]
 {pin msg:ι→k}{μ:ι→ℕ}{P:k[X][X]}{h R l b c S n G M γ:ℕ}{w:Rate}
theorem billSlope7(hw:Paid7 w R 178305 132162)(hv₀:w.cover7 (dues7 l) R c M S=true)
  (hc:0<c)(hb:M≤b)(hr₀:R+l≤b)(ht:100*w.tax≤γ*c)
  (hz:c*G+w.cash+w.tax*(132162*(b-(R+l)))≤262144*S)
  (g:Samples pin msg (131071+h) 178305)(hh:h≤1091)(hf:P≠0)(hr:P.natDegree≤R)
  (hv:∀i j,j≤R→(Polynomial.X-Polynomial.C (pin i))^(dues7 l (min b (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*l≤n)(hn:(131071+h)*b≤n):
  100*G+γ*132162*b≤100*(∑i,(M-μ i))+γ*n+γ*b*(1091-h):=by
 have hd:131071+h≤132162:=by omega
 have hv' (i:ι) (j:ℕ) (hj:j≤R):
   (Polynomial.X-Polynomial.C (pin i))^(dues7 l (min M (μ i)) j)∣(taylor (C (msg i)) P).coeff j:=
  (pow_dvd_pow _ (dues7_mono (by omega))).trans (hv i j hj)
 have he:=billLinear7 hd hr₀ hn ht hc hz (barrier7 g hd hw hf hr hv₀ hv' hm)
 rwa[show 132162-(131071+h)=1091-h by omega] at he

end Aster71.Odd.Upper
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000
set_option linter.all false
noncomputable section
namespace Aster71.Odd.Upper
open Polynomial Finset
variable{k ι:Type} [Field k][Fintype ι][CharP k 2130706433]
 {pin msg:ι→k}{μ:ι→ℕ}{P:k[X][X]}{h n:ℕ}
def priceSlope7_14_0_14_200_4:Rate:=
 ⟨7224353,1387823,693911,17918264,
  fun i=>([0,2216193930800,4432388050058,6989789469045,9427811303616,11840566639043,14208679979606][i]?).getD 0,
  fun _ i=>([0,2216193930800,4432388050058,6989789469045,9427811303616,11840566639043,14208679979606][i]?).getD 0,14208681640608⟩

theorem paidSlope7_14_0_14_200_4:Paid7 priceSlope7_14_0_14_200_4 6 178305 132162:=
 checked7 (rows:=[⟨1217614,0,8782384⟩,⟨9999998,2081734,5836530⟩,⟨18612175,693911,7224353⟩,⟨20478012,2559752,0⟩,⟨29610217,1186863,4357675⟩,⟨38897414,693911,5836530⟩]) Kq

theorem coverSlope7_14_0_14_200_4:priceSlope7_14_0_14_200_4.cover7 (dues7 4) 6 10000000 14 131673036=true:=
 by decide+kernel

theorem billSlope7_14_0_14_200_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*14≤n):
  100*1083616+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1083616) paidSlope7_14_0_14_200_4 coverSlope7_14_0_14_200_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_0_14_200_5:Rate:=
 ⟨5000000,0,2500000,17500000,
  fun i=>([0,2160010000000,4362255000000,6994595000000,9307429438108][i]?).getD 0,
  fun _ i=>([0,2160010000000,4362255000000,6994595000000,9307429438108][i]?).getD 0,9307430000000⟩

theorem paidSlope7_14_0_14_200_5:Paid7 priceSlope7_14_0_14_200_5 4 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2500000,5000000⟩,⟨15000000,2500000,5000000⟩,⟨20409140,2397715,715988⟩]) Kq

theorem coverSlope7_14_0_14_200_5:priceSlope7_14_0_14_200_5.cover7 (dues7 5) 4 10000000 14 122500000=true:=
 by decide+kernel

theorem billSlope7_14_0_14_200_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*14≤n):
  100*1083616+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1083616) paidSlope7_14_0_14_200_5 coverSlope7_14_0_14_200_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_0_14_200_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2160010000000,5242880000000][i]?).getD 0,
  fun _ i=>([0,2160010000000,5242880000000][i]?).getD 0,5286480000000⟩

theorem paidSlope7_14_0_14_200_6:Paid7 priceSlope7_14_0_14_200_6 2 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨20000000,0,0⟩]) Kq

theorem coverSlope7_14_0_14_200_6:priceSlope7_14_0_14_200_6.cover7 (dues7 6) 2 10000000 14 130000000=true:=
 by decide+kernel

theorem billSlope7_14_0_14_200_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤2)
  (hv:∀i j,j≤2→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*14≤n):
  100*1083616+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1083616) paidSlope7_14_0_14_200_6 coverSlope7_14_0_14_200_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_0_14_200_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0][i]?).getD 0,
  fun _ i=>([0][i]?).getD 0,0⟩

theorem paidSlope7_14_0_14_200_7:Paid7 priceSlope7_14_0_14_200_7 0 178305 132162:=
 checked7 (rows:=[]) Kq

theorem coverSlope7_14_0_14_200_7:priceSlope7_14_0_14_200_7.cover7 (dues7 7) 0 10000000 14 120000000=true:=
 by decide+kernel

theorem billSlope7_14_0_14_200_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤0)
  (hv:∀i j,j≤0→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*14≤n):
  100*1083616+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1083616) paidSlope7_14_0_14_200_7 coverSlope7_14_0_14_200_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_1_14_200_4:Rate:=
 ⟨7918265,2081734,0,17918264,
  fun i=>([0,2160010000000,4432388574346,6989790255477,9427812352192,11840567949763,14208681552470,16576795112271][i]?).getD 0,
  fun _ i=>([0,2160010000000,4432388574346,6989790255477,9427812352192,11840567949763,14208681552470,16576795112271][i]?).getD 0,16576795247376⟩

theorem paidSlope7_14_1_14_200_4:Paid7 priceSlope7_14_1_14_200_4 7 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2081734,5836530⟩,⟨18612178,693911,7224353⟩,⟨20478016,2559752,0⟩,⟨29610222,1186863,4357675⟩,⟨38897420,693911,5836530⟩,⟨42571538,829062,3772951⟩]) Kq

theorem coverSlope7_14_1_14_200_4:priceSlope7_14_1_14_200_4.cover7 (dues7 4) 7 10000000 14 131673050=true:=
 by decide+kernel

theorem billSlope7_14_1_14_200_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*14≤n):
  100*1083616+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1083616) paidSlope7_14_1_14_200_4 coverSlope7_14_1_14_200_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_1_14_200_5:Rate:=
 ⟨6666666,0,1666666,18333330,
  fun i=>([0,2160010000000,4501985822162,7269968788127,9479934925701,12115907728933][i]?).getD 0,
  fun _ i=>([0,2160010000000,4501985822162,7269968788127,9479934925701,12115907728933][i]?).getD 0,12115907907047⟩

theorem paidSlope7_14_1_14_200_5:Paid7 priceSlope7_14_1_14_200_5 5 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,1666666,6666666⟩,⟨18372252,813872,8372255⟩,⟨23333331,1666666,3333333⟩,⟨26666665,1666666,3333333⟩]) Kq

theorem coverSlope7_14_1_14_200_5:priceSlope7_14_1_14_200_5.cover7 (dues7 5) 5 10000000 14 124999980=true:=
 by decide+kernel

theorem billSlope7_14_1_14_200_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*14≤n):
  100*1083616+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1083616) paidSlope7_14_1_14_200_5 coverSlope7_14_1_14_200_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_1_14_200_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2160010000000,4781450000000,7929719895016][i]?).getD 0,
  fun _ i=>([0,2160010000000,4781450000000,7929719895016][i]?).getD 0,7929720000000⟩

theorem paidSlope7_14_1_14_200_6:Paid7 priceSlope7_14_1_14_200_6 3 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,12439016⟩]) Kq

theorem coverSlope7_14_1_14_200_6:priceSlope7_14_1_14_200_6.cover7 (dues7 6) 3 10000000 14 130000000=true:=
 by decide+kernel

theorem billSlope7_14_1_14_200_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*14≤n):
  100*1083616+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1083616) paidSlope7_14_1_14_200_6 coverSlope7_14_1_14_200_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_1_14_200_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2643239877165][i]?).getD 0,
  fun _ i=>([0,2643239877165][i]?).getD 0,2643240000000⟩

theorem paidSlope7_14_1_14_200_7:Paid7 priceSlope7_14_1_14_200_7 1 178305 132162:=
 checked7 (rows:=[⟨0,0,12237165⟩]) Kq

theorem coverSlope7_14_1_14_200_7:priceSlope7_14_1_14_200_7.cover7 (dues7 7) 1 10000000 14 120000000=true:=
 by decide+kernel

theorem billSlope7_14_1_14_200_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤1)
  (hv:∀i j,j≤1→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*14≤n):
  100*1083616+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1083616) paidSlope7_14_1_14_200_7 coverSlope7_14_1_14_200_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_2_14_200_4:Rate:=
 ⟨8031054,1968945,0,18031053,
  fun i=>([0,2160010000000,4451300808288,7012171813911,9487157016384,11915100057589,14298120269502,16681140120777,19064160156108][i]?).getD 0,
  fun _ i=>([0,2160010000000,4451300808288,7012171813911,9487157016384,11915100057589,14298120269502,16681140120777,19064160156108][i]?).getD 0,19064160322674⟩

theorem paidSlope7_14_2_14_200_4:Paid7 priceSlope7_14_2_14_200_4 8 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,1968945,6062108⟩,⟨18687368,656315,7374739⟩,⟨20606922,2575864,0⟩,⟨28822938,1315445,4084717⟩,⟨32731490,1333062,2001622⟩,⟨41590668,904465,3508725⟩,⟨56611168,393789,6062108⟩]) Kq

theorem coverSlope7_14_2_14_200_4:priceSlope7_14_2_14_200_4.cover7 (dues7 4) 8 10000000 14 132124206=true:=
 by decide+kernel

theorem billSlope7_14_2_14_200_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*14≤n):
  100*1080536+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1080536) paidSlope7_14_2_14_200_4 coverSlope7_14_2_14_200_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_2_14_200_5:Rate:=
 ⟨6666666,0,1666666,18333330,
  fun i=>([0,2160010000000,4501985822162,7130691961634,9479934925701,12115907728933,14472417356760][i]?).getD 0,
  fun _ i=>([0,2160010000000,4501985822162,7130691961634,9479934925701,12115907728933,14472417356760][i]?).getD 0,14538877288393⟩

theorem paidSlope7_14_2_14_200_5:Paid7 priceSlope7_14_2_14_200_5 6 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,1666666,6666666⟩,⟨16666664,1666666,6666666⟩,⟨23333331,1666666,3333333⟩,⟨26666665,1666666,3333333⟩,⟨30000000,1666666,0⟩]) Kq

theorem coverSlope7_14_2_14_200_5:priceSlope7_14_2_14_200_5.cover7 (dues7 5) 6 10000000 14 124999978=true:=
 by decide+kernel

theorem billSlope7_14_2_14_200_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*14≤n):
  100*1080536+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1080536) paidSlope7_14_2_14_200_5 coverSlope7_14_2_14_200_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_2_14_200_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2160010000000,4781450000000,7864320000000,10572959299499][i]?).getD 0,
  fun _ i=>([0,2160010000000,4781450000000,7864320000000,10572959299499][i]?).getD 0,10572960000000⟩

theorem paidSlope7_14_2_14_200_6:Paid7 priceSlope7_14_2_14_200_6 4 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨30000000,0,0⟩,⟨23215197,2261601,4168787⟩]) Kq

theorem coverSlope7_14_2_14_200_6:priceSlope7_14_2_14_200_6.cover7 (dues7 6) 4 10000000 14 130000000=true:=
 by decide+kernel

theorem billSlope7_14_2_14_200_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*14≤n):
  100*1080536+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1080536) paidSlope7_14_2_14_200_6 coverSlope7_14_2_14_200_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_2_14_200_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2160010000000,5242880000000][i]?).getD 0,
  fun _ i=>([0,2160010000000,5242880000000][i]?).getD 0,5286480000000⟩

theorem paidSlope7_14_2_14_200_7:Paid7 priceSlope7_14_2_14_200_7 2 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨20000000,0,0⟩]) Kq

theorem coverSlope7_14_2_14_200_7:priceSlope7_14_2_14_200_7.cover7 (dues7 7) 2 10000000 14 120000000=true:=
 by decide+kernel

theorem billSlope7_14_2_14_200_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤2)
  (hv:∀i j,j≤2→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*14≤n):
  100*1080536+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1080536) paidSlope7_14_2_14_200_7 coverSlope7_14_2_14_200_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_3_14_200_4:Rate:=
 ⟨7637265,1575156,393789,18031053,
  fun i=>([0,2160010000000,4451300808288,7012171813911,9487157016384,11915100057589,14298120269502,16681140120777,19064160156108,21447180196086][i]?).getD 0,
  fun _ i=>([0,2160010000000,4451300808288,7012171813911,9487157016384,11915100057589,14298120269502,16681140120777,19064160156108,21447180196086][i]?).getD 0,21447180349260⟩

theorem paidSlope7_14_3_14_200_4:Paid7 priceSlope7_14_3_14_200_4 9 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,1968945,6062108⟩,⟨18687368,656315,7374739⟩,⟨20606922,2575864,0⟩,⟨28822938,1315445,4084717⟩,⟨32731490,1333062,2001622⟩,⟨41590668,904465,3508725⟩,⟨56611168,393789,6062108⟩,⟨53189929,720801,2985446⟩]) Kq

theorem coverSlope7_14_3_14_200_4:priceSlope7_14_3_14_200_4.cover7 (dues7 4) 9 10000000 14 132124206=true:=
 by decide+kernel

theorem billSlope7_14_3_14_200_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*14≤n):
  100*1080536+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1080536) paidSlope7_14_3_14_200_4 coverSlope7_14_3_14_200_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_3_14_200_5:Rate:=
 ⟨7281685,0,1359157,18640842,
  fun i=>([0,2395094849100,4781449737856,7185284729290,9580379391715,12318054171542,14715168008712,17245276407053][i]?).getD 0,
  fun _ i=>([0,2395094849100,4790189698200,7185284729290,9580379578390,12318054171542,14715168008712,17245276407053][i]?).getD 0,17245276722828⟩

theorem paidSlope7_14_3_14_200_5:Paid7 priceSlope7_14_3_14_200_5 7 178305 132162:=
 checked7 (rows:=[⟨5094707,0,4905292⟩,⟨9999999,0,10000000⟩,⟨17335203,1332398,7335202⟩,⟨24563369,1359157,4563371⟩,⟨26848087,1792754,2506054⟩,⟨30503193,1694622,0⟩,⟨50938956,453052,6375581⟩]) Kq

theorem coverSlope7_14_3_14_200_5:priceSlope7_14_3_14_200_5.cover7 (dues7 5) 7 10000000 14 125922516=true:=
 by decide+kernel

theorem billSlope7_14_3_14_200_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*14≤n):
  100*1080536+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1080536) paidSlope7_14_3_14_200_5 coverSlope7_14_3_14_200_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_3_14_200_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2160010000000,4781450000000,7732310013201,10024330000000,13107200000000][i]?).getD 0,
  fun _ i=>([0,2160010000000,4781450000000,7732310013201,10024330000000,13107200000000][i]?).getD 0,13216200000000⟩

theorem paidSlope7_14_3_14_200_6:Paid7 priceSlope7_14_3_14_200_6 5 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨16666668,3333333,3333333⟩,⟨30000000,0,10000000⟩,⟨50000000,0,0⟩]) Kq

theorem coverSlope7_14_3_14_200_6:priceSlope7_14_3_14_200_6.cover7 (dues7 6) 5 10000000 14 130000000=true:=
 by decide+kernel

theorem billSlope7_14_3_14_200_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*14≤n):
  100*1080536+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1080536) paidSlope7_14_3_14_200_6 coverSlope7_14_3_14_200_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_3_14_200_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2160010000000,4781450000000,7929719895016][i]?).getD 0,
  fun _ i=>([0,2160010000000,4781450000000,7929719895016][i]?).getD 0,7929720000000⟩

theorem paidSlope7_14_3_14_200_7:Paid7 priceSlope7_14_3_14_200_7 3 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,12439016⟩]) Kq

theorem coverSlope7_14_3_14_200_7:priceSlope7_14_3_14_200_7.cover7 (dues7 7) 3 10000000 14 120000000=true:=
 by decide+kernel

theorem billSlope7_14_3_14_200_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*14≤n):
  100*1080536+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1080536) paidSlope7_14_3_14_200_7 coverSlope7_14_3_14_200_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_4_14_200_4:Rate:=
 ⟨8064182,1935817,0,18064181,
  fun i=>([0,2160010000000,4456855598929,7018745978814,9477500265022,11936991459935,14324389867714,16711788041457,19099186324207,21486584589731,23873983513650][i]?).getD 0,
  fun _ i=>([0,2160010000000,4456855598929,7018745978814,9477500265022,11936991459935,14324389867714,16711788041457,19099186324207,21486584589731,23873983513650][i]?).getD 0,23873983513650⟩

theorem paidSlope7_14_4_14_200_4:Paid7 priceSlope7_14_4_14_200_4 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,1935817,6128365⟩,⟨18709455,645272,7418910⟩,⟨20564186,2499999,564182⟩,⟨28591698,1353212,4004543⟩,⟨30920434,1520793,875238⟩,⟨41302552,926613,3431117⟩,⟨50260008,663454,4692367⟩,⟨52841788,736233,2910547⟩,⟨69093188,387163,5354038⟩]) Kq

theorem coverSlope7_14_4_14_200_4:priceSlope7_14_4_14_200_4.cover7 (dues7 4) 10 10000000 14 132256718=true:=
 by decide+kernel

theorem billSlope7_14_4_14_200_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*14≤n):
  100*1079632+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1079632) paidSlope7_14_4_14_200_4 coverSlope7_14_4_14_200_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_4_14_200_5:Rate:=
 ⟨7281685,0,1359157,18640842,
  fun i=>([0,2390724737856,4781449737856,7357584006605,9748308785626,12318054171542,14715168008712,17245276407053,19683239716576][i]?).getD 0,
  fun _ i=>([0,2390724737856,4781449737856,7357584006605,9748308785626,12318054171542,14715168013210,17245276407053,19683239716576][i]?).getD 0,19708887683232⟩

theorem paidSlope7_14_4_14_200_5:Paid7 priceSlope7_14_4_14_200_5 8 178305 132162:=
 checked7 (rows:=[⟨4999999,0,5000000⟩,⟨9999999,0,10000000⟩,⟨21110424,1359157,3452945⟩,⟨21238232,2467536,1238234⟩,⟨26848087,1792754,2506054⟩,⟨30503193,1694622,0⟩,⟨50938956,453052,6375581⟩,⟨40000018,1242722,0⟩]) Kq

theorem coverSlope7_14_4_14_200_5:priceSlope7_14_4_14_200_5.cover7 (dues7 5) 8 10000000 14 125922516=true:=
 by decide+kernel

theorem billSlope7_14_4_14_200_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*14≤n):
  100*1079632+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1079632) paidSlope7_14_4_14_200_5 coverSlope7_14_4_14_200_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_4_14_200_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2160010000000,4781450000000,7402890000000,10024330000000,13155644439600,15788094518700][i]?).getD 0,
  fun _ i=>([0,2160010000000,4781450000000,7402890000000,10024330000000,13155644439600,15788094518700][i]?).getD 0,15859440000000⟩

theorem paidSlope7_14_4_14_200_6:Paid7 priceSlope7_14_4_14_200_6 6 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,10000000⟩,⟨30000000,0,10000000⟩,⟨27777780,2222222,0⟩,⟨32727285,1818181,0⟩]) Kq

theorem coverSlope7_14_4_14_200_6:priceSlope7_14_4_14_200_6.cover7 (dues7 6) 6 10000000 14 130000000=true:=
 by decide+kernel

theorem billSlope7_14_4_14_200_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*14≤n):
  100*1079632+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1079632) paidSlope7_14_4_14_200_6 coverSlope7_14_4_14_200_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_14_4_14_200_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2160010000000,4781450000000,7402890000000,10523131417360][i]?).getD 0,
  fun _ i=>([0,2160010000000,4781450000000,7402890000000,10523131417360][i]?).getD 0,10572960000000⟩

theorem paidSlope7_14_4_14_200_7:Paid7 priceSlope7_14_4_14_200_7 4 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,10000000⟩,⟨22857148,2857142,0⟩]) Kq

theorem coverSlope7_14_4_14_200_7:priceSlope7_14_4_14_200_7.cover7 (dues7 7) 4 10000000 14 120000000=true:=
 by decide+kernel

theorem billSlope7_14_4_14_200_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*14≤n):
  100*1079632+200*132162*14≤100*(∑i,(14-μ i))+200*n+200*14*(1091-h):=
 billSlope7 (b:=14) (γ:=200) (G:=1079632) paidSlope7_14_4_14_200_7 coverSlope7_14_4_14_200_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_0_15_200_4:Rate:=
 ⟨5381306,2309346,1154673,16535977,
  fun i=>([0,2160010000000,4434726535769,6715488589062,8975750214456,11256512424891,13505811064851,15684093008216][i]?).getD 0,
  fun _ i=>([0,2160010000000,4434726535769,6715488589062,8975750214456,11256512424891,13505811064851,15691238960660][i]?).getD 0,15691238960660⟩

theorem paidSlope7_15_0_15_200_4:Paid7 priceSlope7_15_0_15_200_4 7 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2067789,5864421⟩,⟨17690650,1154673,5381306⟩,⟨20000000,2178659,1285360⟩,⟨24869313,1666666,1535979⟩,⟨31525223,1154673,3071959⟩,⟨32895971,1271998,0⟩]) Kq

theorem coverSlope7_15_0_15_200_4:priceSlope7_15_0_15_200_4.cover7 (dues7 4) 7 10000000 15 136143894=true:=
 by decide+kernel

theorem billSlope7_15_0_15_200_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*1125635+200*132162*15≤100*(∑i,(15-μ i))+200*n+200*15*(1091-h):=
 billSlope7 (b:=15) (γ:=200) (G:=1125635) paidSlope7_15_0_15_200_4 coverSlope7_15_0_15_200_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_0_15_200_5:Rate:=
 ⟨3315080,2246559,2219180,15534260,
  fun i=>([0,2160010000000,4320019665680,6555198229912,8762374419488,10922384510084][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6555198229912,8762374419488,10922384510084][i]?).getD 0,10922384510084⟩

theorem paidSlope7_15_0_15_200_5:Paid7 priceSlope7_15_0_15_200_5 5 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨15561638,2219180,3315080⟩,⟨19999997,2219180,0⟩,⟨24420111,1666666,534260⟩]) Kq

theorem coverSlope7_15_0_15_200_5:priceSlope7_15_0_15_200_5.cover7 (dues7 5) 5 10000000 15 124356213=true:=
 by decide+kernel

theorem billSlope7_15_0_15_200_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*1125635+200*132162*15≤100*(∑i,(15-μ i))+200*n+200*15*(1091-h):=
 billSlope7 (b:=15) (γ:=200) (G:=1125635) paidSlope7_15_0_15_200_5 coverSlope7_15_0_15_200_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_0_15_200_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2160010000000,4781450000000,7890480000000][i]?).getD 0,
  fun _ i=>([0,2160010000000,4781450000000,7890480000000][i]?).getD 0,7929720000000⟩

theorem paidSlope7_15_0_15_200_6:Paid7 priceSlope7_15_0_15_200_6 3 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨18000000,4000000,0⟩]) Kq

theorem coverSlope7_15_0_15_200_6:priceSlope7_15_0_15_200_6.cover7 (dues7 6) 3 10000000 15 140000000=true:=
 by decide+kernel

theorem billSlope7_15_0_15_200_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*1125635+200*132162*15≤100*(∑i,(15-μ i))+200*n+200*15*(1091-h):=
 billSlope7 (b:=15) (γ:=200) (G:=1125635) paidSlope7_15_0_15_200_6 coverSlope7_15_0_15_200_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_0_15_200_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2621440000000][i]?).getD 0,
  fun _ i=>([0,2621440000000][i]?).getD 0,2643240000000⟩

theorem paidSlope7_15_0_15_200_7:Paid7 priceSlope7_15_0_15_200_7 1 178305 132162:=
 checked7 (rows:=[⟨10000000,0,0⟩]) Kq

theorem coverSlope7_15_0_15_200_7:priceSlope7_15_0_15_200_7.cover7 (dues7 7) 1 10000000 15 130000000=true:=
 by decide+kernel

theorem billSlope7_15_0_15_200_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤1)
  (hv:∀i j,j≤1→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*1125635+200*132162*15≤100*(∑i,(15-μ i))+200*n+200*15*(1091-h):=
 billSlope7 (b:=15) (γ:=200) (G:=1125635) paidSlope7_15_0_15_200_7 coverSlope7_15_0_15_200_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_1_15_200_4:Rate:=
 ⟨5773353,2817764,704441,16477793,
  fun i=>([0,2160009783999,4190853231865,6703943144094,8961748974588,11219554644857,13538285859532,15638130599592,17923497534197][i]?).getD 0,
  fun _ i=>([0,2160009783999,4320019567998,6703943144094,8961748974588,11219554644857,13538285859532,15698295643531,17923497949176][i]?).getD 0,17923497949176⟩

theorem paidSlope7_15_1_15_200_4:Paid7 priceSlope7_15_1_15_200_4 8 178305 132162:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨9999999,3522205,2955589⟩,⟨17651863,1174068,5303726⟩,⟨20000003,2159264,1362940⟩,⟨25210334,1609637,1648881⟩,⟨28987888,1497981,0⟩,⟨32815416,1267522,0⟩,⟨46048999,704441,2955589⟩]) Kq

theorem coverSlope7_15_1_15_200_4:priceSlope7_15_1_15_200_4.cover7 (dues7 4) 8 10000000 15 135911165=true:=
 by decide+kernel

theorem billSlope7_15_1_15_200_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*1117158+200*132162*15≤100*(∑i,(15-μ i))+200*n+200*15*(1091-h):=
 billSlope7 (b:=15) (γ:=200) (G:=1117158) paidSlope7_15_1_15_200_4 coverSlope7_15_1_15_200_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_1_15_200_5:Rate:=
 ⟨6151333,515333,1666666,17817997,
  fun i=>([0,2207787783632,4415575863711,7112182848667,9375056209376,11869503877791,14224366118052][i]?).getD 0,
  fun _ i=>([0,2207787783632,4415575863711,7112182848667,9375056209376,11869503877791,14224366118052][i]?).getD 0,14224366118052⟩

theorem paidSlope7_15_1_15_200_5:Paid7 priceSlope7_15_1_15_200_5 6 178305 132162:=
 checked7 (rows:=[⟨1035438,0,8964560⟩,⟨9999998,2182000,5635999⟩,⟨17803138,1098429,7287807⟩,⟨20363426,2545428,0⟩,⟨26151333,1666666,2817999⟩,⟨30103073,1563599,618400⟩]) Kq

theorem coverSlope7_15_1_15_200_5:priceSlope7_15_1_15_200_5.cover7 (dues7 5) 6 10000000 15 132938646=true:=
 by decide+kernel

theorem billSlope7_15_1_15_200_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*1117158+200*132162*15≤100*(∑i,(15-μ i))+200*n+200*15*(1091-h):=
 billSlope7 (b:=15) (γ:=200) (G:=1117158) paidSlope7_15_1_15_200_5 coverSlope7_15_1_15_200_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_1_15_200_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2160010000000,4781450000000,7402890000000,10523131417360][i]?).getD 0,
  fun _ i=>([0,2160010000000,4781450000000,7402890000000,10523131417360][i]?).getD 0,10572960000000⟩

theorem paidSlope7_15_1_15_200_6:Paid7 priceSlope7_15_1_15_200_6 4 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,10000000⟩,⟨22857148,2857142,0⟩]) Kq

theorem coverSlope7_15_1_15_200_6:priceSlope7_15_1_15_200_6.cover7 (dues7 6) 4 10000000 15 140000000=true:=
 by decide+kernel

theorem billSlope7_15_1_15_200_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*1117158+200*132162*15≤100*(∑i,(15-μ i))+200*n+200*15*(1091-h):=
 billSlope7 (b:=15) (γ:=200) (G:=1117158) paidSlope7_15_1_15_200_6 coverSlope7_15_1_15_200_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_1_15_200_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2160010000000,5242880000000][i]?).getD 0,
  fun _ i=>([0,2160010000000,5242880000000][i]?).getD 0,5286480000000⟩

theorem paidSlope7_15_1_15_200_7:Paid7 priceSlope7_15_1_15_200_7 2 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨20000000,0,0⟩]) Kq

theorem coverSlope7_15_1_15_200_7:priceSlope7_15_1_15_200_7.cover7 (dues7 7) 2 10000000 15 130000000=true:=
 by decide+kernel

theorem billSlope7_15_1_15_200_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤2)
  (hv:∀i j,j≤2→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*1117158+200*132162*15≤100*(∑i,(15-μ i))+200*n+200*15*(1091-h):=
 billSlope7 (b:=15) (γ:=200) (G:=1117158) paidSlope7_15_1_15_200_7 coverSlope7_15_1_15_200_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_160_4:Rate:=
 ⟨6011376,3977247,0,15999999,
  fun i=>([0,2157552556623,4315105334121,6605222837367,8841085328527,10998637934548,13234500631142,15332408717460,17605315589728,19771976545152][i]?).getD 0,
  fun _ i=>([0,2157552556623,4315105334121,6605222837367,8841085328527,10998637934548,13234500631142,15446308165894,17682170657054,19839723468509][i]?).getD 0,19839723468509⟩

theorem paidSlope7_15_2_12_160_4:Paid7 priceSlope7_15_2_12_160_4 9 178305 132162:=
 checked7 (rows:=[⟨0,0,9988623⟩,⟨9988625,2748750,4491121⟩,⟨17325748,1325749,4685627⟩,⟨19977246,2003792,1973455⟩,⟨24318799,1669829,971532⟩,⟨29734370,1248577,2265642⟩,⟨32427411,1230769,0⟩,⟨37043929,1066666,0⟩,⟨41260002,941176,0⟩]) Kq

theorem coverSlope7_15_2_12_160_4:priceSlope7_15_2_12_160_4.cover7 (dues7 4) 9 10000000 12 103954488=true:=
 by decide+kernel

theorem billSlope7_15_2_12_160_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*318213+160*132162*15≤100*(∑i,(12-μ i))+160*n+160*15*(1091-h):=
 billSlope7 (b:=15) (γ:=160) (G:=318213) paidSlope7_15_2_12_160_4 coverSlope7_15_2_12_160_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_160_5:Rate:=
 ⟨4508243,2508243,1491756,15999999,
  fun i=>([0,2160010000000,4110737211388,6617474916771,8846768473279,11006777918205,13304234005012,15409769509012][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6617474916771,8846768473279,11006778473279,13304234005012,15464244005012][i]?).getD 0,15464244005012⟩

theorem paidSlope7_15_2_12_160_5:Paid7 priceSlope7_15_2_12_160_5 7 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3999999,2000000⟩,⟨17016484,1491756,4508243⟩,⟨19999995,2000000,1999999⟩,⟨24318361,1681633,865301⟩,⟨29991763,1249999,2250000⟩,⟨32722519,1230769,0⟩]) Kq

theorem coverSlope7_15_2_12_160_5:priceSlope7_15_2_12_160_5.cover7 (dues7 5) 7 10000000 12 95491738=true:=
 by decide+kernel

theorem billSlope7_15_2_12_160_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*318213+160*132162*15≤100*(∑i,(12-μ i))+160*n+160*15*(1091-h):=
 billSlope7 (b:=15) (γ:=160) (G:=318213) paidSlope7_15_2_12_160_5 coverSlope7_15_2_12_160_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_160_6:Rate:=
 ⟨6900657,2198684,0,15999998,
  fun i=>([0,1965466971342,3982133512836,6343775101519,8403310441915,10572959118020][i]?).getD 0,
  fun _ i=>([0,1965466971342,3982133512836,6343775101519,8403310441915,10572959118020][i]?).getD 0,10572959118020⟩

theorem paidSlope7_15_2_12_160_6:Paid7 priceSlope7_15_2_12_160_6 5 178305 132162:=
 checked7 (rows:=[⟨0,0,9099342⟩,⟨9099342,2198684,4701972⟩,⟨15064806,1566938,5333719⟩,⟨18503289,2198684,304603⟩,⟨29068427,732894,4701972⟩]) Kq

theorem coverSlope7_15_2_12_160_6:priceSlope7_15_2_12_160_6.cover7 (dues7 6) 5 10000000 12 89099331=true:=
 by decide+kernel

theorem billSlope7_15_2_12_160_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*318213+160*132162*15≤100*(∑i,(12-μ i))+160*n+160*15*(1091-h):=
 billSlope7 (b:=15) (γ:=160) (G:=318213) paidSlope7_15_2_12_160_6 coverSlope7_15_2_12_160_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_160_7:Rate:=
 ⟨8000000,0,0,16000000,
  fun i=>([0,1728008000000,3825160000000,6312384000000][i]?).getD 0,
  fun _ i=>([0,1728008000000,3825160000000,6312384000000][i]?).getD 0,6343776000000⟩

theorem paidSlope7_15_2_12_160_7:Paid7 priceSlope7_15_2_12_160_7 3 178305 132162:=
 checked7 (rows:=[⟨0,0,8000000⟩,⟨8000000,0,8000000⟩,⟨14400000,3200000,0⟩]) Kq

theorem coverSlope7_15_2_12_160_7:priceSlope7_15_2_12_160_7.cover7 (dues7 7) 3 10000000 12 80000000=true:=
 by decide+kernel

theorem billSlope7_15_2_12_160_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*318213+160*132162*15≤100*(∑i,(12-μ i))+160*n+160*15*(1091-h):=
 billSlope7 (b:=15) (γ:=160) (G:=318213) paidSlope7_15_2_12_160_7 coverSlope7_15_2_12_160_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_162_4:Rate:=
 ⟨6200000,3799999,0,16200000,
  fun i=>([0,2160010000000,4320019665680,6648817748877,8894898728325,11090408125111,13336489201424,15434818577524,17765884769280,19929880340304][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6648817748877,8894898728325,11090408125111,13336489201424,15543716477202,17789797456650,19985306950301][i]?).getD 0,19985306950301⟩

theorem paidSlope7_15_2_12_162_4:Paid7 priceSlope7_15_2_12_162_4 9 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨17466668,1266666,4933333⟩,⟨20000002,2066666,1733333⟩,⟨24771798,1632600,1302199⟩,⟨29949996,1250000,2450000⟩,⟨32492323,1246153,0⟩,⟨37279995,1080000,0⟩,⟨41435295,952941,0⟩]) Kq

theorem coverSlope7_15_2_12_162_4:priceSlope7_15_2_12_162_4.cover7 (dues7 4) 9 10000000 12 104799992=true:=
 by decide+kernel

theorem billSlope7_15_2_12_162_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*320533+162*132162*15≤100*(∑i,(12-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=320533) paidSlope7_15_2_12_162_4 coverSlope7_15_2_12_162_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_162_5:Rate:=
 ⟨4728770,2328770,1471229,16199999,
  fun i=>([0,2160010000000,4144272811388,6659593692830,8894897679749,11095865221648,13394481529679,15493819065460][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6659593692830,8894897679749,11095865221648,13394481529679,15554491529679][i]?).getD 0,15554491529679⟩

theorem paidSlope7_15_2_12_162_5:Paid7 priceSlope7_15_2_12_162_5 7 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3799999,2400000⟩,⟨17057538,1471229,4728770⟩,⟨19999998,2066666,1733333⟩,⟨24533332,1666666,1200000⟩,⟨30171220,1250000,2449999⟩,⟨32717392,1246153,0⟩]) Kq

theorem coverSlope7_15_2_12_162_5:priceSlope7_15_2_12_162_5.cover7 (dues7 5) 7 10000000 12 96271211=true:=
 by decide+kernel

theorem billSlope7_15_2_12_162_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*320533+162*132162*15≤100*(∑i,(12-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=320533) paidSlope7_15_2_12_162_5 coverSlope7_15_2_12_162_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_162_6:Rate:=
 ⟨6986915,2226168,0,16199998,
  fun i=>([0,1990035357084,4031910173131,6423072383394,8508351866234,10705120653355][i]?).getD 0,
  fun _ i=>([0,1990035357084,4031910173131,6423072383394,8508351866234,10705120653355][i]?).getD 0,10705120678380⟩

theorem paidSlope7_15_2_12_162_6:Paid7 priceSlope7_15_2_12_162_6 5 178305 132162:=
 checked7 (rows:=[⟨0,0,9213084⟩,⟨9213083,2226168,4760747⟩,⟨15253116,1586525,5400390⟩,⟨18734578,2226168,308410⟩,⟨29431772,742056,4760747⟩]) Kq

theorem coverSlope7_15_2_12_162_6:priceSlope7_15_2_12_162_6.cover7 (dues7 6) 5 10000000 12 90213073=true:=
 by decide+kernel

theorem billSlope7_15_2_12_162_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*320533+162*132162*15≤100*(∑i,(12-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=320533) paidSlope7_15_2_12_162_6 coverSlope7_15_2_12_162_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_162_7:Rate:=
 ⟨8100000,0,0,16200000,
  fun i=>([0,1749608100000,3872974500000,6391288800000][i]?).getD 0,
  fun _ i=>([0,1749608100000,3872974500000,6391288800000][i]?).getD 0,6423073200000⟩

theorem paidSlope7_15_2_12_162_7:Paid7 priceSlope7_15_2_12_162_7 3 178305 132162:=
 checked7 (rows:=[⟨0,0,8100000⟩,⟨8100000,0,8100000⟩,⟨14580000,3240000,0⟩]) Kq

theorem coverSlope7_15_2_12_162_7:priceSlope7_15_2_12_162_7.cover7 (dues7 7) 3 10000000 12 81000000=true:=
 by decide+kernel

theorem billSlope7_15_2_12_162_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*320533+162*132162*15≤100*(∑i,(12-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=320533) paidSlope7_15_2_12_162_7 coverSlope7_15_2_12_162_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_170_4:Rate:=
 ⟨6972346,3027653,0,16972345,
  fun i=>([0,2160010000000,4320019665680,6802082287557,9080761197241,11449018074477,13727697536625,16028803726596,18286681010965,20505114274512][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6802082287557,9080761197241,11449018074477,13727697536625,16028803726596,18286681010965,20529779824182][i]?).getD 0,20529780070855⟩

theorem paidSlope7_15_2_12_170_4:Paid7 priceSlope7_15_2_12_170_4 9 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨17981566,1009217,5963129⟩,⟨20000001,2324115,703537⟩,⟨26010876,1565924,2274573⟩,⟨33852523,1009217,3944693⟩,⟨33500169,1305565,0⟩,⟨49411973,605530,3944693⟩,⟨41980485,998373,0⟩]) Kq

theorem coverSlope7_15_2_12_170_4:priceSlope7_15_2_12_170_4.cover7 (dues7 4) 9 10000000 12 107889376=true:=
 by decide+kernel

theorem billSlope7_15_2_12_170_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*326657+170*132162*15≤100*(∑i,(12-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=326657) paidSlope7_15_2_12_170_4 coverSlope7_15_2_12_170_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_170_5:Rate:=
 ⟨5326848,2009726,1331712,16658558,
  fun i=>([0,2160010000000,4221163402746,6774852384790,9005248788222,11315123870993,13578472893182,15780101962088][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6774852384790,9005248788222,11315123870993,13578472893182,15780101962088][i]?).getD 0,15780101962088⟩

theorem paidSlope7_15_2_12_170_5:Paid7 priceSlope7_15_2_12_170_5 7 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3341438,3317122⟩,⟨17847142,1331712,4816278⟩,⟨19999996,2219520,1121918⟩,⟨24991893,1666666,1658561⟩,⟨29999994,1331712,2009726⟩,⟨35714026,1113812,1089496⟩]) Kq

theorem coverSlope7_15_2_12_170_5:priceSlope7_15_2_12_170_5.cover7 (dues7 5) 7 10000000 12 97965938=true:=
 by decide+kernel

theorem billSlope7_15_2_12_170_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*326657+170*132162*15≤100*(∑i,(12-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=326657) paidSlope7_15_2_12_170_5 coverSlope7_15_2_12_170_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_170_6:Rate:=
 ⟨7331948,2336102,0,16999998,
  fun i=>([0,2088308684051,4231016856094,6740261149924,8928517445064,11233769112934][i]?).getD 0,
  fun _ i=>([0,2088308684051,4231016856094,6740261149924,8928517445064,11233769112934][i]?).getD 0,11233769112934⟩

theorem paidSlope7_15_2_12_170_6:Paid7 priceSlope7_15_2_12_170_6 5 178305 132162:=
 checked7 (rows:=[⟨0,0,9668051⟩,⟨9668050,2336102,4995846⟩,⟨16006356,1664872,5667076⟩,⟨19659744,2336102,323640⟩,⟨30885202,778700,4995846⟩]) Kq

theorem coverSlope7_15_2_12_170_6:priceSlope7_15_2_12_170_6.cover7 (dues7 6) 5 10000000 12 94668040=true:=
 by decide+kernel

theorem billSlope7_15_2_12_170_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*326657+170*132162*15≤100*(∑i,(12-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=326657) paidSlope7_15_2_12_170_6 coverSlope7_15_2_12_170_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_170_7:Rate:=
 ⟨8500000,0,0,17000000,
  fun i=>([0,1836008500000,4064232500000,6706907993460][i]?).getD 0,
  fun _ i=>([0,1836008500000,4064232500000,6706907993460][i]?).getD 0,6740262000000⟩

theorem paidSlope7_15_2_12_170_7:Paid7 priceSlope7_15_2_12_170_7 3 178305 132162:=
 checked7 (rows:=[⟨0,0,8500000⟩,⟨8500000,0,8500000⟩,⟨15300003,3399999,0⟩]) Kq

theorem coverSlope7_15_2_12_170_7:priceSlope7_15_2_12_170_7.cover7 (dues7 7) 3 10000000 12 85000000=true:=
 by decide+kernel

theorem billSlope7_15_2_12_170_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*326657+170*132162*15≤100*(∑i,(12-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=326657) paidSlope7_15_2_12_170_7 coverSlope7_15_2_12_170_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_14_162_4:Rate:=
 ⟨5035623,2635623,1164376,16200000,
  fun i=>([0,2160010000000,4144272811388,6648816962445,8912647328956,11072657058515,13336487674703,15434816742516,17788001334272,19985304397648][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6648816962445,8912647328956,11072657328956,13336487674703,15561464291401,17825294657912,19985304657912][i]?).getD 0,19985304657912⟩

theorem paidSlope7_15_2_14_162_4:Paid7 priceSlope7_15_2_14_162_4 9 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3799999,2400000⟩,⟨17466665,1266666,4933333⟩,⟨19999994,2306733,52868⟩,⟨25547241,1521822,1634531⟩,⟨29949991,1250000,2449999⟩,⟨32492316,1246153,0⟩,⟨37364363,1080000,0⟩,⟨41646721,952941,0⟩]) Kq

theorem coverSlope7_15_2_14_162_4:priceSlope7_15_2_14_162_4.cover7 (dues7 4) 9 10000000 14 124799976=true:=
 by decide+kernel

theorem billSlope7_15_2_14_162_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*844821+162*132162*15≤100*(∑i,(14-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=844821) paidSlope7_15_2_14_162_4 coverSlope7_15_2_14_162_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_14_162_5:Rate:=
 ⟨4728770,2328770,1471229,16200000,
  fun i=>([0,2160010000000,4144272811388,6659593692830,8894897679749,11154143502848,13394481745680,15493819065460][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6659593692830,8894897679749,11154143502848,13394481745680,15554491745680][i]?).getD 0,15554491745680⟩

theorem paidSlope7_15_2_14_162_5:Paid7 priceSlope7_15_2_14_162_5 7 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3799999,2400000⟩,⟨17057538,1471229,4728770⟩,⟨19999998,2066666,1733333⟩,⟨24399992,1800000,0⟩,⟨30171220,1250000,2450000⟩,⟨32717392,1246153,0⟩]) Kq

theorem coverSlope7_15_2_14_162_5:priceSlope7_15_2_14_162_5.cover7 (dues7 5) 7 10000000 14 116271207=true:=
 by decide+kernel

theorem billSlope7_15_2_14_162_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*844821+162*132162*15≤100*(∑i,(14-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=844821) paidSlope7_15_2_14_162_5 coverSlope7_15_2_14_162_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_14_162_6:Rate:=
 ⟨4933333,2533333,1266666,16200000,
  fun i=>([0,2160010000000,4320019141392,6713792651424,8894897679749,11054907492270][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6713792651424,8894897679749,11054907679749][i]?).getD 0,11054907679749⟩

theorem paidSlope7_15_2_14_162_6:Paid7 priceSlope7_15_2_14_162_6 5 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2751881,4496236⟩,⟨14999996,2500000,3700000⟩,⟨19999998,2066666,1733333⟩,⟨27834679,1266666,1898654⟩]) Kq

theorem coverSlope7_15_2_14_162_6:priceSlope7_15_2_14_162_6.cover7 (dues7 6) 5 10000000 14 110999979=true:=
 by decide+kernel

theorem billSlope7_15_2_14_162_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*844821+162*132162*15≤100*(∑i,(14-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=844821) paidSlope7_15_2_14_162_6 coverSlope7_15_2_14_162_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_14_162_7:Rate:=
 ⟨6200000,3799999,0,16199999,
  fun i=>([0,2160010000000,4320019665680,6648817748877][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6648817748877][i]?).getD 0,6648817748877⟩

theorem paidSlope7_15_2_14_162_7:Paid7 priceSlope7_15_2_14_162_7 3 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨17466668,1266666,4933333⟩]) Kq

theorem coverSlope7_15_2_14_162_7:priceSlope7_15_2_14_162_7.cover7 (dues7 7) 3 10000000 14 100999993=true:=
 by decide+kernel

theorem billSlope7_15_2_14_162_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*844821+162*132162*15≤100*(∑i,(14-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=844821) paidSlope7_15_2_14_162_7 coverSlope7_15_2_14_162_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_14_164_4:Rate:=
 ⟨5306666,2506666,1093333,16399999,
  fun i=>([0,2160010000000,4177808459711,6688504951424,8958518429144,11166653713406,13436667686847,15576675126056,17920487752496,20112555092112][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6688504951424,8958518429144,11166653713406,13436667686847,15647023380568,17920487752496,20125172638271][i]?).getD 0,20125172638271⟩

theorem paidSlope7_15_2_14_164_4:Paid7 priceSlope7_15_2_14_164_4 9 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3600000,2799999⟩,⟨17599996,1200000,5200000⟩,⟨19999994,2342857,0⟩,⟨25818548,1511635,1865094⟩,⟨30799992,1200000,2799999⟩,⟨32707691,1261538,0⟩,⟨37493330,1093333,0⟩,⟨41705118,964705,0⟩]) Kq

theorem coverSlope7_15_2_14_164_4:priceSlope7_15_2_14_164_4.cover7 (dues7 4) 9 10000000 14 125599976=true:=
 by decide+kernel

theorem billSlope7_15_2_14_164_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*846519+164*132162*15≤100*(∑i,(14-μ i))+164*n+164*15*(1091-h):=
 billSlope7 (b:=15) (γ:=164) (G:=846519) paidSlope7_15_2_14_164_4 coverSlope7_15_2_14_164_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_14_164_5:Rate:=
 ⟨4987138,2187138,1412861,16400000,
  fun i=>([0,2167456309910,4177808411388,6699718891486,8943026945442,11259485542448,13475289736832,15616343542568][i]?).getD 0,
  fun _ i=>([0,2167456309910,4334912619820,6699718891486,8943026945442,11259485542448,13475289736832,15642746046742][i]?).getD 0,15642746536832⟩

theorem paidSlope7_15_2_14_164_5:Paid7 priceSlope7_15_2_14_164_5 7 178305 132162:=
 checked7 (rows:=[⟨161384,0,9838614⟩,⟨9999998,3599999,2800000⟩,⟨17174274,1412861,4987138⟩,⟨19999996,2133333,1466666⟩,⟨24577772,1822222,0⟩,⟨30132853,1280000,2320000⟩,⟨32859014,1261538,0⟩]) Kq

theorem coverSlope7_15_2_14_164_5:priceSlope7_15_2_14_164_5.cover7 (dues7 5) 7 10000000 14 117012839=true:=
 by decide+kernel

theorem billSlope7_15_2_14_164_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*846519+164*132162*15≤100*(∑i,(14-μ i))+164*n+164*15*(1091-h):=
 billSlope7 (b:=15) (γ:=164) (G:=846519) paidSlope7_15_2_14_164_5 coverSlope7_15_2_14_164_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_14_164_6:Rate:=
 ⟨5199999,2400000,1200000,16399998,
  fun i=>([0,2160010000000,4320019665680,6756993107028,8943027731874,11116721751424][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6756993107028,8943027731874,11116721751424][i]?).getD 0,11116721751424⟩

theorem paidSlope7_15_2_14_164_6:Paid7 priceSlope7_15_2_14_164_6 5 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨15000000,2499999,3900000⟩,⟨19999999,2133333,1466666⟩,⟨27999996,1200000,2800000⟩]) Kq

theorem coverSlope7_15_2_14_164_6:priceSlope7_15_2_14_164_6.cover7 (dues7 6) 5 10000000 14 111999987=true:=
 by decide+kernel

theorem billSlope7_15_2_14_164_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*846519+164*132162*15≤100*(∑i,(14-μ i))+164*n+164*15*(1091-h):=
 billSlope7 (b:=15) (γ:=164) (G:=846519) paidSlope7_15_2_14_164_6 coverSlope7_15_2_14_164_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_14_164_7:Rate:=
 ⟨6399999,3600000,0,16399998,
  fun i=>([0,2160010000000,4320019665680,6688505259711][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6688505259711][i]?).getD 0,6688505259711⟩

theorem paidSlope7_15_2_14_164_7:Paid7 priceSlope7_15_2_14_164_7 3 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨17599998,1200000,5199999⟩]) Kq

theorem coverSlope7_15_2_14_164_7:priceSlope7_15_2_14_164_7.cover7 (dues7 7) 3 10000000 14 101999988=true:=
 by decide+kernel

theorem billSlope7_15_2_14_164_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*846519+164*132162*15≤100*(∑i,(14-μ i))+164*n+164*15*(1091-h):=
 billSlope7 (b:=15) (γ:=164) (G:=846519) paidSlope7_15_2_14_164_7 coverSlope7_15_2_14_164_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_14_168_4:Rate:=
 ⟨5765690,2165690,1034309,16800000,
  fun i=>([0,2160009783999,4244879611388,6767880962445,9049143764992,11358797665690,13640060864856,15892656530876,18187620517656,20388828745776][i]?).getD 0,
  fun _ i=>([0,2160009783999,4320019567998,6767880962445,9049143764992,11358797665690,13640060864856,15892656530876,18187620517656,20407941827301][i]?).getD 0,20407942117656⟩

theorem paidSlope7_15_2_14_168_4:Paid7 priceSlope7_15_2_14_168_4 9 178305 132162:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨9999998,3199999,3600000⟩,⟨17866665,1066666,5733333⟩,⟨19999993,2400000,0⟩,⟨26179846,1517164,2248506⟩,⟨32933334,1066666,3600000⟩,⟨33261542,1292307,0⟩,⟨39119674,1034309,1285352⟩,⟨41904894,988235,0⟩]) Kq

theorem coverSlope7_15_2_14_168_4:priceSlope7_15_2_14_168_4.cover7 (dues7 4) 9 10000000 14 127199976=true:=
 by decide+kernel

theorem billSlope7_15_2_14_168_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*849612+168*132162*15≤100*(∑i,(14-μ i))+168*n+168*15*(1091-h):=
 billSlope7 (b:=15) (γ:=168) (G:=849612) paidSlope7_15_2_14_168_4 coverSlope7_15_2_14_168_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_14_168_5:Rate:=
 ⟨5326848,2009726,1331712,16658558,
  fun i=>([0,2201628246848,4221163402746,6751293153280,9005248788222,11376844581462,13578472893182,15780101962088][i]?).getD 0,
  fun _ i=>([0,2201628246848,4403256493696,6751293153280,9005248788222,11376844581462,13578472893182,15780101962088][i]?).getD 0,15780101962088⟩

theorem paidSlope7_15_2_14_168_5:Paid7 priceSlope7_15_2_14_168_5 7 178305 132162:=
 checked7 (rows:=[⟨901950,0,9098048⟩,⟨9999998,3341438,3317122⟩,⟨17336572,1331712,5326848⟩,⟨19999996,2219520,1121918⟩,⟨24850686,1807875,387678⟩,⟨29999994,1331712,2009726⟩,⟨35714026,1113812,1089496⟩]) Kq

theorem coverSlope7_15_2_14_168_5:priceSlope7_15_2_14_168_5.cover7 (dues7 5) 7 10000000 14 117965934=true:=
 by decide+kernel

theorem billSlope7_15_2_14_168_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*849612+168*132162*15≤100*(∑i,(14-μ i))+168*n+168*15*(1091-h):=
 billSlope7 (b:=15) (γ:=168) (G:=849612) paidSlope7_15_2_14_168_5 coverSlope7_15_2_14_168_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_14_168_6:Rate:=
 ⟨5733333,2133333,1066666,16799999,
  fun i=>([0,2160010000000,4320019141392,6843393035423,9039285679749,11286615129935][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6843393035423,9039285679749,11286615129935][i]?).getD 0,11286615129935⟩

theorem paidSlope7_15_2_14_168_6:Paid7 priceSlope7_15_2_14_168_6 5 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2751881,4496236⟩,⟨14999996,2500000,4299999⟩,⟨19999998,2266666,933333⟩,⟨29333334,1066666,3599999⟩]) Kq

theorem coverSlope7_15_2_14_168_6:priceSlope7_15_2_14_168_6.cover7 (dues7 6) 5 10000000 14 113999979=true:=
 by decide+kernel

theorem billSlope7_15_2_14_168_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*849612+168*132162*15≤100*(∑i,(14-μ i))+168*n+168*15*(1091-h):=
 billSlope7 (b:=15) (γ:=168) (G:=849612) paidSlope7_15_2_14_168_6 coverSlope7_15_2_14_168_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_14_168_7:Rate:=
 ⟨6799999,3200000,0,16799998,
  fun i=>([0,2160010000000,4320019665680,6767881748877][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6767881748877][i]?).getD 0,6767881748877⟩

theorem paidSlope7_15_2_14_168_7:Paid7 priceSlope7_15_2_14_168_7 3 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨17866668,1066666,5733333⟩]) Kq

theorem coverSlope7_15_2_14_168_7:priceSlope7_15_2_14_168_7.cover7 (dues7 7) 3 10000000 14 103999988=true:=
 by decide+kernel

theorem billSlope7_15_2_14_168_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*849612+168*132162*15≤100*(∑i,(14-μ i))+168*n+168*15*(1091-h):=
 billSlope7 (b:=15) (γ:=168) (G:=849612) paidSlope7_15_2_14_168_7 coverSlope7_15_2_14_168_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_14_170_4:Rate:=
 ⟨6366816,2422122,605530,16972345,
  fun i=>([0,2160010000000,4273778459977,6802081501125,9088191541280,11441586233626,13727696488049,16028802678020,18286679438101,20505112701648][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6802081501125,9088191541280,11441586233626,13727696488049,16028802678020,18286679438101,20529777989174][i]?).getD 0,20529778497991⟩

theorem paidSlope7_15_2_14_170_4:Paid7 priceSlope7_15_2_14_170_4 9 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3027653,3944693⟩,⟨17981563,1009217,5963129⟩,⟨20000000,2424620,0⟩,⟨26335520,1519546,2413706⟩,⟨33852519,1009217,3944693⟩,⟨33500165,1305565,0⟩,⟨49411967,605530,3944693⟩,⟨41980479,998373,0⟩]) Kq

theorem coverSlope7_15_2_14_170_4:priceSlope7_15_2_14_170_4.cover7 (dues7 4) 9 10000000 14 127889364=true:=
 by decide+kernel

theorem billSlope7_15_2_14_170_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*850945+170*132162*15≤100*(∑i,(14-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=850945) paidSlope7_15_2_14_170_4 coverSlope7_15_2_14_170_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_14_170_5:Rate:=
 ⟨5326848,2009726,1331712,16658558,
  fun i=>([0,2201628246848,4221163402746,6751293153280,9005248788222,11376844581462,13578472893182,15780101962088][i]?).getD 0,
  fun _ i=>([0,2201628246848,4403256493696,6751293153280,9005248788222,11376844581462,13578472893182,15780101962088][i]?).getD 0,15780101962088⟩

theorem paidSlope7_15_2_14_170_5:Paid7 priceSlope7_15_2_14_170_5 7 178305 132162:=
 checked7 (rows:=[⟨901950,0,9098048⟩,⟨9999998,3341438,3317122⟩,⟨17336572,1331712,5326848⟩,⟨19999996,2219520,1121918⟩,⟨24850686,1807875,387678⟩,⟨29999994,1331712,2009726⟩,⟨35714026,1113812,1089496⟩]) Kq

theorem coverSlope7_15_2_14_170_5:priceSlope7_15_2_14_170_5.cover7 (dues7 5) 7 10000000 14 117965934=true:=
 by decide+kernel

theorem billSlope7_15_2_14_170_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*850945+170*132162*15≤100*(∑i,(14-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=850945) paidSlope7_15_2_14_170_5 coverSlope7_15_2_14_170_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_14_170_6:Rate:=
 ⟨6000000,2000000,1000000,17000000,
  fun i=>([0,2160010000000,4320020189968,6878056001601,9087416780450,11371564000000][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020189968,6878056001601,9087416780450,11371564000000][i]?).getD 0,11371564001601⟩

theorem paidSlope7_15_2_14_170_6:Paid7 priceSlope7_15_2_14_170_6 5 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000002,2751881,4496236⟩,⟨15324149,2337926,4662073⟩,⟨20000003,2333333,666666⟩,⟨30000000,1000000,4000000⟩]) Kq

theorem coverSlope7_15_2_14_170_6:priceSlope7_15_2_14_170_6.cover7 (dues7 6) 5 10000000 14 115000000=true:=
 by decide+kernel

theorem billSlope7_15_2_14_170_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*850945+170*132162*15≤100*(∑i,(14-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=850945) paidSlope7_15_2_14_170_6 coverSlope7_15_2_14_170_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_14_170_7:Rate:=
 ⟨7000000,3000000,0,17000000,
  fun i=>([0,2160010000000,4320020189968,6807570046143][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020189968,6807570046143][i]?).getD 0,6807570046143⟩

theorem paidSlope7_15_2_14_170_7:Paid7 priceSlope7_15_2_14_170_7 3 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000002,2751881,4496236⟩,⟨18000001,1000000,5999999⟩]) Kq

theorem coverSlope7_15_2_14_170_7:priceSlope7_15_2_14_170_7.cover7 (dues7 7) 3 10000000 14 105000000=true:=
 by decide+kernel

theorem billSlope7_15_2_14_170_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*850945+170*132162*15≤100*(∑i,(14-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=850945) paidSlope7_15_2_14_170_7 coverSlope7_15_2_14_170_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_15_162_4:Rate:=
 ⟨6200000,3800000,0,16200000,
  fun i=>([0,2160010000000,4144273600000,6648818535309,8894899514757,11090408911543,13336490296143,15434819888244,17765886080000,19929881913168][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6648818535309,8894899514757,11090408911543,13336490296143,15543718050066,17789799029514,19985308831452][i]?).getD 0,19985308831452⟩

theorem paidSlope7_15_2_15_162_4:Paid7 priceSlope7_15_2_15_162_4 9 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,3800000,2400000⟩,⟨17466671,1266666,4933333⟩,⟨20000005,2066666,1733333⟩,⟨24771801,1632600,1302199⟩,⟨29950001,1250000,2449999⟩,⟨32492328,1246153,0⟩,⟨37280000,1080000,0⟩,⟨41435301,952941,0⟩]) Kq

theorem coverSlope7_15_2_15_162_4:priceSlope7_15_2_15_162_4.cover7 (dues7 4) 9 10000000 15 134800000=true:=
 by decide+kernel

theorem billSlope7_15_2_15_162_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*1106965+162*132162*15≤100*(∑i,(15-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=1106965) paidSlope7_15_2_15_162_4 coverSlope7_15_2_15_162_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_15_162_5:Rate:=
 ⟨4641363,2241363,1558636,16200000,
  fun i=>([0,2160010000000,4144272811388,6664198555811,8913205885752,11154143502848,13417395195732,15516732286068][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6664198555811,8913205885752,11154143502848,13417395195732,15577405195732][i]?).getD 0,15577405195732⟩

theorem paidSlope7_15_2_15_162_5:Paid7 priceSlope7_15_2_15_162_5 7 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3799999,2400000⟩,⟨16882724,1558636,4641363⟩,⟨19999998,2314285,0⟩,⟨24399992,1800000,0⟩,⟨30258643,1249999,2450000⟩,⟨32804799,1246153,0⟩]) Kq

theorem coverSlope7_15_2_15_162_5:priceSlope7_15_2_15_162_5.cover7 (dues7 5) 7 10000000 15 126358614=true:=
 by decide+kernel

theorem billSlope7_15_2_15_162_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*1106965+162*132162*15≤100*(∑i,(15-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=1106965) paidSlope7_15_2_15_162_5 coverSlope7_15_2_15_162_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_15_162_6:Rate:=
 ⟨4933333,2533333,1266666,16199997,
  fun i=>([0,2160010000000,4406090654607,6648816962445,8894897679749,11054907492270][i]?).getD 0,
  fun _ i=>([0,2160010000000,4406090654607,6648816962445,8894897679749,11054907679749][i]?).getD 0,11054907679749⟩

theorem paidSlope7_15_2_15_162_6:Paid7 priceSlope7_15_2_15_162_6 5 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2238568,5522863⟩,⟨17466665,1266666,4933333⟩,⟨19999998,2066666,1733333⟩,⟨27834679,1266666,1898654⟩]) Kq

theorem coverSlope7_15_2_15_162_6:priceSlope7_15_2_15_162_6.cover7 (dues7 6) 5 10000000 15 120999977=true:=
 by decide+kernel

theorem billSlope7_15_2_15_162_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*1106965+162*132162*15≤100*(∑i,(15-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=1106965) paidSlope7_15_2_15_162_6 coverSlope7_15_2_15_162_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_15_162_7:Rate:=
 ⟨6200000,3799999,0,16199999,
  fun i=>([0,2160010000000,4320019665680,6648817748877][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6648817748877][i]?).getD 0,6648817748877⟩

theorem paidSlope7_15_2_15_162_7:Paid7 priceSlope7_15_2_15_162_7 3 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨17466668,1266666,4933333⟩]) Kq

theorem coverSlope7_15_2_15_162_7:priceSlope7_15_2_15_162_7.cover7 (dues7 7) 3 10000000 15 110999992=true:=
 by decide+kernel

theorem billSlope7_15_2_15_162_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*1106965+162*132162*15≤100*(∑i,(15-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=1106965) paidSlope7_15_2_15_162_7 coverSlope7_15_2_15_162_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_162_4:Rate:=
 ⟨6230769,3738461,0,16200000,
  fun i=>([0,2153363649230,4306727305658,6638251641939,8879525098090,11085559195353,13319287883119,15410620851316,17749752951808,19905682614096,22073808809900][i]?).getD 0,
  fun _ i=>([0,2153363649230,4306727305658,6638251641939,8879525098090,11085559195353,13319287883119,15517776740029,17759050196180,19965084293443,22198812981209][i]?).getD 0,22198812981209⟩

theorem paidSlope7_15_3_12_162_4:Paid7 priceSlope7_15_3_12_162_4 10 178305 132162:=
 checked7 (rows:=[⟨0,0,9969230⟩,⟨9969230,2743414,4482402⟩,⟨17446157,1246153,4984615⟩,⟨19938460,2076923,1661538⟩,⟨24507695,1661538,1246153⟩,⟨29907703,1246153,2492307⟩,⟨32400016,1246153,0⟩,⟨37218457,1080000,0⟩,⟨41342988,952941,0⟩,⟨45517430,852631,0⟩]) Kq

theorem coverSlope7_15_3_12_162_4:priceSlope7_15_3_12_162_4.cover7 (dues7 4) 10 10000000 12 104676916=true:=
 by decide+kernel

theorem billSlope7_15_3_12_162_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*310058+162*132162*15≤100*(∑i,(12-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=310058) paidSlope7_15_3_12_162_4 coverSlope7_15_3_12_162_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_162_5:Rate:=
 ⟨4958926,2558926,1241073,16199997,
  fun i=>([0,2160009783999,4144272811388,6648816962445,8894897679749,11095865221648,13398434604772,15434816742516,17789795695888][i]?).getD 0,
  fun _ i=>([0,2160009783999,4320019567998,6648816962445,8894897679749,11095865221648,13398434604772,15558444388771,17789795695888][i]?).getD 0,17789795695888⟩

theorem paidSlope7_15_3_12_162_5:Paid7 priceSlope7_15_3_12_162_5 8 178305 132162:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨9999998,3799999,2400000⟩,⟨17466665,1266666,4933333⟩,⟨19999998,2066666,1733333⟩,⟨24533332,1666666,1200000⟩,⟨28836358,1472727,0⟩,⟨32492316,1246153,0⟩,⟨38641090,999999,1200000⟩]) Kq

theorem coverSlope7_15_3_12_162_5:priceSlope7_15_3_12_162_5.cover7 (dues7 5) 8 10000000 12 96041055=true:=
 by decide+kernel

theorem billSlope7_15_3_12_162_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*310058+162*132162*15≤100*(∑i,(12-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=310058) paidSlope7_15_3_12_162_5 coverSlope7_15_3_12_162_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_162_6:Rate:=
 ⟨7158946,1882107,0,16199999,
  fun i=>([0,1952876489053,4007346395282,6319506817380,8505580109587,10705121242430,12846145482306][i]?).getD 0,
  fun _ i=>([0,1952876489053,4007346395282,6319506817380,8505580109587,10705121242430,12846145482306][i]?).getD 0,12846145607028⟩

theorem paidSlope7_15_3_12_162_6:Paid7 priceSlope7_15_3_12_162_6 6 178305 132162:=
 checked7 (rows:=[⟨0,0,9041053⟩,⟨9041054,1882107,5276838⟩,⟨16827369,627369,6531576⟩,⟨18460265,2260263,378155⟩,⟨26770763,1073049,3939798⟩,⟨35167362,627369,5276838⟩]) Kq

theorem coverSlope7_15_3_12_162_6:priceSlope7_15_3_12_162_6.cover7 (dues7 6) 6 10000000 12 90041048=true:=
 by decide+kernel

theorem billSlope7_15_3_12_162_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*310058+162*132162*15≤100*(∑i,(12-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=310058) paidSlope7_15_3_12_162_6 coverSlope7_15_3_12_162_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_162_7:Rate:=
 ⟨8100000,0,0,16200000,
  fun i=>([0,1936487296143,3872974500000,6263171093460,8523736447800][i]?).getD 0,
  fun _ i=>([0,1936487296143,3872974592286,6263171093460,8523736447800][i]?).getD 0,8564097600000⟩

theorem paidSlope7_15_3_12_162_7:Paid7 priceSlope7_15_3_12_162_7 4 178305 132162:=
 checked7 (rows:=[⟨4050001,0,4049999⟩,⟨8100000,0,8100000⟩,⟨13500003,2699999,2700000⟩,⟨18514290,2314285,0⟩]) Kq

theorem coverSlope7_15_3_12_162_7:priceSlope7_15_3_12_162_7.cover7 (dues7 7) 4 10000000 12 81000000=true:=
 by decide+kernel

theorem billSlope7_15_3_12_162_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*310058+162*132162*15≤100*(∑i,(12-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=310058) paidSlope7_15_3_12_162_7 coverSlope7_15_3_12_162_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_164_4:Rate:=
 ⟨6399999,3600000,0,16399998,
  fun i=>([0,2160010000000,4320019665680,6688505259711,8943027731874,11189848014189,13436668473279,15576676174632,17920489063216,20078837606544,22297928051652][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6688505259711,8943027731874,11189848014189,13436668473279,15631532991585,17920489063216,20132875746063,22379696205153][i]?).getD 0,22379696205153⟩

theorem paidSlope7_15_3_12_164_4:Paid7 priceSlope7_15_3_12_164_4 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨17599998,1200000,5199999⟩,⟨19999999,2133333,1466666⟩,⟨24805288,1656387,1430837⟩,⟨30799995,1200000,2799999⟩,⟨32707695,1261538,0⟩,⟨37493335,1093333,0⟩,⟨41576496,964705,0⟩,⟨45894768,863157,0⟩]) Kq

theorem coverSlope7_15_3_12_164_4:priceSlope7_15_3_12_164_4.cover7 (dues7 4) 10 10000000 12 105599988=true:=
 by decide+kernel

theorem billSlope7_15_3_12_164_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*311353+164*132162*15≤100*(∑i,(12-μ i))+164*n+164*15*(1091-h):=
 billSlope7 (b:=15) (γ:=164) (G:=311353) paidSlope7_15_3_12_164_4 coverSlope7_15_3_12_164_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_164_5:Rate:=
 ⟨5356524,2556524,1043475,16399999,
  fun i=>([0,2160010000000,4177808675712,6688504951424,8943026945442,11191494267791,13499120453964,15576675126056,17886054365776][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6688504951424,8943026945442,11191494267791,13499120453964,15659130453964,17886054365776][i]?).getD 0,17886054365776⟩

theorem paidSlope7_15_3_12_164_5:Paid7 priceSlope7_15_3_12_164_5 8 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3600000,2800000⟩,⟨17599996,1200000,5200000⟩,⟨19999996,2133333,1466666⟩,⟨24733333,1666666,1399999⟩,⟨28945446,1490909,0⟩,⟨32707691,1261538,0⟩,⟨38843492,999999,1400000⟩]) Kq

theorem coverSlope7_15_3_12_164_5:priceSlope7_15_3_12_164_5.cover7 (dues7 5) 8 10000000 12 96643457=true:=
 by decide+kernel

theorem billSlope7_15_3_12_164_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*311353+164*132162*15≤100*(∑i,(12-μ i))+164*n+164*15*(1091-h):=
 billSlope7 (b:=15) (γ:=164) (G:=311353) paidSlope7_15_3_12_164_5 coverSlope7_15_3_12_164_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_164_6:Rate:=
 ⟨7247328,1905343,0,16399999,
  fun i=>([0,1976986088671,4056819817884,6397525687725,8610587252240,10837283266645,13004739984632][i]?).getD 0,
  fun _ i=>([0,1976986088671,4056819817884,6397525687725,8610587252240,10837283266645,13004739984632][i]?).getD 0,13004740007028⟩

theorem paidSlope7_15_3_12_164_6:Paid7 priceSlope7_15_3_12_164_6 6 178305 132162:=
 checked7 (rows:=[⟨0,0,9152671⟩,⟨9152672,1905343,5341984⟩,⟨17035116,635114,6612213⟩,⟨18688172,2288167,382824⟩,⟨27101272,1086296,3988437⟩,⟨35601532,635114,5341984⟩]) Kq

theorem coverSlope7_15_3_12_164_6:priceSlope7_15_3_12_164_6.cover7 (dues7 6) 6 10000000 12 91152666=true:=
 by decide+kernel

theorem billSlope7_15_3_12_164_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*311353+164*132162*15≤100*(∑i,(12-μ i))+164*n+164*15*(1091-h):=
 billSlope7 (b:=15) (γ:=164) (G:=311353) paidSlope7_15_3_12_164_6 coverSlope7_15_3_12_164_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_164_7:Rate:=
 ⟨8199999,0,0,16399999,
  fun i=>([0,1960394283999,3920788521855,6340493426769,8628966720984][i]?).getD 0,
  fun _ i=>([0,1960394283999,3920788567998,6340493426769,8628966720984][i]?).getD 0,8669826671352⟩

theorem paidSlope7_15_3_12_164_7:Paid7 priceSlope7_15_3_12_164_7 4 178305 132162:=
 checked7 (rows:=[⟨4100000,0,4099999⟩,⟨8199999,0,8199999⟩,⟨13666665,2733333,2733333⟩,⟨18742854,2342857,0⟩]) Kq

theorem coverSlope7_15_3_12_164_7:priceSlope7_15_3_12_164_7.cover7 (dues7 7) 4 10000000 12 81999990=true:=
 by decide+kernel

theorem billSlope7_15_3_12_164_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*311353+164*132162*15≤100*(∑i,(12-μ i))+164*n+164*15*(1091-h):=
 billSlope7 (b:=15) (γ:=164) (G:=311353) paidSlope7_15_3_12_164_7 coverSlope7_15_3_12_164_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_170_4:Rate:=
 ⟨6946420,3053579,0,16946419,
  fun i=>([0,2160010000000,4320019665680,6796937578260,9074522145618,11394518312877,13714514643868,15992099604243,18309691482364,20485804865280,22789037862828][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6796937578260,9074522145618,11394518312877,13714514643868,15992099604243,18309691482364,20511452222128,22789037862828][i]?).getD 0,22789037862828⟩

theorem paidSlope7_15_3_12_170_4:Paid7 priceSlope7_15_3_12_170_4 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨17964283,1017859,5928560⟩,⟨20000000,2315473,738106⟩,⟨27824340,1303154,3036957⟩,⟨33714252,1017859,3892840⟩,⟨33665307,1278442,326667⟩,⟨39022603,1062160,1014012⟩,⟨41962182,996848,0⟩,⟨57021380,610715,2671408⟩]) Kq

theorem coverSlope7_15_3_12_170_4:priceSlope7_15_3_12_170_4.cover7 (dues7 4) 10 10000000 12 107785672=true:=
 by decide+kernel

theorem billSlope7_15_3_12_170_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*313991+170*132162*15≤100*(∑i,(12-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=313991) paidSlope7_15_3_12_170_4 coverSlope7_15_3_12_170_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_170_5:Rate:=
 ⟨5999999,1999999,1000000,16999997,
  fun i=>([0,2160010000000,4278415259711,6807568735423,9087414945442,11478381267791,13801178230984,16050647256176,18318831055376][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6807568735423,9087414945442,11478381267791,13801178230984,16050647256176,18318831055376][i]?).getD 0,18318831055376⟩

theorem paidSlope7_15_3_12_170_5:Paid7 priceSlope7_15_3_12_170_5 8 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3000000,3999999⟩,⟨17999996,1000000,5999999⟩,⟨19999996,2333333,666666⟩,⟨25333333,1666666,1999999⟩,⟨29272726,1545454,0⟩,⟨33538457,1307692,0⟩,⟨40000017,999999,2000000⟩]) Kq

theorem coverSlope7_15_3_12_170_5:priceSlope7_15_3_12_170_5.cover7 (dues7 5) 8 10000000 12 98999982=true:=
 by decide+kernel

theorem billSlope7_15_3_12_170_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*313991+170*132162*15≤100*(∑i,(12-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=313991) paidSlope7_15_3_12_170_5 coverSlope7_15_3_12_170_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_170_6:Rate:=
 ⟨7512474,1975051,0,16999999,
  fun i=>([0,2049314887525,4205240085690,6631581565011,8925608752502,11233769290604,13480523262166][i]?).getD 0,
  fun _ i=>([0,2049314887525,4205240085690,6631581565011,8925608752502,11233769290604,13480523262166][i]?).getD 0,13480523262166⟩

theorem paidSlope7_15_3_12_170_6:Paid7 priceSlope7_15_3_12_170_6 6 178305 132162:=
 checked7 (rows:=[⟨0,0,9487525⟩,⟨9487526,1975051,5537422⟩,⟨17658352,658350,6854123⟩,⟨19371882,2371881,396830⟩,⟨28092777,1126039,4134356⟩,⟨36904026,658350,5537422⟩]) Kq

theorem coverSlope7_15_3_12_170_6:priceSlope7_15_3_12_170_6.cover7 (dues7 6) 6 10000000 12 94487520=true:=
 by decide+kernel

theorem billSlope7_15_3_12_170_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*313991+170*132162*15≤100*(∑i,(12-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=313991) paidSlope7_15_3_12_170_6 coverSlope7_15_3_12_170_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_170_7:Rate:=
 ⟨8500000,0,0,17000000,
  fun i=>([0,2032116250000,4064232500000,6572463513201,8944661708680][i]?).getD 0,
  fun _ i=>([0,2032116250000,4064232500000,6572463513201,8944661708680][i]?).getD 0,8987016000000⟩

theorem paidSlope7_15_3_12_170_7:Paid7 priceSlope7_15_3_12_170_7 4 178305 132162:=
 checked7 (rows:=[⟨4250000,0,4250000⟩,⟨8500000,0,8500000⟩,⟨14166668,2833333,2833333⟩,⟨19428574,2428571,0⟩]) Kq

theorem coverSlope7_15_3_12_170_7:priceSlope7_15_3_12_170_7.cover7 (dues7 7) 4 10000000 12 85000000=true:=
 by decide+kernel

theorem billSlope7_15_3_12_170_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*313991+170*132162*15≤100*(∑i,(12-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=313991) paidSlope7_15_3_12_170_7 coverSlope7_15_3_12_170_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_14_170_4:Rate:=
 ⟨6946420,3053579,0,16946419,
  fun i=>([0,2160010000000,4320019665680,6796937578260,9074522145618,11394518312877,13714514643868,15992099604243,18309691482364,20485804865280,22789037862828][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6796937578260,9074522145618,11394518312877,13714514643868,15992099604243,18309691482364,20511452222128,22789037862828][i]?).getD 0,22789037862828⟩

theorem paidSlope7_15_3_14_170_4:Paid7 priceSlope7_15_3_14_170_4 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨17964283,1017859,5928560⟩,⟨20000000,2315473,738106⟩,⟨27824340,1303154,3036957⟩,⟨33714252,1017859,3892840⟩,⟨33665307,1278442,326667⟩,⟨39022603,1062160,1014012⟩,⟨41962182,996848,0⟩,⟨57021380,610715,2671408⟩]) Kq

theorem coverSlope7_15_3_14_170_4:priceSlope7_15_3_14_170_4.cover7 (dues7 4) 10 10000000 14 127785670=true:=
 by decide+kernel

theorem billSlope7_15_3_14_170_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*838279+170*132162*15≤100*(∑i,(14-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=838279) paidSlope7_15_3_14_170_4 coverSlope7_15_3_14_170_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_14_170_5:Rate:=
 ⟨6000000,1999999,999999,16999999,
  fun i=>([0,2249468677960,4517652218592,6807568420596,9087414421154,11511261132822,13801177182408,16050646207600,18318829851839][i]?).getD 0,
  fun _ i=>([0,2249468677960,4517652218592,6807568420596,9087414421154,11511261132822,13801177182408,16050646207600,18318829851839][i]?).getD 0,18318829851839⟩

theorem paidSlope7_15_3_14_170_5:Paid7 priceSlope7_15_3_14_170_5 8 178305 132162:=
 checked7 (rows:=[⟨1938741,0,8061256⟩,⟨9999997,1573233,6853532⟩,⟨17999997,999999,6000000⟩,⟨19999994,2333333,666666⟩,⟨25258101,1741893,1322958⟩,⟨29272722,1545454,0⟩,⟨33538453,1307692,0⟩,⟨39999985,1000000,1999999⟩]) Kq

theorem coverSlope7_15_3_14_170_5:priceSlope7_15_3_14_170_5.cover7 (dues7 5) 8 10000000 14 118999968=true:=
 by decide+kernel

theorem billSlope7_15_3_14_170_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*838279+170*132162*15≤100*(∑i,(14-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=838279) paidSlope7_15_3_14_170_5 coverSlope7_15_3_14_170_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_14_170_6:Rate:=
 ⟨6999999,3000000,0,16999998,
  fun i=>([0,2160010000000,4278415521855,6807569475712,9173404997567,11495004725348,13741758473279][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6807569475712,9173404997567,11495004725348,13741758473279][i]?).getD 0,13741758473279⟩

theorem paidSlope7_15_3_14_170_6:Paid7 priceSlope7_15_3_14_170_6 6 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,3000000,3999999⟩,⟨17999998,1000000,6000000⟩,⟨23999997,1000000,5999999⟩,⟨25295301,1704697,1657724⟩,⟨33999995,1000000,3999999⟩]) Kq

theorem coverSlope7_15_3_14_170_6:priceSlope7_15_3_14_170_6.cover7 (dues7 6) 6 10000000 14 114999987=true:=
 by decide+kernel

theorem billSlope7_15_3_14_170_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*838279+170*132162*15≤100*(∑i,(14-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=838279) paidSlope7_15_3_14_170_6 coverSlope7_15_3_14_170_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_14_170_7:Rate:=
 ⟨7000000,3000000,0,17000000,
  fun i=>([0,2160010000000,4278416046143,6807570046143,9087416780450][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6807570046143,9087416780450][i]?).getD 0,9087416780450⟩

theorem paidSlope7_15_3_14_170_7:Paid7 priceSlope7_15_3_14_170_7 4 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000001,3000000,3999999⟩,⟨18000001,1000000,5999999⟩,⟨20000003,2333333,666666⟩]) Kq

theorem coverSlope7_15_3_14_170_7:priceSlope7_15_3_14_170_7.cover7 (dues7 7) 4 10000000 14 105000000=true:=
 by decide+kernel

theorem billSlope7_15_3_14_170_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*838279+170*132162*15≤100*(∑i,(14-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=838279) paidSlope7_15_3_14_170_7 coverSlope7_15_3_14_170_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_14_180_4:Rate:=
 ⟨6946420,3053579,0,16946419,
  fun i=>([0,2160010000000,4320019665680,6796937578260,9074522145618,11394518312877,13714514643868,15992099604243,18309691482364,20485804865280,22789037862828][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6796937578260,9074522145618,11394518312877,13714514643868,15992099604243,18309691482364,20511452222128,22789037862828][i]?).getD 0,22789037862828⟩

theorem paidSlope7_15_3_14_180_4:Paid7 priceSlope7_15_3_14_180_4 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨17964283,1017859,5928560⟩,⟨20000000,2315473,738106⟩,⟨27824340,1303154,3036957⟩,⟨33714252,1017859,3892840⟩,⟨33665307,1278442,326667⟩,⟨39022603,1062160,1014012⟩,⟨41962182,996848,0⟩,⟨57021380,610715,2671408⟩]) Kq

theorem coverSlope7_15_3_14_180_4:priceSlope7_15_3_14_180_4.cover7 (dues7 4) 10 10000000 14 127785670=true:=
 by decide+kernel

theorem billSlope7_15_3_14_180_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*839405+180*132162*15≤100*(∑i,(14-μ i))+180*n+180*15*(1091-h):=
 billSlope7 (b:=15) (γ:=180) (G:=839405) paidSlope7_15_3_14_180_4 coverSlope7_15_3_14_180_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_14_180_5:Rate:=
 ⟨6844420,844420,1155579,17999999,
  fun i=>([0,2309407451243,4723405459552,7137403257929,9446810914056,11995200116495,14304607706388,16753687912559,19132603370662][i]?).getD 0,
  fun _ i=>([0,2309407451243,4723405459552,7137403257929,9446810919104,11995200116495,14304607706388,16753687912559,19132603374424][i]?).getD 0,19132603780397⟩

theorem paidSlope7_15_3_14_180_5:Paid7 priceSlope7_15_3_14_180_5 8 178305 132162:=
 checked7 (rows:=[⟨3237715,0,6762283⟩,⟨9999998,346161,9307676⟩,⟨19978181,1155579,4555077⟩,⟨20500000,2499999,500000⟩,⟨26244851,1755147,2203671⟩,⟨29818182,1636363,0⟩,⟨35999990,1250000,1749999⟩,⟨40012714,1142857,857142⟩]) Kq

theorem coverSlope7_15_3_14_180_5:priceSlope7_15_3_14_180_5.cover7 (dues7 5) 8 10000000 14 123155557=true:=
 by decide+kernel

theorem billSlope7_15_3_14_180_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*839405+180*132162*15≤100*(∑i,(14-μ i))+180*n+180*15*(1091-h):=
 billSlope7 (b:=15) (γ:=180) (G:=839405) paidSlope7_15_3_14_180_5 coverSlope7_15_3_14_180_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_14_180_6:Rate:=
 ⟨8000000,1999999,0,17999999,
  fun i=>([0,2160009783999,4446093735676,7006009748877,9457046728325,11894579201615,14273495070629][i]?).getD 0,
  fun _ i=>([0,2160009783999,4446093735676,7006009748877,9457046728325,11894579201615,14273495070629][i]?).getD 0,14273495207028⟩

theorem paidSlope7_15_3_14_180_6:Paid7 priceSlope7_15_3_14_180_6 6 178305 132162:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨10000000,1999999,6000000⟩,⟨18666668,666666,7333333⟩,⟨26000002,666666,7333333⟩,⟨29039706,1280042,4159871⟩,⟨34429159,1157084,3057493⟩]) Kq

theorem coverSlope7_15_3_14_180_6:priceSlope7_15_3_14_180_6.cover7 (dues7 6) 6 10000000 14 119999992=true:=
 by decide+kernel

theorem billSlope7_15_3_14_180_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*839405+180*132162*15≤100*(∑i,(14-μ i))+180*n+180*15*(1091-h):=
 billSlope7 (b:=15) (γ:=180) (G:=839405) paidSlope7_15_3_14_180_6 coverSlope7_15_3_14_180_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_14_180_7:Rate:=
 ⟨8000000,1999999,0,17999999,
  fun i=>([0,2160010000000,4446093735676,7006009748877,9470817753952][i]?).getD 0,
  fun _ i=>([0,2160010000000,4446093735676,7006009748877,9470817753952][i]?).getD 0,9515663471352⟩

theorem paidSlope7_15_3_14_180_7:Paid7 priceSlope7_15_3_14_180_7 4 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,1999999,6000000⟩,⟨18666668,666666,7333333⟩,⟨20571430,2571428,0⟩]) Kq

theorem coverSlope7_15_3_14_180_7:priceSlope7_15_3_14_180_7.cover7 (dues7 7) 4 10000000 14 109999993=true:=
 by decide+kernel

theorem billSlope7_15_3_14_180_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*839405+180*132162*15≤100*(∑i,(14-μ i))+180*n+180*15*(1091-h):=
 billSlope7 (b:=15) (γ:=180) (G:=839405) paidSlope7_15_3_14_180_7 coverSlope7_15_3_14_180_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_14_185_4:Rate:=
 ⟨6946420,3053579,0,16946419,
  fun i=>([0,2160010000000,4320019665680,6796937578260,9074522145618,11394518312877,13714514643868,15992099604243,18309691482364,20485804865280,22789037862828][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6796937578260,9074522145618,11394518312877,13714514643868,15992099604243,18309691482364,20511452222128,22789037862828][i]?).getD 0,22789037862828⟩

theorem paidSlope7_15_3_14_185_4:Paid7 priceSlope7_15_3_14_185_4 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨17964283,1017859,5928560⟩,⟨20000000,2315473,738106⟩,⟨27824340,1303154,3036957⟩,⟨33714252,1017859,3892840⟩,⟨33665307,1278442,326667⟩,⟨39022603,1062160,1014012⟩,⟨41962182,996848,0⟩,⟨57021380,610715,2671408⟩]) Kq

theorem coverSlope7_15_3_14_185_4:priceSlope7_15_3_14_185_4.cover7 (dues7 4) 10 10000000 14 127785670=true:=
 by decide+kernel

theorem billSlope7_15_3_14_185_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*839799+185*132162*15≤100*(∑i,(14-μ i))+185*n+185*15*(1091-h):=
 billSlope7 (b:=15) (γ:=185) (G:=839799) paidSlope7_15_3_14_185_4 coverSlope7_15_3_14_185_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_14_185_5:Rate:=
 ⟨7157013,457315,1192835,18349848,
  fun i=>([0,2363612048630,4781449475712,7250477148810,9614089523384,12137342276460,14485455183072,16987646926996,19412799265011][i]?).getD 0,
  fun _ i=>([0,2363612048630,4781449475712,7250477148810,9614089523384,12137342276460,14500954325090,16987646926996,19412799265011][i]?).getD 0,19412800110588⟩

theorem paidSlope7_15_3_14_185_5:Paid7 priceSlope7_15_3_14_185_5 8 178305 132162:=
 checked7 (rows:=[⟨4412424,0,5587574⟩,⟨9999998,0,10000000⟩,⟨20673957,1192835,4097382⟩,⟨20849844,2500000,849848⟩,⟨26652210,1697638,3071100⟩,⟨30027018,1668168,0⟩,⟨48541675,550050,5599596⟩,⟨40000004,1192835,457315⟩]) Kq

theorem coverSlope7_15_3_14_185_5:priceSlope7_15_3_14_185_5.cover7 (dues7 5) 8 10000000 14 124592209=true:=
 by decide+kernel

theorem billSlope7_15_3_14_185_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*839799+185*132162*15≤100*(∑i,(14-μ i))+185*n+185*15*(1091-h):=
 billSlope7 (b:=15) (γ:=185) (G:=839799) paidSlope7_15_3_14_185_5 coverSlope7_15_3_14_185_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_14_185_6:Rate:=
 ⟨8500000,1499999,0,18499999,
  fun i=>([0,2160009783999,4529932735676,7105229993460,9598867508775,12224984218546,14603986662168][i]?).getD 0,
  fun _ i=>([0,2160009783999,4529932735676,7105229993460,9598867508775,12224984218546,14603986662168][i]?).getD 0,14669981207028⟩

theorem paidSlope7_15_3_14_185_6:Paid7 priceSlope7_15_3_14_185_6 6 178305 132162:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨10000000,1499999,7000000⟩,⟨19000003,499999,8000000⟩,⟨27000005,499999,7999999⟩,⟨26766113,1733893,2894954⟩,⟨30272727,1681818,0⟩]) Kq

theorem coverSlope7_15_3_14_185_6:priceSlope7_15_3_14_185_6.cover7 (dues7 6) 6 10000000 14 122499992=true:=
 by decide+kernel

theorem billSlope7_15_3_14_185_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*839799+185*132162*15≤100*(∑i,(14-μ i))+185*n+185*15*(1091-h):=
 billSlope7 (b:=15) (γ:=185) (G:=839799) paidSlope7_15_3_14_185_6 coverSlope7_15_3_14_185_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_14_185_7:Rate:=
 ⟨8500000,1499999,0,18499999,
  fun i=>([0,2160010000000,4529932735676,7105229993460,9733896045272][i]?).getD 0,
  fun _ i=>([0,2160010000000,4529932735676,7105229993460,9733896045272][i]?).getD 0,9779987471352⟩

theorem paidSlope7_15_3_14_185_7:Paid7 priceSlope7_15_3_14_185_7 4 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,1499999,7000000⟩,⟨19000003,499999,8000000⟩,⟨21142856,2642857,0⟩]) Kq

theorem coverSlope7_15_3_14_185_7:priceSlope7_15_3_14_185_7.cover7 (dues7 7) 4 10000000 14 112499993=true:=
 by decide+kernel

theorem billSlope7_15_3_14_185_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*839799+185*132162*15≤100*(∑i,(14-μ i))+185*n+185*15*(1091-h):=
 billSlope7 (b:=15) (γ:=185) (G:=839799) paidSlope7_15_3_14_185_7 coverSlope7_15_3_14_185_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_166_4:Rate:=
 ⟨6599999,3400000,0,16599999,
  fun i=>([0,2160010000000,4211344321855,6728193504294,8991156997567,11201668856967,13539765633789,15734666899932,18013241044992,20227794951264,22505916360464,24741434352139][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6728193504294,8991156997567,11201668856967,13539765633789,15734666899932,18013241044992,20267959138083,22530922631356,24741434549286][i]?).getD 0,24741434549286⟩

theorem paidSlope7_15_4_12_166_4:Paid7 priceSlope7_15_4_12_166_4 11 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,3400000,3199999⟩,⟨17733333,1133333,5466666⟩,⟨19999997,2200000,1199999⟩,⟨28666667,1133333,3199999⟩,⟨31571329,1162867,3022793⟩,⟨32984610,1276923,0⟩,⟨46879993,680000,3200000⟩,⟨41717661,976470,0⟩,⟨46210526,873684,0⟩,⟨50841950,782650,164339⟩]) Kq

theorem coverSlope7_15_4_12_166_4:priceSlope7_15_4_12_166_4.cover7 (dues7 4) 11 10000000 12 106399988=true:=
 by decide+kernel

theorem billSlope7_15_4_12_166_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*310496+166*132162*15≤100*(∑i,(12-μ i))+166*n+166*15*(1091-h):=
 billSlope7 (b:=15) (γ:=166) (G:=310496) paidSlope7_15_4_12_166_4 coverSlope7_15_4_12_166_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_166_5:Rate:=
 ⟨5504927,2087284,1167619,16599999,
  fun i=>([0,2144339559452,4200984741195,6707632661635,8954907245841,11262818976813,13513212736534,15715645993436,18026956701125,20220845513824][i]?).getD 0,
  fun _ i=>([0,2144339559452,4288679118904,6707632661635,8954907245841,11262818976813,13513212736534,15715645993436,18026956701125,20220845513824][i]?).getD 0,20220845768963⟩

theorem paidSlope7_15_4_12_166_5:Paid7 priceSlope7_15_4_12_166_5 9 178305 132162:=
 checked7 (rows:=[⟨0,0,9927452⟩,⟨9927449,3254904,3417643⟩,⟨17519660,1167619,5504927⟩,⟨19854898,2224182,1030721⟩,⟨24872868,1654575,1708821⟩,⟨29782350,1334509,1920394⟩,⟨32912051,1276923,0⟩,⟨39331331,992745,1708821⟩,⟨41691151,976470,0⟩]) Kq

theorem coverSlope7_15_4_12_166_5:priceSlope7_15_4_12_166_5.cover7 (dues7 5) 9 10000000 12 97349946=true:=
 by decide+kernel

theorem billSlope7_15_4_12_166_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*310496+166*132162*15≤100*(∑i,(12-μ i))+166*n+166*15*(1091-h):=
 billSlope7 (b:=15) (γ:=166) (G:=310496) paidSlope7_15_4_12_166_5 coverSlope7_15_4_12_166_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_166_6:Rate:=
 ⟨7335710,1928579,0,16599999,
  fun i=>([0,2133927173245,4106293240486,6581667690195,8715594454116,10969445266517,13163334486958,15357223392391][i]?).getD 0,
  fun _ i=>([0,2133927173245,4267854346490,6581667690195,8715594863440,10969445266517,13163335380390,15357223392391][i]?).getD 0,15357224448228⟩

theorem paidSlope7_15_4_12_166_6:Paid7 priceSlope7_15_4_12_166_6 7 178305 132162:=
 checked7 (rows:=[⟨2878692,0,6385597⟩,⟨9264290,1928579,5407130⟩,⟨19542738,642859,4392975⟩,⟨18916074,2316072,387492⟩,⟨27431770,1099544,4037077⟩,⟨36035702,642859,5407130⟩,⟨39439508,768067,3495371⟩]) Kq

theorem coverSlope7_15_4_12_166_6:priceSlope7_15_4_12_166_6.cover7 (dues7 6) 7 10000000 12 92264284=true:=
 by decide+kernel

theorem billSlope7_15_4_12_166_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*310496+166*132162*15≤100*(∑i,(12-μ i))+166*n+166*15*(1091-h):=
 billSlope7 (b:=15) (γ:=166) (G:=310496) paidSlope7_15_4_12_166_6 coverSlope7_15_4_12_166_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_166_7:Rate:=
 ⟨8300000,0,0,16600000,
  fun i=>([0,1792808300000,3968603500000,6549098393460,8634575061920,10878976000000][i]?).getD 0,
  fun _ i=>([0,1792808300000,3968603500000,6549098393460,8634575061920,10878976000000][i]?).getD 0,10969446000000⟩

theorem paidSlope7_15_4_12_166_7:Paid7 priceSlope7_15_4_12_166_7 5 178305 132162:=
 checked7 (rows:=[⟨0,0,8300000⟩,⟨8300000,0,8300000⟩,⟨14940003,3319999,0⟩,⟨18675006,2074999,2075000⟩,⟨41500000,0,0⟩]) Kq

theorem coverSlope7_15_4_12_166_7:priceSlope7_15_4_12_166_7.cover7 (dues7 7) 5 10000000 12 83000000=true:=
 by decide+kernel

theorem billSlope7_15_4_12_166_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*310496+166*132162*15≤100*(∑i,(12-μ i))+166*n+166*15*(1091-h):=
 billSlope7 (b:=15) (γ:=166) (G:=310496) paidSlope7_15_4_12_166_7 coverSlope7_15_4_12_166_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_168_4:Rate:=
 ⟨6799999,3200000,0,16799998,
  fun i=>([0,2160010000000,4244879921855,6767881748877,9039286466181,11286616178511,13647109581619,15892657579452,18165844068999,20376752295984,22713403962630,24933725546537][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6767881748877,9039286466181,11286616178511,13647109581619,15892657579452,18165844068999,20414991330496,22713403962630,24933725817876][i]?).getD 0,24933725817876⟩

theorem paidSlope7_15_4_12_168_4:Paid7 priceSlope7_15_4_12_168_4 11 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,3200000,3599999⟩,⟨17866668,1066666,5733333⟩,⟨20000001,2266666,933333⟩,⟨29333338,1066666,3599999⟩,⟨31446895,1215310,2708139⟩,⟨33261546,1292307,0⟩,⟨43595947,833502,2632487⟩,⟨41858826,988235,0⟩,⟨46545314,883507,13354⟩,⟨52444466,755555,933333⟩]) Kq

theorem coverSlope7_15_4_12_168_4:priceSlope7_15_4_12_168_4.cover7 (dues7 4) 11 10000000 12 107199988=true:=
 by decide+kernel

theorem billSlope7_15_4_12_168_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*313112+168*132162*15≤100*(∑i,(12-μ i))+168*n+168*15*(1091-h):=
 billSlope7 (b:=15) (γ:=168) (G:=313112) paidSlope7_15_4_12_168_4 coverSlope7_15_4_12_168_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_168_5:Rate:=
 ⟨5669935,2069935,1130064,16799999,
  fun i=>([0,2160010000000,4244879659711,6771220697135,9039285679749,11382752221648,13653969048004,15892656530876,18204868335487,20413930344496][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6771220697135,9039285679749,11382752221648,13653969048004,15892656530876,18204868335487,20425189745139][i]?).getD 0,20425189803325⟩

theorem paidSlope7_15_4_12_168_5:Paid7 priceSlope7_15_4_12_168_5 9 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3200000,3599999⟩,⟨17739868,1130064,5669935⟩,⟨19999998,2266666,933333⟩,⟨25133332,1666666,1800000⟩,⟨30000006,1359999,1840000⟩,⟨33261542,1292307,0⟩,⟨39730052,1000000,1799999⟩,⟨42000649,988235,0⟩]) Kq

theorem coverSlope7_15_4_12_168_5:priceSlope7_15_4_12_168_5.cover7 (dues7 5) 9 10000000 12 98330046=true:=
 by decide+kernel

theorem billSlope7_15_4_12_168_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*313112+168*132162*15≤100*(∑i,(12-μ i))+168*n+168*15*(1091-h):=
 billSlope7 (b:=15) (γ:=168) (G:=313112) paidSlope7_15_4_12_168_5 coverSlope7_15_4_12_168_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_168_6:Rate:=
 ⟨7424092,1951815,0,16799999,
  fun i=>([0,2159637150532,4155766663088,6660964357035,8820601596769,11101607290732,13321928759840,15542250209344][i]?).getD 0,
  fun _ i=>([0,2159637150532,4319274301064,6660964357035,8820601596769,11101607290732,13321928759840,15542250209344][i]?).getD 0,15542250274866⟩

theorem paidSlope7_15_4_12_168_6:Paid7 priceSlope7_15_4_12_168_6 7 178305 132162:=
 checked7 (rows:=[⟨2913375,0,6462532⟩,⟨9375908,1951815,5472276⟩,⟨19778188,650605,4445903⟩,⟨19143981,2343976,392161⟩,⟨27762279,1112791,4085716⟩,⟨36469856,650605,5472276⟩,⟨39914679,777321,3537484⟩]) Kq

theorem coverSlope7_15_4_12_168_6:priceSlope7_15_4_12_168_6.cover7 (dues7 6) 7 10000000 12 93375902=true:=
 by decide+kernel

theorem billSlope7_15_4_12_168_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*313112+168*132162*15≤100*(∑i,(12-μ i))+168*n+168*15*(1091-h):=
 billSlope7 (b:=15) (γ:=168) (G:=313112) paidSlope7_15_4_12_168_6 coverSlope7_15_4_12_168_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_168_7:Rate:=
 ⟨8400000,0,0,16800000,
  fun i=>([0,1814408400000,4016418000000,6628003193460,8738606086920,11010048000000][i]?).getD 0,
  fun _ i=>([0,1814408400000,4016418000000,6628003193460,8738606086920,11010048000000][i]?).getD 0,11101608000000⟩

theorem paidSlope7_15_4_12_168_7:Paid7 priceSlope7_15_4_12_168_7 5 178305 132162:=
 checked7 (rows:=[⟨0,0,8400000⟩,⟨8400000,0,8400000⟩,⟨15120003,3359999,0⟩,⟨18900006,2099999,2100000⟩,⟨42000000,0,0⟩]) Kq

theorem coverSlope7_15_4_12_168_7:priceSlope7_15_4_12_168_7.cover7 (dues7 7) 5 10000000 12 84000000=true:=
 by decide+kernel

theorem billSlope7_15_4_12_168_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*313112+168*132162*15≤100*(∑i,(12-μ i))+168*n+168*15*(1091-h):=
 billSlope7 (b:=15) (γ:=168) (G:=313112) paidSlope7_15_4_12_168_7 coverSlope7_15_4_12_168_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_170_4:Rate:=
 ⟨6871177,3128822,0,16999999,
  fun i=>([0,2160010000000,4256814952682,6782006357340,9053645817506,11316848036210,13689006356120,15949338561648,18223847934478,20424400605552,22759099954281,25005854230342][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6782006357340,9053645817506,11316848036210,13689006356120,15949338561648,18223847934478,20471012713460,22759099954281,25005854392330][i]?).getD 0,25005854392330⟩

theorem paidSlope7_15_4_12_170_4:Paid7 priceSlope7_15_4_12_170_4 11 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,3128822,3742354⟩,⟨17914121,1042940,5828236⟩,⟨19871177,2333333,666666⟩,⟨29570599,1042940,3742354⟩,⟨30623534,1311882,2128704⟩,⟨33151995,1307692,0⟩,⟨39433182,1012882,1806766⟩,⟨41613564,999999,0⟩,⟨47376753,855850,738849⟩,⟨51706969,777777,666666⟩]) Kq

theorem coverSlope7_15_4_12_170_4:priceSlope7_15_4_12_170_4.cover7 (dues7 4) 11 10000000 12 107484700=true:=
 by decide+kernel

theorem billSlope7_15_4_12_170_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*313991+170*132162*15≤100*(∑i,(12-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=313991) paidSlope7_15_4_12_170_4 coverSlope7_15_4_12_170_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_170_5:Rate:=
 ⟨5987073,1987073,1012926,16999999,
  fun i=>([0,2160010000000,4278415259711,6808249715881,9087414945442,11478381267791,13760723208004,16050647256176,18322219373759,20529097511280][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6808249715881,9087414945442,11478381267791,13760723208004,16050647256176,18322219373759,20568972923885][i]?).getD 0,20568973241597⟩

theorem paidSlope7_15_4_12_170_5:Paid7 priceSlope7_15_4_12_170_5 9 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3000000,3999999⟩,⟨17974144,1012926,5987073⟩,⟨19999996,2333333,666666⟩,⟨25333333,1666666,1999999⟩,⟨30000006,1399999,1600000⟩,⟨33538457,1307692,0⟩,⟨40012915,1000000,1999999⟩,⟨42012951,999999,0⟩]) Kq

theorem coverSlope7_15_4_12_170_5:priceSlope7_15_4_12_170_5.cover7 (dues7 5) 9 10000000 12 99012908=true:=
 by decide+kernel

theorem billSlope7_15_4_12_170_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*313991+170*132162*15≤100*(∑i,(12-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=313991) paidSlope7_15_4_12_170_5 coverSlope7_15_4_12_170_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_170_6:Rate:=
 ⟨7512474,1975051,0,16999999,
  fun i=>([0,2185347127819,4205240085690,6740261849910,8925608752502,11233769290604,13480523262166,15727277026297][i]?).getD 0,
  fun _ i=>([0,2185347127819,4370694255638,6740261849910,8925608977729,11233769290604,13480523699820,15727277026297][i]?).getD 0,15727277567658⟩

theorem paidSlope7_15_4_12_170_6:Paid7 priceSlope7_15_4_12_170_6 7 178305 132162:=
 checked7 (rows:=[⟨2948058,0,6539467⟩,⟨9487526,1975051,5537422⟩,⟨20013645,658350,4498830⟩,⟨19371882,2371881,396830⟩,⟨28092777,1126039,4134356⟩,⟨36904026,658350,5537422⟩,⟨40389850,786575,3579597⟩]) Kq

theorem coverSlope7_15_4_12_170_6:priceSlope7_15_4_12_170_6.cover7 (dues7 6) 7 10000000 12 94487520=true:=
 by decide+kernel

theorem billSlope7_15_4_12_170_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*313991+170*132162*15≤100*(∑i,(12-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=313991) paidSlope7_15_4_12_170_6 coverSlope7_15_4_12_170_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_170_7:Rate:=
 ⟨8500000,0,0,17000000,
  fun i=>([0,1836008500000,4064232500000,6706907993460,8842637171143,11141120000000][i]?).getD 0,
  fun _ i=>([0,1836008500000,4064232500000,6706907993460,8842637171143,11141120000000][i]?).getD 0,11233770000000⟩

theorem paidSlope7_15_4_12_170_7:Paid7 priceSlope7_15_4_12_170_7 5 178305 132162:=
 checked7 (rows:=[⟨0,0,8500000⟩,⟨8500000,0,8500000⟩,⟨15300003,3399999,0⟩,⟨19125001,2125000,2124999⟩,⟨42500000,0,0⟩]) Kq

theorem coverSlope7_15_4_12_170_7:priceSlope7_15_4_12_170_7.cover7 (dues7 7) 5 10000000 12 85000000=true:=
 by decide+kernel

theorem billSlope7_15_4_12_170_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*313991+170*132162*15≤100*(∑i,(12-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=313991) paidSlope7_15_4_12_170_7 coverSlope7_15_4_12_170_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_14_168_4:Rate:=
 ⟨6800000,3199999,0,16800000,
  fun i=>([0,2160010000000,4320019665680,6767881748877,9049144813568,11286616440655,13647110105907,15884581375851,18165844855431,20376753082416,22713405011206,24933726595113][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6767881748877,9049144813568,11286616440655,13647110105907,15884581375851,18165844855431,20414991854784,22713405011206,24933726604308][i]?).getD 0,24933726611206⟩

theorem paidSlope7_15_4_14_168_4:Paid7 priceSlope7_15_4_14_168_4 11 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨17866668,1066666,5733333⟩,⟨19999997,2400000,0⟩,⟨29333339,1066666,3599999⟩,⟨31446897,1215310,2708139⟩,⟨33361628,1279797,162631⟩,⟨43595950,833502,2632487⟩,⟨41858829,988235,0⟩,⟨46545318,883507,13354⟩,⟨52444470,755555,933333⟩]) Kq

theorem coverSlope7_15_4_14_168_4:priceSlope7_15_4_14_168_4.cover7 (dues7 4) 11 10000000 14 127199990=true:=
 by decide+kernel

theorem billSlope7_15_4_14_168_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*837399+168*132162*15≤100*(∑i,(14-μ i))+168*n+168*15*(1091-h):=
 billSlope7 (b:=15) (γ:=168) (G:=837399) paidSlope7_15_4_14_168_4 coverSlope7_15_4_14_168_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_14_168_5:Rate:=
 ⟨5669935,2069935,1130064,16799999,
  fun i=>([0,2160010000000,4320019141392,6771220697135,9039285679749,11382752221648,13653969048004,15892656530876,18204868335487,20413930344496][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6771220697135,9039285679749,11382752221648,13653969048004,15892656530876,18204868335487,20425189745139][i]?).getD 0,20425189803325⟩

theorem paidSlope7_15_4_14_168_5:Paid7 priceSlope7_15_4_14_168_5 9 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2751881,4496236⟩,⟨17739868,1130064,5669935⟩,⟨19999998,2266666,933333⟩,⟨25133332,1666666,1800000⟩,⟨30000006,1359999,1840000⟩,⟨33261542,1292307,0⟩,⟨39730052,1000000,1799999⟩,⟨42000649,988235,0⟩]) Kq

theorem coverSlope7_15_4_14_168_5:priceSlope7_15_4_14_168_5.cover7 (dues7 5) 9 10000000 14 118330042=true:=
 by decide+kernel

theorem billSlope7_15_4_14_168_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*837399+168*132162*15≤100*(∑i,(14-μ i))+168*n+168*15*(1091-h):=
 billSlope7 (b:=15) (γ:=168) (G:=837399) paidSlope7_15_4_14_168_5 coverSlope7_15_4_14_168_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_14_168_6:Rate:=
 ⟨6800000,3199999,0,16799999,
  fun i=>([0,2220321361293,4244880135676,6767881748877,9039286728325,11419740960997,13640062437720,15860383871676][i]?).getD 0,
  fun _ i=>([0,2220321361293,4440642722586,6767881748877,9039286728325,11419740960997,13640062437720,15860383871676][i]?).getD 0,15860383905558⟩

theorem paidSlope7_15_4_14_168_6:Paid7 priceSlope7_15_4_14_168_6 7 178305 132162:=
 checked7 (rows:=[⟨1307058,0,8692941⟩,⟨10000000,3199999,3600000⟩,⟨17866668,1066666,5733333⟩,⟨20000002,2266666,933333⟩,⟨25048710,1751289,1038397⟩,⟨32933340,1066666,3600000⟩,⟨33886976,1232064,639676⟩]) Kq

theorem coverSlope7_15_4_14_168_6:priceSlope7_15_4_14_168_6.cover7 (dues7 6) 7 10000000 14 113999992=true:=
 by decide+kernel

theorem billSlope7_15_4_14_168_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*837399+168*132162*15≤100*(∑i,(14-μ i))+168*n+168*15*(1091-h):=
 billSlope7 (b:=15) (γ:=168) (G:=837399) paidSlope7_15_4_14_168_6 coverSlope7_15_4_14_168_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_14_168_7:Rate:=
 ⟨5733333,2133333,1066666,16799999,
  fun i=>([0,2160010000000,4244879659711,6843393035423,9039285679749,11286615129935][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6843393035423,9039285679749,11286615129935][i]?).getD 0,11286615129935⟩

theorem paidSlope7_15_4_14_168_7:Paid7 priceSlope7_15_4_14_168_7 5 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3200000,3599999⟩,⟨14999996,2500000,4299999⟩,⟨19999998,2266666,933333⟩,⟨29333334,1066666,3599999⟩]) Kq

theorem coverSlope7_15_4_14_168_7:priceSlope7_15_4_14_168_7.cover7 (dues7 7) 5 10000000 14 103999981=true:=
 by decide+kernel

theorem billSlope7_15_4_14_168_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*837399+168*132162*15≤100*(∑i,(14-μ i))+168*n+168*15*(1091-h):=
 billSlope7 (b:=15) (γ:=168) (G:=837399) paidSlope7_15_4_14_168_7 coverSlope7_15_4_14_168_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_14_170_4:Rate:=
 ⟨6871177,3128822,0,16999999,
  fun i=>([0,2160010000000,4320019665680,6782006357340,9060687429512,11316848036210,13689006356120,15945166396287,18223847934478,20424400605552,22759099954281,25005854230342][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6782006357340,9060687429512,11316848036210,13689006356120,15945166396287,18223847934478,20471012713460,22759099954281,25005854392330][i]?).getD 0,25005854392330⟩

theorem paidSlope7_15_4_14_170_4:Paid7 priceSlope7_15_4_14_170_4 11 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨17914121,1042940,5828236⟩,⟨19871177,2428571,0⟩,⟨29570599,1042940,3742354⟩,⟨30623534,1311882,2128704⟩,⟨33203690,1301230,84007⟩,⟨39433182,1012882,1806766⟩,⟨41613564,999999,0⟩,⟨47376753,855850,738849⟩,⟨51706969,777777,666666⟩]) Kq

theorem coverSlope7_15_4_14_170_4:priceSlope7_15_4_14_170_4.cover7 (dues7 4) 11 10000000 14 127484698=true:=
 by decide+kernel

theorem billSlope7_15_4_14_170_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*838279+170*132162*15≤100*(∑i,(14-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=838279) paidSlope7_15_4_14_170_4 coverSlope7_15_4_14_170_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_14_170_5:Rate:=
 ⟨5987073,1987073,1012926,16999999,
  fun i=>([0,2160010000000,4320019141392,6808249715881,9087414945442,11478381221648,13760723286847,16050647256176,18322219373759,20529097511280][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6808249715881,9087414945442,11478381221648,13760723286847,16050647256176,18322219373759,20568973002728][i]?).getD 0,20568973241597⟩

theorem paidSlope7_15_4_14_170_5:Paid7 priceSlope7_15_4_14_170_5 9 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2751881,4496236⟩,⟨17974144,1012926,5987073⟩,⟨19999996,2333333,666666⟩,⟨25333332,1666666,2000000⟩,⟨29999992,1400000,1599999⟩,⟨33538457,1307692,0⟩,⟨40012915,1000000,1999999⟩,⟨42012951,999999,0⟩]) Kq

theorem coverSlope7_15_4_14_170_5:priceSlope7_15_4_14_170_5.cover7 (dues7 5) 9 10000000 14 119012904=true:=
 by decide+kernel

theorem billSlope7_15_4_14_170_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*838279+170*132162*15≤100*(∑i,(14-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=838279) paidSlope7_15_4_14_170_5 coverSlope7_15_4_14_170_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_14_170_6:Rate:=
 ⟨6999999,3000000,0,16999998,
  fun i=>([0,2246753778984,4278415521855,6807569475712,9087415731874,11495004725348,13741758473279,15988512185481][i]?).getD 0,
  fun _ i=>([0,2246753778984,4493507557968,6807569475712,9087415731874,11495004725348,13741758504332,15988512283316][i]?).getD 0,15988512283316⟩

theorem paidSlope7_15_4_14_170_6:Paid7 priceSlope7_15_4_14_170_6 7 178305 132162:=
 checked7 (rows:=[⟨1879895,0,8120104⟩,⟨9999999,3000000,3999999⟩,⟨17999998,1000000,6000000⟩,⟨19999999,2333333,666666⟩,⟨25295301,1704697,1657724⟩,⟨33999995,1000000,3999999⟩,⟨35440188,1159988,1200057⟩]) Kq

theorem coverSlope7_15_4_14_170_6:priceSlope7_15_4_14_170_6.cover7 (dues7 6) 7 10000000 14 114999987=true:=
 by decide+kernel

theorem billSlope7_15_4_14_170_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*838279+170*132162*15≤100*(∑i,(14-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=838279) paidSlope7_15_4_14_170_6 coverSlope7_15_4_14_170_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_14_170_7:Rate:=
 ⟨6000000,2000000,999999,16999997,
  fun i=>([0,2160010000000,4278415259711,6878054690881,9087414945442,11371562164992][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6878054690881,9087414945442,11371562164992][i]?).getD 0,11371562164992⟩

theorem paidSlope7_15_4_14_170_7:Paid7 priceSlope7_15_4_14_170_7 5 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3000000,3999999⟩,⟨15324144,2337926,4662073⟩,⟨19999996,2333333,666666⟩,⟨29999993,1000000,4000000⟩]) Kq

theorem coverSlope7_15_4_14_170_7:priceSlope7_15_4_14_170_7.cover7 (dues7 7) 5 10000000 14 104999981=true:=
 by decide+kernel

theorem billSlope7_15_4_14_170_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*838279+170*132162*15≤100*(∑i,(14-μ i))+170*n+170*15*(1091-h):=
 billSlope7 (b:=15) (γ:=170) (G:=838279) paidSlope7_15_4_14_170_7 coverSlope7_15_4_14_170_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_14_178_4:Rate:=
 ⟨7429792,2570207,0,17500000,
  fun i=>([0,2175241173012,4350482352509,6892857871797,9189334869760,11594535649106,13990801001664,16333997419509,18646832260813,20959666924435,23272501838144,25585336630028][i]?).getD 0,
  fun _ i=>([0,2175241173012,4350482352509,6892857871797,9189334869760,11594535649106,13990801001664,16333997419509,18646832260813,20959666924435,23272501838144,25585336650770][i]?).getD 0,25585337419509⟩

theorem paidSlope7_15_4_14_178_4:Paid7 priceSlope7_15_4_14_178_4 11 178305 132162:=
 checked7 (rows:=[⟨330091,0,9669908⟩,⟨9999999,2570207,4859585⟩,⟨18286530,856735,6573057⟩,⟨19929790,2500000,0⟩,⟨29666595,1109028,4102706⟩,⟨29859581,1500000,1000000⟩,⟨34719184,1258775,1135913⟩,⟨42539420,940474,2476205⟩,⟨43079176,1007368,374739⟩,⟨58737198,603902,3202472⟩,⟨51385847,833333,0⟩]) Kq

theorem coverSlope7_15_4_14_178_4:priceSlope7_15_4_14_178_4.cover7 (dues7 4) 11 10000000 14 129719158=true:=
 by decide+kernel

theorem billSlope7_15_4_14_178_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*839162+178*132162*15≤100*(∑i,(14-μ i))+178*n+178*15*(1091-h):=
 billSlope7 (b:=15) (γ:=178) (G:=839162) paidSlope7_15_4_14_178_4 coverSlope7_15_4_14_178_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_14_178_5:Rate:=
 ⟨6672336,1103550,1112056,17784392,
  fun i=>([0,2160010000000,4409940709165,7074405826422,9343719564264,11853434858776,14196064875416,16604111819828,18954532330430,21304953310371][i]?).getD 0,
  fun _ i=>([0,2160010000000,4409940709165,7074405826422,9343719564264,11853434858776,14196064875416,16604111819828,18954532330430,21304953310371][i]?).getD 0,21304953450836⟩

theorem paidSlope7_15_4_14_178_5:Paid7 priceSlope7_15_4_14_178_5 9 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2215607,5568785⟩,⟨18896446,551775,7792898⟩,⟨20284388,2500000,284392⟩,⟨26117726,1666666,2784392⟩,⟨29700584,1616762,0⟩,⟨35444437,1265543,1332328⟩,⟨39999992,1112056,1103550⟩,⟨52309177,738535,2614643⟩]) Kq

theorem coverSlope7_15_4_14_178_5:priceSlope7_15_4_14_178_5.cover7 (dues7 5) 9 10000000 14 122249606=true:=
 by decide+kernel

theorem billSlope7_15_4_14_178_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*839162+178*132162*15≤100*(∑i,(14-μ i))+178*n+178*15*(1091-h):=
 billSlope7 (b:=15) (γ:=178) (G:=839162) paidSlope7_15_4_14_178_5 coverSlope7_15_4_14_178_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_14_178_6:Rate:=
 ⟨7799999,2200000,0,17799999,
  fun i=>([0,2337795625275,4412557921855,6966321504294,9351182497567,11796061777774,14148545216427,16501028448363][i]?).getD 0,
  fun _ i=>([0,2337795625275,4675591250550,7013386875825,9351182501100,11796061777774,14148545216427,16501028448363][i]?).getD 0,16501028713450⟩

theorem paidSlope7_15_4_14_178_6:Paid7 priceSlope7_15_4_14_178_6 7 178305 132162:=
 checked7 (rows:=[⟨3852932,0,6147067⟩,⟨9999999,2200000,5599999⟩,⟨18533333,733333,7066666⟩,⟨20299997,2500000,299999⟩,⟨28965863,1262019,4013942⟩,⟨38266667,733333,5599999⟩,⟨41653067,871683,3441583⟩]) Kq

theorem coverSlope7_15_4_14_178_6:priceSlope7_15_4_14_178_6.cover7 (dues7 6) 7 10000000 14 118999987=true:=
 by decide+kernel

theorem billSlope7_15_4_14_178_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*839162+178*132162*15≤100*(∑i,(14-μ i))+178*n+178*15*(1091-h):=
 billSlope7 (b:=15) (γ:=178) (G:=839162) paidSlope7_15_4_14_178_6 coverSlope7_15_4_14_178_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_14_178_7:Rate:=
 ⟨7066666,1466666,733333,17799997,
  fun i=>([0,2160010000000,4412557611388,7057449528066,9305729214056,11762415928203][i]?).getD 0,
  fun _ i=>([0,2160010000000,4412557611388,7057449528066,9305729214056,11762415928203][i]?).getD 0,11762416017570⟩

theorem paidSlope7_15_4_14_178_7:Paid7 priceSlope7_15_4_14_178_7 5 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2199999,5600000⟩,⟨15459747,2340250,5319498⟩,⟨21200000,2199999,1200000⟩,⟨33773347,733333,4493315⟩]) Kq

theorem coverSlope7_15_4_14_178_7:priceSlope7_15_4_14_178_7.cover7 (dues7 7) 5 10000000 14 108999981=true:=
 by decide+kernel

theorem billSlope7_15_4_14_178_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*839162+178*132162*15≤100*(∑i,(14-μ i))+178*n+178*15*(1091-h):=
 billSlope7 (b:=15) (γ:=178) (G:=839162) paidSlope7_15_4_14_178_7 coverSlope7_15_4_14_178_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_5_12_162_4:Rate:=
 ⟨6368587,3462825,0,16199999,
  fun i=>([0,2123594823412,4120200920390,6590923165068,8810665504778,10961793362074,13250460620565,15374492165236,17621330780498,19797298128720,22001552486316,24204485705712][i]?).getD 0,
  fun _ i=>([0,2123594823412,4247189646824,6590923165068,8810665504778,10961793362074,13250460620565,15401588669846,17621331009556,19841383785633,22061126125343,24212254174624][i]?).getD 0,24212254174624⟩

theorem paidSlope7_15_5_12_162_4:Paid7 priceSlope7_15_5_12_162_4 11 178305 132162:=
 checked7 (rows:=[⟨0,0,9831412⟩,⟨9831412,3462825,2905762⟩,⟨17354274,1154275,5214312⟩,⟨19662827,2122862,1339962⟩,⟨27782898,1154275,2905762⟩,⟨30387861,1184355,2725281⟩,⟨32262196,1246153,0⟩,⟨45272674,692565,2905762⟩,⟨40929534,952941,0⟩,⟨45241794,852631,0⟩,⟨49551408,771428,0⟩]) Kq

theorem coverSlope7_15_5_12_162_4:priceSlope7_15_5_12_162_4.cover7 (dues7 4) 11 10000000 12 104125644=true:=
 by decide+kernel

theorem billSlope7_15_5_12_162_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*297109+162*132162*15≤100*(∑i,(12-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=297109) paidSlope7_15_5_12_162_4 coverSlope7_15_5_12_162_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_5_12_162_5:Rate:=
 ⟨5039867,2340363,1259966,16200000,
  fun i=>([0,2138445540165,4371215472987,6632348873898,8845014906465,11062420027952,13286916104403,15396132414580,17760715289600,19931846944592,22131930992902][i]?).getD 0,
  fun _ i=>([0,2138445540165,4371215472987,6632348873898,8845014906465,11062420027952,13286916104403,15477363780363,17760715289600,19931846944592,22131931010868][i]?).getD 0,22131931010868⟩

theorem paidSlope7_15_5_12_162_5:Paid7 priceSlope7_15_5_12_162_5 10 178305 132162:=
 checked7 (rows:=[⟨0,0,9900165⟩,⟨9900162,2161868,5576427⟩,⟨17459962,1170181,5219438⟩,⟨19800326,2099944,1500385⟩,⟨24450130,1650027,1349752⟩,⟨29700495,1259966,2340363⟩,⟨32344747,1246153,0⟩,⟨37260275,1080000,0⟩,⟨41442797,952941,0⟩,⟨46559921,825013,524738⟩]) Kq

theorem coverSlope7_15_5_12_162_5:priceSlope7_15_5_12_162_5.cover7 (dues7 5) 10 10000000 12 95760432=true:=
 by decide+kernel

theorem billSlope7_15_5_12_162_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*297109+162*132162*15≤100*(∑i,(12-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=297109) paidSlope7_15_5_12_162_5 coverSlope7_15_5_12_162_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_5_12_162_6:Rate:=
 ⟨7215500,1768998,0,16199998,
  fun i=>([0,1940660768499,3999270795709,6300085076802,8428538991335,10705120591177,12846144667437,14987168837906,17128193811253][i]?).getD 0,
  fun _ i=>([0,1940660768499,3999270795709,6300085076802,8428538991335,10705120591177,12846144667437,14987168837906,17128193811253][i]?).getD 0,17128193811253⟩

theorem paidSlope7_15_5_12_162_6:Paid7 priceSlope7_15_5_12_162_6 8 178305 132162:=
 checked7 (rows:=[⟨0,0,8984499⟩,⟨8984499,1768998,5446501⟩,⟨16789664,589666,6625834⟩,⟨19877505,1768998,1908503⟩,⟨25895961,1181862,3669913⟩,⟨29407595,1197690,1798357⟩,⟨37367121,812617,3152414⟩,⟨50862321,353799,5446501⟩]) Kq

theorem coverSlope7_15_5_12_162_6:priceSlope7_15_5_12_162_6.cover7 (dues7 6) 8 10000000 12 89984488=true:=
 by decide+kernel

theorem billSlope7_15_5_12_162_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*297109+162*132162*15≤100*(∑i,(12-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=297109) paidSlope7_15_5_12_162_6 coverSlope7_15_5_12_162_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_5_12_162_7:Rate:=
 ⟨8100000,0,0,16200000,
  fun i=>([0,1749608100000,3872974500000,6391288800000,8119707300000,10656072000000,12788356572900][i]?).getD 0,
  fun _ i=>([0,1749608100000,3872974500000,6391288800000,8140896900000,10656072000000,12788356572900][i]?).getD 0,12846146400000⟩

theorem paidSlope7_15_5_12_162_7:Paid7 priceSlope7_15_5_12_162_7 6 178305 132162:=
 checked7 (rows:=[⟨0,0,8100000⟩,⟨8100000,0,8100000⟩,⟨14580000,3240000,0⟩,⟨24300000,0,8100000⟩,⟨22500000,1800000,0⟩,⟨26509095,1472727,0⟩]) Kq

theorem coverSlope7_15_5_12_162_7:priceSlope7_15_5_12_162_7.cover7 (dues7 7) 6 10000000 12 81000000=true:=
 by decide+kernel

theorem billSlope7_15_5_12_162_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*297109+162*132162*15≤100*(∑i,(12-μ i))+162*n+162*15*(1091-h):=
 billSlope7 (b:=15) (γ:=162) (G:=297109) paidSlope7_15_5_12_162_7 coverSlope7_15_5_12_162_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_5_12_164_4:Rate:=
 ⟨6447211,3505576,0,16399998,
  fun i=>([0,2149812160788,4171067367587,6672292478586,8919438685673,11097123790091,13414045970318,15564299832104,17838877385171,20041708578960,22273175366596,24503304990368][i]?).getD 0,
  fun _ i=>([0,2149812160788,4299624321576,6672292478586,8919438685673,11097123790091,13414045970318,15591731164259,17838877385171,20086338448904,22333484655991,24511169863757][i]?).getD 0,24511169863757⟩

theorem paidSlope7_15_5_12_164_4:Paid7 priceSlope7_15_5_12_164_4 11 178305 132162:=
 checked7 (rows:=[⟨0,0,9952788⟩,⟨9952787,3505576,2941635⟩,⟨17568525,1168525,5278686⟩,⟨19905577,2149070,1356505⟩,⟨28125899,1168525,2941635⟩,⟨30763028,1198976,2758926⟩,⟨32660483,1261538,0⟩,⟨45831599,701115,2941635⟩,⟨41434860,964705,0⟩,⟨45800344,863157,0⟩,⟨50163137,780952,0⟩]) Kq

theorem coverSlope7_15_5_12_164_4:priceSlope7_15_5_12_164_4.cover7 (dues7 4) 11 10000000 12 105411140=true:=
 by decide+kernel

theorem billSlope7_15_5_12_164_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*300274+164*132162*15≤100*(∑i,(12-μ i))+164*n+164*15*(1091-h):=
 billSlope7 (b:=15) (γ:=164) (G:=300274) paidSlope7_15_5_12_164_4 coverSlope7_15_5_12_164_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_5_12_164_5:Rate:=
 ⟨5159194,2359194,1240805,16399997,
  fun i=>([0,2160010000000,4424340847482,6700651049383,8943026945442,11191494267791,13440460728004,15576675126056,17959146652464,20151213992080,22383487597774][i]?).getD 0,
  fun _ i=>([0,2160010000000,4424340847482,6700651049383,8943026945442,11191494267791,13440460728004,15643677994825,17959146652464,20151213992080,22383487673446][i]?).getD 0,22383487673446⟩

theorem paidSlope7_15_5_12_164_5:Paid7 priceSlope7_15_5_12_164_5 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2129726,5740546⟩,⟨17640802,1179597,5281611⟩,⟨19999996,2133333,1466666⟩,⟨24733333,1666666,1399999⟩,⟨30000006,1279999,2320000⟩,⟨32707691,1261538,0⟩,⟨37640802,1093333,0⟩,⟨41852590,964705,0⟩,⟨47107472,833333,566666⟩]) Kq

theorem coverSlope7_15_5_12_164_5:priceSlope7_15_5_12_164_5.cover7 (dues7 5) 10 10000000 12 96840787=true:=
 by decide+kernel

theorem billSlope7_15_5_12_164_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*300274+164*132162*15≤100*(∑i,(12-μ i))+164*n+164*15*(1091-h):=
 billSlope7 (b:=15) (γ:=164) (G:=300274) paidSlope7_15_5_12_164_5 coverSlope7_15_5_12_164_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_5_12_164_6:Rate:=
 ⟨7304580,1790838,0,16399998,
  fun i=>([0,1964619599419,4048644505446,6377864003082,8532595037169,10837282640413,13004739266527,15172195675929,17339653112478][i]?).getD 0,
  fun _ i=>([0,1964619599419,4048644505446,6377864003082,8532595037169,10837282640413,13004739266527,15172195675929,17339653112478][i]?).getD 0,17339653112478⟩

theorem paidSlope7_15_5_12_164_6:Paid7 priceSlope7_15_5_12_164_6 8 178305 132162:=
 checked7 (rows:=[⟨0,0,9095419⟩,⟨9095418,1790838,5513742⟩,⟨16996944,596946,6707634⟩,⟨20122903,1790838,1932065⟩,⟨26215663,1196453,3715221⟩,⟨29770657,1212476,1820559⟩,⟨37828450,822649,3191333⟩,⟨51490248,358167,5513742⟩]) Kq

theorem coverSlope7_15_5_12_164_6:priceSlope7_15_5_12_164_6.cover7 (dues7 6) 8 10000000 12 91095408=true:=
 by decide+kernel

theorem billSlope7_15_5_12_164_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*300274+164*132162*15≤100*(∑i,(12-μ i))+164*n+164*15*(1091-h):=
 billSlope7 (b:=15) (γ:=164) (G:=300274) paidSlope7_15_5_12_164_6 coverSlope7_15_5_12_164_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_5_12_164_7:Rate:=
 ⟨8199999,0,0,16399999,
  fun i=>([0,1771207983999,3920788521855,6470192807028,8219949597567,10787627128880,12946235951436][i]?).getD 0,
  fun _ i=>([0,1771207983999,3920788521855,6470192807028,8241400791027,10787627128880,12946235951436][i]?).getD 0,13004740007028⟩

theorem paidSlope7_15_5_12_164_7:Paid7 priceSlope7_15_5_12_164_7 6 178305 132162:=
 checked7 (rows:=[⟨0,0,8199999⟩,⟨8199999,0,8199999⟩,⟨14760000,3279999,0⟩,⟨24599997,0,8199999⟩,⟨22777775,1822222,0⟩,⟨26836359,1490909,0⟩]) Kq

theorem coverSlope7_15_5_12_164_7:priceSlope7_15_5_12_164_7.cover7 (dues7 7) 6 10000000 12 81999990=true:=
 by decide+kernel

theorem billSlope7_15_5_12_164_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*300274+164*132162*15≤100*(∑i,(12-μ i))+164*n+164*15*(1091-h):=
 billSlope7 (b:=15) (γ:=164) (G:=300274) paidSlope7_15_5_12_164_7 coverSlope7_15_5_12_164_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_5_13_164_4:Rate:=
 ⟨6447211,3505576,0,16399998,
  fun i=>([0,2177684993081,4171067367587,6672292478586,8919438685673,11097123790091,13414045970318,15564299832104,17838877385171,20041708578960,22273175366596,24503304990368][i]?).getD 0,
  fun _ i=>([0,2177684993081,4355369986162,6672292478586,8919438685673,11097123790091,13414045970318,15591731164259,17838877385171,20086338448904,22333484655991,24511169863757][i]?).getD 0,24511169863757⟩

theorem paidSlope7_15_5_13_164_4:Paid7 priceSlope7_15_5_13_164_4 11 178305 132162:=
 checked7 (rows:=[⟨604058,0,9348729⟩,⟨9952787,3505576,2941635⟩,⟨17568525,1168525,5278686⟩,⟨19905577,2149070,1356505⟩,⟨28125899,1168525,2941635⟩,⟨30763028,1198976,2758926⟩,⟨32660483,1261538,0⟩,⟨45831599,701115,2941635⟩,⟨41434860,964705,0⟩,⟨45800344,863157,0⟩,⟨50163137,780952,0⟩]) Kq

theorem coverSlope7_15_5_13_164_4:priceSlope7_15_5_13_164_4.cover7 (dues7 4) 11 10000000 13 115363927=true:=
 by decide+kernel

theorem billSlope7_15_5_13_164_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*562418+164*132162*15≤100*(∑i,(13-μ i))+164*n+164*15*(1091-h):=
 billSlope7 (b:=15) (γ:=164) (G:=562418) paidSlope7_15_5_13_164_4 coverSlope7_15_5_13_164_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_5_13_164_5:Rate:=
 ⟨5159194,2359194,1240805,16399999,
  fun i=>([0,2160010000000,4320019141392,6690654465238,8943026945442,11191494267791,13440460806847,15576675126056,17959146652464,20151213992080,22383487597774][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6690654465238,8943026945442,11191494267791,13440460806847,15633681410680,17959146652464,20151213992080,22383487752289][i]?).getD 0,22383487752289⟩

theorem paidSlope7_15_5_13_164_5:Paid7 priceSlope7_15_5_13_164_5 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2751881,4496236⟩,⟨17518386,1240805,5159194⟩,⟨19999996,2133333,1466666⟩,⟨24733333,1666666,1399999⟩,⟨29999992,1280000,2319999⟩,⟨32707691,1261538,0⟩,⟨37640802,1093333,0⟩,⟨41852590,964705,0⟩,⟨47107472,833333,566666⟩]) Kq

theorem coverSlope7_15_5_13_164_5:priceSlope7_15_5_13_164_5.cover7 (dues7 5) 10 10000000 13 106840785=true:=
 by decide+kernel

theorem billSlope7_15_5_13_164_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*562418+164*132162*15≤100*(∑i,(13-μ i))+164*n+164*15*(1091-h):=
 billSlope7 (b:=15) (γ:=164) (G:=562418) paidSlope7_15_5_13_164_5 coverSlope7_15_5_13_164_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_5_13_164_6:Rate:=
 ⟨7304580,1790838,0,16399998,
  fun i=>([0,2125954645335,4048644505446,6377864003082,8605776354456,10837282640413,13004739266527,15172195675929,17339653112478][i]?).getD 0,
  fun _ i=>([0,2125954645335,4251909290670,6377864003082,8605776354456,10837282640413,13004739266527,15172195675929,17339653112478][i]?).getD 0,17339653112478⟩

theorem paidSlope7_15_5_13_164_6:Paid7 priceSlope7_15_5_13_164_6 8 178305 132162:=
 checked7 (rows:=[⟨3496419,0,5598999⟩,⟨9095418,1790838,5513742⟩,⟨16996944,596946,6707634⟩,⟨18673856,2273854,483016⟩,⟨26215663,1196453,3715221⟩,⟨29770657,1212476,1820559⟩,⟨37828450,822649,3191333⟩,⟨51490248,358167,5513742⟩]) Kq

theorem coverSlope7_15_5_13_164_6:priceSlope7_15_5_13_164_6.cover7 (dues7 6) 8 10000000 13 100190826=true:=
 by decide+kernel

theorem billSlope7_15_5_13_164_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*562418+164*132162*15≤100*(∑i,(13-μ i))+164*n+164*15*(1091-h):=
 billSlope7 (b:=15) (γ:=164) (G:=562418) paidSlope7_15_5_13_164_6 coverSlope7_15_5_13_164_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_5_13_164_7:Rate:=
 ⟨7247328,1905343,0,16399999,
  fun i=>([0,1976986088671,4056819817884,6397525687725,8610587252240,10837283266645,13004739984632][i]?).getD 0,
  fun _ i=>([0,1976986088671,4056819817884,6397525687725,8610587252240,10837283266645,13004739984632][i]?).getD 0,13004740007028⟩

theorem paidSlope7_15_5_13_164_7:Paid7 priceSlope7_15_5_13_164_7 6 178305 132162:=
 checked7 (rows:=[⟨0,0,9152671⟩,⟨9152672,1905343,5341984⟩,⟨17035116,635114,6612213⟩,⟨18688172,2288167,382824⟩,⟨27101272,1086296,3988437⟩,⟨35601532,635114,5341984⟩]) Kq

theorem coverSlope7_15_5_13_164_7:priceSlope7_15_5_13_164_7.cover7 (dues7 7) 6 10000000 13 91152666=true:=
 by decide+kernel

theorem billSlope7_15_5_13_164_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*562418+164*132162*15≤100*(∑i,(13-μ i))+164*n+164*15*(1091-h):=
 billSlope7 (b:=15) (γ:=164) (G:=562418) paidSlope7_15_5_13_164_7 coverSlope7_15_5_13_164_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_0_16_200_4:Rate:=
 ⟨6477794,3522205,0,16477793,
  fun i=>([0,2160010000000,4327232975092,6703943144094,8961748974588,11219554644857,13538285859532,15638130599592,17923497534197][i]?).getD 0,
  fun _ i=>([0,2160010000000,4327232975092,6703943144094,8961748974588,11219554644857,13538285859532,15698295859532,17923497949176][i]?).getD 0,17923497949176⟩

theorem paidSlope7_16_0_16_200_4:Paid7 priceSlope7_16_0_16_200_4 8 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨12955588,3522205,0⟩,⟨17651863,1174068,5303726⟩,⟨20000003,2159264,1362940⟩,⟨25210334,1609637,1648881⟩,⟨28987888,1497981,0⟩,⟨32815416,1267522,0⟩,⟨46048999,704441,2955589⟩]) Kq

theorem coverSlope7_16_0_16_200_4:priceSlope7_16_0_16_200_4.cover7 (dues7 4) 8 10000000 16 145911164=true:=
 by decide+kernel

theorem billSlope7_16_0_16_200_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  100*1161528+200*132162*16≤100*(∑i,(16-μ i))+200*n+200*16*(1091-h):=
 billSlope7 (b:=16) (γ:=200) (G:=1161528) paidSlope7_16_0_16_200_4 coverSlope7_16_0_16_200_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_0_16_200_5:Rate:=
 ⟨2651102,2896211,2226343,14877445,
  fun i=>([0,2160010000000,4320019665680,6428119973157,8640039203448,10650663312872,12960058600341][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6480030000000,8640040000000,10800050000000,12960060000000][i]?).getD 0,12960060000000⟩

theorem paidSlope7_16_0_16_200_5:Paid7 priceSlope7_16_0_16_200_5 6 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨14999998,2500000,2377445⟩,⟨20100993,2125349,0⟩,⟨23961098,1653049,0⟩,⟨29603784,1250000,1127445⟩]) Kq

theorem coverSlope7_16_0_16_200_5:priceSlope7_16_0_16_200_5.cover7 (dues7 5) 6 10000000 16 131736115=true:=
 by decide+kernel

theorem billSlope7_16_0_16_200_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  100*1161528+200*132162*16≤100*(∑i,(16-μ i))+200*n+200*16*(1091-h):=
 billSlope7 (b:=16) (γ:=200) (G:=1161528) paidSlope7_16_0_16_200_5 coverSlope7_16_0_16_200_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_0_16_200_6:Rate:=
 ⟨6431917,1734693,916694,17348609,
  fun i=>([0,2160010000000,4336869822647,6878480466037,9171307261202][i]?).getD 0,
  fun _ i=>([0,2160010000000,4336869822647,6878480466037,9171307261202][i]?).getD 0,9171307450632⟩

theorem paidSlope7_16_0_16_200_6:Paid7 priceSlope7_16_0_16_200_6 4 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2651388,4697223⟩,⟨18166608,916694,6431917⟩,⟨19999996,2449537,201850⟩]) Kq

theorem coverSlope7_16_0_16_200_6:priceSlope7_16_0_16_200_6.cover7 (dues7 6) 4 10000000 16 136743037=true:=
 by decide+kernel

theorem billSlope7_16_0_16_200_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  100*1161528+200*132162*16≤100*(∑i,(16-μ i))+200*n+200*16*(1091-h):=
 billSlope7 (b:=16) (γ:=200) (G:=1161528) paidSlope7_16_0_16_200_6 coverSlope7_16_0_16_200_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_0_16_200_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2160010000000,5242880000000][i]?).getD 0,
  fun _ i=>([0,2160010000000,5242880000000][i]?).getD 0,5286480000000⟩

theorem paidSlope7_16_0_16_200_7:Paid7 priceSlope7_16_0_16_200_7 2 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨20000000,0,0⟩]) Kq

theorem coverSlope7_16_0_16_200_7:priceSlope7_16_0_16_200_7.cover7 (dues7 7) 2 10000000 16 140000000=true:=
 by decide+kernel

theorem billSlope7_16_0_16_200_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤2)
  (hv:∀i j,j≤2→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  100*1161528+200*132162*16≤100*(∑i,(16-μ i))+200*n+200*16*(1091-h):=
 billSlope7 (b:=16) (γ:=200) (G:=1161528) paidSlope7_16_0_16_200_7 coverSlope7_16_0_16_200_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_1_16_200_4:Rate:=
 ⟨6018222,3981777,0,16018222,
  fun i=>([0,2160010000000,4113793118049,6612745431831,8851154323271,11011164090070,13249572959614,15349871090376,17625365912560,19794494434944][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6612745431831,8851154323271,11011164323271,13249572959614,15463899755102,17702308646542,19862318646542][i]?).getD 0,19862318646542⟩

theorem paidSlope7_16_1_16_200_4:Paid7 priceSlope7_16_1_16_200_4 9 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,3981777,2036445⟩,⟨17345480,1327259,4690963⟩,⟨19999998,2006074,1975703⟩,⟨24346493,1671731,972638⟩,⟨29768218,1250000,2268222⟩,⟨32464359,1232170,0⟩,⟨37086112,1067881,0⟩,⟨41306988,942248,0⟩]) Kq

theorem coverSlope7_16_1_16_200_4:priceSlope7_16_1_16_200_4.cover7 (dues7 4) 9 10000000 16 144072876=true:=
 by decide+kernel

theorem billSlope7_16_1_16_200_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  100*1155452+200*132162*16≤100*(∑i,(16-μ i))+200*n+200*16*(1091-h):=
 billSlope7 (b:=16) (γ:=200) (G:=1155452) paidSlope7_16_1_16_200_4 coverSlope7_16_1_16_200_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_1_16_200_5:Rate:=
 ⟨4616472,1929164,1727181,16343654,
  fun i=>([0,2160010000000,4472876466651,6744822059078,8945752628520,11217698164094,13530565020791,15655366068752][i]?).getD 0,
  fun _ i=>([0,2160010000000,4472876466651,6744822059078,8945752933302,11217698525729,13530565020791,15690575020791][i]?).getD 0,15690575020791⟩

theorem paidSlope7_16_1_16_200_5:Paid7 priceSlope7_16_1_16_200_5 7 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,1840270,6319459⟩,⟨14999996,2500000,3843654⟩,⟨19999998,2334807,0⟩,⟨24555398,1788256,249342⟩,⟨30458454,1268730,2387615⟩,⟨33099644,1257204,0⟩]) Kq

theorem coverSlope7_16_1_16_200_5:priceSlope7_16_1_16_200_5.cover7 (dues7 5) 7 10000000 16 137101775=true:=
 by decide+kernel

theorem billSlope7_16_1_16_200_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  100*1155452+200*132162*16≤100*(∑i,(16-μ i))+200*n+200*16*(1091-h):=
 billSlope7 (b:=16) (γ:=200) (G:=1155452) paidSlope7_16_1_16_200_5 coverSlope7_16_1_16_200_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_1_16_200_6:Rate:=
 ⟨6778250,1610874,805437,17583685,
  fun i=>([0,2160010000000,4376286847852,6923395764582,9235073927624,11619474812824][i]?).getD 0,
  fun _ i=>([0,2160010000000,4376286847852,6923395764582,9235073927624,11619474812824][i]?).getD 0,11619474884850⟩

theorem paidSlope7_16_1_16_200_6:Paid7 priceSlope7_16_1_16_200_6 5 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2416311,5167376⟩,⟨18389122,805437,6778250⟩,⟨20334752,2416311,334752⟩,⟨31945622,805437,5167376⟩]) Kq

theorem coverSlope7_16_1_16_200_6:priceSlope7_16_1_16_200_6.cover7 (dues7 6) 5 10000000 16 137918415=true:=
 by decide+kernel

theorem billSlope7_16_1_16_200_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  100*1155452+200*132162*16≤100*(∑i,(16-μ i))+200*n+200*16*(1091-h):=
 billSlope7 (b:=16) (γ:=200) (G:=1155452) paidSlope7_16_1_16_200_6 coverSlope7_16_1_16_200_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_1_16_200_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2160010000000,4781450000000,7890480000000][i]?).getD 0,
  fun _ i=>([0,2160010000000,4781450000000,7890480000000][i]?).getD 0,7929720000000⟩

theorem paidSlope7_16_1_16_200_7:Paid7 priceSlope7_16_1_16_200_7 3 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨18000000,4000000,0⟩]) Kq

theorem coverSlope7_16_1_16_200_7:priceSlope7_16_1_16_200_7.cover7 (dues7 7) 3 10000000 16 140000000=true:=
 by decide+kernel

theorem billSlope7_16_1_16_200_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  100*1155452+200*132162*16≤100*(∑i,(16-μ i))+200*n+200*16*(1091-h):=
 billSlope7 (b:=16) (γ:=200) (G:=1155452) paidSlope7_16_1_16_200_7 coverSlope7_16_1_16_200_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_2_16_200_4:Rate:=
 ⟨6335704,2442863,610715,16946417,
  fun i=>([0,2160010000000,4449058078124,6796936005396,9074520572754,11394516215725,13714512022428,15992096720659,18309688074492,20485800933120,22789033406380][i]?).getD 0,
  fun _ i=>([0,2160010000000,4449058078124,6796936005396,9074520572754,11394516215725,13714512022428,15992096720659,18309688074492,20511448027824,22789033406380][i]?).getD 0,22789033406380⟩

theorem paidSlope7_16_2_16_200_4:Paid7 priceSlope7_16_2_16_200_4 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨13892837,3053579,0⟩,⟨17964277,1017859,5928560⟩,⟨19999994,2315473,738106⟩,⟨27824332,1303154,3036957⟩,⟨33714242,1017859,3892840⟩,⟨33665296,1278442,326667⟩,⟨39022590,1062160,1014012⟩,⟨41962167,996848,0⟩,⟨57021363,610715,2671408⟩]) Kq

theorem coverSlope7_16_2_16_200_4:priceSlope7_16_2_16_200_4.cover7 (dues7 4) 10 10000000 16 147785640=true:=
 by decide+kernel

theorem billSlope7_16_2_16_200_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  100*1147274+200*132162*16≤100*(∑i,(16-μ i))+200*n+200*16*(1091-h):=
 billSlope7 (b:=16) (γ:=200) (G:=1147274) paidSlope7_16_2_16_200_4 coverSlope7_16_2_16_200_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_2_16_200_5:Rate:=
 ⟨3735105,2369869,1947512,15682618,
  fun i=>([0,2160010000000,4057519232392,6602037622042,8795985868048,10935372370088,13271953089486,15387325897404,17591972237706][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6602037622042,8795985868048,10955995868048,13271953089486,15431963089486,17591973089486][i]?).getD 0,17591973089486⟩

theorem paidSlope7_16_2_16_200_5:Paid7 priceSlope7_16_2_16_200_5 8 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,4317381,1365236⟩,⟨14999996,2500000,3182618⟩,⟨19999993,2240374,0⟩,⟨24145097,1742513,0⟩,⟨30130137,1249999,1932618⟩,⟨33153861,1206355,0⟩,⟨38312765,999999,682618⟩]) Kq

theorem coverSlope7_16_2_16_200_5:priceSlope7_16_2_16_200_5.cover7 (dues7 5) 8 10000000 16 134677960=true:=
 by decide+kernel

theorem billSlope7_16_2_16_200_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  100*1147274+200*132162*16≤100*(∑i,(16-μ i))+200*n+200*16*(1091-h):=
 billSlope7 (b:=16) (γ:=200) (G:=1147274) paidSlope7_16_2_16_200_5 coverSlope7_16_2_16_200_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_2_16_200_6:Rate:=
 ⟨7918265,2081734,0,17918265,
  fun i=>([0,2368113514281,4736227146754,7104340991265,9407730794137,11840567949763,14208681552470][i]?).getD 0,
  fun _ i=>([0,2368113514281,4736227146754,7104340991265,9472454505546,11840568138019,14208681982530][i]?).getD 0,14208682433580⟩

theorem paidSlope7_16_2_16_200_6:Paid7 priceSlope7_16_2_16_200_6 6 178305 132162:=
 checked7 (rows:=[⟨4509974,0,5490025⟩,⟨10000000,269698,9460602⟩,⟨21094694,693911,4741837⟩,⟨20418263,2500000,418265⟩,⟨29610222,1186863,4357675⟩,⟨38897420,693911,5836530⟩]) Kq

theorem coverSlope7_16_2_16_200_6:priceSlope7_16_2_16_200_6.cover7 (dues7 6) 6 10000000 16 139591315=true:=
 by decide+kernel

theorem billSlope7_16_2_16_200_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  100*1147274+200*132162*16≤100*(∑i,(16-μ i))+200*n+200*16*(1091-h):=
 billSlope7 (b:=16) (γ:=200) (G:=1147274) paidSlope7_16_2_16_200_6 coverSlope7_16_2_16_200_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_2_16_200_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2160010000000,4781450000000,7402890000000,10523131417360][i]?).getD 0,
  fun _ i=>([0,2160010000000,4781450000000,7402890000000,10523131417360][i]?).getD 0,10572960000000⟩

theorem paidSlope7_16_2_16_200_7:Paid7 priceSlope7_16_2_16_200_7 4 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,10000000⟩,⟨22857148,2857142,0⟩]) Kq

theorem coverSlope7_16_2_16_200_7:priceSlope7_16_2_16_200_7.cover7 (dues7 7) 4 10000000 16 140000000=true:=
 by decide+kernel

theorem billSlope7_16_2_16_200_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  100*1147274+200*132162*16≤100*(∑i,(16-μ i))+200*n+200*16*(1091-h):=
 billSlope7 (b:=16) (γ:=200) (G:=1147274) paidSlope7_16_2_16_200_7 coverSlope7_16_2_16_200_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_3_16_200_4:Rate:=
 ⟨6477794,3522205,0,16477794,
  fun i=>([0,2160010000000,4190853231865,6703943144094,8961748974588,11149764075557,13477676689421,15638130599592,17923497534197,20136777787680,22378830261392,24619539153344][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6703943144094,8961748974588,11149764075557,13477676689421,15665692118682,17923497949176,20181619833515,22439425664009,24627441093270][i]?).getD 0,24627441093270⟩

theorem paidSlope7_16_3_16_200_4:Paid7 priceSlope7_16_3_16_200_4 11 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,3522205,2955589⟩,⟨17651863,1174068,5303726⟩,⟨20000003,2159264,1362940⟩,⟨28259317,1174068,2955589⟩,⟨30908947,1204664,2772013⟩,⟨32815416,1267522,0⟩,⟨46048999,704441,2955589⟩,⟨41631378,969282,0⟩,⟨46017578,867252,0⟩,⟨50401121,784656,0⟩]) Kq

theorem coverSlope7_16_3_16_200_4:priceSlope7_16_3_16_200_4.cover7 (dues7 4) 11 10000000 16 145911164=true:=
 by decide+kernel

theorem billSlope7_16_3_16_200_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  100*1140349+200*132162*16≤100*(∑i,(16-μ i))+200*n+200*16*(1091-h):=
 billSlope7 (b:=16) (γ:=200) (G:=1140349) paidSlope7_16_3_16_200_4 coverSlope7_16_3_16_200_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_3_16_200_5:Rate:=
 ⟨5311648,1869029,1409661,16721309,
  fun i=>([0,2160010000000,4231685340035,6768954111484,9031316417552,11398516252875,13660878420580,15862846543640,18219910980765,20429832833632][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6768954111484,9031316417552,11398516252875,13660878420580,15862846543640,18219910980765,20429832833632][i]?).getD 0,20429832833632⟩

theorem paidSlope7_16_3_16_200_5:Paid7 priceSlope7_16_3_16_200_5 9 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,3278690,3442619⟩,⟨17180676,1409661,5311648⟩,⟨20000000,2388758,0⟩,⟨24932500,1788812,621995⟩,⟨29120710,1520119,0⟩,⟨33275996,1286254,0⟩,⟨39852274,1000000,1721309⟩,⟨42229342,983606,0⟩]) Kq

theorem coverSlope7_16_3_16_200_5:priceSlope7_16_3_16_200_5.cover7 (dues7 5) 9 10000000 16 138294886=true:=
 by decide+kernel

theorem billSlope7_16_3_16_200_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  100*1140349+200*132162*16≤100*(∑i,(16-μ i))+200*n+200*16*(1091-h):=
 billSlope7 (b:=16) (γ:=200) (G:=1140349) paidSlope7_16_3_16_200_5 coverSlope7_16_3_16_200_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_3_16_200_6:Rate:=
 ⟨7224353,1387823,693911,17918264,
  fun i=>([0,2160010000000,4432388050058,7104339947768,9427811303616,11840566639043,14208679979606,16576793277263][i]?).getD 0,
  fun _ i=>([0,2160010000000,4432388050058,7104339947768,9427811303616,11840566639043,14208679979606,16576793277263][i]?).getD 0,16576795247376⟩

theorem paidSlope7_16_3_16_200_6:Paid7 priceSlope7_16_3_16_200_6 7 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2081734,5836530⟩,⟨15417245,2501017,4997964⟩,⟨20478012,2559752,0⟩,⟨29610217,1186863,4357675⟩,⟨38897414,693911,5836530⟩,⟨42571531,829062,3772951⟩]) Kq

theorem coverSlope7_16_3_16_200_6:priceSlope7_16_3_16_200_6.cover7 (dues7 6) 7 10000000 16 139591300=true:=
 by decide+kernel

theorem billSlope7_16_3_16_200_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  100*1140349+200*132162*16≤100*(∑i,(16-μ i))+200*n+200*16*(1091-h):=
 billSlope7 (b:=16) (γ:=200) (G:=1140349) paidSlope7_16_3_16_200_6 coverSlope7_16_3_16_200_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_3_16_200_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2160010000000,4781450000000,7402890000000,10403102500000,13107200000000][i]?).getD 0,
  fun _ i=>([0,2160010000000,4781450000000,7402890000000,10403102500000,13107200000000][i]?).getD 0,13216200000000⟩

theorem paidSlope7_16_3_16_200_7:Paid7 priceSlope7_16_3_16_200_7 5 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,10000000⟩,⟨22500000,2500000,2500000⟩,⟨50000000,0,0⟩]) Kq

theorem coverSlope7_16_3_16_200_7:priceSlope7_16_3_16_200_7.cover7 (dues7 7) 5 10000000 16 140000000=true:=
 by decide+kernel

theorem billSlope7_16_3_16_200_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  100*1140349+200*132162*16≤100*(∑i,(16-μ i))+200*n+200*16*(1091-h):=
 billSlope7 (b:=16) (γ:=200) (G:=1140349) paidSlope7_16_3_16_200_7 coverSlope7_16_3_16_200_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_12_174_4:Rate:=
 ⟨6786051,1986051,613948,17400000,
  fun i=>([0,2160010000000,4345486459711,6886944962445,9183673679749,11580787227906,13945150910999,16309514728560,18691828128886,20946985285904,23291064910336,25557268595636,27890301772926][i]?).getD 0,
  fun _ i=>([0,2160010000000,4345486459711,6886944962445,9183673679749,11580787227906,13945150910999,16309514728560,18691828128886,20946985285904,23291064910336,25578773091331,27890301956466][i]?).getD 0,27890303328886⟩

theorem paidSlope7_16_4_12_174_4:Paid7 priceSlope7_16_4_12_174_4 12 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2600000,4799999⟩,⟨18266665,866666,6533333⟩,⟨19999998,2466666,133333⟩,⟨29615048,1112135,4063594⟩,⟨36133335,866666,4799999⟩,⟨34799990,1250000,1150000⟩,⟨38608024,1156569,51462⟩,⟨42752942,1023529,0⟩,⟨49246856,850116,1247792⟩,⟨51542864,828571,0⟩,⟨63991003,613948,1874462⟩]) Kq

theorem coverSlope7_16_4_12_174_4:priceSlope7_16_4_12_174_4.cover7 (dues7 4) 12 10000000 12 109599980=true:=
 by decide+kernel

theorem billSlope7_16_4_12_174_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤12)
  (hv:∀i j,j≤12→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  100*83843+174*132162*16≤100*(∑i,(12-μ i))+174*n+174*16*(1091-h):=
 billSlope7 (b:=16) (γ:=174) (G:=83843) paidSlope7_16_4_12_174_4 coverSlope7_16_4_12_174_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_12_174_5:Rate:=
 ⟨5090690,2363964,1272672,16363362,
  fun i=>([0,2160010000000,4415296009129,6699231211183,8934210568019,11173976423283,13420904893884,15551391041920,17939819600992,20132845782624,22355115202801][i]?).getD 0,
  fun _ i=>([0,2160010000000,4415296009129,6699231211183,8934210568019,11173976423283,13420904893884,15633441779202,17939819600992,20132845782624,22355115610121][i]?).getD 0,22355115610121⟩

theorem paidSlope7_16_4_12_174_5:Paid7 priceSlope7_16_4_12_174_5 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2183669,5632661⟩,⟨17636032,1181982,5272071⟩,⟨19999995,2121121,1515515⟩,⟨24696695,1666666,1363363⟩,⟨30000000,1272672,2363964⟩,⟨32670910,1258720,0⟩,⟨37636048,1090890,0⟩,⟨41860746,962550,0⟩,⟨47029428,833333,530029⟩]) Kq

theorem coverSlope7_16_4_12_174_5:priceSlope7_16_4_12_174_5.cover7 (dues7 5) 10 10000000 12 96726106=true:=
 by decide+kernel

theorem billSlope7_16_4_12_174_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  100*83843+174*132162*16≤100*(∑i,(12-μ i))+174*n+174*16*(1091-h):=
 billSlope7 (b:=16) (γ:=174) (G:=83843) paidSlope7_16_4_12_174_5 coverSlope7_16_4_12_174_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_12_174_6:Rate:=
 ⟨7749982,1900035,0,17399999,
  fun i=>([0,2084413322017,4295513355878,6766758535656,9134567076724,11498093219223,13797711803089,16097330574178,18396949140458][i]?).getD 0,
  fun _ i=>([0,2084413322017,4295513355878,6766758535656,9134567076724,11498093219223,13797711803089,16097330574178,18396949140458][i]?).getD 0,18396949342704⟩

theorem paidSlope7_16_4_12_174_6:Paid7 priceSlope7_16_4_12_174_6 8 178305 132162:=
 checked7 (rows:=[⟨0,0,9650017⟩,⟨9650018,1900035,5849946⟩,⟨18033345,633345,7116636⟩,⟨25149982,633345,7116636⟩,⟨27814186,1269407,3941759⟩,⟨31585935,1286408,1931569⟩,⟨40135057,872811,3385926⟩,⟨54629882,380007,5849946⟩]) Kq

theorem coverSlope7_16_4_12_174_6:priceSlope7_16_4_12_174_6.cover7 (dues7 6) 8 10000000 12 96650012=true:=
 by decide+kernel

theorem billSlope7_16_4_12_174_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  100*83843+174*132162*16≤100*(∑i,(12-μ i))+174*n+174*16*(1091-h):=
 billSlope7 (b:=16) (γ:=174) (G:=83843) paidSlope7_16_4_12_174_6 coverSlope7_16_4_12_174_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_12_174_7:Rate:=
 ⟨8700000,0,0,17400000,
  fun i=>([0,1879208700000,4159861500000,6864717593460,8721167100000,11445410659400,13735642248600][i]?).getD 0,
  fun _ i=>([0,1879208700000,4159861500000,6864717593460,8743926293460,11445410659400,13735642248600][i]?).getD 0,13797712800000⟩

theorem paidSlope7_16_4_12_174_7:Paid7 priceSlope7_16_4_12_174_7 6 178305 132162:=
 checked7 (rows:=[⟨0,0,8700000⟩,⟨8700000,0,8700000⟩,⟨15660003,3479999,0⟩,⟨26100000,0,8700000⟩,⟨24166670,1933333,0⟩,⟨28472730,1581818,0⟩]) Kq

theorem coverSlope7_16_4_12_174_7:priceSlope7_16_4_12_174_7.cover7 (dues7 7) 6 10000000 12 87000000=true:=
 by decide+kernel

theorem billSlope7_16_4_12_174_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  100*83843+174*132162*16≤100*(∑i,(12-μ i))+174*n+174*16*(1091-h):=
 billSlope7 (b:=16) (γ:=174) (G:=83843) paidSlope7_16_4_12_174_7 coverSlope7_16_4_12_174_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_13_162_4:Rate:=
 ⟨6230769,3738461,0,16200000,
  fun i=>([0,2153363649230,4139879860935,6638251641939,8879525098090,11085559195353,13319287883119,15410620851316,17749752951808,19905682614096,22073808809900,24312870191088,26433924874456][i]?).getD 0,
  fun _ i=>([0,2153363649230,4306727298460,6638251641939,8879525098090,11085559195353,13319287883119,15517776740029,17759050196180,19965084293443,22198812981209,24404847078472,26638575766238][i]?).getD 0,26638575766238⟩

theorem paidSlope7_16_4_13_162_4:Paid7 priceSlope7_16_4_13_162_4 12 178305 132162:=
 checked7 (rows:=[⟨0,0,9969230⟩,⟨9969231,3738461,2492307⟩,⟨17446157,1246153,4984615⟩,⟨19938460,2076923,1661538⟩,⟨24507695,1661538,1246153⟩,⟨29907703,1246153,2492307⟩,⟨32400016,1246153,0⟩,⟨37218457,1080000,0⟩,⟨41342988,952941,0⟩,⟨45517430,852631,0⟩,⟨49964862,771428,0⟩,⟨53963932,704347,0⟩]) Kq

theorem coverSlope7_16_4_13_162_4:priceSlope7_16_4_13_162_4.cover7 (dues7 4) 12 10000000 13 114646146=true:=
 by decide+kernel

theorem billSlope7_16_4_13_162_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤12)
  (hv:∀i j,j≤12→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  100*341522+162*132162*16≤100*(∑i,(13-μ i))+162*n+162*16*(1091-h):=
 billSlope7 (b:=16) (γ:=162) (G:=341522) paidSlope7_16_4_13_162_4 coverSlope7_16_4_13_162_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_13_162_5:Rate:=
 ⟨4950000,2549999,1250000,16200000,
  fun i=>([0,2160010000000,4320019665680,6648817748877,8894898728325,11095866532368,13336489693012,15435827045492,17810449249280,20007752574800,22194108526508][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6648817748877,8894898728325,11095866532368,13336489693012,15543716477202,17810449249280,20007752574800,22231388421337][i]?).getD 0,22231388421337⟩

theorem paidSlope7_16_4_13_162_5:Paid7 priceSlope7_16_4_13_162_5 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨17466668,1266666,4933333⟩,⟨20000002,2066666,1733333⟩,⟨24533337,1666666,1200000⟩,⟨29950013,1249999,2450000⟩,⟨32496170,1246153,0⟩,⟨37449995,1080000,0⟩,⟨41732354,952941,0⟩,⟨45976337,852631,0⟩]) Kq

theorem coverSlope7_16_4_13_162_5:priceSlope7_16_4_13_162_5.cover7 (dues7 5) 10 10000000 13 106049992=true:=
 by decide+kernel

theorem billSlope7_16_4_13_162_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  100*341522+162*132162*16≤100*(∑i,(13-μ i))+162*n+162*16*(1091-h):=
 billSlope7 (b:=16) (γ:=162) (G:=341522) paidSlope7_16_4_13_162_5 coverSlope7_16_4_13_162_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_13_162_6:Rate:=
 ⟨7215500,1768998,0,16199998,
  fun i=>([0,2100028276895,3999270795709,6300085076802,8500827874469,10705120591177,12846144667437,14987168837906,17128193811253][i]?).getD 0,
  fun _ i=>([0,2100028276895,4200056553790,6300085076802,8500827874469,10705120591177,12846144667437,14987168837906,17128193811253][i]?).getD 0,17128193811253⟩

theorem paidSlope7_16_4_13_162_6:Paid7 priceSlope7_16_4_13_162_6 8 178305 132162:=
 checked7 (rows:=[⟨3453779,0,5530719⟩,⟨8984499,1768998,5446501⟩,⟨16789664,589666,6625834⟩,⟨18446127,2246124,477125⟩,⟨25895961,1181862,3669913⟩,⟨29407595,1197690,1798357⟩,⟨37367121,812617,3152414⟩,⟨50862321,353799,5446501⟩]) Kq

theorem coverSlope7_16_4_13_162_6:priceSlope7_16_4_13_162_6.cover7 (dues7 6) 8 10000000 13 98968986=true:=
 by decide+kernel

theorem billSlope7_16_4_13_162_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  100*341522+162*132162*16≤100*(∑i,(13-μ i))+162*n+162*16*(1091-h):=
 billSlope7 (b:=16) (γ:=162) (G:=341522) paidSlope7_16_4_13_162_6 coverSlope7_16_4_13_162_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_13_162_7:Rate:=
 ⟨7158946,1882107,0,16199999,
  fun i=>([0,1952876489053,4007346395282,6319506817380,8505580109587,10705121242430,12846145482306][i]?).getD 0,
  fun _ i=>([0,1952876489053,4007346395282,6319506817380,8505580109587,10705121242430,12846145482306][i]?).getD 0,12846145607028⟩

theorem paidSlope7_16_4_13_162_7:Paid7 priceSlope7_16_4_13_162_7 6 178305 132162:=
 checked7 (rows:=[⟨0,0,9041053⟩,⟨9041054,1882107,5276838⟩,⟨16827369,627369,6531576⟩,⟨18460265,2260263,378155⟩,⟨26770763,1073049,3939798⟩,⟨35167362,627369,5276838⟩]) Kq

theorem coverSlope7_16_4_13_162_7:priceSlope7_16_4_13_162_7.cover7 (dues7 7) 6 10000000 13 90041048=true:=
 by decide+kernel

theorem billSlope7_16_4_13_162_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  100*341522+162*132162*16≤100*(∑i,(13-μ i))+162*n+162*16*(1091-h):=
 billSlope7 (b:=16) (γ:=162) (G:=341522) paidSlope7_16_4_13_162_7 coverSlope7_16_4_13_162_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_13_172_4:Rate:=
 ⟨7200000,2800000,0,17200000,
  fun i=>([0,2160010000000,4311951646143,6847258290726,9135546046143,11525453798747,13843456743148,16161459596143,18538911280736,20736350438720,23129884236428,25353906164996,27686913438474][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6847258290726,9135546046143,11525453798747,13843456743148,16161459596143,18538911280736,20736350438720,23129884236428,25386169571462,27686913486296][i]?).getD 0,27686913486296⟩

theorem paidSlope7_16_4_13_172_4:Paid7 priceSlope7_16_4_13_172_4 12 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000001,2800000,4399999⟩,⟨18133336,933333,6266666⟩,⟨20000001,2400000,399999⟩,⟨27654739,1363609,3109171⟩,⟨35066672,933333,4400000⟩,⟨34400001,1250000,949999⟩,⟨38346686,1146666,0⟩,⟨42376496,1011764,0⟩,⟨47157902,905263,0⟩,⟨51295274,819047,0⟩,⟨56451394,735196,290474⟩]) Kq

theorem coverSlope7_16_4_13_172_4:priceSlope7_16_4_13_172_4.cover7 (dues7 4) 12 10000000 13 118800000=true:=
 by decide+kernel

theorem billSlope7_16_4_13_172_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤12)
  (hv:∀i j,j≤12→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  100*345579+172*132162*16≤100*(∑i,(13-μ i))+172*n+172*16*(1091-h):=
 billSlope7 (b:=16) (γ:=172) (G:=345579) paidSlope7_16_4_13_172_4 coverSlope7_16_4_13_172_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_13_172_5:Rate:=
 ⟨5090690,2363964,1272672,16363362,
  fun i=>([0,2160010000000,4320019141392,6684419685762,8934210568019,11173976423283,13420904893884,15551391041920,17939819600992,20132845782624,22355115202801][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6684419685762,8934210568019,11173976423283,13420904893884,15618630253781,17939819600992,20132845782624,22355115461903][i]?).getD 0,22355115461903⟩

theorem paidSlope7_16_4_13_172_5:Paid7 priceSlope7_16_4_13_172_5 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2751881,4496236⟩,⟨17454652,1272672,5090690⟩,⟨19999995,2121121,1515515⟩,⟨24696695,1666666,1363363⟩,⟨30000000,1272672,2363964⟩,⟨32670910,1258720,0⟩,⟨37636048,1090890,0⟩,⟨41860746,962550,0⟩,⟨47029428,833333,530029⟩]) Kq

theorem coverSlope7_16_4_13_172_5:priceSlope7_16_4_13_172_5.cover7 (dues7 5) 10 10000000 13 106726104=true:=
 by decide+kernel

theorem billSlope7_16_4_13_172_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  100*345579+172*132162*16≤100*(∑i,(13-μ i))+172*n+172*16*(1091-h):=
 billSlope7 (b:=16) (γ:=172) (G:=345579) paidSlope7_16_4_13_172_5 coverSlope7_16_4_13_172_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_13_172_6:Rate:=
 ⟨7660901,1878196,0,17199998,
  fun i=>([0,2229659764665,4246139386177,6688979609376,9025570366690,11365930645699,13639116909155,15912302903943,18185489314945][i]?).getD 0,
  fun _ i=>([0,2229659764665,4459319529330,6688979609376,9025570366690,11365930645699,13639116909155,15912302903943,18185489314945][i]?).getD 0,18185489314945⟩

theorem paidSlope7_16_4_13_172_6:Paid7 priceSlope7_16_4_13_172_6 8 178305 132162:=
 checked7 (rows:=[⟨3666976,0,5872121⟩,⟨9539097,1878196,5782705⟩,⟨17826065,626065,7034836⟩,⟨19584774,2384774,506578⟩,⟨27494482,1254816,3896451⟩,⟨31222887,1271621,1909367⟩,⟨39673746,862778,3347007⟩,⟨54001953,375639,5782705⟩]) Kq

theorem coverSlope7_16_4_13_172_6:priceSlope7_16_4_13_172_6.cover7 (dues7 6) 8 10000000 13 105078184=true:=
 by decide+kernel

theorem billSlope7_16_4_13_172_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  100*345579+172*132162*16≤100*(∑i,(13-μ i))+172*n+172*16*(1091-h):=
 billSlope7 (b:=16) (γ:=172) (G:=345579) paidSlope7_16_4_13_172_6 coverSlope7_16_4_13_172_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_13_172_7:Rate:=
 ⟨7600856,1998287,0,17199999,
  fun i=>([0,2073424487143,4254713462149,6709600435356,9030615941298,11365931314819,13639117718349][i]?).getD 0,
  fun _ i=>([0,2073424487143,4254713462149,6709600435356,9030615941298,11365931314819,13639117718349][i]?).getD 0,13639117718349⟩

theorem paidSlope7_16_4_13_172_7:Paid7 priceSlope7_16_4_13_172_7 6 178305 132162:=
 checked7 (rows:=[⟨0,0,9599143⟩,⟨9599143,1998287,5602569⟩,⟨17866099,666095,6934760⟩,⟨19599790,2399785,401498⟩,⟨28423286,1139286,4182995⟩,⟨37338195,666095,5602569⟩]) Kq

theorem coverSlope7_16_4_13_172_7:priceSlope7_16_4_13_172_7.cover7 (dues7 7) 6 10000000 13 95599138=true:=
 by decide+kernel

theorem billSlope7_16_4_13_172_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  100*345579+172*132162*16≤100*(∑i,(13-μ i))+172*n+172*16*(1091-h):=
 billSlope7 (b:=16) (γ:=172) (G:=345579) paidSlope7_16_4_13_172_7 coverSlope7_16_4_13_172_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_15_162_4:Rate:=
 ⟨6200000,3799999,0,16200000,
  fun i=>([0,2160010000000,4255016535676,6671173991930,8894898728325,11118623374737,13342348172110,15434818577524,17765884769280,19929880340304,22089940627372,24337067917296,26466188509400][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6671173991930,8894898728325,11118623374737,13342348172110,15566072720255,17789797456650,20013522164040,22237246900435,24460971546847,26684696344220][i]?).getD 0,26684696344220⟩

theorem paidSlope7_16_4_15_162_4:Paid7 priceSlope7_16_4_15_162_4 12 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨12400000,3799999,0⟩,⟨16617949,1691025,4508974⟩,⟨20000002,2066666,1733333⟩,⟨24481270,1718731,731417⟩,⟨29844686,1271064,2218286⟩,⟨32492323,1246153,0⟩,⟨37279995,1080000,0⟩,⟨41435295,952941,0⟩,⟨45578968,852631,0⟩,⟨50057169,771428,0⟩,⟨54087008,704347,0⟩]) Kq

theorem coverSlope7_16_4_15_162_4:priceSlope7_16_4_15_162_4.cover7 (dues7 4) 12 10000000 15 134799989=true:=
 by decide+kernel

theorem billSlope7_16_4_15_162_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤12)
  (hv:∀i j,j≤12→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  100*865231+162*132162*16≤100*(∑i,(15-μ i))+162*n+162*16*(1091-h):=
 billSlope7 (b:=16) (γ:=162) (G:=865231) paidSlope7_16_4_15_162_4 coverSlope7_16_4_15_162_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_15_162_5:Rate:=
 ⟨4950000,2549999,1250000,16200000,
  fun i=>([0,2160010000000,4320019665680,6648817748877,8894898728325,11095866532368,13336489247567,15435827045492,17810449249280,20007752574800,22194108526508][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6648817748877,8894898728325,11095866532368,13336489247567,15543716477202,17810449249280,20007752574800,22231387975892][i]?).getD 0,22231387975892⟩

theorem paidSlope7_16_4_15_162_5:Paid7 priceSlope7_16_4_15_162_5 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨17466668,1266666,4933333⟩,⟨20000002,2066666,1733333⟩,⟨24533337,1666666,1200000⟩,⟨29949997,1250000,2449999⟩,⟨32496170,1246153,0⟩,⟨37449995,1080000,0⟩,⟨41732354,952941,0⟩,⟨45976337,852631,0⟩]) Kq

theorem coverSlope7_16_4_15_162_5:priceSlope7_16_4_15_162_5.cover7 (dues7 5) 10 10000000 15 126049990=true:=
 by decide+kernel

theorem billSlope7_16_4_15_162_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  100*865231+162*132162*16≤100*(∑i,(15-μ i))+162*n+162*16*(1091-h):=
 billSlope7 (b:=16) (γ:=162) (G:=865231) paidSlope7_16_4_15_162_5 coverSlope7_16_4_15_162_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_15_162_6:Rate:=
 ⟨6200000,3799999,0,16200000,
  fun i=>([0,2160010000000,4144273335676,6648817748877,8894898728325,11095866532368,13398436177636,15434818577524,17765884769280][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6648817748877,8894898728325,11095866532368,13398436177636,15558446177636,17789797456650][i]?).getD 0,17789797456650⟩

theorem paidSlope7_16_4_15_162_6:Paid7 priceSlope7_16_4_15_162_6 8 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,3799999,2400000⟩,⟨17466668,1266666,4933333⟩,⟨20000002,2066666,1733333⟩,⟨24533337,1666666,1200000⟩,⟨28836364,1472727,0⟩,⟨32492323,1246153,0⟩,⟨37279995,1080000,0⟩]) Kq

theorem coverSlope7_16_4_15_162_6:priceSlope7_16_4_15_162_6.cover7 (dues7 6) 8 10000000 15 120999991=true:=
 by decide+kernel

theorem billSlope7_16_4_15_162_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  100*865231+162*132162*16≤100*(∑i,(15-μ i))+162*n+162*16*(1091-h):=
 billSlope7 (b:=16) (γ:=162) (G:=865231) paidSlope7_16_4_15_162_6 coverSlope7_16_4_15_162_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_15_162_7:Rate:=
 ⟨6200000,3799999,0,16200000,
  fun i=>([0,2160010000000,4144273335676,6648817748877,8946492328325,11154144813568,13336489201424][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6648817748877,8946492328325,11154144813568,13336489201424][i]?).getD 0,13336489201424⟩

theorem paidSlope7_16_4_15_162_7:Paid7 priceSlope7_16_4_15_162_7 6 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,3799999,2400000⟩,⟨17466668,1266666,4933333⟩,⟨22400002,1266666,4933333⟩,⟨24399997,1800000,0⟩,⟨29949996,1250000,2450000⟩]) Kq

theorem coverSlope7_16_4_15_162_7:priceSlope7_16_4_15_162_7.cover7 (dues7 7) 6 10000000 15 110999992=true:=
 by decide+kernel

theorem billSlope7_16_4_15_162_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  100*865231+162*132162*16≤100*(∑i,(15-μ i))+162*n+162*16*(1091-h):=
 billSlope7 (b:=16) (γ:=162) (G:=865231) paidSlope7_16_4_15_162_7 coverSlope7_16_4_15_162_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_15_164_4:Rate:=
 ⟨6399999,3600000,0,16399998,
  fun i=>([0,2160010000000,4177808721855,6718334216262,8957779096761,11197223722817,13436668689280,15576676174632,17915557983351,20078837606544,22297928051652,24540434017952,26663476215960][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6718334216262,8957779096761,11197223722817,13436668689280,15676113313023,17915558193522,20155002905542,22394447786041,24633892412097,26873337378560][i]?).getD 0,26873337378560⟩

theorem paidSlope7_16_4_15_164_4:Paid7 priceSlope7_16_4_15_164_4 12 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,3600000,2799999⟩,⟨16467604,1766197,4633802⟩,⟨20000000,2332845,70081⟩,⟨24720224,1679773,1282041⟩,⟨30799995,1200000,2800000⟩,⟨32707695,1261538,0⟩,⟨37633922,1083291,150631⟩,⟨41576496,964705,0⟩,⟨45894768,863157,0⟩,⟨50304773,780952,0⟩,⟨54260892,713043,0⟩]) Kq

theorem coverSlope7_16_4_15_164_4:priceSlope7_16_4_15_164_4.cover7 (dues7 4) 12 10000000 15 135599985=true:=
 by decide+kernel

theorem billSlope7_16_4_15_164_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤12)
  (hv:∀i j,j≤12→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  100*867338+164*132162*16≤100*(∑i,(15-μ i))+164*n+164*16*(1091-h):=
 billSlope7 (b:=16) (γ:=164) (G:=867338) paidSlope7_16_4_15_164_4 coverSlope7_16_4_15_164_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_15_164_5:Rate:=
 ⟨5090690,2363964,1272672,16363362,
  fun i=>([0,2160010000000,4320019141392,6699231211183,8934210568019,11173976423283,13420904893884,15551391041920,17939819600992,20132845782624,22355115202801][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6699231211183,8934210568019,11173976423283,13420904893884,15633441779202,17939819600992,20132845782624,22355115461903][i]?).getD 0,22355115461903⟩

theorem paidSlope7_16_4_15_164_5:Paid7 priceSlope7_16_4_15_164_5 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2751881,4496236⟩,⟨17636032,1181982,5272071⟩,⟨19999995,2121121,1515515⟩,⟨24696695,1666666,1363363⟩,⟨30000000,1272672,2363964⟩,⟨32670910,1258720,0⟩,⟨37636048,1090890,0⟩,⟨41860746,962550,0⟩,⟨47029428,833333,530029⟩]) Kq

theorem coverSlope7_16_4_15_164_5:priceSlope7_16_4_15_164_5.cover7 (dues7 5) 10 10000000 15 126726100=true:=
 by decide+kernel

theorem billSlope7_16_4_15_164_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  100*867338+164*132162*16≤100*(∑i,(15-μ i))+164*n+164*16*(1091-h):=
 billSlope7 (b:=16) (γ:=164) (G:=867338) paidSlope7_16_4_15_164_5 coverSlope7_16_4_15_164_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_15_164_6:Rate:=
 ⟨6399999,3600000,0,16399999,
  fun i=>([0,2160010000000,4177808721855,6688505259711,8943027731874,11191495054223,13499121502540,15576676174632,17886055304132][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6688505259711,8943027731874,11191495054223,13499121502540,15659131502540,17886055463748][i]?).getD 0,17886055463748⟩

theorem paidSlope7_16_4_15_164_6:Paid7 priceSlope7_16_4_15_164_6 8 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,3600000,2799999⟩,⟨17599998,1200000,5199999⟩,⟨19999999,2133333,1466666⟩,⟨24733336,1666666,1399999⟩,⟨28945450,1490909,0⟩,⟨32707695,1261538,0⟩,⟨38475071,1023209,1051860⟩]) Kq

theorem coverSlope7_16_4_15_164_6:priceSlope7_16_4_15_164_6.cover7 (dues7 6) 8 10000000 15 121999986=true:=
 by decide+kernel

theorem billSlope7_16_4_15_164_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  100*867338+164*132162*16≤100*(∑i,(15-μ i))+164*n+164*16*(1091-h):=
 billSlope7 (b:=16) (γ:=164) (G:=867338) paidSlope7_16_4_15_164_6 coverSlope7_16_4_15_164_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_15_164_7:Rate:=
 ⟨6400000,3599999,0,16399999,
  fun i=>([0,2160009783999,4177808935676,6688505993460,9003220662632,11259486853168,13436669180868][i]?).getD 0,
  fun _ i=>([0,2160009783999,4320019567998,6688505993460,9003220662632,11259486853168,13436669180868][i]?).getD 0,13436669180868⟩

theorem paidSlope7_16_4_15_164_7:Paid7 priceSlope7_16_4_15_164_7 6 178305 132162:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨10000000,3599999,2800000⟩,⟨17600003,1199999,5200000⟩,⟨22800004,1199999,5200000⟩,⟨24577777,1822222,0⟩,⟨30800012,1199999,2800000⟩]) Kq

theorem coverSlope7_16_4_15_164_7:priceSlope7_16_4_15_164_7.cover7 (dues7 7) 6 10000000 15 111999992=true:=
 by decide+kernel

theorem billSlope7_16_4_15_164_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  100*867338+164*132162*16≤100*(∑i,(15-μ i))+164*n+164*16*(1091-h):=
 billSlope7 (b:=16) (γ:=164) (G:=867338) paidSlope7_16_4_15_164_7 coverSlope7_16_4_15_164_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_15_172_4:Rate:=
 ⟨7200000,2800000,0,17200000,
  fun i=>([0,2160010000000,4514980800000,6921728346647,9139771184912,11525453798747,13843456743148,16161459596143,18491998789005,20736350438720,23129884236428,25353906164996,27686913438474][i]?).getD 0,
  fun _ i=>([0,2160010000000,4514980800000,6921728346647,9139771184912,11525453798747,13843456743148,16161459596143,18491998789005,20765185089795,23129884236428,25413727135652,27686913486296][i]?).getD 0,27686913535652⟩

theorem paidSlope7_16_4_15_172_4:Paid7 priceSlope7_16_4_15_172_4 12 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨14400000,2800000,0⟩,⟨15306225,2346888,4853111⟩,⟨20000006,2457142,0⟩,⟨27654739,1363609,3109171⟩,⟨35066672,933333,4400000⟩,⟨34400001,1250000,949999⟩,⟨39684206,1051129,1433053⟩,⟨42376496,1011764,0⟩,⟨47157902,905263,0⟩,⟨51295274,819047,0⟩,⟨56451394,735196,290474⟩]) Kq

theorem coverSlope7_16_4_15_172_4:priceSlope7_16_4_15_172_4.cover7 (dues7 4) 12 10000000 15 138800000=true:=
 by decide+kernel

theorem billSlope7_16_4_15_172_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤12)
  (hv:∀i j,j≤12→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  100*869867+172*132162*16≤100*(∑i,(15-μ i))+172*n+172*16*(1091-h):=
 billSlope7 (b:=16) (γ:=172) (G:=869867) paidSlope7_16_4_15_172_4 coverSlope7_16_4_15_172_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_15_172_5:Rate:=
 ⟨5090690,2363964,1272672,16363362,
  fun i=>([0,2160010000000,4320019141392,6699231211183,8934210568019,11173976423283,13420904893884,15551391041920,17939819600992,20132845782624,22355115202801][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6699231211183,8934210568019,11173976423283,13420904893884,15633441779202,17939819600992,20132845782624,22355115461903][i]?).getD 0,22355115461903⟩

theorem paidSlope7_16_4_15_172_5:Paid7 priceSlope7_16_4_15_172_5 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2751881,4496236⟩,⟨17636032,1181982,5272071⟩,⟨19999995,2121121,1515515⟩,⟨24696695,1666666,1363363⟩,⟨30000000,1272672,2363964⟩,⟨32670910,1258720,0⟩,⟨37636048,1090890,0⟩,⟨41860746,962550,0⟩,⟨47029428,833333,530029⟩]) Kq

theorem coverSlope7_16_4_15_172_5:priceSlope7_16_4_15_172_5.cover7 (dues7 5) 10 10000000 15 126726100=true:=
 by decide+kernel

theorem billSlope7_16_4_15_172_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  100*869867+172*132162*16≤100*(∑i,(15-μ i))+172*n+172*16*(1091-h):=
 billSlope7 (b:=16) (γ:=172) (G:=869867) paidSlope7_16_4_15_172_5 coverSlope7_16_4_15_172_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_15_172_6:Rate:=
 ⟨7200000,2800000,0,17200000,
  fun i=>([0,2160010000000,4311951646143,6847258290726,9139771184912,11574012364943,13901866701616,16180676579911,18453863006143][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6847258290726,9139771184912,11574012364943,13901866701616,16180676579911,18453863006143][i]?).getD 0,18453863006143⟩

theorem paidSlope7_16_4_15_172_6:Paid7 priceSlope7_16_4_15_172_6 8 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000001,2800000,4399999⟩,⟨18133336,933333,6266666⟩,⟨20000006,2457142,0⟩,⟨25533341,1666666,2199999⟩,⟨29381824,1563636,0⟩,⟨34161893,1279764,563063⟩,⟨50960001,560000,4399999⟩]) Kq

theorem coverSlope7_16_4_15_172_6:priceSlope7_16_4_15_172_6.cover7 (dues7 6) 8 10000000 15 126000000=true:=
 by decide+kernel

theorem billSlope7_16_4_15_172_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  100*869867+172*132162*16≤100*(∑i,(15-μ i))+172*n+172*16*(1091-h):=
 billSlope7 (b:=16) (γ:=172) (G:=869867) paidSlope7_16_4_15_172_6 coverSlope7_16_4_15_172_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_15_172_7:Rate:=
 ⟨7200000,2799999,0,17199999,
  fun i=>([0,2160009783999,4311951335676,6847257504294,9230133594018,11570269498159,13843455694572][i]?).getD 0,
  fun _ i=>([0,2160009783999,4320019567998,6847257504294,9230133594018,11570269498159,13843455694572][i]?).getD 0,13843455765997⟩

theorem paidSlope7_16_4_15_172_7:Paid7 priceSlope7_16_4_15_172_7 6 178305 132162:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨10000000,2799999,4400000⟩,⟨18133333,933333,6266666⟩,⟨24400000,933333,6266666⟩,⟨25696814,1643312,2270063⟩,⟨35066668,933333,4400000⟩]) Kq

theorem coverSlope7_16_4_15_172_7:priceSlope7_16_4_15_172_7.cover7 (dues7 7) 6 10000000 15 115999992=true:=
 by decide+kernel

theorem billSlope7_16_4_15_172_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  100*869867+172*132162*16≤100*(∑i,(15-μ i))+172*n+172*16*(1091-h):=
 billSlope7 (b:=16) (γ:=172) (G:=869867) paidSlope7_16_4_15_172_7 coverSlope7_16_4_15_172_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_16_162_4:Rate:=
 ⟨5247058,2847058,952941,16200000,
  fun i=>([0,2160010000000,4202260675712,6671173205498,8894897679749,11095865221648,13342346599246,15434816742516,17765882672128,19929877981008,22116233670572,24384647577584,26531352789208][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6671173205498,8894897679749,11095865221648,13342346599246,15566070885247,17789795359498,20013519804744,22237244278995,24460968564996,26684693198492][i]?).getD 0,26684693198492⟩

theorem paidSlope7_16_4_16_162_4:Paid7 priceSlope7_16_4_16_162_4 12 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,5000000,1200000⟩,⟨16617946,1691025,4508974⟩,⟨19999998,2066666,1733333⟩,⟨24533332,1666666,1200000⟩,⟨29844680,1271064,2218286⟩,⟨32492316,1246153,0⟩,⟨37279987,1080000,0⟩,⟨41435286,952941,0⟩,⟨45679268,852631,0⟩,⟨50238671,771428,0⟩,⟨54335590,704347,0⟩]) Kq

theorem coverSlope7_16_4_16_162_4:priceSlope7_16_4_16_162_4.cover7 (dues7 4) 12 10000000 16 144799972=true:=
 by decide+kernel

theorem billSlope7_16_4_16_162_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤12)
  (hv:∀i j,j≤12→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  100*1127375+162*132162*16≤100*(∑i,(16-μ i))+162*n+162*16*(1091-h):=
 billSlope7 (b:=16) (γ:=162) (G:=1127375) paidSlope7_16_4_16_162_4 coverSlope7_16_4_16_162_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_16_162_5:Rate:=
 ⟨4950000,2549999,1250000,16200000,
  fun i=>([0,2160010000000,4144273335676,6648817748877,8894898728325,11112853872480,13336489693012,15435827045492,17810449249280,20007752574800,22194108526508][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6648817748877,8894898728325,11112853872480,13336489693012,15543716477202,17810449249280,20007752600805,22231388421337][i]?).getD 0,22231388421337⟩

theorem paidSlope7_16_4_16_162_5:Paid7 priceSlope7_16_4_16_162_5 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,3799999,2400000⟩,⟨17466668,1266666,4933333⟩,⟨20000002,2066666,1733333⟩,⟨24494471,1705531,850216⟩,⟨29950013,1249999,2450000⟩,⟨32496170,1246153,0⟩,⟨37449995,1080000,0⟩,⟨41732354,952941,0⟩,⟨45976337,852631,0⟩]) Kq

theorem coverSlope7_16_4_16_162_5:priceSlope7_16_4_16_162_5.cover7 (dues7 5) 10 10000000 16 136049989=true:=
 by decide+kernel

theorem billSlope7_16_4_16_162_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  100*1127375+162*132162*16≤100*(∑i,(16-μ i))+162*n+162*16*(1091-h):=
 billSlope7 (b:=16) (γ:=162) (G:=1127375) paidSlope7_16_4_16_162_5 coverSlope7_16_4_16_162_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_16_162_6:Rate:=
 ⟨5028780,2628780,1171219,16200000,
  fun i=>([0,2160010000000,4144272811388,6663546823191,8894897679749,11095865221648,13398434604772,15434816742516,17789795185664][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6663546823191,8894897679749,11095865221648,13398434604772,15558444604772,17789795359498][i]?).getD 0,17789795359498⟩

theorem paidSlope7_16_4_16_162_6:Paid7 priceSlope7_16_4_16_162_6 8 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3799999,2400000⟩,⟨17785887,1266666,4614111⟩,⟨19999998,2066666,1733333⟩,⟨24533332,1666666,1200000⟩,⟨28836358,1472727,0⟩,⟨32492316,1246153,0⟩,⟨37371206,1080000,0⟩]) Kq

theorem coverSlope7_16_4_16_162_6:priceSlope7_16_4_16_162_6.cover7 (dues7 6) 8 10000000 16 130999975=true:=
 by decide+kernel

theorem billSlope7_16_4_16_162_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  100*1127375+162*132162*16≤100*(∑i,(16-μ i))+162*n+162*16*(1091-h):=
 billSlope7 (b:=16) (γ:=162) (G:=1127375) paidSlope7_16_4_16_162_6 coverSlope7_16_4_16_162_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_16_162_7:Rate:=
 ⟨6200000,3799999,0,16200000,
  fun i=>([0,2160010000000,4144273335676,6648817748877,8913206934328,11095866532368,13336489201424][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6648817748877,8913206934328,11095866532368,13336489201424][i]?).getD 0,13336489201424⟩

theorem paidSlope7_16_4_16_162_7:Paid7 priceSlope7_16_4_16_162_7 6 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,3799999,2400000⟩,⟨17466668,1266666,4933333⟩,⟨20000002,2314285,0⟩,⟨24533337,1666666,1200000⟩,⟨29949996,1250000,2450000⟩]) Kq

theorem coverSlope7_16_4_16_162_7:priceSlope7_16_4_16_162_7.cover7 (dues7 7) 6 10000000 16 120999991=true:=
 by decide+kernel

theorem billSlope7_16_4_16_162_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  100*1127375+162*132162*16≤100*(∑i,(16-μ i))+162*n+162*16*(1091-h):=
 billSlope7 (b:=16) (γ:=162) (G:=1127375) paidSlope7_16_4_16_162_7 coverSlope7_16_4_16_162_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_16_164_4:Rate:=
 ⟨5435294,2635294,964705,16399999,
  fun i=>([0,2160010000000,4245460659711,6718333691974,8957778310329,11191494267791,13436667686847,15576675126056,17915556672631,20078836033680,22324546677700,24588601929376,26729445802136][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6718333691974,8957778310329,11191494267791,13436667686847,15676112002303,17915556672631,20155001378821,22394445997176,24633890364605,26873335373694][i]?).getD 0,26873335373694⟩

theorem paidSlope7_16_4_16_164_4:Paid7 priceSlope7_16_4_16_164_4 12 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,5000000,1399999⟩,⟨16467602,1766197,4633802⟩,⟨19999997,2332845,70081⟩,⟨24733333,1666666,1399999⟩,⟨30799992,1200000,2799999⟩,⟨32707691,1261538,0⟩,⟨37633917,1083291,150631⟩,⟨41576490,964705,0⟩,⟨45996310,863157,0⟩,⟨50488519,780952,0⟩,⟨54512546,713043,0⟩]) Kq

theorem coverSlope7_16_4_16_164_4:priceSlope7_16_4_16_164_4.cover7 (dues7 4) 12 10000000 16 145599972=true:=
 by decide+kernel

theorem billSlope7_16_4_16_164_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤12)
  (hv:∀i j,j≤12→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  100*1129482+164*132162*16≤100*(∑i,(16-μ i))+164*n+164*16*(1091-h):=
 billSlope7 (b:=16) (γ:=164) (G:=1129482) paidSlope7_16_4_16_164_4 coverSlope7_16_4_16_164_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_16_164_5:Rate:=
 ⟨5090690,2363964,1272672,16363362,
  fun i=>([0,2160010000000,4171665192502,6684419685762,8934210568019,11177557615503,13420904893884,15551391041920,17939819600992,20132845782624,22355115202801][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6684419685762,8934210568019,11177557615503,13420904893884,15618630253781,17939819600992,20132845782624,22355115461903][i]?).getD 0,22355115461903⟩

theorem paidSlope7_16_4_16_164_5:Paid7 priceSlope7_16_4_16_164_5 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3636636,2726726⟩,⟨17454652,1272672,5090690⟩,⟨19999995,2121121,1515515⟩,⟨24688505,1674859,1289623⟩,⟨30000000,1272672,2363964⟩,⟨32670910,1258720,0⟩,⟨37636048,1090890,0⟩,⟨41860746,962550,0⟩,⟨47029428,833333,530029⟩]) Kq

theorem coverSlope7_16_4_16_164_5:priceSlope7_16_4_16_164_5.cover7 (dues7 5) 10 10000000 16 136726098=true:=
 by decide+kernel

theorem billSlope7_16_4_16_164_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  100*1129482+164*132162*16≤100*(∑i,(16-μ i))+164*n+164*16*(1091-h):=
 billSlope7 (b:=16) (γ:=164) (G:=1129482) paidSlope7_16_4_16_164_5 coverSlope7_16_4_16_164_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_16_164_6:Rate:=
 ⟨5376790,2576790,1023209,16399999,
  fun i=>([0,2160009783999,4177808459711,6694559712169,8943026945442,11191494267791,13499120453964,15576675126056,17886053993412][i]?).getD 0,
  fun _ i=>([0,2160009783999,4320019567998,6694559712169,8943026945442,11191494267791,13499120453964,15659130237963,17886053993412][i]?).getD 0,17886053993412⟩

theorem paidSlope7_16_4_16_164_6:Paid7 priceSlope7_16_4_16_164_6 8 178305 132162:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨9999998,3600000,2799999⟩,⟨17731218,1200000,5068777⟩,⟨19999996,2133333,1466666⟩,⟨24733333,1666666,1399999⟩,⟨28945446,1490909,0⟩,⟨32707691,1261538,0⟩,⟨38475066,1023209,1051860⟩]) Kq

theorem coverSlope7_16_4_16_164_6:priceSlope7_16_4_16_164_6.cover7 (dues7 6) 8 10000000 16 131999975=true:=
 by decide+kernel

theorem billSlope7_16_4_16_164_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  100*1129482+164*132162*16≤100*(∑i,(16-μ i))+164*n+164*16*(1091-h):=
 billSlope7 (b:=16) (γ:=164) (G:=1129482) paidSlope7_16_4_16_164_6 coverSlope7_16_4_16_164_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_4_16_164_7:Rate:=
 ⟨6399999,3600000,0,16399999,
  fun i=>([0,2160010000000,4177808721855,6688505259711,8958519215576,11191495054223,13436668473279][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6688505259711,8958519215576,11191495054223,13436668473279][i]?).getD 0,13436668473279⟩

theorem paidSlope7_16_4_16_164_7:Paid7 priceSlope7_16_4_16_164_7 6 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,3600000,2799999⟩,⟨17599998,1200000,5199999⟩,⟨19999997,2342857,0⟩,⟨24733336,1666666,1399999⟩,⟨30799995,1200000,2799999⟩]) Kq

theorem coverSlope7_16_4_16_164_7:priceSlope7_16_4_16_164_7.cover7 (dues7 7) 6 10000000 16 121999986=true:=
 by decide+kernel

theorem billSlope7_16_4_16_164_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  100*1129482+164*132162*16≤100*(∑i,(16-μ i))+164*n+164*16*(1091-h):=
 billSlope7 (b:=16) (γ:=164) (G:=1129482) paidSlope7_16_4_16_164_7 coverSlope7_16_4_16_164_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_5_13_160_4:Rate:=
 ⟨6153846,3692307,0,15999999,
  fun i=>([0,2126778894153,4088770219182,6556297403280,8769901285297,10948700378777,13154852029406,15220365750420,17530620278368,19659933578112,21801292542868,24012711350592,26107579101984][i]?).getD 0,
  fun _ i=>([0,2126778894153,4253557788306,6556297403280,8769901285297,10948700378777,13154852029406,15326198688577,17539802570594,19718601664074,21924753314703,24103552408183,26309704058812][i]?).getD 0,26309704058812⟩

theorem paidSlope7_16_5_13_160_4:Paid7 priceSlope7_16_5_13_160_4 12 178305 132162:=
 checked7 (rows:=[⟨0,0,9846153⟩,⟨9846154,3692307,2461538⟩,⟨17230769,1230769,4923076⟩,⟨19692306,2051282,1641025⟩,⟨24205132,1641025,1230769⟩,⟨29538462,1230769,2461538⟩,⟨32000001,1230769,0⟩,⟨36758989,1066666,0⟩,⟨40832592,941176,0⟩,⟨44955472,842105,0⟩,⟨49348023,761904,0⟩,⟨53297664,695652,0⟩]) Kq

theorem coverSlope7_16_5_13_160_4:priceSlope7_16_5_13_160_4.cover7 (dues7 4) 12 10000000 13 113230761=true:=
 by decide+kernel

theorem billSlope7_16_5_13_160_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤12)
  (hv:∀i j,j≤12→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  100*333092+160*132162*16≤100*(∑i,(13-μ i))+160*n+160*16*(1091-h):=
 billSlope7 (b:=16) (γ:=160) (G:=333092) paidSlope7_16_5_13_160_4 coverSlope7_16_5_13_160_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_5_13_160_5:Rate:=
 ⟨4565971,2565971,1434028,15999999,
  fun i=>([0,2160010000000,4110737211388,6614433632547,8846768473279,11010221566449,13297748755580,15394636460180,17693536611938,19910118830976,22037118595988,24307970780780][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6614433632547,8846768473279,11010221566449,13297748755580,15461202105826,17693536946558,19912182388127,22144517228859,24307970780780][i]?).getD 0,24307970780780⟩

theorem paidSlope7_16_5_13_160_5:Paid7 priceSlope7_16_5_13_160_5 11 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3999999,2000000⟩,⟨17131940,1434028,4565971⟩,⟨19999995,2000000,1999999⟩,⟨24310489,1689511,794393⟩,⟨28727270,1454545,0⟩,⟨32664791,1230769,0⟩,⟨38354263,1005317,920242⟩,⟨41786973,941176,0⟩,⟨45855077,842105,0⟩,⟨52291195,714285,1000000⟩]) Kq

theorem coverSlope7_16_5_13_160_5:priceSlope7_16_5_13_160_5.cover7 (dues7 5) 11 10000000 13 105434008=true:=
 by decide+kernel

theorem billSlope7_16_5_13_160_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  100*333092+160*132162*16≤100*(∑i,(13-μ i))+160*n+160*16*(1091-h):=
 billSlope7 (b:=16) (γ:=160) (G:=333092) paidSlope7_16_5_13_160_5 coverSlope7_16_5_13_160_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_5_13_160_6:Rate:=
 ⟨7126420,1747159,0,15999999,
  fun i=>([0,1916701937579,3949897350296,6222306983097,8324483482869,10572959282230,12687551346367,14802143002679,16916736082892,19031326736903][i]?).getD 0,
  fun _ i=>([0,1916701937579,3949897350296,6222306983097,8324483482869,10572959282230,12687551346367,14802143002679,16916736082892,19031326736903][i]?).getD 0,19031327950730⟩

theorem paidSlope7_16_5_13_160_6:Paid7 priceSlope7_16_5_13_160_6 9 178305 132162:=
 checked7 (rows:=[⟨0,0,8873579⟩,⟨8873580,1747159,5379260⟩,⟨16582388,582386,6544033⟩,⟨19632103,1747159,1884941⟩,⟨25576261,1167271,3624606⟩,⟨29044553,1182903,1776155⟩,⟨36905817,802584,3113495⟩,⟨50234400,349431,5379260⟩,⟨47198528,639608,2649159⟩]) Kq

theorem coverSlope7_16_5_13_160_6:priceSlope7_16_5_13_160_6.cover7 (dues7 6) 9 10000000 13 97747153=true:=
 by decide+kernel

theorem billSlope7_16_5_13_160_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  100*333092+160*132162*16≤100*(∑i,(13-μ i))+160*n+160*16*(1091-h):=
 billSlope7 (b:=16) (γ:=160) (G:=333092) paidSlope7_16_5_13_160_6 coverSlope7_16_5_13_160_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_5_13_160_7:Rate:=
 ⟨7070564,1858871,0,15999999,
  fun i=>([0,2056797195241,3957872972680,6343776037605,8400572907711,10572959242558,12687551209424,14802142987312][i]?).getD 0,
  fun _ i=>([0,2056797195241,4113594390482,6343776037605,8400573232846,10572959242558,12687552075210,14802142987312][i]?).getD 0,14802143943048⟩

theorem paidSlope7_16_5_13_160_7:Paid7 priceSlope7_16_5_13_160_7 7 178305 132162:=
 checked7 (rows:=[⟨2774642,0,6154793⟩,⟨8929436,1858871,5211692⟩,⟨18836374,619623,4234193⟩,⟨18232363,2232358,373487⟩,⟨26440265,1059801,3891158⟩,⟨34733208,619623,5211692⟩,⟨38013974,740306,3369032⟩]) Kq

theorem coverSlope7_16_5_13_160_7:priceSlope7_16_5_13_160_7.cover7 (dues7 7) 7 10000000 13 88929430=true:=
 by decide+kernel

theorem billSlope7_16_5_13_160_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  100*333092+160*132162*16≤100*(∑i,(13-μ i))+160*n+160*16*(1091-h):=
 billSlope7 (b:=16) (γ:=160) (G:=333092) paidSlope7_16_5_13_160_7 coverSlope7_16_5_13_160_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_6_16_160_4:Rate:=
 ⟨5058823,3058823,941176,16000000,
  fun i=>([0,2160010000000,4159060475712,6635076201705,8846768414056,11006777918205,13270152471928,15341353332884,17611277792864,19780920636288,21907920401300,24180692963648,26333257823008][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6635076201705,8846768414056,11006778414056,13270152471928,15481844615761,17693536828112,19905228673633,22116920885984,24328613029817,26540305242168][i]?).getD 0,26540305242168⟩

theorem paidSlope7_16_6_16_160_4:Paid7 priceSlope7_16_6_16_160_4 12 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,5000000,1000000⟩,⟨16348288,1825854,4174145⟩,⟨20000000,1999999,2000000⟩,⟨24318361,1681633,865301⟩,⟨29223374,1355324,1091432⟩,⟨32461532,1230769,0⟩,⟨37066673,1066666,0⟩,⟨41294121,941176,0⟩,⟨45362225,842105,0⟩,⟨49988822,761904,0⟩,⟨54158560,695652,0⟩]) Kq

theorem coverSlope7_16_6_16_160_4:priceSlope7_16_6_16_160_4.cover7 (dues7 4) 12 10000000 16 143999972=true:=
 by decide+kernel

theorem billSlope7_16_6_16_160_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤12)
  (hv:∀i j,j≤12→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  100*1119524+160*132162*16≤100*(∑i,(16-μ i))+160*n+160*16*(1091-h):=
 billSlope7 (b:=16) (γ:=160) (G:=1119524) paidSlope7_16_6_16_160_4 coverSlope7_16_6_16_160_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_6_16_160_5:Rate:=
 ⟨4565971,2565971,1434028,16000000,
  fun i=>([0,2160010000000,4159060475712,6614433632547,8846768473279,11010221566449,13297748755580,15394636460180,17693536611938,19910118830976,22037118595988,24307970780780][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6614433632547,8846768473279,11010221566449,13297748755580,15461202105826,17693536946558,19912182388127,22144517228859,24307970780780][i]?).getD 0,24307970780780⟩

theorem paidSlope7_16_6_16_160_5:Paid7 priceSlope7_16_6_16_160_5 11 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,5000000,1000000⟩,⟨17131940,1434028,4565971⟩,⟨19999995,2000000,1999999⟩,⟨24310489,1689511,794393⟩,⟨28727270,1454545,0⟩,⟨32664791,1230769,0⟩,⟨38354263,1005317,920242⟩,⟨41786973,941176,0⟩,⟨45855077,842105,0⟩,⟨52291195,714285,1000000⟩]) Kq

theorem coverSlope7_16_6_16_160_5:priceSlope7_16_6_16_160_5.cover7 (dues7 5) 11 10000000 16 135434002=true:=
 by decide+kernel

theorem billSlope7_16_6_16_160_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  100*1119524+160*132162*16≤100*(∑i,(16-μ i))+160*n+160*16*(1091-h):=
 billSlope7 (b:=16) (γ:=160) (G:=1119524) paidSlope7_16_6_16_160_5 coverSlope7_16_6_16_160_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_6_16_160_6:Rate:=
 ⟨4750000,2749999,1250000,16000000,
  fun i=>([0,2160010000000,4320019665680,6609129504294,8846769259711,11015109716201,13240860201424,15346396459156,17659339798112,19861879354240,21988879381396][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6609129504294,8846769259711,11015109716201,13240860201424,15455898764005,17693538519422,19861879354240,22087629461135][i]?).getD 0,22087629461135⟩

theorem paidSlope7_16_6_16_160_6:Paid7 priceSlope7_16_6_16_160_6 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2751881,4496236⟩,⟨17333333,1333333,4666666⟩,⟨19999998,2000000,1999999⟩,⟨24299308,1700692,693769⟩,⟨29749996,1250000,2250000⟩,⟨32480770,1230769,0⟩,⟨37250015,1066666,0⟩,⟨41602954,941176,0⟩,⟨45671059,842105,0⟩]) Kq

theorem coverSlope7_16_6_16_160_6:priceSlope7_16_6_16_160_6.cover7 (dues7 6) 10 10000000 16 129999990=true:=
 by decide+kernel

theorem billSlope7_16_6_16_160_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  100*1119524+160*132162*16≤100*(∑i,(16-μ i))+160*n+160*16*(1091-h):=
 billSlope7 (b:=16) (γ:=160) (G:=1119524) paidSlope7_16_6_16_160_6 coverSlope7_16_6_16_160_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_16_6_16_160_7:Rate:=
 ⟨6000000,3999999,0,15999999,
  fun i=>([0,2160010000000,4110737735676,6609129504294,8846769259711,11006779228925,13297750328444,15341355167892,17611279890016][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6609129504294,8846769259711,11006779259711,13297750328444,15457760328444,17693538519422][i]?).getD 0,17693538519422⟩

theorem paidSlope7_16_6_16_160_7:Paid7 priceSlope7_16_6_16_160_7 8 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,3999999,2000000⟩,⟨17333333,1333333,4666666⟩,⟨19999998,2000000,1999999⟩,⟨24318366,1681633,865301⟩,⟨28727276,1454545,0⟩,⟨32461539,1230769,0⟩,⟨37066681,1066666,0⟩]) Kq

theorem coverSlope7_16_6_16_160_7:priceSlope7_16_6_16_160_7.cover7 (dues7 7) 8 10000000 16 119999991=true:=
 by decide+kernel

theorem billSlope7_16_6_16_160_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  100*1119524+160*132162*16≤100*(∑i,(16-μ i))+160*n+160*16*(1091-h):=
 billSlope7 (b:=16) (γ:=160) (G:=1119524) paidSlope7_16_6_16_160_7 coverSlope7_16_6_16_160_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_0_17_200_4:Rate:=
 ⟨6018222,3981777,0,16018222,
  fun i=>([0,2160010000000,4207760799684,6612745431831,8851154323271,11011164090070,13249572959614,15349871090376,17625365912560,19794494434944][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6612745431831,8851154323271,11011164323271,13249572959614,15463899755102,17702308646542,19862318646542][i]?).getD 0,19862318646542⟩

theorem paidSlope7_17_0_17_200_4:Paid7 priceSlope7_17_0_17_200_4 9 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨12036444,3981777,0⟩,⟨17345480,1327259,4690963⟩,⟨19999998,2006074,1975703⟩,⟨24346493,1671731,972638⟩,⟨29768218,1250000,2268222⟩,⟨32464359,1232170,0⟩,⟨37086112,1067881,0⟩,⟨41306988,942248,0⟩]) Kq

theorem coverSlope7_17_0_17_200_4:priceSlope7_17_0_17_200_4.cover7 (dues7 4) 9 10000000 17 154072875=true:=
 by decide+kernel

theorem billSlope7_17_0_17_200_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*17≤n):
  100*1205896+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1205896) paidSlope7_17_0_17_200_4 coverSlope7_17_0_17_200_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_0_17_200_5:Rate:=
 ⟨2651102,2896211,2226343,14877445,
  fun i=>([0,2160010000000,3953679525040,6413702901426,8640039203448,10650663312872,12960058600341,15100389240104][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6480030000000,8640040000000,10800050000000,12960060000000,15120070000000][i]?).getD 0,15120070000000⟩

theorem paidSlope7_17_0_17_200_5:Paid7 priceSlope7_17_0_17_200_5 7 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10081702,4959148,0⟩,⟨15547312,2226343,2651102⟩,⟨20100993,2125349,0⟩,⟨23961098,1653049,0⟩,⟨29603784,1250000,1127445⟩,⟨33370778,1144418,0⟩]) Kq

theorem coverSlope7_17_0_17_200_5:priceSlope7_17_0_17_200_5.cover7 (dues7 5) 7 10000000 17 141736114=true:=
 by decide+kernel

theorem billSlope7_17_0_17_200_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*17≤n):
  100*1205896+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1205896) paidSlope7_17_0_17_200_5 coverSlope7_17_0_17_200_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_0_17_200_6:Rate:=
 ⟨6778250,1610874,805437,17583685,
  fun i=>([0,2160010000000,4376286847852,6923395764582,9247753412816,11619474812824][i]?).getD 0,
  fun _ i=>([0,2160010000000,4376286847852,6923395764582,9247753412816,11619474812824][i]?).getD 0,11619474884850⟩

theorem paidSlope7_17_0_17_200_6:Paid7 priceSlope7_17_0_17_200_6 5 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2416311,5167376⟩,⟨18389122,805437,6778250⟩,⟨20083688,2499999,83688⟩,⟨31945622,805437,5167376⟩]) Kq

theorem coverSlope7_17_0_17_200_6:priceSlope7_17_0_17_200_6.cover7 (dues7 6) 5 10000000 17 147918415=true:=
 by decide+kernel

theorem billSlope7_17_0_17_200_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*17≤n):
  100*1205896+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1205896) paidSlope7_17_0_17_200_6 coverSlope7_17_0_17_200_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_0_17_200_7:Rate:=
 ⟨6453147,1773426,886713,17339859,
  fun i=>([0,2160009783999,4335402780756,6875011276551][i]?).getD 0,
  fun _ i=>([0,2160009783999,4335402780756,6875011276551][i]?).getD 0,6875011335474⟩

theorem paidSlope7_17_0_17_200_7:Paid7 priceSlope7_17_0_17_200_7 3 178305 132162:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨10000000,2660139,4679720⟩,⟨18226572,886713,6453147⟩]) Kq

theorem coverSlope7_17_0_17_200_7:priceSlope7_17_0_17_200_7.cover7 (dues7 7) 3 10000000 17 136699292=true:=
 by decide+kernel

theorem billSlope7_17_0_17_200_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*17≤n):
  100*1205896+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1205896) paidSlope7_17_0_17_200_7 coverSlope7_17_0_17_200_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_1_17_200_4:Rate:=
 ⟨4797065,3353301,924816,15721882,
  fun i=>([0,2160010000000,4064102941384,6553938981942,8779840303639,10867255490538,13107878159594,15211384911788,17396285567152,19573781836032,21655147562044][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6553938981942,8779840303639,10939850303639,13107878159594,15333779285581,17559680607278,19719690607278,21887718463233][i]?).getD 0,21887718463233⟩

theorem paidSlope7_17_1_17_200_4:Paid7 priceSlope7_17_1_17_200_4 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,4278117,1443764⟩,⟨17147918,1426039,4295842⟩,⟨19999995,1907294,2370823⟩,⟨24055214,1666666,721882⟩,⟨29471873,1250000,1971882⟩,⟨32418752,1209375,0⟩,⟨36770008,1048125,0⟩,⟨41097807,924816,0⟩,⟨45062161,827467,0⟩]) Kq

theorem coverSlope7_17_1_17_200_4:priceSlope7_17_1_17_200_4.cover7 (dues7 4) 10 10000000 17 152887498=true:=
 by decide+kernel

theorem billSlope7_17_1_17_200_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*17≤n):
  100*1195731+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1195731) paidSlope7_17_1_17_200_4 coverSlope7_17_1_17_200_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_1_17_200_5:Rate:=
 ⟨3930376,2565140,1752241,15682618,
  fun i=>([0,2160010000000,4122499461580,6602037353358,8770391552919,10884183249064,13220763968462,15336136776380,17540782915578][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6602037353358,8770391552919,10930401552919,13220763968462,15380773968462,17540783968462][i]?).getD 0,17540783968462⟩

theorem paidSlope7_17_1_17_200_5:Paid7 priceSlope7_17_1_17_200_5 8 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10455076,5227539,0⟩,⟨14999998,2499999,3182618⟩,⟨19999995,1894206,2423175⟩,⟨23949826,1742513,0⟩,⟨29934866,1249999,1932618⟩,⟨32958590,1206355,0⟩,⟨38117465,1000000,682618⟩]) Kq

theorem coverSlope7_17_1_17_200_5:priceSlope7_17_1_17_200_5.cover7 (dues7 5) 8 10000000 17 144482689=true:=
 by decide+kernel

theorem billSlope7_17_1_17_200_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*17≤n):
  100*1195731+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1195731) paidSlope7_17_1_17_200_5 coverSlope7_17_1_17_200_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_1_17_200_6:Rate:=
 ⟨7918265,2081734,0,17918264,
  fun i=>([0,2160010000000,4432388574346,7062904672442,9427812352192,11840567949763,14208681552470][i]?).getD 0,
  fun _ i=>([0,2160010000000,4432388574346,7062904672442,9427812352192,11840567949763,14208681552470][i]?).getD 0,14208681640608⟩

theorem paidSlope7_17_1_17_200_6:Paid7 priceSlope7_17_1_17_200_6 6 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2081734,5836530⟩,⟨15836531,2081734,5836530⟩,⟨20478016,2559752,0⟩,⟨29610222,1186863,4357675⟩,⟨38897420,693911,5836530⟩]) Kq

theorem coverSlope7_17_1_17_200_6:priceSlope7_17_1_17_200_6.cover7 (dues7 6) 6 10000000 17 149591314=true:=
 by decide+kernel

theorem billSlope7_17_1_17_200_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*17≤n):
  100*1195731+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1195731) paidSlope7_17_1_17_200_6 coverSlope7_17_1_17_200_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_1_17_200_7:Rate:=
 ⟨6431917,1734693,916694,17348609,
  fun i=>([0,2160010000000,4336869822647,6878480466037,9171307261202][i]?).getD 0,
  fun _ i=>([0,2160010000000,4336869822647,6878480466037,9171307261202][i]?).getD 0,9171307450632⟩

theorem paidSlope7_17_1_17_200_7:Paid7 priceSlope7_17_1_17_200_7 4 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2651388,4697223⟩,⟨18166608,916694,6431917⟩,⟨19999996,2449537,201850⟩]) Kq

theorem coverSlope7_17_1_17_200_7:priceSlope7_17_1_17_200_7.cover7 (dues7 7) 4 10000000 17 136743037=true:=
 by decide+kernel

theorem billSlope7_17_1_17_200_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*17≤n):
  100*1195731+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1195731) paidSlope7_17_1_17_200_7 coverSlope7_17_1_17_200_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_2_17_200_4:Rate:=
 ⟨6477794,3522205,0,16477794,
  fun i=>([0,2160010000000,4190853231865,6703943144094,8961748974588,11149764075557,13477676689421,15638130599592,17923497534197,20136777787680,22378830261392,24619539153344][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6703943144094,8961748974588,11149764075557,13477676689421,15665692118682,17923497949176,20181619833515,22439425664009,24627441093270][i]?).getD 0,24627441093270⟩

theorem paidSlope7_17_2_17_200_4:Paid7 priceSlope7_17_2_17_200_4 11 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,3522205,2955589⟩,⟨17651863,1174068,5303726⟩,⟨20000003,2159264,1362940⟩,⟨28259317,1174068,2955589⟩,⟨30908947,1204664,2772013⟩,⟨32815416,1267522,0⟩,⟨46048999,704441,2955589⟩,⟨41631378,969282,0⟩,⟨46017578,867252,0⟩,⟨50401121,784656,0⟩]) Kq

theorem coverSlope7_17_2_17_200_4:priceSlope7_17_2_17_200_4.cover7 (dues7 4) 11 10000000 17 155911163=true:=
 by decide+kernel

theorem billSlope7_17_2_17_200_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*17≤n):
  100*1188825+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1188825) paidSlope7_17_2_17_200_4 coverSlope7_17_2_17_200_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_2_17_200_5:Rate:=
 ⟨3553601,2951076,1747661,15301261,
  fun i=>([0,2160009783999,3993574745312,6480029393437,8678620356778,10693227662048,13037221457186,15164414638000,17261867738816,19482701162400][i]?).getD 0,
  fun _ i=>([0,2160009783999,4320019567998,6480029393437,8678620356778,10838630140777,13037221457186,15197231241185,17357241025184,19517250850623][i]?).getD 0,19517250850623⟩

theorem paidSlope7_17_2_17_200_5:Paid7 priceSlope7_17_2_17_200_5 9 178305 132162:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨10000000,4698737,602524⟩,⟨16504676,1747661,3553601⟩,⟨20000000,1767087,2931650⟩,⟨23648642,1700140,0⟩,⟨29548936,1249999,1551262⟩,⟨32924680,1177020,0⟩,⟨37048922,1020084,0⟩,⟨41648481,900074,0⟩]) Kq

theorem coverSlope7_17_2_17_200_5:priceSlope7_17_2_17_200_5.cover7 (dues7 5) 9 10000000 17 142952698=true:=
 by decide+kernel

theorem billSlope7_17_2_17_200_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*17≤n):
  100*1188825+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1188825) paidSlope7_17_2_17_200_5 coverSlope7_17_2_17_200_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_2_17_200_6:Rate:=
 ⟨7224353,1387823,693911,17918262,
  fun i=>([0,2160010000000,4432388050058,6989789469045,9421558828176,11840566639043,14208679979606,16576793277263][i]?).getD 0,
  fun _ i=>([0,2160010000000,4432388050058,6989789469045,9421558828176,11840566639043,14208679979606,16576793277263][i]?).getD 0,16576793397108⟩

theorem paidSlope7_17_2_17_200_6:Paid7 priceSlope7_17_2_17_200_6 7 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2081734,5836530⟩,⟨18612175,693911,7224353⟩,⟨23346120,2081734,0⟩,⟨29610217,1186863,4357675⟩,⟨38897414,693911,5836530⟩,⟨42571531,829062,3772951⟩]) Kq

theorem coverSlope7_17_2_17_200_6:priceSlope7_17_2_17_200_6.cover7 (dues7 6) 7 10000000 17 149591298=true:=
 by decide+kernel

theorem billSlope7_17_2_17_200_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*17≤n):
  100*1188825+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1188825) paidSlope7_17_2_17_200_6 coverSlope7_17_2_17_200_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_2_17_200_7:Rate:=
 ⟨6778250,1610874,805437,17583685,
  fun i=>([0,2160010000000,4376286847852,6923395764582,9235073927624,11619474812824][i]?).getD 0,
  fun _ i=>([0,2160010000000,4376286847852,6923395764582,9235073927624,11619474812824][i]?).getD 0,11619474884850⟩

theorem paidSlope7_17_2_17_200_7:Paid7 priceSlope7_17_2_17_200_7 5 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2416311,5167376⟩,⟨18389122,805437,6778250⟩,⟨20334752,2416311,334752⟩,⟨31945622,805437,5167376⟩]) Kq

theorem coverSlope7_17_2_17_200_7:priceSlope7_17_2_17_200_7.cover7 (dues7 7) 5 10000000 17 137918415=true:=
 by decide+kernel

theorem billSlope7_17_2_17_200_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*17≤n):
  100*1188825+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1188825) paidSlope7_17_2_17_200_7 coverSlope7_17_2_17_200_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_3_17_200_4:Rate:=
 ⟨6250000,3749999,0,16250000,
  fun i=>([0,2160010000000,4271648069736,6680198256049,8906930994018,11133663831712,13360396713568,15458183951424,17804536089648,19967119853472,22141937663564,24387909704604,26515510698184][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6680198256049,8906930994018,11133663831712,13360396713568,15587129250067,17813862087761,20040594969617,22267327707586,24494060545280,26720793427136][i]?).getD 0,26720793427136⟩

theorem paidSlope7_17_3_17_200_4:Paid7 priceSlope7_17_3_17_200_4 12 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10833333,5416666,0⟩,⟨16685363,1657318,4592681⟩,⟨20000000,2083333,1666666⟩,⟨24551555,1698445,963992⟩,⟨29999997,1250000,2500000⟩,⟨32499996,1250000,0⟩,⟨37333338,1083333,0⟩,⟨41470596,955882,0⟩,⟨45657896,855263,0⟩,⟨50119071,773809,0⟩,⟨54130480,706521,0⟩]) Kq

theorem coverSlope7_17_3_17_200_4:priceSlope7_17_3_17_200_4.cover7 (dues7 4) 12 10000000 17 154999987=true:=
 by decide+kernel

theorem billSlope7_17_3_17_200_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤12)
  (hv:∀i j,j≤12→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*17≤n):
  100*1176389+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1176389) paidSlope7_17_3_17_200_4 coverSlope7_17_3_17_200_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_3_17_200_5:Rate:=
 ⟨5090690,2363964,1272672,16363362,
  fun i=>([0,2160010000000,4297484510320,6710452410699,8934210568019,11173976423283,13420904893884,15551391041920,17939819600992,20132845782624,22355115202801][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6710452410699,8934210568019,11173976423283,13420904893884,15644662978718,17939819600992,20132845782624,22355115461903][i]?).getD 0,22355115461903⟩

theorem paidSlope7_17_3_17_200_5:Paid7 priceSlope7_17_3_17_200_5 10 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨12726724,3636636,0⟩,⟨16466374,1766811,4596551⟩,⟨19999995,2121121,1515515⟩,⟨24696695,1666666,1363363⟩,⟨30000000,1272672,2363964⟩,⟨32670910,1258720,0⟩,⟨37636048,1090890,0⟩,⟨41860746,962550,0⟩,⟨47029428,833333,530029⟩]) Kq

theorem coverSlope7_17_3_17_200_5:priceSlope7_17_3_17_200_5.cover7 (dues7 5) 10 10000000 17 146726096=true:=
 by decide+kernel

theorem billSlope7_17_3_17_200_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*17≤n):
  100*1176389+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1176389) paidSlope7_17_3_17_200_5 coverSlope7_17_3_17_200_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_3_17_200_6:Rate:=
 ⟨8031054,1968945,0,18031053,
  fun i=>([0,2160010000000,4451300808288,7081325146344,9461660277462,11915100057589,14298120269502,16681140120777,19064160156108][i]?).getD 0,
  fun _ i=>([0,2160010000000,4451300808288,7081325146344,9461660277462,11915100057589,14298120269502,16681140120777,19064160156108][i]?).getD 0,19064160322674⟩

theorem paidSlope7_17_3_17_200_6:Paid7 priceSlope7_17_3_17_200_6 8 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,1968945,6062108⟩,⟨16062109,1968945,6062108⟩,⟨20531058,2499999,531054⟩,⟨28822938,1315445,4084717⟩,⟨32731490,1333062,2001622⟩,⟨41590668,904465,3508725⟩,⟨56611168,393789,6062108⟩]) Kq

theorem coverSlope7_17_3_17_200_6:priceSlope7_17_3_17_200_6.cover7 (dues7 6) 8 10000000 17 150155259=true:=
 by decide+kernel

theorem billSlope7_17_3_17_200_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*17≤n):
  100*1176389+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1176389) paidSlope7_17_3_17_200_6 coverSlope7_17_3_17_200_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_3_17_200_7:Rate:=
 ⟨7918265,2081734,0,17918265,
  fun i=>([0,2368113514281,4736227146754,7104340991265,9407730794137,11840567949763,14208681552470][i]?).getD 0,
  fun _ i=>([0,2368113514281,4736227146754,7104340991265,9472454505546,11840568138019,14208681982530][i]?).getD 0,14208682433580⟩

theorem paidSlope7_17_3_17_200_7:Paid7 priceSlope7_17_3_17_200_7 6 178305 132162:=
 checked7 (rows:=[⟨4509974,0,5490025⟩,⟨10000000,269698,9460602⟩,⟨21094694,693911,4741837⟩,⟨20418263,2500000,418265⟩,⟨29610222,1186863,4357675⟩,⟨38897420,693911,5836530⟩]) Kq

theorem coverSlope7_17_3_17_200_7:priceSlope7_17_3_17_200_7.cover7 (dues7 7) 6 10000000 17 139591315=true:=
 by decide+kernel

theorem billSlope7_17_3_17_200_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*17≤n):
  100*1176389+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1176389) paidSlope7_17_3_17_200_7 coverSlope7_17_3_17_200_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_4_17_200_4:Rate:=
 ⟨6535979,3464020,0,16535979,
  fun i=>([0,2160010000000,4346823561572,6715489375494,8975751000888,11174477300927,13505812113427,15684094056792,18022574986702,20180113721856,22439339353224,24678703587732,26831890065752,29130650589640][i]?).getD 0,
  fun _ i=>([0,2160010000000,4346823561572,6715489375494,8975751000888,11174477300927,13505812113427,15691240376382,18022574986702,20221301488921,22481563114315,24738064362196,27011624226854,29197052489809][i]?).getD 0,29197052489809⟩

theorem paidSlope7_17_4_17_200_4:Paid7 priceSlope7_17_4_17_200_4 13 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨11023985,5511993,0⟩,⟨17690653,1154673,5381306⟩,⟨20000003,2178659,1285360⟩,⟨28453267,1154673,3071959⟩,⟨31525227,1154673,3071959⟩,⟨32895975,1271998,0⟩,⟨37724762,1096228,92558⟩,⟨41672475,972704,0⟩,⟨46109466,870314,0⟩,⟨50473143,787427,0⟩,⟨54509903,718955,0⟩,⟨59103328,661439,0⟩]) Kq

theorem coverSlope7_17_4_17_200_4:priceSlope7_17_4_17_200_4.cover7 (dues7 4) 13 10000000 17 156143903=true:=
 by decide+kernel

theorem billSlope7_17_4_17_200_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤13)
  (hv:∀i j,j≤13→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*17≤n):
  100*1170294+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1170294) paidSlope7_17_4_17_200_4 coverSlope7_17_4_17_200_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_4_17_200_5:Rate:=
 ⟨4541640,2561447,1448456,15990096,
  fun i=>([0,2160010000000,4109077052764,6613055209256,8844386030405,10995501984288,13292764279692,15393992091020,17688771916688,19906680147344,22030740378304,24301827781564][i]?).getD 0,
  fun _ i=>([0,2160010000000,4320020000000,6613055209256,8844386030405,11004396030405,13292764279692,15457441239661,17688772060810,19906680147344,22137150310097,24301827781564][i]?).getD 0,24301827781564⟩

theorem paidSlope7_17_4_17_200_5:Paid7 priceSlope7_17_4_17_200_5 11 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,4009903,1980192⟩,⟨17103086,1448456,4541640⟩,⟨20000002,1996698,2013205⟩,⟨24323433,1666666,990096⟩,⟨28721868,1453645,0⟩,⟨32678468,1230007,0⟩,⟨38428643,1000000,990096⟩,⟨41795018,940593,0⟩,⟨45854386,841584,0⟩,⟨52275922,714285,990096⟩]) Kq

theorem coverSlope7_17_4_17_200_5:priceSlope7_17_4_17_200_5.cover7 (dues7 5) 11 10000000 17 145408828=true:=
 by decide+kernel

theorem billSlope7_17_4_17_200_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*17≤n):
  100*1170294+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1170294) paidSlope7_17_4_17_200_5 coverSlope7_17_4_17_200_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_4_17_200_6:Rate:=
 ⟨8031054,1968945,0,18031053,
  fun i=>([0,2160010000000,4451300808288,7012171813911,9487157016384,11915100057589,14298120269502,16681140120777,19064160156108,21447180196086][i]?).getD 0,
  fun _ i=>([0,2160010000000,4451300808288,7012171813911,9487157016384,11915100057589,14298120269502,16681140120777,19064160156108,21447180196086][i]?).getD 0,21447180349260⟩

theorem paidSlope7_17_4_17_200_6:Paid7 priceSlope7_17_4_17_200_6 9 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,1968945,6062108⟩,⟨18687368,656315,7374739⟩,⟨20606922,2575864,0⟩,⟨28822938,1315445,4084717⟩,⟨32731490,1333062,2001622⟩,⟨41590668,904465,3508725⟩,⟨56611168,393789,6062108⟩,⟨53189929,720801,2985446⟩]) Kq

theorem coverSlope7_17_4_17_200_6:priceSlope7_17_4_17_200_6.cover7 (dues7 6) 9 10000000 17 150155259=true:=
 by decide+kernel

theorem billSlope7_17_4_17_200_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*17≤n):
  100*1170294+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1170294) paidSlope7_17_4_17_200_6 coverSlope7_17_4_17_200_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_17_4_17_200_7:Rate:=
 ⟨7224353,1387823,693911,17918264,
  fun i=>([0,2160010000000,4432388050058,7104339947768,9427811303616,11840566639043,14208679979606,16576793277263][i]?).getD 0,
  fun _ i=>([0,2160010000000,4432388050058,7104339947768,9427811303616,11840566639043,14208679979606,16576793277263][i]?).getD 0,16576795247376⟩

theorem paidSlope7_17_4_17_200_7:Paid7 priceSlope7_17_4_17_200_7 7 178305 132162:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2081734,5836530⟩,⟨15417245,2501017,4997964⟩,⟨20478012,2559752,0⟩,⟨29610217,1186863,4357675⟩,⟨38897414,693911,5836530⟩,⟨42571531,829062,3772951⟩]) Kq

theorem coverSlope7_17_4_17_200_7:priceSlope7_17_4_17_200_7.cover7 (dues7 7) 7 10000000 17 139591300=true:=
 by decide+kernel

theorem billSlope7_17_4_17_200_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1091)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*17≤n):
  100*1170294+200*132162*17≤100*(∑i,(17-μ i))+200*n+200*17*(1091-h):=
 billSlope7 (b:=17) (γ:=200) (G:=1170294) paidSlope7_17_4_17_200_7 coverSlope7_17_4_17_200_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

end Aster71.Odd.Upper
end
