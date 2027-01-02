import ProximityPrize.SubmissionLower.LegacyPart162
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
noncomputable section
set_option Elab.async false
set_option linter.all false
/- Adapted from eylonyogev’s 71.00 proof for the 178276 agreement threshold. -/
set_option linter.unusedSectionVars false
/- RangeTerminal71 -/
section
section Z7000FarTerm0
set_option autoImplicit true
set_option autoImplicit true
set_option maxRecDepth 18000
namespace fAU.u1R
section
abbrev lGs:ℕ:=178276
open mqV (Quad mq6 mq3 mrs)
open mnX (mqc mp5 mqq)
open Finset
open a6C (Shape)
open mnV (mnj)
open mqV (mq6 Quad mrf mq3 mrs)
structure u1S where
 U:Fin 2→ℕ
 order:Fin 2→ℕ
abbrev u1S.slots(v:u1S) (r:ℕ):=mnX.mqp v.U v.order r
def u1S.ajh(v:u1S)(r:ℕ):Prop:=
 r*v.order 0≤v.U 0∧r*v.order 1≤v.U 1
theorem u5W(v:u1S)(a:ℕ)(ha:¬ v.ajh a):v.slots a=0:=by
 unfold u1S.ajh at ha
 unfold u1S.slots mnX.mqp
 by_cases h₀:a*v.order 0≤v.U 0
 · have h₁:v.U 1+1≤a*v.order 1:=by omega
   rw[Nat.sub_eq_zero_of_le h₁,mul_zero]
 · have h₀':v.U 0+1≤a*v.order 0:=by omega
   rw[Nat.sub_eq_zero_of_le h₀',zero_mul]
def mrh(s:Shape)(v:u1S)(d R:ℕ):ℕ:=
 mqV.mrh {s with U:=v.U 1} (v.order 1) d
  (mqV.mrh {s with U:=v.U 0} (v.order 0) d R)
open mqV (mra) in
theorem u2i(s:Shape)(v:u1S)(d R a:ℕ):
  a< mrh s v d R↔a<R∧v.ajh (a+d):=by
 unfold mrh u1S.ajh
 rw[mra,mra]
 tauto
def u4o(s:Shape)(E:ℕ)(v:u1S):ℕ:=
 mrh s v 0 (s.B/E+1)
theorem u4p(s:Shape)(E:ℕ)(v:u1S):0<u4o s E v:=
 (u2i s v 0 (s.B/E+1) 0).mpr ⟨Nat.succ_pos _,by simp[u1S.ajh]⟩
def u5U(_:Shape)(v:u1S)(d:ℕ):Quad:=
 let x:ℤ:=(v.U 0:ℤ)+1-d*(v.order 0:ℤ)
 let y:ℤ:=(v.U 1:ℤ)+1-d*(v.order 1:ℤ)
 Quad.mrd (2*x) (-2*(v.order 0:ℤ)) y (-(v.order 1:ℤ))
theorem u5V(s:Shape)(v:u1S)(d a:ℕ)(ha:v.ajh (a+d)):
  (u5U s v d).eval a=2*(v.slots (a+d):ℤ):=by
 have h₀:(a+d)*v.order 0≤v.U 0+1:=ha.1.trans (Nat.le_succ _)
 have h₁:(a+d)*v.order 1≤v.U 1+1:=ha.2.trans (Nat.le_succ _)
 simp only[u5U,Quad.mq2,u1S.slots,mnX.mqp,Nat.cast_mul,
  Nat.cast_sub h₀,Nat.cast_sub h₁,Nat.cast_add,Nat.cast_one]
 ring
def u5P(v:u1S)(N P h:ℕ):ℤ:=
 240*(mnX.mp5 h N P v.U:ℤ)
def width(s:Shape)(h q j t:ℕ):ℤ:=
 (s.m*lGs:ℕ)+(j:ℤ)-(131071-(h:ℤ))*q-2*(h:ℤ)*t
def bhu(h:ℕ)(b:mnj)(E:ℕ)(v:u1S):ℤ:=
 (mqc lGs h b.shape E v.U v.order:ℤ)-(mp5 h b.mnE b.mnI v.U:ℤ)
def u13(s:Shape)(h t:ℕ):ℕ:=
 mq6 (2*h*t) (131071-h) (s.m*lGs) (s.B+1)
def u16(s:Shape)(h t:ℕ):ℕ:=
 2*h*t+(131071-h)*u13 s h t+1-s.m*lGs
def u2d(s:Shape)(h E:ℕ)(v:u1S)(d t R:ℕ):ℕ:=
 mq6 (mrs E d t) (E-1) (u13 s h t) (mrh s v d R)
def u4q(s:Shape)(h E:ℕ)(v:u1S)(d t R:ℕ):ℕ:=
 min (t+1-u16 s h t)
  (mq6 (mrs E d t) (E-1) (u13 s h t+1) (mrh s v d R))
def u51(s:Shape)(h t:ℕ):ℤ:=
 (s.m*lGs:ℕ)+(t:ℤ)-2*(h:ℤ)*t
def u2e(s:Shape)(h E d t:ℕ):Quad:=
 let D:ℤ:=(131071-h:ℕ)
 let k:ℤ:=u13 s h t
 let l:ℤ:=mrs E d t
 let p:ℤ:=(E-1:ℕ)
 mqV.Quad.mrd (k-l) (-p) (2*u51 s h t-D*(l+k-1)) (-2-D*p)
def u4s(s:Shape)(h t:ℕ):Quad:=
 ⟨2*(u51 s h t-((131071-h:ℕ):ℤ)*u13 s h t), -2,0⟩
def u4v(s:Shape)(h E:ℕ)(v:u1S)(d t:ℕ):ℤ:=
 let L:=t-s.J
 let R:=min t (u4o s E v-1)+1
 let c:=u5U s v d
 mq3 c (u2e s h E d t) L (u2d s h E v d t R) +
  if u13 s h t<s.B+1 then
   mq3 c (u4s s h t) L (u4q s h E v d t R)
  else 0
def u1X(s:Shape)(N P h E:ℕ)(v:u1S):ℤ:=
 (∑t∈range (s.J+u4o s E v),(u4v s h E v 0 t-u4v s h E v 1 t)) -
  u5P v N P h
def u1Q(s:Shape)(N P h E:ℕ)(v:u1S):Prop:=
 0<u1X s N P h E v∧u1X s N P h E v≤u1X s N P (h+1) E v
end
section
open mqV (Quad mq6 mq3 mrs)
open mnX (mqc mp5 mqq)
open Finset
section
open a6C (Shape lGd slots)
open mnV (mnj)
open mqV (mrg)
theorem mtC(s:Shape)(h q j t:ℕ)(hh:h≤131071):
  (↑(s.m*lGs+j-q*(131071-h)-2*h*t:ℕ):ℤ) =
   max 0 (width s h q j t):=by
 rw[Nat.sub_sub]
 have hd:(↑(131071-h:ℕ):ℤ)=131071-h:=Nat.cast_sub hh
 have he:(↑(s.m*lGs+j:ℕ):ℤ)-(↑(q*(131071-h)+2*h*t:ℕ):ℤ) =
   width s h q j t:=by
  simp only[width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hd]
  ring
 generalize s.m*lGs+j=x at *
 generalize q*(131071-h)+2*h*t=y at *
 by_cases hxy:y≤x
 · rw[Int.ofNat_sub hxy,he,max_eq_right (by omega)]
 · have hz:x-y=0:=Nat.sub_eq_zero_of_le (by omega)
   rw[hz,Int.ofNat_zero,max_eq_left (by omega)]
private theorem u53(s:Shape)(h q j t:ℕ):
  max 0 (width s (h+1) q j t)+max 0 (width s (h+1) q j t) ≤
   max 0 (width s h q j t)+max 0 (width s (h+2) q j t):=by
 have hlin:width s (h+1) q j t+width s (h+1) q j t =
   width s h q j t+width s (h+2) q j t:=by
  simp only[width,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring
 by_cases hn:width s (h+1) q j t≤0
 · rw[max_eq_left hn,zero_add]
   exact add_nonneg (le_max_left _ _) (le_max_left _ _)
 · rw[max_eq_right (le_of_not_ge hn),hlin]
   exact add_le_add (le_max_right _ _) (le_max_right _ _)
private theorem mtz(s:Shape)(h q j t c:ℕ)(hh:h+2≤131071):
  let f:=fun h=>(↑(c*(s.m*lGs+j-q*(131071-h)-2*h*t):ℕ):ℤ)
  f (h+1)+f (h+1)≤f h+f (h+2):=by
 dsimp only
 simp only[Nat.cast_mul,mtC s h q j t (by omega),
  mtC s (h+1) q j t (by omega),mtC s (h+2) q j t hh, ←mul_add]
 exact mul_le_mul_of_nonneg_left (u53 s h q j t) (Int.natCast_nonneg c)
private theorem u17(s:Shape)(h E:ℕ)(v:u1S)(hh:h+2≤131071):
  let f:=fun h=>(mqc lGs h s E v.U v.order:ℤ)
  f (h+1)+f (h+1)≤f h+f (h+2):=by
 simp only[mqc,lGd,Nat.cast_sum, ←sum_add_distrib]
 apply sum_le_sum
 intro q _
 apply sum_le_sum
 intro j _
 let g:=(q-j)/E
 let raw:=fun k a=>s.m*lGs+j-q*(131071-k)-2*k*(j+a)
 let A:=fun k=>(↑(∑a∈range g,(v.slots a-v.slots (a+1))*raw k a:ℕ):ℤ)
 let B:=fun k=>(↑(v.slots g*raw k g:ℕ):ℤ)
 simp only[Nat.cast_add]
 change A (h+1)+B (h+1)+(A (h+1)+B (h+1))≤A h+B h+(A (h+2)+B (h+2))
 rw[add_add_add_comm (A (h+1)),add_add_add_comm (A h)]
 apply add_le_add
 · simp only[A,Nat.cast_sum]
   rw[←sum_add_distrib, ←sum_add_distrib]
   apply sum_le_sum
   intro a _
   exact mtz s h q j (j+a) (v.slots a-v.slots (a+1)) hh
 · exact mtz s h q j (j+(q-j)/E) (v.slots ((q-j)/E)) hh
private theorem u15(h:ℕ)(b:mnj)(v:u1S):
  (mp5 (h+1) b.mnE b.mnI v.U:ℤ)+(mp5 (h+1) b.mnE b.mnI v.U:ℤ) =
   (mp5 h b.mnE b.mnI v.U:ℤ)+(mp5 (h+2) b.mnE b.mnI v.U:ℤ):=by
 simp only[mp5,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
 ring
private theorem mtu(h:ℕ)(b:mnj)(E:ℕ)(v:u1S)(hh:h+2≤131071):
  bhu (h+1) b E v+bhu (h+1) b E v ≤
   bhu h b E v+bhu (h+2) b E v:=by
 have hg:=u17 b.shape h E v hh
 have hd:=u15 h b v
 dsimp only at hg
 unfold bhu
 omega
theorem u5Y{lo h:ℕ}{b:mnj}{E:ℕ}{v:u1S}
  (hl:lo≤h)(hh:h<131071)
  (hpos:0<bhu lo b E v)(hrise:bhu lo b E v≤bhu (lo+1) b E v):
  mp5 h b.mnE b.mnI v.U< mqc lGs h b.shape E v.U v.order:=by
 have hmon:=mrg (f:=fun h=>bhu h b E v)
  (fun n hn=>mtu n b E v (by omega)) hl hrise
 have hsur:=hpos.trans_le hmon.1
 unfold bhu at hsur
 omega
end
section
open a6C (Shape lGd slots triangle)
open mqV (mrk diagonal)
def phase(s:Shape)(h E:ℕ)(v:u1S)(d:ℕ):ℤ:=
 ∑t∈range (s.J+u4o s E v), ∑a∈Ico (t-s.J) (min t (u4o s E v-1)+1),
  (v.slots (a+d):ℤ) *
   ∑q∈Ico (t-a+E*(a+d)) (s.B+1),max 0 (width s h q (t-a) t)
private theorem u4A(s:Shape)(h E:ℕ)(v:u1S)(q j:ℕ)(hh:h≤131071)
  (he:0<E)(hq:q≤ s.B)(hj:j≤q):
  let c:=fun a=>v.slots a
  let x:=s.m*lGs+j-q*(131071-h)
  let g:=(q-j)/E
  let f:=fun d a=>(c (a+d):ℤ)*max 0 (width s h q j (j+a))
  (↑((∑a∈range g,(c a-c (a+1))*(x-2*h*(j+a)))+c g*(x-2*h*(j+g)):ℕ):ℤ) =
   (∑a∈range (u4o s E v),if j+E*(a+0)≤q then f 0 a else 0) -
   (∑a∈range (u4o s E v),if j+E*(a+1)≤q then f 1 a else 0):=by
 dsimp only
 let g:=(q-j)/E
 let f:=fun d a=>(v.slots (a+d):ℤ)*max 0 (width s h q j (j+a))
 have step (a:ℕ):v.slots (a+1)≤v.slots a:=
  mqq v.U v.order (by omega)
 have hdiff:
   (↑((∑a∈range g,(v.slots a-v.slots (a+1)) *
     (s.m*lGs+j-q*(131071-h)-2*h*(j+a))) +
    v.slots g*(s.m*lGs+j-q*(131071-h)-2*h*(j+g)):ℕ):ℤ) =
   (∑a∈range (g+1),f 0 a) - ∑a∈range g,f 1 a:=by
  rw[sum_range_succ,Nat.cast_add,Nat.cast_sum]
  rw[show(∑a∈range g,f 0 a)+f 0 g-(∑a∈range g,f 1 a) =
    ((∑a∈range g,f 0 a)-(∑a∈range g,f 1 a))+f 0 g by ring,
   ←sum_sub_distrib]
  simp only[Nat.cast_mul,mtC s h _ _ _ hh,f,Nat.add_zero]
  have hs (a:ℕ):
    (↑(v.slots a-v.slots (a+1):ℕ):ℤ) =
     (v.slots a:ℤ)-v.slots (a+1):=Int.ofNat_sub (step a)
  simp only[hs,sub_mul]
 rw[hdiff]
 have hz (d a:ℕ) (ha:u4o s E v≤a) (hg:a+d≤g):f d a=0:=by
  have hcap:g≤ s.B/E:=Nat.div_le_div_right (by omega)
  have hab:a<s.B/E+1:=by omega
  have hfit:¬ v.ajh (a+d):=by
   intro h
   have hmono (i:Fin 2):(a+0)*v.order i≤(a+d)*v.order i:=
    Nat.mul_le_mul_right _ (by omega)
   have hf:v.ajh (a+0):=⟨(hmono 0).trans h.1,(hmono 1).trans h.2⟩
   exact(not_lt_of_ge ha) ((u2i s v 0 (s.B/E+1) a).mpr ⟨hab,hf⟩)
  simp[f,u5W v _ hfit]
 have hdiv (a d:ℕ):j+E*(a+d)≤q↔a+d≤g:=by
  rw[Nat.le_div_iff_mul_le he,Nat.mul_comm (a+d) E]
  omega
 rw[mrk (g+1) _ (fun a ha hb=>hz 0 a ha (by omega)),
  mrk g _ (fun a ha hb=>hz 1 a ha (by omega))]
 have hzero (a:ℕ):j+E*a≤q↔a≤g:=by simpa using hdiv a 0
 simp only[hzero,Nat.add_zero,Nat.lt_succ_iff,Nat.add_one_le_iff,f]
private def u4x(s:Shape)(h E:ℕ)(v:u1S)(d:ℕ):ℤ:=
 ∑q∈range (s.B+1), ∑j∈range (s.J+1), ∑a∈range (u4o s E v),
  if j+E*(a+d)≤q then
   (v.slots (a+d):ℤ)*max 0 (width s h q j (j+a)) else 0
private theorem u4z(s:Shape)(h E:ℕ)(v:u1S)(d q:ℕ):
  (∑j∈range (min q s.J+1), ∑a∈range (u4o s E v),
   if j+E*(a+d)≤q then (v.slots (a+d):ℤ)*max 0 (width s h q j (j+a)) else 0) =
  ∑j∈range (s.J+1), ∑a∈range (u4o s E v),
   if j+E*(a+d)≤q then (v.slots (a+d):ℤ)*max 0 (width s h q j (j+a)) else 0:=by
 apply sum_subset (range_mono (Nat.succ_le_succ (min_le_right _ _)))
 intro j hj hnot
 simp only[mem_range,Nat.lt_succ_iff,le_min_iff] at hj hnot
 apply sum_eq_zero
 intro a _
 rw[ite_eq_right (by omega)]
private theorem u18(s:Shape)(h E:ℕ)(v:u1S)(hh:h≤131071)(he:0<E):
  (mqc lGs h s E v.U v.order:ℤ)=u4x s h E v 0-u4x s h E v 1:=by
 unfold mqc lGd u4x
 push_cast only[Nat.cast_sum]
 rw[←sum_sub_distrib]
 apply sum_congr rfl
 intro q hq
 rw[←u4z s h E v 0 q, ←u4z s h E v 1 q, ←sum_sub_distrib]
 apply sum_congr rfl
 intro j hj
 rw[mem_range,Nat.lt_succ_iff] at hq hj
 exact u4A s h E v q j hh he hq (hj.trans (min_le_left _ _))
private theorem u4y(s:Shape)(h E:ℕ)(v:u1S)(d:ℕ):u4x s h E v d=phase s h E v d:=by
 have hR:u4o s E v-1+1=u4o s E v:=by
  exact Nat.sub_add_cancel (u4p s E v)
 unfold u4x phase
 rw[sum_comm]
 conv_lhs=>
  enter [2,j]
  rw[sum_comm]
 conv_lhs=>
  rw[←hR]
  rw[diagonal]
 rw[Nat.add_assoc,hR]
 apply sum_congr rfl
 intro t _
 apply sum_congr rfl
 intro a ha
 have hta:t-a+a=t:=Nat.sub_add_cancel (by have:=(mem_Ico.mp ha).2;omega)
 rw[mul_sum, ←sum_filter]
 have hf:(range (s.B+1)).filter (fun q=>t-a+E*(a+d)≤q) =
   Ico (t-a+E*(a+d)) (s.B+1):=by
  ext q
  simp only[mem_range,mem_filter,mem_Ico]
  tauto
 rw[hf,hta]
theorem u19(s:Shape)(h E:ℕ)(v:u1S)(hh:h≤131071)(he:0<E):
  (mqc lGs h s E v.U v.order:ℤ)=phase s h E v 0-phase s h E v 1:=by
 rw[u18 s h E v hh he,u4y,u4y]
end
section
open a6C (Shape)
export mqV (mq8)
open lEP (lGJ)
private theorem u54(s:Shape)(h q j t:ℕ)(hh:h≤131071):
  width s h q j t=(↑(s.m*lGs+j:ℕ):ℤ) -
   (↑(2*h*t+(131071-h)*q:ℕ):ℤ):=by
 simp only[width,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hh,Nat.cast_ofNat]
 ring
theorem u55(s:Shape)(h t j l:ℕ)(hh:h≤131071)(hj:j≤131071-h):
  (∑q∈Ico l (s.B+1),max 0 (width s h q j t)) =
   (∑q∈Ico l (u13 s h t),width s h q j t) +
    if u13 s h t<s.B+1∧l≤u13 s h t∧u16 s h t≤j then
     width s h (u13 s h t) j t else 0:=by
 let k:=u13 s h t
 let D:=131071-h
 have hk (q:ℕ):q<k↔q<s.B+1∧2*h*t+D*q<s.m*lGs:=
  mq8 _ _ _ _ _
 have hkB:k≤ s.B+1:=by
  by_contra! h
  exact(Nat.lt_irrefl _) ((hk (s.B+1)).mp h).1
 have hpos (q:ℕ) (hq:q<k):0≤width s h q j t:=by
  have hp:=((hk q).mp hq).2
  rw[u54 s h q j t hh]
  change 2*h*t+D*q<s.m*lGs at hp
  change 0≤(↑(s.m*lGs+j:ℕ):ℤ)-(↑(2*h*t+D*q:ℕ):ℤ)
  omega
 have hsum:(∑q∈Ico l k,max 0 (width s h q j t))= ∑q∈Ico l k,width s h q j t:=by
  apply sum_congr rfl
  intro q hq
  exact max_eq_right (hpos q (mem_Ico.mp hq).2)
 by_cases hb:k<s.B+1
 · have hbase:s.m*lGs≤2*h*t+D*k:=by
    by_contra! he
    exact(Nat.lt_irrefl _) ((hk k).mpr ⟨hb,he⟩)
   have hzero (q:ℕ) (hq:k<q):max 0 (width s h q j t)=0:=by
    have hm:D*(k+1)≤D*q:=Nat.mul_le_mul_left D (by omega)
    rw[Nat.mul_add,Nat.mul_one] at hm
    apply max_eq_left
    rw[u54 s h q j t hh]
    change j≤D at hj
    change (↑(s.m*lGs+j:ℕ):ℤ)-(↑(2*h*t+D*q:ℕ):ℤ)≤0
    omega
   have hrestrict:
     (∑q∈Ico l (s.B+1),max 0 (width s h q j t)) =
      ∑q∈Ico l (k+1),max 0 (width s h q j t):=by
    symm
    apply sum_subset
    · intro q hq
      obtain⟨ha,he⟩:=mem_Ico.mp hq
      exact mem_Ico.mpr ⟨ha,by omega⟩
    · intro q hq hn
      obtain⟨ha,he⟩:=mem_Ico.mp hq
      exact hzero q (by
       by_contra! hle
       exact hn (mem_Ico.mpr ⟨ha,by omega⟩))
   change _=(∑q∈Ico l k,_)+if k<s.B+1∧l≤k∧u16 s h t≤j then _ else _
   rw[hrestrict]
   by_cases hl:l≤k
   · rw[sum_Ico_succ_top hl,hsum]
     simp only[hb,hl,true_and]
     congr 1
     have hsign:0<width s h k j t↔u16 s h t≤j:=by
      rw[u54 s h k j t hh]
      change (0:ℤ)<(↑(s.m*lGs+j:ℕ):ℤ)-(↑(2*h*t+D*k:ℕ):ℤ)↔
       2*h*t+D*k+1-s.m*lGs≤j
      omega
     by_cases hw:u16 s h t≤j
     · rw[ite_eq_left hw,max_eq_right ((hsign.mpr hw).le)]
     · rw[ite_eq_right hw,max_eq_left (by have:=mt hsign.mp hw;omega)]
   · have he:Ico l (k+1)= ∅ := Ico_eq_empty_of_le (by omega)
     have hf:Ico l k= ∅ := Ico_eq_empty_of_le (by omega)
     simp[he,hf,hl]
 · have he:k=s.B+1:=by omega
   change _=(∑q∈Ico l k,_)+if k<s.B+1∧l≤k∧u16 s h t≤j then _ else _
   rw[←he,hsum]
   simp
theorem u50(s:Shape)(h t j l k:ℕ)(hh:h≤131071)
  (hl:l≤k):
  2*(∑q∈Ico l k,width s h q j t) =
   ((k:ℤ)-l)*(2*((s.m*lGs:ℕ)+(j:ℤ)-2*(h:ℤ)*t) -
    ((131071-h:ℕ):ℤ)*((l:ℤ)+k-1)):=by
 rw[sum_Ico_eq_sum_range]
 have hf (a:ℕ):width s h (l+a) j t =
   width s h l j t+(-((131071-h:ℕ):ℤ))*(a:ℤ):=by
  simp only[width,Nat.cast_add,Nat.cast_sub hh,Nat.cast_ofNat]
  ring
 simp_rw [hf]
 rw[lGJ]
 simp only[Nat.cast_sub hl,width,Nat.cast_sub hh,Nat.cast_ofNat]
 ring
end
section
open a6C (Shape slots triangle)
open mqV (mq4)
open mqV (mrt mrj)
private theorem u52(s:Shape)(h t a q:ℕ)(hh:h≤131071)(ha:a≤t):
  width s h q (t-a) t=u51 s h t-a-((131071-h:ℕ):ℤ)*q:=by
 simp only[width,u51,Nat.cast_sub hh,Nat.cast_sub ha,Nat.cast_ofNat]
 ring
private theorem u2f(s:Shape)(h E d t a:ℕ)(hh:h≤131071)
  (he:0<E)(ha:a≤t)(hl:t-a+E*(a+d)≤u13 s h t):
  2*(∑q∈Ico (t-a+E*(a+d)) (u13 s h t),width s h q (t-a) t) =
   (u2e s h E d t).eval a:=by
 rw[u50 s h t (t-a) _ _ hh hl,u2e,mqV.Quad.mq2,
  mrt E d t a he ha]
 simp only[u51,Nat.cast_sub ha,Nat.cast_add,Nat.cast_mul]
 ring
private theorem u4t(s:Shape)(h t a:ℕ)(hh:h≤131071)(ha:a≤t):
  2*width s h (u13 s h t) (t-a) t=(u4s s h t).eval a:=by
 rw[u52 s h t a _ hh ha]
 simp only[u4s,mqV.Quad.eval]
 ring
theorem u4w(s:Shape)(h E:ℕ)(v:u1S)(d t:ℕ)
  (hh:h≤131071)(hj:s.J≤131071-h)(he:0<E):
  240*(∑a∈Ico (t-s.J) (min t (u4o s E v-1)+1),
   (v.slots (a+d):ℤ) *
    ∑q∈Ico (t-a+E*(a+d)) (s.B+1),max 0 (width s h q (t-a) t)) =
   u4v s h E v d t:=by
 let L:=t-s.J
 let R:=min t (u4o s E v-1)+1
 let k:=u13 s h t
 let l:=fun a=>t-a+E*(a+d)
 let c:=fun a=>(v.slots (a+d):ℤ)
 let inner:=fun a=> ∑q∈Ico (l a) k,width s h q (t-a) t
 let outer:=fun a=>
  if k<s.B+1∧l a≤k∧u16 s h t≤t-a then width s h k (t-a) t else 0
 let R₁:=u2d s h E v d t R
 let R₂:=u4q s h E v d t R
 have ht (a:ℕ) (ha:a<R):a≤t:=
  (Nat.le_of_lt_succ ha).trans (min_le_left _ _)
 have hcore (a:ℕ):a<R₁↔a<R∧v.ajh (a+d)∧l a<k:=by
  simp only[R₁,u2d,mq8,u2i]
  constructor
  · rintro ⟨⟨ha,hv⟩,hk⟩
    exact⟨ha,hv,by simpa only[l,mrt E d t a he (ht a ha)] using hk⟩
  · rintro ⟨ha,hv,hk⟩
    exact⟨⟨ha,hv⟩,by simpa only[l,mrt E d t a he (ht a ha)] using hk⟩
 have hedge (a:ℕ):
   a<R₂↔a<R∧v.ajh (a+d)∧l a≤k∧u16 s h t≤t-a:=by
  simp only[R₂,u4q,lt_min_iff,mq8,u2i]
  constructor
  · rintro ⟨hs,⟨ha,hv⟩,hk⟩
    refine⟨ha,hv,?_,by omega⟩
    simpa only[l,mrt E d t a he (ht a ha),Nat.lt_succ_iff] using hk
  · rintro ⟨ha,hv,hk,hs⟩
    refine⟨by have:=ht a ha;omega,⟨ha,hv⟩,?_⟩
    simpa only[l,mrt E d t a he (ht a ha),Nat.lt_succ_iff] using hk
 have hw (a:ℕ) (ha:a∈Ico L R):
   (∑q∈Ico (l a) (s.B+1),max 0 (width s h q (t-a) t))=inner a+outer a:=by
  obtain⟨ha₀,_⟩:=mem_Ico.mp ha
  exact u55 s h t (t-a) (l a) hh ((by dsimp[L] at ha₀;omega:t-a≤ s.J).trans hj)
 have hsplit:
   (∑a∈Ico L R,c a * ∑q∈Ico (l a) (s.B+1),max 0 (width s h q (t-a) t)) =
    (∑a∈Ico L R,c a*inner a)+(∑a∈Ico L R,c a*outer a):=by
  rw[←sum_add_distrib]
  exact sum_congr rfl (fun a ha=>by rw[hw a ha,mul_add])
 have normalize (x y:ℤ):4*(x*y)=(2*x)*(2*y):=by ring
 have hi:
   4*(∑a∈Ico L R,c a*inner a) =
    ∑a∈Ico L R₁,(u5U s v d).eval a*(u2e s h E d t).eval a:=by
  rw[mul_sum]
  apply mrj (fun a ha=>((hcore a).mp ha).1)
  · intro a ha hn
    have haR:=(mem_Ico.mp ha).2
    by_cases hv:v.ajh (a+d)
    · have hl:k≤l a:=by
       by_contra! hl
       exact(Nat.not_lt_of_ge hn) ((hcore a).mpr ⟨haR,hv,hl⟩)
      simp[inner,Ico_eq_empty_of_le hl]
    · simp[c,u5W v _ hv]
  · intro a ha
    obtain⟨haR,hv,hl⟩:=(hcore a).mp (mem_Ico.mp ha).2
    rw[normalize,u5V s v d a hv, ←u2f s h E d t a hh he (ht a haR) hl.le]
 have ho:
   240*(∑a∈Ico L R,c a*outer a) =
    if k<s.B+1 then mq3 (u5U s v d) (u4s s h t) L R₂ else 0:=by
  by_cases hk:k<s.B+1
  · rw[ite_eq_left hk, ←mq4,show(240:ℤ)=60*4 by decide,mul_assoc,mul_sum]
    congr 1
    apply mrj (fun a ha=>((hedge a).mp ha).1)
    · intro a ha hn
      have haR:=(mem_Ico.mp ha).2
      by_cases hv:v.ajh (a+d)
      · have hbound:¬(k<s.B+1∧l a≤k∧u16 s h t≤t-a):=
         fun ⟨_,hl,hs⟩=>(Nat.not_lt_of_ge hn) ((hedge a).mpr ⟨haR,hv,hl,hs⟩)
        simp only[outer,ite_eq_right hbound,mul_zero]
      · simp[c,u5W v _ hv]
    · intro a ha
      obtain⟨haR,hv,hl,hs⟩:=(hedge a).mp (mem_Ico.mp ha).2
      rw[normalize,u5V s v d a hv, ←u4t s h t a hh (ht a haR)]
      simp only[outer,hk,hl,hs,and_self,ite_true]
      rfl
  · simp[outer,hk]
 change _=mq3 _ _ L R₁+if k<s.B+1 then mq3 _ _ L R₂ else 0
 rw[hsplit,mul_add,ho, ←mq4 (u5U s v d) (u2e s h E d t), ←hi]
 ring
theorem u1Y(b:mnV.mnj)(h E:ℕ)(v:u1S)
  (hh:h≤131071)(hj:b.shape.J≤131071-h)(he:0<E):
  u1X b.shape b.mnE b.mnI h E v=240*bhu h b E v:=by
 unfold u1X u5P bhu
 rw[u19 b.shape h E v hh he,mul_sub]
 congr 1
 unfold phase
 rw[mul_sub,mul_sum,mul_sum, ←sum_sub_distrib]
 apply sum_congr rfl
 intro t _
 rw[u4w _ _ _ _ _ _ hh hj he,u4w _ _ _ _ _ _ hh hj he]
end
section
open a6C (Shape)
section
open mqV (mq4)
open mqW (Core mqX mq1)
def u1W(s:Shape)(h E:ℕ)(v:u1S)(d k:ℕ):Core:=
 let D:ℤ:=(131071-h:ℕ)
 let p:ℤ:=(E-1:ℕ)
 let w:ℤ:=(E*d:ℕ)
 ⟨k,E*d,E-1,mrh s v d (u4o s E v),u5U s v d,
  ⟨(k:ℤ)-w,-p⟩,⟨2*(s.m*lGs:ℕ)-D*(w+k-1),-2-D*p⟩,
  2-4*(h:ℤ)-D⟩
def u4r(s:Shape)(h E:ℕ)(v:u1S)(d t:ℕ):ℤ:=
 if u13 s h t<s.B+1 then
  mq3 (u5U s v d) (u4s s h t) (t-s.J)
   (u4q s h E v d t (min t (u4o s E v-1)+1))
 else 0
private theorem lJU(s:Shape)(h E:ℕ)(v:u1S)(d t k:ℕ)(hk:u13 s h t=k):
  u4v s h E v d t=60*mq1 (u1W s h E v d k) s.J t+u4r s h E v d t:=by
 let C:=u1W s h E v d k
 let R:=min t (u4o s E v-1)+1
 change mq3 (u5U s v d) (u2e s h E d t) (t-s.J)
   (u2d s h E v d t R)+u4r s h E v d t =
  60*mq1 C s.J t+u4r s h E v d t
 rw[←mq4,mq1, ←sum_filter]
 congr 2
 have hmem:Ico (t-s.J) (u2d s h E v d t R) =
   (range C.cap).filter (fun a=>a≤t∧t<a+(s.J+1)∧t+(C.offset+C.step*a)<C.column):=by
  have hend:=u4p s E v
  have hp (a:ℕ):a<R↔a≤t∧a<u4o s E v:=by
   dsimp[R]
   omega
  ext a
  simp only[mem_Ico,mem_filter,mem_range,C,u1W,u2d,mq8,u2i,
   hk,mrs]
  rw[hp]
  constructor
  · rintro ⟨hla,⟨⟨hat,haord⟩,hfit⟩,hcol⟩
    exact⟨⟨haord,hfit⟩,hat,by omega,by omega⟩
  · rintro ⟨⟨haord,hfit⟩,hat,htj,hcol⟩
    exact⟨by omega,⟨⟨hat,haord⟩,hfit⟩,by omega⟩
 apply sum_congr hmem
 intro a _
 have ht:(u2e s h E d t).eval a=C.term a t:=by
  simp only[C,u1W,Core.term,mqW.Line.at,u2e,hk,mqV.Quad.mq2,
   u51,mrs,Nat.cast_add]
  ring
 rw[ht]
 rfl
private theorem u14(s:Shape)(h t q:ℕ):
  q<u13 s h t↔q<s.B+1∧2*h*t+(131071-h)*q<s.m*lGs:=
 mq8 _ _ _ _ _
private theorem u4u(s:Shape)(h E:ℕ)(v:u1S)(d l r k:ℕ)(hJ:s.J<2*h)
  (hk:∀t∈Ico l r,u13 s h t=k):
  (∑t∈Ico l r,u4r s h E v d t)=if l<r then u4r s h E v d l else 0:=by
 by_cases hl:l<r
 · rw[ite_eq_left hl]
   have hkl:=hk l (mem_Ico.mpr ⟨le_rfl,hl⟩)
   apply sum_eq_single l
   · intro t ht hne
     have hat:l+1≤t:=by have:=(mem_Ico.mp ht).1;omega
     have hkt:=hk t ht
     unfold u4r
     rw[hkt]
     split
     next hb=>
      have htop:s.m*lGs≤2*h*l+(131071-h)*k:=by
       by_contra! hpos
       exact(Nat.lt_irrefl _) (hkl ▸ (u14 s h l k).mpr ⟨hb,hpos⟩)
      have hstep:=Nat.mul_le_mul_left (2*h) hat
      rw[Nat.mul_add,Nat.mul_one] at hstep
      have he:s.J<u16 s h t:=by unfold u16;rw[hkt];omega
      have hz:u4q s h E v d t (min t (u4o s E v-1)+1)≤t-s.J:=
       (min_le_left _ _).trans (by omega)
      exact ite_eq_right (not_lt_of_ge hz)
     next=>rfl
   · exact fun h=>(h (mem_Ico.mpr ⟨le_rfl,hl⟩)).elim
 · simp[hl,Ico_eq_empty_of_le (Nat.le_of_not_gt hl)]
def u2a(s:Shape)(h E:ℕ)(v:u1S)(d l r k:ℕ):ℤ:=
 if l<r then
  let C:=u1W s h E v d k
  mqX C s.J r-mqX C s.J l+6*u4r s h E v d l
 else 0
theorem u2b(s:Shape)(h E:ℕ)(v:u1S)(d l r k:ℕ)(hJ:s.J<2*h)
  (hk:∀t∈Ico l r,u13 s h t=k):
  u2a s h E v d l r k=6*(∑t∈Ico l r,u4v s h E v d t):=by
 unfold u2a
 by_cases hl:l<r
 · rw[ite_eq_left hl]
   let C:=u1W s h E v d k
   change mqX C s.J r-mqX C s.J l+6*u4r s h E v d l=_
   have hs:(∑t∈Ico l r,u4v s h E v d t) =
     ∑t∈Ico l r,(60*mq1 C s.J t+u4r s h E v d t):=
    sum_congr rfl fun t ht=>lJU s h E v d t k (hk t ht)
   rw[hs,sum_add_distrib, ←mul_sum,u4u s h E v d l r k hJ hk,ite_eq_left hl]
   simp only[mqX,Core.aic,mq1]
   rw[sum_Ico_eq_sub _ hl.le]
   ring
 · simp[hl,Ico_eq_empty_of_le (Nat.le_of_not_gt hl)]
end
section
open mi2 (Row scan)
open mi2 (mjf)
def boundary(s:Shape)(h n i:ℕ):ℕ:=
 if i=0 then 0
 else mq6 ((131071-h)*(s.B+1-i)) (2*h) (s.m*lGs) n
private theorem lt_boundary(s:Shape)(h n i t:ℕ)(hi:0< i)(hB:i≤ s.B+1):
  t<boundary s h n i↔t<n∧s.B+1-i<u13 s h t:=by
 have hb:s.B+1-i<s.B+1:=by omega
 simp only[boundary,ite_eq_right (Nat.ne_of_gt hi),u13,mq8,hb,true_and,add_comm]
private theorem u1Z(s:Shape)(h n i:ℕ)(hi:i+1≤ s.B+1):
  boundary s h n i≤boundary s h n (i+1):=by
 by_cases hz:i=0
 · simp[hz,boundary]
 by_contra! hn
 let t:=boundary s h n (i+1)
 obtain⟨ht,hk⟩:=(lt_boundary s h n i t (by omega) (by omega)).mp hn
 exact(Nat.lt_irrefl _) ((lt_boundary s h n (i+1) t (by omega) hi).mpr ⟨ht,by omega⟩)
private theorem u2c(s:Shape)(h n i t:ℕ)(hi:i+1≤ s.B+1)
  (ht:t∈Ico (boundary s h n i) (boundary s h n (i+1))):
  u13 s h t=s.B+1-i:=by
 obtain⟨hl,hr⟩:=mem_Ico.mp ht
 obtain⟨htn,hq⟩:=(lt_boundary s h n (i+1) t (by omega) hi).mp hr
 have hu:u13 s h t≤ s.B+1-i:=by
  by_contra! hh
  by_cases hz:i=0
  · subst i
    have he:s.B+1<u13 s h t:=by simpa using hh
    exact(Nat.lt_irrefl _) ((mq8 _ _ _ _ _).mp he).1
  · exact(not_lt_of_ge hl) ((lt_boundary s h n i t (by omega) (by omega)).mpr ⟨htn,hh⟩)
 omega
private theorem u5Z(s:Shape)(h n count:ℕ)(hc:count≤ s.B+1)(f:ℕ→ℤ):
  (∑i∈range count, ∑t∈Ico (boundary s h n i) (boundary s h n (i+1)),f t) =
   ∑t∈range (boundary s h n count),f t:=by
 induction count with
 | zero=>simp[boundary]
 | succ i ih=>
  rw[sum_range_succ,ih (by omega:i≤ s.B+1),sum_range_add_sum_Ico f (u1Z s h n i hc)]
def u5N(s:Shape)(h E:ℕ)(v:u1S)(n i:ℕ):ℤ:=
 let l:=boundary s h n i
 let r:=boundary s h n (i+1)
 let k:=s.B+1-i
 u2a s h E v 0 l r k-u2a s h E v 1 l r k
def u5M(s:Shape)(h E:ℕ)(v:u1S)(n i:ℕ):Row:=
 ⟨true,u5N s h E v n i,u5N s (h+1) E v n i⟩
private theorem u5O(s:Shape)(h E:ℕ)(v:u1S)(n count:ℕ)(hc:count≤ s.B+1)
  (hJ:s.J<2*h)(hb:boundary s h n count=n):
  (∑i∈range count,u5N s h E v n i) =
   6*(∑t∈range n,(u4v s h E v 0 t-u4v s h E v 1 t)):=by
 conv_rhs=>rw[←hb, ←u5Z s h n count hc,mul_sum]
 apply sum_congr rfl
 intro i hi
 have hc':i+1≤ s.B+1:=Nat.le_trans (mem_range.mp hi) hc
 have hk:=fun t ht=>u2c s h n i t hc' ht
 rw[u5N,u2b _ _ _ _ _ _ _ _ hJ hk,
  u2b _ _ _ _ _ _ _ _ hJ hk,sum_sub_distrib]
 ring
theorem u11(s:Shape)(N P h E:ℕ)(v:u1S)(n count:ℕ)(left next cost costNext:ℤ)
  (hn:s.J+u4o s E v=n)(hc:count≤ s.B+1)(hJ:s.J<2*h)
  (hb:boundary s h n count=n)(hbNext:boundary s (h+1) n count=n)
  (hs:scan (u5M s h E v n) 0 count=⟨true,left,next⟩)
  (hl:6*u5P v N P h=cost)(hr:6*u5P v N P (h+1)=costNext)
  (hp:cost<left)(hd:left+costNext≤next+cost):
  u1Q s N P h E v:=by
 have hbase:=mjf (u5M s h E v n) 0 count false
 have hnext:=mjf (u5M s h E v n) 0 count true
 rw[hs] at hbase hnext
 simp only[Bool.false_eq_true,ite_false,ite_true,Nat.zero_add,u5M] at hbase hnext
 rw[u5O s h E v n count hc hJ hb] at hbase
 rw[u5O s (h+1) E v n count hc (by omega) hbNext] at hnext
 unfold u1Q u1X
 rw[hn]
 omega
end
end
end
section
open mqV (Quad mq6 mq3 mrs mrf)
open mqW (Line Cubic Core mro mre mqZ mqX)
open mnX (mqc mp5 mqq)
open a6C (Shape)
open mi2 (Row scan)
private abbrev ZN:=ℕ×ℕ
private def u6O(x:ZN):ℤ:=(x.1:ℤ)-(x.2:ℤ)
private def u6J(n:ℕ):ZN:=(n,0)
private def u6D(a b:ZN):ZN:=(Nat.add a.1 b.1,Nat.add a.2 b.2)
private def u6M(a b:ZN):ZN:=(Nat.add a.1 b.2,Nat.add a.2 b.1)
private def u6H(a b:ZN):ZN:=
 (Nat.add (Nat.mul a.1 b.1) (Nat.mul a.2 b.2),Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1))
private def u6K(k:ℕ)(a:ZN):ZN:=(Nat.mul k a.1,Nat.mul k a.2)
private def u6F(a:ZN)(z:ℕ):Bool:=Nat.beq a.1 (Nat.add a.2 z)
private theorem u6E(a b:ZN):u6O (u6D a b)=u6O a+u6O b:=by
 unfold u6O u6D;simp only[Nat.add_eq,Nat.cast_add];ring
private theorem u6N(a b:ZN):u6O (u6M a b)=u6O a-u6O b:=by
 unfold u6O u6M;simp only[Nat.add_eq,Nat.cast_add];ring
private theorem u6I(a b:ZN):u6O (u6H a b)=u6O a*u6O b:=by
 unfold u6O u6H;simp only[Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul];ring
private theorem u6L(k:ℕ)(a:ZN):u6O (u6K k a)=(k:ℤ)*u6O a:=by
 unfold u6O u6K;simp only[Nat.mul_eq,Nat.cast_mul];ring
private theorem u6G{a:ZN}{z:ℕ}(h:u6F a z=true):u6O a=(z:ℤ):=by
 unfold u6F at h;have he:=Nat.eq_of_beq_eq_true h
 unfold u6O;simp only[Nat.add_eq] at he;omega
private def mnN(x y:ℕ):ℕ:=Nat.sub x (Nat.sub x y)
private theorem u2j(x y:ℕ):mnN x y=min x y:=by unfold mnN;simp only[Nat.sub_eq];omega
private def u2g(base step bound cap:ℕ):ℕ:=
 cond (Nat.blt base bound)
  (cond (Nat.beq step 0) cap (mnN cap (Nat.add (Nat.div (Nat.sub (Nat.sub bound 1) base) step) 1)))
  0
private theorem mIf(a b:ℕ):Nat.div a b=a/b:=rfl
private theorem u2h(base step bound cap:ℕ):
  u2g base step bound cap=mq6 base step bound cap:=by
 unfold u2g mq6
 by_cases h1:base<bound
 · rw[Nat.blt_eq.mpr h1,Bool.cond_true,ite_eq_left h1]
   by_cases h2:step=0
   · subst h2;simp
   · have hb:Nat.beq step 0=false:=by simpa[Bool.eq_false_iff,Nat.beq_eq] using h2
     rw[hb,Bool.cond_false,ite_eq_right h2,u2j];rfl
 · have hb:Nat.blt base bound=false:=by simpa[Bool.eq_false_iff,Nat.blt_eq] using h1
   rw[hb,Bool.cond_false,ite_eq_right h1]
private def u5Q(U v d R:ℕ):ℕ:=
 cond (Nat.beq v 0) R (mnN R (Nat.sub (Nat.add (Nat.div U v) 1) d))
private theorem u5R(s:Shape)(v d R:ℕ):
  u5Q s.U v d R=mqV.mrh s v d R:=by
 unfold u5Q mqV.mrh
 by_cases hv:v=0
 · subst hv;simp
 · have hb:Nat.beq v 0=false:=by simpa[Bool.eq_false_iff,Nat.beq_eq] using hv
   rw[hb,Bool.cond_false,ite_eq_right hv,u2j];rfl
private def u5S(U0 U1 o0 o1 d R:ℕ):ℕ:=
 u5Q U1 o1 d (u5Q U0 o0 d R)
private theorem u5T(s:Shape)(v:u1S)(d R:ℕ):
  u5S (v.U 0) (v.U 1) (v.order 0) (v.order 1) d R=mrh s v d R:=by
 unfold u5S mrh
 rw[←u5R {s with U:=v.U 0}, ←u5R {s with U:=v.U 1}]
private structure u1U where
 b:ZN
 s:ZN
private structure u1V where
 c:ZN
 l:ZN
 q:ZN
private structure u1T where
 c0:ZN
 c1:ZN
 c2:ZN
 c3:ZN
private def u6n(l:u1U):Line:=⟨u6O l.b,u6O l.s⟩
private def u6u(q:u1V):Quad:=⟨u6O q.c,u6O q.l,u6O q.q⟩
private def u6e(p:u1T):Cubic:=⟨u6O p.c0,u6O p.c1,u6O p.c2,u6O p.c3⟩
private def u6s(x y z w:ZN):u1V:=
 ⟨u6H x z,u6D (u6H x w) (u6H y z),u6H y w⟩
private theorem u6t(x y z w:ZN):
  u6u (u6s x y z w)=Quad.mrd (u6O x) (u6O y) (u6O z) (u6O w):=by
 simp only[u6u,u6s,Quad.mrd,u6I,u6E]
private def u6m(l r:u1U):u1U:=⟨u6M l.b r.b,u6M l.s r.s⟩
private def u6j(l:u1U)(c:ZN):u1U:=⟨u6D l.b c,l.s⟩
private def u6k(l:u1U)(c:ZN):u1U:=⟨u6H c l.b,u6H c l.s⟩
private def u6l(l r:u1U)(c:ZN):u1U:=
 ⟨u6D l.b (u6H c r.b),u6D l.s (u6H c r.s)⟩
private def u6c(x y z:u1U):u1T:=
 let q:=u6s x.b x.s y.b y.s
 ⟨u6H q.c z.b,u6D (u6H q.c z.s) (u6H q.l z.b),
  u6D (u6H q.l z.s) (u6H q.q z.b),u6H q.q z.s⟩
private theorem u6d(x y z:u1U):
  u6e (u6c x y z)=Cubic.lines (u6n x) (u6n y) (u6n z):=by
 simp only[u6e,u6c,Cubic.lines,u6s,Quad.mrd,u6n,
  u6I,u6E]
private def u6B(L R xLine yLine:u1U)(b d:ZN):u1T:=
 let n:=u6m R L
 let x:=u6l xLine L b
 let y:=u6l yLine L d
 let m:=u6j n (0,1)
 let w:=u6j (u6k n (2,0)) (0,1)
 let f:=u6c n x y
 let g:=u6c n m (u6l (u6k x d) y b)
 let k:=u6c n m w
 let bd:=u6H b d
 ⟨u6D (u6D (u6K 6 f.c0) (u6K 3 g.c0)) (u6H bd k.c0),
  u6D (u6D (u6K 6 f.c1) (u6K 3 g.c1)) (u6H bd k.c1),
  u6D (u6D (u6K 6 f.c2) (u6K 3 g.c2)) (u6H bd k.c2),
  u6D (u6D (u6K 6 f.c3) (u6K 3 g.c3)) (u6H bd k.c3)⟩
private theorem u6C(L R xLine yLine:u1U)(b d:ZN):
  u6e (u6B L R xLine yLine b d) =
   mro (u6n L) (u6n R) (u6n xLine) (u6n yLine) (u6O b) (u6O d):=by
 unfold u6B mro
 have hsub:u6n (u6m R L)=(u6n R).sub (u6n L):=by
  simp[u6n,u6m,Line.sub,u6N]
 have hshx:u6n (u6l xLine L b)=(u6n xLine).shift (u6n L) (u6O b):=by
  simp[u6n,u6l,Line.shift,u6E,u6I]
 have hshy:u6n (u6l yLine L d)=(u6n yLine).shift (u6n L) (u6O d):=by
  simp[u6n,u6l,Line.shift,u6E,u6I]
 have hm:u6n (u6j (u6m R L) (0,1))=((u6n R).sub (u6n L)).addConst (-1):=by
  rw[←hsub]
  simp only[u6n,u6j,Line.addConst,u6E]
  congr 1
 have hw:u6n (u6j (u6k (u6m R L) (2,0)) (0,1)) =
   (((u6n R).sub (u6n L)).scale 2).addConst (-1):=by
  rw[←hsub]
  simp only[u6n,u6j,u6k,Line.addConst,Line.scale,u6E,u6I]
  congr 1<;>(simp only[u6O];norm_num)
 have hxy:u6n (u6l (u6k (u6l xLine L b) d) (u6l yLine L d) b) =
   (((u6n xLine).shift (u6n L) (u6O b)).scale (u6O d)).shift
    ((u6n yLine).shift (u6n L) (u6O d)) (u6O b):=by
  rw[←hshx, ←hshy];simp[u6n,u6l,u6k,Line.shift,Line.scale,u6E,u6I]
 have hf:=u6d (u6m R L) (u6l xLine L b) (u6l yLine L d)
 have hg:=u6d (u6m R L) (u6j (u6m R L) (0,1))
  (u6l (u6k (u6l xLine L b) d) (u6l yLine L d) b)
 have hk:=u6d (u6m R L) (u6j (u6m R L) (0,1))
  (u6j (u6k (u6m R L) (2,0)) (0,1))
 rw[hsub,hshx,hshy] at hf
 rw[hsub,hm,hxy] at hg
 rw[hsub,hm,hw] at hk
 dsimp only[u6e] at hf hg hk ⊢
 have hf0:=congrArg Cubic.c0 hf;have hf1:=congrArg Cubic.c1 hf
 have hf2:=congrArg Cubic.c2 hf;have hf3:=congrArg Cubic.c3 hf
 have hg0:=congrArg Cubic.c0 hg;have hg1:=congrArg Cubic.c1 hg
 have hg2:=congrArg Cubic.c2 hg;have hg3:=congrArg Cubic.c3 hg
 have hk0:=congrArg Cubic.c0 hk;have hk1:=congrArg Cubic.c1 hk
 have hk2:=congrArg Cubic.c2 hk;have hk3:=congrArg Cubic.c3 hk
 dsimp only at hf0 hf1 hf2 hf3 hg0 hg1 hg2 hg3 hk0 hk1 hk2 hk3
 simp only[u6E,u6L,u6I,Nat.cast_ofNat]
 rw[hf0,hf1,hf2,hf3,hg0,hg1,hg2,hg3,hk0,hk1,hk2,hk3]
private def u6o(p:u1V)(q:u1T)(n:ℕ):ZN:=
 cond (Nat.beq n 0) (0,0)
  (let m:=Nat.sub n 1
   let t:=Nat.mul n m
   let u:=Nat.mul t (Nat.sub (Nat.mul 2 n) 1)
   let tt:=Nat.mul t t
   let t0:=u6K (Nat.mul 60 n) (u6H p.c q.c0)
   let t1:=u6K (Nat.mul 30 t) (u6D (u6H p.c q.c1) (u6H p.l q.c0))
   let t2:=u6K (Nat.mul 10 u) (u6D (u6D (u6H p.c q.c2) (u6H p.l q.c1)) (u6H p.q q.c0))
   let t3:=u6K (Nat.mul 15 tt) (u6D (u6H p.c q.c3) (u6D (u6H p.l q.c2) (u6H p.q q.c1)))
   let t4:=u6H (u6K (Nat.mul 2 u) (Nat.mul 3 t,1)) (u6D (u6H p.l q.c3) (u6H p.q q.c2))
   let t5:=u6H (u6K (Nat.mul 5 tt) (Nat.mul 2 t,1)) (u6H p.q q.c3)
   u6D (u6D (u6D (u6D (u6D t0 t1) t2) t3) t4) t5)
private theorem u6p(p:u1V)(q:u1T)(n:ℕ):
  u6O (u6o p q n)=mre (u6u p) (u6e q) n:=by
 cases n with
 | zero=>simp[u6o,mre,u6O]
 | succ k=>
  have hne:Nat.beq (k+1) 0=false:=rfl
  unfold u6o mre u6u u6e
  rw[hne];simp only[Bool.cond_false,u6E,u6L,u6I]
  have h1:1≤k+1:=by omega
  have h2:1≤2*(k+1):=by omega
  simp only[u6O,Nat.sub_eq,Nat.mul_eq]
  have h1':k+1-1=k:=by omega
  rw[h1']
  push_cast;rw[Nat.cast_sub h2];push_cast;ring
private def u6q(p q:u1V)(n:ℕ):ZN:=
 cond (Nat.beq n 0) (0,0)
  (let m:=Nat.sub n 1
   let t:=Nat.mul n m
   let u:=Nat.mul t (Nat.sub (Nat.mul 2 n) 1)
   let tt:=Nat.mul t t
   let t0:=u6K (Nat.mul 60 n) (u6H p.c q.c)
   let t1:=u6K (Nat.mul 30 t) (u6D (u6H p.c q.l) (u6H p.l q.c))
   let t2:=u6K (Nat.mul 10 u) (u6D (u6D (u6H p.c q.q) (u6H p.l q.l)) (u6H p.q q.c))
   let t3:=u6K (Nat.mul 15 tt) (u6D (u6H p.l q.q) (u6H p.q q.l))
   let t4:=u6H (u6K (Nat.mul 2 u) (Nat.mul 3 t,1)) (u6H p.q q.q)
   u6D (u6D (u6D (u6D t0 t1) t2) t3) t4)
private theorem u6r(p q:u1V)(n:ℕ):
  u6O (u6q p q n)=mrf (u6u p) (u6u q) n:=by
 cases n with
 | zero=>simp[u6q,mrf,u6O]
 | succ k=>
  have hne:Nat.beq (k+1) 0=false:=rfl
  unfold u6q mrf u6u
  rw[hne];simp only[Bool.cond_false,u6E,u6L,u6I]
  have h1:1≤k+1:=by omega
  have h2:1≤2*(k+1):=by omega
  simp only[u6O,Nat.sub_eq,Nat.mul_eq]
  have h1':k+1-1=k:=by omega
  rw[h1']
  push_cast;rw[Nat.cast_sub h2];push_cast;ring
private def u6a(p:u1V)(q:u1T)(l r:ℕ):ZN:=
 cond (Nat.blt l r)
  (cond (Nat.beq l 0) (u6o p q r) (u6M (u6o p q r) (u6o p q l)))
  (0,0)
private theorem u6b(p:u1V)(q:u1T)(l r:ℕ):
  u6O (u6a p q l r)=mqZ (u6u p) (u6e q) l r:=by
 unfold u6a mqZ
 by_cases h:l<r
 · rw[Nat.blt_eq.mpr h,Bool.cond_true,ite_eq_left h]
   by_cases hl:l=0
   · subst hl;simp[u6p]
   · have hb:Nat.beq l 0=false:=by simpa[Bool.eq_false_iff,Nat.beq_eq] using hl
     rw[hb,Bool.cond_false,ite_eq_right hl,u6N,u6p,u6p]
 · have hb:Nat.blt l r=false:=by simpa[Bool.eq_false_iff,Nat.blt_eq] using h
   rw[hb,Bool.cond_false,ite_eq_right h];simp[u6O]
private def u6h(p q:u1V)(l r:ℕ):ZN:=
 cond (Nat.blt l r) (u6M (u6q p q r) (u6q p q l)) (0,0)
private theorem u6i(p q:u1V)(l r:ℕ):
  u6O (u6h p q l r)=mq3 (u6u p) (u6u q) l r:=by
 unfold u6h mq3
 by_cases h:l<r
 · rw[Nat.blt_eq.mpr h,Bool.cond_true,ite_eq_left h,u6N,u6r,u6r]
 · have hb:Nat.blt l r=false:=by simpa[Bool.eq_false_iff,Nat.blt_eq] using h
   rw[hb,Bool.cond_false,ite_eq_right h];simp[u6O]
private def u6z(U0 U1 o0 o1 d:ℕ):u1V:=
 let x:ZN:=(Nat.add U0 1,Nat.mul d o0)
 let y:ZN:=(Nat.add U1 1,Nat.mul d o1)
 u6s (u6K 2 x) (0,Nat.mul 2 o0) y (0,o1)
private theorem u6A(s:Shape)(v:u1S)(d:ℕ):
  u6u (u6z (v.U 0) (v.U 1) (v.order 0) (v.order 1) d)=u5U s v d:=by
 unfold u6z u5U
 rw[u6t]
 congr 1<;>(simp[u6K,u6O,Nat.add_eq,Nat.mul_eq];try ring)
private def u58(col off step cap:ℕ)(sd:u1V)(cl wl:u1U)(ws:ZN)(x c:ℕ):ZN:=
 let n:=u2g (Nat.add c off) (Nat.add step 1) col (mnN cap (Nat.sub x c))
 let b:=u2g (Nat.add x off) step (Nat.add col 1) n
 let L:u1U:=⟨u6J c,(1,0)⟩
 let fixed:u1U:=⟨u6J x,(0,0)⟩
 let falling:u1U:=⟨(col,off),(0,step)⟩
 u6D
  (u6a sd (u6B L fixed cl wl (0,1) ws) 0 b)
  (u6a sd (u6B L falling cl wl (0,1) ws) b n)
private theorem u59(col off step cap:ℕ)(sd:u1V)(cl wl:u1U)(ws:ZN)(x c:ℕ):
  u6O (u58 col off step cap sd cl wl ws x c) =
   Core.aEe ⟨col,off,step,cap,u6u sd,u6n cl,u6n wl,u6O ws⟩ x c:=by
 unfold u58 Core.aEe Core.mrl Core.mrc
 rw[u6E,u6b,u6b,u6C,u6C]
 simp only[u2h,u2j,Nat.add_eq,Nat.sub_eq]
 congr 2<;>simp[u6n,u6J,u6O]
private def u6f(m B J h E U0 U1 o0 o1 d l r k:ℕ):ZN:=
 cond (Nat.blt l r)
  (let D:=Nat.sub 131071 h
   let p:=Nat.sub E 1
   let w:=Nat.mul E d
   let oe:=u5S U0 U1 o0 o1 0 (Nat.add (Nat.div B E) 1)
   let cap:=u5S U0 U1 o0 o1 d oe
   let sd:=u6z U0 U1 o0 o1 d
   let cl:u1U:=⟨(k,w),(0,p)⟩
   let wl:u1U:=⟨(Nat.mul 2 (Nat.mul m lGs),Nat.mul D (Nat.sub (Nat.add w k) 1)),(0,Nat.add 2 (Nat.mul D p))⟩
   let ws:ZN:=(2,Nat.add (Nat.mul 4 h) D)
   let wr0:=u58 k w p cap sd cl wl ws r 0
   let wrJ:=u58 k w p cap sd cl wl ws r (Nat.add J 1)
   let wl0:=u58 k w p cap sd cl wl ws l 0
   let wlJ:=u58 k w p cap sd cl wl ws l (Nat.add J 1)
   let cpDiff:=u6M (u6M wr0 wrJ) (u6M wl0 wlJ)
   let ce:=u2g (Nat.mul (Nat.mul 2 h) l) D (Nat.mul m lGs) (Nat.add B 1)
   let out:=
    cond (Nat.blt ce (Nat.add B 1))
     (let es:=Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.mul 2 h) l) (Nat.mul D ce)) 1) (Nat.mul m lGs)
     let oq:u1V:=⟨(Nat.mul 2 (Nat.add (Nat.mul m lGs) l),
       Nat.mul 2 (Nat.add (Nat.mul (Nat.mul 2 h) l) (Nat.mul D ce))),(0,2),(0,0)⟩
     let R:=Nat.add (mnN l (Nat.sub oe 1)) 1
     let oEnd:=mnN (Nat.sub (Nat.add l 1) es)
      (u2g (Nat.add l w) p (Nat.add ce 1) (u5S U0 U1 o0 o1 d R))
     u6h sd oq (Nat.sub l J) oEnd)
     (0,0)
   u6D cpDiff (u6K 6 out))
  (0,0)
private theorem u6g(s:Shape)(h E:ℕ)(v:u1S)(d l r k:ℕ)(hk:1≤E*d+k):
  u6O (u6f s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) d l r k) =
   u2a s h E v d l r k:=by
 unfold u6f u2a
 by_cases hlr:l<r
 · rw[Nat.blt_eq.mpr hlr,Bool.cond_true,ite_eq_left hlr]
   rw[u6E,u6N,u6N,u6N,u6L,
    u59,u59,u59,u59]
   have hC:(⟨k,E*d,E-1,u5S (v.U 0) (v.U 1) (v.order 0) (v.order 1) d
     (u5S (v.U 0) (v.U 1) (v.order 0) (v.order 1) 0 (s.B/E+1)),
     u6u (u6z (v.U 0) (v.U 1) (v.order 0) (v.order 1) d),
     u6n ⟨(k,E*d),(0,E-1)⟩,
     u6n ⟨(2*(s.m*lGs),(131071-h)*(E*d+k-1)),(0,2+(131071-h)*(E-1))⟩,
     u6O (2,4*h+(131071-h))⟩:Core)=u1W s h E v d k:=by
    unfold u1W u4o
    rw[u5T s v 0,u5T s v d,u6A s v d]
    congr 1
    · simp[u6n,u6O]
    · simp only[u6n,u6O];congr 1
      · push_cast;rw[Nat.cast_sub hk];push_cast;ring
      · push_cast;ring
    · simp[u6O];ring
   have hCoreEq:∀x c,
     Core.aEe ⟨k,Nat.mul E d,Nat.sub E 1,
      u5S (v.U 0) (v.U 1) (v.order 0) (v.order 1) d
       (u5S (v.U 0) (v.U 1) (v.order 0) (v.order 1) 0 (Nat.add (Nat.div s.B E) 1)),
      u6u (u6z (v.U 0) (v.U 1) (v.order 0) (v.order 1) d),
      u6n ⟨(k,Nat.mul E d),(0,Nat.sub E 1)⟩,
      u6n ⟨(Nat.mul 2 (Nat.mul s.m lGs),
       Nat.mul (Nat.sub 131071 h) (Nat.sub (Nat.add (Nat.mul E d) k) 1)),
       (0,Nat.add 2 (Nat.mul (Nat.sub 131071 h) (Nat.sub E 1)))⟩,
      u6O (2,Nat.add (Nat.mul 4 h) (Nat.sub 131071 h))⟩ x c =
     Core.aEe (u1W s h E v d k) x c:=by
    intro x c
    simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq,mIf]
    rw[hC]
   rw[hCoreEq,hCoreEq,hCoreEq,hCoreEq]
   unfold mqX u4r
   congr 1
   congr 1
   simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq,mIf,u2h]
   have hce:mq6 (2*h*l) (131071-h) (s.m*lGs) (s.B+1)=u13 s h l:=rfl
   rw[hce]
   by_cases hlt:u13 s h l<s.B+1
   · rw[Nat.blt_eq.mpr hlt,Bool.cond_true,ite_eq_left hlt,u6i,u6A s v d]
     simp only[u2j,u2h,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
     rw[u5T s v 0,u5T s v d]
     congr 1
     · unfold u6u u4s u51
       simp only[u6O,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
       congr 1;ring
   · have hb:Nat.blt (u13 s h l) (s.B+1)=false:=by
      simpa[Bool.eq_false_iff,Nat.blt_eq] using hlt
     rw[hb,Bool.cond_false,ite_eq_right hlt];simp[u6O]
 · have hb:Nat.blt l r=false:=by simpa[Bool.eq_false_iff,Nat.blt_eq] using hlr
   rw[hb,Bool.cond_false,ite_eq_right hlr];simp[u6O]
private def u56(m B h n i:ℕ):ℕ:=
 cond (Nat.beq i 0) 0
  (u2g (Nat.mul (Nat.sub 131071 h) (Nat.sub (Nat.add B 1) i)) (Nat.mul 2 h) (Nat.mul m lGs) n)
private theorem u57(s:Shape)(h n i:ℕ):
  u56 s.m s.B h n i=boundary s h n i:=by
 unfold u56 boundary
 by_cases hi:i=0
 · subst hi;simp
 · have hb:Nat.beq i 0=false:=by simpa[Bool.eq_false_iff,Nat.beq_eq] using hi
   rw[hb,Bool.cond_false,ite_eq_right hi,u2h];rfl
private def u6v(m B J h E U0 U1 o0 o1 n i:ℕ):ZN:=
 let l:=u56 m B h n i
 let r:=u56 m B h n (Nat.add i 1)
 let k:=Nat.sub (Nat.add B 1) i
 u6M (u6f m B J h E U0 U1 o0 o1 0 l r k) (u6f m B J h E U0 U1 o0 o1 1 l r k)
private theorem u6w(s:Shape)(h E:ℕ)(v:u1S)(n i:ℕ)(hi:i<s.B+1):
  u6O (u6v s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) n i) =
   u5N s h E v n i:=by
 unfold u6v u5N
 rw[u6N,u57,u57,Nat.add_eq,Nat.sub_eq,Nat.add_eq,
  u6g s h E v 0 _ _ _ (by omega),
  u6g s h E v 1 _ _ _ (by omega)]
private def u6x(m B J h E U0 U1 o0 o1 n:ℕ):ℕ→ZN×ZN
 | 0=>((0,0),(0,0))
 | k+1=>
  let prev:=u6x m B J h E U0 U1 o0 o1 n k
  (u6D prev.1 (u6v m B J h E U0 U1 o0 o1 n k),
   u6D prev.2 (u6v m B J (Nat.add h 1) E U0 U1 o0 o1 n k))
private theorem u6y(s:Shape)(h E:ℕ)(v:u1S)(n count:ℕ)(hc:count≤ s.B+1):
  u6O (u6x s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) n count).1 =
   (scan (u5M s h E v n) 0 count).base ∧
  u6O (u6x s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) n count).2 =
   (scan (u5M s h E v n) 0 count).slope ∧
  (scan (u5M s h E v n) 0 count).ok=true:=by
 induction count with
 | zero=>simp[u6x,scan,u6O]
 | succ k ih=>
  obtain⟨hb,hs,hok⟩:=ih (by omega)
  unfold u6x scan mi2.Row.add
  simp only[Nat.zero_add,u5M,u6E,hb,hs,hok,Bool.and_self]
  exact⟨by rw[u6w s h E v n k (by omega)],
      by rw[Nat.add_eq,u6w s (h+1) E v n k (by omega)],trivial⟩
def u10(s:Shape)(h E:ℕ)(v:u1S)(n count left next:ℕ):Bool:=
 let res:=u6x s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) n count
 u6F res.1 left && u6F res.2 next
theorem u12(s:Shape)(N P h E:ℕ)(v:u1S)(n count left next cost costNext:ℕ)
  (hn:s.J+u4o s E v=n)(hc:count≤ s.B+1)(hJ:s.J<2*h)
  (hb:boundary s h n count=n)(hbNext:boundary s (h+1) n count=n)
  (hs:u10 s h E v n count left next=true)
  (hl:6*u5P v N P h=(cost:ℤ))(hr:6*u5P v N P (h+1)=(costNext:ℤ))
  (hp:cost<left)(hd:left+costNext≤next+cost):
  u1Q s N P h E v:=by
 unfold u10 at hs
 rw[Bool.and_eq_true] at hs
 have hval:=u6y s h E v n count hc
 have hscan:scan (u5M s h E v n) 0 count=⟨true,(left:ℤ),(next:ℤ)⟩:=by
  cases hsc:scan (u5M s h E v n) 0 count with
  | mk ok base slope=>
   rw[hsc] at hval
   dsimp only at hval
   rw[hval.2.2, ←hval.1, ←hval.2.1,u6G hs.1,u6G hs.2]
 exact u11 s N P h E v n count (left:ℤ) (next:ℤ) (cost:ℤ) (costNext:ℤ)
  hn hc hJ hb hbNext hscan hl hr (by exact_mod_cast hp) (by exact_mod_cast hd)
end
end fAU.u1R
namespace fAU.u1R
open mnV (mnj)
open mnX (mqc mp5)
theorem u5X{lo h E:ℕ}{b:mnj}{v:u1S}
  (hl:lo≤h)(hh:h<131071)(hf:lo+1≤131071)
  (hj:b.shape.J≤131071-(lo+1))(he:0<E)
  (hc:u1Q b.shape b.mnE b.mnI lo E v):
  mp5 h b.mnE b.mnI v.U< mqc lGs h b.shape E v.U v.order:=by
 unfold u1Q at hc
 rw[u1Y b lo E v (by omega) (by omega) he,
  u1Y b (lo+1) E v hf hj he] at hc
 exact u5Y hl hh (by omega) (by omega)
end fAU.u1R
end Z7000FarTerm0
section Z7000FarTerm1
set_option autoImplicit true
set_option maxRecDepth 18000
set_option maxHeartbeats 0
namespace fAU.uWr
open u1R
open mn6 (mox moy mpc)
def uYM:mnl.mnj:=⟨⟨2407,3400,663,550000⟩,391075862675456,3380937551023⟩
private theorem u2k:mox 3400 663 663 63=146480880 :=Kq
private theorem u2l:mox 3400 663 726 63=982193520 :=Kq
private theorem u2X:mox 3400 663 663 126=1128674400:=
 moy u2k u2l rfl rfl rfl
private theorem u28:mox 3400 663 789 63=2596802565 :=Kq
private theorem u3j:mox 3400 663 852 64=5044197520 :=Kq
private theorem u3u:mox 3400 663 789 127=7641000085:=
 moy u28 u3j rfl rfl rfl
private theorem u3F:mox 3400 663 663 253=8769674485:=
 moy u2X u3u rfl rfl rfl
private theorem u3Q:mox 3400 663 916 63=8027041260 :=Kq
private theorem u31:mox 3400 663 979 64=11923208400 :=Kq
private theorem u4c:mox 3400 663 916 127=19950249660:=
 moy u3Q u31 rfl rfl rfl
private theorem u2m:mox 3400 663 1043 63=16043323170 :=Kq
private theorem u2x:mox 3400 663 1106 64=21232666032 :=Kq
private theorem u2I:mox 3400 663 1043 127=37275989202:=
 moy u2m u2x rfl rfl rfl
private theorem u2Q:mox 3400 663 916 254=57226238862:=
 moy u4c u2I rfl rfl rfl
private theorem u2R:mox 3400 663 663 507=65995913347:=
 moy u3F u2Q rfl rfl rfl
private theorem u2S:mox 3400 663 1170 63=26258503908 :=Kq
private theorem u2T:mox 3400 663 1233 64=32579280880 :=Kq
private theorem u2U:mox 3400 663 1170 127=58837784788:=
 moy u2S u2T rfl rfl rfl
private theorem u2V:mox 3400 663 1297 63=38267689047 :=Kq
private theorem u2W:mox 3400 663 1360 64=45169667712 :=Kq
private theorem u2Y:mox 3400 663 1297 127=83437356759:=
 moy u2V u2W rfl rfl rfl
private theorem u2Z:mox 3400 663 1170 254=142275141547:=
 moy u2U u2Y rfl rfl rfl
private theorem u20:mox 3400 663 1424 63=50334828096 :=Kq
private theorem u21:mox 3400 663 1487 64=56754311040 :=Kq
private theorem u22:mox 3400 663 1424 127=107089139136:=
 moy u20 u21 rfl rfl rfl
private theorem u23:mox 3400 663 1551 63=61063753044 :=Kq
private theorem u24:mox 3400 663 1614 64=66968118400 :=Kq
private theorem u25:mox 3400 663 1551 127=128031871444:=
 moy u23 u24 rfl rfl rfl
private theorem u26:mox 3400 663 1424 254=235121010580:=
 moy u22 u25 rfl rfl rfl
private theorem u27:mox 3400 663 1170 508=377396152127:=
 moy u2Z u26 rfl rfl rfl
private theorem u29:mox 3400 663 663 1015=443392065474:=
 moy u2R u27 rfl rfl rfl
private theorem u3a:mox 3400 663 1678 63=70443261336 :=Kq
private theorem u3b:mox 3400 663 1741 64=75811089792 :=Kq
private theorem u3c:mox 3400 663 1678 127=146254351128:=
 moy u3a u3b rfl rfl rfl
private theorem u3d:mox 3400 663 1805 63=78473352972 :=Kq
private theorem u3e:mox 3400 663 1868 64=83283225216 :=Kq
private theorem u3f:mox 3400 663 1805 127=161756578188:=
 moy u3d u3e rfl rfl rfl
private theorem u3g:mox 3400 663 1678 254=308010929316:=
 moy u3c u3f rfl rfl rfl
private theorem u3h:mox 3400 663 1932 63=85154027952 :=Kq
private theorem u3i:mox 3400 663 1995 64=89384524672 :=Kq
private theorem u3k:mox 3400 663 1932 127=174538552624:=
 moy u3h u3i rfl rfl rfl
private theorem u3l:mox 3400 663 2059 63=90485286276 :=Kq
private theorem u3m:mox 3400 663 2122 64=94114988160 :=Kq
private theorem u3n:mox 3400 663 2059 127=184600274436:=
 moy u3l u3m rfl rfl rfl
private theorem u3o:mox 3400 663 1932 254=359138827060:=
 moy u3k u3n rfl rfl rfl
private theorem u3p:mox 3400 663 1678 508=667149756376:=
 moy u3g u3o rfl rfl rfl
private theorem u3q:mox 3400 663 2186 63=94467127944 :=Kq
private theorem u3r:mox 3400 663 2249 64=97474615680 :=Kq
private theorem u3s:mox 3400 663 2186 127=191941743624:=
 moy u3q u3r rfl rfl rfl
private theorem u3t:mox 3400 663 2313 63=97099552956 :=Kq
private theorem u3v:mox 3400 663 2376 64=99463407232 :=Kq
private theorem u3w:mox 3400 663 2313 127=196562960188:=
 moy u3t u3v rfl rfl rfl
private theorem u3x:mox 3400 663 2186 254=388504703812:=
 moy u3s u3w rfl rfl rfl
private theorem u3y:mox 3400 663 2440 63=98382561312 :=Kq
private theorem u3z:mox 3400 663 2503 64=100081362816 :=Kq
private theorem u3A:mox 3400 663 2440 127=198463924128:=
 moy u3y u3z rfl rfl rfl
private theorem u3B:mox 3400 663 2567 63=98316153012 :=Kq
private theorem u3C:mox 3400 663 2630 64=99328482432 :=Kq
private theorem u3D:mox 3400 663 2567 127=197644635444:=
 moy u3B u3C rfl rfl rfl
private theorem u3E:mox 3400 663 2440 254=396108559572:=
 moy u3A u3D rfl rfl rfl
private theorem u3G:mox 3400 663 2186 508=784613263384:=
 moy u3x u3E rfl rfl rfl
private theorem u3H:mox 3400 663 1678 1016=1451763019760:=
 moy u3p u3G rfl rfl rfl
private theorem u3I:mox 3400 663 663 2031=1895155085234:=
 moy u29 u3H rfl rfl rfl
private theorem u3J:mox 3400 663 2694 63=96900328056 :=Kq
private theorem u3K:mox 3400 663 2757 64=97204766080 :=Kq
private theorem u3L:mox 3400 663 2694 127=194105094136:=
 moy u3J u3K rfl rfl rfl
private theorem u3M:mox 3400 663 2821 63=94135086444 :=Kq
private theorem u3N:mox 3400 663 2884 64=93710213760 :=Kq
private theorem u3O:mox 3400 663 2821 127=187845300204:=
 moy u3M u3N rfl rfl rfl
private theorem u3P:mox 3400 663 2694 254=381950394340:=
 moy u3L u3O rfl rfl rfl
private theorem u3R:mox 3400 663 2948 63=90020428176 :=Kq
private theorem u3S:mox 3400 663 3011 64=88844825472 :=Kq
private theorem u3T:mox 3400 663 2948 127=178865253648:=
 moy u3R u3S rfl rfl rfl
private theorem u3U:mox 3400 663 3075 63=84556353252 :=Kq
private theorem u3V:mox 3400 663 3138 64=82608601216 :=Kq
private theorem u3W:mox 3400 663 3075 127=167164954468:=
 moy u3U u3V rfl rfl rfl
private theorem u3X:mox 3400 663 2948 254=346030208116:=
 moy u3T u3W rfl rfl rfl
private theorem u3Y:mox 3400 663 2694 508=727980602456:=
 moy u3P u3X rfl rfl rfl
private theorem u3Z:mox 3400 663 3202 63=77742861672 :=Kq
private theorem u30:mox 3400 663 3265 64=75001540992 :=Kq
private theorem u32:mox 3400 663 3202 127=152744402664:=
 moy u3Z u30 rfl rfl rfl
private theorem u33:mox 3400 663 3329 63=69579953436 :=Kq
private theorem u34:mox 3400 663 3392 64=66055739991 :=Kq
private theorem u35:mox 3400 663 3329 127=135635693427:=
 moy u33 u34 rfl rfl rfl
private theorem u36:mox 3400 663 3202 254=288380096091:=
 moy u32 u35 rfl rfl rfl
private theorem u37:mox 3400 663 3456 63=60349244989 :=Kq
private theorem u38:mox 3400 663 3519 64=56533123636 :=Kq
private theorem u39:mox 3400 663 3456 127=116882368625:=
 moy u37 u38 rfl rfl rfl
private theorem u4a:mox 3400 663 3583 63=50959487483 :=Kq
private theorem u4b:mox 3400 663 3646 64=47046517501 :=Kq
private theorem u4d:mox 3400 663 3583 127=98006004984:=
 moy u4a u4b rfl rfl rfl
private theorem u4e:mox 3400 663 3456 254=214888373609:=
 moy u39 u4d rfl rfl rfl
private theorem u4f:mox 3400 663 3202 508=503268469700:=
 moy u36 u4e rfl rfl rfl
private theorem u4g:mox 3400 663 2694 1016=1231249072156:=
 moy u3Y u4f rfl rfl rfl
private theorem u4h:mox 3400 663 3710 63=41737073874 :=Kq
private theorem u4i:mox 3400 663 3773 64=37859121173 :=Kq
private theorem u4j:mox 3400 663 3710 127=79596195047:=
 moy u4h u4i rfl rfl rfl
private theorem u4k:mox 3400 663 3837 63=32931770162 :=Kq
private theorem u4l:mox 3400 663 3900 64=29215260012 :=Kq
private theorem u4m:mox 3400 663 3837 127=62147030174:=
 moy u4k u4l rfl rfl rfl
private theorem u2n:mox 3400 663 3710 254=141743225221:=
 moy u4j u4m rfl rfl rfl
private theorem u2o:mox 3400 663 3964 63=24774825508 :=Kq
private theorem u2p:mox 3400 663 4027 64=21335292954 :=Kq
private theorem u2q:mox 3400 663 3964 127=46110118462:=
 moy u2o u2p rfl rfl rfl
private theorem u2r:mox 3400 663 4091 63=17440494585 :=Kq
private theorem u2s:mox 3400 663 4154 64=14382942960 :=Kq
private theorem u2t:mox 3400 663 4091 127=31823437545:=
 moy u2r u2s rfl rfl rfl
private theorem u2u:mox 3400 663 3964 254=77933556007:=
 moy u2q u2t rfl rfl rfl
private theorem u2v:mox 3400 663 3710 508=219676781228:=
 moy u2n u2u rfl rfl rfl
private theorem u2w:mox 3400 663 4218 63=11178196749 :=Kq
private theorem u2y:mox 3400 663 4281 64=8652404376 :=Kq
private theorem u2z:mox 3400 663 4218 127=19830601125:=
 moy u2w u2y rfl rfl rfl
private theorem u2A:mox 3400 663 4345 63=6188663000 :=Kq
private theorem u2B:mox 3400 663 4408 64=4276282456 :=Kq
private theorem u2C:mox 3400 663 4345 127=10464945456:=
 moy u2A u2B rfl rfl rfl
private theorem u2D:mox 3400 663 4218 254=30295546581:=
 moy u2z u2C rfl rfl rfl
private theorem u2E:mox 3400 663 4472 63=2592872944 :=Kq
private theorem u2F:mox 3400 663 4535 64=1377480144 :=Kq
private theorem u2G:mox 3400 663 4472 127=3970353088:=
 moy u2E u2F rfl rfl rfl
private theorem u2H:mox 3400 663 4599 63=511812288 :=Kq
private theorem u2J:mox 3400 663 4662 64=78900448 :=Kq
private theorem u2K:mox 3400 663 4599 127=590712736:=
 moy u2H u2J rfl rfl rfl
private theorem u2L:mox 3400 663 4472 254=4561065824:=
 moy u2G u2K rfl rfl rfl
private theorem u2M:mox 3400 663 4218 508=34856612405:=
 moy u2D u2L rfl rfl rfl
private theorem u2N:mox 3400 663 3710 1016=254533393633:=
 moy u2v u2M rfl rfl rfl
private theorem u2O:mox 3400 663 2694 2032=1485782465789:=
 moy u4g u2N rfl rfl rfl
private theorem u2P:mox 3400 663 663 4063=3380937551023:=
 moy u3I u2O rfl rfl rfl
private theorem u4n:mpc 3400 663=3380937551023:=u2P
theorem uWA:mn9.mnS uYM:=
 mn9.checked uYM rfl rfl rfl rfl rfl
  (by decide) (by decide) Kq (by decide) u4n
def witness:ℕ→u1S
 | 1=>⟨![327381,222619],![0,1129321]⟩
 | 2=>⟨![327381,222619],![0,1095099]⟩
 | 3=>⟨![327381,222619],![0,1062890]⟩
 | 4=>⟨![329406,220594],![0,564661]⟩
 | 5=>⟨![331252,218748],![0,350857]⟩
 | 6=>⟨![336654,213346],![0,239327]⟩
 | 7=>⟨![337745,212255],![0,173742]⟩
 | 8=>⟨![342893,207107],![0,131892]⟩
 | 9=>⟨![348098,201902],![0,103548]⟩
 | 10=>⟨![352330,197670],![0,83461]⟩
 | 11=>⟨![358759,191241],![0,68704]⟩
 | 12=>⟨![364357,185643],![0,57545]⟩
 | 13=>⟨![370263,179737],![0,48902]⟩
 | 14=>⟨![376597,173403],![0,42071]⟩
 | 15=>⟨![383485,166515],![0,36578]⟩
 | 16=>⟨![392566,157434],![0,32095]⟩
 | 17=>⟨![401332,148668],![0,28389]⟩
 | 18=>⟨![409516,140484],![0,25290]⟩
 | 19=>⟨![420634,129366],![0,22672]⟩
 | 20=>⟨![429772,120228],![0,20441]⟩
 | 21=>⟨![435878,114122],![0,18523]⟩
 | 22=>⟨![446193,103807],![0,16864]⟩
 | 23=>⟨![452580,97420],![0,15418]⟩
 | 24=>⟨![459787,90213],![0,14150]⟩
 | 25=>⟨![467478,82522],![0,13033]⟩
 | 26=>⟨![474449,75551],![0,12043]⟩
 | 27=>⟨![480689,69311],![0,11161]⟩
 | 28=>⟨![457502,92498],![0,10373]⟩
 | 29=>⟨![462954,87046],![0,9666]⟩
 | 30=>⟨![467984,82016],![0,9028]⟩
 | 31=>⟨![472596,77404],![0,8452]⟩
 | 32=>⟨![463704,86296],![0,7929]⟩
 | 33=>⟨![467637,82363],![0,7453]⟩
 | 34=>⟨![469414,80586],![0,7019]⟩
 | 35=>⟨![472871,77129],![0,6622]⟩
 | 36=>⟨![462922,87078],![0,6257]⟩
 | 37=>⟨![464495,85505],![0,5922]⟩
 | 38=>⟨![465878,84122],![0,5613]⟩
 | 39=>⟨![467298,82702],![0,5327]⟩
 | 40=>⟨![467266,82734],![0,5063]⟩
 | 41=>⟨![465941,84059],![0,4818]⟩
 | 42=>⟨![471804,78196],![0,4591]⟩
 | 43=>⟨![461037,88963],![0,4379]⟩
 | 44=>⟨![427874,122126],![0,4181]⟩
 | 45=>⟨![406056,143944],![0,3997]⟩
 | 46=>⟨![390710,159290],![0,3824]⟩
 | 47=>⟨![379431,170569],![0,3663]⟩
 | 48=>⟨![370927,179073],![0,3511]⟩
 | 49=>⟨![364256,185744],![0,3369]⟩
 | 50=>⟨![358962,191038],![0,3235]⟩
 | 51=>⟨![400859,149141],![0,3109]⟩
 | 52=>⟨![398171,151829],![0,2990]⟩
 | 53=>⟨![395955,154045],![0,2878]⟩
 | 54=>⟨![394089,155911],![0,2772]⟩
 | 55=>⟨![392504,157496],![0,2672]⟩
 | 56=>⟨![391148,158852],![0,2577]⟩
 | 57=>⟨![390002,159998],![0,2487]⟩
 | 58=>⟨![388992,161008],![0,2402]⟩
 | 59=>⟨![380000,170000],![0,2321]⟩
 | 60=>⟨![367351,182649],![0,2244]⟩
 | 61=>⟨![356682,193318],![0,2171]⟩
 | 62=>⟨![356082,193918],![0,2101]⟩
 | 63=>⟨![345567,204433],![0,2035]⟩
 | 64=>⟨![345088,204912],![0,1972]⟩
 | 65=>⟨![281125,268875],![0,1911]⟩
 | 66=>⟨![280635,269365],![0,1854]⟩
 | 67=>⟨![280188,269812],![0,1799]⟩
 | 68=>⟨![279804,270196],![0,1746]⟩
 | 69=>⟨![279438,270562],![0,1696]⟩
 | 70=>⟨![279115,270885],![0,1647]⟩
 | 71=>⟨![278816,271184],![0,1601]⟩
 | 72=>⟨![278551,271449],![0,1557]⟩
 | 73=>⟨![278306,271694],![0,1515]⟩
 | 74=>⟨![275000,275000],![0,0]⟩
 | _=>⟨![0,0],![0,0]⟩
private theorem u4B:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 1 (witness 1):=by
 apply u12 _ _ _ _ _ _ 664 41 41107740075075678696817171200 41107998976199122655270246400 41058285387989194562757312960 41058288065701472073120259200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4L:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 2 (witness 2):=by
 apply u12 _ _ _ _ _ _ 664 41 41107740075075678696817171200 41107998976199122655270246400 41058285387989194562757312960 41058288065701472073120259200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4W:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 3 (witness 3):=by
 apply u12 _ _ _ _ _ _ 664 41 41107740075075678696817171200 41107998976199122655270246400 41058285387989194562757312960 41058288065701472073120259200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u47:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 4 (witness 4):=by
 apply u12 _ _ _ _ _ _ 664 41 40985771474935485680856847200 40986029607887107410408518400 40936507926271014812410560960 40936510603983292322773507200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5i:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 5 (witness 5):=by
 apply u12 _ _ _ _ _ _ 664 41 40870553791458442101241332960 40870811198756266313876709120 40821470801775401805156565440 40821473479487679315519511680
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5t:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 6 (witness 6):=by
 apply u12 _ _ _ _ _ _ 664 41 40511305168776478862360488800 40511560313486482917777273600 40462785161818262359191437760 40462787839530539869554384000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5E:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 7 (witness 7):=by
 apply u12 _ _ _ _ _ _ 665 41 40434331081222468101654754560 40434585666092045246047593600 40386354935795858196596376000 40386357613508135706959322240
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5K:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 8 (witness 8):=by
 apply u12 _ _ _ _ _ _ 665 41 40054588717130029530935343360 40054840836635336919820047360 40007623316023853827310600640 40007625993736131337673546880
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5L:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 9 (witness 9):=by
 apply u12 _ _ _ _ _ _ 665 41 39640393609245303464878054560 39640643071452530525008876320 39594351652114671181631701440 39594354329826948691994647680
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4C:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 10 (witness 10):=by
 apply u12 _ _ _ _ _ _ 666 41 39280777153368549499742620320 39281024253892276477022839200 39235844483162789478598296000 39235847160875066988961242240
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4D:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 11 (witness 11):=by
 apply u12 _ _ _ _ _ _ 666 41 38696245762410332366266713600 38696489111470350090940646400 38652623936836993055561204160 38652626614549270565924150400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4E:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 12 (witness 12):=by
 apply u12 _ _ _ _ _ _ 667 41 38149191816945250515821475840 38149431641350497213553802880 38106874109483295598789640640 38106876787195573109152586880
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4F:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 13 (witness 13):=by
 apply u12 _ _ _ _ _ _ 667 41 37533741567354111342819479040 37533977436275562877571980800 37492835480487023219603259840 37492838158199300729966206080
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4G:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 14 (witness 14):=by
 apply u12 _ _ _ _ _ _ 668 41 36830064396251659887050135040 36830295766406122362261936000 36790638360524702735326626240 36790641038236980245689572480
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4H:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 15 (witness 15):=by
 apply u12 _ _ _ _ _ _ 668 41 36013487168115731514509233920 36013713325235334409241145600 35975736168888667782186648000 35975738846600945292549594240
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4I:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 16 (witness 16):=by
 apply u12 _ _ _ _ _ _ 668 41 34855465358218037006144210400 34855684187973028041297384000 34819720788246373328852468160 34819723465958650839215414400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4J:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 17 (witness 17):=by
 apply u12 _ _ _ _ _ _ 669 41 33649361929444470896141451360 33649573128470273546840790720 33615702151153470883316744640 33615704828865748393679690880
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem gWh:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 18 (witness 18):=by
 apply u12 _ _ _ _ _ _ 669 41 32445123614174904040882461600 32445327201897917416849279200 32413502393756568789292532160 32413505071468846299655478400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4K:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 19 (witness 19):=by
 apply u12 _ _ _ _ _ _ 669 41 30688434939849182055913917600 30688627483160747681278471200 30659457112663053807228404160 30659459790375331317591350400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4M:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 20 (witness 20):=by
 apply u12 _ _ _ _ _ _ 669 41 29140185102338575422066180960 29140367909316642685801350720 29113550480494684755123618240 29113553158206962265486564480
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4N:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 21 (witness 21):=by
 apply u12 _ _ _ _ _ _ 670 41 28053021792280144314060070560 28053197739934261111319375520 28028159776410770931375522240 28028162454123048441738468480
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4O:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 22 (witness 22):=by
 apply u12 _ _ _ _ _ _ 670 41 26121324819008353773735751680 26121488652451994617769748480 26099197713582365688284168640 26099200391294643198647114880
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4P:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 23 (witness 23):=by
 apply u12 _ _ _ _ _ _ 670 41 24864942531587226280903968480 24865098463750309118341856640 24844719055564662892332696000 24844721733276940402695642240
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4Q:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 24 (witness 24):=by
 apply u12 _ _ _ _ _ _ 670 41 23392113610834236750515953920 23392260300270784963684573440 23374010338089338626930491840 23374013015801616137293438080
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4R:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 25 (witness 25):=by
 apply u12 _ _ _ _ _ _ 670 41 21755827846675908735709347360 21755964280514650149639201120 21740007405215191157366178240 21740010082927468667729124480
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4S:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 26 (witness 26):=by
 apply u12 _ _ _ _ _ _ 670 41 20215091780314579618508304000 20215218558582834806633832000 20201414342135674796558631360 20201417019847952306921577600
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4T:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 27 (witness 27):=by
 apply u12 _ _ _ _ _ _ 670 41 18789434011457515604688739200 18789551855491172669261611200 18777738638039272328264794560 18777741315751549838627740800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4U:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 28 (witness 28):=by
 apply u12 _ _ _ _ _ _ 672 42 23863764946472169423814422720 23863914302109543650634798240 23846636360945565397553365440 23846639038657842907916311680
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4V:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 29 (witness 29):=by
 apply u12 _ _ _ _ _ _ 673 42 22724781640373412830285956800 22724923859593564304822817600 22709229131414861080375181760 22709231809127138590738128000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4X:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 30 (witness 30):=by
 apply u12 _ _ _ _ _ _ 673 42 21644224319469680242121304000 21644359768058154799206528000 21630168652807291229279732160 21630171330519568739642678400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4Y:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 31 (witness 31):=by
 apply u12 _ _ _ _ _ _ 673 42 20628391539279379266671071680 20628520623872262319538741760 20615736972055226617638797760 20615739649767504128001744000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u4Z:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 32 (witness 32):=by
 apply u12 _ _ _ _ _ _ 674 42 22564351605085416279484293600 22564492619666759896853901600 22550143130948560221843341760 22550145808660837732206288000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u40:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 33 (witness 33):=by
 apply u12 _ _ _ _ _ _ 675 42 21718552891661049707547621120 21718688605158105750273528960 21705523927166800191321915840 21705526604879077701684862080
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u41:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 34 (witness 34):=by
 apply u12 _ _ _ _ _ _ 675 42 21330480112153888143528050400 21330613357205028649255778400 21318195719892512841137242560 21318198397604790351500188800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u42:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 35 (witness 35):=by
 apply u12 _ _ _ _ _ _ 675 42 20565719446180130069654730240 20565847899646562927287088640 20554492563174095492689805760 20554495240886373003052752000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u43:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 36 (witness 36):=by
 apply u12 _ _ _ _ _ _ 677 42 22728659978549461290930218880 22728801706131147367563681120 22716002708521451786526114240 22716005386233729296889060480
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u44:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 37 (witness 37):=by
 apply u12 _ _ _ _ _ _ 678 42 22393632348546263246350863360 22393771935030095882984709120 22381673989054426643367576000 22381676666766704153730522240
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u45:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 38 (witness 38):=by
 apply u12 _ _ _ _ _ _ 678 42 22096742654857954614495864480 22096880339973296802560667360 22085426030676006259580322240 22085428708388283769943268480
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u46:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 39 (witness 39):=by
 apply u12 _ _ _ _ _ _ 679 42 21789674910191062391013655200 21789810630704563660652352480 21779010941525852635402453440 21779013619238130145765399680
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u48:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 40 (witness 40):=by
 apply u12 _ _ _ _ _ _ 680 42 21796187682195823779336836160 21796323367487833520664262560 21785941083132177456141812160 21785943760844454966504758400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u49:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 41 (witness 41):=by
 apply u12 _ _ _ _ _ _ 681 42 22081875574533094043247813120 22082012934626875665996328320 22071879702602763231925748160 22071882380315040742288694400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5a:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 42 (witness 42):=by
 apply u12 _ _ _ _ _ _ 681 42 20800427828027002811038382400 20800557258765484828990946400 20791644972481629258461069760 20791647650193906768824016000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5b:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 43 (witness 43):=by
 apply u12 _ _ _ _ _ _ 684 43 23122613425026451417055213760 23122756985405600124308638080 23112973769827964694591291840 23112976447540242204954238080
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5c:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 44 (witness 44):=by
 apply u12 _ _ _ _ _ _ 693 43 29453020681828385843490240000 29453202519536958996934800000 29442380141657036162386215360 29442382819369313672749161600
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5d:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 45 (witness 45):=by
 apply u12 _ _ _ _ _ _ 700 44 32940323930630833492716270720 32940526522290605847576031680 32930968473906356740317888960 32930971151618634250680835200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5e:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 46 (witness 46):=by
 apply u12 _ _ _ _ _ _ 705 45 35071117888059709203229083360 35071332978547728366310141920 35063542028338289564386968000 35063544706050567074749914240
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5f:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 47 (witness 47):=by
 apply u12 _ _ _ _ _ _ 710 45 36467660985709171694258868480 36467884161140709796668414720 36461824893281961545458368960 36461827570994239055821315200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5g:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 48 (witness 48):=by
 apply u12 _ _ _ _ _ _ 715 45 37425633488315043597079580160 37425862142167928750461463040 37421343594079169698730197440 37421346271791447209093143680
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5h:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 49 (witness 49):=by
 apply u12 _ _ _ _ _ _ 719 46 38120022976645275320145395520 38120255564997769533787608000 38117033272819549448594112960 38117035950531826958957059200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5j:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 50 (witness 50):=by
 apply u12 _ _ _ _ _ _ 723 46 38635400485090839901880977920 38635635976046201047631607360 38633450190162841917224763840 38633452867875119427587710080
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5k:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 51 (witness 51):=by
 apply u12 _ _ _ _ _ _ 711 45 33687403093398935372534006400 33687609295309925483806588800 33682878164825011375937012160 33682880842537288886299958400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5l:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 52 (witness 52):=by
 apply u12 _ _ _ _ _ _ 714 45 34063618820032369803358310400 34063827144155827881565478400 34059846122810516751200141760 34059848800522794261563088000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5m:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 53 (witness 53):=by
 apply u12 _ _ _ _ _ _ 717 46 34367636730409105367740320000 34367846762148420136886899200 34364500410972322024851096000 34364503088684599535214042240
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5n:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 54 (witness 54):=by
 apply u12 _ _ _ _ _ _ 720 46 34619364631907489398834022400 34619576077161920136371500800 34616747404428137686629466560 34616750082140415196992412800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5o:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 55 (witness 55):=by
 apply u12 _ _ _ _ _ _ 722 46 34830145642582285768397664000 34830358276589386756999027200 34827928316773705912627085760 34827930994485983422990032000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5p:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 56 (witness 56):=by
 apply u12 _ _ _ _ _ _ 724 46 35008276460643687735595052640 35008490106992574005271878880 35006352080567814753489109440 35006354758280092263852055680
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5q:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 57 (witness 57):=by
 apply u12 _ _ _ _ _ _ 723 46 35157256550152353815255380800 35157471051652272752780149920 35155529132227134766846165440 35155531809939412277209111680
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5r:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 58 (witness 58):=by
 apply u12 _ _ _ _ _ _ 722 46 35287388626742874606844823040 35287603885399407257201175360 35285776507783343670012527040 35285779185495621180375473280
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5s:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 59 (witness 59):=by
 apply u12 _ _ _ _ _ _ 721 46 36396091998164214578311853760 36396313875200740624125759360 36394716516087012565911192000 36394719193799290076274138240
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5u:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 60 (witness 60):=by
 apply u12 _ _ _ _ _ _ 720 46 37801700060976205748175398400 37801930352520121495554631680 37800501914284625874962727360 37800504591996903385325673600
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5v:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 61 (witness 61):=by
 apply u12 _ _ _ _ _ _ 719 46 38847322765180104568233899040 38847559338165624741741291840 38846133818393675765990408640 38846136496105953276353354880
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5w:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 62 (witness 62):=by
 apply u12 _ _ _ _ _ _ 718 46 38902547252785811166109137600 38902784196636650219541131520 38901130072353282609202184640 38901132750065560119565130880
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5x:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 63 (witness 63):=by
 apply u12 _ _ _ _ _ _ 717 46 39800694498323154356841707520 39800936867642424582867578880 39799121791747776037497455040 39799124469460053547860401280
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5y:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 64 (witness 64):=by
 apply u12 _ _ _ _ _ _ 717 46 39838953100179428891200761120 39839195754876461616249906240 39837063265192249751533371840 39837065942904527261896318080
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5z:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 65 (witness 65):=by
 apply u12 _ _ _ _ _ _ 716 45 42583677370516242656422594560 42583936426441489269714841920 42582310016131167200151192000 42582312693843444710514138240
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5A:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 66 (witness 66):=by
 apply u12 _ _ _ _ _ _ 715 45 42587408537236385366410483200 42587667702460466487219121920 42585555107324723908773528000 42585557785037001419136474240
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5B:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 67 (witness 67):=by
 apply u12 _ _ _ _ _ _ 714 45 42590621172850153137354503520 42590880444927309740453164320 42588279556343982433531707840 42588282234056259943894654080
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5C:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 68 (witness 68):=by
 apply u12 _ _ _ _ _ _ 714 45 42593271902129085624042573600 42593531278119949427128502400 42590440319439760434868109760 42590442997152037945231056000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5D:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 69 (witness 69):=by
 apply u12 _ _ _ _ _ _ 713 45 42595669640843469591477419520 42595929119656622440000801440 42592345212298425488144187840 42592347890010702998507134080
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5F:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 70 (witness 70):=by
 apply u12 _ _ _ _ _ _ 712 45 42597714807116699892011844480 42597974386206436162053323520 42593900979094908280178328000 42593903656807185790541274240
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5G:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 71 (witness 71):=by
 apply u12 _ _ _ _ _ _ 711 45 42599541302224996924257192000 42599800980464761105413264000 42595236413750359720302068160 42595239091462637230665014400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5H:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 72 (witness 72):=by
 apply u12 _ _ _ _ _ _ 711 45 42601130016897510044288593920 42601389792948288099558236160 42596335824674293680490791360 42596338502386571190853737600
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5I:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 73 (witness 73):=by
 apply u12 _ _ _ _ _ _ 710 45 42602562905025534258492100800 42602822777368187790643310400 42597281895691054664803008960 42597284573403332175165955200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem u5J:u1Q uYM.shape uYM.mnE uYM.mnI
  5589 74 (witness 74):=by
 apply u12 _ _ _ _ _ _ 709 45 42605351474913251481982965120 42605610734776446175123628640 42603436911922552021911192000 42603439589634829532274138240
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
theorem checked(i:Fin 75)(pos:0< i.val):
  u1Q uYM.shape uYM.mnE uYM.mnI 5589 i.val (witness i.val):=by
 fin_cases i
 · change 0<0 at pos;omega
 · exact u4B
 · exact u4L
 · exact u4W
 · exact u47
 · exact u5i
 · exact u5t
 · exact u5E
 · exact u5K
 · exact u5L
 · exact u4C
 · exact u4D
 · exact u4E
 · exact u4F
 · exact u4G
 · exact u4H
 · exact u4I
 · exact u4J
 · exact gWh
 · exact u4K
 · exact u4M
 · exact u4N
 · exact u4O
 · exact u4P
 · exact u4Q
 · exact u4R
 · exact u4S
 · exact u4T
 · exact u4U
 · exact u4V
 · exact u4X
 · exact u4Y
 · exact u4Z
 · exact u40
 · exact u41
 · exact u42
 · exact u43
 · exact u44
 · exact u45
 · exact u46
 · exact u48
 · exact u49
 · exact u5a
 · exact u5b
 · exact u5c
 · exact u5d
 · exact u5e
 · exact u5f
 · exact u5g
 · exact u5h
 · exact u5j
 · exact u5k
 · exact u5l
 · exact u5m
 · exact u5n
 · exact u5o
 · exact u5p
 · exact u5q
 · exact u5r
 · exact u5s
 · exact u5u
 · exact u5v
 · exact u5w
 · exact u5x
 · exact u5y
 · exact u5z
 · exact u5A
 · exact u5B
 · exact u5C
 · exact u5D
 · exact u5F
 · exact u5G
 · exact u5H
 · exact u5I
 · exact u5J
theorem positive{h:ℕ}(lo:5589≤h)(hi:h≤11372)(i:Fin 75)(pos:0< i.val):
  mnX.mp5 h uYM.mnE uYM.mnI (witness i.val).U <
   mnX.mqc 178276 h uYM.shape i.val (witness i.val).U (witness i.val).order:=
 u5X lo (by omega) (by decide) (by decide) pos (checked i pos)
end fAU.uWr
end Z7000FarTerm1
end
