import ProximityPrize.SubmissionLower.LegacyPart162
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
noncomputable section
set_option Elab.async false
set_option linter.all false
/- Adapted from eylonyogev’s 71.00 proof for the 178286 agreement threshold. -/
set_option linter.unusedSectionVars false
/- RangeTerminal71 -/
section
section Z7000FarTerm0
set_option autoImplicit true
set_option autoImplicit true
set_option maxRecDepth 18000
namespace Lower6960.FarSummitTerminalArithmetic
section
abbrev agreement:ℕ:=178286
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
open HighCore82258 (Bank)
open P1_7_6 (linearEnd Quad prefixProduct intervalProduct yStart)
structure RectArgs where
 U:Fin 2→ℕ
 order:Fin 2→ℕ
abbrev RectArgs.slots(v:RectArgs) (r:ℕ):=KoalaRect.rectSlots v.U v.order r
def RectArgs.Fits(v:RectArgs)(r:ℕ):Prop:=
 r*v.order 0≤v.U 0∧r*v.order 1≤v.U 1
theorem slots_eq_zero(v:RectArgs)(a:ℕ)(ha:¬ v.Fits a):v.slots a=0:=by
 unfold RectArgs.Fits at ha
 unfold RectArgs.slots KoalaRect.rectSlots
 by_cases h₀:a*v.order 0≤v.U 0
 · have h₁:v.U 1+1≤a*v.order 1:=by omega
   rw[Nat.sub_eq_zero_of_le h₁,mul_zero]
 · have h₀':v.U 0+1≤a*v.order 0:=by omega
   rw[Nat.sub_eq_zero_of_le h₀',zero_mul]
def seedEnd(s:Shape)(v:RectArgs)(d R:ℕ):ℕ:=
 P1_7_6.seedEnd {s with U:=v.U 1} (v.order 1) d
  (P1_7_6.seedEnd {s with U:=v.U 0} (v.order 0) d R)
open P1_7_6 (lt_seedEnd) in
theorem lt_rectEnd(s:Shape)(v:RectArgs)(d R a:ℕ):
  a<seedEnd s v d R↔a<R∧v.Fits (a+d):=by
 unfold seedEnd RectArgs.Fits
 rw[lt_seedEnd,lt_seedEnd]
 tauto
def orderEnd(s:Shape)(E:ℕ)(v:RectArgs):ℕ:=
 seedEnd s v 0 (s.B/E+1)
theorem orderEnd_pos(s:Shape)(E:ℕ)(v:RectArgs):0<orderEnd s E v:=
 (lt_rectEnd s v 0 (s.B/E+1) 0).mpr ⟨Nat.succ_pos _,by simp[RectArgs.Fits]⟩
def seedQuad(_:Shape)(v:RectArgs)(d:ℕ):Quad:=
 let x:ℤ:=(v.U 0:ℤ)+1-d*(v.order 0:ℤ)
 let y:ℤ:=(v.U 1:ℤ)+1-d*(v.order 1:ℤ)
 Quad.ofLines (2*x) (-2*(v.order 0:ℤ)) y (-(v.order 1:ℤ))
theorem seedQuad_eq(s:Shape)(v:RectArgs)(d a:ℕ)(ha:v.Fits (a+d)):
  (seedQuad s v d).eval a=2*(v.slots (a+d):ℤ):=by
 have h₀:(a+d)*v.order 0≤v.U 0+1:=ha.1.trans (Nat.le_succ _)
 have h₁:(a+d)*v.order 1≤v.U 1+1:=ha.2.trans (Nat.le_succ _)
 simp only[seedQuad,Quad.eval_ofLines,RectArgs.slots,KoalaRect.rectSlots,Nat.cast_mul,
  Nat.cast_sub h₀,Nat.cast_sub h₁,Nat.cast_add,Nat.cast_one]
 ring
def scaledDebit(v:RectArgs)(N P h:ℕ):ℤ:=
 240*(KoalaRect.rectDebit h N P v.U:ℤ)
def width(s:Shape)(h q j t:ℕ):ℤ:=
 (s.m*agreement:ℕ)+(j:ℤ)-(131071-(h:ℤ))*q-2*(h:ℤ)*t
def surplus(h:ℕ)(b:Bank)(E:ℕ)(v:RectArgs):ℤ:=
 (rectGain agreement h b.shape E v.U v.order:ℤ)-(rectDebit h b.nodeRows b.poleMoment v.U:ℤ)
def colEnd(s:Shape)(h t:ℕ):ℕ:=
 linearEnd (2*h*t) (131071-h) (s.m*agreement) (s.B+1)
def edgeShift(s:Shape)(h t:ℕ):ℕ:=
 2*h*t+(131071-h)*colEnd s h t+1-s.m*agreement
def innerEnd(s:Shape)(h E:ℕ)(v:RectArgs)(d t R:ℕ):ℕ:=
 linearEnd (yStart E d t) (E-1) (colEnd s h t) (seedEnd s v d R)
def outerEnd(s:Shape)(h E:ℕ)(v:RectArgs)(d t R:ℕ):ℕ:=
 min (t+1-edgeShift s h t)
  (linearEnd (yStart E d t) (E-1) (colEnd s h t+1) (seedEnd s v d R))
def widthOrigin(s:Shape)(h t:ℕ):ℤ:=
 (s.m*agreement:ℕ)+(t:ℤ)-2*(h:ℤ)*t
def innerQuad(s:Shape)(h E d t:ℕ):Quad:=
 let D:ℤ:=(131071-h:ℕ)
 let k:ℤ:=colEnd s h t
 let l:ℤ:=yStart E d t
 let p:ℤ:=(E-1:ℕ)
 P1_7_6.Quad.ofLines (k-l) (-p) (2*widthOrigin s h t-D*(l+k-1)) (-2-D*p)
def outerQuad(s:Shape)(h t:ℕ):Quad:=
 ⟨2*(widthOrigin s h t-((131071-h:ℕ):ℤ)*colEnd s h t), -2,0⟩
def phaseBlock(s:Shape)(h E:ℕ)(v:RectArgs)(d t:ℕ):ℤ:=
 let L:=t-s.J
 let R:=min t (orderEnd s E v-1)+1
 let c:=seedQuad s v d
 intervalProduct c (innerQuad s h E d t) L (innerEnd s h E v d t R) +
  if colEnd s h t<s.B+1 then
   intervalProduct c (outerQuad s h t) L (outerEnd s h E v d t R)
  else 0
def blockSurplus(s:Shape)(N P h E:ℕ)(v:RectArgs):ℤ:=
 (∑t∈range (s.J+orderEnd s E v),(phaseBlock s h E v 0 t-phaseBlock s h E v 1 t)) -
  scaledDebit v N P h
def BlockChecks(s:Shape)(N P h E:ℕ)(v:RectArgs):Prop:=
 0<blockSurplus s N P h E v∧blockSurplus s N P h E v≤blockSurplus s N P (h+1) E v
end
section
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
section
open K1_14 (Shape shapeSum slots)
open HighCore82258 (Bank)
open P1_7_6 (rise_of_convex)
theorem width_cast(s:Shape)(h q j t:ℕ)(hh:h≤131071):
  (↑(s.m*agreement+j-q*(131071-h)-2*h*t:ℕ):ℤ) =
   max 0 (width s h q j t):=by
 rw[Nat.sub_sub]
 have hd:(↑(131071-h:ℕ):ℤ)=131071-h:=Nat.cast_sub hh
 have he:(↑(s.m*agreement+j:ℕ):ℤ)-(↑(q*(131071-h)+2*h*t:ℕ):ℤ) =
   width s h q j t:=by
  simp only[width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hd]
  ring
 generalize s.m*agreement+j=x at *
 generalize q*(131071-h)+2*h*t=y at *
 by_cases hxy:y≤x
 · rw[Int.ofNat_sub hxy,he,max_eq_right (by omega)]
 · have hz:x-y=0:=Nat.sub_eq_zero_of_le (by omega)
   rw[hz,Int.ofNat_zero,max_eq_left (by omega)]
private theorem width_convex(s:Shape)(h q j t:ℕ):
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
private theorem weighted_convex(s:Shape)(h q j t c:ℕ)(hh:h+2≤131071):
  let f:=fun h=>(↑(c*(s.m*agreement+j-q*(131071-h)-2*h*t):ℕ):ℤ)
  f (h+1)+f (h+1)≤f h+f (h+2):=by
 dsimp only
 simp only[Nat.cast_mul,width_cast s h q j t (by omega),
  width_cast s (h+1) q j t (by omega),width_cast s (h+2) q j t hh, ←mul_add]
 exact mul_le_mul_of_nonneg_left (width_convex s h q j t) (Int.natCast_nonneg c)
private theorem gain_convex(s:Shape)(h E:ℕ)(v:RectArgs)(hh:h+2≤131071):
  let f:=fun h=>(rectGain agreement h s E v.U v.order:ℤ)
  f (h+1)+f (h+1)≤f h+f (h+2):=by
 simp only[rectGain,shapeSum,Nat.cast_sum, ←sum_add_distrib]
 apply sum_le_sum
 intro q _
 apply sum_le_sum
 intro j _
 let g:=(q-j)/E
 let raw:=fun k a=>s.m*agreement+j-q*(131071-k)-2*k*(j+a)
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
   exact weighted_convex s h q j (j+a) (v.slots a-v.slots (a+1)) hh
 · exact weighted_convex s h q j (j+(q-j)/E) (v.slots ((q-j)/E)) hh
private theorem debit_affine(h:ℕ)(b:Bank)(v:RectArgs):
  (rectDebit (h+1) b.nodeRows b.poleMoment v.U:ℤ)+(rectDebit (h+1) b.nodeRows b.poleMoment v.U:ℤ) =
   (rectDebit h b.nodeRows b.poleMoment v.U:ℤ)+(rectDebit (h+2) b.nodeRows b.poleMoment v.U:ℤ):=by
 simp only[rectDebit,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
 ring
private theorem surplus_convex(h:ℕ)(b:Bank)(E:ℕ)(v:RectArgs)(hh:h+2≤131071):
  surplus (h+1) b E v+surplus (h+1) b E v ≤
   surplus h b E v+surplus (h+2) b E v:=by
 have hg:=gain_convex b.shape h E v hh
 have hd:=debit_affine h b v
 dsimp only at hg
 unfold surplus
 omega
theorem strict_of_first_difference{lo h:ℕ}{b:Bank}{E:ℕ}{v:RectArgs}
  (hl:lo≤h)(hh:h<131071)
  (hpos:0<surplus lo b E v)(hrise:surplus lo b E v≤ surplus (lo+1) b E v):
  rectDebit h b.nodeRows b.poleMoment v.U<rectGain agreement h b.shape E v.U v.order:=by
 have hmon:=rise_of_convex (f:=fun h=>surplus h b E v)
  (fun n hn=>surplus_convex n b E v (by omega)) hl hrise
 have hsur:=hpos.trans_le hmon.1
 unfold surplus at hsur
 omega
end
section
open K1_14 (Shape shapeSum slots triangle)
open P1_7_6 (sum_range_guard diagonal)
def phase(s:Shape)(h E:ℕ)(v:RectArgs)(d:ℕ):ℤ:=
 ∑t∈range (s.J+orderEnd s E v), ∑a∈Ico (t-s.J) (min t (orderEnd s E v-1)+1),
  (v.slots (a+d):ℤ) *
   ∑q∈Ico (t-a+E*(a+d)) (s.B+1),max 0 (width s h q (t-a) t)
private theorem position_phases(s:Shape)(h E:ℕ)(v:RectArgs)(q j:ℕ)(hh:h≤131071)
  (he:0<E)(hq:q≤ s.B)(hj:j≤q):
  let c:=fun a=>v.slots a
  let x:=s.m*agreement+j-q*(131071-h)
  let g:=(q-j)/E
  let f:=fun d a=>(c (a+d):ℤ)*max 0 (width s h q j (j+a))
  (↑((∑a∈range g,(c a-c (a+1))*(x-2*h*(j+a)))+c g*(x-2*h*(j+g)):ℕ):ℤ) =
   (∑a∈range (orderEnd s E v),if j+E*(a+0)≤q then f 0 a else 0) -
   (∑a∈range (orderEnd s E v),if j+E*(a+1)≤q then f 1 a else 0):=by
 dsimp only
 let g:=(q-j)/E
 let f:=fun d a=>(v.slots (a+d):ℤ)*max 0 (width s h q j (j+a))
 have step (a:ℕ):v.slots (a+1)≤v.slots a:=
  rectSlots_antitone v.U v.order (by omega)
 have hdiff:
   (↑((∑a∈range g,(v.slots a-v.slots (a+1)) *
     (s.m*agreement+j-q*(131071-h)-2*h*(j+a))) +
    v.slots g*(s.m*agreement+j-q*(131071-h)-2*h*(j+g)):ℕ):ℤ) =
   (∑a∈range (g+1),f 0 a) - ∑a∈range g,f 1 a:=by
  rw[sum_range_succ,Nat.cast_add,Nat.cast_sum]
  rw[show(∑a∈range g,f 0 a)+f 0 g-(∑a∈range g,f 1 a) =
    ((∑a∈range g,f 0 a)-(∑a∈range g,f 1 a))+f 0 g by ring,
   ←sum_sub_distrib]
  simp only[Nat.cast_mul,width_cast s h _ _ _ hh,f,Nat.add_zero]
  have hs (a:ℕ):
    (↑(v.slots a-v.slots (a+1):ℕ):ℤ) =
     (v.slots a:ℤ)-v.slots (a+1):=Int.ofNat_sub (step a)
  simp only[hs,sub_mul]
 rw[hdiff]
 have hz (d a:ℕ) (ha:orderEnd s E v≤a) (hg:a+d≤g):f d a=0:=by
  have hcap:g≤ s.B/E:=Nat.div_le_div_right (by omega)
  have hab:a<s.B/E+1:=by omega
  have hfit:¬ v.Fits (a+d):=by
   intro h
   have hmono (i:Fin 2):(a+0)*v.order i≤(a+d)*v.order i:=
    Nat.mul_le_mul_right _ (by omega)
   have hf:v.Fits (a+0):=⟨(hmono 0).trans h.1,(hmono 1).trans h.2⟩
   exact(not_lt_of_ge ha) ((lt_rectEnd s v 0 (s.B/E+1) a).mpr ⟨hab,hf⟩)
  simp[f,slots_eq_zero v _ hfit]
 have hdiv (a d:ℕ):j+E*(a+d)≤q↔a+d≤g:=by
  rw[Nat.le_div_iff_mul_le he,Nat.mul_comm (a+d) E]
  omega
 rw[sum_range_guard (g+1) _ (fun a ha hb=>hz 0 a ha (by omega)),
  sum_range_guard g _ (fun a ha hb=>hz 1 a ha (by omega))]
 have hzero (a:ℕ):j+E*a≤q↔a≤g:=by simpa using hdiv a 0
 simp only[hzero,Nat.add_zero,Nat.lt_succ_iff,Nat.add_one_le_iff,f]
private def phaseQ(s:Shape)(h E:ℕ)(v:RectArgs)(d:ℕ):ℤ:=
 ∑q∈range (s.B+1), ∑j∈range (s.J+1), ∑a∈range (orderEnd s E v),
  if j+E*(a+d)≤q then
   (v.slots (a+d):ℤ)*max 0 (width s h q j (j+a)) else 0
private theorem phaseQ_expand(s:Shape)(h E:ℕ)(v:RectArgs)(d q:ℕ):
  (∑j∈range (min q s.J+1), ∑a∈range (orderEnd s E v),
   if j+E*(a+d)≤q then (v.slots (a+d):ℤ)*max 0 (width s h q j (j+a)) else 0) =
  ∑j∈range (s.J+1), ∑a∈range (orderEnd s E v),
   if j+E*(a+d)≤q then (v.slots (a+d):ℤ)*max 0 (width s h q j (j+a)) else 0:=by
 apply sum_subset (range_mono (Nat.succ_le_succ (min_le_right _ _)))
 intro j hj hnot
 simp only[mem_range,Nat.lt_succ_iff,le_min_iff] at hj hnot
 apply sum_eq_zero
 intro a _
 rw[ite_eq_right (by omega)]
private theorem gain_eq_phaseQ(s:Shape)(h E:ℕ)(v:RectArgs)(hh:h≤131071)(he:0<E):
  (rectGain agreement h s E v.U v.order:ℤ)=phaseQ s h E v 0-phaseQ s h E v 1:=by
 unfold rectGain shapeSum phaseQ
 push_cast only[Nat.cast_sum]
 rw[←sum_sub_distrib]
 apply sum_congr rfl
 intro q hq
 rw[←phaseQ_expand s h E v 0 q, ←phaseQ_expand s h E v 1 q, ←sum_sub_distrib]
 apply sum_congr rfl
 intro j hj
 rw[mem_range,Nat.lt_succ_iff] at hq hj
 exact position_phases s h E v q j hh he hq (hj.trans (min_le_left _ _))
private theorem phaseQ_eq(s:Shape)(h E:ℕ)(v:RectArgs)(d:ℕ):phaseQ s h E v d=phase s h E v d:=by
 have hR:orderEnd s E v-1+1= orderEnd s E v:=by
  exact Nat.sub_add_cancel (orderEnd_pos s E v)
 unfold phaseQ phase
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
theorem gain_eq_phases(s:Shape)(h E:ℕ)(v:RectArgs)(hh:h≤131071)(he:0<E):
  (rectGain agreement h s E v.U v.order:ℤ)=phase s h E v 0-phase s h E v 1:=by
 rw[gain_eq_phaseQ s h E v hh he,phaseQ_eq,phaseQ_eq]
end
section
open K1_14 (Shape)
export P1_7_6 (lt_linearEnd)
open K1_14_2_1 (twice_sum_linear)
private theorem width_eq_cast(s:Shape)(h q j t:ℕ)(hh:h≤131071):
  width s h q j t=(↑(s.m*agreement+j:ℕ):ℤ) -
   (↑(2*h*t+(131071-h)*q:ℕ):ℤ):=by
 simp only[width,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hh,Nat.cast_ofNat]
 ring
theorem width_sum(s:Shape)(h t j l:ℕ)(hh:h≤131071)(hj:j≤131071-h):
  (∑q∈Ico l (s.B+1),max 0 (width s h q j t)) =
   (∑q∈Ico l (colEnd s h t),width s h q j t) +
    if colEnd s h t<s.B+1∧l≤colEnd s h t∧edgeShift s h t≤j then
     width s h (colEnd s h t) j t else 0:=by
 let k:=colEnd s h t
 let D:=131071-h
 have hk (q:ℕ):q<k↔q<s.B+1∧2*h*t+D*q<s.m*agreement:=
  lt_linearEnd _ _ _ _ _
 have hkB:k≤ s.B+1:=by
  by_contra! h
  exact(Nat.lt_irrefl _) ((hk (s.B+1)).mp h).1
 have hpos (q:ℕ) (hq:q<k):0≤width s h q j t:=by
  have hp:=((hk q).mp hq).2
  rw[width_eq_cast s h q j t hh]
  change 2*h*t+D*q<s.m*agreement at hp
  change 0≤(↑(s.m*agreement+j:ℕ):ℤ)-(↑(2*h*t+D*q:ℕ):ℤ)
  omega
 have hsum:(∑q∈Ico l k,max 0 (width s h q j t))= ∑q∈Ico l k,width s h q j t:=by
  apply sum_congr rfl
  intro q hq
  exact max_eq_right (hpos q (mem_Ico.mp hq).2)
 by_cases hb:k<s.B+1
 · have hbase:s.m*agreement≤2*h*t+D*k:=by
    by_contra! he
    exact(Nat.lt_irrefl _) ((hk k).mpr ⟨hb,he⟩)
   have hzero (q:ℕ) (hq:k<q):max 0 (width s h q j t)=0:=by
    have hm:D*(k+1)≤D*q:=Nat.mul_le_mul_left D (by omega)
    rw[Nat.mul_add,Nat.mul_one] at hm
    apply max_eq_left
    rw[width_eq_cast s h q j t hh]
    change j≤D at hj
    change (↑(s.m*agreement+j:ℕ):ℤ)-(↑(2*h*t+D*q:ℕ):ℤ)≤0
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
   change _=(∑q∈Ico l k,_)+if k<s.B+1∧l≤k∧edgeShift s h t≤j then _ else _
   rw[hrestrict]
   by_cases hl:l≤k
   · rw[sum_Ico_succ_top hl,hsum]
     simp only[hb,hl,true_and]
     congr 1
     have hsign:0<width s h k j t↔edgeShift s h t≤j:=by
      rw[width_eq_cast s h k j t hh]
      change (0:ℤ)<(↑(s.m*agreement+j:ℕ):ℤ)-(↑(2*h*t+D*k:ℕ):ℤ)↔
       2*h*t+D*k+1-s.m*agreement≤j
      omega
     by_cases hw:edgeShift s h t≤j
     · rw[ite_eq_left hw,max_eq_right ((hsign.mpr hw).le)]
     · rw[ite_eq_right hw,max_eq_left (by have:=mt hsign.mp hw;omega)]
   · have he:Ico l (k+1)= ∅ := Ico_eq_empty_of_le (by omega)
     have hf:Ico l k= ∅ := Ico_eq_empty_of_le (by omega)
     simp[he,hf,hl]
 · have he:k=s.B+1:=by omega
   change _=(∑q∈Ico l k,_)+if k<s.B+1∧l≤k∧edgeShift s h t≤j then _ else _
   rw[←he,hsum]
   simp
theorem twice_width_interval(s:Shape)(h t j l k:ℕ)(hh:h≤131071)
  (hl:l≤k):
  2*(∑q∈Ico l k,width s h q j t) =
   ((k:ℤ)-l)*(2*((s.m*agreement:ℕ)+(j:ℤ)-2*(h:ℤ)*t) -
    ((131071-h:ℕ):ℤ)*((l:ℤ)+k-1)):=by
 rw[sum_Ico_eq_sum_range]
 have hf (a:ℕ):width s h (l+a) j t =
   width s h l j t+(-((131071-h:ℕ):ℤ))*(a:ℤ):=by
  simp only[width,Nat.cast_add,Nat.cast_sub hh,Nat.cast_ofNat]
  ring
 simp_rw [hf]
 rw[twice_sum_linear]
 simp only[Nat.cast_sub hl,width,Nat.cast_sub hh,Nat.cast_ofNat]
 ring
end
section
open K1_14 (Shape slots triangle)
open P1_7_6 (intervalProduct_eq)
open P1_7_6 (yStart_eq sum_clipped)
private theorem widthOrigin_eq(s:Shape)(h t a q:ℕ)(hh:h≤131071)(ha:a≤t):
  width s h q (t-a) t=widthOrigin s h t-a-((131071-h:ℕ):ℤ)*q:=by
 simp only[width,widthOrigin,Nat.cast_sub hh,Nat.cast_sub ha,Nat.cast_ofNat]
 ring
private theorem innerQuad_eq(s:Shape)(h E d t a:ℕ)(hh:h≤131071)
  (he:0<E)(ha:a≤t)(hl:t-a+E*(a+d)≤colEnd s h t):
  2*(∑q∈Ico (t-a+E*(a+d)) (colEnd s h t),width s h q (t-a) t) =
   (innerQuad s h E d t).eval a:=by
 rw[twice_width_interval s h t (t-a) _ _ hh hl,innerQuad,P1_7_6.Quad.eval_ofLines,
  yStart_eq E d t a he ha]
 simp only[widthOrigin,Nat.cast_sub ha,Nat.cast_add,Nat.cast_mul]
 ring
private theorem outerQuad_eq(s:Shape)(h t a:ℕ)(hh:h≤131071)(ha:a≤t):
  2*width s h (colEnd s h t) (t-a) t=(outerQuad s h t).eval a:=by
 rw[widthOrigin_eq s h t a _ hh ha]
 simp only[outerQuad,P1_7_6.Quad.eval]
 ring
theorem phaseBlock_eq(s:Shape)(h E:ℕ)(v:RectArgs)(d t:ℕ)
  (hh:h≤131071)(hj:s.J≤131071-h)(he:0<E):
  240*(∑a∈Ico (t-s.J) (min t (orderEnd s E v-1)+1),
   (v.slots (a+d):ℤ) *
    ∑q∈Ico (t-a+E*(a+d)) (s.B+1),max 0 (width s h q (t-a) t)) =
   phaseBlock s h E v d t:=by
 let L:=t-s.J
 let R:=min t (orderEnd s E v-1)+1
 let k:=colEnd s h t
 let l:=fun a=>t-a+E*(a+d)
 let c:=fun a=>(v.slots (a+d):ℤ)
 let inner:=fun a=> ∑q∈Ico (l a) k,width s h q (t-a) t
 let outer:=fun a=>
  if k<s.B+1∧l a≤k∧edgeShift s h t≤t-a then width s h k (t-a) t else 0
 let R₁:=innerEnd s h E v d t R
 let R₂:=outerEnd s h E v d t R
 have ht (a:ℕ) (ha:a<R):a≤t:=
  (Nat.le_of_lt_succ ha).trans (min_le_left _ _)
 have hcore (a:ℕ):a<R₁↔a<R∧v.Fits (a+d)∧l a<k:=by
  simp only[R₁,innerEnd,lt_linearEnd,lt_rectEnd]
  constructor
  · rintro ⟨⟨ha,hv⟩,hk⟩
    exact⟨ha,hv,by simpa only[l,yStart_eq E d t a he (ht a ha)] using hk⟩
  · rintro ⟨ha,hv,hk⟩
    exact⟨⟨ha,hv⟩,by simpa only[l,yStart_eq E d t a he (ht a ha)] using hk⟩
 have hedge (a:ℕ):
   a<R₂↔a<R∧v.Fits (a+d)∧l a≤k∧edgeShift s h t≤t-a:=by
  simp only[R₂,outerEnd,lt_min_iff,lt_linearEnd,lt_rectEnd]
  constructor
  · rintro ⟨hs,⟨ha,hv⟩,hk⟩
    refine⟨ha,hv,?_,by omega⟩
    simpa only[l,yStart_eq E d t a he (ht a ha),Nat.lt_succ_iff] using hk
  · rintro ⟨ha,hv,hk,hs⟩
    refine⟨by have:=ht a ha;omega,⟨ha,hv⟩,?_⟩
    simpa only[l,yStart_eq E d t a he (ht a ha),Nat.lt_succ_iff] using hk
 have hw (a:ℕ) (ha:a∈Ico L R):
   (∑q∈Ico (l a) (s.B+1),max 0 (width s h q (t-a) t))=inner a+outer a:=by
  obtain⟨ha₀,_⟩:=mem_Ico.mp ha
  exact width_sum s h t (t-a) (l a) hh ((by dsimp[L] at ha₀;omega:t-a≤ s.J).trans hj)
 have hsplit:
   (∑a∈Ico L R,c a * ∑q∈Ico (l a) (s.B+1),max 0 (width s h q (t-a) t)) =
    (∑a∈Ico L R,c a*inner a)+(∑a∈Ico L R,c a*outer a):=by
  rw[←sum_add_distrib]
  exact sum_congr rfl (fun a ha=>by rw[hw a ha,mul_add])
 have normalize (x y:ℤ):4*(x*y)=(2*x)*(2*y):=by ring
 have hi:
   4*(∑a∈Ico L R,c a*inner a) =
    ∑a∈Ico L R₁,(seedQuad s v d).eval a*(innerQuad s h E d t).eval a:=by
  rw[mul_sum]
  apply sum_clipped (fun a ha=>((hcore a).mp ha).1)
  · intro a ha hn
    have haR:=(mem_Ico.mp ha).2
    by_cases hv:v.Fits (a+d)
    · have hl:k≤l a:=by
       by_contra! hl
       exact(Nat.not_lt_of_ge hn) ((hcore a).mpr ⟨haR,hv,hl⟩)
      simp[inner,Ico_eq_empty_of_le hl]
    · simp[c,slots_eq_zero v _ hv]
  · intro a ha
    obtain⟨haR,hv,hl⟩:=(hcore a).mp (mem_Ico.mp ha).2
    rw[normalize,seedQuad_eq s v d a hv, ←innerQuad_eq s h E d t a hh he (ht a haR) hl.le]
 have ho:
   240*(∑a∈Ico L R,c a*outer a) =
    if k<s.B+1 then intervalProduct (seedQuad s v d) (outerQuad s h t) L R₂ else 0:=by
  by_cases hk:k<s.B+1
  · rw[ite_eq_left hk, ←intervalProduct_eq,show(240:ℤ)=60*4 by decide,mul_assoc,mul_sum]
    congr 1
    apply sum_clipped (fun a ha=>((hedge a).mp ha).1)
    · intro a ha hn
      have haR:=(mem_Ico.mp ha).2
      by_cases hv:v.Fits (a+d)
      · have hbound:¬(k<s.B+1∧l a≤k∧edgeShift s h t≤t-a):=
         fun ⟨_,hl,hs⟩=>(Nat.not_lt_of_ge hn) ((hedge a).mpr ⟨haR,hv,hl,hs⟩)
        simp only[outer,ite_eq_right hbound,mul_zero]
      · simp[c,slots_eq_zero v _ hv]
    · intro a ha
      obtain⟨haR,hv,hl,hs⟩:=(hedge a).mp (mem_Ico.mp ha).2
      rw[normalize,seedQuad_eq s v d a hv, ←outerQuad_eq s h t a hh (ht a haR)]
      simp only[outer,hk,hl,hs,and_self,ite_true]
      rfl
  · simp[outer,hk]
 change _=intervalProduct _ _ L R₁+if k<s.B+1 then intervalProduct _ _ L R₂ else 0
 rw[hsplit,mul_add,ho, ←intervalProduct_eq (seedQuad s v d) (innerQuad s h E d t), ←hi]
 ring
theorem blockSurplus_eq(b:HighCore82258.Bank)(h E:ℕ)(v:RectArgs)
  (hh:h≤131071)(hj:b.shape.J≤131071-h)(he:0<E):
  blockSurplus b.shape b.nodeRows b.poleMoment h E v=240*surplus h b E v:=by
 unfold blockSurplus scaledDebit surplus
 rw[gain_eq_phases b.shape h E v hh he,mul_sub]
 congr 1
 unfold phase
 rw[mul_sub,mul_sum,mul_sum, ←sum_sub_distrib]
 apply sum_congr rfl
 intro t _
 rw[phaseBlock_eq _ _ _ _ _ _ hh hj he,phaseBlock_eq _ _ _ _ _ _ hh hj he]
end
section
open K1_14 (Shape)
section
open P1_7_6 (intervalProduct_eq)
open P1_7_6_4 (Core corePrefix diagonalCore)
def bankCore(s:Shape)(h E:ℕ)(v:RectArgs)(d k:ℕ):Core:=
 let D:ℤ:=(131071-h:ℕ)
 let p:ℤ:=(E-1:ℕ)
 let w:ℤ:=(E*d:ℕ)
 ⟨k,E*d,E-1,seedEnd s v d (orderEnd s E v),seedQuad s v d,
  ⟨(k:ℤ)-w,-p⟩,⟨2*(s.m*agreement:ℕ)-D*(w+k-1),-2-D*p⟩,
  2-4*(h:ℤ)-D⟩
def outerPart(s:Shape)(h E:ℕ)(v:RectArgs)(d t:ℕ):ℤ:=
 if colEnd s h t<s.B+1 then
  intervalProduct (seedQuad s v d) (outerQuad s h t) (t-s.J)
   (outerEnd s h E v d t (min t (orderEnd s E v-1)+1))
 else 0
private theorem diagonal_eq(s:Shape)(h E:ℕ)(v:RectArgs)(d t k:ℕ)(hk:colEnd s h t=k):
  phaseBlock s h E v d t=60*diagonalCore (bankCore s h E v d k) s.J t+outerPart s h E v d t:=by
 let C:=bankCore s h E v d k
 let R:=min t (orderEnd s E v-1)+1
 change intervalProduct (seedQuad s v d) (innerQuad s h E d t) (t-s.J)
   (innerEnd s h E v d t R)+outerPart s h E v d t =
  60*diagonalCore C s.J t+outerPart s h E v d t
 rw[←intervalProduct_eq,diagonalCore, ←sum_filter]
 congr 2
 have hmem:Ico (t-s.J) (innerEnd s h E v d t R) =
   (range C.cap).filter (fun a=>a≤t∧t<a+(s.J+1)∧t+(C.offset+C.step*a)<C.column):=by
  have hend:=orderEnd_pos s E v
  have hp (a:ℕ):a<R↔a≤t∧a<orderEnd s E v:=by
   dsimp[R]
   omega
  ext a
  simp only[mem_Ico,mem_filter,mem_range,C,bankCore,innerEnd,lt_linearEnd,lt_rectEnd,
   hk,yStart]
  rw[hp]
  constructor
  · rintro ⟨hla,⟨⟨hat,haord⟩,hfit⟩,hcol⟩
    exact⟨⟨haord,hfit⟩,hat,by omega,by omega⟩
  · rintro ⟨⟨haord,hfit⟩,hat,htj,hcol⟩
    exact⟨by omega,⟨⟨hat,haord⟩,hfit⟩,by omega⟩
 apply sum_congr hmem
 intro a _
 have ht:(innerQuad s h E d t).eval a=C.term a t:=by
  simp only[C,bankCore,Core.term,P1_7_6_4.Line.at,innerQuad,hk,P1_7_6.Quad.eval_ofLines,
   widthOrigin,yStart,Nat.cast_add]
  ring
 rw[ht]
 rfl
private theorem colEnd_lt(s:Shape)(h t q:ℕ):
  q<colEnd s h t↔q<s.B+1∧2*h*t+(131071-h)*q<s.m*agreement:=
 lt_linearEnd _ _ _ _ _
private theorem outer_sum(s:Shape)(h E:ℕ)(v:RectArgs)(d l r k:ℕ)(hJ:s.J<2*h)
  (hk:∀t∈Ico l r,colEnd s h t=k):
  (∑t∈Ico l r,outerPart s h E v d t)=if l<r then outerPart s h E v d l else 0:=by
 by_cases hl:l<r
 · rw[ite_eq_left hl]
   have hkl:=hk l (mem_Ico.mpr ⟨le_rfl,hl⟩)
   apply sum_eq_single l
   · intro t ht hne
     have hat:l+1≤t:=by have:=(mem_Ico.mp ht).1;omega
     have hkt:=hk t ht
     unfold outerPart
     rw[hkt]
     split
     next hb=>
      have htop:s.m*agreement≤2*h*l+(131071-h)*k:=by
       by_contra! hpos
       exact(Nat.lt_irrefl _) (hkl ▸ (colEnd_lt s h l k).mpr ⟨hb,hpos⟩)
      have hstep:=Nat.mul_le_mul_left (2*h) hat
      rw[Nat.mul_add,Nat.mul_one] at hstep
      have he:s.J<edgeShift s h t:=by unfold edgeShift;rw[hkt];omega
      have hz:outerEnd s h E v d t (min t (orderEnd s E v-1)+1)≤t-s.J:=
       (min_le_left _ _).trans (by omega)
      exact ite_eq_right (not_lt_of_ge hz)
     next=>rfl
   · exact fun h=>(h (mem_Ico.mpr ⟨le_rfl,hl⟩)).elim
 · simp[hl,Ico_eq_empty_of_le (Nat.le_of_not_gt hl)]
def groupValue(s:Shape)(h E:ℕ)(v:RectArgs)(d l r k:ℕ):ℤ:=
 if l<r then
  let C:=bankCore s h E v d k
  corePrefix C s.J r-corePrefix C s.J l+6*outerPart s h E v d l
 else 0
theorem groupValue_eq(s:Shape)(h E:ℕ)(v:RectArgs)(d l r k:ℕ)(hJ:s.J<2*h)
  (hk:∀t∈Ico l r,colEnd s h t=k):
  groupValue s h E v d l r k=6*(∑t∈Ico l r,phaseBlock s h E v d t):=by
 unfold groupValue
 by_cases hl:l<r
 · rw[ite_eq_left hl]
   let C:=bankCore s h E v d k
   change corePrefix C s.J r-corePrefix C s.J l+6*outerPart s h E v d l=_
   have hs:(∑t∈Ico l r,phaseBlock s h E v d t) =
     ∑t∈Ico l r,(60*diagonalCore C s.J t+outerPart s h E v d t):=
    sum_congr rfl fun t ht=>diagonal_eq s h E v d t k (hk t ht)
   rw[hs,sum_add_distrib, ←mul_sum,outer_sum s h E v d l r k hJ hk,ite_eq_left hl]
   simp only[corePrefix,Core.prefix_eq,diagonalCore]
   rw[sum_Ico_eq_sub _ hl.le]
   ring
 · simp[hl,Ico_eq_empty_of_le (Nat.le_of_not_gt hl)]
end
section
open P0_10_5 (Row scan)
open P0_10_5 (scan_sum)
def boundary(s:Shape)(h n i:ℕ):ℕ:=
 if i=0 then 0
 else linearEnd ((131071-h)*(s.B+1-i)) (2*h) (s.m*agreement) n
private theorem lt_boundary(s:Shape)(h n i t:ℕ)(hi:0< i)(hB:i≤ s.B+1):
  t<boundary s h n i↔t<n∧s.B+1-i<colEnd s h t:=by
 have hb:s.B+1-i<s.B+1:=by omega
 simp only[boundary,ite_eq_right (Nat.ne_of_gt hi),colEnd,lt_linearEnd,hb,true_and,add_comm]
private theorem boundary_step(s:Shape)(h n i:ℕ)(hi:i+1≤ s.B+1):
  boundary s h n i≤boundary s h n (i+1):=by
 by_cases hz:i=0
 · simp[hz,boundary]
 by_contra! hn
 let t:=boundary s h n (i+1)
 obtain⟨ht,hk⟩:=(lt_boundary s h n i t (by omega) (by omega)).mp hn
 exact(Nat.lt_irrefl _) ((lt_boundary s h n (i+1) t (by omega) hi).mpr ⟨ht,by omega⟩)
private theorem group_column(s:Shape)(h n i t:ℕ)(hi:i+1≤ s.B+1)
  (ht:t∈Ico (boundary s h n i) (boundary s h n (i+1))):
  colEnd s h t=s.B+1-i:=by
 obtain⟨hl,hr⟩:=mem_Ico.mp ht
 obtain⟨htn,hq⟩:=(lt_boundary s h n (i+1) t (by omega) hi).mp hr
 have hu:colEnd s h t≤ s.B+1-i:=by
  by_contra! hh
  by_cases hz:i=0
  · subst i
    have he:s.B+1<colEnd s h t:=by simpa using hh
    exact(Nat.lt_irrefl _) ((lt_linearEnd _ _ _ _ _).mp he).1
  · exact(not_lt_of_ge hl) ((lt_boundary s h n i t (by omega) (by omega)).mpr ⟨htn,hh⟩)
 omega
private theorem sum_groups(s:Shape)(h n count:ℕ)(hc:count≤ s.B+1)(f:ℕ→ℤ):
  (∑i∈range count, ∑t∈Ico (boundary s h n i) (boundary s h n (i+1)),f t) =
   ∑t∈range (boundary s h n count),f t:=by
 induction count with
 | zero=>simp[boundary]
 | succ i ih=>
  rw[sum_range_succ,ih (by omega:i≤ s.B+1),sum_range_add_sum_Ico f (boundary_step s h n i hc)]
def runValue(s:Shape)(h E:ℕ)(v:RectArgs)(n i:ℕ):ℤ:=
 let l:=boundary s h n i
 let r:=boundary s h n (i+1)
 let k:=s.B+1-i
 groupValue s h E v 0 l r k-groupValue s h E v 1 l r k
def runRow(s:Shape)(h E:ℕ)(v:RectArgs)(n i:ℕ):Row:=
 ⟨true,runValue s h E v n i,runValue s (h+1) E v n i⟩
private theorem run_sum(s:Shape)(h E:ℕ)(v:RectArgs)(n count:ℕ)(hc:count≤ s.B+1)
  (hJ:s.J<2*h)(hb:boundary s h n count=n):
  (∑i∈range count,runValue s h E v n i) =
   6*(∑t∈range n,(phaseBlock s h E v 0 t-phaseBlock s h E v 1 t)):=by
 conv_rhs=>rw[←hb, ←sum_groups s h n count hc,mul_sum]
 apply sum_congr rfl
 intro i hi
 have hc':i+1≤ s.B+1:=Nat.le_trans (mem_range.mp hi) hc
 have hk:=fun t ht=>group_column s h n i t hc' ht
 rw[runValue,groupValue_eq _ _ _ _ _ _ _ _ hJ hk,
  groupValue_eq _ _ _ _ _ _ _ _ hJ hk,sum_sub_distrib]
 ring
theorem checks_of_runs(s:Shape)(N P h E:ℕ)(v:RectArgs)(n count:ℕ)(left next cost costNext:ℤ)
  (hn:s.J+orderEnd s E v=n)(hc:count≤ s.B+1)(hJ:s.J<2*h)
  (hb:boundary s h n count=n)(hbNext:boundary s (h+1) n count=n)
  (hs:scan (runRow s h E v n) 0 count=⟨true,left,next⟩)
  (hl:6*scaledDebit v N P h=cost)(hr:6*scaledDebit v N P (h+1)=costNext)
  (hp:cost<left)(hd:left+costNext≤next+cost):
  BlockChecks s N P h E v:=by
 have hbase:=scan_sum (runRow s h E v n) 0 count false
 have hnext:=scan_sum (runRow s h E v n) 0 count true
 rw[hs] at hbase hnext
 simp only[Bool.false_eq_true,ite_false,ite_true,Nat.zero_add,runRow] at hbase hnext
 rw[run_sum s h E v n count hc hJ hb] at hbase
 rw[run_sum s (h+1) E v n count hc (by omega) hbNext] at hnext
 unfold BlockChecks blockSurplus
 rw[hn]
 omega
end
end
end
section
open P1_7_6 (Quad linearEnd intervalProduct yStart prefixProduct)
open P1_7_6_4 (Line Cubic Core windowCubic prefixCubic cubicInterval corePrefix)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open K1_14 (Shape)
open P0_10_5 (Row scan)
private abbrev ZN:=ℕ×ℕ
private def znVal(x:ZN):ℤ:=(x.1:ℤ)-(x.2:ℤ)
private def znNat(n:ℕ):ZN:=(n,0)
private def znAdd(a b:ZN):ZN:=(Nat.add a.1 b.1,Nat.add a.2 b.2)
private def znSub(a b:ZN):ZN:=(Nat.add a.1 b.2,Nat.add a.2 b.1)
private def znMul(a b:ZN):ZN:=
 (Nat.add (Nat.mul a.1 b.1) (Nat.mul a.2 b.2),Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1))
private def znScale(k:ℕ)(a:ZN):ZN:=(Nat.mul k a.1,Nat.mul k a.2)
private def znBeq(a:ZN)(z:ℕ):Bool:=Nat.beq a.1 (Nat.add a.2 z)
private theorem znAdd_val(a b:ZN):znVal (znAdd a b)=znVal a+znVal b:=by
 unfold znVal znAdd;simp only[Nat.add_eq,Nat.cast_add];ring
private theorem znSub_val(a b:ZN):znVal (znSub a b)=znVal a-znVal b:=by
 unfold znVal znSub;simp only[Nat.add_eq,Nat.cast_add];ring
private theorem znMul_val(a b:ZN):znVal (znMul a b)=znVal a*znVal b:=by
 unfold znVal znMul;simp only[Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul];ring
private theorem znScale_val(k:ℕ)(a:ZN):znVal (znScale k a)=(k:ℤ)*znVal a:=by
 unfold znVal znScale;simp only[Nat.mul_eq,Nat.cast_mul];ring
private theorem znBeq_eq{a:ZN}{z:ℕ}(h:znBeq a z=true):znVal a=(z:ℤ):=by
 unfold znBeq at h;have he:=Nat.eq_of_beq_eq_true h
 unfold znVal;simp only[Nat.add_eq] at he;omega
private def mnN(x y:ℕ):ℕ:=Nat.sub x (Nat.sub x y)
private theorem mnN_eq(x y:ℕ):mnN x y=min x y:=by unfold mnN;simp only[Nat.sub_eq];omega
private def linEndN(base step bound cap:ℕ):ℕ:=
 cond (Nat.blt base bound)
  (cond (Nat.beq step 0) cap (mnN cap (Nat.add (Nat.div (Nat.sub (Nat.sub bound 1) base) step) 1)))
  0
private theorem nat_div_eq(a b:ℕ):Nat.div a b=a/b:=rfl
private theorem linEndN_eq(base step bound cap:ℕ):
  linEndN base step bound cap=linearEnd base step bound cap:=by
 unfold linEndN linearEnd
 by_cases h1:base<bound
 · rw[Nat.blt_eq.mpr h1,Bool.cond_true,ite_eq_left h1]
   by_cases h2:step=0
   · subst h2;simp
   · have hb:Nat.beq step 0=false:=by simpa[Bool.eq_false_iff,Nat.beq_eq] using h2
     rw[hb,Bool.cond_false,ite_eq_right h2,mnN_eq];rfl
 · have hb:Nat.blt base bound=false:=by simpa[Bool.eq_false_iff,Nat.blt_eq] using h1
   rw[hb,Bool.cond_false,ite_eq_right h1]
private def seedEnd1N(U v d R:ℕ):ℕ:=
 cond (Nat.beq v 0) R (mnN R (Nat.sub (Nat.add (Nat.div U v) 1) d))
private theorem seedEnd1N_eq(s:Shape)(v d R:ℕ):
  seedEnd1N s.U v d R=P1_7_6.seedEnd s v d R:=by
 unfold seedEnd1N P1_7_6.seedEnd
 by_cases hv:v=0
 · subst hv;simp
 · have hb:Nat.beq v 0=false:=by simpa[Bool.eq_false_iff,Nat.beq_eq] using hv
   rw[hb,Bool.cond_false,ite_eq_right hv,mnN_eq];rfl
private def seedEndN(U0 U1 o0 o1 d R:ℕ):ℕ:=
 seedEnd1N U1 o1 d (seedEnd1N U0 o0 d R)
private theorem seedEndN_eq(s:Shape)(v:RectArgs)(d R:ℕ):
  seedEndN (v.U 0) (v.U 1) (v.order 0) (v.order 1) d R=seedEnd s v d R:=by
 unfold seedEndN seedEnd
 rw[←seedEnd1N_eq {s with U:=v.U 0}, ←seedEnd1N_eq {s with U:=v.U 1}]
private structure ZLine where
 b:ZN
 s:ZN
private structure ZQuad where
 c:ZN
 l:ZN
 q:ZN
private structure ZCubic where
 c0:ZN
 c1:ZN
 c2:ZN
 c3:ZN
private def zLineVal(l:ZLine):Line:=⟨znVal l.b,znVal l.s⟩
private def zQuadVal(q:ZQuad):Quad:=⟨znVal q.c,znVal q.l,znVal q.q⟩
private def zCubicVal(p:ZCubic):Cubic:=⟨znVal p.c0,znVal p.c1,znVal p.c2,znVal p.c3⟩
private def zQuadOfLines(x y z w:ZN):ZQuad:=
 ⟨znMul x z,znAdd (znMul x w) (znMul y z),znMul y w⟩
private theorem zQuadOfLines_val(x y z w:ZN):
  zQuadVal (zQuadOfLines x y z w)=Quad.ofLines (znVal x) (znVal y) (znVal z) (znVal w):=by
 simp only[zQuadVal,zQuadOfLines,Quad.ofLines,znMul_val,znAdd_val]
private def zLineSub(l r:ZLine):ZLine:=⟨znSub l.b r.b,znSub l.s r.s⟩
private def zLineAddC(l:ZLine)(c:ZN):ZLine:=⟨znAdd l.b c,l.s⟩
private def zLineScale(l:ZLine)(c:ZN):ZLine:=⟨znMul c l.b,znMul c l.s⟩
private def zLineShift(l r:ZLine)(c:ZN):ZLine:=
 ⟨znAdd l.b (znMul c r.b),znAdd l.s (znMul c r.s)⟩
private def zCubicLines(x y z:ZLine):ZCubic:=
 let q:=zQuadOfLines x.b x.s y.b y.s
 ⟨znMul q.c z.b,znAdd (znMul q.c z.s) (znMul q.l z.b),
  znAdd (znMul q.l z.s) (znMul q.q z.b),znMul q.q z.s⟩
private theorem zCubicLines_val(x y z:ZLine):
  zCubicVal (zCubicLines x y z)=Cubic.lines (zLineVal x) (zLineVal y) (zLineVal z):=by
 simp only[zCubicVal,zCubicLines,Cubic.lines,zQuadOfLines,Quad.ofLines,zLineVal,
  znMul_val,znAdd_val]
private def zWindowCubic(L R xLine yLine:ZLine)(b d:ZN):ZCubic:=
 let n:=zLineSub R L
 let x:=zLineShift xLine L b
 let y:=zLineShift yLine L d
 let m:=zLineAddC n (0,1)
 let w:=zLineAddC (zLineScale n (2,0)) (0,1)
 let f:=zCubicLines n x y
 let g:=zCubicLines n m (zLineShift (zLineScale x d) y b)
 let k:=zCubicLines n m w
 let bd:=znMul b d
 ⟨znAdd (znAdd (znScale 6 f.c0) (znScale 3 g.c0)) (znMul bd k.c0),
  znAdd (znAdd (znScale 6 f.c1) (znScale 3 g.c1)) (znMul bd k.c1),
  znAdd (znAdd (znScale 6 f.c2) (znScale 3 g.c2)) (znMul bd k.c2),
  znAdd (znAdd (znScale 6 f.c3) (znScale 3 g.c3)) (znMul bd k.c3)⟩
private theorem zWindowCubic_val(L R xLine yLine:ZLine)(b d:ZN):
  zCubicVal (zWindowCubic L R xLine yLine b d) =
   windowCubic (zLineVal L) (zLineVal R) (zLineVal xLine) (zLineVal yLine) (znVal b) (znVal d):=by
 unfold zWindowCubic windowCubic
 have hsub:zLineVal (zLineSub R L)=(zLineVal R).sub (zLineVal L):=by
  simp[zLineVal,zLineSub,Line.sub,znSub_val]
 have hshx:zLineVal (zLineShift xLine L b)=(zLineVal xLine).shift (zLineVal L) (znVal b):=by
  simp[zLineVal,zLineShift,Line.shift,znAdd_val,znMul_val]
 have hshy:zLineVal (zLineShift yLine L d)=(zLineVal yLine).shift (zLineVal L) (znVal d):=by
  simp[zLineVal,zLineShift,Line.shift,znAdd_val,znMul_val]
 have hm:zLineVal (zLineAddC (zLineSub R L) (0,1))=((zLineVal R).sub (zLineVal L)).addConst (-1):=by
  rw[←hsub]
  simp only[zLineVal,zLineAddC,Line.addConst,znAdd_val]
  congr 1
 have hw:zLineVal (zLineAddC (zLineScale (zLineSub R L) (2,0)) (0,1)) =
   (((zLineVal R).sub (zLineVal L)).scale 2).addConst (-1):=by
  rw[←hsub]
  simp only[zLineVal,zLineAddC,zLineScale,Line.addConst,Line.scale,znAdd_val,znMul_val]
  congr 1<;>(simp only[znVal];norm_num)
 have hxy:zLineVal (zLineShift (zLineScale (zLineShift xLine L b) d) (zLineShift yLine L d) b) =
   (((zLineVal xLine).shift (zLineVal L) (znVal b)).scale (znVal d)).shift
    ((zLineVal yLine).shift (zLineVal L) (znVal d)) (znVal b):=by
  rw[←hshx, ←hshy];simp[zLineVal,zLineShift,zLineScale,Line.shift,Line.scale,znAdd_val,znMul_val]
 have hf:=zCubicLines_val (zLineSub R L) (zLineShift xLine L b) (zLineShift yLine L d)
 have hg:=zCubicLines_val (zLineSub R L) (zLineAddC (zLineSub R L) (0,1))
  (zLineShift (zLineScale (zLineShift xLine L b) d) (zLineShift yLine L d) b)
 have hk:=zCubicLines_val (zLineSub R L) (zLineAddC (zLineSub R L) (0,1))
  (zLineAddC (zLineScale (zLineSub R L) (2,0)) (0,1))
 rw[hsub,hshx,hshy] at hf
 rw[hsub,hm,hxy] at hg
 rw[hsub,hm,hw] at hk
 dsimp only[zCubicVal] at hf hg hk ⊢
 have hf0:=congrArg Cubic.c0 hf;have hf1:=congrArg Cubic.c1 hf
 have hf2:=congrArg Cubic.c2 hf;have hf3:=congrArg Cubic.c3 hf
 have hg0:=congrArg Cubic.c0 hg;have hg1:=congrArg Cubic.c1 hg
 have hg2:=congrArg Cubic.c2 hg;have hg3:=congrArg Cubic.c3 hg
 have hk0:=congrArg Cubic.c0 hk;have hk1:=congrArg Cubic.c1 hk
 have hk2:=congrArg Cubic.c2 hk;have hk3:=congrArg Cubic.c3 hk
 dsimp only at hf0 hf1 hf2 hf3 hg0 hg1 hg2 hg3 hk0 hk1 hk2 hk3
 simp only[znAdd_val,znScale_val,znMul_val,Nat.cast_ofNat]
 rw[hf0,hf1,hf2,hf3,hg0,hg1,hg2,hg3,hk0,hk1,hk2,hk3]
private def zPrefixCubic(p:ZQuad)(q:ZCubic)(n:ℕ):ZN:=
 cond (Nat.beq n 0) (0,0)
  (let m:=Nat.sub n 1
   let t:=Nat.mul n m
   let u:=Nat.mul t (Nat.sub (Nat.mul 2 n) 1)
   let tt:=Nat.mul t t
   let t0:=znScale (Nat.mul 60 n) (znMul p.c q.c0)
   let t1:=znScale (Nat.mul 30 t) (znAdd (znMul p.c q.c1) (znMul p.l q.c0))
   let t2:=znScale (Nat.mul 10 u) (znAdd (znAdd (znMul p.c q.c2) (znMul p.l q.c1)) (znMul p.q q.c0))
   let t3:=znScale (Nat.mul 15 tt) (znAdd (znMul p.c q.c3) (znAdd (znMul p.l q.c2) (znMul p.q q.c1)))
   let t4:=znMul (znScale (Nat.mul 2 u) (Nat.mul 3 t,1)) (znAdd (znMul p.l q.c3) (znMul p.q q.c2))
   let t5:=znMul (znScale (Nat.mul 5 tt) (Nat.mul 2 t,1)) (znMul p.q q.c3)
   znAdd (znAdd (znAdd (znAdd (znAdd t0 t1) t2) t3) t4) t5)
private theorem zPrefixCubic_val(p:ZQuad)(q:ZCubic)(n:ℕ):
  znVal (zPrefixCubic p q n)=prefixCubic (zQuadVal p) (zCubicVal q) n:=by
 cases n with
 | zero=>simp[zPrefixCubic,prefixCubic,znVal]
 | succ k=>
  have hne:Nat.beq (k+1) 0=false:=rfl
  unfold zPrefixCubic prefixCubic zQuadVal zCubicVal
  rw[hne];simp only[Bool.cond_false,znAdd_val,znScale_val,znMul_val]
  have h1:1≤k+1:=by omega
  have h2:1≤2*(k+1):=by omega
  simp only[znVal,Nat.sub_eq,Nat.mul_eq]
  have h1':k+1-1=k:=by omega
  rw[h1']
  push_cast;rw[Nat.cast_sub h2];push_cast;ring
private def zPrefixProduct(p q:ZQuad)(n:ℕ):ZN:=
 cond (Nat.beq n 0) (0,0)
  (let m:=Nat.sub n 1
   let t:=Nat.mul n m
   let u:=Nat.mul t (Nat.sub (Nat.mul 2 n) 1)
   let tt:=Nat.mul t t
   let t0:=znScale (Nat.mul 60 n) (znMul p.c q.c)
   let t1:=znScale (Nat.mul 30 t) (znAdd (znMul p.c q.l) (znMul p.l q.c))
   let t2:=znScale (Nat.mul 10 u) (znAdd (znAdd (znMul p.c q.q) (znMul p.l q.l)) (znMul p.q q.c))
   let t3:=znScale (Nat.mul 15 tt) (znAdd (znMul p.l q.q) (znMul p.q q.l))
   let t4:=znMul (znScale (Nat.mul 2 u) (Nat.mul 3 t,1)) (znMul p.q q.q)
   znAdd (znAdd (znAdd (znAdd t0 t1) t2) t3) t4)
private theorem zPrefixProduct_val(p q:ZQuad)(n:ℕ):
  znVal (zPrefixProduct p q n)=prefixProduct (zQuadVal p) (zQuadVal q) n:=by
 cases n with
 | zero=>simp[zPrefixProduct,prefixProduct,znVal]
 | succ k=>
  have hne:Nat.beq (k+1) 0=false:=rfl
  unfold zPrefixProduct prefixProduct zQuadVal
  rw[hne];simp only[Bool.cond_false,znAdd_val,znScale_val,znMul_val]
  have h1:1≤k+1:=by omega
  have h2:1≤2*(k+1):=by omega
  simp only[znVal,Nat.sub_eq,Nat.mul_eq]
  have h1':k+1-1=k:=by omega
  rw[h1']
  push_cast;rw[Nat.cast_sub h2];push_cast;ring
private def zCubicInterval(p:ZQuad)(q:ZCubic)(l r:ℕ):ZN:=
 cond (Nat.blt l r)
  (cond (Nat.beq l 0) (zPrefixCubic p q r) (znSub (zPrefixCubic p q r) (zPrefixCubic p q l)))
  (0,0)
private theorem zCubicInterval_val(p:ZQuad)(q:ZCubic)(l r:ℕ):
  znVal (zCubicInterval p q l r)=cubicInterval (zQuadVal p) (zCubicVal q) l r:=by
 unfold zCubicInterval cubicInterval
 by_cases h:l<r
 · rw[Nat.blt_eq.mpr h,Bool.cond_true,ite_eq_left h]
   by_cases hl:l=0
   · subst hl;simp[zPrefixCubic_val]
   · have hb:Nat.beq l 0=false:=by simpa[Bool.eq_false_iff,Nat.beq_eq] using hl
     rw[hb,Bool.cond_false,ite_eq_right hl,znSub_val,zPrefixCubic_val,zPrefixCubic_val]
 · have hb:Nat.blt l r=false:=by simpa[Bool.eq_false_iff,Nat.blt_eq] using h
   rw[hb,Bool.cond_false,ite_eq_right h];simp[znVal]
private def zIntervalProduct(p q:ZQuad)(l r:ℕ):ZN:=
 cond (Nat.blt l r) (znSub (zPrefixProduct p q r) (zPrefixProduct p q l)) (0,0)
private theorem zIntervalProduct_val(p q:ZQuad)(l r:ℕ):
  znVal (zIntervalProduct p q l r)=intervalProduct (zQuadVal p) (zQuadVal q) l r:=by
 unfold zIntervalProduct intervalProduct
 by_cases h:l<r
 · rw[Nat.blt_eq.mpr h,Bool.cond_true,ite_eq_left h,znSub_val,zPrefixProduct_val,zPrefixProduct_val]
 · have hb:Nat.blt l r=false:=by simpa[Bool.eq_false_iff,Nat.blt_eq] using h
   rw[hb,Bool.cond_false,ite_eq_right h];simp[znVal]
private def zSeedQuad(U0 U1 o0 o1 d:ℕ):ZQuad:=
 let x:ZN:=(Nat.add U0 1,Nat.mul d o0)
 let y:ZN:=(Nat.add U1 1,Nat.mul d o1)
 zQuadOfLines (znScale 2 x) (0,Nat.mul 2 o0) y (0,o1)
private theorem zSeedQuad_val(s:Shape)(v:RectArgs)(d:ℕ):
  zQuadVal (zSeedQuad (v.U 0) (v.U 1) (v.order 0) (v.order 1) d)=seedQuad s v d:=by
 unfold zSeedQuad seedQuad
 rw[zQuadOfLines_val]
 congr 1<;>(simp[znScale,znVal,Nat.add_eq,Nat.mul_eq];try ring)
private def zCoreWindow(col off step cap:ℕ)(sd:ZQuad)(cl wl:ZLine)(ws:ZN)(x c:ℕ):ZN:=
 let n:=linEndN (Nat.add c off) (Nat.add step 1) col (mnN cap (Nat.sub x c))
 let b:=linEndN (Nat.add x off) step (Nat.add col 1) n
 let L:ZLine:=⟨znNat c,(1,0)⟩
 let fixed:ZLine:=⟨znNat x,(0,0)⟩
 let falling:ZLine:=⟨(col,off),(0,step)⟩
 znAdd
  (zCubicInterval sd (zWindowCubic L fixed cl wl (0,1) ws) 0 b)
  (zCubicInterval sd (zWindowCubic L falling cl wl (0,1) ws) b n)
private theorem zCoreWindow_val(col off step cap:ℕ)(sd:ZQuad)(cl wl:ZLine)(ws:ZN)(x c:ℕ):
  znVal (zCoreWindow col off step cap sd cl wl ws x c) =
   Core.window ⟨col,off,step,cap,zQuadVal sd,zLineVal cl,zLineVal wl,znVal ws⟩ x c:=by
 unfold zCoreWindow Core.window Core.switchEnd Core.nonemptyEnd
 rw[znAdd_val,zCubicInterval_val,zCubicInterval_val,zWindowCubic_val,zWindowCubic_val]
 simp only[linEndN_eq,mnN_eq,Nat.add_eq,Nat.sub_eq]
 congr 2<;>simp[zLineVal,znNat,znVal]
private def zGroupValue(m B J h E U0 U1 o0 o1 d l r k:ℕ):ZN:=
 cond (Nat.blt l r)
  (let D:=Nat.sub 131071 h
   let p:=Nat.sub E 1
   let w:=Nat.mul E d
   let oe:=seedEndN U0 U1 o0 o1 0 (Nat.add (Nat.div B E) 1)
   let cap:=seedEndN U0 U1 o0 o1 d oe
   let sd:=zSeedQuad U0 U1 o0 o1 d
   let cl:ZLine:=⟨(k,w),(0,p)⟩
   let wl:ZLine:=⟨(Nat.mul 2 (Nat.mul m agreement),Nat.mul D (Nat.sub (Nat.add w k) 1)),(0,Nat.add 2 (Nat.mul D p))⟩
   let ws:ZN:=(2,Nat.add (Nat.mul 4 h) D)
   let wr0:=zCoreWindow k w p cap sd cl wl ws r 0
   let wrJ:=zCoreWindow k w p cap sd cl wl ws r (Nat.add J 1)
   let wl0:=zCoreWindow k w p cap sd cl wl ws l 0
   let wlJ:=zCoreWindow k w p cap sd cl wl ws l (Nat.add J 1)
   let cpDiff:=znSub (znSub wr0 wrJ) (znSub wl0 wlJ)
   let ce:=linEndN (Nat.mul (Nat.mul 2 h) l) D (Nat.mul m agreement) (Nat.add B 1)
   let out:=
    cond (Nat.blt ce (Nat.add B 1))
     (let es:=Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.mul 2 h) l) (Nat.mul D ce)) 1) (Nat.mul m agreement)
     let oq:ZQuad:=⟨(Nat.mul 2 (Nat.add (Nat.mul m agreement) l),
       Nat.mul 2 (Nat.add (Nat.mul (Nat.mul 2 h) l) (Nat.mul D ce))),(0,2),(0,0)⟩
     let R:=Nat.add (mnN l (Nat.sub oe 1)) 1
     let oEnd:=mnN (Nat.sub (Nat.add l 1) es)
      (linEndN (Nat.add l w) p (Nat.add ce 1) (seedEndN U0 U1 o0 o1 d R))
     zIntervalProduct sd oq (Nat.sub l J) oEnd)
     (0,0)
   znAdd cpDiff (znScale 6 out))
  (0,0)
private theorem zGroupValue_val(s:Shape)(h E:ℕ)(v:RectArgs)(d l r k:ℕ)(hk:1≤E*d+k):
  znVal (zGroupValue s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) d l r k) =
   groupValue s h E v d l r k:=by
 unfold zGroupValue groupValue
 by_cases hlr:l<r
 · rw[Nat.blt_eq.mpr hlr,Bool.cond_true,ite_eq_left hlr]
   rw[znAdd_val,znSub_val,znSub_val,znSub_val,znScale_val,
    zCoreWindow_val,zCoreWindow_val,zCoreWindow_val,zCoreWindow_val]
   have hC:(⟨k,E*d,E-1,seedEndN (v.U 0) (v.U 1) (v.order 0) (v.order 1) d
     (seedEndN (v.U 0) (v.U 1) (v.order 0) (v.order 1) 0 (s.B/E+1)),
     zQuadVal (zSeedQuad (v.U 0) (v.U 1) (v.order 0) (v.order 1) d),
     zLineVal ⟨(k,E*d),(0,E-1)⟩,
     zLineVal ⟨(2*(s.m*agreement),(131071-h)*(E*d+k-1)),(0,2+(131071-h)*(E-1))⟩,
     znVal (2,4*h+(131071-h))⟩:Core)=bankCore s h E v d k:=by
    unfold bankCore orderEnd
    rw[seedEndN_eq s v 0,seedEndN_eq s v d,zSeedQuad_val s v d]
    congr 1
    · simp[zLineVal,znVal]
    · simp only[zLineVal,znVal];congr 1
      · push_cast;rw[Nat.cast_sub hk];push_cast;ring
      · push_cast;ring
    · simp[znVal];ring
   have hCoreEq:∀x c,
     Core.window ⟨k,Nat.mul E d,Nat.sub E 1,
      seedEndN (v.U 0) (v.U 1) (v.order 0) (v.order 1) d
       (seedEndN (v.U 0) (v.U 1) (v.order 0) (v.order 1) 0 (Nat.add (Nat.div s.B E) 1)),
      zQuadVal (zSeedQuad (v.U 0) (v.U 1) (v.order 0) (v.order 1) d),
      zLineVal ⟨(k,Nat.mul E d),(0,Nat.sub E 1)⟩,
      zLineVal ⟨(Nat.mul 2 (Nat.mul s.m agreement),
       Nat.mul (Nat.sub 131071 h) (Nat.sub (Nat.add (Nat.mul E d) k) 1)),
       (0,Nat.add 2 (Nat.mul (Nat.sub 131071 h) (Nat.sub E 1)))⟩,
      znVal (2,Nat.add (Nat.mul 4 h) (Nat.sub 131071 h))⟩ x c =
     Core.window (bankCore s h E v d k) x c:=by
    intro x c
    simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq,nat_div_eq]
    rw[hC]
   rw[hCoreEq,hCoreEq,hCoreEq,hCoreEq]
   unfold corePrefix outerPart
   congr 1
   congr 1
   simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq,nat_div_eq,linEndN_eq]
   have hce:linearEnd (2*h*l) (131071-h) (s.m*agreement) (s.B+1)=colEnd s h l:=rfl
   rw[hce]
   by_cases hlt:colEnd s h l<s.B+1
   · rw[Nat.blt_eq.mpr hlt,Bool.cond_true,ite_eq_left hlt,zIntervalProduct_val,zSeedQuad_val s v d]
     simp only[mnN_eq,linEndN_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
     rw[seedEndN_eq s v 0,seedEndN_eq s v d]
     congr 1
     · unfold zQuadVal outerQuad widthOrigin
       simp only[znVal,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
       congr 1;ring
   · have hb:Nat.blt (colEnd s h l) (s.B+1)=false:=by
      simpa[Bool.eq_false_iff,Nat.blt_eq] using hlt
     rw[hb,Bool.cond_false,ite_eq_right hlt];simp[znVal]
 · have hb:Nat.blt l r=false:=by simpa[Bool.eq_false_iff,Nat.blt_eq] using hlr
   rw[hb,Bool.cond_false,ite_eq_right hlr];simp[znVal]
private def zBoundary(m B h n i:ℕ):ℕ:=
 cond (Nat.beq i 0) 0
  (linEndN (Nat.mul (Nat.sub 131071 h) (Nat.sub (Nat.add B 1) i)) (Nat.mul 2 h) (Nat.mul m agreement) n)
private theorem zBoundary_eq(s:Shape)(h n i:ℕ):
  zBoundary s.m s.B h n i=boundary s h n i:=by
 unfold zBoundary boundary
 by_cases hi:i=0
 · subst hi;simp
 · have hb:Nat.beq i 0=false:=by simpa[Bool.eq_false_iff,Nat.beq_eq] using hi
   rw[hb,Bool.cond_false,ite_eq_right hi,linEndN_eq];rfl
private def zRunValue(m B J h E U0 U1 o0 o1 n i:ℕ):ZN:=
 let l:=zBoundary m B h n i
 let r:=zBoundary m B h n (Nat.add i 1)
 let k:=Nat.sub (Nat.add B 1) i
 znSub (zGroupValue m B J h E U0 U1 o0 o1 0 l r k) (zGroupValue m B J h E U0 U1 o0 o1 1 l r k)
private theorem zRunValue_val(s:Shape)(h E:ℕ)(v:RectArgs)(n i:ℕ)(hi:i<s.B+1):
  znVal (zRunValue s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) n i) =
   runValue s h E v n i:=by
 unfold zRunValue runValue
 rw[znSub_val,zBoundary_eq,zBoundary_eq,Nat.add_eq,Nat.sub_eq,Nat.add_eq,
  zGroupValue_val s h E v 0 _ _ _ (by omega),
  zGroupValue_val s h E v 1 _ _ _ (by omega)]
private def zScanLoop(m B J h E U0 U1 o0 o1 n:ℕ):ℕ→ZN×ZN
 | 0=>((0,0),(0,0))
 | k+1=>
  let prev:=zScanLoop m B J h E U0 U1 o0 o1 n k
  (znAdd prev.1 (zRunValue m B J h E U0 U1 o0 o1 n k),
   znAdd prev.2 (zRunValue m B J (Nat.add h 1) E U0 U1 o0 o1 n k))
private theorem zScanLoop_val(s:Shape)(h E:ℕ)(v:RectArgs)(n count:ℕ)(hc:count≤ s.B+1):
  znVal (zScanLoop s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) n count).1 =
   (scan (runRow s h E v n) 0 count).base ∧
  znVal (zScanLoop s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) n count).2 =
   (scan (runRow s h E v n) 0 count).slope ∧
  (scan (runRow s h E v n) 0 count).ok=true:=by
 induction count with
 | zero=>simp[zScanLoop,scan,znVal]
 | succ k ih=>
  obtain⟨hb,hs,hok⟩:=ih (by omega)
  unfold zScanLoop scan P0_10_5.Row.add
  simp only[Nat.zero_add,runRow,znAdd_val,hb,hs,hok,Bool.and_self]
  exact⟨by rw[zRunValue_val s h E v n k (by omega)],
      by rw[Nat.add_eq,zRunValue_val s (h+1) E v n k (by omega)],trivial⟩
def checkScanN(s:Shape)(h E:ℕ)(v:RectArgs)(n count left next:ℕ):Bool:=
 let res:=zScanLoop s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) n count
 znBeq res.1 left && znBeq res.2 next
theorem checks_of_runs_fast(s:Shape)(N P h E:ℕ)(v:RectArgs)(n count left next cost costNext:ℕ)
  (hn:s.J+orderEnd s E v=n)(hc:count≤ s.B+1)(hJ:s.J<2*h)
  (hb:boundary s h n count=n)(hbNext:boundary s (h+1) n count=n)
  (hs:checkScanN s h E v n count left next=true)
  (hl:6*scaledDebit v N P h=(cost:ℤ))(hr:6*scaledDebit v N P (h+1)=(costNext:ℤ))
  (hp:cost<left)(hd:left+costNext≤next+cost):
  BlockChecks s N P h E v:=by
 unfold checkScanN at hs
 rw[Bool.and_eq_true] at hs
 have hval:=zScanLoop_val s h E v n count hc
 have hscan:scan (runRow s h E v n) 0 count=⟨true,(left:ℤ),(next:ℤ)⟩:=by
  cases hsc:scan (runRow s h E v n) 0 count with
  | mk ok base slope=>
   rw[hsc] at hval
   dsimp only at hval
   rw[hval.2.2, ←hval.1, ←hval.2.1,znBeq_eq hs.1,znBeq_eq hs.2]
 exact checks_of_runs s N P h E v n count (left:ℤ) (next:ℤ) (cost:ℤ) (costNext:ℤ)
  hn hc hJ hb hbNext hscan hl hr (by exact_mod_cast hp) (by exact_mod_cast hd)
end
end Lower6960.FarSummitTerminalArithmetic
namespace Lower6960.FarSummitTerminalArithmetic
open HighCore82258 (Bank)
open KoalaRect (rectGain rectDebit)
theorem strict_of_checks{lo h E:ℕ}{b:Bank}{v:RectArgs}
  (hl:lo≤h)(hh:h<131071)(hf:lo+1≤131071)
  (hj:b.shape.J≤131071-(lo+1))(he:0<E)
  (hc:BlockChecks b.shape b.nodeRows b.poleMoment lo E v):
  rectDebit h b.nodeRows b.poleMoment v.U<rectGain agreement h b.shape E v.U v.order:=by
 unfold BlockChecks at hc
 rw[blockSurplus_eq b lo E v (by omega) (by omega) he,
  blockSurplus_eq b (lo+1) E v hf hj he] at hc
 exact strict_of_first_difference hl hh (by omega) (by omega)
end Lower6960.FarSummitTerminalArithmetic
end Z7000FarTerm0
section Z7000FarTerm1
set_option autoImplicit true
set_option maxRecDepth 18000
set_option maxHeartbeats 0
namespace Lower6960.FarSummitTerminal
open FarSummitTerminalArithmetic
open P1_7_1_3 (blockEstimate block_append momentEstimate)
def terminalBank:P1_7.Bank:=⟨⟨2407,3400,663,550000⟩,391075862675456,3380937551023⟩
private theorem momentBlock0:blockEstimate 3400 663 663 63=146480880 :=Kq
private theorem momentBlock1:blockEstimate 3400 663 726 63=982193520 :=Kq
private theorem momentBlock2:blockEstimate 3400 663 663 126=1128674400:=
 block_append momentBlock0 momentBlock1 rfl rfl rfl
private theorem momentBlock3:blockEstimate 3400 663 789 63=2596802565 :=Kq
private theorem momentBlock4:blockEstimate 3400 663 852 64=5044197520 :=Kq
private theorem momentBlock5:blockEstimate 3400 663 789 127=7641000085:=
 block_append momentBlock3 momentBlock4 rfl rfl rfl
private theorem momentBlock6:blockEstimate 3400 663 663 253=8769674485:=
 block_append momentBlock2 momentBlock5 rfl rfl rfl
private theorem momentBlock7:blockEstimate 3400 663 916 63=8027041260 :=Kq
private theorem momentBlock8:blockEstimate 3400 663 979 64=11923208400 :=Kq
private theorem momentBlock9:blockEstimate 3400 663 916 127=19950249660:=
 block_append momentBlock7 momentBlock8 rfl rfl rfl
private theorem np64:blockEstimate 3400 663 1043 63=16043323170 :=Kq
private theorem np7f:blockEstimate 3400 663 1106 64=21232666032 :=Kq
private theorem np7q:blockEstimate 3400 663 1043 127=37275989202:=
 block_append np64 np7f rfl rfl rfl
private theorem np7y:blockEstimate 3400 663 916 254=57226238862:=
 block_append momentBlock9 np7q rfl rfl rfl
private theorem np7z:blockEstimate 3400 663 663 507=65995913347:=
 block_append momentBlock6 np7y rfl rfl rfl
private theorem np7A:blockEstimate 3400 663 1170 63=26258503908 :=Kq
private theorem np7B:blockEstimate 3400 663 1233 64=32579280880 :=Kq
private theorem np7C:blockEstimate 3400 663 1170 127=58837784788:=
 block_append np7A np7B rfl rfl rfl
private theorem np7D:blockEstimate 3400 663 1297 63=38267689047 :=Kq
private theorem np7E:blockEstimate 3400 663 1360 64=45169667712 :=Kq
private theorem np7F:blockEstimate 3400 663 1297 127=83437356759:=
 block_append np7D np7E rfl rfl rfl
private theorem np7G:blockEstimate 3400 663 1170 254=142275141547:=
 block_append np7C np7F rfl rfl rfl
private theorem np7H:blockEstimate 3400 663 1424 63=50334828096 :=Kq
private theorem np7I:blockEstimate 3400 663 1487 64=56754311040 :=Kq
private theorem np7J:blockEstimate 3400 663 1424 127=107089139136:=
 block_append np7H np7I rfl rfl rfl
private theorem np7K:blockEstimate 3400 663 1551 63=61063753044 :=Kq
private theorem np7L:blockEstimate 3400 663 1614 64=66968118400 :=Kq
private theorem np7M:blockEstimate 3400 663 1551 127=128031871444:=
 block_append np7K np7L rfl rfl rfl
private theorem np7N:blockEstimate 3400 663 1424 254=235121010580:=
 block_append np7J np7M rfl rfl rfl
private theorem np7O:blockEstimate 3400 663 1170 508=377396152127:=
 block_append np7G np7N rfl rfl rfl
private theorem np7P:blockEstimate 3400 663 663 1015=443392065474:=
 block_append np7z np7O rfl rfl rfl
private theorem np7Q:blockEstimate 3400 663 1678 63=70443261336 :=Kq
private theorem np7R:blockEstimate 3400 663 1741 64=75811089792 :=Kq
private theorem np7S:blockEstimate 3400 663 1678 127=146254351128:=
 block_append np7Q np7R rfl rfl rfl
private theorem np7T:blockEstimate 3400 663 1805 63=78473352972 :=Kq
private theorem np7U:blockEstimate 3400 663 1868 64=83283225216 :=Kq
private theorem np7V:blockEstimate 3400 663 1805 127=161756578188:=
 block_append np7T np7U rfl rfl rfl
private theorem np7W:blockEstimate 3400 663 1678 254=308010929316:=
 block_append np7S np7V rfl rfl rfl
private theorem np7X:blockEstimate 3400 663 1932 63=85154027952 :=Kq
private theorem np7Y:blockEstimate 3400 663 1995 64=89384524672 :=Kq
private theorem np7Z:blockEstimate 3400 663 1932 127=174538552624:=
 block_append np7X np7Y rfl rfl rfl
private theorem np70:blockEstimate 3400 663 2059 63=90485286276 :=Kq
private theorem np71:blockEstimate 3400 663 2122 64=94114988160 :=Kq
private theorem np72:blockEstimate 3400 663 2059 127=184600274436:=
 block_append np70 np71 rfl rfl rfl
private theorem np73:blockEstimate 3400 663 1932 254=359138827060:=
 block_append np7Z np72 rfl rfl rfl
private theorem np74:blockEstimate 3400 663 1678 508=667149756376:=
 block_append np7W np73 rfl rfl rfl
private theorem np75:blockEstimate 3400 663 2186 63=94467127944 :=Kq
private theorem np76:blockEstimate 3400 663 2249 64=97474615680 :=Kq
private theorem np77:blockEstimate 3400 663 2186 127=191941743624:=
 block_append np75 np76 rfl rfl rfl
private theorem np78:blockEstimate 3400 663 2313 63=97099552956 :=Kq
private theorem np79:blockEstimate 3400 663 2376 64=99463407232 :=Kq
private theorem np8a:blockEstimate 3400 663 2313 127=196562960188:=
 block_append np78 np79 rfl rfl rfl
private theorem np8b:blockEstimate 3400 663 2186 254=388504703812:=
 block_append np77 np8a rfl rfl rfl
private theorem np8c:blockEstimate 3400 663 2440 63=98382561312 :=Kq
private theorem np8d:blockEstimate 3400 663 2503 64=100081362816 :=Kq
private theorem np8e:blockEstimate 3400 663 2440 127=198463924128:=
 block_append np8c np8d rfl rfl rfl
private theorem np8f:blockEstimate 3400 663 2567 63=98316153012 :=Kq
private theorem np8g:blockEstimate 3400 663 2630 64=99328482432 :=Kq
private theorem np8h:blockEstimate 3400 663 2567 127=197644635444:=
 block_append np8f np8g rfl rfl rfl
private theorem np8i:blockEstimate 3400 663 2440 254=396108559572:=
 block_append np8e np8h rfl rfl rfl
private theorem np8j:blockEstimate 3400 663 2186 508=784613263384:=
 block_append np8b np8i rfl rfl rfl
private theorem np8k:blockEstimate 3400 663 1678 1016=1451763019760:=
 block_append np74 np8j rfl rfl rfl
private theorem np8l:blockEstimate 3400 663 663 2031=1895155085234:=
 block_append np7P np8k rfl rfl rfl
private theorem np8m:blockEstimate 3400 663 2694 63=96900328056 :=Kq
private theorem np8n:blockEstimate 3400 663 2757 64=97204766080 :=Kq
private theorem np8o:blockEstimate 3400 663 2694 127=194105094136:=
 block_append np8m np8n rfl rfl rfl
private theorem np8p:blockEstimate 3400 663 2821 63=94135086444 :=Kq
private theorem np8q:blockEstimate 3400 663 2884 64=93710213760 :=Kq
private theorem np8r:blockEstimate 3400 663 2821 127=187845300204:=
 block_append np8p np8q rfl rfl rfl
private theorem np8s:blockEstimate 3400 663 2694 254=381950394340:=
 block_append np8o np8r rfl rfl rfl
private theorem np8t:blockEstimate 3400 663 2948 63=90020428176 :=Kq
private theorem np8u:blockEstimate 3400 663 3011 64=88844825472 :=Kq
private theorem np8v:blockEstimate 3400 663 2948 127=178865253648:=
 block_append np8t np8u rfl rfl rfl
private theorem np8w:blockEstimate 3400 663 3075 63=84556353252 :=Kq
private theorem np8x:blockEstimate 3400 663 3138 64=82608601216 :=Kq
private theorem np8y:blockEstimate 3400 663 3075 127=167164954468:=
 block_append np8w np8x rfl rfl rfl
private theorem np8z:blockEstimate 3400 663 2948 254=346030208116:=
 block_append np8v np8y rfl rfl rfl
private theorem np8A:blockEstimate 3400 663 2694 508=727980602456:=
 block_append np8s np8z rfl rfl rfl
private theorem np8B:blockEstimate 3400 663 3202 63=77742861672 :=Kq
private theorem np8C:blockEstimate 3400 663 3265 64=75001540992 :=Kq
private theorem np8D:blockEstimate 3400 663 3202 127=152744402664:=
 block_append np8B np8C rfl rfl rfl
private theorem np8E:blockEstimate 3400 663 3329 63=69579953436 :=Kq
private theorem np8F:blockEstimate 3400 663 3392 64=66055739991 :=Kq
private theorem np8G:blockEstimate 3400 663 3329 127=135635693427:=
 block_append np8E np8F rfl rfl rfl
private theorem np8H:blockEstimate 3400 663 3202 254=288380096091:=
 block_append np8D np8G rfl rfl rfl
private theorem np8I:blockEstimate 3400 663 3456 63=60349244989 :=Kq
private theorem np8J:blockEstimate 3400 663 3519 64=56533123636 :=Kq
private theorem np8K:blockEstimate 3400 663 3456 127=116882368625:=
 block_append np8I np8J rfl rfl rfl
private theorem np8L:blockEstimate 3400 663 3583 63=50959487483 :=Kq
private theorem np8M:blockEstimate 3400 663 3646 64=47046517501 :=Kq
private theorem np8N:blockEstimate 3400 663 3583 127=98006004984:=
 block_append np8L np8M rfl rfl rfl
private theorem np8O:blockEstimate 3400 663 3456 254=214888373609:=
 block_append np8K np8N rfl rfl rfl
private theorem np8P:blockEstimate 3400 663 3202 508=503268469700:=
 block_append np8H np8O rfl rfl rfl
private theorem np8Q:blockEstimate 3400 663 2694 1016=1231249072156:=
 block_append np8A np8P rfl rfl rfl
private theorem np8R:blockEstimate 3400 663 3710 63=41737073874 :=Kq
private theorem np8S:blockEstimate 3400 663 3773 64=37859121173 :=Kq
private theorem np8T:blockEstimate 3400 663 3710 127=79596195047:=
 block_append np8R np8S rfl rfl rfl
private theorem np8U:blockEstimate 3400 663 3837 63=32931770162 :=Kq
private theorem np8V:blockEstimate 3400 663 3900 64=29215260012 :=Kq
private theorem np8W:blockEstimate 3400 663 3837 127=62147030174:=
 block_append np8U np8V rfl rfl rfl
private theorem np65:blockEstimate 3400 663 3710 254=141743225221:=
 block_append np8T np8W rfl rfl rfl
private theorem np66:blockEstimate 3400 663 3964 63=24774825508 :=Kq
private theorem np67:blockEstimate 3400 663 4027 64=21335292954 :=Kq
private theorem np68:blockEstimate 3400 663 3964 127=46110118462:=
 block_append np66 np67 rfl rfl rfl
private theorem np69:blockEstimate 3400 663 4091 63=17440494585 :=Kq
private theorem np7a:blockEstimate 3400 663 4154 64=14382942960 :=Kq
private theorem np7b:blockEstimate 3400 663 4091 127=31823437545:=
 block_append np69 np7a rfl rfl rfl
private theorem np7c:blockEstimate 3400 663 3964 254=77933556007:=
 block_append np68 np7b rfl rfl rfl
private theorem np7d:blockEstimate 3400 663 3710 508=219676781228:=
 block_append np65 np7c rfl rfl rfl
private theorem np7e:blockEstimate 3400 663 4218 63=11178196749 :=Kq
private theorem np7g:blockEstimate 3400 663 4281 64=8652404376 :=Kq
private theorem np7h:blockEstimate 3400 663 4218 127=19830601125:=
 block_append np7e np7g rfl rfl rfl
private theorem np7i:blockEstimate 3400 663 4345 63=6188663000 :=Kq
private theorem np7j:blockEstimate 3400 663 4408 64=4276282456 :=Kq
private theorem np7k:blockEstimate 3400 663 4345 127=10464945456:=
 block_append np7i np7j rfl rfl rfl
private theorem np7l:blockEstimate 3400 663 4218 254=30295546581:=
 block_append np7h np7k rfl rfl rfl
private theorem np7m:blockEstimate 3400 663 4472 63=2592872944 :=Kq
private theorem np7n:blockEstimate 3400 663 4535 64=1377480144 :=Kq
private theorem np7o:blockEstimate 3400 663 4472 127=3970353088:=
 block_append np7m np7n rfl rfl rfl
private theorem np7p:blockEstimate 3400 663 4599 63=511812288 :=Kq
private theorem np7r:blockEstimate 3400 663 4662 64=78900448 :=Kq
private theorem np7s:blockEstimate 3400 663 4599 127=590712736:=
 block_append np7p np7r rfl rfl rfl
private theorem np7t:blockEstimate 3400 663 4472 254=4561065824:=
 block_append np7o np7s rfl rfl rfl
private theorem np7u:blockEstimate 3400 663 4218 508=34856612405:=
 block_append np7l np7t rfl rfl rfl
private theorem np7v:blockEstimate 3400 663 3710 1016=254533393633:=
 block_append np7d np7u rfl rfl rfl
private theorem np7w:blockEstimate 3400 663 2694 2032=1485782465789:=
 block_append np8Q np7v rfl rfl rfl
private theorem np7x:blockEstimate 3400 663 663 4063=3380937551023:=
 block_append np8l np7w rfl rfl rfl
private theorem momentChecked:momentEstimate 3400 663=3380937551023:=np7x
theorem bank_checked:P3_7_1.BankOK terminalBank:=
 P3_7_1.checked terminalBank rfl rfl rfl rfl rfl
  (by decide) (by decide) Kq (by decide) momentChecked
def witness:ℕ→RectArgs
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
private theorem receipt1:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 1 (witness 1):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 664 41 41107170534301105167117888000 41107429405593733039550668800 41058226478319089334772495680 41058229156031366845135441920
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt2:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 2 (witness 2):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 664 41 41107170534301105167117888000 41107429405593733039550668800 41058226478319089334772495680 41058229156031366845135441920
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt3:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 3 (witness 3):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 664 41 41107170534301105167117888000 41107429405593733039550668800 41058226478319089334772495680 41058229156031366845135441920
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt4:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 4 (witness 4):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 664 41 40985203624015204083229128000 40985461727224519162511692800 40936449016600909584425743680 40936451694313187094788689920
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt5:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 5 (witness 5):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 664 41 40869987536859645757686350400 40870244914498773791447639040 40821411892105296577171748160 40821414569817574087534694400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt6:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 6 (witness 6):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 664 41 40510743891506488555885512000 40510999006818493799221171200 40462726252148157131206620480 40462728929860434641569566720
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt7:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 7 (witness 7):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 665 41 40433772556320081152410886400 40434027111847191231041425920 40386296026125752968611558720 40386298703838030478974504960
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt8:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 8 (witness 8):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 665 41 40054037109183920449777743360 40054289199622009409586401280 40007564406353748599325783360 40007567084066026109688729600
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt9:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 9 (witness 9):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 665 41 39639848832783745434111024000 39640098266224113098383885440 39594292742444565953646884160 39594295420156843464009830400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3x:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 10 (witness 10):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 666 41 39280239533287236737624273280 39280486605304647726570234240 39235785573492684250613478720 39235788251204961760976424960
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3y:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 11 (witness 11):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 666 41 38695717813745261942094412800 38695961134722838351680921600 38652565027166887827576386880 38652567704879165337939333120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3z:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 12 (witness 12):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 667 41 38148673227688923414901159680 38148913024408366899983516160 38106815199813190370804823360 38106817877525467881167769600
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3A:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 13 (witness 13):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 667 41 37533233286455229824637634560 37533469128137149368977786880 37492776570816917991618442560 37492779248529195501981388800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3B:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 14 (witness 14):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 668 41 36829567367951024818612834560 36829798711376304320615278080 36790579450854597507341808960 36790582128566875017704755200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3C:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 15 (witness 15):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 668 41 36013003028664090943777044480 36013229159646774502641853440 35975677259218562554201830720 35975679936930840064564776960
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3D:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 16 (witness 16):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 668 41 34854998026807455930802353600 34855216831265725839808684800 34819661878576268100867650880 34819664556288545611230597120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3E:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 17 (witness 17):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 669 41 33648912084325406341666161600 33649123258929575261985373440 33615643241483365655331927360 33615645919195643165694873600
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt18:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 18 (witness 18):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 669 41 32444691056986217785067520000 32444894621161364754888662400 32413443484086463561307714880 32413446161798741071670661120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3F:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 19 (witness 19):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 669 41 30688026285135040976022192000 30688218806173607726889206400 30659398202992948579243586880 30659400880705226089606533120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3G:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 20 (witness 20):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 669 41 29139797567626321995132523200 29139980353454978867709008640 29113491570824579527138800960 29113494248536857037501747200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3H:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 21 (witness 21):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 670 42 28052649594880727138192584800 28052825522170517817891755040 28028100866740665703390704960 28028103544452943213753651200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3I:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 22 (witness 22):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 670 42 26120978220636261026228183040 26121142035117962691199488000 26099138803912260460299351360 26099141481624537970662297600
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3J:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 23 (witness 23):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 670 42 24864613080442238923175017440 24864768994552091448646387680 24844660145894557664347878720 24844662823606835174710824960
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3K:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 24 (witness 24):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 670 42 23391803817098731560631760640 23391950489550347954287852800 23373951428419233398945674560 23373954106131510909308620800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3L:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 25 (witness 25):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 670 42 21755539602287135567911548000 21755676020329799394407943840 21739948495545085929381360960 21739951173257363439744307200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3M:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 26 (witness 26):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 670 42 20214823800896719357904640000 20214950564488514950567728000 20201355432465569568573814080 20201358110177847078936760320
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3N:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 27 (witness 27):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 670 42 18789184779901504350531609600 18789302610294726034069776000 18777679728369167100279977280 18777682406081444610642923520
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3O:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 28 (witness 28):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 672 42 23863455450313351577635645440 23863604788562540170086688320 23846577451275460169568548160 23846580128987737679931494400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3P:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 29 (witness 29):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 673 42 22724487092811466468212926400 22724629295471636440664145600 22709170221744755852390364480 22709172899457033362753310720
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3Q:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 30 (witness 30):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 673 42 21643943960144699195251636800 21644079392959172542391947200 21630109743137186001294914880 21630112420849463511657861120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3R:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 31 (witness 31):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 673 42 20628124494072037550577806400 20628253563629991445885809600 20615678062385121389653980480 20615680740097398900016926720
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3S:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 32 (witness 32):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 674 42 22564063638676139840708580000 22564204636784521749841519200 22550084221278454993858524480 22550086898990732504221470720
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3T:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 33 (witness 33):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 675 42 21718276062631190229548499840 21718411760270659158291830400 21705465017496694963337098560 21705467695208972473700044800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3U:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 34 (witness 34):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 675 42 21330209204817575504897066400 21330342434289433850162431200 21318136810222407613152425280 21318139487934685123515371520
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3V:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 35 (witness 35):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 675 42 20565458573367675297750428160 20565587011811610430345674240 20554433653503990264704988480 20554436331216267775067934720
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3W:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 36 (witness 36):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 677 42 22728376954068364698284905920 22728518665025219330919960960 22715943798851346558541296960 22715946476563624068904243200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3X:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 37 (witness 37):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 678 42 22393354661191525418394301440 22393494231291452319251880960 22381615079384321415382758720 22381617757096598925745704960
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3Y:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 38 (witness 38):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 678 42 22096469786657586950020416480 22096607455602255954574559520 22085367121005901031595504960 22085369798718178541958451200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw3Z:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 39 (witness 39):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 679 42 21789406982400068561917903200 21789542686964005592697774240 21778952031855747407417636160 21778954709568024917780582400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw30:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 40 (witness 40):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 680 42 21795921372524686872646429440 21796057041857327749935908160 21785882173462072228156994880 21785884851174349738519941120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw31:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 41 (witness 41):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 681 43 22081608096731181627596576640 22081745440647316803998799360 22071820792932658003940930880 22071823470644935514303877120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw32:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 42 (witness 42):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 681 43 20800174932792203393175019200 20800304348296502623293288000 20791586062811524030476252480 20791588740523801540839198720
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw33:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 43 (witness 43):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 684 43 23122339468587044071754227200 23122483011982619601281677440 23112914860157859466606474560 23112917537870136976969420800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw34:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 44 (witness 44):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 693 44 29452694678858252698897140000 29452876494816458165252400000 29442321231986930934401398080 29442323909699208444764344320
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw35:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 45 (witness 45):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 700 44 32939976652724640669542246880 32940179219957037236407540800 32930909564236251512333071680 32930912241948529022696017920
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw36:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 46 (witness 46):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 705 45 35070761642637470263466280480 35070976707046604494204553280 35063483118668184336402150720 35063485796380461846765096960
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw37:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 47 (witness 47):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 710 45 36467301210715412291419971840 36467524358960942209300093440 36461765983611856317473551680 36461768661324133827836497920
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw38:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 48 (witness 48):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 715 46 37425272757933842730753454080 37425501383834408147478581760 37421284684409064470745380160 37421287362121341981108326400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw39:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 49 (witness 49):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 719 46 38119662326297401170865783200 38119894886112419193437157120 38116974363149444220609295680 38116977040861721730972241920
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4a:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 50 (witness 50):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 723 46 38635040244788706120485070240 38635275706762453076554162560 38633391280492736689239946560 38633393958205014199602892800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4b:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 51 (witness 51):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 711 45 33687069745808944491379228800 33687275922591443867426918400 33682819255154906147952194880 33682821932867183658315141120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4c:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 52 (witness 52):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 714 45 34063285718454590801174342400 34063494017139793049269593600 34059787213140411523215324480 34059789890852689033578270720
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4d:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 53 (witness 53):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 717 46 34367303969082034902222543360 34367513975130308674448482560 34364441501302216796866278720 34364444179014494307229224960
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4e:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 54 (witness 54):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 720 46 34619032143910993587151104000 34619243563237882294493107200 34616688494758032458644649280 34616691172470309969007595520
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4f:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 55 (witness 55):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 722 46 34829813258168344392593743200 34830025866069291101334614400 34827869407103600684642268480 34827872084815878195005214720
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4g:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 56 (witness 56):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 724 46 35007943987766584089844696800 35008157607881994704260192320 35006293170897709525504292160 35006295848609987035867238400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4h:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 57 (witness 57):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 723 46 35156923813329791353194067200 35157138288380321762301842880 35155470222557029538861348160 35155472900269307049224294400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4i:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 58 (witness 58):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 722 46 35287055431579538564177280960 35287270663602468475584797760 35285717598113238442027709760 35285720275825515952390656000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4j:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 59 (witness 59):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 721 46 36395751482709340599320372640 36395973332262218629285492320 36394657606416907337926374720 36394660284129184848289320960
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4k:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 60 (witness 60):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 720 46 37801349752002059412970421760 37801580015014986088699960320 37800443004614520646977910080 37800445682326798157340856320
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4l:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 61 (witness 61):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 719 46 38846964680657799351731246880 38847201224154292025543972160 38846074908723570538005591360 38846077586435848048368537600
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4m:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 62 (witness 62):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 718 46 38902187863836459688660374240 38902424778382289176275743520 38901071162683177381217367360 38901073840395454891580313600
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4n:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 63 (witness 63):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 717 46 39800327768230811493191639040 39800570107308402266150906880 39799062882077670809512637760 39799065559789948319875584000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4o:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 64 (witness 64):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 717 46 39838584831356350131673799520 39838827455729192170098891360 39837004355522144523548554560 39837007033234422033911500800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4p:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 65 (witness 65):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 716 46 42583290662395913982371210880 42583549685693485978655524800 42582251106461061972166374720 42582253784173339482529320960
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4q:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 66 (witness 66):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 715 46 42587019854420143433387466240 42587278987277176002593487360 42585496197654618680788710720 42585498875366896191151656960
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4r:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 67 (witness 67):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 714 45 42590230512051916911085858080 42590489751565013343620283840 42588220646673877205546890560 42588223324386154715909836800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4s:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 68 (witness 68):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 714 45 42592879257027009024744712800 42593138600413190929777360800 42590381409769655206883292480 42590384087481932717246238720
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4t:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 69 (witness 69):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 713 45 42595275001274737034513538240 42595534447690270485279386880 42592286302628320260159370560 42592288980340597770522316800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4u:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 70 (witness 70):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 712 45 42597318188996681058610041600 42597577735694959402611239040 42593842069424803052193510720 42593844747137080562556456960
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4v:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 71 (witness 71):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 711 45 42599142701071584712667130240 42599402346880006833994699680 42595177504080254492317250880 42595180181792532002680197120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4w:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 72 (witness 72):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 711 45 42600729435606059269183176960 42600989179417350446840954880 42596276915004188452505974080 42596279592716465962868920320
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4x:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 73 (witness 73):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 710 45 42602160358073313894549081600 42602420197903359882235658400 42597222986020949436818191680 42597225663733226947181137920
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem nw4y:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5567 74 (witness 74):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 709 45 42604962716371193452403530560 42605221944079904696031013920 42603378002252446793926374720 42603380679964724304289320960
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
theorem checked(i:Fin 75)(pos:0< i.val):
  BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment 5567 i.val (witness i.val):=by
 fin_cases i
 · change 0<0 at pos;omega
 · exact receipt1
 · exact receipt2
 · exact receipt3
 · exact receipt4
 · exact receipt5
 · exact receipt6
 · exact receipt7
 · exact receipt8
 · exact receipt9
 · exact nw3x
 · exact nw3y
 · exact nw3z
 · exact nw3A
 · exact nw3B
 · exact nw3C
 · exact nw3D
 · exact nw3E
 · exact receipt18
 · exact nw3F
 · exact nw3G
 · exact nw3H
 · exact nw3I
 · exact nw3J
 · exact nw3K
 · exact nw3L
 · exact nw3M
 · exact nw3N
 · exact nw3O
 · exact nw3P
 · exact nw3Q
 · exact nw3R
 · exact nw3S
 · exact nw3T
 · exact nw3U
 · exact nw3V
 · exact nw3W
 · exact nw3X
 · exact nw3Y
 · exact nw3Z
 · exact nw30
 · exact nw31
 · exact nw32
 · exact nw33
 · exact nw34
 · exact nw35
 · exact nw36
 · exact nw37
 · exact nw38
 · exact nw39
 · exact nw4a
 · exact nw4b
 · exact nw4c
 · exact nw4d
 · exact nw4e
 · exact nw4f
 · exact nw4g
 · exact nw4h
 · exact nw4i
 · exact nw4j
 · exact nw4k
 · exact nw4l
 · exact nw4m
 · exact nw4n
 · exact nw4o
 · exact nw4p
 · exact nw4q
 · exact nw4r
 · exact nw4s
 · exact nw4t
 · exact nw4u
 · exact nw4v
 · exact nw4w
 · exact nw4x
 · exact nw4y
theorem positive{h:ℕ}(lo:5567≤h)(hi:h≤11357)(i:Fin 75)(pos:0< i.val):
  KoalaRect.rectDebit h terminalBank.nodeRows terminalBank.poleMoment (witness i.val).U <
   KoalaRect.rectGain 178286 h terminalBank.shape i.val (witness i.val).U (witness i.val).order:=
 strict_of_checks lo (by omega) (by decide) (by decide) pos (checked i pos)
end Lower6960.FarSummitTerminal
end Z7000FarTerm1
end
