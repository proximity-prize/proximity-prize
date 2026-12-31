import ProximityPrize.SubmissionLower.LegacyPart162
import ArkLib.Data.Polynomial.ClassicalWronskian
import ProximityPrize.SubmissionLower.SummitBanks7101
import ProximityPrize.SubmissionLower.SummitFactor7101
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
section
/- Adapted from eylonyogev’s 71.00 proof for the 178305 agreement threshold. -/
set_option linter.unusedSectionVars false
/- RangeTerminal71 -/
section
section Z7000FarTerm0
set_option autoImplicit true
set_option autoImplicit true
set_option maxRecDepth 18000
namespace Lower6960.FarSummitTerminalArithmetic
section
abbrev agreement:ℕ:=178305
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
private theorem momentBlock0:blockEstimate 3400 663 663 63=146480880:=Kq
private theorem momentBlock1:blockEstimate 3400 663 726 63=982193520:=Kq
private theorem momentBlock2:blockEstimate 3400 663 663 126=1128674400:=
 block_append momentBlock0 momentBlock1 rfl rfl rfl
private theorem momentBlock3:blockEstimate 3400 663 789 63=2596802565:=Kq
private theorem momentBlock4:blockEstimate 3400 663 852 64=5044197520:=Kq
private theorem momentBlock5:blockEstimate 3400 663 789 127=7641000085:=
 block_append momentBlock3 momentBlock4 rfl rfl rfl
private theorem momentBlock6:blockEstimate 3400 663 663 253=8769674485:=
 block_append momentBlock2 momentBlock5 rfl rfl rfl
private theorem momentBlock7:blockEstimate 3400 663 916 63=8027041260:=Kq
private theorem momentBlock8:blockEstimate 3400 663 979 64=11923208400:=Kq
private theorem momentBlock9:blockEstimate 3400 663 916 127=19950249660:=
 block_append momentBlock7 momentBlock8 rfl rfl rfl
private theorem n2Kr:blockEstimate 3400 663 1043 63=16043323170:=Kq
private theorem n2KC:blockEstimate 3400 663 1106 64=21232666032:=Kq
private theorem n2KN:blockEstimate 3400 663 1043 127=37275989202:=
 block_append n2Kr n2KC rfl rfl rfl
private theorem n2KV:blockEstimate 3400 663 916 254=57226238862:=
 block_append momentBlock9 n2KN rfl rfl rfl
private theorem n2KW:blockEstimate 3400 663 663 507=65995913347:=
 block_append momentBlock6 n2KV rfl rfl rfl
private theorem n2KX:blockEstimate 3400 663 1170 63=26258503908:=Kq
private theorem n2KY:blockEstimate 3400 663 1233 64=32579280880:=Kq
private theorem n2KZ:blockEstimate 3400 663 1170 127=58837784788:=
 block_append n2KX n2KY rfl rfl rfl
private theorem n2K0:blockEstimate 3400 663 1297 63=38267689047:=Kq
private theorem n2K1:blockEstimate 3400 663 1360 64=45169667712:=Kq
private theorem n2K2:blockEstimate 3400 663 1297 127=83437356759:=
 block_append n2K0 n2K1 rfl rfl rfl
private theorem n2K3:blockEstimate 3400 663 1170 254=142275141547:=
 block_append n2KZ n2K2 rfl rfl rfl
private theorem n2K4:blockEstimate 3400 663 1424 63=50334828096:=Kq
private theorem n2K5:blockEstimate 3400 663 1487 64=56754311040:=Kq
private theorem n2K6:blockEstimate 3400 663 1424 127=107089139136:=
 block_append n2K4 n2K5 rfl rfl rfl
private theorem n2K7:blockEstimate 3400 663 1551 63=61063753044:=Kq
private theorem n2K8:blockEstimate 3400 663 1614 64=66968118400:=Kq
private theorem n2K9:blockEstimate 3400 663 1551 127=128031871444:=
 block_append n2K7 n2K8 rfl rfl rfl
private theorem n2La:blockEstimate 3400 663 1424 254=235121010580:=
 block_append n2K6 n2K9 rfl rfl rfl
private theorem n2Lb:blockEstimate 3400 663 1170 508=377396152127:=
 block_append n2K3 n2La rfl rfl rfl
private theorem n2Lc:blockEstimate 3400 663 663 1015=443392065474:=
 block_append n2KW n2Lb rfl rfl rfl
private theorem n2Ld:blockEstimate 3400 663 1678 63=70443261336:=Kq
private theorem n2Le:blockEstimate 3400 663 1741 64=75811089792:=Kq
private theorem n2Lf:blockEstimate 3400 663 1678 127=146254351128:=
 block_append n2Ld n2Le rfl rfl rfl
private theorem n2Lg:blockEstimate 3400 663 1805 63=78473352972:=Kq
private theorem n2Lh:blockEstimate 3400 663 1868 64=83283225216:=Kq
private theorem n2Li:blockEstimate 3400 663 1805 127=161756578188:=
 block_append n2Lg n2Lh rfl rfl rfl
private theorem n2Lj:blockEstimate 3400 663 1678 254=308010929316:=
 block_append n2Lf n2Li rfl rfl rfl
private theorem n2Lk:blockEstimate 3400 663 1932 63=85154027952:=Kq
private theorem n2Ll:blockEstimate 3400 663 1995 64=89384524672:=Kq
private theorem n2Lm:blockEstimate 3400 663 1932 127=174538552624:=
 block_append n2Lk n2Ll rfl rfl rfl
private theorem n2Ln:blockEstimate 3400 663 2059 63=90485286276:=Kq
private theorem n2Lo:blockEstimate 3400 663 2122 64=94114988160:=Kq
private theorem n2Lp:blockEstimate 3400 663 2059 127=184600274436:=
 block_append n2Ln n2Lo rfl rfl rfl
private theorem n2Lq:blockEstimate 3400 663 1932 254=359138827060:=
 block_append n2Lm n2Lp rfl rfl rfl
private theorem n2Lr:blockEstimate 3400 663 1678 508=667149756376:=
 block_append n2Lj n2Lq rfl rfl rfl
private theorem n2Ls:blockEstimate 3400 663 2186 63=94467127944:=Kq
private theorem n2Lt:blockEstimate 3400 663 2249 64=97474615680:=Kq
private theorem n2Lu:blockEstimate 3400 663 2186 127=191941743624:=
 block_append n2Ls n2Lt rfl rfl rfl
private theorem n2Lv:blockEstimate 3400 663 2313 63=97099552956:=Kq
private theorem n2Lw:blockEstimate 3400 663 2376 64=99463407232:=Kq
private theorem n2Lx:blockEstimate 3400 663 2313 127=196562960188:=
 block_append n2Lv n2Lw rfl rfl rfl
private theorem n2Ly:blockEstimate 3400 663 2186 254=388504703812:=
 block_append n2Lu n2Lx rfl rfl rfl
private theorem n2Lz:blockEstimate 3400 663 2440 63=98382561312:=Kq
private theorem n2LA:blockEstimate 3400 663 2503 64=100081362816:=Kq
private theorem n2LB:blockEstimate 3400 663 2440 127=198463924128:=
 block_append n2Lz n2LA rfl rfl rfl
private theorem n2LC:blockEstimate 3400 663 2567 63=98316153012:=Kq
private theorem n2LD:blockEstimate 3400 663 2630 64=99328482432:=Kq
private theorem n2LE:blockEstimate 3400 663 2567 127=197644635444:=
 block_append n2LC n2LD rfl rfl rfl
private theorem n2LF:blockEstimate 3400 663 2440 254=396108559572:=
 block_append n2LB n2LE rfl rfl rfl
private theorem n2LG:blockEstimate 3400 663 2186 508=784613263384:=
 block_append n2Ly n2LF rfl rfl rfl
private theorem n2LH:blockEstimate 3400 663 1678 1016=1451763019760:=
 block_append n2Lr n2LG rfl rfl rfl
private theorem n2LI:blockEstimate 3400 663 663 2031=1895155085234:=
 block_append n2Lc n2LH rfl rfl rfl
private theorem n2LJ:blockEstimate 3400 663 2694 63=96900328056:=Kq
private theorem n2LK:blockEstimate 3400 663 2757 64=97204766080:=Kq
private theorem n2LL:blockEstimate 3400 663 2694 127=194105094136:=
 block_append n2LJ n2LK rfl rfl rfl
private theorem n2LM:blockEstimate 3400 663 2821 63=94135086444:=Kq
private theorem n2LN:blockEstimate 3400 663 2884 64=93710213760:=Kq
private theorem n2LO:blockEstimate 3400 663 2821 127=187845300204:=
 block_append n2LM n2LN rfl rfl rfl
private theorem n2LP:blockEstimate 3400 663 2694 254=381950394340:=
 block_append n2LL n2LO rfl rfl rfl
private theorem n2LQ:blockEstimate 3400 663 2948 63=90020428176:=Kq
private theorem n2LR:blockEstimate 3400 663 3011 64=88844825472:=Kq
private theorem n2LS:blockEstimate 3400 663 2948 127=178865253648:=
 block_append n2LQ n2LR rfl rfl rfl
private theorem n2LT:blockEstimate 3400 663 3075 63=84556353252:=Kq
private theorem n2LU:blockEstimate 3400 663 3138 64=82608601216:=Kq
private theorem n2LV:blockEstimate 3400 663 3075 127=167164954468:=
 block_append n2LT n2LU rfl rfl rfl
private theorem n2LW:blockEstimate 3400 663 2948 254=346030208116:=
 block_append n2LS n2LV rfl rfl rfl
private theorem n2LX:blockEstimate 3400 663 2694 508=727980602456:=
 block_append n2LP n2LW rfl rfl rfl
private theorem n2LY:blockEstimate 3400 663 3202 63=77742861672:=Kq
private theorem n2LZ:blockEstimate 3400 663 3265 64=75001540992:=Kq
private theorem n2L0:blockEstimate 3400 663 3202 127=152744402664:=
 block_append n2LY n2LZ rfl rfl rfl
private theorem n2L1:blockEstimate 3400 663 3329 63=69579953436:=Kq
private theorem n2L2:blockEstimate 3400 663 3392 64=66055739991:=Kq
private theorem n2L3:blockEstimate 3400 663 3329 127=135635693427:=
 block_append n2L1 n2L2 rfl rfl rfl
private theorem n2L4:blockEstimate 3400 663 3202 254=288380096091:=
 block_append n2L0 n2L3 rfl rfl rfl
private theorem n2L5:blockEstimate 3400 663 3456 63=60349244989:=Kq
private theorem n2L6:blockEstimate 3400 663 3519 64=56533123636:=Kq
private theorem n2L7:blockEstimate 3400 663 3456 127=116882368625:=
 block_append n2L5 n2L6 rfl rfl rfl
private theorem n2L8:blockEstimate 3400 663 3583 63=50959487483:=Kq
private theorem n2L9:blockEstimate 3400 663 3646 64=47046517501:=Kq
private theorem n2Ma:blockEstimate 3400 663 3583 127=98006004984:=
 block_append n2L8 n2L9 rfl rfl rfl
private theorem n2Mb:blockEstimate 3400 663 3456 254=214888373609:=
 block_append n2L7 n2Ma rfl rfl rfl
private theorem n2Mc:blockEstimate 3400 663 3202 508=503268469700:=
 block_append n2L4 n2Mb rfl rfl rfl
private theorem n2Md:blockEstimate 3400 663 2694 1016=1231249072156:=
 block_append n2LX n2Mc rfl rfl rfl
private theorem n2Me:blockEstimate 3400 663 3710 63=41737073874:=Kq
private theorem n2Mf:blockEstimate 3400 663 3773 64=37859121173:=Kq
private theorem n2Mg:blockEstimate 3400 663 3710 127=79596195047:=
 block_append n2Me n2Mf rfl rfl rfl
private theorem n2Mh:blockEstimate 3400 663 3837 63=32931770162:=Kq
private theorem n2Mi:blockEstimate 3400 663 3900 64=29215260012:=Kq
private theorem n2Mj:blockEstimate 3400 663 3837 127=62147030174:=
 block_append n2Mh n2Mi rfl rfl rfl
private theorem n2Ks:blockEstimate 3400 663 3710 254=141743225221:=
 block_append n2Mg n2Mj rfl rfl rfl
private theorem n2Kt:blockEstimate 3400 663 3964 63=24774825508:=Kq
private theorem n2Ku:blockEstimate 3400 663 4027 64=21335292954:=Kq
private theorem n2Kv:blockEstimate 3400 663 3964 127=46110118462:=
 block_append n2Kt n2Ku rfl rfl rfl
private theorem n2Kw:blockEstimate 3400 663 4091 63=17440494585:=Kq
private theorem n2Kx:blockEstimate 3400 663 4154 64=14382942960:=Kq
private theorem n2Ky:blockEstimate 3400 663 4091 127=31823437545:=
 block_append n2Kw n2Kx rfl rfl rfl
private theorem n2Kz:blockEstimate 3400 663 3964 254=77933556007:=
 block_append n2Kv n2Ky rfl rfl rfl
private theorem n2KA:blockEstimate 3400 663 3710 508=219676781228:=
 block_append n2Ks n2Kz rfl rfl rfl
private theorem n2KB:blockEstimate 3400 663 4218 63=11178196749:=Kq
private theorem n2KD:blockEstimate 3400 663 4281 64=8652404376:=Kq
private theorem n2KE:blockEstimate 3400 663 4218 127=19830601125:=
 block_append n2KB n2KD rfl rfl rfl
private theorem n2KF:blockEstimate 3400 663 4345 63=6188663000:=Kq
private theorem n2KG:blockEstimate 3400 663 4408 64=4276282456:=Kq
private theorem n2KH:blockEstimate 3400 663 4345 127=10464945456:=
 block_append n2KF n2KG rfl rfl rfl
private theorem n2KI:blockEstimate 3400 663 4218 254=30295546581:=
 block_append n2KE n2KH rfl rfl rfl
private theorem n2KJ:blockEstimate 3400 663 4472 63=2592872944:=Kq
private theorem n2KK:blockEstimate 3400 663 4535 64=1377480144:=Kq
private theorem n2KL:blockEstimate 3400 663 4472 127=3970353088:=
 block_append n2KJ n2KK rfl rfl rfl
private theorem n2KM:blockEstimate 3400 663 4599 63=511812288:=Kq
private theorem n2KO:blockEstimate 3400 663 4662 64=78900448:=Kq
private theorem n2KP:blockEstimate 3400 663 4599 127=590712736:=
 block_append n2KM n2KO rfl rfl rfl
private theorem n2KQ:blockEstimate 3400 663 4472 254=4561065824:=
 block_append n2KL n2KP rfl rfl rfl
private theorem n2KR:blockEstimate 3400 663 4218 508=34856612405:=
 block_append n2KI n2KQ rfl rfl rfl
private theorem n2KS:blockEstimate 3400 663 3710 1016=254533393633:=
 block_append n2KA n2KR rfl rfl rfl
private theorem n2KT:blockEstimate 3400 663 2694 2032=1485782465789:=
 block_append n2Md n2KS rfl rfl rfl
private theorem n2KU:blockEstimate 3400 663 663 4063=3380937551023:=
 block_append n2LI n2KT rfl rfl rfl
private theorem momentChecked:momentEstimate 3400 663=3380937551023:=n2KU
theorem bank_checked:P3_7_1.BankOK terminalBank:=
 P3_7_1.checked terminalBank rfl rfl rfl rfl rfl
  Dp Dp Kq Dp momentChecked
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
  5527 1 (witness 1):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 664 41 41106555316678837863385094400 41106814134868983939848467200 41058119369827988920254646080 41058122047540266430617592320
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt2:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 2 (witness 2):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 664 41 41106555316678837863385094400 41106814134868983939848467200 41058119369827988920254646080 41058122047540266430617592320
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt3:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 3 (witness 3):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 664 41 41106555316678837863385094400 41106814134868983939848467200 41058119369827988920254646080 41058122047540266430617592320
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt4:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 4 (witness 4):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 664 41 40984590231772586268362906400 40984848282036977115210223200 40936341908109809169907894080 40936344585822086680270840320
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt5:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 5 (witness 5):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 664 41 40869375868962592608674927520 40869633193805633220982049760 40821304783614196162653898560 40821307461326473673016844800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt6:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 6 (witness 6):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 664 41 40510137600117193934981325600 40510392663097184785721992800 40462619143657056716688770880 40462621821369334227051717120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt7:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 7 (witness 7):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 665 41 40433170485063155303494782720 40433424988357156329571190400 40386188917634652554093709120 40386191595346930064456655360
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt8:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 8 (witness 8):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 665 41 40053443734295705331251331840 40053695772990712473864357120 40007457297862648184807933760 40007459975574925695170880000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem receipt9:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 9 (witness 9):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 665 41 39639263645639952975503581920 39639513027871948255998485760 39594185633953465539129034560 39594188311665743049491980800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cq:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 10 (witness 10):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 666 41 39279663684480559524125810400 39279910705753464493838017920 39235678465001583836095629120 39235681142713861346458575360
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cr:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 11 (witness 11):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 666 41 38695153575378841849844236800 38695396846366509574258598400 38652457918675787413058537280 38652460596388064923421483520
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cs:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 12 (witness 12):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 667 42 38148120416076616818238216320 38148360163498429001799033600 38106708091322089956286973760 38106710769034367466649920000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4ct:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 13 (witness 13):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 667 42 37532692927665813319284165120 37532928720822699212169984000 37492669462325817577100592960 37492672140038095087463539200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cu:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 14 (witness 14):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 668 42 36829040276255698531550632320 36829271572042666580333856000 36790472342363497092823959360 36790475020075774603186905600
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cv:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 15 (witness 15):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 668 42 36012491024911601111106704640 36012717109281655040936808960 35975570150727462139683981120 35975572828439739650046927360
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cw:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 16 (witness 16):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 668 42 34854504744204962733863822400 34854723503529096696914246400 34819554770085167686349801280 34819557447797445196712747520
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cx:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 17 (witness 17):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 669 42 33648438264537260226905352000 33648649395545056785704634240 33615536132992265240814077760 33615538810704542751177024000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cy:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 18 (witness 18):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 669 42 32444236358122818303212587200 32444439880239418688251336800 32413336375595363146789865280 32413339053307640657152811520
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cz:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 19 (witness 19):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 669 42 30687597083130551770277880000 30687789564378534483031802400 30659291094501848164725737280 30659293772214125675088683520
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cA:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 20 (witness 20):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 669 42 29139390934831487547300352320 29139573682867390560834554880 29113384462333479112620951360 29113387140045756622983897600
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cB:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 21 (witness 21):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 670 42 28052259732861591651860253600 28052435623754901359316104640 28027993758249565288872855360 28027996435961842799235801600
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cC:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 22 (witness 22):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 670 42 26120615149370829099542261760 26120778929962514265444157440 26099031695421160045781501760 26099034373133437556144448000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cD:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 23 (witness 23):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 670 42 24864268339514029989585362400 24864424221357286790504724000 24844553037403457249830029120 24844555715115734760192975360
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cE:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 24 (witness 24):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 670 42 23391479756486376199947905280 23391626398580553697318049280 23373844319928132984427824960 23373846997640410494790771200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cF:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 25 (witness 25):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 670 42 21755237989903399063298484000 21755374379713636364454963840 21739841387053985514863511360 21739844064766263025226457600
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cG:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 26 (witness 26):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 670 42 20214543278541025599628176000 20214670015901689266974760000 20201248323974469154055964480 20201251001686746664418910720
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cH:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 27 (witness 27):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 670 42 18788923765964128488173078400 18789041571978097061542353600 18777572619878066685762127680 18777575297590344196125073920
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cI:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 28 (witness 28):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 672 42 23863136765586318981217071360 23863286072797694789714300160 23846470342784359755050698560 23846473020496637265413644800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cJ:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 29 (witness 29):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 673 42 22724183940178634832467894400 22724326113280777781728509600 22709063113253655437872514880 22709065790965932948235461120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cK:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 30 (witness 30):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 673 42 21643655554598759994293251200 21643790959259324013256812000 21630002634646085586777065280 21630005312358363097140011520
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cL:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 31 (witness 31):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 673 42 20627849908131789008424228480 20627978950856007538175201760 20615570953894020975136130880 20615573631606298485499077120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cM:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 32 (witness 32):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 674 42 22563770818865769089860111200 22563911787596537096138241600 22549977112787354579340674880 22549979790499632089703621120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cN:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 33 (witness 33):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 675 42 21717994843550945865501878400 21718130512912002897227665920 21705357909005594548819248960 21705360586717872059182195200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cO:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 34 (witness 34):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 675 42 21329934785401251502890712800 21330067987095188595344496000 21318029701731307198634575680 21318032379443584708997521920
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cP:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 35 (witness 35):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 675 42 20565194578106570856744353280 20565322989766817156936570880 20554326545012889850187138880 20554329222725167360550085120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cQ:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 36 (witness 36):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 677 42 22728094811391696483031148160 22728236492726543958727504320 22715836690360246144023447360 22715839368072523654386393600
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cR:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 37 (witness 37):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 678 43 22393078797868452961985986560 22393218338775548129545712640 22381507970893221000864909120 22381510648605498511227855360
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cS:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 38 (witness 38):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 678 43 22096199650881464875611178560 22096337291012481439488873120 22085260012514800617077655360 22085262690227078127440601600
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cT:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 39 (witness 39):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 679 43 21789142690536693110990131200 21789278366676509812717429920 21778844923364646992899786560 21778847601076924503262732800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cU:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 40 (witness 40):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 680 43 21795660091999976643037368000 21795795732882379444663671360 21785775064970971813639145280 21785777742683249324002091520
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cV:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 41 (witness 41):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 681 43 22081347617919900215885677440 22081484932987112855852227200 22071713684441557589423081280 22071716362153835099786027520
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cW:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 42 (witness 42):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 681 43 20799927859991250424121712000 20800057248329558302662768000 20791478954320423615958402880 20791481632032701126321349120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cX:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 43 (witness 43):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 684 43 23122077864374383169374941120 23122221377504685901037792640 23112807751666759052088624960 23112810429379036562451571200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cY:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 44 (witness 44):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 693 44 29452403225891209279385880000 29452585003118952705714600000 29442214123495830519883548480 29442216801208108030246494720
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4cZ:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 45 (witness 45):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 700 44 32939682213024117396488384640 32939884736784687465583107840 32930802455745151097815222080 32930805133457428608178168320
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4c0:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 46 (witness 46):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 705 45 35070472711165785881753590560 35070687729147658222993086720 35063376010177083921884301120 35063378687889361432247247360
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4c1:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 47 (witness 47):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 710 45 36467020158316327639767386880 36467243258164808083854243840 36461658875120755902955702080 36461661552833033413318648320
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4c2:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 48 (witness 48):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 715 46 37424999773947032564684336640 37425228350065597827462504960 37421177575917964056227530560 37421180253630241566590476800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4c3:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 49 (witness 49):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 719 46 38119396593261375254279226240 38119629102256653003529659360 38116867254658343806091446080 38116869932370621316454392320
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4c4:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 50 (witness 50):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 723 47 38634780528192522736402306560 38635015938542038113190899840 38633284172001636274722096960 38633286849713913785085043200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4c5:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 51 (witness 51):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 711 45 33686808292172794596457622400 33687014424221365732078934400 33682712146663805733434345280 33682714824376083243797291520
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4c6:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 52 (witness 52):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 714 46 34063028561314070255397081600 34063236814696796198871763200 34059680104649311108697474880 34059682782361588619060421120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4c7:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 53 (witness 53):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 717 46 34367050539742923260140734720 34367260500006955912529233920 34364334392811116382348429120 34364337070523393892711375360
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4c8:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 54 (witness 54):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 720 46 34618781784461225115525465600 34618993157611984309628256000 34616581386266932044126799680 34616584063979209554489745920
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4c9:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 55 (witness 55):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 722 46 34829565240861591774823094400 34829777802247309072488751200 34827762298612500270124418880 34827764976324777780487365120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4da:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 56 (witness 56):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 724 47 35007697629335327152916753280 35007911202603519597188391840 35006186062406609110986442560 35006188740118886621349388800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4db:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 57 (witness 57):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 723 47 35156678497018791461817045120 35156892925023960787486799040 35155363114065929124343498560 35155365791778206634706444800
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4dc:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 58 (witness 58):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 722 46 35286810611825593937639207520 35287025796566680077121229280 35285610489622138027509860160 35285613167334415537872806400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4dd:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 59 (witness 59):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 721 46 36395504694268475487515395200 36395726494899478344736937760 36394550497925806923408525120 36394553175638084433771471360
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4de:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 60 (witness 60):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 720 46 37801099535316619960175892480 37801329747248625445441405440 37800335896123420232460060480 37800338573835697742823006720
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4df:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 61 (witness 61):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 719 46 38846711023126539714302474880 38846947514113342903984496640 38845967800232470123487741760 38845970477944747633850688000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4dg:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 62 (witness 62):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 718 46 38901932397384131253122904960 38902169259010615416975436320 38900964054192076966699517760 38900966731904354477062464000
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4dh:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 63 (witness 63):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 717 46 39800068146418841578368967680 39800310431131747743152947200 39798955773586570394994788160 39798958451298847905357734400
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4di:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 64 (witness 64):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 717 46 39838322794246158415611450240 39838565364689718055489122720 39836897247031044109030704960 39836899924743321619393651200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4dj:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 65 (witness 65):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 716 46 42583023178422575271675600960 42583282143768461584012308480 42582143997969961557648525120 42582146675682239068011471360
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4dk:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 66 (witness 66):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 715 46 42586748817584752191355637760 42587007892366216444909516800 42585389089163518266270861120 42585391766875795776633807360
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4dl:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 67 (witness 67):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 714 46 42589955906763000857899464960 42590215088178436921487656320 42588113538182776791029040960 42588116215895054301391987200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4dm:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 68 (witness 68):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 714 46 42592601069188446581625124800 42592860354639317864011034400 42590274301278554792365442880 42590276978990832302728389120
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4dn:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 69 (witness 69):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 713 46 42594993205350662411384649120 42595252594190095828381800480 42592179194137219845641520960 42592181871849497356004467200
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4do:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 70 (witness 70):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 712 46 42597032814316965021863011200 42597292303170010418796564480 42593734960933702637675661120 42593737638645980148038607360
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4dp:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 71 (witness 71):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 711 45 42598853734171539314270154240 42599113322309621405865028800 42595070395589154077799401280 42595073073301431588162347520
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4dq:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 72 (witness 72):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 711 45 42600436881407828103964250880 42600696567536580049859869440 42596169806513088037988124480 42596172484225365548351070720
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4dr:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 73 (witness 73):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 710 45 42601864246887451842858204000 42602124029198935053864852000 42597115877529849022300342080 42597118555242126532663288320
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
private theorem n4ds:BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
  5527 74 (witness 74):=by
 apply checks_of_runs_fast _ _ _ _ _ _ 709 45 42604691691269799457258600800 42604950861585615300287175360 42603270893761346379408525120 42603273571473623889771471360
 · decide+kernel
 · decide
 · decide
 · decide+kernel
 · decide+kernel
 · decide+kernel
 all_goals decide+kernel
theorem checked(i:Fin 75)(pos:0< i.val):
  BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment 5527 i.val (witness i.val):=by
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
 · exact n4cq
 · exact n4cr
 · exact n4cs
 · exact n4ct
 · exact n4cu
 · exact n4cv
 · exact n4cw
 · exact n4cx
 · exact n4cy
 · exact n4cz
 · exact n4cA
 · exact n4cB
 · exact n4cC
 · exact n4cD
 · exact n4cE
 · exact n4cF
 · exact n4cG
 · exact n4cH
 · exact n4cI
 · exact n4cJ
 · exact n4cK
 · exact n4cL
 · exact n4cM
 · exact n4cN
 · exact n4cO
 · exact n4cP
 · exact n4cQ
 · exact n4cR
 · exact n4cS
 · exact n4cT
 · exact n4cU
 · exact n4cV
 · exact n4cW
 · exact n4cX
 · exact n4cY
 · exact n4cZ
 · exact n4c0
 · exact n4c1
 · exact n4c2
 · exact n4c3
 · exact n4c4
 · exact n4c5
 · exact n4c6
 · exact n4c7
 · exact n4c8
 · exact n4c9
 · exact n4da
 · exact n4db
 · exact n4dc
 · exact n4dd
 · exact n4de
 · exact n4df
 · exact n4dg
 · exact n4dh
 · exact n4di
 · exact n4dj
 · exact n4dk
 · exact n4dl
 · exact n4dm
 · exact n4dn
 · exact n4do
 · exact n4dp
 · exact n4dq
 · exact n4dr
 · exact n4ds
theorem positive{h:ℕ}(lo:5527≤h)(hi:h≤11330)(i:Fin 75)(pos:0< i.val):
  KoalaRect.rectDebit h terminalBank.nodeRows terminalBank.poleMoment (witness i.val).U <
   KoalaRect.rectGain 178305 h terminalBank.shape i.val (witness i.val).U (witness i.val).order:=
 strict_of_checks lo (by omega) Dp Dp pos (checked i pos)
end Lower6960.FarSummitTerminal
end Z7000FarTerm1
end
end
/- Use a regular label and the complement of its marks. For the simple
differential equation one clean evaluation together with the constant
coordinate determines the whole kernel, so two samples suffice. -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Koala7113.Pivot
open Module Polynomial Finset
open scoped Classical

variable{K V E:Type} [Field K][AddCommGroup V][Module K V][AddCommGroup E][Module K E]
 {d:ℕ}{op:K→V →ₗ[K] E}

def Degree(d:ℕ)(op:K→V →ₗ[K] E):Prop:=
 ∀(v:V) (l:E →ₗ[K] K), ∃p:K[X],p.natDegree≤d∧ ∀z,p.eval z=l (op z v)

theorem minor[FiniteDimensional K V](hd:Degree d op)(U:Submodule K V)(y:K)
  (hy:Disjoint U (op y).ker):
  ∃P:K[X],P≠0∧P.natDegree≤finrank K V*d ∧
   ∀z,P.eval z≠0→Disjoint U (op z).ker:=by
 have hi:((op y).comp U.subtype).ker= ⊥ := by
  rw[Submodule.eq_bot_iff]
  intro v hv
  exact Subtype.ext (Submodule.disjoint_def.mp hy _ v.property hv)
 obtain⟨g,hg⟩:=LinearMap.exists_leftInverse_of_injective _ hi
 let f (z:K):=g.comp ((op z).comp U.subtype)
 let b:=Module.finBasis K U
 let l (i:Fin (finrank K U)):=
  (Finsupp.lapply i).comp (b.repr.toLinearMap.comp g)
 choose p hp he using fun i j=>hd (U.subtype (b j)) (l i)
 let M:=Matrix.of p
 have val (z:K):M.det.eval z=LinearMap.det (f z):=by
  change evalRingHom z M.det=_
  rw[RingHom.map_det, ←LinearMap.det_toMatrix b]
  congr 1
  ext i j
  rw[LinearMap.toMatrix_apply]
  exact he i j z
 refine⟨M.det,?_,?_,?_⟩
 · intro h
   have hz:=val y
   rw[h,eval_zero,show f y=LinearMap.id from hg,LinearMap.det_id] at hz
   exact zero_ne_one hz
 · rw[Matrix.det_apply]
   apply natDegree_sum_le_of_forall_le
   intro σ _
   refine(natDegree_smul_le ..).trans ((natDegree_prod_le ..).trans ?_)
   refine(Finset.sum_le_sum (s:=univ) (fun i _=>hp (σ i) i)).trans ?_
   simpa using Nat.mul_le_mul_right d (Submodule.finrank_le U)
 · intro z h
   rw[val] at h
   have hk:=(LinearMap.isUnit_iff_ker_eq_bot _).mp
    ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
   apply Submodule.disjoint_def.mpr
   intro v hv heq
   have vv:(⟨v,hv⟩:U)∈(f z).ker:=by
    change g (op z v)=0
    rw[LinearMap.mem_ker.mp heq,map_zero]
   rw[hk,Submodule.mem_bot] at vv
   exact congrArg Subtype.val vv

theorem regular[FiniteDimensional K V](hd:Degree d op)(W:Submodule K V)
  (y:K){s:Finset K}(hs:finrank K V*d<s.card):
  ∃z∈s,finrank K ↥(W⊓(op z).ker)≤finrank K ↥(W⊓(op y).ker):=by
 let H:=W⊓(op y).ker
 obtain⟨D,hD⟩:=H.exists_isCompl
 let U:=D⊓W
 have hsup:H⊔U=W:=by
  rw[show U=D⊓W from rfl,←sup_inf_assoc_of_le D (show H≤W from inf_le_left),
   hD.sup_eq_top,top_inf_eq]
 have hdis:Disjoint U (op y).ker:=by
  apply Submodule.disjoint_def.mpr
  exact fun v hv ho=>Submodule.disjoint_def.mp hD.disjoint v ⟨hv.2,ho⟩ hv.1
 obtain⟨P,hn,hp,h⟩:=minor hd U y hdis
 obtain⟨z,hz,hnz⟩:=Finset.exists_mem_notMem_of_card_lt_card
  (((Multiset.toFinset_card_le _).trans (card_roots' P)).trans_lt (hp.trans_lt hs))
 rw[Multiset.mem_toFinset,mem_roots hn] at hnz
 have h0:Disjoint (W⊓(op z).ker) U:=(h z hnz).symm.mono_left inf_le_right
 have h1:Disjoint H U:=hD.disjoint.mono_right inf_le_left
 have eq:=H.finrank_sup_add_finrank_inf_eq U
 have eq':=(W⊓(op z).ker).finrank_sup_add_finrank_inf_eq U
 rw[hsup,h1.eq_bot,finrank_bot] at eq
 rw[h0.eq_bot,finrank_bot] at eq'
 have hm:=Submodule.finrank_mono
  (show(W⊓(op z).ker)⊔U≤W from sup_le inf_le_left inf_le_right)
 exact⟨z,hz,show finrank K ↥(W⊓(op z).ker)≤finrank K H by omega⟩

def limit(a b D:ℕ):ℕ→ℕ
 | 0=>D
 | n+1=>max D (1+(b*limit a b D n)/a)

theorem sample[FiniteDimensional K V]{I:Type}(hd:Degree d op)
  {Γ:Finset K}{a b D:ℕ}(ha:0<a)(hD:finrank K V*d≤D)
  (v:K→V)(miss:K→Finset I)(H:I→ Submodule K V)
  (nonzero:∀z∈Γ,v z≠0)
  (solve:∀z∈Γ,op z (v z)=0)
  (small:∀z∈Γ,(miss z).card≤b)
  (avoid:∀z∈Γ, ∀i∈miss z,v z∉H i)
  (overlap:∀z∈Γ, ∀x∈Γ,x≠z→a≤((miss z).filter fun i=>v x∈H i).card)
  (n:ℕ)(W:Submodule K V)(y:K)
  (hy:finrank K ↥(W⊓(op y).ker)≤n)(s:Finset K)(hs:s⊆Γ)
  (ok:∀z∈s,v z∈W):
  s.card≤limit a b D n:=by
 induction n generalizing W s y with
 | zero=>
  by_contra! ht
  obtain⟨z,hz,he⟩:=regular hd W y (s:=s) (hD.trans_lt ht)
  have eq:=Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (he.trans hy))
  have hm:v z∈W⊓(op z).ker:=⟨ok z hz,solve z (hs hz)⟩
  rw[eq,Submodule.mem_bot] at hm
  exact nonzero z (hs hz) hm
 | succ n ih=>
  rw[limit]
  by_cases ht:s.card≤D
  · exact ht.trans (le_max_left ..)
  obtain⟨z,hz,he⟩:=regular hd W y (s:=s) (hD.trans_lt (not_le.mp ht))
  have count (i:I) (hi:i∈miss z):
    ((s.erase z).filter fun x=>v x∈H i).card≤limit a b D n:=by
   have hl:(W⊓H i)⊓(op z).ker<W⊓(op z).ker:=by
    refine lt_of_le_not_ge (inf_le_inf_right _ inf_le_left) ?_
    intro sub
    exact avoid z (hs hz) i hi
     (sub (show v z∈W⊓(op z).ker from ⟨ok z hz,solve z (hs hz)⟩)).1.2
   have hu:=Submodule.finrank_lt_finrank_of_lt hl
   apply ih (W⊓H i) z (by omega)
   · exact(filter_subset _ _).trans ((erase_subset ..).trans hs)
   intro x hx
   have m:=mem_filter.mp hx
   exact⟨ok x (mem_of_mem_erase m.1),m.2⟩
  have total:(s.erase z).card*a≤b*limit a b D n:=by
   calc
    _= ∑_x∈s.erase z,a:=by simp
    _≤ ∑x∈s.erase z, ∑i∈miss z,if v x∈H i then 1 else 0:=by
     apply Finset.sum_le_sum
     intro x hx
     rw[Finset.sum_boole,Nat.cast_id]
     exact overlap z (hs hz) x (hs (mem_of_mem_erase hx)) (mem_erase.mp hx).1
    _= ∑i∈miss z,((s.erase z).filter fun x=>v x∈H i).card:=by
     rw[Finset.sum_comm]
     simp only[Finset.sum_boole,Nat.cast_id]
    _≤ ∑_i∈miss z,limit a b D n:=sum_le_sum count
    _≤_:=by simpa using Nat.mul_le_mul_right (limit a b D n) (small z (hs hz))
  have bound:=(Nat.le_div_iff_mul_le ha).mpr total
  rw[card_erase_of_mem hz] at bound
  exact le_max_of_le_right (by omega)

end Koala7113.Pivot
end

noncomputable section
namespace Lower6960.ShortOde
open Module Polynomial Finset Koala7113.Pivot
open scoped Classical
variable{F E I Γ:Type} [Field F][Field E][Algebra F E]
 (j:F[X] →ₐ[F] E)(A B C₀:E[X])(z₀:F)
 (node word:I→F)(d:ℕ)

def pivotCap(n a d D:ℕ):=limit (a-d) (n-a) ((d+2)*D) 2

theorem pivot_count[Fintype I](hj:Function.Injective j)(nodes:Function.Injective node)
  {p:ℕ} [CharP F p](small:d<p)(slope:A.eval (algebraMap F E z₀)≠0)
  {a D:ℕ}(da:d<a)(an:a≤Fintype.card I)
  (hA:A.natDegree≤D)(hB:B.natDegree≤D)(hC:C₀.natDegree≤D)
  (T:Finset Γ)(label:Γ→F)(linj:Function.Injective label)
  (P:Γ→F[X])(pinj:Set.InjOn P T)(s:Γ→Finset I)
  (size:∀γ∈T,a≤(s γ).card)(val:∀γ∈T, ∀k∈s γ,(P γ).eval (node k)=word k)
  (deg:∀γ∈T,(P γ).natDegree≤d)
  (ode:∀γ∈T,equation j A B C₀ (label γ) (P γ) 1=0):
  T.card≤pivotCap (Fintype.card I) a d D:=by
 classical
 rcases T.eq_empty_or_nonempty with rfl|hT
 · simp
 letI:Nonempty Γ:=⟨hT.choose⟩
 let V:= ↥(degreeLT F (d+1))×F
 let op (z:F):V →ₗ[F] E:=
  (LinearMap.fst F E (F×F)).comp (system j A B C₀ d 0 0 0 0 z)
 have hd:Degree D op:=by
  intro v l
  let g:F[X]:=v.1
  let Q:=C (j g.derivative)*A+C (j g)*B+C (algebraMap F E v.2)*C₀
  have bound:Q.natDegree≤D:=natDegree_add_le_of_degree_le
   (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hA)
    ((natDegree_C_mul_le _ _).trans hB)) ((natDegree_C_mul_le _ _).trans hC)
  obtain⟨R,hR,he⟩:=polynomial_entry l Q D bound
  refine⟨R,hR,fun z=> ?_⟩
  rw[he]
  congr 1
  change Q.eval _=equation j A B C₀ z g v.2
  simp only[Q,equation,eval_add,eval_mul,eval_C]
  ring
 have hr:finrank F V=d+2:=by
  unfold V
  rw[finrank_prod,(degreeLTEquiv F (d+1)).finrank_eq,finrank_self,finrank_pi,Fintype.card_fin]
 have hexc:∃i,clean j A B C₀ z₀ node d i:=by
  by_contra! hn
  have h:=bad_count j A B C₀ z₀ node d hj nodes small slope univ (fun i _=>hn i)
  rw[card_univ] at h
  omega
 obtain⟨i,hi⟩:=hexc
 let test (i:I):V →ₗ[F] F:=
  (LinearMap.fst F F F).comp ((LinearMap.snd F E (F×F)).comp
   (system j A B C₀ d (node i) (word i) 0 0 z₀))
 have hk:finrank F ↥(op z₀).ker≤2:=by
  let tag:V →ₗ[F] F:=LinearMap.snd _ _ _
  let c: ↥(op z₀).ker →ₗ[F] F×F:=((test i).prod tag).comp (op z₀).ker.subtype
  have h:c.ker= ⊥ := by
   apply LinearMap.ker_eq_bot'.mpr
   rintro ⟨⟨g,x⟩,ho⟩ hh
   change ((g:F[X]).eval (node i)-x*word i,x)=(0,0) at hh
   obtain⟨hv,rfl⟩:=Prod.mk.inj hh
   rw[zero_mul,sub_zero] at hv
   have hg:(g:F[X]).natDegree≤d:=by
    by_cases h:(g:F[X])=0
    · simp[h]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp g.property))
   exact Subtype.ext (Prod.ext (Subtype.ext (hi g hg ho hv)) rfl)
  have eq:=LinearMap.finrank_range_add_finrank_ker (K:=F) (V:= ↥(op z₀).ker) (V₂:=F×F) c
  rw[h,finrank_bot,add_zero] at eq
  have le:=c.range.finrank_le
  rw[eq] at le
  simpa only[finrank_prod,finrank_self] using le
 let S:=T.image label
 let f:=Function.invFun label
 have hf (z:F) (hz:z∈S):f z∈T∧label (f z)=z:=by
  obtain⟨γ,hγ,rfl⟩:=mem_image.mp hz
  rw[show f (label γ)=γ from Function.leftInverse_invFun linj γ]
  exact⟨hγ,rfl⟩
 let g (z:F) (hz:z∈S): ↥(degreeLT F (d+1)):=
  ⟨P (f z),mem_degreeLT.mpr (degree_le_natDegree.trans_lt
   (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (deg _ (hf z hz).1))))⟩
 let v (z:F):V:=if hz:z∈S then (g z hz,1) else 0
 have vv (z:F) (hz:z∈S):v z=(g z hz,1):=dif_pos hz
 let hit (z:F):=univ.filter fun i=>(P (f z)).eval (node i)=word i
 have mass (z:F) (hz:z∈S):a≤(hit z).card:=
  (size _ (hf z hz).1).trans (card_le_card (fun i hi=>
   mem_filter.mpr ⟨mem_univ _,val _ (hf z hz).1 i hi⟩))
 have good (z:F) (hz:z∈S) (i:I):v z∈(test i).ker↔i∈hit z:=by
  rw[vv z hz]
  change (P (f z)).eval (node i)-1*word i=0↔_
  simp[hit,sub_eq_zero]
 rw[←card_image_of_injective T linj]
 refine sample (Γ:=S) hd (Nat.sub_pos_of_lt da) (by rw[hr]) v
  (fun z=>(hit z)ᶜ) (fun i=>(test i).ker) ?_ ?_ ?_ ?_ ?_ 2 ⊤ z₀
  (by rw[top_inf_eq];exact hk) S (Subset.refl _) (fun z _=>Submodule.mem_top)
 · intro z hz h
   rw[vv z hz] at h
   exact one_ne_zero (congrArg Prod.snd h)
 · intro z hz
   rw[vv z hz]
   have h:=ode _ (hf z hz).1
   rw[(hf z hz).2] at h
   exact h
 · intro z hz
   rw[card_compl]
   exact Nat.sub_le_sub_left (mass z hz) _
 · exact fun z hz i hi h=>mem_compl.mp hi ((good z hz i).mp h)
 · intro z hz x hx hne
   have ne:P (f x)≠P (f z):=by
    intro e
    apply hne
    rw[←(hf x hx).2, ←(hf z hz).2,pinj (hf x hx).1 (hf z hz).1 e]
   have hi:(hit x ∩ hit z).card≤d:=by
    refine(root_count _ nodes.injOn (sub_ne_zero.mpr ne) ?_).trans
     ((natDegree_sub_le ..).trans (max_le (deg _ (hf x hx).1) (deg _ (hf z hz).1)))
    intro i h
    obtain⟨ha,hb⟩:=mem_inter.mp h
    rw[eval_sub,(mem_filter.mp ha).2,(mem_filter.mp hb).2,sub_self]
   have eq:((hit z)ᶜ.filter fun i=>v x∈(test i).ker)=hit x \ hit z:=by
    ext i
    simp only[mem_filter,mem_compl,good x hx,mem_sdiff,and_comm]
   rw[eq]
   have hmass:=mass x hx
   have hc:=card_sdiff_add_card_inter (hit x) (hit z)
   omega
end Lower6960.ShortOde
end

noncomputable section
namespace Lower6960.ShortOde
open Polynomial Finset K1 K1_14 K1_14_2_2_2_1
private theorem pivot_slope_form{G:Jet}(jg:jetDegree G≤1):
  G.coeff 1=C ((G.coeff 1).coeff 0):=by
 apply eq_C_of_natDegree_eq_zero
 apply Nat.eq_zero_of_le_zero
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro r hr
 by_contra nz
 have h:=(jetDegree_le _ _).mp jg 1 r nz
 omega
def pivotJetCap(a d u:ℕ):=max (u+p*u) (pivotCap 262144 a d (u+p*u))
theorem pivot_jet_count{a d u:ℕ}(da:d<a)(an:a≤262144)(up:u<p)
  {w:I→K}{s:K→K[X]}{T:Finset K}
  (fam:RetainedShortening.Word a d w s T)(label:K→K)(inj:Function.Injective label)
  {G:Jet}(jg:jetDegree G≤1)(ng:G.natDegree=1)(sg:seedDegree G≤u)
  (zero:∀γ∈T,jetAt G (label γ) (s γ)=0):
  T.card≤pivotJetCap a d u:=by
 classical
 let view (r i:ℕ):=frobeniusGraph p ((G.coeff r).coeff i)
 have width (r i:ℕ):(view r i).natDegree≤u+p*u:=
  frobeniusGraph_degree p u u _ ((MvPolynomial.degreeOf_le_totalDegree _ 0).trans
   ((seedDegree_le _ _).mp sg r i)) ((MvPolynomial.degreeOf_le_totalDegree _ 1).trans
    ((seedDegree_le _ _).mp sg r i))
 have size:Fintype.card I=262144:=Fintype.card_fin _
 by_cases exists_ref:∃z:K,(view 1 0).eval (algebraMap K FX z)≠0
 · obtain⟨z,hz⟩:=exists_ref
   choose! S sz hit using fam.hits
   have small:d<p:=da.trans_le an |>.trans Dp
   have main:=pivot_count embed (view 1 0) (view 0 1) (view 0 0) z node w d
    embed_injective ProximityPrize.Benchmark.IRSProfile.domain.injective small hz da
    (by rw[size];exact an) (width 1 0) (width 0 1) (width 0 0)
    T label inj s fam.distinct S sz hit fam.degree
    (fun γ h=>jet_equation jg ng (zero γ h))
   rw[size] at main
   exact main.trans (le_max_right _ _)
 · push Not at exists_ref
   have nz:(G.coeff 1).coeff 0≠0:=by
    intro h
    have eq:G.coeff 1=0:=(pivot_slope_form jg).trans (by rw[h,map_zero])
    have lead:G.leadingCoeff=0:=by rw[leadingCoeff,ng,eq]
    simp[leadingCoeff_eq_zero.mp lead] at ng
   have good:view 1 0≠0:=frobeniusGraph_ne_zero p Dp _ nz
    ((MvPolynomial.degreeOf_le_totalDegree _ 0).trans_lt (((seedDegree_le _ _).mp sg 1 0).trans_lt up))
   have distinct:Function.Injective (fun γ=>algebraMap K FX (label γ)):=
    (algebraMap K FX).injective.comp inj
   exact(root_count T distinct.injOn good (fun _ _=>exists_ref _)).trans
    ((width 1 0).trans (le_max_left _ _))

theorem pivot_price:pivotJetCap 178305 142401 19≤41000000000000000:=Kq
end Lower6960.ShortOde
end
end
/- Adapted from eylonyogev’s 71.00 proof for the 178305 agreement threshold. -/
set_option linter.unusedSectionVars false
/- RangeRescue71 -/
section
/- Adapted from the earlier KoalaBear short-range proof. Use all of E for both pole blocks. -/
section Z6969Source2533
set_option autoImplicit true
namespace Research7000.FarSummitRetained
open Polynomial Finset
open K1 (I K p)
open K1_14 (Equation FX Seeds L atMark atX graphEval liftPoly seedEmbedding)
open KoalaRect (axisDegree axisDegree_le_iff)
open Lower6960
open FarSummitTerminal (witness)
open RetainedCompression (MarkedFiber integral_project specialize incl)
open CurvatureSquares (zView Ordinate)
open RetainedShortening (Word)
open Research6969.FarSummitFactorPrice (agreement wordDegree rate)
open scoped Polynomial Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
abbrev cap:ℕ:=154000000000000000
def axisCap(e:ℕ):ℕ:=(witness e).order 1-1
private theorem budget(i:Fin 74):
  (rate (max 3 i.val)+(2*i.val-1))*(p+1)*axisCap i.val+(max 3 i.val-1)*i.val≤cap ∧
   (2*i.val-1)*axisCap i.val<p:=by
 fin_cases i<;>decide+kernel
private def determinant(f:Equation):Seeds:=f.resultant f.derivative f.natDegree (f.natDegree-1)
private theorem det_axis(f:Equation)(i:Fin 2):
  (determinant f).degreeOf i≤(2*f.natDegree-1)*axisDegree f i:=by
 have coeffs:=(axisDegree_le_iff f i _).mp le_rfl
 have der (j:ℕ):(f.derivative.coeff j).degreeOf i≤axisDegree f i:=by
  rw[coeff_derivative]
  have eq:((j:Seeds)+1)=MvPolynomial.C ((j:FX)+1):=by simp
  rw[eq]
  apply(MvPolynomial.degreeOf_mul_le ..).trans
  rw[MvPolynomial.degreeOf_C,Nat.add_zero]
  exact coeffs (j+1)
 exact(ThirdPole.resultant_axis f f.derivative _ _ _ _ i coeffs der).trans
  (by rw[←Nat.add_mul];apply Nat.mul_le_mul_right;omega)
private theorem singular(f:Equation)(sep:(f.map (algebraMap Seeds K1_14_2.SeedField)).Separable)
  (T:Finset K)(label:K→K)(inj:Function.Injective label)
  (small:(2*f.natDegree-1)*axisDegree f 0<p):
  (T.filter (fun γ=>graphEval (label γ) (determinant f)=0)).card≤
   (2*f.natDegree-1)*(axisDegree f 0+p*axisDegree f 1):=by
 classical
 let B:=T.filter (fun γ=>graphEval (label γ) (determinant f)=0)
 let coord (γ:K):=seedEmbedding (label γ)
 have eq:(B.image coord).card=B.card:=card_image_of_injective _ (seedEmbedding.injective.comp inj)
 have nz:determinant f≠0:=resultant_derivative_ne_zero_of_separable_map_fractionField f sep
 have bound:=K1_10.frobenius_coefficient_exception_count p _ _ Dp _ nz
  (det_axis f 0) small (det_axis f 1) (B.image coord) (by
   intro z hz
   obtain⟨γ,hγ,rfl⟩:=mem_image.mp hz
   exact(mem_filter.mp hγ).2)
 rw[eq] at bound
 exact bound.trans_eq (by ring)
theorem count{w:I→K}{s:K→K[X]}{T:Finset K}
  (words:Word agreement wordDegree w s T)(label:K→K)(inj:Function.Injective label)
  (f:Equation)(pos:0<f.natDegree)(small:f.natDegree<74)
  (sep:(f.map (algebraMap Seeds K1_14_2.SeedField)).Separable)
  (axis:∀j:Fin 2,axisDegree f j<(witness f.natDegree).order 1)
  (roots:∀γ∈T,atMark f (label γ) (s γ)=0):
  T.card≤cap:=by
 classical
 let e:=f.natDegree
 let n:=max 3 e
 let v:=axisDegree f 0+p*axisDegree f 1
 have axis' (j:Fin 2):axisDegree f j≤axisCap e:=by
  have bound:=axis j
  change axisDegree f j<(witness e).order 1 at bound
  change axisDegree f j≤(witness e).order 1-1
  omega
 obtain⟨price,tame⟩:=budget ⟨e,small⟩
 change (rate n+(2*e-1))*(p+1)*axisCap e+(n-1)*e≤cap at price
 change (2*e-1)*axisCap e<p at tame
 have smallAxis:=(Nat.mul_le_mul_left (2*e-1) (axis' 0)).trans_lt tame
 have fn:f≠0:=fun z=>by rw[z,natDegree_zero] at pos;omega
 have ep:1≤2*e-1:=by dsimp only[e];omega
 have fp:axisDegree f 0<p:=by
  have z:=Nat.mul_le_mul_right (axisDegree f 0) ep
  rw[Nat.one_mul] at z
  exact z.trans_lt smallAxis
 obtain⟨D,P,dn,pn,degree,seed,calls⟩:=
  integral_project f fn fp ((axisDegree_le_iff f 0 _).mp le_rfl)
   ((axisDegree_le_iff f 1 _).mp le_rfl)
 let B:=T.filter (fun γ=>graphEval (label γ) (determinant f)=0)
 let S:=T\B
 have bad:B.card≤(2*e-1)*v:=singular f sep T label inj smallAxis
 let z (γ:K):=algebraMap K L (label γ)
 have lift_inj:Function.Injective z:=(algebraMap K L).injective.comp inj
 have dnon:incl D≠0:=(map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) FX)).mpr dn
 have marks (γ:K) (mem:γ∈S):MarkedFiber P (z γ) (liftPoly (s γ)):=by
  obtain⟨tg,good⟩:=mem_sdiff.mp mem
  have safe:graphEval (label γ) (determinant f)≠0:=
   fun eq=>good (mem_filter.mpr ⟨tg,eq⟩)
  have full:=natDegree_map_eq_of_resultant_derivative_padded_ne_zero (graphEval (label γ)) f le_rfl safe
  have separable:=separable_map_of_resultant_derivative_padded_ne_zero (graphEval (label γ)) f le_rfl pos safe
  have root:(f.map (graphEval (label γ))).eval (atX (s γ))=0:=by rw[eval_map];exact roots γ tg
  have eq:=calls (label γ)
  have smap:((specialize P (z γ)).map incl).natDegree=(specialize P (z γ)).natDegree:=
   natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial L) FX) _
  refine⟨?_,?_,?_⟩
  · rw[←smap,eq,natDegree_C_mul dnon,full,degree]
  · rw[eq];exact separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr dnon))
  · apply(IsFractionRing.injective (Polynomial L) FX)
    rw[←Polynomial.eval_map_apply,eq,map_zero,eval_mul,eval_C]
    exact mul_eq_zero.mpr (Or.inr root)
 have sub:S⊆T:=sdiff_subset
 have wordS:Word agreement wordDegree w s S:=
  ⟨words.distinct.mono sub,fun γ hγ=>words.degree γ (sub hγ),fun γ hγ=>words.hits γ (sub hγ)⟩
 have ord:P.natDegree≤n:=degree.trans_le (le_max_right _ _)
 have nsmall:n<74:=max_lt Dp small
 have counted:=Research6969.FarSummitFactorPrice.price wordS z lift_inj P pn n v (le_max_left _ _) nsmall ord seed marks
 have eq:S.card+B.card=T.card:=card_sdiff_add_card_eq_card (filter_subset _ _)
 have axisSum:v≤(p+1)*axisCap e:=by
  unfold v
  exact(Nat.add_le_add (axis' 0) (Nat.mul_le_mul_left p (axis' 1))).trans_eq (by ring)
 rw[←eq]
 calc
  _≤rate n*v+(n-1)*e+(2*e-1)*v:=Nat.add_le_add (by simpa only[degree] using counted) bad
  _=(rate n+(2*e-1))*v+(n-1)*e:=by rw[Nat.add_mul];ring
  _≤_:=(Nat.add_le_add_right (Nat.mul_le_mul_left _ axisSum) _).trans
   (by simpa only[Nat.mul_assoc] using price)
end
end Research7000.FarSummitRetained
end Z6969Source2533
section Z6969Source2534
set_option autoImplicit true
section Merged_R6960RescueGeometryTariffs
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.FarSummitRescueGeometry
open Finset Polynomial ProximityPrize.Benchmark
open P1 (K I node p)
open K1_14 (Shape FX Seeds)
open K1_14_2 (ODE fixedAt RootSeedSection SeedField)
open K1_14_2_2 (ODECaps)
open K1_14_2_4 (taylorPower ordinateBound)
open P1_7_3 (persistentNodes hits_persistent section_bounds regular_chart persistent_taylor)
open P1_7_4 (ODEGuard)
open P1_7_4_3 (mix mix_eq cast_mixed short_cut)
open K1_13 (Geom Row extend embed)
open K1_13_5 (RegularAt)
open K1_13_5_3
open K1_14_2_5 (clear_equation factor_cover)
open K1_14_3_6 (power totalCap topCap)
open scoped Classical BigOperators
private abbrev agreement:ℕ:=178305
private abbrev blockLength:ℕ:=262144
abbrev endpointDegree:ℕ:=142401
structure FixedWord(w:I→K) (U:Finset K) (s:K→(Polynomial K)) (d:ℕ):Prop where
 distinct:Set.InjOn s (U:Set K)
 degree:∀γ∈U,(s γ).natDegree≤d
 hits:∀γ∈U, ∃B:Finset I,agreement≤B.card∧ ∀i∈B,(s γ).eval (node i)=w i
theorem persistent_card_le{w U s d}(hw:FixedWord w U s d)(hU:1<U.card):
  (persistentNodes w U s).card≤d:=by
 obtain⟨a,ha,b,hb,hab⟩:=one_lt_card.mp hU
 let P:=s a-s b
 have hp:P≠0:=sub_ne_zero.mpr fun eq=>hab (hw.distinct ha hb eq)
 refine(FrobeniusLocator.Strata.root_nodes_card_le node IRSProfile.domain.injective P hp _ ?_).trans
  ((natDegree_sub_le _ _).trans (max_le (hw.degree a ha) (hw.degree b hb)))
 intro i hi
 change ((s a)-(s b)).eval (node i)=0
 rw[Polynomial.eval_sub,hits_persistent ha hi,hits_persistent hb hi,sub_self]
theorem section_incidence{w U s d}(hw:FixedWord w U s d)(D:ℕ)
  (hsection:∀i:I,(∃γ∈U,(s γ).eval (node i)≠w i) →
   (U.filter fun γ=>(s γ).eval (node i)=w i).card≤D):
  (agreement-(persistentNodes w U s).card)*U.card ≤
   (blockLength-(persistentNodes w U s).card)*D:=by
 classical
 let sites:=persistentNodes w U s
 let nodes:Finset I:=univ \ sites
 let hits (γ:K):=nodes.filter fun i=>(s γ).eval (node i)=w i
 let occ (i:I):=U.filter fun γ=>(s γ).eval (node i)=w i
 have hhit (γ:K) (hγ:γ∈U):agreement-sites.card≤(hits γ).card:=by
  obtain⟨B,hB,hvals⟩:=hw.hits γ hγ
  let good:Finset I:=univ.filter fun i=>(s γ).eval (node i)=w i
  have hgood:agreement≤good.card:=
   hB.trans (card_le_card fun i hi=>mem_filter.mpr ⟨mem_univ _,hvals i hi⟩)
  have hZG:sites⊆good:=fun i hi=>mem_filter.mpr ⟨mem_univ _,hits_persistent hγ hi⟩
  have heq:hits γ=good \ sites:=by
   ext i
   simp only[hits,nodes,good,mem_filter,mem_sdiff,mem_univ,true_and]
   exact and_comm
  rw[heq,card_sdiff_of_subset hZG]
  exact Nat.sub_le_sub_right hgood _
 have hnodes:nodes.card=blockLength-sites.card:=by
  rw[card_sdiff_of_subset (subset_univ sites),card_univ,IRSProfile.card_index]
 calc
  _= ∑γ∈U,(agreement-sites.card):=by rw[sum_const,smul_eq_mul,Nat.mul_comm]
  _≤ ∑γ∈U,(hits γ).card:=sum_le_sum hhit
  _= ∑i∈nodes,(occ i).card:=by simp only[hits,occ,card_filter];rw[sum_comm]
  _≤ ∑_i∈nodes,D:=by
   apply sum_le_sum
   intro i hi
   apply hsection i
   by_contra! h
   exact(mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  _=_:=by rw[sum_const,smul_eq_mul,hnodes]
private def rho(s:ℕ):ℚ:=
 ((blockLength-s:ℕ):ℚ)/((agreement-s:ℕ):ℚ)
abbrev density:ℚ:=(blockLength:ℚ)/agreement
private theorem weights{s d:ℕ}(hs:s≤d)(hd:d<agreement)
  (haux:rho d≤density*d):
  rho s≤rho d∧rho s*(max 1 (d-s):ℕ)≤density*d:=by
 have hAN:agreement≤blockLength:=by decide
 have hsA:=hs.trans_lt hd
 have hdN:=hd.le.trans hAN
 have hsN:=hs.trans hdN
 have hAs:(0:ℚ)<(agreement:ℚ)-s:=sub_pos.mpr (by exact_mod_cast hsA)
 have hAd:(0:ℚ)<(agreement:ℚ)-d:=sub_pos.mpr (by exact_mod_cast hd)
 have hmain:rho s≤rho d:=by
  unfold rho
  rw[Nat.cast_sub hsN,Nat.cast_sub hsA.le,Nat.cast_sub hdN,Nat.cast_sub hd.le]
  apply(div_le_div_iff₀ hAs hAd).mpr
  have h:=mul_nonneg (sub_nonneg.mpr (show(s:ℚ)≤d by exact_mod_cast hs))
   (sub_nonneg.mpr (show(agreement:ℚ)≤blockLength by exact_mod_cast hAN))
  nlinarith only[h]
 refine⟨hmain, ?_⟩
 by_cases heq:s=d
 · subst s
   simpa using haux
 have hpos:1≤d-s:=by omega
 rw[max_eq_right hpos]
 have hden:(0:ℚ)<(agreement:ℚ):=by exact_mod_cast (by decide:0<agreement)
 have hfrac:((d-s:ℕ):ℚ)/((agreement-s:ℕ):ℚ)≤(d:ℚ)/agreement:=by
  rw[Nat.cast_sub hs,Nat.cast_sub hsA.le]
  apply(div_le_div_iff₀ hAs hden).mpr
  have h:=mul_nonneg (Nat.cast_nonneg s:(0:ℚ)≤ s) hAd.le
  nlinarith only[h]
 calc
  _=((blockLength-s:ℕ):ℚ)*(((d-s:ℕ):ℚ)/((agreement-s:ℕ):ℚ)):=by
   unfold rho
   ring
  _≤(blockLength:ℚ)*((d:ℚ)/agreement):=
   mul_le_mul (by exact_mod_cast Nat.sub_le blockLength s) hfrac (by positivity) (by positivity)
  _=density*d:=by ring
private theorem rho_at_endpoint{d:ℕ}(hl:131071≤d)(hh:d≤142401):
  rho d≤density*d:=by
 have hdA:d<agreement:=hh.trans_lt Dp
 have hdN:d≤blockLength:=hh.trans Dp
 have hrho:rho d≤17:=by
  unfold rho
  have hp:(0:ℚ)<((agreement-d:ℕ):ℚ):=by exact_mod_cast Nat.sub_pos_of_lt hdA
  apply(div_le_iff₀ hp).mpr
  rw[Nat.cast_sub hdN,Nat.cast_sub hdA.le]
  change (262144:ℚ)-d≤17*((178305:ℚ)-d)
  have hQ:(d:ℚ)≤142401:=by exact_mod_cast hh
  linarith only[hQ]
 have hDensity:1≤density:=by
  apply(le_div_iff₀ (show(0:ℚ)<(agreement:ℚ) by positivity)).mpr
  rw[one_mul]
  exact_mod_cast (by decide:agreement≤blockLength)
 exact hrho.trans (calc
  (17:ℚ)≤(d:ℚ):=by exact_mod_cast (show 17≤d by omega)
  _=1*(d:ℚ):=(one_mul _).symm
  _≤density*d:=mul_le_mul_of_nonneg_right hDensity (Nat.cast_nonneg _))
private theorem taylorPower_cast{g:ℕ}(hg:0<g):
  (taylorPower g:ℚ)=2*(g:ℚ)-1:=by
 unfold taylorPower
 rw[Nat.cast_sub (by omega)]
 push_cast
 rfl
private theorem regular_count{n g H d:ℕ}{U:Finset K}{s:K→ Polynomial K} {w}
  (A:K1_14_2_4.RegularChart U s g H n)(hw:FixedWord w U s d)
  (hg:0<g)(hl:131071≤d)(hh:d≤142401):
  (U.card:ℚ)≤(2*density*d*(taylorPower g:ℚ)+rho d)*H+1:=by
 have hbound:0≤(2*density*d*(taylorPower g:ℚ)+rho d)*(H:ℚ):=by
  unfold rho
  positivity
 by_cases hc:U.card≤1
 · have h:(U.card:ℚ)≤1:=by exact_mod_cast hc
   linarith only[h,hbound]
 let sites:=persistentNodes w U s
 let t:=max 1 (d-sites.card)
 have hd:d<agreement:=hh.trans_lt Dp
 have hs:sites.card≤d:=persistent_card_le hw (by omega)
 have ht:0<t:=(by decide:0<1).trans_le (le_max_left _ _)
 have htp:t<p:=(max_le (by omega:1≤d) (Nat.sub_le _ _)).trans_lt
  (hh.trans_lt Dp)
 have hdt:d≤ sites.card+t:=by
  have h:=le_max_right 1 (d-sites.card)
  omega
 obtain⟨C,hreconstruct⟩:=persistent_taylor sites w hdt htp hg A.equation A.equation_degree
 let D:=taylorPower t*(g*H)+ordinateBound t g*H
 have hsection:=section_bounds (w:=w) A ht hw.distinct C fun γ hγ=>
  hreconstruct _ _ (hw.degree γ hγ) (fun _ hi=>hits_persistent hγ hi) (A.root γ hγ) (A.simple γ hγ)
 have hinc:((agreement-sites.card:ℕ):ℚ)*U.card≤((blockLength-sites.card:ℕ):ℚ)*D:=by
  exact_mod_cast section_incidence hw D hsection
 have hden:(0:ℚ)<((agreement-sites.card:ℕ):ℚ):=by
  exact_mod_cast Nat.sub_pos_of_lt (hs.trans_lt hd)
 have hcard:(U.card:ℚ)≤rho sites.card*(D:ℚ):=by
  rw[rho,div_mul_eq_mul_div]
  apply(le_div_iff₀ hden).mpr
  calc
   _=((agreement-sites.card:ℕ):ℚ)*U.card:=mul_comm _ _
   _≤_:=hinc
 obtain⟨hρ,hρt⟩:=weights hs hd (rho_at_endpoint hl hh)
 have hρb:rho sites.card*(taylorPower t:ℚ)≤2*density*d:=by
  have hb:(taylorPower t:ℚ)≤2*(t:ℚ):=by
   exact_mod_cast (Nat.sub_le (2*t) 1:taylorPower t≤2*t)
  have hρ0:0≤rho sites.card:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h:=mul_le_mul_of_nonneg_left hb hρ0
  nlinarith only[h,hρt]
 have hsum:g+(g-1)=taylorPower g:=by unfold taylorPower;omega
 have hD:D=(taylorPower t*taylorPower g+1)*H:=by
  rw[←hsum]
  dsimp[D,ordinateBound]
  ring
 refine hcard.trans (le_add_of_le_of_nonneg ?_ zero_le_one)
 calc
  _=(rho sites.card*(taylorPower t:ℚ)*(taylorPower g:ℚ)+rho sites.card)*H:=by
   rw[hD]
   push_cast
   ring
  _≤_:=mul_le_mul_of_nonneg_right
   (add_le_add (mul_le_mul_of_nonneg_right hρb (Nat.cast_nonneg _)) hρ) (Nat.cast_nonneg _)
theorem fixed_word{u deleted}{M:Model u deleted} {Γ}(F:Family M Γ)
  (hi:M.E.natDegree≤11330){T:Finset K}(hT:T⊆Γ):
  FixedWord M.word T F.scalar endpointDegree where
 distinct:=F.distinct.mono hT
 degree:=by
  intro γ hγ
  rcases (F.mark γ (hT hγ)).scalar_degree with zero | bound
  · simp[zero]
  · change ((F.scalar γ).natDegree:ℤ)≤131071+M.overhead at bound
    unfold P1.ModelAt.overhead at bound
    change (F.scalar γ).natDegree≤142401
    omega
 hits:=by
  intro γ hγ
  let A:=F.mark γ (hT hγ)
  exact⟨A.bad.support,A.bad.agreement,A.scalar_hits⟩
def curveUnit(g:ℕ):ℚ:=
 (2*(g:ℚ)-1)*(1+2*density*endpointDegree)+rho endpointDegree
def CurveTariff{u deleted}{M:Model u deleted} {Γ}(F:Family M Γ):Prop:=
 ∀T⊆Γ,∀J g H,0<g→ g≤80 →
  K1_14_2.SmallRootCurve J g H →
  Module.finrank SeedField (RootSeedSection J)<p →
  (∀γ∈T,K1_14_2.OnRoot J (M.label γ) (F.scalar γ)) →
  (T.card:ℚ)≤curveUnit g*H+g
theorem curve_tariff{u deleted}{M:Model u deleted} {Γ}(F:Family M Γ)
  (hi:M.E.natDegree≤11330):CurveTariff F:=by
 intro T hT J g H hg hgLimit hcurve _ hmarks
 obtain⟨U,hU,hexc,n,⟨A⟩⟩:=regular_chart T M.label F.scalar J g H hg
  (hgLimit.trans_lt Dp) hcurve (label_injective M).injOn hmarks
 have hregular:=regular_count A (fixed_word F hi (hU.trans hT)) hg Dp Dp
 have hgQ:(1:ℚ)≤g:=by exact_mod_cast hg
 have hexcQ:((T \ U).card:ℚ)≤(taylorPower g:ℚ)*H:=by exact_mod_cast hexc
 calc
  (T.card:ℚ)=((T \ U).card:ℚ)+(U.card:ℚ):=by
   exact_mod_cast (card_sdiff_add_card_eq_card hU).symm
  _≤(taylorPower g:ℚ)*H+((2*density*endpointDegree*(taylorPower g:ℚ)+rho endpointDegree)*H+1):=
   add_le_add hexcQ hregular
  _≤(taylorPower g:ℚ)*H+((2*density*endpointDegree*(taylorPower g:ℚ)+rho endpointDegree)*H+g):=
   add_le_add le_rfl (add_le_add le_rfl hgQ)
  _=curveUnit g*H+g:=by rw[taylorPower_cast hg];unfold curveUnit;ring
theorem section_bound{w:I→K}{T:Finset K}{s:K→(Polynomial K)}{d a v:ℕ}
  (hw:FixedWord w T s d)(f:Row 2)(hf:Irreducible f)(hfpos:0<f.degreeOf 1)
  (hreg:∀γ∈T,RegularAt 1 f (extend (s γ)))(ha:0<a)(hv:0<v)
  (i:I)(hmiss:∃γ∈T,(s γ).eval (node i)≠w i)
  (cut:MvPolynomial (Fin 2) CenterField)
  (hcut:cut∈MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1 a v)
  (heval:∀γ∈T,MvPolynomial.aeval (marked (extend (s γ))) cut=0↔
   (s γ).eval (node i)=w i):
  (T.filter fun γ=>(s γ).eval (node i)=w i).card ≤
   MvPolynomial.cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) a v:=by
 classical
 let x (γ:K):=marked (extend (s γ))
 have hx:Set.InjOn x (T:Set K):=fun _ ha _ hb heq=>
  hw.distinct ha hb (Polynomial.map_injective _ embed.injective (marked_injective heq))
 have hroot (γ:K) (hγ:γ∈T):MvPolynomial.aeval (x γ) (plane f)=0:=by
  dsimp only[x]
  rw[aeval_plane,(hreg γ hγ).1,map_zero]
 have hproper:cut∉Ideal.span {plane f}:=by
  obtain⟨η,hη,hbad⟩:=hmiss
  intro hmem
  obtain⟨q,hq⟩:=Ideal.mem_span_singleton.mp hmem
  exact hbad ((heval η hη).mp (by rw[hq,map_mul,hroot η hη,zero_mul]))
 let hits:=T.filter fun γ=>(s γ).eval (node i)=w i
 have hplane:plane f∈MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1
   f.totalDegree (f.degreeOf 1):=by
  intro m hm
  have hm':=MvPolynomial.support_map_subset toCenter f hm
  exact⟨MvPolynomial.le_totalDegree hm',MvPolynomial.monomial_le_degreeOf 1 hm'⟩
 have hc:=capped_cut_card ha hv (plane_ne_zero hf.ne_zero) (plane_prime hf hfpos)
  hplane hcut hproper (hits.image x) (by
   intro z hz
   obtain⟨γ,hγ,rfl⟩:=Finset.mem_image.mp hz
   obtain⟨hγT,hγi⟩:=Finset.mem_filter.mp hγ
   exact⟨hroot γ hγT,(heval γ hγT).mpr hγi⟩)
 rwa[Finset.card_image_of_injOn (hx.mono (Finset.filter_subset _ _))] at hc
theorem fixed_bound{w T s d B J}(hw:FixedWord w T s d)(guard:ODEGuard B J)
  (G:ODE)(hG:ODECaps G B J)(hroot:∀γ∈T,fixedAt G (s γ)=0)
  (a v:ℚ)(hv:0≤v)(hva:v≤a)
  (count:∀U⊆T, ∀f:Row 2,Irreducible f→0<f.degreeOf 1 →
   f.totalDegree≤B→f.degreeOf 1≤J →
   (∀γ∈U,RegularAt 1 f (extend (s γ))) →
   (U.card:ℚ)≤ mix f.totalDegree (f.degreeOf 1) a v+1):
  (T.card:ℚ)≤ mix B J a v+(B^2:ℕ):=by
 classical
 obtain⟨q,hq,hb,hj,hsolve⟩:=clear_equation G hG.1 hG.2.1 hG.2.2
 obtain⟨A,R,hA,hAb,hAj,hR,hRd,hcover⟩:=
  factor_cover q hq guard.bmin guard.small hb hj
 let ordinary:=T.filter fun γ=>R.eval (extend (s γ))=0
 let reg (g:Row 2):=T.filter fun γ=>RegularAt 1 g (extend (s γ))
 have hord:ordinary.card≤B*(B-1):=by
  let v (γ:K):=extend (s γ)
  have hinj:Set.InjOn v (ordinary:Set K):=fun _ ha _ hb he=>
   hw.distinct (Finset.filter_subset _ _ ha) (Finset.filter_subset _ _ hb)
    (Polynomial.map_injective embed embed.injective he)
  have hcard:(ordinary.image v).card≤R.natDegree:=by
   apply Polynomial.card_le_degree_of_subset_roots
   intro z hz
   obtain⟨γ,hγ,rfl⟩:=Finset.mem_image.mp hz
   exact(Polynomial.mem_roots hR).mpr (Finset.mem_filter.mp hγ).2
  rw[Finset.card_image_of_injOn hinj] at hcard
  exact hcard.trans hRd
 have htotal:T.card≤ordinary.card + ∑g∈A,(reg g).card:=by
  have hsub:T⊆ordinary ∪ A.biUnion reg:=by
   intro γ hγ
   rcases hcover _ (hsolve _ (hroot γ hγ)) with hr | ⟨g,ha,hr⟩
   · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ,hr⟩)
   · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨g,ha,Finset.mem_filter.mpr ⟨hγ,hr⟩⟩)
  exact(Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_left Finset.card_biUnion_le _))
 have hnum:A.card≤B:=by
  calc
   A.card= ∑_∈A,1:=by simp
   _≤ ∑g∈A,g.totalDegree:=Finset.sum_le_sum fun g hg=>
    (hA g hg).2.trans_le (g.degreeOf_le_totalDegree 1)
   _≤B:=hAb
 have hlocal (f:Row 2) (hf:f∈A):
   ((reg f).card:ℚ)≤ mix f.totalDegree (f.degreeOf 1) a v+1:=
  count (reg f) (Finset.filter_subset _ _) f (hA f hf).1 (hA f hf).2
   ((Finset.single_le_sum (fun g _=>Nat.zero_le g.totalDegree) hf).trans hAb)
   ((Finset.single_le_sum (fun g _=>Nat.zero_le (g.degreeOf 1)) hf).trans hAj)
   (fun γ hγ=>(Finset.mem_filter.mp hγ).2)
 have hreg:(∑g∈A,((reg g).card:ℚ))≤ mix B J a v+B:=by
  refine(Finset.sum_le_sum hlocal).trans ?_
  simp only[mix_eq (MvPolynomial.degreeOf_le_totalDegree _ _),mix_eq guard.jb,
   Finset.sum_add_distrib, ←Finset.sum_mul,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hbt:(∑g∈A,(g.totalDegree:ℚ))≤B:=by exact_mod_cast hAb
  have hjt:(∑g∈A,(g.degreeOf 1:ℚ))≤J:=by exact_mod_cast hAj
  have hnr:(A.card:ℚ)≤B:=by exact_mod_cast hnum
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hbt hv)
   (mul_le_mul_of_nonneg_right hjt (sub_nonneg.mpr hva))) hnr
 have hbox:B*(B-1)+B=B^2:=by
  calc
   _=B*((B-1)+1):=by rw[Nat.mul_add,Nat.mul_one]
   _=_:=by rw[Nat.sub_add_cancel ((by decide:1≤2).trans guard.bmin),pow_two]
 have hs:(T.card:ℚ)≤ordinary.card + ∑g∈A,((reg g).card:ℚ):=by exact_mod_cast htotal
 have ho:(ordinary.card:ℚ)≤(B*(B-1):ℕ):=by exact_mod_cast hord
 have hboxQ:(↑(B*(B-1):ℕ):ℚ)+B=(B^2:ℕ):=by exact_mod_cast hbox
 linarith only[hs,ho,hreg,hboxQ]
private theorem word_subset{w T s d}(hw:FixedWord w T s d){U:Finset K}
  (hU:U⊆T):FixedWord w U s d:=
 ⟨hw.distinct.mono hU,fun γ hγ=>hw.degree γ (hU hγ),fun γ hγ=>hw.hits γ (hU hγ)⟩
def siteRatio(m:ℕ):ℚ:=
 ((blockLength-m:ℕ):ℚ)/((agreement-m:ℕ):ℚ)
def persistentTotal(d B:ℕ):ℚ:=siteRatio d+2*density*d*(B-1:ℕ)
def persistentTop(d B J:ℕ):ℚ:=
 min (persistentTotal d B) (density*d*(2*J-1:ℕ))
private theorem persistentTotal_nonneg(d B:ℕ):0≤persistentTotal d B:=by
 unfold persistentTotal siteRatio
 positivity
private theorem caps_weighted{d m B J:ℕ}(hl:131071≤d)(hh:d≤142401)
  (hm:m≤d)(hJ:0<J):
  let t:=max 1 (d-m)
  siteRatio m*totalCap t B≤persistentTotal d B ∧
   siteRatio m*topCap t B J≤persistentTop d B J:=by
 let t:=max 1 (d-m)
 have hd:d<agreement:=hh.trans_lt Dp
 obtain⟨hMu,hLambda⟩:=weights hm hd (rho_at_endpoint hl hh)
 change siteRatio m≤ siteRatio d at hMu
 change siteRatio m*t≤density*d at hLambda
 have hRatio:0≤ siteRatio m:=by unfold siteRatio;positivity
 have hp:(power t:ℚ)≤2*(t:ℚ):=by
  exact_mod_cast (Nat.sub_le (2*t) 3)
 have hpow:siteRatio m*power t≤2*(density*d):=by
  have h:=mul_le_mul_of_nonneg_left hp hRatio
  linarith only[h,hLambda]
 have htot:siteRatio m*totalCap t B≤persistentTotal d B:=by
  unfold totalCap persistentTotal
  push_cast
  rw[mul_add,mul_one, ←mul_assoc,show 2*density*(d:ℚ)=2*(density*d) from
   mul_assoc _ _ _]
  exact add_le_add hMu (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
 refine⟨htot, ?_⟩
 unfold persistentTop
 apply le_min
 · exact(mul_le_mul_of_nonneg_left (by exact_mod_cast
    (show topCap t B J≤totalCap t B from min_le_left _ _)) hRatio).trans htot
 · have hcap:topCap t B J≤t*(2*J-1):=by
    apply(min_le_right _ _).trans
    rw[show 2*J-1=2*(J-1)+1 by omega,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right ((Nat.mul_le_mul_right _ (Nat.sub_le (2*t) 3)).trans_eq (by ring)) _
   calc
    _≤ siteRatio m*((t*(2*J-1):ℕ):ℚ):=
     mul_le_mul_of_nonneg_left (by exact_mod_cast hcap) hRatio
    _=(siteRatio m*t)*(2*J-1:ℕ):=by push_cast;ring
    _≤_:=mul_le_mul_of_nonneg_right hLambda (Nat.cast_nonneg _)
private theorem persistent_regular{w T s d B J}(hw:FixedWord w T s d)
  (hl:131071≤d)(hh:d≤142401)(hJ:0<J)
  (f:Row 2)(hf:Irreducible f)(hfpos:0<f.degreeOf 1)
  (hb:f.totalDegree≤B)(hj:f.degreeOf 1≤J)
  (hreg:∀γ∈T,RegularAt 1 f (extend (s γ))):
  (T.card:ℚ) ≤
   mix f.totalDegree (f.degreeOf 1) (persistentTotal d B) (persistentTop d B J)+1:=by
 have hpos:0≤ mix f.totalDegree (f.degreeOf 1) (persistentTotal d B) (persistentTop d B J):=by
  have ha:0≤persistentTotal d B:=persistentTotal_nonneg d B
  have hv:0≤persistentTop d B J:=le_min ha (by positivity)
  unfold mix
  positivity
 by_cases hsmall:T.card≤1
 · exact(show(T.card:ℚ)≤1 from by exact_mod_cast hsmall).trans (by linarith only[hpos])
 let sites:=persistentNodes w T s
 let t:=max 1 (d-sites.card)
 have hs:sites.card≤d:=persistent_card_le hw (by omega)
 have ht:t≤d:=max_le (by omega) (Nat.sub_le _ _)
 have htpos:0<t:=(Nat.le_max_left _ _)
 have hsum:d≤ sites.card+t:=by
  have h:=Nat.le_max_right 1 (d-sites.card)
  omega
 have hd:d<agreement:=hh.trans_lt Dp
 have hdp:=hd.trans (by decide:agreement<p)
 have ha:0<totalCap t B:=by simp[totalCap]
 have hv:0<topCap t B J:=lt_min ha ((Nat.le_add_left _ _).trans' htpos)
 let D:=MvPolynomial.cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) (totalCap t B) (topCap t B J)
 have hcount:=section_incidence hw D (fun i hi=>by
  obtain⟨cut,hc,he⟩:=short_cut f hdp ht hJ hb hj sites hsum w i
  exact section_bound hw f hf hfpos hreg ha hv i hi cut hc
   (fun γ hγ=>he _ (hw.degree γ hγ) (hreg γ hγ) (fun _ hj=>hits_persistent hγ hj)))
 have hgap:(0:ℚ)<((agreement-sites.card:ℕ):ℚ):=by
  exact_mod_cast Nat.sub_pos_of_lt (hs.trans_lt hd)
 have hratio:(T.card:ℚ)≤ siteRatio sites.card*D:=by
  unfold siteRatio
  rw[div_mul_eq_mul_div]
  apply(le_div_iff₀ hgap).mpr
  rw[mul_comm (T.card:ℚ)]
  exact_mod_cast hcount
 have hvle:topCap t B J≤totalCap t B:=min_le_left _ _
 dsimp only[D] at hratio
 rw[cast_mixed (f.degreeOf_le_totalDegree 1) hvle] at hratio
 obtain⟨hcapA,hcapV⟩:=caps_weighted (B:=B) hl hh hs hJ
 refine hratio.trans ?_
 unfold mix
 calc
  _=(↑(f.totalDegree-f.degreeOf 1:ℕ):ℚ)*(siteRatio sites.card*topCap t B J) +
    f.degreeOf 1*(siteRatio sites.card*totalCap t B):=by ring
  _≤(↑(f.totalDegree-f.degreeOf 1:ℕ):ℚ)*persistentTop d B J +
    f.degreeOf 1*persistentTotal d B:=
   add_le_add (mul_le_mul_of_nonneg_left hcapV (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hcapA (Nat.cast_nonneg _))
  _≤_:=le_add_of_nonneg_right Dp
def fixedFee(B J:ℕ):ℕ:=
 (mix B J (persistentTotal endpointDegree B) (persistentTop endpointDegree B J)).ceil.toNat+B^2
theorem fixed_count{u deleted}{M:Model u deleted} {Γ}(F:Family M Γ)
  (hi:M.E.natDegree≤11330){B J:ℕ}(guard:ODEGuard B J)
  (G:ODE)(caps:ODECaps G B J){T:Finset K}(hT:T⊆Γ)
  (roots:∀γ∈T,fixedAt G (F.scalar γ)=0):
  T.card≤fixedFee B J:=by
 have hw:=fixed_word F hi hT
 let a:=persistentTotal endpointDegree B
 let v:=persistentTop endpointDegree B J
 have ha:0≤a:=persistentTotal_nonneg _ _
 have hv:0≤v:=le_min ha (by positivity)
 have h:=fixed_bound hw guard G caps roots a v hv (min_le_left _ _)
  (fun U hU=>persistent_regular (word_subset hw hU) Dp Dp guard.jpos)
 let r:=mix B J a v
 have hceil:r≤(r.ceil.toNat:ℕ):=by
  have hs:(r.ceil:ℚ)≤(r.ceil.toNat:ℚ):=by exact_mod_cast Int.self_le_toNat r.ceil
  exact Rat.le_ceil.trans hs
 change T.card≤r.ceil.toNat+B^2
 have bound:(T.card:ℚ)≤(r.ceil.toNat:ℚ)+(B^2:ℕ):=
  h.trans (add_le_add hceil le_rfl)
 exact_mod_cast bound
end Lower6960.FarSummitRescueGeometry
end
end Merged_R6960RescueGeometryTariffs
section Merged_R6960RescueGeometryRates
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.FarSummitRescueGeometry
open Finset Polynomial
open K1 (K p)
open K1_14 (Seeds graphEval)
open K1_14_2 (Ambient OnJet SeedField RootSeedSection)
open K1_14_2_2 (CutCover CurveGeometry)
open K1_14_2_3 (SeedSlice seedImage rootImage constantCoefficients DefinedOverConstants seedLength yLength)
open K1_14_2_3 (on_root on_seed moving_graph_count seed_graph_count equal_image_degree union_card_le)
open scoped Classical BigOperators
structure RateOK(a h:ℚ):Prop where
 degree:((p+1:ℕ):ℚ)/81≤a
 height:0≤h
 interpolation:∀g:ℕ,0<g→ g≤80 →
  max 0 (1-a*g/((p+1:ℕ):ℚ))*curveUnit g≤h
def curveMarks{u deleted}{M:Model u deleted} {Γ}(F:Family M Γ)(C:CutCover):Finset K:=
 C.curves.biUnion (fun J=>Γ.filter (OnMark F J))
theorem mem_curveMarks{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {C:CutCover}{J:Ideal Ambient}{γ:K}(mark:γ∈Γ)
  (curve:J∈C.curves)(on:OnMark F J γ):γ∈curveMarks F C:=
 mem_biUnion.mpr ⟨J,curve,mem_filter.mpr ⟨mark,on⟩⟩
private theorem projected_curve:K1_14_2_3.c2:=
 K1_14_2_3_2.of_children K1_14_2_3_2_1.proof K1_14_2_3_2_2.proof
private theorem seed_slice{I:Ideal Ambient}(h:CurveGeometry I):SeedSlice I:=
 ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
private theorem mark_graph{u del}{M:Model u del} {Γ}(F:Family M Γ)
  {I:Ideal Ambient}{C:Seeds}(hC:seedImage I=Ideal.span {C}):
  ∀z∈(Γ.filter (OnMark F I)).image M.label,graphEval z C=0:=by
 intro z hz
 obtain⟨γ,hγ,rfl⟩:=Finset.mem_image.mp hz
 apply on_seed (Finset.mem_filter.mp hγ).2
 rw[hC]
 exact Ideal.mem_span_singleton_self C
private theorem translated_card{u del}(M:Model u del)(T:Finset K):
  (T.image M.label).card=T.card:=
 Finset.card_image_of_injective _ (fun _ _ hab=>sub_left_inj.mp hab)
private theorem direct_count{u del}{M:Model u del} {Γ}(F:Family M Γ)
  {I:Ideal Ambient}{C:Seeds}(hC:C≠0)(hI:seedImage I=Ideal.span {C})
  (hp:C.totalDegree<p):
  (Γ.filter (OnMark F I)).card≤(p+1)*C.totalDegree:=by
 have h:=seed_graph_count C hC hp ((Γ.filter (OnMark F I)).image M.label) (mark_graph F hI)
 rwa[translated_card] at h
private theorem interpolate(g:ℕ)(a h d H T:ℚ)(hg:0<g)
  (hH:0≤H)(hd:0≤d)(hu:RateOK a h)
  (direct:T≤((p+1:ℕ):ℚ)*d)
  (tariff:g≤80→T≤curveUnit g*H+g):
  T≤a*(d*g)+h*H+g:=by
 let q:ℚ:=(p+1:ℕ)
 have hq:0<q:=Nat.cast_pos.mpr (Nat.succ_pos p)
 have ha:0≤a:=(show 0≤q/81 by positivity).trans hu.degree
 by_cases large:q≤a*g
 · calc
    T≤q*d:=direct
    _≤(a*g)*d:=mul_le_mul_of_nonneg_right large hd
    _=a*(d*g):=by ring
    _≤_:=by
     have hn:=mul_nonneg hu.height hH
     have hgq:(0:ℚ)≤g:=Nat.cast_nonneg _
     linarith
 · have hgsmall:g≤80:=by
    by_contra! h
    have hgQ:(81:ℚ)≤g:=by exact_mod_cast Nat.succ_le_of_lt h
    have he:q/81*81=q:=by ring
    apply large
    rw[←he]
    exact mul_le_mul hu.degree hgQ (by norm_num) ha
   let θ:=a*g/q
   have hθ:0≤θ:=div_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) hq.le
   have hc:0≤1-θ:=sub_nonneg.mpr ((div_le_iff₀ hq).mpr (by simpa using (le_of_lt (lt_of_not_ge large))))
   have hh:(1-θ)*curveUnit g≤h:=by
    have hf:=hu.interpolation g hg hgsmall
    rw[max_eq_right hc] at hf
    exact hf
   calc
    T=θ*T+(1-θ)*T:=by ring
    _≤θ*(q*d)+(1-θ)*(curveUnit g*H+g):=
     add_le_add (mul_le_mul_of_nonneg_left direct hθ)
      (mul_le_mul_of_nonneg_left (tariff hgsmall) hc)
    _=a*(d*g)+((1-θ)*curveUnit g)*H+(1-θ)*g:=by
     dsimp only[θ]
     field_simp [hq.ne'];ring
    _≤_:=by
     have hlast:(1-θ)*(g:ℚ)≤g:=by
      simpa only[one_mul] using
       mul_le_mul_of_nonneg_right (sub_le_self 1 hθ) (Nat.cast_nonneg (α:=ℚ) g)
     exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hH)) hlast
private theorem rated_component{u del}{M:Model u del} {Γ}(F:Family M Γ)
  (tariff:CurveTariff F){a h globalCap localCap:ℚ}(hu:RateOK a h)
  (hmin:min globalCap localCap≤a){I:Ideal Ambient}(geom:CurveGeometry I)
  (hglobal:(seedLength I:ℚ)≤globalCap)(hlocal:(seedLength I:ℚ)≤localCap)
  (hp:seedLength I<p):
  ((Γ.filter (OnMark F I)).card:ℚ) ≤
   a*(seedLength I:ℚ)+h*(yLength I:ℚ)+seedLength I:=by
 let T:=Γ.filter (OnMark F I)
 let D:=seedLength I
 let H:=yLength I
 have hD:(0:ℚ)≤D:=Nat.cast_nonneg _
 have hH:(0:ℚ)≤H:=Nat.cast_nonneg _
 have ha:0≤a:=(show(0:ℚ)≤((p+1:ℕ):ℚ)/81 by positivity).trans hu.degree
 obtain⟨f,hf,he,hpos,hd⟩:=K1_14_2_3_1.proof I (seed_slice geom)
 have hdq:(f.totalDegree:ℚ)≤D:=by exact_mod_cast hd
 by_cases hconst:DefinedOverConstants (seedImage I)
 · obtain⟨Q,hQ,heQ⟩:=hconst
   have hdeg:f.totalDegree=Q.totalDegree:=equal_image_degree f hf.ne_zero Q (he.symm.trans heQ)
   obtain⟨g,hg,hroot,hgD⟩:=projected_curve I Q (seed_slice geom) geom.2.2.2.2 hQ heQ
   have hgcap:g≤D:=(Nat.le_mul_of_pos_left g (hdeg ▸ hpos)).trans hgD
   have hp':Module.finrank SeedField (RootSeedSection (rootImage I))<p:=by
    obtain⟨_,Q',hQ',hQ'proj,_,hlen,_,_⟩:=hroot
    have heQ':seedImage I=Ideal.span {MvPolynomial.map constantCoefficients Q'}:=hQ'proj
    have hdeg':=equal_image_degree f hf.ne_zero Q' (he.symm.trans heQ')
    rw[hlen, ←hdeg',hdeg]
    exact hgD.trans_lt hp
   have hdir:(T.card:ℚ)≤((p+1:ℕ):ℚ)*(Q.totalDegree:ℚ):=by
    have hcount:=direct_count F hf.ne_zero he (hd.trans_lt hp)
    rw[hdeg] at hcount
    exact_mod_cast hcount
   have htar (hgi:g≤80):(T.card:ℚ)≤curveUnit g*H+g:=
    tariff T (Finset.filter_subset _ _) (rootImage I) g H hg hgi hroot hp'
     (fun _ hz=>on_root (Finset.mem_filter.mp hz).2)
   have hfirst:=interpolate g a h Q.totalDegree H T.card hg hH
    (Nat.cast_nonneg _) hu hdir htar
   have hgDq:(Q.totalDegree:ℚ)*g≤D:=by exact_mod_cast hgD
   have hgcapq:(g:ℚ)≤D:=by exact_mod_cast hgcap
   exact hfirst.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgDq ha) le_rfl)
    hgcapq)
 · have hmov:=moving_graph_count p f hf (he ▸ hconst)
    (T.image M.label) (mark_graph F he)
   rw[translated_card] at hmov
   have hcard:(T.card:ℚ)≤(f.totalDegree:ℚ)^2:=by exact_mod_cast hmov
   have hd0:(0:ℚ)≤f.totalDegree:=Nat.cast_nonneg _
   have har:(f.totalDegree:ℚ)≤a:=
    (le_min (hdq.trans hglobal) (hdq.trans hlocal)).trans hmin
   calc
    _≤(f.totalDegree:ℚ)^2:=hcard
    _≤a*D:=by rw[pow_two];exact mul_le_mul har hdq hd0 ha
    _≤_:=by
     have hn:=mul_nonneg hu.height hH
     linarith
theorem rated_curve_count{u del}{M:Model u del} {Γ}
  (F:Family M Γ)(tariff:CurveTariff F)
  {a h globalCap:ℚ}(hu:RateOK a h)(C:CutCover)
  (hglobal:(C.cost 0:ℚ)≤globalCap)
  (hdegree:min globalCap (C.cost 0:ℚ)≤a)(hp:C.cost 0<p):
  ((curveMarks F C).card:ℚ)≤a*(C.cost 0:ℚ)+h*(C.cost 1:ℚ)+C.cost 0:=by
 have hsum: ∑I∈C.curves,seedLength I=C.cost 0:=rfl
 have hsumH: ∑I∈C.curves,yLength I=C.cost 1:=rfl
 have hcount (I:Ideal Ambient) (hI:I∈C.curves):
   ((Γ.filter (OnMark F I)).card:ℚ) ≤
    a*(seedLength I:ℚ)+h*(yLength I:ℚ)+seedLength I:=by
  have hn:seedLength I≤C.cost 0:=hsum ▸ Finset.single_le_sum (fun _ _=>Nat.zero_le _) hI
  have hq:(seedLength I:ℚ)≤(C.cost 0:ℚ):=by exact_mod_cast hn
  exact rated_component F tariff hu hdegree (C.geometric I hI) (hq.trans hglobal) hq (hn.trans_lt hp)
 calc
  _≤ ∑I∈C.curves,((Γ.filter (OnMark F I)).card:ℚ):=union_card_le _ _
  _≤ ∑I∈C.curves,(a*(seedLength I:ℚ)+h*(yLength I:ℚ)+seedLength I):=
   Finset.sum_le_sum hcount
  _=_:=by simp only[Finset.sum_add_distrib, ←Finset.mul_sum, ←Nat.cast_sum,hsum,hsumH]
end Lower6960.FarSummitRescueGeometry
end
end Merged_R6960RescueGeometryRates
end Z6969Source2534
section Z7000FarGeo0
set_option autoImplicit true
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Lower6960.FarSummitRescueGeometry
open Finset
open K1 (p)
open P1_7_4 (Mass dotQ weightedBill)
open scoped Classical BigOperators
def degreeRates:List (List ℕ):=
 [[86967573,85874933,75835430,86604738,93487988,99823668,40261069,39958295,56030396,55337786,105041654,170456376,99016697,115173257,128387595,115173257,152037587],[94698021,96459448,82762883,94698021,93857839,103936848,41953415,37166232,50904493,51504245,93926109,154330624,115173257,135587029,150708626,118956263,170456376],[69138485,68052075,63949645,61759589,58375502,58375502,52610022,42473728,65656972,80403986,89721957,76246004,133679236,116327109,103537126,128423899,162169553],[60028961,59864688,61254222,61345900,58375502,62805786,58375502,58350051,57508443,69859204,70072466,76812623,202924226,170456376,202924226,146945168,192954028]]
def heightRates:List (List ℕ):=
 [[4913522,4983307,5672089,4936696,4559866,4261556,10870038,10955182,7751909,7847673,4033587,2395068,4298189,3655293,3257978,3655293,2724450],[4494236,4414275,5182066,4494236,4539806,4074838,10422365,11793786,8554366,8452888,4536103,2683444,3655293,3083364,2748216,3541549,2395068],[6241184,6347078,6767522,7008965,7427932,7427932,8265790,10292370,6580533,5332723,4764129,5641590,3128353,3620600,4092983,3256887,2543261],[7223225,7243563,7071532,7060182,7427932,6893627,7427932,7431448,7547716,6170934,6152704,5599500,1973958,2395068,1973958,2815517,2103272]]
def degreeRate(rect:Fin 4)(i:ℕ):ℕ:=(degreeRates.getD rect.val []).getD i 0
def heightRate(rect:Fin 4)(i:ℕ):ℕ:=(heightRates.getD rect.val []).getD i 0
private theorem curveUnit_le_nat(g:ℕ)(hg:0<g):
  curveUnit g≤(((2*g-1)*418717+8:ℕ):ℚ):=by
 have h1:(1:ℚ)+2*density*endpointDegree≤(418717:ℚ):=by
  norm_num[density,endpointDegree]
 have h2:rho endpointDegree≤(8:ℚ):=by
  norm_num[rho,endpointDegree]
 have hpos:(0:ℚ)≤(2*(g:ℚ)-1):=by
  have:(1:ℚ)≤(g:ℚ):=by exact_mod_cast hg
  linarith
 have hm:(2*(g:ℚ)-1)*(1+2*density*endpointDegree)≤(2*(g:ℚ)-1)*418717:=
  mul_le_mul_of_nonneg_left h1 hpos
 have hcast:(((2*g-1)*418717+8:ℕ):ℚ)=(2*(g:ℚ)-1)*418717+8:=by
  have hge:1≤2*g:=by omega
  push_cast [Nat.cast_sub hge]
  ring
 rw[hcast]
 unfold curveUnit
 linarith
def heightCheckNat(a r:ℕ):Bool:=
 (List.range 80).all fun i=>
  let g:=i+1
  decide ((p+1-a*g)*((2*g-1)*418717+8)≤r*(p+1))
theorem height_of_checkNat(a r:ℕ)(hc:heightCheckNat a r=true)(g:ℕ)(pos:0<g)(small:g≤80):
  max 0 (1-(a:ℚ)*g/((p+1:ℕ):ℚ))*curveUnit g≤(r:ℚ):=by
 have hp_pos:(0:ℚ)<((p+1:ℕ):ℚ):=by positivity
 by_cases hle:p+1≤a*g
 · have hsub:1-(a:ℚ)*g/((p+1:ℕ):ℚ)≤0:=by
    rw[sub_nonpos,one_le_div hp_pos]
    exact_mod_cast hle
   rw[max_eq_left hsub,zero_mul]
   exact Nat.cast_nonneg r
 · have hlt:a*g<p+1:=by omega
   have hmem:g-1∈List.range 80:=List.mem_range.mpr (by omega)
   have hnat:=of_decide_eq_true (List.all_eq_true.mp hc (g-1) hmem)
   rw[Nat.sub_add_cancel (by omega:1≤g)] at hnat
   have h1:1-(a:ℚ)*g/((p+1:ℕ):ℚ)=((p+1-a*g:ℕ):ℚ)/((p+1:ℕ):ℚ):=by
    rw[Nat.cast_sub hlt.le,sub_div,div_self hp_pos.ne']
    push_cast
    rfl
   have hnonneg:(0:ℚ)≤((p+1-a*g:ℕ):ℚ)/((p+1:ℕ):ℚ):=by positivity
   rw[h1,max_eq_right hnonneg]
   calc
    ((p+1-a*g:ℕ):ℚ)/((p+1:ℕ):ℚ)*curveUnit g
     ≤ ((p+1-a*g:ℕ):ℚ)/((p+1:ℕ):ℚ)*(((2*g-1)*418717+8:ℕ):ℚ):=
      mul_le_mul_of_nonneg_left (curveUnit_le_nat g pos) hnonneg
    _=(((p+1-a*g)*((2*g-1)*418717+8):ℕ):ℚ)/((p+1:ℕ):ℚ):=by
      push_cast;ring
    _≤((r*(p+1):ℕ):ℚ)/((p+1:ℕ):ℚ):=
      div_le_div_of_nonneg_right (by exact_mod_cast hnat) hp_pos.le
    _=(r:ℚ):=by rw[Nat.cast_mul,mul_div_cancel_right₀ _ hp_pos.ne']
private theorem running_eq_table(v:ℕ→Mass)(T:List Mass)
  (h0:∀k,T.getD 0 (fun _=>0) k=0)
  (hstep:∀i:ℕ,i+1<T.length→ ∀k,
   max (T.getD i (fun _=>0) k) (v i k)=T.getD (i+1) (fun _=>0) k):
  ∀i<T.length, ∀k,P1_7_4.running v i k=T.getD i (fun _=>0) k:=by
 intro i
 induction i with
 | zero=>intro _ k;exact(h0 k).symm
 | succ i ih=>
  intro hi k
  change max (P1_7_4.running v i k) (v i k)=T.getD (i+1) (fun _=>0) k
  rw[ih (by omega) k]
  exact hstep i hi k
private theorem weightedBill_eq_of_tables(n:ℕ)(v hist:ℕ→Mass)(R H:List Mass)
  (hR:∀i≤n, ∀k,P1_7_4.running v i k=R.getD i (fun _=>0) k)
  (hH:∀i<n, ∀k,hist i k=H.getD i (fun _=>0) k):
  weightedBill n v hist =
   ∑i∈range n,dotQ (fun k=>R.getD (i+1) (fun _=>0) k-R.getD i (fun _=>0) k)
    (H.getD i (fun _=>0)):=by
 unfold weightedBill
 refine sum_congr rfl fun i hi=> ?_
 have hlt:i<n:=mem_range.mp hi
 unfold dotQ
 refine sum_congr rfl fun k _=> ?_
 dsimp only
 rw[hR (i+1) (by omega) k,hR i (by omega) k,hH i hlt k]
private def rescueHistTables:List (List Mass):=[
[![762,20450,42364,79688],
![(865:ℚ)/2,(24895:ℚ)/2,25725,48590],
![(865:ℚ)/2,(24895:ℚ)/2,25725,48590],
![388,(24895:ℚ)/2,25725,48590],
![(905:ℚ)/3,(30494:ℚ)/3,20904,39816],
![(997:ℚ)/5,(45753:ℚ)/5,(93394:ℚ)/5,(180212:ℚ)/5],
![183,(53779:ℚ)/7,(109994:ℚ)/7,(211532:ℚ)/7],
![(1378:ℚ)/11,(53779:ℚ)/7,(109994:ℚ)/7,(211532:ℚ)/7],
![(1219:ℚ)/10,(53779:ℚ)/7,(109994:ℚ)/7,(211532:ℚ)/7],
![(1434:ℚ)/13,(53779:ℚ)/7,(109994:ℚ)/7,(211532:ℚ)/7],
![(439:ℚ)/4,(53779:ℚ)/7,(109994:ℚ)/7,(211532:ℚ)/7],
![(595:ℚ)/6,(53779:ℚ)/7,(109994:ℚ)/7,(211532:ℚ)/7],
![(2635:ℚ)/28,(53779:ℚ)/7,(109994:ℚ)/7,(211532:ℚ)/7],
![(2635:ℚ)/28,(15755:ℚ)/3,(292214:ℚ)/27,(554620:ℚ)/27],
![(2635:ℚ)/28,(180466:ℚ)/35,(371296:ℚ)/35,(100968:ℚ)/5],
![(2635:ℚ)/28,(208993:ℚ)/41,(429654:ℚ)/41,(819044:ℚ)/41],
![(2635:ℚ)/28,(208993:ℚ)/41,(429654:ℚ)/41,(819044:ℚ)/41]],
[![762,26698,81944,1279356],
![(865:ℚ)/2,(31693:ℚ)/2,47878,779727],
![(865:ℚ)/2,(31693:ℚ)/2,47878,779727],
![388,(30857:ℚ)/2,45326,779727],
![(905:ℚ)/3,(36809:ℚ)/3,(107236:ℚ)/3,636610],
![(997:ℚ)/5,(50473:ℚ)/5,(137762:ℚ)/5,(2872194:ℚ)/5],
![183,8686,24158,482820],
![(1378:ℚ)/11,8686,24158,482820],
![(1219:ℚ)/10,8686,24158,482820],
![(1434:ℚ)/13,8686,24158,482820],
![(439:ℚ)/4,8686,24158,482820],
![(595:ℚ)/6,8686,24158,482820],
![(2635:ℚ)/28,8686,24158,482820],
![(2635:ℚ)/28,(175286:ℚ)/27,(518740:ℚ)/27,(2965456:ℚ)/9],
![(2635:ℚ)/28,(218906:ℚ)/35,(127982:ℚ)/7,(11337456:ℚ)/35],
![(2635:ℚ)/28,(251099:ℚ)/41,(729724:ℚ)/41,(13148850:ℚ)/41],
![(2635:ℚ)/28,(251099:ℚ)/41,(729724:ℚ)/41,(13148850:ℚ)/41]],
[![1062,30022,101677,969595],
![(1217:ℚ)/2,17549,58604,(1169855:ℚ)/2],
![(1217:ℚ)/2,17549,58604,(1169855:ℚ)/2],
![(1217:ℚ)/2,17549,58604,(1169855:ℚ)/2],
![(1414:ℚ)/3,(41059:ℚ)/3,(136429:ℚ)/3,460105],
![(1728:ℚ)/5,(51573:ℚ)/5,(168108:ℚ)/5,360876],
![(2057:ℚ)/7,8915,(201125:ℚ)/7,(2233800:ℚ)/7],
![(2718:ℚ)/11,(84500:ℚ)/11,(267760:ℚ)/11,(3122050:ℚ)/11],
![(383:ℚ)/2,(84500:ℚ)/11,(212273:ℚ)/10,(3122050:ℚ)/11],
![(2195:ℚ)/13,(84500:ℚ)/11,(275023:ℚ)/13,(3122050:ℚ)/11],
![(2195:ℚ)/13,(109899:ℚ)/16,(320869:ℚ)/16,(3122050:ℚ)/11],
![(2195:ℚ)/13,(53243:ℚ)/8,(320869:ℚ)/16,(6005165:ℚ)/24],
![(2143:ℚ)/14,(53243:ℚ)/8,(512971:ℚ)/28,(6005165:ℚ)/24],
![(2143:ℚ)/14,(19955:ℚ)/3,(512971:ℚ)/28,(2198525:ℚ)/9],
![(2143:ℚ)/14,(219764:ℚ)/35,(512971:ℚ)/28,(2198525:ℚ)/9],
![(5751:ℚ)/41,(219764:ℚ)/35,(512971:ℚ)/28,(2198525:ℚ)/9],
![(5751:ℚ)/41,(219764:ℚ)/35,(512971:ℚ)/28,(2198525:ℚ)/9]],
[![1422,20541,120855,799110],
![(1615:ℚ)/2,11872,70039,469716],
![(1615:ℚ)/2,11872,70039,469716],
![(1451:ℚ)/2,10973,64955,445224],
![565,(25777:ℚ)/3,(152437:ℚ)/3,349778],
![(1872:ℚ)/5,(30347:ℚ)/5,36199,(1302366:ℚ)/5],
![343,(38364:ℚ)/7,32670,(1629576:ℚ)/7],
![(2583:ℚ)/11,(46930:ℚ)/11,(285610:ℚ)/11,(2194296:ℚ)/11],
![(2269:ℚ)/10,4265,(285610:ℚ)/11,(2194296:ℚ)/11],
![(2689:ℚ)/13,(52421:ℚ)/13,(322175:ℚ)/13,197058],
![(3291:ℚ)/16,(62351:ℚ)/16,(381857:ℚ)/16,(1497795:ℚ)/8],
![(1485:ℚ)/8,(87893:ℚ)/24,(541931:ℚ)/24,(721799:ℚ)/4],
![(4915:ℚ)/28,(49641:ℚ)/14,(153990:ℚ)/7,177489],
![(4915:ℚ)/28,(49641:ℚ)/14,(153990:ℚ)/7,177489],
![(4915:ℚ)/28,(49641:ℚ)/14,(153990:ℚ)/7,177489],
![(4915:ℚ)/28,(49641:ℚ)/14,(153990:ℚ)/7,(7207512:ℚ)/41],
![(4915:ℚ)/28,(49641:ℚ)/14,(153990:ℚ)/7,(7207512:ℚ)/41]]]
private def rescueHistTable(rect:Fin 4):List Mass:=rescueHistTables.getD rect.val []
private theorem rescueHist_zero(rect:Fin 4)(k:Fin 4):
  history rect 0 k=(rescueHistTable rect).getD 0 (fun _=>0) k:=by
 fin_cases rect<;>fin_cases k<;>decide+kernel
private theorem rescueHist_step(rect:Fin 4)(i:Fin 16)(k:Fin 4):
  let j:Fin 17:=⟨i.val+1,by have:=i.isLt;omega⟩
  min ((rescueHistTable rect).getD i.val (fun _=>0) k)
    ((K1_14_2_2_4.pairCap (primeShape rect) (FarSummitRescueSource.bank rect j).shape k:ℚ) /
     (FarSummitRescueSource.reserve j+1)) =
   (rescueHistTable rect).getD (i.val+1) (fun _=>0) k:=by
 fin_cases rect<;>fin_cases i<;>fin_cases k<;>decide+kernel
private theorem history_eq_table(rect:Fin 4){i:ℕ}(hi:i<17)(k:Fin 4):
  history rect i k=(rescueHistTable rect).getD i (fun _=>0) k:=by
 induction i with
 | zero=>exact rescueHist_zero rect k
 | succ i ih=>
  simp only[history,dite_eq_left hi]
  rw[ih (by omega)]
  exact rescueHist_step rect ⟨i,by omega⟩ k
private def seedRunTables:List (List Mass):=[
[![0,0,0,0],
![24295,565,150,0],
![24453,578,154,0],
![24752,578,154,0],
![29862,589,158,0],
![45053,647,175,0],
![52883,833,224,0],
![116724,896,241,0],
![116724,896,241,0],
![225266,932,251,0],
![225266,1142,307,0],
![392886,1550,415,0],
![490551,1723,456,0],
![490551,2941,785,0],
![490551,3534,943,0],
![490551,3975,1058,0],
![490551,3975,1058,0],
![550000,3975,1058,0]],
[![0,0,0,0],
![19993,565,150,0],
![20102,578,154,0],
![20327,578,154,0],
![24485,589,158,0],
![36823,647,175,0],
![43330,833,224,0],
![95557,896,241,0],
![95557,896,241,0],
![184277,932,251,0],
![184277,1142,307,0],
![322172,1550,415,0],
![403820,1723,456,0],
![403820,2941,785,0],
![403820,3534,943,0],
![403820,3975,1058,0],
![403820,3975,1058,0],
![550000,3975,1058,0]],
[![0,0,0,0],
![13763,966,251,0],
![13963,1019,265,0],
![14255,1083,282,0],
![16239,1122,292,0],
![21228,1371,357,0],
![26280,1632,425,0],
![36730,2156,562,0],
![49498,2156,562,0],
![88448,2156,562,0],
![88448,2482,645,0],
![88448,4020,1048,0],
![148661,4020,1048,0],
![148661,4596,1200,0],
![148661,5284,1379,0],
![347195,5284,1379,0],
![347195,5819,1533,0],
![550000,5819,1533,0]],
[![0,0,0,0],
![12044,565,150,0],
![12189,578,154,0],
![12189,578,154,0],
![13453,589,158,0],
![16697,647,175,0],
![20892,833,224,0],
![28132,896,241,0],
![28132,896,241,0],
![32843,932,251,0],
![38405,1142,307,0],
![55523,1550,415,0],
![63714,1723,456,0],
![65472,2941,785,0],
![80870,3534,943,0],
![92404,3975,1058,0],
![92404,3975,1058,0],
![550000,3975,1058,0]]]
private def seedRunTable(rect:Fin 4):List Mass:=seedRunTables.getD rect.val []
private theorem seedRun_zero(rect:Fin 4)(k:Fin 4):
  (seedRunTable rect).getD 0 (fun _=>0) k=0:=by
 fin_cases rect<;>fin_cases k<;>decide+kernel
private theorem seedRun_step(rect:Fin 4)(i:Fin 17)(k:Fin 4):
  max ((seedRunTable rect).getD i.val (fun _=>0) k) (cutWeight rect 0 i.val k) =
   (seedRunTable rect).getD (i.val+1) (fun _=>0) k:=by
 fin_cases rect<;>fin_cases i<;>fin_cases k<;>decide+kernel
private theorem seedRun_len(rect:Fin 4):(seedRunTable rect).length=18:=by
 fin_cases rect<;>decide
private def seedLimitVals:List ℚ:=[(75994875443:ℚ)/540,(196121624131:ℚ)/1260,(2226870653205959:ℚ)/9849840,(10930090329343:ℚ)/60060]
private def seedLimitVal(rect:Fin 4):ℚ:=seedLimitVals.getD rect.val 0
private theorem seedLimit_eq_val(rect:Fin 4):seedLimit rect=seedLimitVal rect:=by
 have hR:∀i≤17, ∀k,P1_7_4.running (cutWeight rect 0) i k=(seedRunTable rect).getD i (fun _=>0) k:=by
  intro i hi k
  have hlen:=seedRun_len rect
  exact running_eq_table (cutWeight rect 0) (seedRunTable rect) (seedRun_zero rect)
   (fun j hj=>seedRun_step rect ⟨j,by omega⟩) i (by omega) k
 have hbill:=weightedBill_eq_of_tables 17 (cutWeight rect 0) (history rect)
  (seedRunTable rect) (rescueHistTable rect) hR (fun i hi k=>history_eq_table rect hi k)
 change weightedBill 17 (cutWeight rect 0) (history rect)=seedLimitVal rect
 rw[hbill]
 fin_cases rect<;>decide+kernel
private theorem checked_rates(rect:Fin 4)(i:Fin 17):
  p+1≤81*degreeRate rect i.val ∧
  min (seedLimit rect) (dotQ (cutWeight rect 0 i.val) (history rect i.val))≤(degreeRate rect i.val:ℚ) ∧
  heightCheckNat (degreeRate rect i.val) (heightRate rect i.val)=true:=by
 have hhist:dotQ (cutWeight rect 0 i.val) (history rect i.val) =
   dotQ (cutWeight rect 0 i.val) ((rescueHistTable rect).getD i.val (fun _=>0)):=by
  unfold dotQ
  refine sum_congr rfl fun k _=> ?_
  rw[history_eq_table rect i.isLt k]
 rw[seedLimit_eq_val rect,hhist]
 fin_cases rect<;>fin_cases i<;>decide+kernel
theorem rate_spec(rect:Fin 4){i:ℕ}(hi:i<17):
  RateOK (degreeRate rect i) (heightRate rect i) ∧
   min (seedLimit rect) (dotQ (cutWeight rect 0 i) (history rect i))≤degreeRate rect i:=by
 obtain⟨base,degree,height⟩:=checked_rates rect ⟨i,hi⟩
 have hbase:((p+1:ℕ):ℚ)/81≤(degreeRate rect i:ℚ):=by
  rw[div_le_iff₀ (by norm_num:(0:ℚ)<81)]
  have hq:((p+1:ℕ):ℚ)≤((81*degreeRate rect i:ℕ):ℚ):=by exact_mod_cast base
  push_cast at hq ⊢;linarith
 exact⟨⟨hbase,Nat.cast_nonneg _,fun g hp hg=>height_of_checkNat _ _ height g hp hg⟩,degree⟩
def lambda:ℚ:=((262144:ℚ)/178305)*endpointDegree
def mu:ℚ:=((262144-endpointDegree:ℕ):ℚ)/(178305-endpointDegree:ℕ)
def rankB(rect:Fin 4):ℕ:=initialCap rect 2+2
def rankJ(rect:Fin 4):ℕ:=initialCap rect 1+1
def tau:ℚ:=49/100
def pivot(rect:Fin 4):ℚ:=min (47843/5) (tau*rankB rect)
def rankWeight(rect:Fin 4):Mass:=
 ![0,4*lambda*rankB rect*tau+mu-4*lambda*pivot rect,
  4*lambda*rankJ rect*(1-tau)+rankB rect,0]
def rankRound(rect:Fin 4):ℚ:=
 rankWeight rect 1+2*rankWeight rect 2+2*lambda*pivot rect^2+1
def lossWeight(rect:Fin 4)(i:ℕ):Mass:=
 fun k=>(degreeRate rect i:ℚ)*cutWeight rect 0 i k+(heightRate rect i:ℚ)*cutWeight rect 1 i k
def lossLimit(rect:Fin 4):ℚ:=
 weightedBill 18 (beforeCuts (rankWeight rect) (lossWeight rect))
  (beforeCuts (initialMass rect) (history rect))+seedLimit rect+rankRound rect
def rescueFee(rect:Fin 4):ℕ:=
 (lossLimit rect).ceil.toNat+(pointLimit rect).ceil.toNat+initialSeedLimit rect+initialCap rect 0
private def lossRunTables:List (List Mass):=[
[![0,0,0,0],
![0,(rankWeight 0 1),(rankWeight 0 2),0],
![2112877186035,168510695735,13045135950,737028300],
![2112877186035,171492517345,13224739682,767429278],
![2112877186035,178768274508,13224739682,767429278],
![2586190686156,198429806634,13683548604,779997968],
![4211914323364,265922371134,16360397900,797976550],
![5278975034844,308516981392,22360501632,954588544],
![5278975034844,1304868233336,22360501632,2619679158],
![5278975034844,1304868233336,22360501632,2619679158],
![12621743185336,1798461861866,22360501632,2619679158],
![12621743185336,1798461861866,22360501632,2619679158],
![41269395273444,1798461861866,43592286410,2619679158],
![83617545703176,1798461861866,77728107456,2619679158],
![83617545703176,1798461861866,77728107456,3374078365],
![83617545703176,1798461861866,108608381351,3446941299],
![83617545703176,1798461861866,135834075510,3446941299],
![83617545703176,1798461861866,135834075510,3446941299],
![83620672850000,1914574375619,135834075510,3446941299]],
[![0,0,0,0],
![0,(rankWeight 1 1),(rankWeight 1 2),0],
![1893297533853,143357642213,14204703150,674135400],
![1939027823696,144489316994,14854754992,679798350],
![1939027823696,147213874380,14854754992,699578910],
![2318681044185,165818502829,14962287318,710089288],
![3456127205497,227895298171,16425121825,794466050],
![4503583623840,263142124924,23281853952,912763712],
![4503583623840,1033520192145,23281853952,2511789965],
![4503583623840,1126022578356,23281853952,2511789965],
![9380527256561,1623815890858,23281853952,2511789965],
![9380527256561,1623815890858,23281853952,2595036616],
![30260362388748,1623815890858,38979335235,2595036616],
![62321792583680,1623815890858,70374764544,2595036616],
![62321792583680,1623815890858,90411006745,2869405005],
![62321792583680,1623815890858,127858568347,2907612252],
![62321792583680,1623815890858,159449726308,2907612528],
![62321792583680,1623815890858,159449726308,2907612528],
![93751006800000,1783826501112,159449726308,2907612528]],
[![0,0,0,0],
![0,(rankWeight 2 1),(rankWeight 2 2),0],
![951552969055,152685191902,17353759735,1566537184],
![951552969055,157969314539,18033799875,1681975670],
![951552969055,165728491645,18033799890,1908441204],
![1002913965771,183112841493,18033799988,2046617780],
![1239195156456,237712953738,20840054214,2651771724],
![1534108192560,290474872224,24809588350,3156871100],
![1932366108060,417029674132,29566832364,4645373980],
![2102364588544,574011796820,29566832364,4645373980],
![5807227859456,696409428008,29742608316,4645373980],
![5807227859456,696409428008,51860570970,4645373980],
![6338766540093,697263216861,94028610936,4992807192],
![11334807200644,1097997070594,94028610936,4992807192],
![11334807200644,1097997070594,160415083200,4992807192],
![11929228700841,1097997070594,160415083311,4992807400],
![35947572461570,1893710212875,160415083311,4992807400],
![35947572461570,1893710212875,196873837167,4992807771],
![89193254150000,1893710212875,196873837167,4992807771]],
[![0,0,0,0],
![0,(rankWeight 3 1),(rankWeight 3 2),0],
![722988806284,120912884865,9004344150,1083483750],
![729690682032,122893579071,9219161952,1115508702],
![729690682032,122893579071,9219161952,1115508702],
![825286392700,131113363546,9692652200,1115508756],
![974695756894,161793130398,10215712850,1299888100],
![1312138481112,196338875022,14068496064,1544172448],
![1642219622264,261267032816,14068496064,1790131612],
![1642219622264,261267032816,14068496064,1790131612],
![1888749793449,301487505464,14434619193,1894476716],
![2682942729620,316773931238,21446775628,1894476738],
![3890633529718,450228906492,29080073390,2553372160],
![4894039461822,489114692429,35026556088,2553372160],
![13285854924672,726039126842,159295517410,2553372160],
![13784807127120,796081981944,160740362568,2553372160],
![18751010179304,989025413382,214693831108,2553372160],
![18751010179304,989025413382,214693831108,2553372160],
![106124715400000,1684914774636,214693831108,2553372160]]]
private def lossRunTable(rect:Fin 4):List Mass:=lossRunTables.getD rect.val []
private def pointRunTables:List (List Mass):=[
[![0,0,0,0],
![0,0,24295,715],
![0,0,24453,732],
![0,0,24752,732],
![0,0,29862,747],
![0,0,45053,822],
![0,0,52883,1057],
![0,0,116724,1137],
![0,0,116724,1137],
![0,0,225266,1183],
![0,0,225266,1449],
![0,0,392886,1965],
![0,0,490551,2179],
![0,0,490551,3726],
![0,0,490551,4477],
![0,0,490551,5033],
![0,0,490551,5033],
![0,0,550000,5033]],
[![0,0,0,0],
![0,0,19993,715],
![0,0,20102,732],
![0,0,20327,732],
![0,0,24485,747],
![0,0,36823,822],
![0,0,43330,1057],
![0,0,95557,1137],
![0,0,95557,1137],
![0,0,184277,1183],
![0,0,184277,1449],
![0,0,322172,1965],
![0,0,403820,2179],
![0,0,403820,3726],
![0,0,403820,4477],
![0,0,403820,5033],
![0,0,403820,5033],
![0,0,550000,5033]],
[![0,0,0,0],
![0,0,13763,1217],
![0,0,13963,1284],
![0,0,14255,1365],
![0,0,16239,1414],
![0,0,21228,1728],
![0,0,26280,2057],
![0,0,36730,2718],
![0,0,49498,2718],
![0,0,88448,2718],
![0,0,88448,3127],
![0,0,88448,5068],
![0,0,148661,5068],
![0,0,148661,5796],
![0,0,148661,6663],
![0,0,347195,6663],
![0,0,347195,7352],
![0,0,550000,7352]],
[![0,0,0,0],
![0,0,12044,715],
![0,0,12189,732],
![0,0,12189,732],
![0,0,13453,747],
![0,0,16697,822],
![0,0,20892,1057],
![0,0,28132,1137],
![0,0,28132,1137],
![0,0,32843,1183],
![0,0,38405,1449],
![0,0,55523,1965],
![0,0,63714,2179],
![0,0,65472,3726],
![0,0,80870,4477],
![0,0,92404,5033],
![0,0,92404,5033],
![0,0,550000,5033]]]
private def pointRunTable(rect:Fin 4):List Mass:=pointRunTables.getD rect.val []
private theorem lossRun_zero(rect:Fin 4)(k:Fin 4):
  (lossRunTable rect).getD 0 (fun _=>0) k=0:=by
 fin_cases rect<;>fin_cases k<;>decide+kernel
private theorem lossRun_step(rect:Fin 4)(i:Fin 18)(k:Fin 4):
  max ((lossRunTable rect).getD i.val (fun _=>0) k)
   (beforeCuts (rankWeight rect) (lossWeight rect) i.val k) =
   (lossRunTable rect).getD (i.val+1) (fun _=>0) k:=by
 fin_cases rect<;>fin_cases i<;>fin_cases k<;>decide+kernel
private theorem lossRun_len(rect:Fin 4):(lossRunTable rect).length=19:=by
 fin_cases rect<;>decide
private theorem pointRun_zero(rect:Fin 4)(k:Fin 4):
  (pointRunTable rect).getD 0 (fun _=>0) k=0:=by
 fin_cases rect<;>fin_cases k<;>decide+kernel
private theorem pointRun_step(rect:Fin 4)(i:Fin 17)(k:Fin 4):
  max ((pointRunTable rect).getD i.val (fun _=>0) k) (cutWeight rect 2 i.val k) =
   (pointRunTable rect).getD (i.val+1) (fun _=>0) k:=by
 fin_cases rect<;>fin_cases i<;>fin_cases k<;>decide+kernel
private theorem pointRun_len(rect:Fin 4):(pointRunTable rect).length=18:=by
 fin_cases rect<;>decide
private theorem lossLimit_eq_fast(rect:Fin 4):
  lossLimit rect =
   (∑i∈range 18,
    dotQ (fun k=>(lossRunTable rect).getD (i+1) (fun _=>0) k-(lossRunTable rect).getD i (fun _=>0) k)
     (((initialMass rect) :: rescueHistTable rect).getD i (fun _=>0))) +
   seedLimitVal rect+rankRound rect:=by
 unfold lossLimit
 have hR:∀i≤18, ∀k,
   P1_7_4.running (beforeCuts (rankWeight rect) (lossWeight rect)) i k =
    (lossRunTable rect).getD i (fun _=>0) k:=by
  intro i hi k
  have hlen:=lossRun_len rect
  exact running_eq_table _ (lossRunTable rect) (lossRun_zero rect)
   (fun j hj=>lossRun_step rect ⟨j,by omega⟩) i (by omega) k
 have hH:∀i<18, ∀k,
   beforeCuts (initialMass rect) (history rect) i k =
    ((initialMass rect) :: rescueHistTable rect).getD i (fun _=>0) k:=by
  intro i hi k
  cases i with
  | zero=>rfl
  | succ j=>exact history_eq_table rect (by omega) k
 rw[weightedBill_eq_of_tables 18 _ _ (lossRunTable rect) ((initialMass rect) :: rescueHistTable rect) hR hH,
   seedLimit_eq_val rect]
private theorem pointLimit_eq_fast(rect:Fin 4):
  pointLimit rect =
   ∑i∈range 17,
    dotQ (fun k=>(pointRunTable rect).getD (i+1) (fun _=>0) k-(pointRunTable rect).getD i (fun _=>0) k)
     (initialMass rect):=by
 unfold pointLimit weightedBill
 have hR:∀i≤17, ∀k,
   P1_7_4.running (cutWeight rect 2) i k=(pointRunTable rect).getD i (fun _=>0) k:=by
  intro i hi k
  have hlen:=pointRun_len rect
  exact running_eq_table _ (pointRunTable rect) (pointRun_zero rect)
   (fun j hj=>pointRun_step rect ⟨j,by omega⟩) i (by omega) k
 refine sum_congr rfl fun i hi=> ?_
 have hlt:i<17:=mem_range.mp hi
 unfold dotQ
 refine sum_congr rfl fun k _=> ?_
 dsimp only
 rw[hR (i+1) (by omega) k,hR i (by omega) k]
theorem rescue_fee_bound(rect:Fin 4):rescueFee rect≤41000000000000000:=by
 unfold rescueFee
 rw[lossLimit_eq_fast rect,pointLimit_eq_fast rect]
 fin_cases rect<;>decide+kernel
theorem rank_guard(rect:Fin 4):
  rankB rect<p∧0≤rankWeight rect 1∧0≤rankWeight rect 2:=by
 fin_cases rect<;>decide+kernel
end Lower6960.FarSummitRescueGeometry
end
end Z7000FarGeo0
section Z7000FarGeo1
set_option autoImplicit true
section Merged_R6960RescueGeometryFee
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.FarSummitRescueGeometry
open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (Ambient ODE)
open K1_14_2_2 (mass mass_mono ODECaps)
open K1_14_3 (Surface Parent)
open P1_7_4 (ODEGuard Mass massQ dotQ dotQ_mono_mass massQ_mono dotQ_scale_add)
open P1_7_4_3 (mix)
open HighCore82268JointRank (fixed_fee_linear)
open Lower6960.FarSummitRescueGeometry (persistentTotal persistentTop siteRatio density)
open scoped Classical BigOperators
def Initial.rankMarks{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {G Q₀:Jet}{rect:Fin 4}(ini:Initial F G Q₀ rect):Finset K:=
 Γ.filter (fun γ=>∃J∈ini.rankExit,OnMark F J γ)
theorem fixedFee_eq(B J:ℕ):
  fixedFee B J=(mix B J (mu+2*lambda*(B-1:ℕ))
   (min (mu+2*lambda*(B-1:ℕ)) (lambda*(2*J-1:ℕ)))).ceil.toNat+B^2:=by
 have he:2*density*(endpointDegree:ℚ)=2*lambda:=by unfold lambda density;ring
 have hl:density*(endpointDegree:ℚ)=lambda:=rfl
 have hm:siteRatio endpointDegree=mu:=rfl
 unfold fixedFee persistentTop persistentTotal
 rw[he,hl,hm]
theorem Initial.rank_count{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {G Q₀:Jet}{rect:Fin 4}(ini:Initial F G Q₀ rect)(hi:M.E.natDegree≤11330):
  (ini.rankMarks.card:ℚ)≤dotQ (rankWeight rect) (massQ ini.rankExit)+rankRound rect:=by
 let S:=ini.rankExit
 let B:=max 2 (mass S 2)
 let J:=max 1 (min (mass S 1) B)
 obtain⟨E,caps,roots⟩:=ini.rank_ode
 have mass_cap (k:Fin 4):mass S k≤ initialCap rect k:=
  (mass_mono (subset_union_left:S⊆ini.rankExit∪ini.parents) k).trans (ini.fits k)
 have hBm:B≤mass S 2+2:=max_le (by omega) (by omega)
 have hJm:J≤mass S 1+1:=max_le (by omega) ((min_le_left _ _).trans (by omega))
 have hB:B≤rankB rect:=hBm.trans (Nat.add_le_add_right (mass_cap 2) 2)
 have hJ:J≤rankJ rect:=hJm.trans (Nat.add_le_add_right (mass_cap 1) 1)
 have hB2:2≤B:=le_max_left _ _
 have hJ1:1≤J:=le_max_left _ _
 have hJB:J≤B:=max_le (by omega) (min_le_right _ _)
 have degree:E.natDegree≤B:=by
  have top:E.coeff E.natDegree≠0:=by
   rw[Polynomial.coeff_natDegree]
   exact Polynomial.leadingCoeff_ne_zero.mpr caps.1
  have hn:(E.coeff E.natDegree).coeff (E.coeff E.natDegree).natDegree≠0:=by
   rw[Polynomial.coeff_natDegree]
   exact Polynomial.leadingCoeff_ne_zero.mpr top
  exact(Nat.le_add_left _ _).trans ((caps.2.2 _ _ hn).trans (le_max_right _ _))
 have ocaps:ODECaps E B J:=⟨caps.1,(le_min caps.2.1 degree).trans (le_max_right _ _),
  fun j i hz=>(caps.2.2 j i hz).trans (le_max_right _ _)⟩
 obtain⟨small,cJ,cB⟩:=rank_guard rect
 have guard:ODEGuard B J:=⟨hB2,hJ1,hJB,hB.trans_lt small⟩
 have count:ini.rankMarks.card≤fixedFee B J:=
  fixed_count F hi guard E ocaps (filter_subset _ _)
   (fun γ mem=>roots γ (mem_filter.mp mem).1 (mem_filter.mp mem).2)
 have lin:=fixed_fee_linear lambda mu tau (pivot rect) Kq Kq
  Kq Kq hJB hB hJ
 have fee:(fixedFee B J:ℚ) ≤
   rankWeight rect 1*J+rankWeight rect 2*B+2*lambda*pivot rect^2+1:=by
  rw[fixedFee_eq]
  exact lin
 have hJq:(J:ℚ)≤(mass S 1:ℚ)+1:=by exact_mod_cast hJm
 have hBq:(B:ℚ)≤(mass S 2:ℚ)+2:=by exact_mod_cast hBm
 have hjfee:=mul_le_mul_of_nonneg_left hJq cJ
 have hbfee:=mul_le_mul_of_nonneg_left hBq cB
 have hdot:dotQ (rankWeight rect) (massQ ini.rankExit) =
   rankWeight rect 1*(mass S 1:ℚ)+rankWeight rect 2*(mass S 2:ℚ):=by
  simp[dotQ,rankWeight,massQ,Fin.sum_univ_succ,S]
 refine(Nat.cast_le.mpr count).trans (fee.trans ?_)
 rw[hdot,rankRound]
 linarith only[hjfee,hbfee]
private theorem card_round{a:ℕ}{q:ℚ}(bound:(a:ℚ)≤q):a≤q.ceil.toNat:=by
 have ceil_cast:(q.ceil:ℚ)≤(q.ceil.toNat:ℚ):=by exact_mod_cast Int.self_le_toNat q.ceil
 exact_mod_cast bound.trans (Rat.le_ceil.trans ceil_cast)
theorem CutBooks.curve_bin_count{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:PoleData M.E.natDegree}{Crt:CRTLift D}{G:Jet}{R:Run F Crt G}
  (C:CutBooks R)(hiM:M.E.natDegree≤11330){i:ℕ}(hi:i<17):
  ((curveMarks F (C.cover i)).card:ℚ)≤
   dotQ (lossWeight R.rect i) (massQ (R.lost i))+((C.cover i).cost 0:ℚ):=by
 have global:((C.cover i).cost 0:ℚ)≤seedLimit R.rect:=
  (single_le_sum (fun j _=>Nat.cast_nonneg (α:=ℚ) ((C.cover j).cost 0))
   (mem_range.mpr hi)).trans C.seed_bill
 have localCap:((C.cover i).cost 0:ℚ)≤ dotQ (cutWeight R.rect 0 i) (history R.rect i):=
  (C.costQ hi 0).trans (dotQ_mono_mass (fun _=>Nat.cast_nonneg _)
   (fun k=>(massQ_mono sdiff_subset k).trans (R.live_history hi k)))
 have prime:(C.cover i).cost 0<p:=by exact_mod_cast global.trans_lt (seed_limit_small R.rect)
 obtain⟨ok,degree⟩:=rate_spec R.rect hi
 have count:=rated_curve_count F (curve_tariff F hiM) ok (C.cover i)
  global ((min_le_min le_rfl localCap).trans degree) prime
 calc
  _≤(degreeRate R.rect i:ℚ)*((C.cover i).cost 0:ℚ) +
     (heightRate R.rect i:ℚ)*((C.cover i).cost 1:ℚ)+((C.cover i).cost 0:ℚ):=count
  _≤(degreeRate R.rect i:ℚ)*dotQ (cutWeight R.rect 0 i) (massQ (R.lost i)) +
     (heightRate R.rect i:ℚ)*dotQ (cutWeight R.rect 1 i) (massQ (R.lost i)) +
     ((C.cover i).cost 0:ℚ):=
   add_le_add (add_le_add (mul_le_mul_of_nonneg_left (C.costQ hi 0) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (C.costQ hi 1) (Nat.cast_nonneg _))) le_rfl
  _=_:=by rw[dotQ_scale_add];rfl
def CutBooks.lossMarks{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:PoleData M.E.natDegree}{Crt:CRTLift D}{G:Jet}{R:Run F Crt G}(C:CutBooks R):
  Finset K:=R.initial.rankMarks ∪ (range 17).biUnion (fun i=>curveMarks F (C.cover i))
theorem CutBooks.loss_count{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:PoleData M.E.natDegree}{Crt:CRTLift D}{G:Jet}{R:Run F Crt G}
  (C:CutBooks R)(hi:M.E.natDegree≤11330):C.lossMarks.card≤(lossLimit R.rect).ceil.toNat:=by
 apply card_round
 have cum:(C.lossMarks.card:ℚ)≤(R.initial.rankMarks.card:ℚ) +
   ∑i∈range 17,((curveMarks F (C.cover i)).card:ℚ):=by
  exact_mod_cast (show C.lossMarks.card≤R.initial.rankMarks.card +
   ∑i∈range 17,(curveMarks F (C.cover i)).card from
    (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
 have sum_cuts:=sum_le_sum (fun _ mem=>C.curve_bin_count hi (mem_range.mp mem))
  (s:=range 17)
 rw[sum_add_distrib] at sum_cuts
 have both:=add_le_add (R.initial.rank_count hi) sum_cuts
 have joint:=R.joint_bill (rankWeight R.rect) (lossWeight R.rect)
 have seed:=C.seed_bill
 have total:=cum.trans both
 unfold lossLimit
 linarith only[total,joint,seed]
def CutBooks.paid{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:PoleData M.E.natDegree}{Crt:CRTLift D}{G:Jet}{R:Run F Crt G}(C:CutBooks R):
  Finset K:=((C.lossMarks ∪ C.pointMarks) ∪ R.initial.seedMarks) ∪ R.initial.ordinateMarks
theorem CutBooks.paid_count{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:PoleData M.E.natDegree}{Crt:CRTLift D}{G:Jet}{R:Run F Crt G}
  (C:CutBooks R)(hi:M.E.natDegree≤11330):C.paid.card≤rescueFee R.rect:=by
 have h1:=card_union_le ((C.lossMarks∪C.pointMarks)∪R.initial.seedMarks) R.initial.ordinateMarks
 have h2:=card_union_le (C.lossMarks∪C.pointMarks) R.initial.seedMarks
 have h3:=card_union_le C.lossMarks C.pointMarks
 have rate:=C.loss_count hi
 have points:=card_round C.point_bill
 have seeds:=R.initial.seed_count
 have ordinates:=R.initial.ordinate_count
 unfold rescueFee CutBooks.paid
 omega
theorem exceptional_prefix{u deleted}{M:Model u deleted} {Γ}(F:Family M Γ)
  {D:PoleData M.E.natDegree}(Crt:CRTLift D)
  (lo:5527≤M.E.natDegree)(hi:M.E.natDegree≤11330)
  (noPole:∀j i,(D.block j).eval (nodeL i)≠0)
  (residues:∀γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
  {G:Jet}(common:PrefixRows.Common
   (evaluated Crt (word M) FarSummitHelperSource.helperBank.shape (FarSummitHelperSource.helperCutoff M.E.natDegree)) G):
  ∃(paid:Finset K) (S:Finset Surface),
   paid.card≤41000000000000000 ∧
   (∀q∈S,Parent q∧SurfacePass Crt (word M) q) ∧
   ∀γ∈Γ,jetAt G (M.label γ) (F.scalar γ)=0→γ∈paid∨ ∃q∈S,OnSurface F q γ:=by
 classical
 by_cases small:K1_14_2_2_2_1.jetDegree G≤1∧K1_14_2_2_2_1.seedDegree G≤19
 · let T:=Γ.filter (fun γ=>jetAt G (M.label γ) (F.scalar γ)=0)
   have sub:T⊆Γ:=Finset.filter_subset _ _
   have words:RetainedShortening.Word 178305 142401 M.word F.scalar T:=by
    refine⟨F.distinct.mono sub,?_,?_⟩
    · intro γ hγ
      rcases (F.mark γ (sub hγ)).scalar_degree with zero|degree
      · simp[zero]
      · change ((F.scalar γ).natDegree:ℤ)≤131071+M.overhead at degree
        unfold P1.ModelAt.overhead at degree
        omega
    · intro γ hγ
      let mark:=F.mark γ (sub hγ)
      exact⟨mark.bad.support,mark.bad.agreement,mark.scalar_hits⟩
   have ng:=(FarSummitHelperSource.helper_common_caps Crt (word M) lo (by omega)
    common.1 common.2.2.1 common.2.1 common.2.2.2).1
   have priced:=Lower6960.ShortOde.pivot_jet_count (a:=178305) (d:=142401) (u:=19)
    Dp Dp Dp words M.label (label_injective M) small.1 ng small.2
    (fun _ hγ=>(Finset.mem_filter.mp hγ).2)
   refine⟨T,∅,priced.trans Lower6960.ShortOde.pivot_price,?_,?_⟩
   · simp
   · intro γ hγ zero
     exact Or.inl (Finset.mem_filter.mpr ⟨hγ,zero⟩)
 obtain⟨R,C,S,geom,cover⟩:=inventory F Crt lo (by omega) noPole residues common small
 refine⟨C.paid,S,(C.paid_count (by omega)).trans (rescue_fee_bound R.rect),geom,?_⟩
 intro γ hγ zero
 rcases cover γ hγ zero with seed | ordinate | rank | point | ⟨i,hi,curve,mem,on⟩ | retained
 · exact Or.inl (mem_union_left _ (mem_union_right _ seed))
 · exact Or.inl (mem_union_right _ ordinate)
 · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_filter.mpr ⟨hγ,rank⟩)))))
 · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _ point)))
 · have cuts:γ∈(range 17).biUnion (fun i=>curveMarks F (C.cover i)):=
    mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_curveMarks (F:=F) hγ mem on⟩
   exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ cuts))))
 · exact Or.inr retained
end Lower6960.FarSummitRescueGeometry
end
end Merged_R6960RescueGeometryFee
end Z7000FarGeo1
end
