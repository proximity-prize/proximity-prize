import ProximityPrize.SubmissionBinaryLower.KeyLookup68
import ProximityPrize.SubmissionBinaryLower.WeightedQuadraticK6410
import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import ProximityPrize.SubmissionBinaryLower.QuotRows67
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
structure Weights where
 ua:ℕ
 vg:ℕ
 vh1:ℕ
 vh2:ℕ
 vlcg:ℕ
 vlch1:ℕ
 vlch2:ℕ
 vrf0:ℕ
structure Plan where
 lo:ℚ
 hi:ℚ
 d:ℕ
 knee:ℕ
 d2:ℕ
 dg:ℕ
 d1:ℕ
 ds:ℕ
 mode:ℕ
 W:ℕ
 WFhi:ℕ
 T:ℕ
 scale:ℕ
 offset:ℕ
 delta:ℚ
 dual:Weights
def rankFee (d a k:ℕ):ℕ:=
 uun (mult 24 d a k) 8-uun (mult 24 d a k-k) 6
lemma rankFee_eq (d a k:ℕ):
  rankFee d a k=rankKerD (mult 24 d a k) 8-rankKerD (mult 24 d a k-k) 6:=by
 simp only[rankFee,u8M]
def fit (b:Bool)(a:ℕ):=if b then a else 0
def Shape (c a b ds mode:ℕ):Prop:=
 (0<a/\a<=12/\2*(a/2)=a) /\ (0<ds/\ds<=14)/\mode≠3/\a<=c/\a<=b
def rfOrder (p:Plan)(k r:ℕ):ℕ:=
 if p.ds+3<=k then 2*p.dg*k+p.ds*r-p.ds*p.dg
 else uja p.mode p.dg p.ds k r
private lemma uBFv (p:Plan)(a:Shape p.d2 p.dg p.d1 p.ds p.mode):
  (0<p.dg/\p.dg<=12/\2*(p.dg/2)=p.dg) /\
  (0<p.ds/\p.ds<=14)/\p.mode≠3/\p.dg<=p.d2/\p.dg<=p.d1:=by
 exact a
private lemma rfOrder_eq (p:Plan)(a:Shape p.d2 p.dg p.d1 p.ds p.mode)(k r:ℕ):
  rfOrder p k r=uja p.mode p.dg p.ds k r:=by obtain ⟨hg,hs,hm,_,_⟩:=uBFv p a;unfold rfOrder;split_ifs with hk;{exact (uAXg _ _ _ _ _ hg.1 hs.1 hg.2.2 (fun e=> (hm e).elim) hk).symm};{rfl}
def rhs (p:Plan)(k r:ℕ)(a:Bool):ℕ:=
 p.dual.vg*fit a r+p.dual.vh1*fit a (2*k-1-r)+p.dual.vh2*fit a (2*k-2-r)+
  p.dual.vlcg*ul8.charge p.d2 p.dg p.d1 r+
  p.dual.vlch1*(2*k-1-r-(p.d1-p.dg))+
  p.dual.vlch2*(2*k-2-r-(p.d2-p.dg))+
  p.dual.vrf0*rfOrder p k r
def point (p:Plan)(k r:ℕ)(a:Bool):Prop:=
 p.scale*rankFee p.d p.knee k+576*fit a p.dual.ua<=p.offset+576*rhs p k r a
instance (p:Plan) (k r:ℕ) (hit:Bool):Decidable (point p k r hit):=
 inferInstanceAs (Decidable (_<=_))
def checkPoints (p:Plan):Bool:=(List.range 25).all fun k=>
 (List.range (2*k+1)).all fun r=> decide (point p k r false) && decide (point p k r true)
private lemma uAuv (d a k:ℕ)(b:2<=a/\a<=24)(h:24<=k):rankFee d a k=rankKerD (24-d) 8:=by
 rw[rankFee_eq];unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le ((Nat.sub_le _ _).trans h)]
 simp[rankKerD]
lemma uC7Z (p:Plan)(l:2<=p.knee/\p.knee<=24)(q:Shape p.d2 p.dg p.d1 p.ds p.mode)(m:checkPoints p=true)(k r:ℕ)(v:r<=2*k)(f:Bool):point p k r f:=by
 obtain ⟨hdg,hds,_,_,_⟩:=uBFv p q
 have j (a b:ℕ) (ha:a<=24) (hb:b<=2*a):point p a b f:=by
  have h:=(List.all_eq_true.mp m) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp ((List.all_eq_true.mp h) b (List.mem_range.mpr (by omega)))
  cases f
  .exact of_decide_eq_true e.1
  .exact of_decide_eq_true e.2
 by_cases hk:k<=24
 .exact j k r hk v
 .let c:=min r 48
  have i:c<= r:=min_le_left _ _;have o:c<=48:=min_le_right _ _;have s:2*24-1-c<=2*k-1-r:=by dsimp[c];omega
  have t:2*24-2-c<=2*k-2-r:=by dsimp[c];omega
  have w:ul8.charge p.d2 p.dg p.d1 c <=
    ul8.charge p.d2 p.dg p.d1 r:=by
   have h:=ul8.uArc p.d2 p.dg p.d1 c r (r-c)
    i rfl (by dsimp[c];omega)
   omega
  have x:2*24-1-c-(p.d1-p.dg)<=2*k-1-r-(p.d1-p.dg):=by dsimp[c];omega
  have y:2*24-2-c-(p.d2-p.dg)<=2*k-2-r-(p.d2-p.dg):=by dsimp[c];omega
  have al:rfOrder p 24 c<=rfOrder p k r:=by
   simp only[rfOrder,if_pos (show p.ds+3<=24 by omega),
    if_pos (show p.ds+3<=k by omega)]
   exact Nat.sub_le_sub_right (Nat.add_le_add
    (Nat.mul_le_mul_left (2*p.dg) (by omega))
    (Nat.mul_le_mul_left p.ds i)) _
  have g {a b:ℕ} (h:a<= b):fit f a<= fit f b:=by cases f<;>simp[fit,h]
  have n:rhs p 24 c f<= rhs p k r f:=by
   unfold rhs
   gcongr
   .exact g i
   .exact g s
   .exact g t
  have h:=j 24 c le_rfl (by exact o)
  unfold point at h ⊢;rw[uAuv p.d p.knee k l (by omega),<-uAuv p.d p.knee 24 l le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ n) _)
noncomputable def allBelow (f:ℕ->Bool)(n:ℕ):Bool:=Nat.rec true (fun k acc=>acc && f k) n
lemma uAo3 (f:ℕ->Bool)(n:ℕ):allBelow f n=(List.range n).all f:=by
 induction n with
 | zero=> rfl
 | succ n ih=>
  show (allBelow f n && f n)=_
  rw[List.range_succ,List.all_append,ih];simp
noncomputable def rhsFast (p:Plan)(k r:ℕ)(a:Bool):ℕ:=
 Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
  (Nat.mul p.dual.vg (fit a r)) (Nat.mul p.dual.vh1 (fit a (2*k-1-r))))
  (Nat.mul p.dual.vh2 (fit a (2*k-2-r))))
  (Nat.mul p.dual.vlcg (ul8.charge p.d2 p.dg p.d1 r)))
  (Nat.mul p.dual.vlch1 (2*k-1-r-(p.d1-p.dg))))
  (Nat.mul p.dual.vlch2 (2*k-2-r-(p.d2-p.dg))))
  (Nat.mul p.dual.vrf0 (rfOrder p k r))
private lemma uDbE (a b c d:ℕ) :
    c*b + a*d - 2*(a*c) <= utt a b c d:=by
 unfold utt
 by_cases e : (a == 0) = true
 . have:a = 0:=by simpa using e
   simp[this]
 by_cases f : (c == 0) = true
 . have:c = 0:=by simpa using f
   rw[if_neg e,if_pos f];simp[this]
 . rw[if_neg e,if_neg f]
   dsimp only
   have cap (v w:ℕ) :
       2 * min (a*c) v + min (a*c - min (a*c) v) w <= 2*(a*c):=by
    have g:=min_le_left (a*c) v;have h:=min_le_left (a*c - min (a*c) v) w;omega
   exact Nat.sub_le_sub_left (cap _ _) _
private lemma uDHt (p:Plan)(k r:ℕ)(a : 2*(p.dg/2) = p.dg)(c:p.mode ≠ 3)(b : 0 < k) :
    2*p.dg*k + p.ds*r - p.ds*p.dg <= rfOrder p k r:=by
 have x:p.dg/2 * (4*k+4) = 2*p.dg*k + 2*p.dg:=by
  calc
   _ = 2*(2*(p.dg/2))*k + 2*(2*(p.dg/2)):=by ring
   _ = _:=by rw[a]
 have y : 2*(p.ds*(p.dg/2)) = p.ds*p.dg:=by
  rw[mul_left_comm,a]
 have bound:=uDbE p.ds (4*k+4) (p.dg/2) r
 rw[x,y] at bound
 have v : 2*p.dg*k + p.ds*r - p.ds*p.dg <=
     utt p.ds (4*k+4) (p.dg/2) r - 2*p.dg:=by omega
 unfold rfOrder
 split
 . exact le_rfl
 . unfold uja
   rw[if_neg (by simpa using b.ne'),if_neg (by simpa using c)]
   split
   . exact v.trans (le_max_left _ _)
   . exact v
private noncomputable def both67 (p:Plan)(k:ℕ)(g:Bool -> ℕ) : Bool :=
 decide (Nat.add (Nat.mul p.scale (rankFee p.d p.knee k)) (Nat.mul 576 (fit false p.dual.ua)) <=
   Nat.add p.offset (Nat.mul 576 (g false))) &&
 decide (Nat.add (Nat.mul p.scale (rankFee p.d p.knee k)) (Nat.mul 576 (fit true p.dual.ua)) <=
   Nat.add p.offset (Nat.mul 576 (g true)))
private lemma uAp4 (p:Plan)(k:ℕ)(g:Bool -> ℕ)(h:both67 p k g = true)(b:Bool) :
    p.scale*rankFee p.d p.knee k + 576*fit b p.dual.ua <= p.offset + 576*g b:=by have a:=(Bool.and_eq_true _ _).mp h;cases b;{exact of_decide_eq_true a.1};{exact of_decide_eq_true a.2}
structure Support68 where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
def uARe (p:Plan)(f:Bool)(u:Support68) : Bool :=
  decide (u.a <= fit f p.dual.vh1 /\ u.b <= fit f p.dual.vh2 /\
    u.c <= p.dual.vlch1 /\ u.d <= p.dual.vlch2 /\ u.e <= p.dual.vlcg /\
    u.a + u.b + u.c + u.d <= fit f p.dual.vg + u.e + p.dual.vrf0 * p.ds)
def uhy (p:Plan)(u:Support68)(k:ℕ) : ℕ :=
  2*k*(u.a + u.b + u.c + u.d + p.dual.vrf0*p.dg) -
    (u.a + 2*u.b + u.c*(1+(p.d1-p.dg)) + u.d*(2+(p.d2-p.dg)) +
     u.e*p.dg + p.dual.vrf0*p.ds*p.dg)
private lemma uAUL (n r d:ℕ) {m w:ℕ}(h:m <= w) :
    m*n <= w*(n-d-r) + m*d + m*r:=by
  calc
    _ <= m*(n-d-r+d+r):=Nat.mul_le_mul_left _ (by omega)
    _ = m*(n-d-r) + m*d + m*r:=by rw[Nat.mul_add,Nat.mul_add]
    _ <= _:=Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _
private lemma uBOq (p:Plan)(f:Bool)(u:Support68)(k r:ℕ)(v : 2*(p.dg/2) = p.dg)(y:p.mode ≠ 3)(m:uARe p f u = true) :
    uhy p u k <= rhs p k r f:=by
  by_cases h0:k = 0
  . subst k
    simp[uhy]
  unfold uARe at m
  obtain ⟨ha,hb,hc,hd,he',bal⟩:=of_decide_eq_true m
  have o:=uAUL (2*k) r 1 ha
  have q:=uAUL (2*k) r 2 hb
  have j:=uAUL (2*k) r (1+(p.d1-p.dg)) hc
  have l:=uAUL (2*k) r (2+(p.d2-p.dg)) hd
  rw[show 2*k-(1+(p.d1-p.dg))-r = 2*k-1-r-(p.d1-p.dg) by omega] at j
  rw[show 2*k-(2+(p.d2-p.dg))-r = 2*k-2-r-(p.d2-p.dg) by omega] at l
  have t:r-p.dg <= ul8.charge p.d2 p.dg p.d1 r:=by
    unfold ul8.charge
    split_ifs
    . exact le_max_left _ _
    . exact le_rfl
  have x:u.e*r <= p.dual.vlcg * ul8.charge p.d2 p.dg p.d1 r + u.e*p.dg:=by
    calc
      _ <= u.e*(r-p.dg+p.dg):=Nat.mul_le_mul_left _ (by omega)
      _ <= _:=by
        rw[Nat.mul_add]
        exact Nat.add_le_add_right (Nat.mul_le_mul he' t) _
  have hr:=Nat.mul_le_mul_left p.dual.vrf0
    (Nat.sub_le_iff_le_add.mp (uDHt p k r v y (Nat.pos_of_ne_zero h0)))
  have s:=Nat.mul_le_mul_right r bal
  have n:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add o q) (Nat.add_le_add j l))
    (Nat.add_le_add (Nat.add_le_add x hr) s)
  have i (w z:ℕ) : w * fit f z = fit f w * z:=by cases f <;> simp[fit]
  let g:=u.e*r + p.dual.vrf0*p.ds*r + (u.a+u.b+u.c+u.d)*r
  unfold uhy
  apply Nat.sub_le_iff_le_add.mpr
  suffices h :
      2*k*(u.a+u.b+u.c+u.d+p.dual.vrf0*p.dg) + g <=
      rhs p k r f + (u.a + 2*u.b + u.c*(1+(p.d1-p.dg)) + u.d*(2+(p.d2-p.dg)) +
       u.e*p.dg + p.dual.vrf0*p.ds*p.dg) + g from Nat.le_of_add_le_add_right h
  unfold rhs
  rw[i,i,i]
  exact le_trans (le_of_eq (by dsimp only[g];ring) : _ <= _) (le_trans n (le_of_eq (by dsimp only[g];ring)))
noncomputable def row68 (p:Plan)(x y:Support68)(k:ℕ) : Bool :=
  (decide (p.scale*rankFee p.d p.knee k <= p.offset + 576*uhy p x k) &&
   decide (p.scale*rankFee p.d p.knee k + 576*p.dual.ua <= p.offset + 576*uhy p y k)) ||
  allBelow (fun r=>both67 p k (rhsFast p k r)) (2*k+1)
lemma ub8 (p:Plan)(x y:Support68)(h : ((decide (2*(p.dg/2) = p.dg /\ p.mode ≠ 3) && uARe p false x &&
       uARe p true y) && allBelow (row68 p x y) 25) = true) :
    checkPoints p = true:=by
  obtain ⟨h,rows⟩:=(Bool.and_eq_true _ _).mp h;obtain ⟨h,hy⟩:=(Bool.and_eq_true _ _).mp h;obtain ⟨h,hx⟩:=(Bool.and_eq_true _ _).mp h;obtain ⟨he,hm⟩:=of_decide_eq_true h;rw[uAo3] at rows;unfold checkPoints;apply List.all_eq_true.mpr;intro k hk;have row:=List.all_eq_true.mp rows k hk;unfold row68 at row;apply List.all_eq_true.mpr;intro r hr;apply (Bool.and_eq_true _ _).mpr;rcases (Bool.or_eq_true _ _).mp row with line | exactRow
  . obtain ⟨h₁,h₂⟩:=(Bool.and_eq_true _ _).mp line
    have a:=(of_decide_eq_true h₁).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 576 (uBOq p false x k r he hm hx)) p.offset)
    have b:=(of_decide_eq_true h₂).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 576 (uBOq p true y k r he hm hy)) p.offset)
    constructor
    . apply decide_eq_true
      simpa only[point,fit,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.add_zero] using a
    . exact decide_eq_true b
  . rw[uAo3] at exactRow
    have h:=List.all_eq_true.mp exactRow r hr;exact ⟨decide_eq_true (uAp4 _ _ _ h false),decide_eq_true (uAp4 _ _ _ h true)⟩
def rawLinear (p:Plan)(c g:ℚ):ℚ:=
 -(p.dual.ua:ℚ)*A+
 p.dual.vg*(g*wY)+p.dual.vh1*((c-1-g)*wY+1)+p.dual.vh2*((c-2-g)*wY+2)+
 p.dual.vlcg*((g-p.dg)*wY)+
 p.dual.vlch1*((c-1-g-((p.d1-p.dg:ℕ):ℚ))*wY+1)+
 p.dual.vlch2*((c-2-g-((p.d2-p.dg:ℕ):ℚ))*wY+2)+
 p.dual.vrf0*(((p.dg*(c-p.ds)+p.ds*g))*wY)
def objective (p:Plan)(c g:ℚ):ℚ:=
 p.delta+(p.offset:ℚ)/(576*p.scale)+rawLinear p c g/((N:ℚ)*p.scale)
def top (d a b:ℕ)(c:ℚ):ℚ:=
 max (a:ℚ) (c-((max (2+(d-a)) (1+(b-a)):ℕ):ℚ)+2/(wY:ℚ))
def quotient (p:Plan)(c:ℚ):ℚ:=uwN.vquotLbQ p.W 2 24 8 c
def Corners (p:Plan):Prop:=
 objective p p.lo (p.dg:ℚ)< quotient p p.lo/\objective p p.lo (top p.d2 p.dg p.d1 p.lo)< quotient p p.lo /\
 objective p p.hi (p.dg:ℚ)< quotient p p.hi/\objective p p.hi (top p.d2 p.dg p.d1 p.hi)< quotient p p.hi
private lemma affine (p:Plan)(x y a b t:ℚ):
  objective p ((1-t)*x+t*y) ((1-t)*a+t*b)=(1-t)*objective p x a+t*objective p y b:=by unfold objective rawLinear;ring
lemma between {a b c d t:ℚ}(f:0<= t)(g:t<=1)(e:a< c)(j:b< d):
  (1-t)*a+t*b<(1-t)*c+t*d:=by by_cases h:t=0;{simpa [h] using e};have i:0< t:=lt_of_le_of_ne f (Ne.symm h);have l:=mul_lt_mul_of_pos_left j i;have k:=mul_le_mul_of_nonneg_left e.le (sub_nonneg.mpr g);linarith
lemma trapezoid (p:Plan)(e:Corners p)(j:p.lo< p.hi)(c g:ℚ)(k:p.lo<= c)(i:c<= p.hi)(m:(p.dg:ℚ)<= g)(s:g<= top p.d2 p.dg p.d1 c):
  objective p c g< quotient p c:=by
 let t:=(c-p.lo)/(p.hi-p.lo);have f:0< p.hi-p.lo:=sub_pos.mpr j;have b:0<= t:=div_nonneg (sub_nonneg.mpr k) f.le;have d:t<=1:=(div_le_one f).mpr (sub_le_sub_right i _);have h:c=(1-t)*p.lo+t*p.hi:=by dsimp[t];field_simp[f.ne'];ring
 let sh:ℚ:=((max (2+(p.d2-p.dg)) (1+(p.d1-p.dg)):ℕ):ℚ);let a:=(1-t)*top p.d2 p.dg p.d1 p.lo+t*top p.d2 p.dg p.d1 p.hi
 have n:(p.dg:ℚ)<= a:=by
  have l:=mul_le_mul_of_nonneg_left (le_max_left ((p.dg:ℚ):ℚ) (p.lo-sh+2/wY)) (sub_nonneg.mpr d);have r:=mul_le_mul_of_nonneg_left (le_max_left ((p.dg:ℚ):ℚ) (p.hi-sh+2/wY)) b;change (1-t)*(p.dg:ℚ)<=(1-t)*top p.d2 p.dg p.d1 p.lo at l;change t*(p.dg:ℚ)<= t*top p.d2 p.dg p.d1 p.hi at r;dsimp only[a];nlinarith only[l,r]
 have mc:g<= a:=by
  refine s.trans (max_le n ?_);have l:=mul_le_mul_of_nonneg_left (le_max_right ((p.dg:ℚ):ℚ) (p.lo-sh+2/wY)) (sub_nonneg.mpr d);have r:=mul_le_mul_of_nonneg_left (le_max_right ((p.dg:ℚ):ℚ) (p.hi-sh+2/wY)) b;change _<=(1-t)*top p.d2 p.dg p.d1 p.lo at l;change _<= t*top p.d2 p.dg p.d1 p.hi at r;rw[h];dsimp only[a,sh] at l r ⊢;nlinarith only[l,r]
 have sec:(1-t)*quotient p p.lo+t*quotient p p.hi<= quotient p c:=
  uwN.u9G p.W 2 24 8 (by decide) k i j
 have o:objective p c (p.dg:ℚ)< quotient p c:=by
  have ax:=affine p p.lo p.hi (p.dg:ℚ) (p.dg:ℚ) t;rw[<-h,show (1-t)*((p.dg:ℚ):ℚ)+t*(p.dg:ℚ)=(p.dg:ℚ) by ring] at ax
  rw[ax];exact (between b d e.1 e.2.2.1).trans_le sec
 have cap:objective p c a< quotient p c:=by
  have ax:=affine p p.lo p.hi (top p.d2 p.dg p.d1 p.lo) (top p.d2 p.dg p.d1 p.hi) t;rw[<-h] at ax;change objective p c a=_ at ax;rw[ax];exact (between b d e.2.1 e.2.2.2).trans_le sec
 by_cases z:(p.dg:ℚ)=a
 .have q:g=(p.dg:ℚ):=le_antisymm (mc.trans z.symm.le) m
  rwa[q]
 .have pos:0< a-(p.dg:ℚ):=sub_pos.mpr (lt_of_le_of_ne n z)
  let u:=(g-(p.dg:ℚ))/(a-(p.dg:ℚ));have u₀:0<= u:=div_nonneg (sub_nonneg.mpr m) pos.le;have u₁:u<=1:=(div_le_one pos).mpr (sub_le_sub_right mc _);have ge:g=(1-u)*(p.dg:ℚ)+u*a:=by dsimp[u];field_simp[pos.ne'];ring
  have ax:=affine p c c (p.dg:ℚ) a u;rw[show (1-u)*c+u*c=c by ring,<-ge] at ax
  rw[ax,<-show (1-u)*quotient p c+u*quotient p c=quotient p c by ring]
  exact between u₀ u₁ o cap
structure Profile {I:Type*} [Fintype I] (d2 dg d1 ds mode:ℕ) (k r:I->ℕ) (S:Finset I) (c g:ℚ):Prop where
 rcap: ∀ i,r i<=2*k i
 many:A<= S.card
 gFit:(∑ i∈S,(r i:ℚ))<= g*wY
 h1Fit:(∑ i∈S,((2*k i-1-r i:ℕ):ℚ))<=(c-1-g)*wY+1
 h2Fit:(∑ i∈S,((2*k i-2-r i:ℕ):ℚ))<=(c-2-g)*wY+2
 gLead:(∑ i,((ul8.charge d2 dg d1 (r i):ℕ):ℚ))<=(g-dg)*wY
 h1Lead:(∑ i,((2*k i-1-r i-(d1-dg):ℕ):ℚ))<=(c-1-g-((d1-dg:ℕ):ℚ))*wY+1
 h2Lead:(∑ i,((2*k i-2-r i-(d2-dg):ℕ):ℚ))<=(c-2-g-((d2-dg:ℕ):ℚ))*wY+2
 rf:(∑ i,(uja mode dg ds (k i) (r i):ℚ))<=((dg*(c-ds)+ds*g))*wY
lemma sum_fit_eq {I:Type*} [Fintype I] [DecidableEq I](S:Finset I)(f:I->ℕ):
  (∑ i,fit (decide (i∈S)) (f i))=∑ i∈S,f i:=by rw[show S=Finset.univ.filter (·∈S) by ext i;simp,Finset.sum_filter];simp[fit]
lemma spatial {I:Type*} [Fintype I] [DecidableEq I](n:Fintype.card I=N)(p:Plan)(l:2<=p.knee/\p.knee<=24)(b:Shape p.d2 p.dg p.d1 p.ds p.mode)(e:checkPoints p=true)(z:Corners p)(q:p.lo< p.hi)(scale:0< p.scale)(k r:I->ℕ)(S:Finset I)(c g:ℚ)(w:p.lo<= c)(o:c<= p.hi)(x:(p.dg:ℚ)<= g)(y:g<= top p.d2 p.dg p.d1 c)(h:Profile p.d2 p.dg p.d1 p.ds p.mode k r S c g):
  p.delta+(∑ i,(rankFee p.d p.knee (k i):ℚ))/((N:ℚ)*576)< quotient p c:=by
 classical
 let v:=p.dual;let u (i:I):=rhs p (k i) (r i) (decide (i∈S))
 have a:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:I) _=>
  uC7Z p l b e (k i) (r i) (h.rcap i) (decide (i∈S)))
 change (∑ i,(p.scale*rankFee p.d p.knee (k i)+576*fit (decide (i∈S)) v.ua))<=
  (∑ i,(p.offset+576*u i)) at a
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at a
 have pq:(p.scale:ℚ)*(∑ i,(rankFee p.d p.knee (k i):ℚ))+576*(S.card:ℚ)*v.ua<=
   (N:ℚ)*p.offset+576*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show p.scale*(∑ i,rankFee p.d p.knee (k i))+576*S.card*v.ua<= N*p.offset+576*(∑ i,u i) by
   simpa only[mul_assoc] using a)
 have m:(∑ i,u i) =
   v.vg*(∑ i∈S,r i)+v.vh1*(∑ i∈S,(2*k i-1-r i))+v.vh2*(∑ i∈S,(2*k i-2-r i))+
   v.vlcg*(∑ i,ul8.charge p.d2 p.dg p.d1 (r i))+
   v.vlch1*(∑ i,(2*k i-1-r i-(p.d1-p.dg)))+
   v.vlch2*(∑ i,(2*k i-2-r i-(p.d2-p.dg)))+
   v.vrf0*(∑ i,uja p.mode p.dg p.ds (k i) (r i)):=by
  dsimp only[u,v,rhs];simp only[Finset.sum_add_distrib,<-Finset.mul_sum,sum_fit_eq,rfOrder_eq p b]
 have eq:=congrArg (fun n:ℕ=> (n:ℚ)) m
 push_cast at eq
 have t:(∑ i,(u i:ℚ))-(S.card:ℚ)*v.ua<= rawLinear p c g:=by
  rw[eq];change _<= rawLinear p c g;unfold rawLinear;have j:(A:ℚ)<= S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right j (Nat.cast_nonneg (α:=ℚ) v.ua);have h1:=mul_le_mul_of_nonneg_left h.gFit (Nat.cast_nonneg (α:=ℚ) v.vg);have h2:=mul_le_mul_of_nonneg_left h.h1Fit (Nat.cast_nonneg (α:=ℚ) v.vh1);have h3:=mul_le_mul_of_nonneg_left h.h2Fit (Nat.cast_nonneg (α:=ℚ) v.vh2);have h4:=mul_le_mul_of_nonneg_left h.gLead (Nat.cast_nonneg (α:=ℚ) v.vlcg);have h5:=mul_le_mul_of_nonneg_left h.h1Lead (Nat.cast_nonneg (α:=ℚ) v.vlch1);have h6:=mul_le_mul_of_nonneg_left h.h2Lead (Nat.cast_nonneg (α:=ℚ) v.vlch2);have h7:=mul_le_mul_of_nonneg_left h.rf (Nat.cast_nonneg (α:=ℚ) v.vrf0);dsimp only[v] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢;linarith only[h0,h1,h2,h3,h4,h5,h6,h7]
 have sp:(0:ℚ)< p.scale:=by exact_mod_cast scale
 have nn:(0:ℚ)< N:=by decide
 have un:(∑ i,(rankFee p.d p.knee (k i):ℚ))/((N:ℚ)*576) <=
   (p.offset:ℚ)/(576*p.scale)+rawLinear p c g/((N:ℚ)*p.scale):=by
  have raw:(p.scale:ℚ)*(∑ i,(rankFee p.d p.knee (k i):ℚ))<=(N:ℚ)*p.offset+576*rawLinear p c g:=by
   linarith only[pq,t]
  apply (div_le_iff₀ (by positivity)).mpr
  have f:=(le_div_iff₀ sp).mpr (by linarith only[raw]:
   (∑ i,(rankFee p.d p.knee (k i):ℚ))*p.scale<=(N:ℚ)*p.offset+576*rawLinear p c g)
  exact f.trans (by field_simp[sp.ne',nn.ne'];ring_nf;exact le_rfl)
 have h:=trapezoid p z q c g w o x y;unfold objective at h;linarith only[h,un]
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def loss (p:Plan):ℕ:=
 udw wY p.W 8*(p.W/(wY-1))+N*rankKerD (24+(p.knee-1)*p.d) 6*(197+8+2*(24+(p.knee-1)*p.d))
def degree (p:Plan):ℕ:=(2*p.W+8*(p.WFhi-2*(wY-1)))/wY
def height (p:Plan):ℕ:=2*p.T+8*197
structure Valid (p:Plan):Prop where
 span:p.lo< p.hi
 dcap:p.d<=24
 knee:2<=p.knee/\p.knee<=24
 shape:Shape p.d2 p.dg p.d1 p.ds p.mode
 scale:0< p.scale
 positive:0< p.delta
 upper:p.hi*wY<= p.WFhi
 space:p.WFhi<= p.W
 globalCap:p.W/(wY-1)+197<= p.T
 localCap:8+2*(24+(p.knee-1)*p.d)+197<= p.T
 cost:(loss p:ℚ)<= p.delta*N*576*p.T
 load:p.W+p.d*(p.WFhi-(wY-1))<(2*24+(2*p.knee-3)*p.d)*A
 points:checkPoints p=true
 corners:Corners p
lemma uAUF (W s:ℕ):
  gMoment wY W s<= udw wY W s*(W/(wY-1)):=by
 unfold gMoment
 rw[<-uAg0 _ _ _ (by decide)]
 calc
  (∑ e:KerDIdx wY W s,grade e.1) <= ∑ _e:KerDIdx wY W s,W/(wY-1):=
  Finset.sum_le_sum fun e _=> u7P _ _ _ (by decide) e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u3u _ _ _ (by decide),Nat.cast_id]
lemma local_cost (m s:ℕ):localMoment m s<= rankKerD m s*(s+2*m):=by
 rw[<-uAUn]
 calc
  (∑ e:LocalBasisIdx m s,localWeight e.1) <= ∑ _e:LocalBasisIdx m s,(s+2*m):=
  Finset.sum_le_sum fun e _=> uAUm _ _ e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u3v,Nat.cast_id]
private lemma rank_aux (μ k:ℕ):rankKerD (μ-k) 6<= rankKerD μ 8:=
 (u04 6 (Nat.sub_le μ k)).trans (uAHZ μ (by decide))
private lemma fee (d b k T H:ℕ)(i:d<=24)(j:H<= T)(m:H<=197):
  localSize (mult 24 d b k) 8 1 T-localSize (mult 24 d b k-k) 6 1 (T-H) <=
   (rankFee d b k:ℤ)*(T+1)+(rankKerD (24+(b-1)*d) 6:ℤ)*((197+8+2*(24+(b-1)*d):ℕ):ℤ):=by
 let μ:=mult 24 d b k;let a:=rankKerD (μ-k) 6;have μmax:μ<=24+(b-1)*d:=mult_le 24 d b k i
 have A:a<= rankKerD (24+(b-1)*d) 6:=
  u04 6 ((Nat.sub_le μ k).trans μmax)
 have L:=local_cost (μ-k) 6
 have h:localMoment (μ-k) 6+a*H<= rankKerD (24+(b-1)*d) 6*(197+8+2*(24+(b-1)*d)):=by
  have g:6+2*(μ-k)+H<=197+8+2*(24+(b-1)*d):=by omega
  have c:=Nat.mul_le_mul A g;rw[Nat.mul_add] at c;exact (Nat.add_le_add_right L _).trans c
 have e:(rankFee d b k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[rankFee_eq];exact Nat.cast_sub (rank_aux μ k)
 have f:(localMoment (μ-k) 6:ℤ)+a*H<=
   (rankKerD (24+(b-1)*d) 6:ℤ)*((197+8+2*(24+(b-1)*d):ℕ):ℤ):=by exact_mod_cast h
 have l:(0:ℤ)<= localMoment μ 8:=Int.natCast_nonneg _;change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)<=_;unfold localSize;rw[e,Nat.cast_sub j];dsimp only[a] at f ⊢;simp only[Nat.cast_one,one_mul];nlinarith only[f,l]
lemma graded {E:Type*} [Fintype E](n:Fintype.card E=N)(p:Plan)(c:Valid p)(WF H:ℕ)(h:H<= p.T)(t:H<=197)(k:E->ℕ)(j:p.delta+(∑ i,(rankFee p.d p.knee (k i):ℚ))/((N:ℚ)*576) <
   ((udw wY p.W 8:ℚ)-udw wY (p.W-WF) 6)/((N:ℚ)*576)):
  (∑ i,(localSize (mult 24 p.d p.knee (k i)) 8 1 p.T -
   localSize (mult 24 p.d p.knee (k i)-k i) 6 1 (p.T-H))) <
   sourceSize wY p.W 8 1 p.T-sourceSize wY (p.W-WF) 6 1 (p.T-H):=by
 have a:(0:ℚ)<(N:ℚ)*576:=by norm_num[N]
 have f:=mul_lt_mul_of_pos_right j a;rw[add_mul,div_mul_cancel₀ _ a.ne',div_mul_cancel₀ _ a.ne'] at f;have l:=mul_lt_mul_of_pos_right f (by positivity:(0:ℚ)< p.T+1)
 have m:=mul_le_mul_of_nonneg_left
  (show (p.T:ℚ)<= p.T+1 by linarith) (mul_nonneg c.positive.le a.le)
 have lc:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset E))=>
  fee p.d p.knee (k i) p.T H c.dcap h t)
 simp only[Finset.sum_add_distrib,<-Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at lc
 have e:(∑ i,((localSize (mult 24 p.d p.knee (k i)) 8 1 p.T -
   localSize (mult 24 p.d p.knee (k i)-k i) 6 1 (p.T-H)):ℤ):ℚ) <=
   (∑ i,(rankFee p.d p.knee (k i):ℚ))*(p.T+1)+(N:ℚ)*(rankKerD (24+(p.knee-1)*p.d) 6:ℚ)*((197+8+2*(24+(p.knee-1)*p.d):ℕ):ℚ):=by
  have g:=(Int.cast_le (R:=ℚ)).mpr lc
  push_cast at g ⊢
  nlinarith only[g]
 have r:(gMoment wY p.W 8:ℚ)<=(udw wY p.W 8:ℚ)*(p.W/(wY-1):ℕ):=by
  exact_mod_cast uAUF p.W 8
 have o:(udw wY (p.W-WF) 6:ℚ)*(p.T-H+1)<=
   (udw wY (p.W-WF) 6:ℚ)*(p.T+1):=by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith
 have q:(0:ℚ)<= gMoment wY (p.W-WF) 6:=by positivity
 have b:=c.cost;unfold loss at b
 push_cast at b
 have v:((sourceSize wY p.W 8 1 p.T-sourceSize wY (p.W-WF) 6 1 (p.T-H):ℤ):ℚ) =
   (udw wY p.W 8:ℚ)*(p.T+1)-gMoment wY p.W 8-
   ((udw wY (p.W-WF) 6:ℚ)*((p.T:ℚ)-H+1)-gMoment wY (p.W-WF) 6):=by
  unfold sourceSize
  push_cast [Nat.cast_sub h]
  ring
 apply (Int.cast_lt (R:=ℚ)).mp;rw[v]
 push_cast at e ⊢
 nlinarith only[l,m,b,e,r,o,q]
lemma from_plan {u₀ u₁:I->K}(f:Model u₀ u₁)(c:mixed 1 f.F<=197)(p:Plan)(b:Valid p)(r:I->ℕ)(S:Finset I)(g:ℚ)(lo:p.lo<=(f.WF:ℚ)/wY)(hi:(f.WF:ℚ)/wY<= p.hi)(s:(p.dg:ℚ)<= g)(t:g<= top p.d2 p.dg p.d1 ((f.WF:ℚ)/wY))(m:Profile p.d2 p.dg p.d1 p.ds p.mode f.k r S ((f.WF:ℚ)/wY) g):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<= degree p /\
   (∀ j a,((R.coeff j).coeff a).natDegree<= height p) /\
   ∀ (z:K)(P:K[X])(Az:Finset I),P.natDegree<= wY→A<= Az.card ->
    (∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0->triEval R z P=0:=by
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have h:(0:ℚ)< wY:=by decide
 have l:f.WF<= p.WFhi:=by
  exact_mod_cast ((div_le_iff₀ h).mp hi).trans b.upper
 have w:=l.trans b.space;have span:=spatial n p b.knee b.shape b.points b.corners b.span b.scale f.k r S _ g lo hi s t m
 have e:=uwN.uAQA p.W 2 24 8 f.WF (by decide) w
  (show (f.WF:ℚ)/wY*wY<= f.WF by rw[div_mul_cancel₀ _ h.ne'])
 have v:p.delta+(∑ i,(rankFee p.d p.knee (f.k i):ℚ))/((N:ℚ)*576) <
   ((udw wY p.W 8:ℚ)-udw wY (p.W-f.WF) 6)/((N:ℚ)*576):=by
  change _<=((udw wY p.W 8:ℚ)-udw wY (p.W-f.WF) 6)/((N:ℚ)*24*24) at e;rw[show (N:ℚ)*24*24=(N:ℚ)*576 by ring] at e
  exact span.trans_le e
 have ht:mixed 1 f.F<= p.T:=c.trans ((Nat.le_add_left _ _).trans b.globalCap)
 have o:p.W/(wY-1)<= p.T-mixed 1 f.F+1:=
  (Nat.le_sub_of_add_le ((Nat.add_le_add_left c _).trans b.globalCap)).trans (Nat.le_succ _)
 have q:8+2*(24+(p.knee-1)*p.d)<= p.T-mixed 1 f.F+1:=
  (Nat.le_sub_of_add_le ((Nat.add_le_add_left c _).trans b.localCap)).trans (Nat.le_succ _)
 exact ukM.uBEr f 24 8 p.d p.knee p.W p.T p.WFhi b.dcap (by decide)
  l b.space c ht o q (graded n p b f.WF _ ht c f.k v) b.load
def Priced (p:Plan):Prop:=
 max (height p:ℚ) (urM.uhQ 1 (degree p) (height p))<=0x4563918244f40000 /\
 degree p<=99950/\height p<2^192
namespace u6C
def fold (f:ℕ -> ℕ) : ℕ -> ℕ
  | 0=>0
  | n+1=>fold f n + f n
lemma fold_eq (f:ℕ -> ℕ)(n:ℕ) : fold f n = ∑ i ∈ Finset.range n,f i:=by
  induction n with
  | zero=>simp[fold]
  | succ n ih=>rw[fold,ih,Finset.sum_range_succ]
def exactAt (w W u:ℕ) : ℕ :=
  if u <= W then
    let t:=W-u;let b:=t/(2*w)
    (b+1)*(t/2+1)-w*b*(b+1)/2
  else 0
def exactCount (w W s:ℕ) : ℕ :=
  fold (fun k=>exactAt w W (k*(w-1)) +
    if k < s then exactAt w W (k*(w-1)+w) else 0) (s+1)
lemma uAEt (w W s:ℕ) : exactCount w W s = udw w W s:=by
  unfold exactCount udw;rw[fold_eq];apply Finset.sum_congr rfl;intro k hk;have h:k <= s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw[Finset.sum_range_succ,Finset.sum_range_one,Nat.add_zero k,if_pos h,
      zero_mul,add_zero,one_mul]
  rfl
def u2i (q B H:ℕ) : ℕ :=
 ((2*B-1)*H+q*1048576*B)*428085+
  1048577*(q*B+H*(1+2097149*(2*B-1)+2*(B-2097151)))
lemma uAkb (q B H L:ℕ)(c : 0 < B)(h:u2i q B H <= L*428085) :
 urM.uhQ q B H <= (L:ℚ):=by
 have a : (u2i q B H:ℚ) <= ((L*428085:ℕ) : ℚ):=by exact_mod_cast h
 have b : 1 <= 2*B:=by omega
 unfold u2i at a
 push_cast [Nat.cast_sub b] at a
 change (2*(B:ℚ)-1)*(H:ℚ) + (((1048577:ℕ):ℚ)/((428085:ℕ):ℚ)) *
     ((q:ℚ)*(B:ℚ)+(H:ℚ)*(1+(2*((1048575:ℕ):ℚ)-1)*(2*(B:ℚ)-1)+
       2*((B-2097151:ℕ):ℚ))) + (q:ℚ)*((1048576:ℕ):ℚ)*(B:ℚ) <= (L:ℚ)
 simp only[Nat.cast_ofNat];linarith only[a]
end u6C
private def uAnH (z:ℚ) : ℚ :=
  let d:ℤ:=z.den
  (udo.uAP9 wY (8-2) z.num d:ℚ) /
    ((8*(wY:ℤ)*d*d:ℤ):ℚ)
private lemma uD0L (z:ℚ) :
    uAnH z = uqX wY z (8-2):=by
  have a : 0 < (z.den:ℤ):=by exact_mod_cast z.den_pos
  unfold uAnH;dsimp only;rw[udo.uBP4 wY (8-2) (by decide) z.num _ a]
  rw[Int.cast_natCast,Rat.num_div_den]
private def quot68 (p:Plan)(c:ℚ) : ℚ :=
  ((u6C.exactCount wY p.W 8:ℚ)-uAnH ((p.W:ℚ)-c*(wY:ℚ))) /
    ((N:ℚ)*(24:ℚ)*(24:ℚ))
private lemma uDBF (p:Plan)(c:ℚ) : quot68 p c = quotient p c:=by
  simp only[quot68,uD0L,u6C.uAEt,quotient,
    uwN.vquotLbQ,Nat.cast_ofNat]
private def loss68 (p:Plan) : ℕ :=
  u6C.exactCount wY p.W 8*(p.W/(wY-1)) +
  N*uun (24+(p.knee-1)*p.d) 6*(197+8+2*(24+(p.knee-1)*p.d))
private lemma uCVv (p:Plan) : loss68 p = loss p:=by rw[loss68,loss,u6C.uAEt,u8M]
def uBPD (p:Plan) : Bool :=
  decide (p.lo < p.hi /\ p.d <= 24 /\ (2 <= p.knee /\ p.knee <= 24) /\
    ((0<p.dg /\ p.dg<=12 /\ 2*(p.dg/2)=p.dg) /\ (0<p.ds /\ p.ds<=14) /\ p.mode≠3 /\
      p.dg<=p.d2 /\ p.dg<=p.d1) /\
    0 < p.scale /\ 0 < p.delta /\ p.hi*wY <= p.WFhi /\ p.WFhi <= p.W /\
    p.W/(wY-1)+197 <= p.T /\ 8+2*(24+(p.knee-1)*p.d)+197 <= p.T /\
    (loss68 p:ℚ) <= p.delta*N*576*p.T /\
    p.W+p.d*(p.WFhi-(wY-1)) < (2*24+(2*p.knee-3)*p.d)*A /\
    (objective p p.lo (p.dg:ℚ) < quot68 p p.lo /\
     objective p p.lo (top p.d2 p.dg p.d1 p.lo) < quot68 p p.lo /\
     objective p p.hi (p.dg:ℚ) < quot68 p p.hi /\
     objective p p.hi (top p.d2 p.dg p.d1 p.hi) < quot68 p p.hi) /\
    0 < degree p /\ height p <= 0x4563918244f40000 /\
    u6C.u2i 1 (degree p) (height p) <= 0x4563918244f40000*428085 /\
    degree p <= 99950 /\ height p < 2^192)
lemma ub9 (p:Plan)(h:uBPD p = true)(a:checkPoints p = true) : Valid p /\ Priced p:=by
  unfold uBPD at h
  obtain ⟨l,d,k,s,sc,pos,up,sp,gc,lc,cost,load,corn,dpos,heightLe,price,deg,ht⟩ :=
    of_decide_eq_true h
  rw[uCVv] at cost;simp only[uDBF] at corn;refine ⟨⟨l,d,k,s,sc,pos,up,sp,gc,lc,cost,load,a,corn⟩,?_,deg,ht⟩;have v:=u6C.uAkb 1 (degree p) (height p) 0x4563918244f40000 dpos price;have q:=max_le (Nat.cast_le.mpr heightLe : (height p:ℚ) <= ((0x4563918244f40000:ℕ):ℚ)) v;simpa only[Nat.cast_ofNat] using q
def Covers (d2 dg d1 ds mode:ℕ)(l u:ℚ):Prop:=
 ∀ c:ℚ,l<= c→c<= u -> ∃ p:Plan,Valid p/\Priced p /\
  p.d2=d2/\p.dg=dg/\p.d1=d1/\p.ds=ds/\p.mode=mode/\p.lo<= c/\c<= p.hi
lemma cover_leaf (p:Plan)(b:Valid p)(a:Priced p):
  Covers p.d2 p.dg p.d1 p.ds p.mode p.lo p.hi:=
 fun _ lo hi=> ⟨p,b,a,rfl,rfl,rfl,rfl,rfl,lo,hi⟩
lemma join {b d a ds mode:ℕ} {l p u:ℚ}(f:Covers b d a ds mode l p)(e:Covers b d a ds mode p u):
  Covers b d a ds mode l u:=by intro c low high;rcases le_total c p with mid | mid;{exact f c low mid};{exact e c mid high}
lemma uCRy {c a b ds mode:ℕ} {l u:ℚ}(n:Covers c a b ds mode l u)
  {u₀ u₁:I->K}(f:Model u₀ u₁)(q:mixed 1 f.F<=197)(r:I->ℕ)(h:Finset I)(g:ℚ)(x:l<=(f.WF:ℚ)/wY)(d:(f.WF:ℚ)/wY<= u)(v:(a:ℚ)<= g)(w:g<= top c a b ((f.WF:ℚ)/wY))(o:Profile c a b ds mode f.k r h ((f.WF:ℚ)/wY) g)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(deg: ∀ z∈S,(P z).natDegree<= wY)(j: ∀ z∈S,A<=(Az z).card)(e: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)(t: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(m: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0)(s: ∀ z∈S,ufs u₀ u₁ (Az z)):
  (S.card:ℚ)<=0x4563918244f40000:=by
 obtain ⟨p,ok,price,rfl,rfl,rfl,rfl,rfl,low,high⟩:=n _ x d;obtain ⟨R,ne,rb,cap,zero⟩:=from_plan f q p ok r h g low high v w o;apply le_trans _ price.1
 exact urM.un4 u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (j z hz) (e z hz) (t z hz) (m z hz))
  j (fun z hz i d=> by simpa only[pow_one] using e z hz i d) s
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
