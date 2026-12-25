import ProximityPrize.SubmissionBinaryLower.WeightedQuadraticK6410
import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import ProximityPrize.SubmissionBinaryLower.GroupOfGridRouting6407
set_option linter.all false


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
open B6401Params
open B6401ContactKerD B6407IntSmallCerts
open B6410WeightedQuadratic (A mult mult_le)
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
def rankFee (d knee k:ℕ):ℕ:=
 rankKerDFast (mult 40 d knee k) 8-rankKerDFast (mult 40 d knee k-k) 6
theorem rankFee_eq (d knee k:ℕ):
  rankFee d knee k=rankKerD (mult 40 d knee k) 8-rankKerD (mult 40 d knee k-k) 6:=by
 simp only[rankFee,rankKerDFast_eq]
def fit (hit:Bool) (a:ℕ):=if hit then a else 0
def Shape (d2 dg d1 ds mode:ℕ):Prop:=
 (0<dg∧dg≤10∧2*(dg/2)=dg) ∧ (0<ds∧ds≤13)∧mode≠3∧dg≤d2∧dg≤d1
def rfOrder (p:Plan) (k r:ℕ):ℕ:=
 if p.ds+3≤k then 2*p.dg*k+p.ds*r-p.ds*p.dg
 else t3Vrf0Ord p.mode p.dg p.ds k r
private theorem shape_bounds (p:Plan) (shape:Shape p.d2 p.dg p.d1 p.ds p.mode):
  (0<p.dg∧p.dg≤10∧2*(p.dg/2)=p.dg) ∧
  (0<p.ds∧p.ds≤13)∧p.mode≠3∧p.dg≤p.d2∧p.dg≤p.d1:=by
 exact shape
private theorem rfOrder_eq (p:Plan) (shape:Shape p.d2 p.dg p.d1 p.ds p.mode) (k r:ℕ):
  rfOrder p k r=t3Vrf0Ord p.mode p.dg p.ds k r:=by
 obtain ⟨hg,hs,hm,_,_⟩:=shape_bounds p shape
 unfold rfOrder
 split_ifs with hk
 ·exact (t3Vrf0Ord_eq_large _ _ _ _ _ hg.1 hs.1 hg.2.2 (fun e=> (hm e).elim) hk).symm
 ·rfl
def rhs (p:Plan) (k r:ℕ) (hit:Bool):ℕ:=
 p.dual.vg*fit hit r+p.dual.vh1*fit hit (2*k-1-r)+p.dual.vh2*fit hit (2*k-2-r)+
  p.dual.vlcg*B6407ParityT3.charge p.d2 p.dg p.d1 r+
  p.dual.vlch1*(2*k-1-r-(p.d1-p.dg))+
  p.dual.vlch2*(2*k-2-r-(p.d2-p.dg))+
  p.dual.vrf0*rfOrder p k r
def point (p:Plan) (k r:ℕ) (hit:Bool):Prop:=
 p.scale*rankFee p.d p.knee k+1600*fit hit p.dual.ua≤p.offset+1600*rhs p k r hit
instance (p:Plan) (k r:ℕ) (hit:Bool):Decidable (point p k r hit):=
 inferInstanceAs (Decidable (_≤_))
def checkPoints (p:Plan):Bool:=(List.range 41).all fun k=>
 (List.range (2*k+1)).all fun r=> decide (point p k r false) && decide (point p k r true)
private theorem fee_constant (d knee k:ℕ) (hknee:2≤knee∧knee≤40)
  (h:40≤k):rankFee d knee k=rankKerD (40-d) 8:=by
 rw[rankFee_eq]
 unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le ((Nat.sub_le _ _).trans h)]
 simp[rankKerD]
theorem point_sound (p:Plan) (hknee:2≤p.knee∧p.knee≤40)
  (shape:Shape p.d2 p.dg p.d1 p.ds p.mode) (checked:checkPoints p=true)
  (k r:ℕ) (hr:r≤2*k) (hit:Bool):point p k r hit:=by
 obtain ⟨hdg,hds,_,_,_⟩:=shape_bounds p shape
 have bounded (a b:ℕ) (ha:a≤40) (hb:b≤2*a):point p a b hit:=by
  have h:=(List.all_eq_true.mp checked) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp ((List.all_eq_true.mp h) b (List.mem_range.mpr (by omega)))
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤40
 ·exact bounded k r hk hr
 ·let r₀:=min r 80
  have rle:r₀≤ r:=min_le_left _ _
  have hr₀:r₀≤80:=min_le_right _ _
  have a₁:2*40-1-r₀≤2*k-1-r:=by dsimp[r₀];omega
  have a₂:2*40-2-r₀≤2*k-2-r:=by dsimp[r₀];omega
  have a₃:B6407ParityT3.charge p.d2 p.dg p.d1 r₀ ≤
    B6407ParityT3.charge p.d2 p.dg p.d1 r:=by
   have h:=B6407ParityT3.charge_grows p.d2 p.dg p.d1 r₀ r (r-r₀)
    rle rfl (by dsimp[r₀];omega)
   omega
  have a₄:2*40-1-r₀-(p.d1-p.dg)≤2*k-1-r-(p.d1-p.dg):=by dsimp[r₀];omega
  have a₅:2*40-2-r₀-(p.d2-p.dg)≤2*k-2-r-(p.d2-p.dg):=by dsimp[r₀];omega
  have al:rfOrder p 40 r₀≤rfOrder p k r:=by
   simp only[rfOrder,if_pos (show p.ds+3≤40 by omega),
    if_pos (show p.ds+3≤k by omega)]
   exact Nat.sub_le_sub_right (Nat.add_le_add
    (Nat.mul_le_mul_left (2*p.dg) (by omega))
    (Nat.mul_le_mul_left p.ds rle)) _
  have fit_mono {a b:ℕ} (h:a≤ b):fit hit a≤ fit hit b:=by cases hit<;>simp[fit,h]
  have growth:rhs p 40 r₀ hit≤ rhs p k r hit:=by
   unfold rhs
   gcongr
   ·exact fit_mono rle
   ·exact fit_mono a₁
   ·exact fit_mono a₂
  have h:=bounded 40 r₀ le_rfl (by exact hr₀)
  unfold point at h ⊢
  rw[fee_constant p.d p.knee k hknee (by omega),←fee_constant p.d p.knee 40 hknee le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
/-! Kernel-fast restatement of `checkPoints` (verification speed only, same statement):
bare `Nat.rec` loops instead of `List.range`/`List.all`, and `Nat.add`/`Nat.mul` in the
per-point inequality.  `checkPoints_of_fast` turns one into the other. -/
noncomputable def allBelow (f:ℕ→Bool) (n:ℕ):Bool:=Nat.rec true (fun k acc=>acc && f k) n
theorem allBelow_eq (f:ℕ→Bool) (n:ℕ):allBelow f n=(List.range n).all f:=by
 induction n with
 | zero=> rfl
 | succ n ih=>
  show (allBelow f n && f n)=_
  rw[List.range_succ,List.all_append,ih]
  simp
noncomputable def rhsFast (p:Plan) (k r:ℕ) (hit:Bool):ℕ:=
 Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
  (Nat.mul p.dual.vg (fit hit r)) (Nat.mul p.dual.vh1 (fit hit (2*k-1-r))))
  (Nat.mul p.dual.vh2 (fit hit (2*k-2-r))))
  (Nat.mul p.dual.vlcg (B6407ParityT3.charge p.d2 p.dg p.d1 r)))
  (Nat.mul p.dual.vlch1 (2*k-1-r-(p.d1-p.dg))))
  (Nat.mul p.dual.vlch2 (2*k-2-r-(p.d2-p.dg))))
  (Nat.mul p.dual.vrf0 (rfOrder p k r))
noncomputable def checkPointsFast (p:Plan):Bool:=
 allBelow (fun k=> allBelow (fun r=>
  decide (Nat.add (Nat.mul p.scale (rankFee p.d p.knee k)) (Nat.mul 1600 (fit false p.dual.ua))≤
   Nat.add p.offset (Nat.mul 1600 (rhsFast p k r false))) &&
  decide (Nat.add (Nat.mul p.scale (rankFee p.d p.knee k)) (Nat.mul 1600 (fit true p.dual.ua))≤
   Nat.add p.offset (Nat.mul 1600 (rhsFast p k r true)))) (2*k+1)) 41
theorem checkPoints_of_fast (p:Plan) (h:checkPointsFast p=true):checkPoints p=true:=by
 unfold checkPointsFast at h
 simp only[allBelow_eq] at h
 exact h
def rawLinear (p:Plan) (c g:ℚ):ℚ:=
 -(p.dual.ua:ℚ)*A+
 p.dual.vg*(g*wY)+p.dual.vh1*((c-1-g)*wY+1)+p.dual.vh2*((c-2-g)*wY+2)+
 p.dual.vlcg*((g-p.dg)*wY)+
 p.dual.vlch1*((c-1-g-((p.d1-p.dg:ℕ):ℚ))*wY+1)+
 p.dual.vlch2*((c-2-g-((p.d2-p.dg:ℕ):ℚ))*wY+2)+
 p.dual.vrf0*(((p.dg*(c-p.ds)+p.ds*g))*wY)
def objective (p:Plan) (c g:ℚ):ℚ:=
 p.delta+(p.offset:ℚ)/(1600*p.scale)+rawLinear p c g/((N:ℚ)*p.scale)
def top (d2 dg d1:ℕ) (c:ℚ):ℚ:=
 max (dg:ℚ) (c-((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ))
def quotient (p:Plan) (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ p.W 2 40 8 c
def Corners (p:Plan):Prop:=
 objective p p.lo (p.dg:ℚ)< quotient p p.lo∧objective p p.lo (top p.d2 p.dg p.d1 p.lo)< quotient p p.lo ∧
 objective p p.hi (p.dg:ℚ)< quotient p p.hi∧objective p p.hi (top p.d2 p.dg p.d1 p.hi)< quotient p p.hi
private theorem affine (p:Plan) (x y a b t:ℚ):
  objective p ((1-t)*x+t*y) ((1-t)*a+t*b)=(1-t)*objective p x a+t*objective p y b:=by
 unfold objective rawLinear
 ring
private theorem between {a b c d t:ℚ} (h₀:0≤ t) (h₁:t≤1) (hl:a< c) (hr:b< d):
  (1-t)*a+t*b<(1-t)*c+t*d:=by
 by_cases h:t=0
 ·simpa [h] using hl
 have pos:0< t:=lt_of_le_of_ne h₀ (Ne.symm h)
 have hm:=mul_lt_mul_of_pos_left hr pos
 have he:=mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr h₁)
 linarith
theorem trapezoid (p:Plan) (ok:Corners p) (span:p.lo< p.hi) (c g:ℚ)
  (low:p.lo≤ c) (high:c≤ p.hi) (gl:(p.dg:ℚ)≤ g) (gu:g≤ top p.d2 p.dg p.d1 c):
  objective p c g< quotient p c:=by
 let t:=(c-p.lo)/(p.hi-p.lo)
 have den:0< p.hi-p.lo:=sub_pos.mpr span
 have t₀:0≤ t:=div_nonneg (sub_nonneg.mpr low) den.le
 have t₁:t≤1:=(div_le_one den).mpr (sub_le_sub_right high _)
 have cl:c=(1-t)*p.lo+t*p.hi:=by dsimp[t];field_simp[den.ne'];ring
 let sh:ℚ:=((max (2+(p.d2-p.dg)) (1+(p.d1-p.dg)):ℕ):ℚ)
 let ceiling:=(1-t)*top p.d2 p.dg p.d1 p.lo+t*top p.d2 p.dg p.d1 p.hi
 have mb:(p.dg:ℚ)≤ ceiling:=by
  have l:=mul_le_mul_of_nonneg_left (le_max_left ((p.dg:ℚ):ℚ) (p.lo-sh+2/wY)) (sub_nonneg.mpr t₁)
  have r:=mul_le_mul_of_nonneg_left (le_max_left ((p.dg:ℚ):ℚ) (p.hi-sh+2/wY)) t₀
  change (1-t)*(p.dg:ℚ)≤(1-t)*top p.d2 p.dg p.d1 p.lo at l
  change t*(p.dg:ℚ)≤ t*top p.d2 p.dg p.d1 p.hi at r
  dsimp only[ceiling]
  nlinarith only[l,r]
 have mc:g≤ ceiling:=by
  refine gu.trans (max_le mb ?_)
  have l:=mul_le_mul_of_nonneg_left (le_max_right ((p.dg:ℚ):ℚ) (p.lo-sh+2/wY)) (sub_nonneg.mpr t₁)
  have r:=mul_le_mul_of_nonneg_left (le_max_right ((p.dg:ℚ):ℚ) (p.hi-sh+2/wY)) t₀
  change _≤(1-t)*top p.d2 p.dg p.d1 p.lo at l
  change _≤ t*top p.d2 p.dg p.d1 p.hi at r
  rw[cl]
  dsimp only[ceiling,sh] at l r ⊢
  nlinarith only[l,r]
 have sec:(1-t)*quotient p p.lo+t*quotient p p.hi≤ quotient p c:=
  B6402ProfileSecant.vquotLbQ_ge_secant p.W 2 40 8 (by decide) low high span
 have bot:objective p c (p.dg:ℚ)< quotient p c:=by
  have ax:=affine p p.lo p.hi (p.dg:ℚ) (p.dg:ℚ) t
  rw[←cl,show (1-t)*((p.dg:ℚ):ℚ)+t*(p.dg:ℚ)=(p.dg:ℚ) by ring] at ax
  rw[ax]
  exact (between t₀ t₁ ok.1 ok.2.2.1).trans_le sec
 have cap:objective p c ceiling< quotient p c:=by
  have ax:=affine p p.lo p.hi (top p.d2 p.dg p.d1 p.lo) (top p.d2 p.dg p.d1 p.hi) t
  rw[←cl] at ax
  change objective p c ceiling=_ at ax
  rw[ax]
  exact (between t₀ t₁ ok.2.1 ok.2.2.2).trans_le sec
 by_cases z:(p.dg:ℚ)=ceiling
 ·have eq:g=(p.dg:ℚ):=le_antisymm (mc.trans z.symm.le) gl
  rwa [eq]
 ·have pos:0< ceiling-(p.dg:ℚ):=sub_pos.mpr (lt_of_le_of_ne mb z)
  let u:=(g-(p.dg:ℚ))/(ceiling-(p.dg:ℚ))
  have u₀:0≤ u:=div_nonneg (sub_nonneg.mpr gl) pos.le
  have u₁:u≤1:=(div_le_one pos).mpr (sub_le_sub_right mc _)
  have ge:g=(1-u)*(p.dg:ℚ)+u*ceiling:=by dsimp[u];field_simp[pos.ne'];ring
  have ax:=affine p c c (p.dg:ℚ) ceiling u
  rw[show (1-u)*c+u*c=c by ring,←ge] at ax
  rw[ax,←show (1-u)*quotient p c+u*quotient p c=quotient p c by ring]
  exact between u₀ u₁ bot cap
structure Profile {I:Type*} [Fintype I] (d2 dg d1 ds mode:ℕ) (k r:I→ℕ) (S:Finset I) (c g:ℚ):Prop where
 rcap: ∀ i,r i≤2*k i
 many:A≤ S.card
 gFit:(∑ i∈S,(r i:ℚ))≤ g*wY
 h1Fit:(∑ i∈S,((2*k i-1-r i:ℕ):ℚ))≤(c-1-g)*wY+1
 h2Fit:(∑ i∈S,((2*k i-2-r i:ℕ):ℚ))≤(c-2-g)*wY+2
 gLead:(∑ i,((B6407ParityT3.charge d2 dg d1 (r i):ℕ):ℚ))≤(g-dg)*wY
 h1Lead:(∑ i,((2*k i-1-r i-(d1-dg):ℕ):ℚ))≤(c-1-g-((d1-dg:ℕ):ℚ))*wY+1
 h2Lead:(∑ i,((2*k i-2-r i-(d2-dg):ℕ):ℚ))≤(c-2-g-((d2-dg:ℕ):ℚ))*wY+2
 rf:(∑ i,(t3Vrf0Ord mode dg ds (k i) (r i):ℚ))≤((dg*(c-ds)+ds*g))*wY
private theorem sum_fit_eq {I:Type*} [Fintype I] [DecidableEq I] (S:Finset I) (f:I→ℕ):
  (∑ i,fit (decide (i∈S)) (f i))=∑ i∈S,f i:=by
 rw[show S=Finset.univ.filter (·∈S) by ext i;simp,Finset.sum_filter]
 simp[fit]
theorem spatial {I:Type*} [Fintype I] [DecidableEq I] (n:Fintype.card I=N)
  (p:Plan) (hknee:2≤p.knee∧p.knee≤40)
  (shape:Shape p.d2 p.dg p.d1 p.ds p.mode) (points:checkPoints p=true) (ok:Corners p)
  (span:p.lo< p.hi) (scale:0< p.scale)
  (k r:I→ℕ) (S:Finset I) (c g:ℚ) (low:p.lo≤ c) (high:c≤ p.hi)
  (gl:(p.dg:ℚ)≤ g) (gu:g≤ top p.d2 p.dg p.d1 c) (h:Profile p.d2 p.dg p.d1 p.ds p.mode k r S c g):
  p.delta+(∑ i,(rankFee p.d p.knee (k i):ℚ))/((N:ℚ)*1600)< quotient p c:=by
 classical
 let v:=p.dual
 let u (i:I):=rhs p (k i) (r i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:I) _=>
  point_sound p hknee shape points (k i) (r i) (h.rcap i) (decide (i∈S)))
 change (∑ i,(p.scale*rankFee p.d p.knee (k i)+1600*fit (decide (i∈S)) v.ua))≤
  (∑ i,(p.offset+1600*u i)) at pt
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(p.scale:ℚ)*(∑ i,(rankFee p.d p.knee (k i):ℚ))+1600*(S.card:ℚ)*v.ua≤
   (N:ℚ)*p.offset+1600*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show p.scale*(∑ i,rankFee p.d p.knee (k i))+1600*S.card*v.ua≤ N*p.offset+1600*(∑ i,u i) by
   simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   v.vg*(∑ i∈S,r i)+v.vh1*(∑ i∈S,(2*k i-1-r i))+v.vh2*(∑ i∈S,(2*k i-2-r i))+
   v.vlcg*(∑ i,B6407ParityT3.charge p.d2 p.dg p.d1 (r i))+
   v.vlch1*(∑ i,(2*k i-1-r i-(p.d1-p.dg)))+
   v.vlch2*(∑ i,(2*k i-2-r i-(p.d2-p.dg)))+
   v.vrf0*(∑ i,t3Vrf0Ord p.mode p.dg p.ds (k i) (r i)):=by
  dsimp only[u,v,rhs]
  simp only[Finset.sum_add_distrib,←Finset.mul_sum,sum_fit_eq,rfOrder_eq p shape]
 have eq:=congrArg (fun n:ℕ=> (n:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ))-(S.card:ℚ)*v.ua≤ rawLinear p c g:=by
  rw[eq]
  change _≤ rawLinear p c g
  unfold rawLinear
  have count:(A:ℚ)≤ S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (Nat.cast_nonneg (α:=ℚ) v.ua)
  have h1:=mul_le_mul_of_nonneg_left h.gFit (Nat.cast_nonneg (α:=ℚ) v.vg)
  have h2:=mul_le_mul_of_nonneg_left h.h1Fit (Nat.cast_nonneg (α:=ℚ) v.vh1)
  have h3:=mul_le_mul_of_nonneg_left h.h2Fit (Nat.cast_nonneg (α:=ℚ) v.vh2)
  have h4:=mul_le_mul_of_nonneg_left h.gLead (Nat.cast_nonneg (α:=ℚ) v.vlcg)
  have h5:=mul_le_mul_of_nonneg_left h.h1Lead (Nat.cast_nonneg (α:=ℚ) v.vlch1)
  have h6:=mul_le_mul_of_nonneg_left h.h2Lead (Nat.cast_nonneg (α:=ℚ) v.vlch2)
  have h7:=mul_le_mul_of_nonneg_left h.rf (Nat.cast_nonneg (α:=ℚ) v.vrf0)
  dsimp only[v] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  linarith only[h0,h1,h2,h3,h4,h5,h6,h7]
 have sp:(0:ℚ)< p.scale:=by exact_mod_cast scale
 have nn:(0:ℚ)< N:=by decide
 have un:(∑ i,(rankFee p.d p.knee (k i):ℚ))/((N:ℚ)*1600) ≤
   (p.offset:ℚ)/(1600*p.scale)+rawLinear p c g/((N:ℚ)*p.scale):=by
  have raw:(p.scale:ℚ)*(∑ i,(rankFee p.d p.knee (k i):ℚ))≤(N:ℚ)*p.offset+1600*rawLinear p c g:=by
   linarith only[pq,lin]
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ sp).mpr (by linarith only[raw]:
   (∑ i,(rankFee p.d p.knee (k i):ℚ))*p.scale≤(N:ℚ)*p.offset+1600*rawLinear p c g)
  exact clean.trans (by field_simp[sp.ne',nn.ne'];ring_nf;exact le_rfl)
 have h:=trapezoid p ok span c g low high gl gu
 unfold objective at h
 linarith only[h,un]
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402DimensionBudget B6402Moments B6402LocalMoments B6402SeedCoordinates B6402MixedDegree
open B6402FilteredJets (localWeight)
open B6407WeightedQuadratic (Model)
open B6410WeightedQuadratic (A mult mult_le)
open B6407HybridP64 (BadOn6407)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def loss (p:Plan):ℕ:=
 varsKerDExact wY p.W 8*(p.W/(wY-1))+N*rankKerD (40+(p.knee-1)*p.d) 6*(197+8+2*(40+(p.knee-1)*p.d))
def degree (p:Plan):ℕ:=(2*p.W+8*(p.WFhi-2*(wY-1)))/wY
def height (p:Plan):ℕ:=2*p.T+8*197
structure Valid (p:Plan):Prop where
 span:p.lo< p.hi
 dcap:p.d≤40
 knee:2≤p.knee∧p.knee≤40
 shape:Shape p.d2 p.dg p.d1 p.ds p.mode
 scale:0< p.scale
 positive:0< p.delta
 upper:p.hi*wY≤ p.WFhi
 space:p.WFhi≤ p.W
 globalCap:p.W/(wY-1)+197≤ p.T
 localCap:8+2*(40+(p.knee-1)*p.d)+197≤ p.T
 cost:(loss p:ℚ)≤ p.delta*N*1600*p.T
 load:p.W+p.d*(p.WFhi-(wY-1))<(2*40+(2*p.knee-3)*p.d)*A
 points:checkPoints p=true
 corners:Corners p
private theorem global_cost (W s:ℕ):
  gMoment wY W s≤ varsKerDExact wY W s*(W/(wY-1)):=by
 unfold gMoment
 rw[←global_moment _ _ _ (by decide)]
 calc
  (∑ e:KerDIdx wY W s,grade e.1) ≤ ∑ _e:KerDIdx wY W s,W/(wY-1):=
  Finset.sum_le_sum fun e _=> global_grade_le _ _ _ (by decide) e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_kerDIdx _ _ _ (by decide),Nat.cast_id]
private theorem local_cost (m s:ℕ):localMoment m s≤ rankKerD m s*(s+2*m):=by
 rw[←local_moment]
 calc
  (∑ e:LocalBasisIdx m s,localWeight e.1) ≤ ∑ _e:LocalBasisIdx m s,(s+2*m):=
  Finset.sum_le_sum fun e _=> local_grade_le _ _ e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_localBasisIdx,Nat.cast_id]
private theorem rank_aux (μ k:ℕ):rankKerD (μ-k) 6≤ rankKerD μ 8:=
 (rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))
private theorem fee (d knee k T H:ℕ) (hd:d≤40) (ht:H≤ T) (hh:H≤197):
  localSize (mult 40 d knee k) 8 1 T-localSize (mult 40 d knee k-k) 6 1 (T-H) ≤
   (rankFee d knee k:ℤ)*(T+1)+(rankKerD (40+(knee-1)*d) 6:ℤ)*((197+8+2*(40+(knee-1)*d):ℕ):ℤ):=by
 let μ:=mult 40 d knee k
 let a:=rankKerD (μ-k) 6
 have μmax:μ≤40+(knee-1)*d:=mult_le 40 d knee k hd
 have A:a≤ rankKerD (40+(knee-1)*d) 6:=
  rankKerD_mono_left 6 ((Nat.sub_le μ k).trans μmax)
 have L:=local_cost (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H≤ rankKerD (40+(knee-1)*d) 6*(197+8+2*(40+(knee-1)*d)):=by
  have h₁:6+2*(μ-k)+H≤197+8+2*(40+(knee-1)*d):=by omega
  have h₂:=Nat.mul_le_mul A h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have e:(rankFee d knee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[rankFee_eq]
  exact Nat.cast_sub (rank_aux μ k)
 have LC:(localMoment (μ-k) 6:ℤ)+a*H≤
   (rankKerD (40+(knee-1)*d) 6:ℤ)*((197+8+2*(40+(knee-1)*d):ℕ):ℤ):=by exact_mod_cast LL
 have nn:(0:ℤ)≤ localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
 unfold localSize
 rw[e,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
theorem graded {E:Type*} [Fintype E] (n:Fintype.card E=N) (p:Plan) (ok:Valid p)
  (WF H:ℕ) (ht:H≤ p.T) (hh:H≤197) (k:E→ℕ)
  (surplus:p.delta+(∑ i,(rankFee p.d p.knee (k i):ℚ))/((N:ℚ)*1600) <
   ((varsKerDExact wY p.W 8:ℚ)-varsKerDExact wY (p.W-WF) 6)/((N:ℚ)*1600)):
  (∑ i,(localSize (mult 40 p.d p.knee (k i)) 8 1 p.T -
   localSize (mult 40 p.d p.knee (k i)-k i) 6 1 (p.T-H))) <
   sourceSize wY p.W 8 1 p.T-sourceSize wY (p.W-WF) 6 1 (p.T-H):=by
 have npos:(0:ℚ)<(N:ℚ)*1600:=by norm_num[N]
 have paid:=mul_lt_mul_of_pos_right surplus npos
 rw[add_mul,div_mul_cancel₀ _ npos.ne',div_mul_cancel₀ _ npos.ne'] at paid
 have strict:=mul_lt_mul_of_pos_right paid (by positivity:(0:ℚ)< p.T+1)
 have slack:=mul_le_mul_of_nonneg_left
  (show (p.T:ℚ)≤ p.T+1 by linarith) (mul_nonneg ok.positive.le npos.le)
 have lc:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset E))=>
  fee p.d p.knee (k i) p.T H ok.dcap ht hh)
 simp only[Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at lc
 have localQ:(∑ i,((localSize (mult 40 p.d p.knee (k i)) 8 1 p.T -
   localSize (mult 40 p.d p.knee (k i)-k i) 6 1 (p.T-H)):ℤ):ℚ) ≤
   (∑ i,(rankFee p.d p.knee (k i):ℚ))*(p.T+1)+(N:ℚ)*(rankKerD (40+(p.knee-1)*p.d) 6:ℚ)*((197+8+2*(40+(p.knee-1)*p.d):ℕ):ℚ):=by
  have hq:=(Int.cast_le (R:=ℚ)).mpr lc
  push_cast at hq ⊢
  nlinarith only[hq]
 have gc:(gMoment wY p.W 8:ℚ)≤(varsKerDExact wY p.W 8:ℚ)*(p.W/(wY-1):ℕ):=by
  exact_mod_cast global_cost p.W 8
 have cof:(varsKerDExact wY (p.W-WF) 6:ℚ)*(p.T-H+1)≤
   (varsKerDExact wY (p.W-WF) 6:ℚ)*(p.T+1):=by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith
 have cm:(0:ℚ)≤ gMoment wY (p.W-WF) 6:=by positivity
 have lossOK:=ok.cost
 unfold loss at lossOK
 push_cast at lossOK
 have sc:((sourceSize wY p.W 8 1 p.T-sourceSize wY (p.W-WF) 6 1 (p.T-H):ℤ):ℚ) =
   (varsKerDExact wY p.W 8:ℚ)*(p.T+1)-gMoment wY p.W 8-
   ((varsKerDExact wY (p.W-WF) 6:ℚ)*((p.T:ℚ)-H+1)-gMoment wY (p.W-WF) 6):=by
  unfold sourceSize
  push_cast [Nat.cast_sub ht]
  ring
 apply (Int.cast_lt (R:=ℚ)).mp
 rw[sc]
 push_cast at localQ ⊢
 nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
theorem from_plan {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (p:Plan) (ok:Valid p) (r:I→ℕ) (S:Finset I) (g:ℚ)
  (lo:p.lo≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤ p.hi) (gl:(p.dg:ℚ)≤ g) (gu:g≤ top p.d2 p.dg p.d1 ((f.WF:ℚ)/wY))
  (geom:Profile p.d2 p.dg p.d1 p.ds p.mode f.k r S ((f.WF:ℚ)/wY) g):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤ degree p ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤ height p) ∧
   ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree≤ wY→A≤ Az.card →
    (∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0→triEval R z P=0:=by
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have pos:(0:ℚ)< wY:=by decide
 have wf:f.WF≤ p.WFhi:=by
  exact_mod_cast ((div_le_iff₀ pos).mp hi).trans ok.upper
 have ww:=wf.trans ok.space
 have span:=spatial n p ok.knee ok.shape ok.points ok.corners ok.span ok.scale f.k r S _ g lo hi gl gu geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact p.W 2 40 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤ f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:p.delta+(∑ i,(rankFee p.d p.knee (f.k i):ℚ))/((N:ℚ)*1600) <
   ((varsKerDExact wY p.W 8:ℚ)-varsKerDExact wY (p.W-f.WF) 6)/((N:ℚ)*1600):=by
  change _≤((varsKerDExact wY p.W 8:ℚ)-varsKerDExact wY (p.W-f.WF) 6)/((N:ℚ)*40*40) at hQ
  rw[show (N:ℚ)*40*40=(N:ℚ)*1600 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤ p.T:=seed.trans ((Nat.le_add_left _ _).trans ok.globalCap)
 have cg:p.W/(wY-1)≤ p.T-mixed 1 f.F+1:=
  (Nat.le_sub_of_add_le ((Nat.add_le_add_left seed _).trans ok.globalCap)).trans (Nat.le_succ _)
 have cl:8+2*(40+(p.knee-1)*p.d)≤ p.T-mixed 1 f.F+1:=
  (Nat.le_sub_of_add_le ((Nat.add_le_add_left seed _).trans ok.localCap)).trans (Nat.le_succ _)
 exact B6410WeightedQuadratic.resultant_bound f 40 8 p.d p.knee p.W p.T p.WFhi ok.dcap (by decide)
  wf ok.space seed ht cg cl (graded n p ok f.WF _ ht seed f.k hs) ok.load
def Priced (p:Plan):Prop:=
 max (height p:ℚ) (B6410ArkLib.arklibBoundPowQ 1 (degree p) (height p))≤5000000000000000000 ∧
 degree p≤99950∧height p<2^192
def Covers (d2 dg d1 ds mode:ℕ) (l u:ℚ):Prop:=
 ∀ c:ℚ,l≤ c→c≤ u → ∃ p:Plan,Valid p∧Priced p ∧
  p.d2=d2∧p.dg=dg∧p.d1=d1∧p.ds=ds∧p.mode=mode∧p.lo≤ c∧c≤ p.hi
theorem cover_leaf (p:Plan) (ok:Valid p) (price:Priced p):
  Covers p.d2 p.dg p.d1 p.ds p.mode p.lo p.hi:=
 fun _ lo hi=> ⟨p,ok,price,rfl,rfl,rfl,rfl,rfl,lo,hi⟩
theorem join {d2 dg d1 ds mode:ℕ} {l p u:ℚ}
  (left:Covers d2 dg d1 ds mode l p) (right:Covers d2 dg d1 ds mode p u):
  Covers d2 dg d1 ds mode l u:=by
 intro c low high
 rcases le_total c p with mid | mid
 ·exact left c low mid
 ·exact right c mid high
theorem labels_of_cover {d2 dg d1 ds mode:ℕ} {l u:ℚ} (cover:Covers d2 dg d1 ds mode l u)
  {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (r:I→ℕ) (fits:Finset I) (g:ℚ)
  (lo:l≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤ u)
  (gl:(dg:ℚ)≤ g) (gu:g≤ top d2 dg d1 ((f.WF:ℚ)/wY))
  (geom:Profile d2 dg d1 ds mode f.k r fits ((f.WF:ℚ)/wY) g)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤5000000000000000000:=by
 obtain ⟨p,ok,price,rfl,rfl,rfl,rfl,rfl,low,high⟩:=cover _ lo hi
 obtain ⟨R,ne,rb,cap,zero⟩:=from_plan f seed p ok r fits g low high gl gu geom
 apply le_trans _ price.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def plan0_0:Plan:=⟨(8388598/1048575),(136105007/16777200),2,5,6,6,7,8,0,123972781,8506563,857076330,10000000000,45098571428800,(625733136251/143793547168972800),⟨908482143,153125000,295982143,0,771093750,1791940529,0,17857143⟩⟩
theorem plan0_0_valid:Valid plan0_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_0_cover:Covers 6 6 7 8 0 (8388598/1048575) (136105007/16777200):=
  cover_leaf plan0_0 plan0_0_valid (by unfold Priced;decide +kernel)
def plan0_1A:Plan:=⟨(136105007/16777200),(274097453/33554400),2,9,6,6,7,8,0,147495455,8565546,740024827,100000000000,616128571424000,(4732022691067/620777818397081600),⟨2142857143,0,2142857143,0,4432787698,4432787698,0,267857143⟩⟩
theorem plan0_1A_valid:Valid plan0_1A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_1A_cover:Covers 6 6 7 8 0 (136105007/16777200) (274097453/33554400):=
  cover_leaf plan0_1A plan0_1A_valid (by unfold Priced;decide +kernel)
def plan0_1B:Plan:=⟨(274097453/33554400),(22998741/2796200),2,9,6,6,7,8,0,147377491,8624528,740024827,100000000000,616128571424000,(4729613571277/620777818397081600),⟨2142857143,0,2142857143,0,4432787698,4432787698,0,267857143⟩⟩
theorem plan0_1B_valid:Valid plan0_1B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_1B_cover:Covers 6 6 7 8 0 (274097453/33554400) (22998741/2796200):=
  cover_leaf plan0_1B plan0_1B_valid (by unfold Priced;decide +kernel)
theorem plan0_1_cover:Covers 6 6 7 8 0 (136105007/16777200) (22998741/2796200):=
  join plan0_1A_cover plan0_1B_cover
def plan0_2_L:Plan:=⟨(22998741/2796200),(25261121/3050400),2,9,6,6,7,8,0,147259525,8683511,737785717,10000000000,61612857254400,(2363602205321/309449758395596800),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem plan0_2_L_valid:Valid plan0_2_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_2_L_cover:Covers 6 6 7 8 0 (22998741/2796200) (25261121/3050400):=
  cover_leaf plan0_2_L plan0_2_L_valid (by unfold Priced;decide +kernel)
def plan0_2_R:Plan:=⟨(25261121/3050400),(27975977/3355440),2,9,6,6,7,8,0,147141561,8742493,737785717,10000000000,61612857254400,(1181198822713/154724879197798400),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem plan0_2_R_valid:Valid plan0_2_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_2_R_cover:Covers 6 6 7 8 0 (25261121/3050400) (27975977/3355440):=
  cover_leaf plan0_2_R plan0_2_R_valid (by unfold Priced;decide +kernel)
theorem plan0_2_cover:Covers 6 6 7 8 0 (22998741/2796200) (27975977/3355440):=
  join plan0_2_L_cover plan0_2_R_cover
def plan0_3L:Plan:=⟨(27975977/3355440),(93882403/11184800),2,9,6,6,7,8,0,147023595,8801476,737785717,10000000000,61612857254400,(4722386130217/618899516791193600),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem plan0_3L_valid:Valid plan0_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_3L_cover:Covers 6 6 7 8 0 (27975977/3355440) (93882403/11184800):=
  cover_leaf plan0_3L plan0_3L_valid (by unfold Priced;decide +kernel)
def plan0_3R:Plan:=⟨(93882403/11184800),(35441831/4194300),2,9,6,6,7,8,0,146905631,8860458,737785717,10000000000,61612857254400,(4719977010427/618899516791193600),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem plan0_3R_valid:Valid plan0_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_3R_cover:Covers 6 6 7 8 0 (93882403/11184800) (35441831/4194300):=
  cover_leaf plan0_3R plan0_3R_valid (by unfold Priced;decide +kernel)
theorem plan0_3_cover:Covers 6 6 7 8 0 (27975977/3355440) (35441831/4194300):=
  join plan0_3L_cover plan0_3R_cover
def plan0_4L:Plan:=⟨(35441831/4194300),(285422087/33554400),2,9,6,6,7,8,0,146787665,8919441,735560117,10000000000,61612857369600,(18828596616823/2468130192778854400),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_4L_valid:Valid plan0_4L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_4L_cover:Covers 6 6 7 8 0 (35441831/4194300) (285422087/33554400):=
  cover_leaf plan0_4L plan0_4L_valid (by unfold Priced;decide +kernel)
def plan0_4R:Plan:=⟨(285422087/33554400),(47884921/5592400),2,9,6,6,7,8,0,146669701,8978423,735560117,10000000000,61612857369600,(18819102756139/2468130192778854400),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_4R_valid:Valid plan0_4R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_4R_cover:Covers 6 6 7 8 0 (285422087/33554400) (47884921/5592400):=
  cover_leaf plan0_4R plan0_4R_valid (by unfold Priced;decide +kernel)
theorem plan0_4_cover:Covers 6 6 7 8 0 (35441831/4194300) (47884921/5592400):=
  join plan0_4L_cover plan0_4R_cover
def plan0_5L:Plan:=⟨(47884921/5592400),(57839393/6710880),2,9,6,6,7,8,0,146551735,9037406,735560117,10000000000,61612857369600,(18809608734493/2468130192778854400),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_5L_valid:Valid plan0_5L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_5L_cover:Covers 6 6 7 8 0 (47884921/5592400) (57839393/6710880):=
  cover_leaf plan0_5L plan0_5L_valid (by unfold Priced;decide +kernel)
def plan0_5R:Plan:=⟨(57839393/6710880),(72771101/8388600),2,9,6,6,7,8,0,146433771,9096388,735560117,10000000000,61612857369600,(18800114873809/2468130192778854400),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_5R_valid:Valid plan0_5R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_5R_cover:Covers 6 6 7 8 0 (57839393/6710880) (72771101/8388600):=
  cover_leaf plan0_5R plan0_5R_valid (by unfold Priced;decide +kernel)
theorem plan0_5_cover:Covers 6 6 7 8 0 (47884921/5592400) (72771101/8388600):=
  join plan0_5L_cover plan0_5R_cover
def plan0_6L:Plan:=⟨(72771101/8388600),(97657281/11184800),2,9,6,6,7,8,0,146315805,9155371,735560117,10000000000,61612857369600,(18790620852163/2468130192778854400),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_6L_valid:Valid plan0_6L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_6L_cover:Covers 6 6 7 8 0 (72771101/8388600) (97657281/11184800):=
  cover_leaf plan0_6L plan0_6L_valid (by unfold Priced;decide +kernel)
def plan0_6R:Plan:=⟨(97657281/11184800),(147429641/16777200),2,9,6,6,7,8,0,146197841,9214353,733347904,10000000000,61612857369600,(18781126991479/2460707237711052800),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_6R_valid:Valid plan0_6R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_6R_cover:Covers 6 6 7 8 0 (97657281/11184800) (147429641/16777200):=
  cover_leaf plan0_6R plan0_6R_valid (by unfold Priced;decide +kernel)
theorem plan0_6_cover:Covers 6 6 7 8 0 (72771101/8388600) (147429641/16777200):=
  join plan0_6L_cover plan0_6R_cover
def plan0_7L:Plan:=⟨(147429641/16777200),(296746721/33554400),2,9,6,6,7,8,0,146079875,9273336,733347904,10000000000,61612857369600,(18771632969833/2460707237711052800),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_7L_valid:Valid plan0_7L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_7L_cover:Covers 6 6 7 8 0 (147429641/16777200) (296746721/33554400):=
  cover_leaf plan0_7L plan0_7L_valid (by unfold Priced;decide +kernel)
def plan0_7R:Plan:=⟨(296746721/33554400),(89/10),2,9,6,6,7,8,0,145961911,9332318,733347904,10000000000,61612857369600,(18762139109149/2460707237711052800),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_7R_valid:Valid plan0_7R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_7R_cover:Covers 6 6 7 8 0 (296746721/33554400) (89/10):=
  cover_leaf plan0_7R plan0_7R_valid (by unfold Priced;decide +kernel)
theorem plan0_7_cover:Covers 6 6 7 8 0 (147429641/16777200) (89/10):=
  join plan0_7L_cover plan0_7R_cover
theorem cover0:Covers 6 6 7 8 0 (8388598/1048575) (89/10):=(join (join (join plan0_0_cover plan0_1_cover) (join plan0_2_cover plan0_3_cover)) (join (join plan0_4_cover plan0_5_cover) (join plan0_6_cover plan0_7_cover)))
def plan1_0A:Plan:=⟨(11534323/1048575),(185597747/16777200),2,5,8,4,10,11,0,117786187,11599860,822388555,100000000000,464803333364800,(375245485853/86233690144768000),⟨4262500000,0,710416667,0,23562500000,24272916667,0,64583333⟩⟩
theorem plan1_0A_valid:Valid plan1_0A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_0A_cover:Covers 8 4 10 11 0 (11534323/1048575) (185597747/16777200):=
  cover_leaf plan1_0A plan1_0A_valid (by unfold Priced;decide +kernel)
def plan1_0B:Plan:=⟨(185597747/16777200),(31107721/2796200),2,7,8,4,10,11,0,129475435,11665396,765583011,100000000000,547670000000000,(4962613788911/856290102765158400),⟨7012500000,0,1168750000,0,7035714286,8204464286,0,106250000⟩⟩
theorem plan1_0B_valid:Valid plan1_0B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_0B_cover:Covers 8 4 10 11 0 (185597747/16777200) (31107721/2796200):=
  cover_leaf plan1_0B plan1_0B_valid (by unfold Priced;decide +kernel)
theorem plan1_0_cover:Covers 8 4 10 11 0 (11534323/1048575) (31107721/2796200):=
  join plan1_0A_cover plan1_0B_cover
def plan1_1a:Plan:=⟨(31107721/2796200),(37538981/3355440),2,8,8,4,10,11,0,135254523,11730932,737785717,100000000000,591503333419200,(64306687281/9670304949862400),⟨8387500000,0,1397916667,0,6904861111,6904861111,0,127083333⟩⟩
theorem plan1_1a_valid:Valid plan1_1a:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_1a_cover:Covers 8 4 10 11 0 (31107721/2796200) (37538981/3355440):=
  cover_leaf plan1_1a plan1_1a_valid (by unfold Priced;decide +kernel)
def plan1_1bA:Plan:=⟨(37538981/3355440),(125479463/11184800),2,8,8,4,10,11,0,135188987,11763700,737785717,100000000000,591503333419200,(64289238321/9670304949862400),⟨8387500000,0,1397916667,0,6904861111,6904861111,0,127083333⟩⟩
theorem plan1_1bA_valid:Valid plan1_1bA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_1bA_cover:Covers 8 4 10 11 0 (37538981/3355440) (125479463/11184800):=
  cover_leaf plan1_1bA plan1_1bA_valid (by unfold Priced;decide +kernel)
def plan1_1bB:Plan:=⟨(125479463/11184800),(47185871/4194300),2,8,8,4,10,11,0,135123451,11796468,737785717,100000000000,591503333419200,(64271789361/9670304949862400),⟨8387500000,0,1397916667,0,6904861111,6904861111,0,127083333⟩⟩
theorem plan1_1bB_valid:Valid plan1_1bB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_1bB_cover:Covers 8 4 10 11 0 (125479463/11184800) (47185871/4194300):=
  cover_leaf plan1_1bB plan1_1bB_valid (by unfold Priced;decide +kernel)
theorem plan1_1b_cover:Covers 8 4 10 11 0 (37538981/3355440) (47185871/4194300):=
  join plan1_1bA_cover plan1_1bB_cover
def plan1_2L:Plan:=⟨(47185871/4194300),(378535547/33554400),2,9,8,4,10,11,0,140968075,11829236,711936263,10000000000,63693666664000,(4544055985363/597215423129190400),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_2L_valid:Valid plan1_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_2L_cover:Covers 8 4 10 11 0 (47185871/4194300) (378535547/33554400):=
  cover_leaf plan1_2L plan1_2L_valid (by unfold Priced;decide +kernel)
def plan1_2RA:Plan:=⟨(378535547/33554400),(758119673/67108800),2,9,8,4,10,11,0,140935307,11845620,711936263,100000000000,636936666664000,(4543443453139/597215423129190400),⟨9762500000,0,1627083333,0,5804502688,5804502688,0,147916667⟩⟩
theorem plan1_2RA_valid:Valid plan1_2RA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_2RA_cover:Covers 8 4 10 11 0 (378535547/33554400) (758119673/67108800):=
  cover_leaf plan1_2RA plan1_2RA_valid (by unfold Priced;decide +kernel)
def plan1_2RB:Plan:=⟨(758119673/67108800),(63264021/5592400),2,9,8,4,10,11,0,140902539,11862004,711936263,100000000000,636936666664000,(908566184183/119443084625838080),⟨9762500000,0,1627083333,0,5804502688,5804502688,0,147916667⟩⟩
theorem plan1_2RB_valid:Valid plan1_2RB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_2RB_cover:Covers 8 4 10 11 0 (758119673/67108800) (63264021/5592400):=
  cover_leaf plan1_2RB plan1_2RB_valid (by unfold Priced;decide +kernel)
theorem plan1_2R_cover:Covers 8 4 10 11 0 (378535547/33554400) (63264021/5592400):=
  join plan1_2RA_cover plan1_2RB_cover
theorem plan1_2_cover:Covers 8 4 10 11 0 (47185871/4194300) (63264021/5592400):=
  join plan1_2L_cover plan1_2R_cover
def plan1_3LA:Plan:=⟨(63264021/5592400),(69110621/6100800),2,11,8,4,10,11,0,152690091,11878388,668966126,100000000000,732603333438400,(2193147798021/224467783851704320),⟨12512500000,0,2085416667,0,3902724359,3902724359,0,189583333⟩⟩
theorem plan1_3LA_valid:Valid plan1_3LA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_3LA_cover:Covers 8 4 10 11 0 (63264021/5592400) (69110621/6100800):=
  cover_leaf plan1_3LA plan1_3LA_valid (by unfold Priced;decide +kernel)
def plan1_3LB:Plan:=⟨(69110621/6100800),(76126541/6710880),2,11,8,4,10,11,0,152657321,11894773,668966126,100000000000,732603333438400,(4385721121557/448935567703408640),⟨12512500000,0,2085416667,0,3902724359,3902724359,0,189583333⟩⟩
theorem plan1_3LB_valid:Valid plan1_3LB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_3LB_cover:Covers 8 4 10 11 0 (69110621/6100800) (76126541/6710880):=
  cover_leaf plan1_3LB plan1_3LB_valid (by unfold Priced;decide +kernel)
theorem plan1_3L_cover:Covers 8 4 10 11 0 (63264021/5592400) (76126541/6710880):=
  join plan1_3LA_cover plan1_3LB_cover
def plan1_3RA:Plan:=⟨(76126541/6710880),(254104663/22369600),2,11,8,4,10,11,0,152624553,11911157,668966126,100000000000,732603333438400,(4385146682133/448935567703408640),⟨12512500000,0,2085416667,0,3902724359,3902724359,0,189583333⟩⟩
theorem plan1_3RA_valid:Valid plan1_3RA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_3RA_cover:Covers 8 4 10 11 0 (76126541/6710880) (254104663/22369600):=
  cover_leaf plan1_3RA plan1_3RA_valid (by unfold Priced;decide +kernel)
def plan1_3RB:Plan:=⟨(254104663/22369600),(95420321/8388600),2,11,8,4,10,11,0,152591785,11927541,667135847,100000000000,732603333438400,(4384572242709/447707288258478080),⟨12512500000,0,2085416667,0,3902724359,3902724359,0,189583333⟩⟩
theorem plan1_3RB_valid:Valid plan1_3RB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_3RB_cover:Covers 8 4 10 11 0 (254104663/22369600) (95420321/8388600):=
  cover_leaf plan1_3RB plan1_3RB_valid (by unfold Priced;decide +kernel)
theorem plan1_3R_cover:Covers 8 4 10 11 0 (76126541/6710880) (95420321/8388600):=
  join plan1_3RA_cover plan1_3RB_cover
theorem plan1_3_cover:Covers 8 4 10 11 0 (63264021/5592400) (95420321/8388600):=
  join plan1_3L_cover plan1_3R_cover
def plan1_4L_part1:Plan:=⟨(95420321/8388600),(764411147/67108800),2,11,8,4,10,11,0,152559017,11943925,667135847,100000000000,732603333438400,(876799560657/89541457651695616),⟨12512500000,0,2085416667,0,3902724359,3902724359,0,189583333⟩⟩
theorem plan1_4L_part1_valid:Valid plan1_4L_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_4L_part1_cover:Covers 8 4 10 11 0 (95420321/8388600) (764411147/67108800):=
  cover_leaf plan1_4L_part1 plan1_4L_part1_valid (by unfold Priced;decide +kernel)
def plan1_4L_part2:Plan:=⟨(764411147/67108800),(127576621/11184800),2,11,8,4,10,11,0,152526249,11960309,667135847,100000000000,732603333438400,(4383423363861/447707288258478080),⟨12512500000,0,2085416667,0,3902724359,3902724359,0,189583333⟩⟩
theorem plan1_4L_part2_valid:Valid plan1_4L_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_4L_part2_cover:Covers 8 4 10 11 0 (764411147/67108800) (127576621/11184800):=
  cover_leaf plan1_4L_part2 plan1_4L_part2_valid (by unfold Priced;decide +kernel)
theorem plan1_4L_cover:Covers 8 4 10 11 0 (95420321/8388600) (127576621/11184800):=
  (join plan1_4L_part1_cover plan1_4L_part2_cover)
def plan1_4RL:Plan:=⟨(127576621/11184800),(153301661/13421760),2,12,8,4,10,11,0,158403641,11976693,647644471,100000000000,782836666664000,(11999076933689/1086567118117273600),⟨13887500000,0,2314583333,0,3045687984,3045687984,0,210416667⟩⟩
theorem plan1_4RL_valid:Valid plan1_4RL:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_4RL_cover:Covers 8 4 10 11 0 (127576621/11184800) (153301661/13421760):=
  cover_leaf plan1_4RL plan1_4RL_valid (by unfold Priced;decide +kernel)
def plan1_4RR:Plan:=⟨(153301661/13421760),(191889221/16777200),2,13,8,4,10,11,0,164281033,11993077,629259702,100000000000,835620555556800,(8513904023/687319397171200),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem plan1_4RR_valid:Valid plan1_4RR:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_4RR_cover:Covers 8 4 10 11 0 (153301661/13421760) (191889221/16777200):=
  cover_leaf plan1_4RR plan1_4RR_valid (by unfold Priced;decide +kernel)
theorem plan1_4R_cover:Covers 8 4 10 11 0 (127576621/11184800) (191889221/16777200):=
  join plan1_4RL_cover plan1_4RR_cover
theorem plan1_4_cover:Covers 8 4 10 11 0 (95420321/8388600) (191889221/16777200):=
  join plan1_4L_cover plan1_4R_cover
def plan1_5aL:Plan:=⟨(191889221/16777200),(256201821/22369600),2,13,8,4,10,11,0,164248265,12009461,629259702,100000000000,835620555556800,(8512819927/687319397171200),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem plan1_5aL_valid:Valid plan1_5aL:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5aL_cover:Covers 8 4 10 11 0 (191889221/16777200) (256201821/22369600):=
  cover_leaf plan1_5aL plan1_5aL_valid (by unfold Priced;decide +kernel)
def plan1_5aR_part1:Plan:=⟨(256201821/22369600),(307651901/26843520),2,11,8,4,10,11,0,152411561,12017653,667135847,100000000000,732603333438400,(4381412825877/447707288258478080),⟨12512500000,0,2085416667,0,3902724359,3902724359,0,189583333⟩⟩
theorem plan1_5aR_part1_valid:Valid plan1_5aR_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5aR_part1_cover:Covers 8 4 10 11 0 (256201821/22369600) (307651901/26843520):=
  cover_leaf plan1_5aR_part1 plan1_5aR_part1_valid (by unfold Priced;decide +kernel)
def plan1_5aR_part2:Plan:=⟨(307651901/26843520),(384827021/33554400),2,13,8,4,10,11,0,164215497,12025845,629259702,100000000000,835620555556800,(8511735831/687319397171200),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem plan1_5aR_part2_valid:Valid plan1_5aR_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5aR_part2_cover:Covers 8 4 10 11 0 (307651901/26843520) (384827021/33554400):=
  cover_leaf plan1_5aR_part2 plan1_5aR_part2_valid (by unfold Priced;decide +kernel)
theorem plan1_5aR_cover:Covers 8 4 10 11 0 (256201821/22369600) (384827021/33554400):=
  (join plan1_5aR_part1_cover plan1_5aR_part2_cover)
theorem plan1_5a_cover:Covers 8 4 10 11 0 (191889221/16777200) (384827021/33554400):=
  join plan1_5aL_cover plan1_5aR_cover
def plan1_5bL_L:Plan:=⟨(384827021/33554400),(513452221/44739200),2,13,8,4,10,11,0,164199113,12034037,629259702,100000000000,835620555556800,(8511193783/687319397171200),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem plan1_5bL_L_valid:Valid plan1_5bL_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bL_L_cover:Covers 8 4 10 11 0 (384827021/33554400) (513452221/44739200):=
  cover_leaf plan1_5bL_L plan1_5bL_L_valid (by unfold Priced;decide +kernel)
def plan1_5bL_R:Plan:=⟨(513452221/44739200),(770702621/67108800),2,13,8,4,10,11,0,164182729,12042229,627639984,100000000000,835620555556800,(1702130347/137110046638080),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem plan1_5bL_R_valid:Valid plan1_5bL_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bL_R_cover:Covers 8 4 10 11 0 (513452221/44739200) (770702621/67108800):=
  cover_leaf plan1_5bL_R plan1_5bL_R_valid (by unfold Priced;decide +kernel)
theorem plan1_5bL_cover:Covers 8 4 10 11 0 (384827021/33554400) (770702621/67108800):=
  join plan1_5bL_L_cover plan1_5bL_R_cover
def plan1_5bRL_part1:Plan:=⟨(770702621/67108800),(1027953021/89478400),2,13,8,4,10,11,0,164174537,12046325,627639984,100000000000,835620555556800,(8510380711/685550233190400),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem plan1_5bRL_part1_valid:Valid plan1_5bRL_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRL_part1_cover:Covers 8 4 10 11 0 (770702621/67108800) (1027953021/89478400):=
  cover_leaf plan1_5bRL_part1 plan1_5bRL_part1_valid (by unfold Priced;decide +kernel)
def plan1_5bRL_part2:Plan:=⟨(1027953021/89478400),(1542453821/134217600),2,13,8,4,10,11,0,164166345,12050421,627639984,100000000000,835620555556800,(2836703229/228516744396800),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem plan1_5bRL_part2_valid:Valid plan1_5bRL_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRL_part2_cover:Covers 8 4 10 11 0 (1027953021/89478400) (1542453821/134217600):=
  cover_leaf plan1_5bRL_part2 plan1_5bRL_part2_valid (by unfold Priced;decide +kernel)
theorem plan1_5bRL_cover:Covers 8 4 10 11 0 (770702621/67108800) (1542453821/134217600):=
  (join plan1_5bRL_part1_cover plan1_5bRL_part2_cover)
def plan1_5bRR_part1:Plan:=⟨(1542453821/134217600),(10286562673/894784000),2,13,8,4,10,11,0,164158055,12054566,627639984,100000000000,835620555556800,(2178517867717/175500859696742400),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem plan1_5bRR_part1_valid:Valid plan1_5bRR_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_part1_cover:Covers 8 4 10 11 0 (1542453821/134217600) (10286562673/894784000):=
  cover_leaf plan1_5bRR_part1 plan1_5bRR_part1_valid (by unfold Priced;decide +kernel)
def plan1_5bRR_part2:Plan:=⟨(10286562673/894784000),(61729987637/5368704000),2,13,8,4,10,11,0,164153909,12056639,627639984,100000000000,835620555556800,(217848275317/17550085969674240),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem plan1_5bRR_part2_valid:Valid plan1_5bRR_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_part2_cover:Covers 8 4 10 11 0 (10286562673/894784000) (61729987637/5368704000):=
  cover_leaf plan1_5bRR_part2 plan1_5bRR_part2_valid (by unfold Priced;decide +kernel)
def plan1_5bRR_part3:Plan:=⟨(61729987637/5368704000),(15435149809/1342176000),2,13,8,4,10,11,0,164149765,12058711,627639984,100000000000,835620555556800,(1089223827781/87750429848371200),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem plan1_5bRR_part3_valid:Valid plan1_5bRR_part3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_part3_cover:Covers 8 4 10 11 0 (61729987637/5368704000) (15435149809/1342176000):=
  cover_leaf plan1_5bRR_part3 plan1_5bRR_part3_valid (by unfold Priced;decide +kernel)
def plan1_5bRR_part4:Plan:=⟨(15435149809/1342176000),(4116747389/357913600),2,13,8,4,10,11,0,164145619,12060784,627639984,100000000000,835620555556800,(435682508203/35100171939348480),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem plan1_5bRR_part4_valid:Valid plan1_5bRR_part4:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_part4_cover:Covers 8 4 10 11 0 (15435149809/1342176000) (4116747389/357913600):=
  cover_leaf plan1_5bRR_part4 plan1_5bRR_part4_valid (by unfold Priced;decide +kernel)
def plan1_5bRR_part5:Plan:=⟨(4116747389/357913600),(30880911217/2684352000),2,13,8,4,10,11,0,164141475,12062856,627639984,100000000000,835620555556800,(726125814469/58500286565580800),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem plan1_5bRR_part5_valid:Valid plan1_5bRR_part5:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_part5_cover:Covers 8 4 10 11 0 (4116747389/357913600) (30880911217/2684352000):=
  cover_leaf plan1_5bRR_part5 plan1_5bRR_part5_valid (by unfold Priced;decide +kernel)
def plan1_5bRR_part6:Plan:=⟨(30880911217/2684352000),(61772434033/5368704000),2,13,8,4,10,11,0,164137329,12064929,627639984,100000000000,835620555556800,(36305705481/2925014328279040),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem plan1_5bRR_part6_valid:Valid plan1_5bRR_part6:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_part6_cover:Covers 8 4 10 11 0 (30880911217/2684352000) (61772434033/5368704000):=
  cover_leaf plan1_5bRR_part6 plan1_5bRR_part6_valid (by unfold Priced;decide +kernel)
def plan1_5bRR_part7:Plan:=⟨(61772434033/5368704000),(24711095933/2147481600),2,13,8,4,10,11,0,164135257,12065965,627639984,100000000000,835620555556800,(272290597507/21937607462092800),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem plan1_5bRR_part7_valid:Valid plan1_5bRR_part7:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_part7_cover:Covers 8 4 10 11 0 (61772434033/5368704000) (24711095933/2147481600):=
  cover_leaf plan1_5bRR_part7 plan1_5bRR_part7_valid (by unfold Priced;decide +kernel)
def plan1_5bRR_part8:Plan:=⟨(24711095933/2147481600),(11508/1000),2,13,8,4,10,11,0,164133183,12067002,627639984,100000000000,835620555556800,(726102404771/58500286565580800),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem plan1_5bRR_part8_valid:Valid plan1_5bRR_part8:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_part8_cover:Covers 8 4 10 11 0 (24711095933/2147481600) (11508/1000):=
  cover_leaf plan1_5bRR_part8 plan1_5bRR_part8_valid (by unfold Priced;decide +kernel)
theorem plan1_5bRR_cover:Covers 8 4 10 11 0 (1542453821/134217600) (11508/1000):=
  (join (join (join (join (join (join (join plan1_5bRR_part1_cover plan1_5bRR_part2_cover) plan1_5bRR_part3_cover) plan1_5bRR_part4_cover) plan1_5bRR_part5_cover) plan1_5bRR_part6_cover) plan1_5bRR_part7_cover) plan1_5bRR_part8_cover)
theorem plan1_5bR_cover:Covers 8 4 10 11 0 (770702621/67108800) (11508/1000):=
  join plan1_5bRL_cover plan1_5bRR_cover
theorem plan1_5b_cover:Covers 8 4 10 11 0 (384827021/33554400) (11508/1000):=
  join plan1_5bL_cover plan1_5bR_cover
theorem cover1:Covers 8 4 10 11 0 (11534323/1048575) (11508/1000):=(join (join plan1_0_cover (join (join plan1_1a_cover plan1_1b_cover) plan1_2_cover)) (join plan1_3_cover (join plan1_4_cover (join plan1_5a_cover plan1_5b_cover))))
def plan2_0:Plan:=⟨(10485748/1048575),(458227191/44739200),1,7,8,8,9,10,1,124765013,10739700,806076700,100000000000,474133333376000,(224948493499/52014318878720000),⟨28229166667,2864583333,11041666667,0,10832226256,7082226256,0,442708333⟩⟩
theorem plan2_0_valid:Valid plan2_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_0_cover:Covers 8 8 9 10 1 (10485748/1048575) (458227191/44739200):=
  cover_leaf plan2_0 plan2_0_valid (by unfold Priced;decide +kernel)
def plan2_1:Plan:=⟨(458227191/44739200),(111274759/10737408),2,10,8,8,9,10,1,148803355,10866676,697677152,100000000000,673800000000000,(20220944687187/2341016055473766400),⟨18437500000,2093750000,5875000000,0,6659539474,4284539474,0,140625000⟩⟩
theorem plan2_1_valid:Valid plan2_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_1_cover:Covers 8 8 9 10 1 (458227191/44739200) (111274759/10737408):=
  cover_leaf plan2_1 plan2_1_valid (by unfold Priced;decide +kernel)
def plan2_2_part1:Plan:=⟨(111274759/10737408),(1865414593/178956800),2,11,8,8,9,10,1,154586539,10930164,674517718,10000000000,71456111584000,(4438323823151/452661178028523520),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_2_part1_valid:Valid plan2_2_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_2_part1_cover:Covers 8 8 9 10 1 (111274759/10737408) (1865414593/178956800):=
  cover_leaf plan2_2_part1 plan2_2_part1_valid (by unfold Priced;decide +kernel)
def plan2_2_part2:Plan:=⟨(1865414593/178956800),(22696571/2164800),2,11,8,8,9,10,1,154459563,10993652,674517718,10000000000,71456111584000,(22180177181419/2263305890142617600),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_2_part2_valid:Valid plan2_2_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_2_part2_cover:Covers 8 8 9 10 1 (1865414593/178956800) (22696571/2164800):=
  cover_leaf plan2_2_part2 plan2_2_part2_valid (by unfold Priced;decide +kernel)
theorem plan2_2_cover:Covers 8 8 9 10 1 (111274759/10737408) (22696571/2164800):=
  (join plan2_2_part1_cover plan2_2_part2_cover)
def plan2_3_part1:Plan:=⟨(22696571/2164800),(5661255437/536870400),2,11,8,8,9,10,1,154332587,11057140,674517718,10000000000,71456111584000,(22168735247083/2263305890142617600),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_3_part1_valid:Valid plan2_3_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_3_part1_cover:Covers 8 8 9 10 1 (22696571/2164800) (5661255437/536870400):=
  cover_leaf plan2_3_part1 plan2_3_part1_valid (by unfold Priced;decide +kernel)
def plan2_3_part2:Plan:=⟨(5661255437/536870400),(23145371/2182400),2,11,8,8,9,10,1,154205611,11120628,674517718,10000000000,71456111584000,(22157293312747/2263305890142617600),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_3_part2_valid:Valid plan2_3_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_3_part2_cover:Covers 8 8 9 10 1 (5661255437/536870400) (23145371/2182400):=
  cover_leaf plan2_3_part2 plan2_3_part2_valid (by unfold Priced;decide +kernel)
theorem plan2_3_cover:Covers 8 8 9 10 1 (22696571/2164800) (23145371/2182400):=
  (join plan2_3_part1_cover plan2_3_part2_cover)
def plan2_4990:Plan:=⟨(23145371/2182400),(1145253419/107374080),2,10,8,8,9,10,1,148168475,11184116,695686630,100000000000,663271429104000,(20168352815187/2334336971964416000),⟨0,0,0,0,44642857,2946428571,0,290178571⟩⟩
theorem plan2_4990_valid:Valid plan2_4990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_4990_cover:Covers 8 8 9 10 1 (23145371/2182400) (1145253419/107374080):=
  cover_leaf plan2_4990 plan2_4990_valid (by unfold Priced;decide +kernel)
def plan2_4991:Plan:=⟨(1145253419/107374080),(1439693231/134217600),2,10,8,8,9,10,1,148041499,11247604,693707434,100000000000,663271429104000,(20157834440787/2327695892204748800),⟨0,0,0,0,44642857,2946428571,0,290178571⟩⟩
theorem plan2_4991_valid:Valid plan2_4991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_4991_cover:Covers 8 8 9 10 1 (1145253419/107374080) (1439693231/134217600):=
  cover_leaf plan2_4991 plan2_4991_valid (by unfold Priced;decide +kernel)
theorem plan2_4_cover:Covers 8 8 9 10 1 (23145371/2182400) (1439693231/134217600):=
 join plan2_4990_cover plan2_4991_cover
def plan2_5_part1:Plan:=⟨(1439693231/134217600),(1930426251/178956800),2,11,8,8,9,10,1,153824683,11311092,672656978,10000000000,71456111584000,(2207727956961/225706228276264960),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_5_part1_valid:Valid plan2_5_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_5_part1_cover:Covers 8 8 9 10 1 (1439693231/134217600) (1930426251/178956800):=
  cover_leaf plan2_5_part1 plan2_5_part1_valid (by unfold Priced;decide +kernel)
def plan2_5_part2:Plan:=⟨(1930426251/178956800),(264717481/24403200),2,11,8,8,9,10,1,153697707,11374580,672656978,10000000000,71456111584000,(11032994812773/1128531141381324800),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_5_part2_valid:Valid plan2_5_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_5_part2_cover:Covers 8 8 9 10 1 (1930426251/178956800) (264717481/24403200):=
  cover_leaf plan2_5_part2 plan2_5_part2_valid (by unfold Priced;decide +kernel)
theorem plan2_5_cover:Covers 8 8 9 10 1 (1439693231/134217600) (264717481/24403200):=
  (join plan2_5_part1_cover plan2_5_part2_cover)
def plan2_6_part1:Plan:=⟨(264717481/24403200),(5856290411/536870400),2,11,8,8,9,10,1,153570731,11438068,670806475,10000000000,71456111584000,(11027349840741/1125426512527360000),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_6_part1_valid:Valid plan2_6_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_6_part1_cover:Covers 8 8 9 10 1 (264717481/24403200) (5856290411/536870400):=
  cover_leaf plan2_6_part1 plan2_6_part1_valid (by unfold Priced;decide +kernel)
def plan2_6_part2:Plan:=⟨(5856290411/536870400),(24536651/2236960),2,11,8,8,9,10,1,153443755,11501556,670806475,10000000000,71456111584000,(11021704868709/1125426512527360000),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_6_part2_valid:Valid plan2_6_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_6_part2_cover:Covers 8 8 9 10 1 (5856290411/536870400) (24536651/2236960):=
  cover_leaf plan2_6_part2 plan2_6_part2_valid (by unfold Priced;decide +kernel)
theorem plan2_6_cover:Covers 8 8 9 10 1 (264717481/24403200) (24536651/2236960):=
  (join plan2_6_part1_cover plan2_6_part2_cover)
def plan2_7_part1:Plan:=⟨(24536651/2236960),(5921302069/536870400),2,11,8,8,9,10,1,153316779,11565044,670806475,10000000000,71456111584000,(11016059896677/1125426512527360000),⟨0,0,0,0,0,251972854,0,25197285⟩⟩
theorem plan2_7_part1_valid:Valid plan2_7_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_7_part1_cover:Covers 8 8 9 10 1 (24536651/2236960) (5921302069/536870400):=
  cover_leaf plan2_7_part1 plan2_7_part1_valid (by unfold Priced;decide +kernel)
def plan2_7_part2:Plan:=⟨(5921302069/536870400),(2976903949/268435200),2,11,8,8,9,10,1,153189803,11628532,670806475,10000000000,71456111584000,(2202082984929/225085302505472000),⟨0,0,0,0,0,251972854,0,25197285⟩⟩
theorem plan2_7_part2_valid:Valid plan2_7_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_7_part2_cover:Covers 8 8 9 10 1 (5921302069/536870400) (2976903949/268435200):=
  cover_leaf plan2_7_part2 plan2_7_part2_valid (by unfold Priced;decide +kernel)
theorem plan2_7_cover:Covers 8 8 9 10 1 (24536651/2236960) (2976903949/268435200):=
  (join plan2_7_part1_cover plan2_7_part2_cover)
def plan2_8:Plan:=⟨(2976903949/268435200),(1504704889/134217600),2,13,8,8,9,10,1,164756173,11755507,630887802,100000000000,820733333376000,(2625586536077/211690818518384640),⟨0,0,0,0,0,1927083333,0,192708333⟩⟩
theorem plan2_8_valid:Valid plan2_8:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_8_cover:Covers 8 8 9 10 1 (2976903949/268435200) (1504704889/134217600):=
  cover_leaf plan2_8 plan2_8_valid (by unfold Priced;decide +kernel)
def plan2_9A:Plan:=⟨(1504704889/134217600),(1013971869/89478400),2,12,8,8,9,10,1,158592061,11882483,647644471,100000000000,767482609241600,(12008039130989/1086567118117273600),⟨0,0,0,0,0,2133152174,0,213315217⟩⟩
theorem plan2_9A_valid:Valid plan2_9A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_9A_cover:Covers 8 8 9 10 1 (1504704889/134217600) (1013971869/89478400):=
  cover_leaf plan2_9A plan2_9A_valid (by unfold Priced;decide +kernel)
def plan2_9B:Plan:=⟨(1013971869/89478400),(768605359/67108800),0,5,8,8,9,10,1,118203199,12009459,811441608,100000000000,410066666662400,(11567094503/3545242481459200),⟨0,0,0,0,0,7760416667,0,776041667⟩⟩
theorem plan2_9B_valid:Valid plan2_9B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_9B_cover:Covers 8 8 9 10 1 (1013971869/89478400) (768605359/67108800):=
  cover_leaf plan2_9B plan2_9B_valid (by unfold Priced;decide +kernel)
theorem plan2_9_cover:Covers 8 8 9 10 1 (1504704889/134217600) (768605359/67108800):=
  join plan2_9A_cover plan2_9B_cover
def plan2_10:Plan:=⟨(768605359/67108800),(200277797/16777200),0,5,8,8,9,10,1,118203199,12517363,803420761,10000000000,41006666662400,(34701283509/10530596598579200),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem plan2_10_valid:Valid plan2_10:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_10_cover:Covers 8 8 9 10 1 (768605359/67108800) (200277797/16777200):=
  cover_leaf plan2_10 plan2_10_valid (by unfold Priced;decide +kernel)
def plan2_11:Plan:=⟨(200277797/16777200),(38797271/2796200),0,5,8,8,9,10,1,118203199,14548977,763186818,10000000000,41006666662400,(11567094503/3334414086963200),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem plan2_11_valid:Valid plan2_11:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_11_cover:Covers 8 8 9 10 1 (200277797/16777200) (38797271/2796200):=
  cover_leaf plan2_11 plan2_11_valid (by unfold Priced;decide +kernel)
def plan2_12:Plan:=⟨(38797271/2796200),(74448821/4194300),0,5,8,8,9,10,1,118203199,18612206,695686630,10000000000,41006666662400,(34701283509/9118503796736000),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem plan2_12_valid:Valid plan2_12:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_12_cover:Covers 8 8 9 10 1 (38797271/2796200) (74448821/4194300):=
  cover_leaf plan2_12 plan2_12_valid (by unfold Priced;decide +kernel)
theorem cover2:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):=(join (join (join plan2_0_cover (join plan2_1_cover plan2_2_cover)) (join plan2_3_cover (join plan2_4_cover plan2_5_cover))) (join (join plan2_6_cover (join plan2_7_cover plan2_8_cover)) (join (join plan2_9_cover plan2_10_cover) (join plan2_11_cover plan2_12_cover))))
def plan3_0:Plan:=⟨(9437173/1048575),(25515321/2796200),2,5,6,6,8,9,0,121849415,9568246,845193112,10000000000,45189999995200,(3084095955267/708999370086809600),⟨0,0,0,0,830113636,1883493230,150000000,16666667⟩⟩
theorem plan3_0_valid:Valid plan3_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan3_0_cover:Covers 6 6 8 9 0 (9437173/1048575) (25515321/2796200):=
  cover_leaf plan3_0 plan3_0_valid (by unfold Priced;decide +kernel)
def plan3_1:Plan:=⟨(25515321/2796200),(38797271/4194300),2,7,6,6,8,9,0,133407591,9699318,782787142,100000000000,531500000228800,(477372500689/82081181020979200),⟨0,0,0,0,4852500000,4852500000,1875000000,208333333⟩⟩
theorem plan3_1_valid:Valid plan3_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan3_1_cover:Covers 6 6 8 9 0 (25515321/2796200) (38797271/4194300):=
  cover_leaf plan3_1 plan3_1_valid (by unfold Priced;decide +kernel)
def plan3_2:Plan:=⟨(38797271/4194300),(78643121/8388600),2,9,6,6,8,9,0,144965765,9830391,728963158,10000000000,61750000016000,(9320887127809/1222997235780812800),⟨0,0,0,0,235535714,235535714,225000000,25000000⟩⟩
theorem plan3_2_valid:Valid plan3_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan3_2_cover:Covers 6 6 8 9 0 (38797271/4194300) (78643121/8388600):=
  cover_leaf plan3_2 plan3_2_valid (by unfold Priced;decide +kernel)
def plan3_3:Plan:=⟨(78643121/8388600),(19/2),2,9,6,6,8,9,0,144703621,9961463,726790390,10000000000,61750000016000,(9310486564609/1219351935975424000),⟨0,0,0,0,235535714,235535714,225000000,25000000⟩⟩
theorem plan3_3_valid:Valid plan3_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan3_3_cover:Covers 6 6 8 9 0 (78643121/8388600) (19/2):=
  cover_leaf plan3_3 plan3_3_valid (by unfold Priced;decide +kernel)
theorem cover3:Covers 6 6 8 9 0 (9437173/1048575) (19/2):=(join (join plan3_0_cover plan3_1_cover) (join plan3_2_cover plan3_3_cover))
def plan4_0:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,4,8,10,0,119752265,10616821,833634905,10000000000,46337142854400,(6082858026587/1398607286632448000),⟨1417857143,153125000,222321429,0,1178125000,0,1247321429,6919643⟩⟩
theorem plan4_0_valid:Valid plan4_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_0_cover:Covers 8 4 8 10 0 (10485748/1048575) (28311521/2796200):=
  cover_leaf plan4_0 plan4_0_valid (by unfold Priced;decide +kernel)
def plan4_1990:Plan:=⟨(28311521/2796200),(34183541/3355440),2,5,8,4,8,10,0,119621193,10682357,833634905,10000000000,46337142854400,(1215864838879/279721457326489600),⟨1417857143,153125000,222321429,0,1247321429,0,1247321429,6919643⟩⟩
theorem plan4_1990_valid:Valid plan4_1990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_1990_cover:Covers 8 4 8 10 0 (28311521/2796200) (34183541/3355440):=
  cover_leaf plan4_1990 plan4_1990_valid (by unfold Priced;decide +kernel)
def plan4_1991A:Plan:=⟨(34183541/3355440),(114294663/11184800),2,9,8,4,8,10,0,143196297,10715125,722483479,100000000000,633657142854400,(2302913915183/303031534590361600),⟨18642857143,1531250000,3116071429,0,5631696429,0,5631696429,158482143⟩⟩
theorem plan4_1991A_valid:Valid plan4_1991A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_1991A_cover:Covers 8 4 8 10 0 (34183541/3355440) (114294663/11184800):=
  cover_leaf plan4_1991A plan4_1991A_valid (by unfold Priced;decide +kernel)
def plan4_1991B:Plan:=⟨(114294663/11184800),(42991571/4194300),2,9,8,4,8,10,0,143130761,10747893,720349109,100000000000,633657142854400,(460456554147/60427262985502720),⟨18642857143,1531250000,3116071429,0,5631696429,0,5631696429,158482143⟩⟩
theorem plan4_1991B_valid:Valid plan4_1991B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_1991B_cover:Covers 8 4 8 10 0 (114294663/11184800) (42991571/4194300):=
  cover_leaf plan4_1991B plan4_1991B_valid (by unfold Priced;decide +kernel)
theorem plan4_1991_cover:Covers 8 4 8 10 0 (34183541/3355440) (42991571/4194300):=
  join plan4_1991A_cover plan4_1991B_cover
theorem plan4_1_cover:Covers 8 4 8 10 0 (28311521/2796200) (42991571/4194300):=
 join plan4_1990_cover plan4_1991_cover
def plan4_2_part1:Plan:=⟨(42991571/4194300),(344981147/33554400),2,9,8,4,8,10,0,143065225,10780661,720349109,10000000000,63365714508800,(2301651626287/302136314927513600),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_2_part1_valid:Valid plan4_2_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_2_part1_cover:Covers 8 4 8 10 0 (42991571/4194300) (344981147/33554400):=
  cover_leaf plan4_2_part1 plan4_2_part1_valid (by unfold Priced;decide +kernel)
def plan4_2_part2:Plan:=⟨(344981147/33554400),(57671621/5592400),2,9,8,4,8,10,0,142999689,10813429,720349109,10000000000,63365714508800,(2301020481839/302136314927513600),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_2_part2_valid:Valid plan4_2_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_2_part2_cover:Covers 8 4 8 10 0 (344981147/33554400) (57671621/5592400):=
  cover_leaf plan4_2_part2 plan4_2_part2_valid (by unfold Priced;decide +kernel)
theorem plan4_2_cover:Covers 8 4 8 10 0 (42991571/4194300) (57671621/5592400):=
  (join plan4_2_part1_cover plan4_2_part2_cover)
def plan4_3LA:Plan:=⟨(57671621/5592400),(63009821/6100800),2,9,8,4,8,10,0,142966921,10829813,720349109,100000000000,633657142854400,(24217946417/3180382262394880),⟨18642857143,1531250000,3116071429,0,4046875000,0,5631696429,158482143⟩⟩
theorem plan4_3LA_valid:Valid plan4_3LA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_3LA_cover:Covers 8 4 8 10 0 (57671621/5592400) (63009821/6100800):=
  cover_leaf plan4_3LA plan4_3LA_valid (by unfold Priced;decide +kernel)
def plan4_3LB:Plan:=⟨(63009821/6100800),(69415661/6710880),2,9,8,4,8,10,0,142934151,10846198,720349109,100000000000,633657142854400,(230038931813/30213631492751360),⟨18642857143,1531250000,3116071429,0,4046875000,0,5631696429,158482143⟩⟩
theorem plan4_3LB_valid:Valid plan4_3LB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_3LB_cover:Covers 8 4 8 10 0 (63009821/6100800) (69415661/6710880):=
  cover_leaf plan4_3LB plan4_3LB_valid (by unfold Priced;decide +kernel)
theorem plan4_3L_cover:Covers 8 4 8 10 0 (57671621/5592400) (69415661/6710880):=
  join plan4_3LA_cover plan4_3LB_cover
def plan4_3RA:Plan:=⟨(69415661/6710880),(231735063/22369600),2,11,8,4,8,10,0,154721703,10862582,676388782,100000000000,728400000000000,(22203798878959/2269584139118182400),⟨20875000000,1531250000,3562500000,0,1772321429,0,3803571429,203125000⟩⟩
theorem plan4_3RA_valid:Valid plan4_3RA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_3RA_cover:Covers 8 4 8 10 0 (69415661/6710880) (231735063/22369600):=
  cover_leaf plan4_3RA plan4_3RA_valid (by unfold Priced;decide +kernel)
def plan4_3RB:Plan:=⟨(231735063/22369600),(87031721/8388600),2,11,8,4,8,10,0,154688935,10878966,674517718,100000000000,728400000000000,(22200846121711/2263305890142617600),⟨20875000000,1531250000,3562500000,0,1772321429,0,3803571429,203125000⟩⟩
theorem plan4_3RB_valid:Valid plan4_3RB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_3RB_cover:Covers 8 4 8 10 0 (231735063/22369600) (87031721/8388600):=
  cover_leaf plan4_3RB plan4_3RB_valid (by unfold Priced;decide +kernel)
theorem plan4_3R_cover:Covers 8 4 8 10 0 (69415661/6710880) (87031721/8388600):=
  join plan4_3RA_cover plan4_3RB_cover
theorem plan4_3_cover:Covers 8 4 8 10 0 (57671621/5592400) (87031721/8388600):=
  join plan4_3L_cover plan4_3R_cover
def plan4_4L_part1:Plan:=⟨(87031721/8388600),(697302347/67108800),2,10,8,4,8,10,0,148746007,10895350,697677152,100000000000,680228571801600,(20216194122237/2341016055473766400),⟨19758928571,1531250000,3339285714,0,2878289474,0,4686325188,180803571⟩⟩
theorem plan4_4L_part1_valid:Valid plan4_4L_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_4L_part1_cover:Covers 8 4 8 10 0 (87031721/8388600) (697302347/67108800):=
  cover_leaf plan4_4L_part1 plan4_4L_part1_valid (by unfold Priced;decide +kernel)
def plan4_4L_part2:Plan:=⟨(697302347/67108800),(116391821/11184800),2,11,8,4,8,10,0,154623399,10911734,674517718,100000000000,728400000000000,(4438988121443/452661178028523520),⟨20875000000,1531250000,3562500000,0,1772321429,0,3803571429,203125000⟩⟩
theorem plan4_4L_part2_valid:Valid plan4_4L_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_4L_part2_cover:Covers 8 4 8 10 0 (697302347/67108800) (116391821/11184800):=
  cover_leaf plan4_4L_part2 plan4_4L_part2_valid (by unfold Priced;decide +kernel)
theorem plan4_4L_cover:Covers 8 4 8 10 0 (87031721/8388600) (116391821/11184800):=
  (join plan4_4L_part1_cover plan4_4L_part2_cover)
def plan4_4R_L:Plan:=⟨(116391821/11184800),(139879901/13421760),2,11,8,4,8,10,0,154590631,10928118,674517718,100000000000,728400000000000,(22191987849967/2263305890142617600),⟨20875000000,1531250000,3562500000,0,1772321429,0,3803571429,203125000⟩⟩
theorem plan4_4R_L_valid:Valid plan4_4R_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_4R_L_cover:Covers 8 4 8 10 0 (116391821/11184800) (139879901/13421760):=
  cover_leaf plan4_4R_L plan4_4R_L_valid (by unfold Priced;decide +kernel)
def plan4_4R_R:Plan:=⟨(139879901/13421760),(175112021/16777200),2,13,8,4,8,10,0,166378183,10944502,635823045,100000000000,829542857156800,(3309642018997/266683514093568000),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem plan4_4R_R_valid:Valid plan4_4R_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_4R_R_cover:Covers 8 4 8 10 0 (139879901/13421760) (175112021/16777200):=
  cover_leaf plan4_4R_R plan4_4R_R_valid (by unfold Priced;decide +kernel)
theorem plan4_4R_cover:Covers 8 4 8 10 0 (116391821/11184800) (175112021/16777200):=
  join plan4_4R_L_cover plan4_4R_R_cover
theorem plan4_4_cover:Covers 8 4 8 10 0 (87031721/8388600) (175112021/16777200):=
  join plan4_4L_cover plan4_4R_cover
def plan4_5990L:Plan:=⟨(175112021/16777200),(233832221/22369600),2,13,8,4,8,10,0,166345415,10960886,635823045,100000000000,829542857156800,(3309214888117/266683514093568000),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem plan4_5990L_valid:Valid plan4_5990L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5990L_cover:Covers 8 4 8 10 0 (175112021/16777200) (233832221/22369600):=
  cover_leaf plan4_5990L plan4_5990L_valid (by unfold Priced;decide +kernel)
def plan4_5990R_part1:Plan:=⟨(233832221/22369600),(280808381/26843520),2,11,8,4,8,10,0,154508711,10969078,674517718,100000000000,728400000000000,(22184605956847/2263305890142617600),⟨20875000000,1531250000,3562500000,0,1772321429,0,3803571429,203125000⟩⟩
theorem plan4_5990R_part1_valid:Valid plan4_5990R_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5990R_part1_cover:Covers 8 4 8 10 0 (233832221/22369600) (280808381/26843520):=
  cover_leaf plan4_5990R_part1 plan4_5990R_part1_valid (by unfold Priced;decide +kernel)
def plan4_5990R_part2:Plan:=⟨(280808381/26843520),(351272621/33554400),2,13,8,4,8,10,0,166312647,10977270,635823045,100000000000,829542857156800,(3308787757237/266683514093568000),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem plan4_5990R_part2_valid:Valid plan4_5990R_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5990R_part2_cover:Covers 8 4 8 10 0 (280808381/26843520) (351272621/33554400):=
  cover_leaf plan4_5990R_part2 plan4_5990R_part2_valid (by unfold Priced;decide +kernel)
theorem plan4_5990R_cover:Covers 8 4 8 10 0 (233832221/22369600) (351272621/33554400):=
  (join plan4_5990R_part1_cover plan4_5990R_part2_cover)
theorem plan4_5990_cover:Covers 8 4 8 10 0 (175112021/16777200) (351272621/33554400):=
  join plan4_5990L_cover plan4_5990R_cover
def plan4_5991L_L:Plan:=⟨(351272621/33554400),(468713021/44739200),2,13,8,4,8,10,0,166296263,10985462,635823045,100000000000,829542857156800,(3308574191797/266683514093568000),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem plan4_5991L_L_valid:Valid plan4_5991L_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5991L_L_cover:Covers 8 4 8 10 0 (351272621/33554400) (468713021/44739200):=
  cover_leaf plan4_5991L_L plan4_5991L_L_valid (by unfold Priced;decide +kernel)
def plan4_5991L_R_part1:Plan:=⟨(468713021/44739200),(562665341/53687040),2,13,8,4,8,10,0,166288071,10989558,634169407,100000000000,829542857156800,(3308467409077/265989928045772800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem plan4_5991L_R_part1_valid:Valid plan4_5991L_R_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5991L_R_part1_cover:Covers 8 4 8 10 0 (468713021/44739200) (562665341/53687040):=
  cover_leaf plan4_5991L_R_part1 plan4_5991L_R_part1_valid (by unfold Priced;decide +kernel)
def plan4_5991L_R_part2:Plan:=⟨(562665341/53687040),(703593821/67108800),2,13,8,4,8,10,0,166279879,10993654,634169407,100000000000,829542857156800,(3308360626357/265989928045772800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem plan4_5991L_R_part2_valid:Valid plan4_5991L_R_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5991L_R_part2_cover:Covers 8 4 8 10 0 (562665341/53687040) (703593821/67108800):=
  cover_leaf plan4_5991L_R_part2 plan4_5991L_R_part2_valid (by unfold Priced;decide +kernel)
theorem plan4_5991L_R_cover:Covers 8 4 8 10 0 (468713021/44739200) (703593821/67108800):=
  (join plan4_5991L_R_part1_cover plan4_5991L_R_part2_cover)
theorem plan4_5991L_cover:Covers 8 4 8 10 0 (351272621/33554400) (703593821/67108800):=
  join plan4_5991L_L_cover plan4_5991L_R_cover
def plan4_5991RL_part1:Plan:=⟨(703593821/67108800),(938474621/89478400),2,13,8,4,8,10,0,166271687,10997750,634169407,100000000000,829542857156800,(3308253843637/265989928045772800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem plan4_5991RL_part1_valid:Valid plan4_5991RL_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5991RL_part1_cover:Covers 8 4 8 10 0 (703593821/67108800) (938474621/89478400):=
  cover_leaf plan4_5991RL_part1 plan4_5991RL_part1_valid (by unfold Priced;decide +kernel)
def plan4_5991RL_part2:Plan:=⟨(938474621/89478400),(1126379261/107374080),2,13,8,4,8,10,0,166267591,10999798,634169407,100000000000,829542857156800,(3308200452277/265989928045772800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem plan4_5991RL_part2_valid:Valid plan4_5991RL_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5991RL_part2_cover:Covers 8 4 8 10 0 (938474621/89478400) (1126379261/107374080):=
  cover_leaf plan4_5991RL_part2 plan4_5991RL_part2_valid (by unfold Priced;decide +kernel)
def plan4_5991RL_part3:Plan:=⟨(1126379261/107374080),(1408236221/134217600),2,13,8,4,8,10,0,166263495,11001846,634169407,100000000000,829542857156800,(3308147060917/265989928045772800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem plan4_5991RL_part3_valid:Valid plan4_5991RL_part3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5991RL_part3_cover:Covers 8 4 8 10 0 (1126379261/107374080) (1408236221/134217600):=
  cover_leaf plan4_5991RL_part3 plan4_5991RL_part3_valid (by unfold Priced;decide +kernel)
theorem plan4_5991RL_cover:Covers 8 4 8 10 0 (703593821/67108800) (1408236221/134217600):=
  (join (join plan4_5991RL_part1_cover plan4_5991RL_part2_cover) plan4_5991RL_part3_cover)
def plan4_5991RR_L_part1:Plan:=⟨(1408236221/134217600),(1877997821/178956800),2,13,8,4,8,10,0,166259399,11003894,634169407,100000000000,829542857156800,(3308093669557/265989928045772800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem plan4_5991RR_L_part1_valid:Valid plan4_5991RR_L_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5991RR_L_part1_cover:Covers 8 4 8 10 0 (1408236221/134217600) (1877997821/178956800):=
  cover_leaf plan4_5991RR_L_part1 plan4_5991RR_L_part1_valid (by unfold Priced;decide +kernel)
def plan4_5991RR_L_part2:Plan:=⟨(1877997821/178956800),(2817521021/268435200),2,13,8,4,8,10,0,166255303,11005942,634169407,100000000000,829542857156800,(3308040278197/265989928045772800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem plan4_5991RR_L_part2_valid:Valid plan4_5991RR_L_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5991RR_L_part2_cover:Covers 8 4 8 10 0 (1877997821/178956800) (2817521021/268435200):=
  cover_leaf plan4_5991RR_L_part2 plan4_5991RR_L_part2_valid (by unfold Priced;decide +kernel)
theorem plan4_5991RR_L_cover:Covers 8 4 8 10 0 (1408236221/134217600) (2817521021/268435200):=
  (join plan4_5991RR_L_part1_cover plan4_5991RR_L_part2_cover)
def plan4_5991RR_R_part1:Plan:=⟨(2817521021/268435200),(3757044221/357913600),2,13,8,4,8,10,0,166253255,11006966,634169407,100000000000,829542857156800,(3308013582517/265989928045772800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem plan4_5991RR_R_part1_valid:Valid plan4_5991RR_R_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5991RR_R_part1_cover:Covers 8 4 8 10 0 (2817521021/268435200) (3757044221/357913600):=
  cover_leaf plan4_5991RR_R_part1 plan4_5991RR_R_part1_valid (by unfold Priced;decide +kernel)
def plan4_5991RR_R_part2:Plan:=⟨(3757044221/357913600),(5636090621/536870400),2,13,8,4,8,10,0,166251207,11007990,634169407,100000000000,829542857156800,(3307986886837/265989928045772800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem plan4_5991RR_R_part2_valid:Valid plan4_5991RR_R_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5991RR_R_part2_cover:Covers 8 4 8 10 0 (3757044221/357913600) (5636090621/536870400):=
  cover_leaf plan4_5991RR_R_part2 plan4_5991RR_R_part2_valid (by unfold Priced;decide +kernel)
def plan4_5991RR_R_part3:Plan:=⟨(5636090621/536870400),(11273229821/1073740800),2,13,8,4,8,10,0,166249159,11009014,634169407,100000000000,829542857156800,(3307960191157/265989928045772800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem plan4_5991RR_R_part3_valid:Valid plan4_5991RR_R_part3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5991RR_R_part3_cover:Covers 8 4 8 10 0 (5636090621/536870400) (11273229821/1073740800):=
  cover_leaf plan4_5991RR_R_part3 plan4_5991RR_R_part3_valid (by unfold Priced;decide +kernel)
def plan4_5991RR_R_part4:Plan:=⟨(11273229821/1073740800),(21/2),2,13,8,4,8,10,0,166247111,11010038,634169407,100000000000,829542857156800,(3307933495477/265989928045772800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem plan4_5991RR_R_part4_valid:Valid plan4_5991RR_R_part4:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5991RR_R_part4_cover:Covers 8 4 8 10 0 (11273229821/1073740800) (21/2):=
  cover_leaf plan4_5991RR_R_part4 plan4_5991RR_R_part4_valid (by unfold Priced;decide +kernel)
theorem plan4_5991RR_R_cover:Covers 8 4 8 10 0 (2817521021/268435200) (21/2):=
  (join (join (join plan4_5991RR_R_part1_cover plan4_5991RR_R_part2_cover) plan4_5991RR_R_part3_cover) plan4_5991RR_R_part4_cover)
theorem plan4_5991RR_cover:Covers 8 4 8 10 0 (1408236221/134217600) (21/2):=
  join plan4_5991RR_L_cover plan4_5991RR_R_cover
theorem plan4_5991R_cover:Covers 8 4 8 10 0 (703593821/67108800) (21/2):=
  join plan4_5991RL_cover plan4_5991RR_cover
theorem plan4_5991_cover:Covers 8 4 8 10 0 (351272621/33554400) (21/2):=
  join plan4_5991L_cover plan4_5991R_cover
theorem plan4_5_cover:Covers 8 4 8 10 0 (175112021/16777200) (21/2):=
 join plan4_5990_cover plan4_5991_cover
theorem cover4:Covers 8 4 8 10 0 (10485748/1048575) (21/2):=(join (join plan4_0_cover (join plan4_1_cover plan4_2_cover)) (join plan4_3_cover (join plan4_4_cover plan4_5_cover)))
def plan5_0_part1:Plan:=⟨(10485748/1048575),(169239977/16777200),2,9,8,4,9,10,0,143471549,10577499,722483479,10000000000,63365714355200,(2305564729569/303031534590361600),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem plan5_0_part1_valid:Valid plan5_0_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_0_part1_cover:Covers 8 4 9 10 0 (10485748/1048575) (169239977/16777200):=
  cover_leaf plan5_0_part1 plan5_0_part1_valid (by unfold Priced;decide +kernel)
def plan5_0_part2:Plan:=⟨(169239977/16777200),(28451331/2796200),2,7,8,4,9,10,0,131467727,10669250,772862730,100000000000,545314285713600,(15080567468701/2593296991911936000),⟨16410714286,1531250000,2669642857,0,6715909091,7854301948,0,113839286⟩⟩
theorem plan5_0_part2_valid:Valid plan5_0_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_0_part2_cover:Covers 8 4 9 10 0 (169239977/16777200) (28451331/2796200):=
  cover_leaf plan5_0_part2 plan5_0_part2_valid (by unfold Priced;decide +kernel)
theorem plan5_0_cover:Covers 8 4 9 10 0 (10485748/1048575) (28451331/2796200):=
  (join plan5_0_part1_cover plan5_0_part2_cover)
def plan5_1L:Plan:=⟨(28451331/2796200),(31171271/3050400),2,9,8,4,9,10,0,143196297,10715125,722483479,10000000000,63365714355200,(2302913915183/303031534590361600),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem plan5_1L_valid:Valid plan5_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_1L_cover:Covers 8 4 9 10 0 (28451331/2796200) (31171271/3050400):=
  cover_leaf plan5_1L plan5_1L_valid (by unfold Priced;decide +kernel)
def plan5_1R:Plan:=⟨(31171271/3050400),(34435199/3355440),2,9,8,4,9,10,0,143104547,10761000,720349109,10000000000,63365714355200,(287753789601/37767039365939200),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem plan5_1R_valid:Valid plan5_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_1R_cover:Covers 8 4 9 10 0 (31171271/3050400) (34435199/3355440):=
  cover_leaf plan5_1R plan5_1R_valid (by unfold Priced;decide +kernel)
theorem plan5_1_cover:Covers 8 4 9 10 0 (28451331/2796200) (34435199/3355440):=
  join plan5_1L_cover plan5_1R_cover
def plan5_2LA:Plan:=⟨(34435199/3355440),(690171989/67108800),2,9,8,4,9,10,0,143058671,10783938,720349109,100000000000,633657142854400,(230158850799/30213631492751360),⟨18642857143,1531250000,3116071429,0,5631696429,5631696429,0,158482143⟩⟩
theorem plan5_2LA_valid:Valid plan5_2LA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_2LA_cover:Covers 8 4 9 10 0 (34435199/3355440) (690171989/67108800):=
  cover_leaf plan5_2LA plan5_2LA_valid (by unfold Priced;decide +kernel)
def plan5_2LB:Plan:=⟨(690171989/67108800),(115273333/11184800),2,9,8,4,9,10,0,143012797,10806875,720349109,100000000000,633657142854400,(2301146718433/302136314927513600),⟨18642857143,1531250000,3116071429,0,5631696429,5631696429,0,158482143⟩⟩
theorem plan5_2LB_valid:Valid plan5_2LB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_2LB_cover:Covers 8 4 9 10 0 (690171989/67108800) (115273333/11184800):=
  cover_leaf plan5_2LB plan5_2LB_valid (by unfold Priced;decide +kernel)
theorem plan5_2L_cover:Covers 8 4 9 10 0 (34435199/3355440) (115273333/11184800):=
  join plan5_2LA_cover plan5_2LB_cover
def plan5_2RA:Plan:=⟨(115273333/11184800),(693108007/67108800),2,12,8,4,9,10,0,160697401,10829813,654599051,100000000000,778171428568000,(24317731977191/2196469934404403200),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem plan5_2RA_valid:Valid plan5_2RA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_2RA_cover:Covers 8 4 9 10 0 (115273333/11184800) (693108007/67108800):=
  cover_leaf plan5_2RA plan5_2RA_valid (by unfold Priced;decide +kernel)
def plan5_2RB:Plan:=⟨(693108007/67108800),(43411001/4194300),2,12,8,4,9,10,0,160651525,10852751,654599051,100000000000,778171428568000,(24313250327813/2196469934404403200),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem plan5_2RB_valid:Valid plan5_2RB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_2RB_cover:Covers 8 4 9 10 0 (693108007/67108800) (43411001/4194300):=
  cover_leaf plan5_2RB plan5_2RB_valid (by unfold Priced;decide +kernel)
theorem plan5_2R_cover:Covers 8 4 9 10 0 (115273333/11184800) (43411001/4194300):=
  join plan5_2RA_cover plan5_2RB_cover
theorem plan5_2_cover:Covers 8 4 9 10 0 (34435199/3355440) (43411001/4194300):=
  join plan5_2L_cover plan5_2R_cover
def plan5_3LA:Plan:=⟨(43411001/4194300),(9280587/894784),2,12,8,4,9,10,0,160605651,10875688,654599051,100000000000,778171428568000,(3038596109227/274558741800550400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem plan5_3LA_valid:Valid plan5_3LA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_3LA_cover:Covers 8 4 9 10 0 (43411001/4194300) (9280587/894784):=
  cover_leaf plan5_3LA plan5_3LA_valid (by unfold Priced;decide +kernel)
def plan5_3LB:Plan:=⟨(9280587/894784),(348756017/33554400),2,12,8,4,9,10,0,160559775,10898626,654599051,100000000000,778171428568000,(12152143612219/1098234967202201600),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem plan5_3LB_valid:Valid plan5_3LB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_3LB_cover:Covers 8 4 9 10 0 (9280587/894784) (348756017/33554400):=
  cover_leaf plan5_3LB plan5_3LB_valid (by unfold Priced;decide +kernel)
theorem plan5_3L_cover:Covers 8 4 9 10 0 (43411001/4194300) (348756017/33554400):=
  join plan5_3LA_cover plan5_3LB_cover
def plan5_3Rl:Plan:=⟨(348756017/33554400),(698980043/67108800),2,12,8,4,9,10,0,160513899,10921564,654599051,100000000000,778171428568000,(1214990278753/109823496720220160),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem plan5_3Rl_valid:Valid plan5_3Rl:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_3Rl_cover:Covers 8 4 9 10 0 (348756017/33554400) (698980043/67108800):=
  cover_leaf plan5_3Rl plan5_3Rl_valid (by unfold Priced;decide +kernel)
def plan5_3Rr:Plan:=⟨(698980043/67108800),(58370671/5592400),2,12,8,4,9,10,0,160468025,10944501,654599051,100000000000,778171428568000,(24295324121063/2196469934404403200),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem plan5_3Rr_valid:Valid plan5_3Rr:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_3Rr_cover:Covers 8 4 9 10 0 (698980043/67108800) (58370671/5592400):=
  cover_leaf plan5_3Rr plan5_3Rr_valid (by unfold Priced;decide +kernel)
theorem plan5_3R_cover:Covers 8 4 9 10 0 (348756017/33554400) (58370671/5592400):=
  join plan5_3Rl_cover plan5_3Rr_cover
theorem plan5_3_cover:Covers 8 4 9 10 0 (43411001/4194300) (58370671/5592400):=
  join plan5_3L_cover plan5_3R_cover
def plan5_4990_LA:Plan:=⟨(58370671/5592400),(1402364113/134217600),2,11,8,4,9,10,0,154534927,10955970,674517718,100000000000,728400000000000,(22186968306823/2263305890142617600),⟨20875000000,1531250000,3562500000,0,3803571429,3803571429,0,203125000⟩⟩
theorem plan5_4990_LA_valid:Valid plan5_4990_LA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_4990_LA_cover:Covers 8 4 9 10 0 (58370671/5592400) (1402364113/134217600):=
  cover_leaf plan5_4990_LA plan5_4990_LA_valid (by unfold Priced;decide +kernel)
def plan5_4990_LB:Plan:=⟨(1402364113/134217600),(63810551/6100800),2,11,8,4,9,10,0,154511989,10967439,674517718,100000000000,728400000000000,(4436980268141/452661178028523520),⟨20875000000,1531250000,3562500000,0,3803571429,3803571429,0,203125000⟩⟩
theorem plan5_4990_LB_valid:Valid plan5_4990_LB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_4990_LB_cover:Covers 8 4 9 10 0 (1402364113/134217600) (63810551/6100800):=
  cover_leaf plan5_4990_LB plan5_4990_LB_valid (by unfold Priced;decide +kernel)
theorem plan5_4990_L_cover:Covers 8 4 9 10 0 (58370671/5592400) (63810551/6100800):=
  join plan5_4990_LA_cover plan5_4990_LB_cover
def plan5_4990_RA:Plan:=⟨(63810551/6100800),(468433377/44739200),2,12,8,4,9,10,0,160399211,10978908,654599051,100000000000,778171428568000,(189364470251/17159921362534400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem plan5_4990_RA_valid:Valid plan5_4990_RA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_4990_RA_cover:Covers 8 4 9 10 0 (63810551/6100800) (468433377/44739200):=
  cover_leaf plan5_4990_RA plan5_4990_RA_valid (by unfold Priced;decide +kernel)
def plan5_4990_RB:Plan:=⟨(468433377/44739200),(70338407/6710880),2,12,8,4,9,10,0,160376273,10990377,654599051,100000000000,778171428568000,(3029554994957/274558741800550400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem plan5_4990_RB_valid:Valid plan5_4990_RB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_4990_RB_cover:Covers 8 4 9 10 0 (468433377/44739200) (70338407/6710880):=
  cover_leaf plan5_4990_RB plan5_4990_RB_valid (by unfold Priced;decide +kernel)
theorem plan5_4990_R_cover:Covers 8 4 9 10 0 (63810551/6100800) (70338407/6710880):=
  join plan5_4990_RA_cover plan5_4990_RB_cover
theorem plan5_4990_cover:Covers 8 4 9 10 0 (58370671/5592400) (70338407/6710880):=
  join plan5_4990_L_cover plan5_4990_R_cover
def plan5_4991_part1A:Plan:=⟨(70338407/6710880),(1408236149/134217600),2,12,8,4,9,10,0,160353337,11001845,654599051,100000000000,778171428568000,(3029278490009/274558741800550400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem plan5_4991_part1A_valid:Valid plan5_4991_part1A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_4991_part1A_cover:Covers 8 4 9 10 0 (70338407/6710880) (1408236149/134217600):=
  cover_leaf plan5_4991_part1A plan5_4991_part1A_valid (by unfold Priced;decide +kernel)
def plan5_4991_part1B:Plan:=⟨(1408236149/134217600),(234950693/22369600),2,12,8,4,9,10,0,160330399,11013314,654599051,100000000000,778171428568000,(60580039219/5491174836011008),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem plan5_4991_part1B_valid:Valid plan5_4991_part1B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_4991_part1B_cover:Covers 8 4 9 10 0 (1408236149/134217600) (234950693/22369600):=
  cover_leaf plan5_4991_part1B plan5_4991_part1B_valid (by unfold Priced;decide +kernel)
theorem plan5_4991_part1_cover:Covers 8 4 9 10 0 (70338407/6710880) (234950693/22369600):=
  join plan5_4991_part1A_cover plan5_4991_part1B_cover
def plan5_4991_part2A:Plan:=⟨(234950693/22369600),(1411172167/134217600),2,12,8,4,9,10,0,160307461,11024783,654599051,100000000000,778171428568000,(3028725431891/274558741800550400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem plan5_4991_part2A_valid:Valid plan5_4991_part2A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_4991_part2A_cover:Covers 8 4 9 10 0 (234950693/22369600) (1411172167/134217600):=
  cover_leaf plan5_4991_part2A plan5_4991_part2A_valid (by unfold Priced;decide +kernel)
def plan5_4991_part2B:Plan:=⟨(1411172167/134217600),(88290011/8388600),2,12,8,4,9,10,0,160284523,11036252,654599051,100000000000,778171428568000,(189278056427/17159921362534400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem plan5_4991_part2B_valid:Valid plan5_4991_part2B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_4991_part2B_cover:Covers 8 4 9 10 0 (1411172167/134217600) (88290011/8388600):=
  cover_leaf plan5_4991_part2B plan5_4991_part2B_valid (by unfold Priced;decide +kernel)
theorem plan5_4991_part2_cover:Covers 8 4 9 10 0 (234950693/22369600) (88290011/8388600):=
  join plan5_4991_part2A_cover plan5_4991_part2B_cover
theorem plan5_4991_cover:Covers 8 4 9 10 0 (70338407/6710880) (88290011/8388600):=
  (join plan5_4991_part1_cover plan5_4991_part2_cover)
theorem plan5_4_cover:Covers 8 4 9 10 0 (58370671/5592400) (88290011/8388600):=
 join plan5_4990_cover plan5_4991_cover
def plan5_5990_LA:Plan:=⟨(88290011/8388600),(94273879/8947840),2,12,8,4,9,10,0,160261585,11047721,654599051,100000000000,778171428568000,(3028172373773/274558741800550400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem plan5_5990_LA_valid:Valid plan5_5990_LA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_5990_LA_cover:Covers 8 4 9 10 0 (88290011/8388600) (94273879/8947840):=
  cover_leaf plan5_5990_LA plan5_5990_LA_valid (by unfold Priced;decide +kernel)
def plan5_5990_LB:Plan:=⟨(94273879/8947840),(707788097/67108800),2,12,8,4,9,10,0,160238647,11059190,652846441,100000000000,778171428568000,(116457532489/10531678611046400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem plan5_5990_LB_valid:Valid plan5_5990_LB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_5990_LB_cover:Covers 8 4 9 10 0 (94273879/8947840) (707788097/67108800):=
  cover_leaf plan5_5990_LB plan5_5990_LB_valid (by unfold Priced;decide +kernel)
theorem plan5_5990_L_cover:Covers 8 4 9 10 0 (88290011/8388600) (707788097/67108800):=
  join plan5_5990_LA_cover plan5_5990_LB_cover
def plan5_5990_RA:Plan:=⟨(707788097/67108800),(1417044203/134217600),2,12,8,4,9,10,0,160215711,11070658,652846441,100000000000,778171428568000,(1513809669883/136911821943603200),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem plan5_5990_RA_valid:Valid plan5_5990_RA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_5990_RA_cover:Covers 8 4 9 10 0 (707788097/67108800) (1417044203/134217600):=
  cover_leaf plan5_5990_RA plan5_5990_RA_valid (by unfold Priced;decide +kernel)
def plan5_5990_RB:Plan:=⟨(1417044203/134217600),(118209351/11184800),2,12,8,4,9,10,0,160192773,11082127,652846441,100000000000,778171428568000,(3027342810707/273823643887206400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem plan5_5990_RB_valid:Valid plan5_5990_RB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_5990_RB_cover:Covers 8 4 9 10 0 (1417044203/134217600) (118209351/11184800):=
  cover_leaf plan5_5990_RB plan5_5990_RB_valid (by unfold Priced;decide +kernel)
theorem plan5_5990_R_cover:Covers 8 4 9 10 0 (707788097/67108800) (118209351/11184800):=
  join plan5_5990_RA_cover plan5_5990_RB_cover
theorem plan5_5990_cover:Covers 8 4 9 10 0 (88290011/8388600) (118209351/11184800):=
  join plan5_5990_L_cover plan5_5990_R_cover
def plan5_5991LA:Plan:=⟨(118209351/11184800),(129089111/12201600),2,13,8,4,9,10,0,166079995,11093596,634169407,100000000000,829542857152000,(3305755138417/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_5991LA_valid:Valid plan5_5991LA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_5991LA_cover:Covers 8 4 9 10 0 (118209351/11184800) (129089111/12201600):=
  cover_leaf plan5_5991LA plan5_5991LA_valid (by unfold Priced;decide +kernel)
def plan5_5991LB:Plan:=⟨(129089111/12201600),(142144823/13421760),2,13,8,4,9,10,0,166057057,11105065,634169407,100000000000,829542857152000,(3305456141587/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_5991LB_valid:Valid plan5_5991LB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_5991LB_cover:Covers 8 4 9 10 0 (129089111/12201600) (142144823/13421760):=
  cover_leaf plan5_5991LB plan5_5991LB_valid (by unfold Priced;decide +kernel)
theorem plan5_5991L_cover:Covers 8 4 9 10 0 (118209351/11184800) (142144823/13421760):=
  join plan5_5991LA_cover plan5_5991LB_cover
def plan5_5991RA:Plan:=⟨(142144823/13421760),(474305413/44739200),2,13,8,4,9,10,0,166034119,11116534,634169407,100000000000,829542857152000,(3305157144757/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_5991RA_valid:Valid plan5_5991RA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_5991RA_cover:Covers 8 4 9 10 0 (142144823/13421760) (474305413/44739200):=
  cover_leaf plan5_5991RA plan5_5991RA_valid (by unfold Priced;decide +kernel)
def plan5_5991RB:Plan:=⟨(474305413/44739200),(178048031/16777200),2,13,8,4,9,10,0,166011183,11128002,634169407,100000000000,829542857152000,(3304858173997/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_5991RB_valid:Valid plan5_5991RB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_5991RB_cover:Covers 8 4 9 10 0 (474305413/44739200) (178048031/16777200):=
  cover_leaf plan5_5991RB plan5_5991RB_valid (by unfold Priced;decide +kernel)
theorem plan5_5991R_cover:Covers 8 4 9 10 0 (142144823/13421760) (178048031/16777200):=
  join plan5_5991RA_cover plan5_5991RB_cover
theorem plan5_5991_cover:Covers 8 4 9 10 0 (118209351/11184800) (178048031/16777200):=
  join plan5_5991L_cover plan5_5991R_cover
theorem plan5_5_cover:Covers 8 4 9 10 0 (88290011/8388600) (178048031/16777200):=
 join plan5_5990_cover plan5_5991_cover
def plan5_6aLA:Plan:=⟨(178048031/16777200),(1425852257/134217600),2,13,8,4,9,10,0,165988245,11139471,634169407,100000000000,829542857152000,(3304559177167/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_6aLA_valid:Valid plan5_6aLA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6aLA_cover:Covers 8 4 9 10 0 (178048031/16777200) (1425852257/134217600):=
  cover_leaf plan5_6aLA plan5_6aLA_valid (by unfold Priced;decide +kernel)
def plan5_6aLB:Plan:=⟨(1425852257/134217600),(237886711/22369600),2,13,8,4,9,10,0,165965307,11150940,634169407,100000000000,829542857152000,(3304260180337/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_6aLB_valid:Valid plan5_6aLB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6aLB_cover:Covers 8 4 9 10 0 (1425852257/134217600) (237886711/22369600):=
  cover_leaf plan5_6aLB plan5_6aLB_valid (by unfold Priced;decide +kernel)
theorem plan5_6aL_cover:Covers 8 4 9 10 0 (178048031/16777200) (237886711/22369600):=
  join plan5_6aLA_cover plan5_6aLB_cover
def plan5_6aRAA:Plan:=⟨(237886711/22369600),(259646231/24403200),2,13,8,4,9,10,0,165953839,11156674,634169407,100000000000,829542857152000,(3304110694957/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_6aRAA_valid:Valid plan5_6aRAA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6aRAA_cover:Covers 8 4 9 10 0 (237886711/22369600) (259646231/24403200):=
  cover_leaf plan5_6aRAA plan5_6aRAA_valid (by unfold Priced;decide +kernel)
def plan5_6aRAB:Plan:=⟨(259646231/24403200),(57151531/5368704),2,13,8,4,9,10,0,165942369,11162409,634169407,100000000000,829542857152000,(3303961183507/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_6aRAB_valid:Valid plan5_6aRAB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6aRAB_cover:Covers 8 4 9 10 0 (259646231/24403200) (57151531/5368704):=
  cover_leaf plan5_6aRAB plan5_6aRAB_valid (by unfold Priced;decide +kernel)
theorem plan5_6aRA_cover:Covers 8 4 9 10 0 (237886711/22369600) (57151531/5368704):=
  join plan5_6aRAA_cover plan5_6aRAB_cover
def plan5_6aRBA:Plan:=⟨(57151531/5368704),(953014853/89478400),2,13,8,4,9,10,0,165930901,11168143,634169407,100000000000,829542857152000,(3303811698127/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_6aRBA_valid:Valid plan5_6aRBA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6aRBA_cover:Covers 8 4 9 10 0 (57151531/5368704) (953014853/89478400):=
  cover_leaf plan5_6aRBA plan5_6aRBA_valid (by unfold Priced;decide +kernel)
def plan5_6aRBB:Plan:=⟨(953014853/89478400),(357564071/33554400),2,13,8,4,9,10,0,165919431,11173878,634169407,100000000000,829542857152000,(3303662186677/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_6aRBB_valid:Valid plan5_6aRBB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6aRBB_cover:Covers 8 4 9 10 0 (953014853/89478400) (357564071/33554400):=
  cover_leaf plan5_6aRBB plan5_6aRBB_valid (by unfold Priced;decide +kernel)
theorem plan5_6aRB_cover:Covers 8 4 9 10 0 (57151531/5368704) (357564071/33554400):=
  join plan5_6aRBA_cover plan5_6aRBB_cover
theorem plan5_6aR_cover:Covers 8 4 9 10 0 (237886711/22369600) (357564071/33554400):=
  join plan5_6aRA_cover plan5_6aRB_cover
theorem plan5_6a_cover:Covers 8 4 9 10 0 (178048031/16777200) (357564071/33554400):=
  join plan5_6aL_cover plan5_6aR_cover
def plan5_6bLAA:Plan:=⟨(357564071/33554400),(2861980577/268435200),2,13,8,4,9,10,0,165907963,11179612,634169407,100000000000,829542857152000,(3303512701297/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_6bLAA_valid:Valid plan5_6bLAA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6bLAA_cover:Covers 8 4 9 10 0 (357564071/33554400) (2861980577/268435200):=
  cover_leaf plan5_6bLAA plan5_6bLAA_valid (by unfold Priced;decide +kernel)
def plan5_6bLAB:Plan:=⟨(2861980577/268435200),(477241431/44739200),2,13,8,4,9,10,0,165896493,11185347,634169407,100000000000,829542857152000,(3303363189847/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_6bLAB_valid:Valid plan5_6bLAB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6bLAB_cover:Covers 8 4 9 10 0 (2861980577/268435200) (477241431/44739200):=
  cover_leaf plan5_6bLAB plan5_6bLAB_valid (by unfold Priced;decide +kernel)
theorem plan5_6bLA_cover:Covers 8 4 9 10 0 (357564071/33554400) (477241431/44739200):=
  join plan5_6bLAA_cover plan5_6bLAB_cover
def plan5_6bLBA:Plan:=⟨(477241431/44739200),(572983319/53687040),2,13,8,4,9,10,0,165885025,11191081,634169407,100000000000,829542857152000,(3303213704467/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_6bLBA_valid:Valid plan5_6bLBA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6bLBA_cover:Covers 8 4 9 10 0 (477241431/44739200) (572983319/53687040):=
  cover_leaf plan5_6bLBA plan5_6bLBA_valid (by unfold Priced;decide +kernel)
def plan5_6bLBB:Plan:=⟨(572983319/53687040),(716596151/67108800),2,13,8,4,9,10,0,165873557,11196815,634169407,100000000000,829542857152000,(3303064219087/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_6bLBB_valid:Valid plan5_6bLBB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6bLBB_cover:Covers 8 4 9 10 0 (572983319/53687040) (716596151/67108800):=
  cover_leaf plan5_6bLBB plan5_6bLBB_valid (by unfold Priced;decide +kernel)
theorem plan5_6bLB_cover:Covers 8 4 9 10 0 (477241431/44739200) (716596151/67108800):=
  join plan5_6bLBA_cover plan5_6bLBB_cover
theorem plan5_6bL_cover:Covers 8 4 9 10 0 (357564071/33554400) (716596151/67108800):=
  join plan5_6bLA_cover plan5_6bLB_cover
def plan5_6bRAA:Plan:=⟨(716596151/67108800),(955950871/89478400),2,13,8,4,9,10,0,165862087,11202550,634169407,100000000000,829542857152000,(3302914707637/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_6bRAA_valid:Valid plan5_6bRAA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6bRAA_cover:Covers 8 4 9 10 0 (716596151/67108800) (955950871/89478400):=
  cover_leaf plan5_6bRAA plan5_6bRAA_valid (by unfold Priced;decide +kernel)
def plan5_6bRAB:Plan:=⟨(955950871/89478400),(1434660311/134217600),2,13,8,4,9,10,0,165850619,11208284,634169407,100000000000,829542857152000,(3302765222257/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_6bRAB_valid:Valid plan5_6bRAB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6bRAB_cover:Covers 8 4 9 10 0 (955950871/89478400) (1434660311/134217600):=
  cover_leaf plan5_6bRAB plan5_6bRAB_valid (by unfold Priced;decide +kernel)
theorem plan5_6bRA_cover:Covers 8 4 9 10 0 (716596151/67108800) (1434660311/134217600):=
  join plan5_6bRAA_cover plan5_6bRAB_cover
def plan5_6bRBA:Plan:=⟨(1434660311/134217600),(2870788631/268435200),2,13,8,4,9,10,0,165839149,11214019,634169407,100000000000,829542857152000,(3302615710807/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_6bRBA_valid:Valid plan5_6bRBA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6bRBA_cover:Covers 8 4 9 10 0 (1434660311/134217600) (2870788631/268435200):=
  cover_leaf plan5_6bRBA plan5_6bRBA_valid (by unfold Priced;decide +kernel)
def plan5_6bRBB:Plan:=⟨(2870788631/268435200),(107/10),2,13,8,4,9,10,0,165827681,11219753,634169407,100000000000,829542857152000,(3302466225427/265989928045772800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem plan5_6bRBB_valid:Valid plan5_6bRBB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6bRBB_cover:Covers 8 4 9 10 0 (2870788631/268435200) (107/10):=
  cover_leaf plan5_6bRBB plan5_6bRBB_valid (by unfold Priced;decide +kernel)
theorem plan5_6bRB_cover:Covers 8 4 9 10 0 (1434660311/134217600) (107/10):=
  join plan5_6bRBA_cover plan5_6bRBB_cover
theorem plan5_6bR_cover:Covers 8 4 9 10 0 (716596151/67108800) (107/10):=
  join plan5_6bRA_cover plan5_6bRB_cover
theorem plan5_6b_cover:Covers 8 4 9 10 0 (357564071/33554400) (107/10):=
  join plan5_6bL_cover plan5_6bR_cover
theorem cover5:Covers 8 4 9 10 0 (10485748/1048575) (107/10):=(join (join plan5_0_cover (join plan5_1_cover plan5_2_cover)) (join (join plan5_3_cover plan5_4_cover) (join plan5_5_cover (join plan5_6a_cover plan5_6b_cover))))
def plan6_0:Plan:=⟨(9437173/1048575),(25515321/2796200),2,5,6,4,8,9,0,121849415,9568246,845193112,10000000000,45762307764800,(3084095955267/708999370086809600),⟨692307692,0,173076923,0,830113636,1883493230,0,19230769⟩⟩
theorem plan6_0_valid:Valid plan6_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_0_cover:Covers 6 4 8 9 0 (9437173/1048575) (25515321/2796200):=
  cover_leaf plan6_0 plan6_0_valid (by unfold Priced;decide +kernel)
def plan6_1L:Plan:=⟨(25515321/2796200),(30828101/3355440),2,9,6,4,8,9,0,145358983,9633782,731148957,10000000000,62608461534400,(9336488051959/1226664397976371200),⟨1038461538,0,259615385,0,495151099,495151099,0,28846154⟩⟩
theorem plan6_1L_valid:Valid plan6_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_1L_cover:Covers 6 4 8 9 0 (25515321/2796200) (30828101/3355440):=
  cover_leaf plan6_1L plan6_1L_valid (by unfold Priced;decide +kernel)
def plan6_1RA:Plan:=⟨(30828101/3355440),(103109863/11184800),2,9,6,4,8,9,0,145293447,9666550,731148957,100000000000,626084615515200,(1333412558737/175237771139481600),⟨10384615385,0,2596153846,0,4951510989,4951510989,0,288461538⟩⟩
theorem plan6_1RA_valid:Valid plan6_1RA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_1RA_cover:Covers 6 4 8 9 0 (30828101/3355440) (103109863/11184800):=
  cover_leaf plan6_1RA plan6_1RA_valid (by unfold Priced;decide +kernel)
def plan6_1RB:Plan:=⟨(103109863/11184800),(38797271/4194300),2,9,6,4,8,9,0,145227911,9699318,728963158,100000000000,626084615515200,(9331287770359/1222997235780812800),⟨10384615385,0,2596153846,0,4951510989,4951510989,0,288461538⟩⟩
theorem plan6_1RB_valid:Valid plan6_1RB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_1RB_cover:Covers 6 4 8 9 0 (103109863/11184800) (38797271/4194300):=
  cover_leaf plan6_1RB plan6_1RB_valid (by unfold Priced;decide +kernel)
theorem plan6_1R_cover:Covers 6 4 8 9 0 (30828101/3355440) (38797271/4194300):=
  join plan6_1RA_cover plan6_1RB_cover
theorem plan6_1_cover:Covers 6 4 8 9 0 (25515321/2796200) (38797271/4194300):=
 join plan6_1L_cover plan6_1R_cover
def plan6_2A:Plan:=⟨(38797271/4194300),(311426747/33554400),2,11,6,4,8,9,0,156982695,9732086,683978006,100000000000,719915384609600,(4500960454731/459009869836451840),⟨12115384615,0,3028846154,0,3193090340,3193090340,0,336538462⟩⟩
theorem plan6_2A_valid:Valid plan6_2A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_2A_cover:Covers 6 4 8 9 0 (38797271/4194300) (311426747/33554400):=
  cover_leaf plan6_2A plan6_2A_valid (by unfold Priced;decide +kernel)
def plan6_2B:Plan:=⟨(311426747/33554400),(52079221/5592400),2,11,6,4,8,9,0,156917159,9764854,683978006,100000000000,719915384609600,(22498733410679/2295049349182259200),⟨12115384615,0,3028846154,0,3193090340,3193090340,0,336538462⟩⟩
theorem plan6_2B_valid:Valid plan6_2B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_2B_cover:Covers 6 4 8 9 0 (311426747/33554400) (52079221/5592400):=
  cover_leaf plan6_2B plan6_2B_valid (by unfold Priced;decide +kernel)
theorem plan6_2_cover:Covers 6 4 8 9 0 (38797271/4194300) (52079221/5592400):=
  join plan6_2A_cover plan6_2B_cover
def plan6_3_L:Plan:=⟨(52079221/5592400),(62704781/6710880),2,9,6,4,8,9,0,145031301,9797623,728963158,10000000000,62608461534400,(9323487268609/1222997235780812800),⟨1038461538,0,259615385,0,495151099,495151099,0,28846154⟩⟩
theorem plan6_3_L_valid:Valid plan6_3_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_3_L_cover:Covers 6 4 8 9 0 (52079221/5592400) (62704781/6710880):=
  cover_leaf plan6_3_L plan6_3_L_valid (by unfold Priced;decide +kernel)
def plan6_3_R:Plan:=⟨(62704781/6710880),(78643121/8388600),2,10,6,4,8,9,0,150875925,9830391,705754465,100000000000,672200000000000,(393896093231/45540750393344000),⟨11250000000,0,2812500000,0,4046474359,4046474359,0,312500000⟩⟩
theorem plan6_3_R_valid:Valid plan6_3_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_3_R_cover:Covers 6 4 8 9 0 (62704781/6710880) (78643121/8388600):=
  cover_leaf plan6_3_R plan6_3_R_valid (by unfold Priced;decide +kernel)
theorem plan6_3_cover:Covers 6 4 8 9 0 (52079221/5592400) (78643121/8388600):=
  join plan6_3_L_cover plan6_3_R_cover
def plan6_4L:Plan:=⟨(78643121/8388600),(105207021/11184800),2,10,6,4,8,9,0,150810389,9863159,705754465,100000000000,672200000000000,(393788679727/45540750393344000),⟨11250000000,0,2812500000,0,4046474359,4046474359,0,312500000⟩⟩
theorem plan6_4L_valid:Valid plan6_4L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_4L_cover:Covers 6 4 8 9 0 (78643121/8388600) (105207021/11184800):=
  cover_leaf plan6_4L plan6_4L_valid (by unfold Priced;decide +kernel)
def plan6_4R:Plan:=⟨(105207021/11184800),(158334821/16777200),2,11,6,4,8,9,0,156655013,9895927,682064779,100000000000,719915384609600,(43895425339/4469979735654400),⟨12115384615,0,3028846154,0,3193090340,3193090340,0,336538462⟩⟩
theorem plan6_4R_valid:Valid plan6_4R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_4R_cover:Covers 6 4 8 9 0 (105207021/11184800) (158334821/16777200):=
  cover_leaf plan6_4R plan6_4R_valid (by unfold Priced;decide +kernel)
theorem plan6_4_cover:Covers 6 4 8 9 0 (78643121/8388600) (158334821/16777200):=
  join plan6_4L_cover plan6_4R_cover
def plan6_5L:Plan:=⟨(158334821/16777200),(317718221/33554400),2,12,6,4,8,9,0,162499637,9928695,661704612,100000000000,771630769228800,(4090968339759/370052040124006400),⟨16567725753,847826087,3506061873,0,2658235786,2658235786,0,295359532⟩⟩
theorem plan6_5L_valid:Valid plan6_5L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_5L_cover:Covers 6 4 8 9 0 (158334821/16777200) (317718221/33554400):=
  cover_leaf plan6_5L plan6_5L_valid (by unfold Priced;decide +kernel)
def plan6_5R_part1:Plan:=⟨(317718221/33554400),(3183767281/335544000),2,10,6,4,8,9,0,150638161,9949273,703717654,100000000000,672200000000000,(1023116634891/118064230841712640),⟨11250000000,0,2812500000,0,4046474359,4046474359,0,312500000⟩⟩
theorem plan6_5R_part1_valid:Valid plan6_5R_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_5R_part1_cover:Covers 6 4 8 9 0 (317718221/33554400) (3183767281/335544000):=
  cover_leaf plan6_5R_part1 plan6_5R_part1_valid (by unfold Priced;decide +kernel)
def plan6_5R_part2:Plan:=⟨(3183767281/335544000),(9508/1000),2,10,6,4,8,9,0,150597003,9969852,703717654,100000000000,672200000000000,(5114706220949/590321154208563200),⟨11250000000,0,2812500000,0,4046474359,4046474359,0,312500000⟩⟩
theorem plan6_5R_part2_valid:Valid plan6_5R_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_5R_part2_cover:Covers 6 4 8 9 0 (3183767281/335544000) (9508/1000):=
  cover_leaf plan6_5R_part2 plan6_5R_part2_valid (by unfold Priced;decide +kernel)
theorem plan6_5R_cover:Covers 6 4 8 9 0 (317718221/33554400) (9508/1000):=
  (join plan6_5R_part1_cover plan6_5R_part2_cover)
theorem plan6_5_cover:Covers 6 4 8 9 0 (158334821/16777200) (9508/1000):=
  join plan6_5L_cover plan6_5R_cover
theorem cover6:Covers 6 4 8 9 0 (9437173/1048575) (9508/1000):=(join (join plan6_0_cover (join plan6_1_cover plan6_2_cover)) (join plan6_3_cover (join plan6_4_cover plan6_5_cover)))
def plan7_0A:Plan:=⟨(8388598/1048575),(135266147/16777200),2,5,6,4,6,8,0,124077637,8454135,857076330,100000000000,454033333376000,(626036274947/143793547168972800),⟨12656250000,1531250000,3197916667,0,17924383073,0,9377604167,208333333⟩⟩
theorem plan7_0A_valid:Valid plan7_0A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_0A_cover:Covers 6 4 6 8 0 (8388598/1048575) (135266147/16777200):=
  cover_leaf plan7_0A plan7_0A_valid (by unfold Priced;decide +kernel)
def plan7_0B:Plan:=⟨(135266147/16777200),(22719121/2796200),2,5,6,4,6,8,0,123946565,8519671,857076330,100000000000,454033333376000,(125131469159/28758709433794560),⟨5000000000,0,1666666667,0,9377604167,0,9377604167,208333333⟩⟩
theorem plan7_0B_valid:Valid plan7_0B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_0B_cover:Covers 6 4 6 8 0 (135266147/16777200) (22719121/2796200):=
  cover_leaf plan7_0B plan7_0B_valid (by unfold Priced;decide +kernel)
theorem plan7_0_cover:Covers 6 4 6 8 0 (8388598/1048575) (22719121/2796200):=
  join plan7_0A_cover plan7_0B_cover
def plan7_1990A:Plan:=⟨(22719121/2796200),(24879821/3050400),2,9,6,4,6,8,0,147521669,8552439,740024827,100000000000,620700000000000,(2366279023241/310388909198540800),⟨7500000000,0,2500000000,0,4789930556,0,4789930556,312500000⟩⟩
theorem plan7_1990A_valid:Valid plan7_1990A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_1990A_cover:Covers 6 4 6 8 0 (22719121/2796200) (24879821/3050400):=
  cover_leaf plan7_1990A plan7_1990A_valid (by unfold Priced;decide +kernel)
def plan7_1990B:Plan:=⟨(24879821/3050400),(27472661/3355440),2,9,6,4,6,8,0,147456133,8585207,740024827,100000000000,620700000000000,(2365609818761/310388909198540800),⟨7500000000,0,2500000000,0,4789930556,0,4789930556,312500000⟩⟩
theorem plan7_1990B_valid:Valid plan7_1990B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_1990B_cover:Covers 6 4 6 8 0 (24879821/3050400) (27472661/3355440):=
  cover_leaf plan7_1990B plan7_1990B_valid (by unfold Priced;decide +kernel)
theorem plan7_1990_cover:Covers 6 4 6 8 0 (22719121/2796200) (27472661/3355440):=
  join plan7_1990A_cover plan7_1990B_cover
def plan7_1991A:Plan:=⟨(27472661/3355440),(91925063/11184800),2,9,6,4,6,8,0,147390597,8617975,740024827,100000000000,620700000000000,(2364940614281/310388909198540800),⟨7500000000,0,2500000000,0,2289930556,0,4789930556,312500000⟩⟩
theorem plan7_1991A_valid:Valid plan7_1991A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_1991A_cover:Covers 6 4 6 8 0 (27472661/3355440) (91925063/11184800):=
  cover_leaf plan7_1991A plan7_1991A_valid (by unfold Priced;decide +kernel)
def plan7_1991B:Plan:=⟨(91925063/11184800),(34602971/4194300),2,9,6,4,6,8,0,147325061,8650743,737785717,100000000000,620700000000000,(2364271409801/309449758395596800),⟨7500000000,0,2500000000,0,4789930556,0,4789930556,312500000⟩⟩
theorem plan7_1991B_valid:Valid plan7_1991B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_1991B_cover:Covers 6 4 6 8 0 (91925063/11184800) (34602971/4194300):=
  cover_leaf plan7_1991B plan7_1991B_valid (by unfold Priced;decide +kernel)
theorem plan7_1991_cover:Covers 6 4 6 8 0 (27472661/3355440) (34602971/4194300):=
  join plan7_1991A_cover plan7_1991B_cover
theorem plan7_1_cover:Covers 6 4 6 8 0 (22719121/2796200) (34602971/4194300):=
 join plan7_1990_cover plan7_1991_cover
def plan7_2990A:Plan:=⟨(34602971/4194300),(277872347/33554400),2,11,6,4,6,8,0,159079845,8683511,691739467,100000000000,708966666939200,(11399459905461/1160546245358387200),⟨0,0,0,0,160511364,2916666667,160511364,364583333⟩⟩
theorem plan7_2990A_valid:Valid plan7_2990A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_2990A_cover:Covers 6 4 6 8 0 (34602971/4194300) (277872347/33554400):=
  cover_leaf plan7_2990A plan7_2990A_valid (by unfold Priced;decide +kernel)
def plan7_2990B:Plan:=⟨(277872347/33554400),(46486821/5592400),2,11,6,4,6,8,0,159014309,8716279,691739467,100000000000,708966666939200,(11396342685621/1160546245358387200),⟨0,0,0,0,160511364,2916666667,160511364,364583333⟩⟩
theorem plan7_2990B_valid:Valid plan7_2990B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_2990B_cover:Covers 6 4 6 8 0 (277872347/33554400) (46486821/5592400):=
  cover_leaf plan7_2990B plan7_2990B_valid (by unfold Priced;decide +kernel)
theorem plan7_2990_cover:Covers 6 4 6 8 0 (34602971/4194300) (46486821/5592400):=
  join plan7_2990A_cover plan7_2990B_cover
def plan7_2991:Plan:=⟨(46486821/5592400),(70254521/8388600),2,11,6,4,6,8,0,158883235,8781816,689782635,10000000000,70896666990400,(3796702716937/385754408681472000),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem plan7_2991_valid:Valid plan7_2991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_2991_cover:Covers 6 4 6 8 0 (46486821/5592400) (70254521/8388600):=
  cover_leaf plan7_2991 plan7_2991_valid (by unfold Priced;decide +kernel)
theorem plan7_2_cover:Covers 6 4 6 8 0 (34602971/4194300) (70254521/8388600):=
 join plan7_2990_cover plan7_2991_cover
def plan7_3L:Plan:=⟨(70254521/8388600),(141557621/16777200),2,11,6,4,6,8,0,158752163,8847352,689782635,10000000000,70896666990400,(3794624570377/385754408681472000),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem plan7_3L_valid:Valid plan7_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_3L_cover:Covers 6 4 6 8 0 (70254521/8388600) (141557621/16777200):=
  cover_leaf plan7_3L plan7_3L_valid (by unfold Priced;decide +kernel)
def plan7_3R:Plan:=⟨(141557621/16777200),(17/2),2,11,6,4,6,8,0,158621091,8912888,689782635,10000000000,70896666990400,(3792546423817/385754408681472000),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem plan7_3R_valid:Valid plan7_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_3R_cover:Covers 6 4 6 8 0 (141557621/16777200) (17/2):=
  cover_leaf plan7_3R plan7_3R_valid (by unfold Priced;decide +kernel)
theorem plan7_3_cover:Covers 6 4 6 8 0 (70254521/8388600) (17/2):=
  join plan7_3L_cover plan7_3R_cover
theorem cover7:Covers 6 4 6 8 0 (8388598/1048575) (17/2):=(join (join plan7_0_cover plan7_1_cover) (join plan7_2_cover plan7_3_cover))
def plan8_0A:Plan:=⟨(8388598/1048575),(135266147/16777200),2,5,6,4,7,8,0,124077637,8454135,857076330,100000000000,454033333350400,(626036274947/143793547168972800),⟨12656250000,1531250000,3197916667,0,17924383073,17924383073,0,208333333⟩⟩
theorem plan8_0A_valid:Valid plan8_0A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_0A_cover:Covers 6 4 7 8 0 (8388598/1048575) (135266147/16777200):=
  cover_leaf plan8_0A plan8_0A_valid (by unfold Priced;decide +kernel)
def plan8_0B:Plan:=⟨(135266147/16777200),(22719121/2796200),2,5,6,4,7,8,0,123946565,8519671,857076330,100000000000,454033333376000,(125131469159/28758709433794560),⟨5000000000,0,1666666667,0,9377604167,9377604167,0,208333333⟩⟩
theorem plan8_0B_valid:Valid plan8_0B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_0B_cover:Covers 6 4 7 8 0 (135266147/16777200) (22719121/2796200):=
  cover_leaf plan8_0B plan8_0B_valid (by unfold Priced;decide +kernel)
theorem plan8_0_cover:Covers 6 4 7 8 0 (8388598/1048575) (22719121/2796200):=
  join plan8_0A_cover plan8_0B_cover
def plan8_1990A:Plan:=⟨(22719121/2796200),(24879821/3050400),2,9,6,4,7,8,0,147521669,8552439,740024827,100000000000,620700000000000,(2366279023241/310388909198540800),⟨7500000000,0,2500000000,0,4789930556,4789930556,0,312500000⟩⟩
theorem plan8_1990A_valid:Valid plan8_1990A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_1990A_cover:Covers 6 4 7 8 0 (22719121/2796200) (24879821/3050400):=
  cover_leaf plan8_1990A plan8_1990A_valid (by unfold Priced;decide +kernel)
def plan8_1990B:Plan:=⟨(24879821/3050400),(27472661/3355440),2,9,6,4,7,8,0,147456133,8585207,740024827,100000000000,620700000000000,(2365609818761/310388909198540800),⟨7500000000,0,2500000000,0,4789930556,4789930556,0,312500000⟩⟩
theorem plan8_1990B_valid:Valid plan8_1990B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_1990B_cover:Covers 6 4 7 8 0 (24879821/3050400) (27472661/3355440):=
  cover_leaf plan8_1990B plan8_1990B_valid (by unfold Priced;decide +kernel)
theorem plan8_1990_cover:Covers 6 4 7 8 0 (22719121/2796200) (27472661/3355440):=
  join plan8_1990A_cover plan8_1990B_cover
def plan8_1991A:Plan:=⟨(27472661/3355440),(91925063/11184800),2,9,6,4,7,8,0,147390597,8617975,740024827,100000000000,620700000000000,(2364940614281/310388909198540800),⟨7500000000,0,2500000000,0,4789930556,4789930556,0,312500000⟩⟩
theorem plan8_1991A_valid:Valid plan8_1991A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_1991A_cover:Covers 6 4 7 8 0 (27472661/3355440) (91925063/11184800):=
  cover_leaf plan8_1991A plan8_1991A_valid (by unfold Priced;decide +kernel)
def plan8_1991B:Plan:=⟨(91925063/11184800),(34602971/4194300),2,9,6,4,7,8,0,147325061,8650743,737785717,100000000000,620700000000000,(2364271409801/309449758395596800),⟨7500000000,0,2500000000,0,4789930556,4789930556,0,312500000⟩⟩
theorem plan8_1991B_valid:Valid plan8_1991B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_1991B_cover:Covers 6 4 7 8 0 (91925063/11184800) (34602971/4194300):=
  cover_leaf plan8_1991B plan8_1991B_valid (by unfold Priced;decide +kernel)
theorem plan8_1991_cover:Covers 6 4 7 8 0 (27472661/3355440) (34602971/4194300):=
  join plan8_1991A_cover plan8_1991B_cover
theorem plan8_1_cover:Covers 6 4 7 8 0 (22719121/2796200) (34602971/4194300):=
 join plan8_1990_cover plan8_1991_cover
def plan8_2990A:Plan:=⟨(34602971/4194300),(277872347/33554400),2,11,6,4,7,8,0,159079845,8683511,691739467,100000000000,713633333465600,(11399459905461/1160546245358387200),⟨8750000000,0,2916666667,0,3077178030,3077178030,0,364583333⟩⟩
theorem plan8_2990A_valid:Valid plan8_2990A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_2990A_cover:Covers 6 4 7 8 0 (34602971/4194300) (277872347/33554400):=
  cover_leaf plan8_2990A plan8_2990A_valid (by unfold Priced;decide +kernel)
def plan8_2990B:Plan:=⟨(277872347/33554400),(46486821/5592400),2,11,6,4,7,8,0,159014309,8716279,691739467,100000000000,713633333465600,(11396342685621/1160546245358387200),⟨8750000000,0,2916666667,0,3077178030,3077178030,0,364583333⟩⟩
theorem plan8_2990B_valid:Valid plan8_2990B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_2990B_cover:Covers 6 4 7 8 0 (277872347/33554400) (46486821/5592400):=
  cover_leaf plan8_2990B plan8_2990B_valid (by unfold Priced;decide +kernel)
theorem plan8_2990_cover:Covers 6 4 7 8 0 (34602971/4194300) (46486821/5592400):=
  join plan8_2990A_cover plan8_2990B_cover
def plan8_2991A:Plan:=⟨(46486821/5592400),(55993901/6710880),2,11,6,4,7,8,0,158948771,8749048,691739467,100000000000,713633333465600,(11393225370651/1160546245358387200),⟨8750000000,0,2916666667,0,3077178030,3077178030,0,364583333⟩⟩
theorem plan8_2991A_valid:Valid plan8_2991A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_2991A_cover:Covers 6 4 7 8 0 (46486821/5592400) (55993901/6710880):=
  cover_leaf plan8_2991A plan8_2991A_valid (by unfold Priced;decide +kernel)
def plan8_2991B:Plan:=⟨(55993901/6710880),(70254521/8388600),2,11,6,4,7,8,0,158883235,8781816,689782635,100000000000,713633333465600,(3796702716937/385754408681472000),⟨8750000000,0,2916666667,0,3077178030,3077178030,0,364583333⟩⟩
theorem plan8_2991B_valid:Valid plan8_2991B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_2991B_cover:Covers 6 4 7 8 0 (55993901/6710880) (70254521/8388600):=
  cover_leaf plan8_2991B plan8_2991B_valid (by unfold Priced;decide +kernel)
theorem plan8_2991_cover:Covers 6 4 7 8 0 (46486821/5592400) (70254521/8388600):=
  join plan8_2991A_cover plan8_2991B_cover
theorem plan8_2_cover:Covers 6 4 7 8 0 (34602971/4194300) (70254521/8388600):=
 join plan8_2990_cover plan8_2991_cover
def plan8_3aA:Plan:=⟨(70254521/8388600),(94022221/11184800),2,11,6,4,7,8,0,158817699,8814584,689782635,100000000000,713633333465600,(3795663643657/385754408681472000),⟨8750000000,0,2916666667,0,3077178030,3077178030,0,364583333⟩⟩
theorem plan8_3aA_valid:Valid plan8_3aA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_3aA_cover:Covers 6 4 7 8 0 (70254521/8388600) (94022221/11184800):=
  cover_leaf plan8_3aA plan8_3aA_valid (by unfold Priced;decide +kernel)
def plan8_3aB:Plan:=⟨(94022221/11184800),(141557621/16777200),2,11,6,4,7,8,0,158752163,8847352,689782635,100000000000,713633333465600,(3794624570377/385754408681472000),⟨8750000000,0,2916666667,0,3077178030,3077178030,0,364583333⟩⟩
theorem plan8_3aB_valid:Valid plan8_3aB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_3aB_cover:Covers 6 4 7 8 0 (94022221/11184800) (141557621/16777200):=
  cover_leaf plan8_3aB plan8_3aB_valid (by unfold Priced;decide +kernel)
theorem plan8_3a_cover:Covers 6 4 7 8 0 (70254521/8388600) (141557621/16777200):=
  join plan8_3aA_cover plan8_3aB_cover
def plan8_3bA:Plan:=⟨(141557621/16777200),(284163821/33554400),2,11,6,4,7,8,0,158686627,8880120,689782635,100000000000,713633333465600,(3793585497097/385754408681472000),⟨8750000000,0,2916666667,0,3077178030,3077178030,0,364583333⟩⟩
theorem plan8_3bA_valid:Valid plan8_3bA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_3bA_cover:Covers 6 4 7 8 0 (141557621/16777200) (284163821/33554400):=
  cover_leaf plan8_3bA plan8_3bA_valid (by unfold Priced;decide +kernel)
def plan8_3bB:Plan:=⟨(284163821/33554400),(17/2),2,11,6,4,7,8,0,158621091,8912888,689782635,100000000000,713633333465600,(3792546423817/385754408681472000),⟨8750000000,0,2916666667,0,3077178030,3077178030,0,364583333⟩⟩
theorem plan8_3bB_valid:Valid plan8_3bB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_3bB_cover:Covers 6 4 7 8 0 (284163821/33554400) (17/2):=
  cover_leaf plan8_3bB plan8_3bB_valid (by unfold Priced;decide +kernel)
theorem plan8_3b_cover:Covers 6 4 7 8 0 (141557621/16777200) (17/2):=
  join plan8_3bA_cover plan8_3bB_cover
theorem cover8:Covers 6 4 7 8 0 (8388598/1048575) (17/2):=(join (join plan8_0_cover plan8_1_cover) (join plan8_2_cover (join plan8_3a_cover plan8_3b_cover)))
def plan9_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,6,10,12,0,121468125,12713971,782787142,10000000000,50940000000000,(2640666298253/525319558534266880),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan9_0L_valid:Valid plan9_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan9_0L_cover:Covers 10 6 10 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan9_0L plan9_0L_valid (by unfold Priced;decide +kernel)
def plan9_0RA:Plan:=⟨(33903921/2796200),(40894421/3355440),2,6,10,6,10,12,0,121337053,12779507,782787142,100000000000,509400000000000,(2639228307341/525319558534266880),⟨11531250000,1281250000,1281250000,0,12093750000,0,12093750000,0⟩⟩
theorem plan9_0RA_valid:Valid plan9_0RA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan9_0RA_cover:Covers 10 6 10 12 0 (33903921/2796200) (40894421/3355440):=
  cover_leaf plan9_0RA plan9_0RA_valid (by unfold Priced;decide +kernel)
def plan9_0RB:Plan:=⟨(40894421/3355440),(51380171/4194300),2,6,10,6,10,12,0,121205981,12845043,780282220,100000000000,509400000000000,(2637790316429/523638533835980800),⟨11531250000,1281250000,1281250000,0,12093750000,0,12093750000,0⟩⟩
theorem plan9_0RB_valid:Valid plan9_0RB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan9_0RB_cover:Covers 10 6 10 12 0 (40894421/3355440) (51380171/4194300):=
  cover_leaf plan9_0RB plan9_0RB_valid (by unfold Priced;decide +kernel)
theorem plan9_0R_cover:Covers 10 6 10 12 0 (33903921/2796200) (51380171/4194300):=
  join plan9_0RA_cover plan9_0RB_cover
theorem plan9_0_cover:Covers 10 6 10 12 0 (12582898/1048575) (51380171/4194300):=
 join plan9_0L_cover plan9_0R_cover
def plan9_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,6,10,12,0,138805389,12910579,703717654,10000000000,64160000435200,(1121346719357/147580288552140800),⟨1607291667,153125000,198958333,0,595000000,0,640833333,3819444⟩⟩
theorem plan9_1L_valid:Valid plan9_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan9_1L_cover:Covers 10 6 10 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan9_1L plan9_1L_valid (by unfold Priced;decide +kernel)
def plan9_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,10,10,6,10,12,0,144584475,12976116,682064779,100000000000,688599999996800,(224020394117/26007154825625600),⟨17114583333,1531250000,2197916667,0,4667279412,0,5333946078,55555556⟩⟩
theorem plan9_1R_valid:Valid plan9_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan9_1R_cover:Covers 10 6 10 12 0 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan9_1R plan9_1R_valid (by unfold Priced;decide +kernel)
theorem plan9_1_cover:Covers 10 6 10 12 0 (51380171/4194300) (103808921/8388600):=
  join plan9_1L_cover plan9_1R_cover
def plan9_2990A:Plan:=⟨(103808921/8388600),(138761421/11184800),2,11,10,6,10,12,0,150429099,13008884,659913799,100000000000,737200000000000,(5411737079541/553575817360179200),⟨18156250000,1531250000,2406250000,0,3476973684,0,4351973684,72916667⟩⟩
theorem plan9_2990A_valid:Valid plan9_2990A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan9_2990A_cover:Covers 10 6 10 12 0 (103808921/8388600) (138761421/11184800):=
  cover_leaf plan9_2990A plan9_2990A_valid (by unfold Priced;decide +kernel)
def plan9_2990B:Plan:=⟨(138761421/11184800),(208666421/16777200),2,11,10,6,10,12,0,150363563,13041652,659913799,100000000000,737200000000000,(5410340703989/553575817360179200),⟨18156250000,1531250000,2406250000,0,3476973684,0,4351973684,72916667⟩⟩
theorem plan9_2990B_valid:Valid plan9_2990B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan9_2990B_cover:Covers 10 6 10 12 0 (138761421/11184800) (208666421/16777200):=
  cover_leaf plan9_2990B plan9_2990B_valid (by unfold Priced;decide +kernel)
theorem plan9_2990_cover:Covers 10 6 10 12 0 (103808921/8388600) (208666421/16777200):=
  join plan9_2990A_cover plan9_2990B_cover
def plan9_2991A:Plan:=⟨(208666421/16777200),(418381421/33554400),2,13,10,6,10,12,0,162118347,13074420,622830477,100000000000,839199999996800,(12917025846247/1044936144401203200),⟨20239583333,1531250000,2822916667,0,1277173913,0,2568840580,107638889⟩⟩
theorem plan9_2991A_valid:Valid plan9_2991A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan9_2991A_cover:Covers 10 6 10 12 0 (208666421/16777200) (418381421/33554400):=
  cover_leaf plan9_2991A plan9_2991A_valid (by unfold Priced;decide +kernel)
def plan9_2991B:Plan:=⟨(418381421/33554400),(25/2),2,13,10,6,10,12,0,162052811,13107188,621243645,100000000000,839199999996800,(12913781093351/1042273882079232000),⟨20239583333,1531250000,2822916667,0,1277173913,0,2568840580,107638889⟩⟩
theorem plan9_2991B_valid:Valid plan9_2991B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan9_2991B_cover:Covers 10 6 10 12 0 (418381421/33554400) (25/2):=
  cover_leaf plan9_2991B plan9_2991B_valid (by unfold Priced;decide +kernel)
theorem plan9_2991_cover:Covers 10 6 10 12 0 (208666421/16777200) (25/2):=
  join plan9_2991A_cover plan9_2991B_cover
theorem plan9_2_cover:Covers 10 6 10 12 0 (103808921/8388600) (25/2):=
 join plan9_2990_cover plan9_2991_cover
theorem cover9:Covers 10 6 10 12 0 (12582898/1048575) (25/2):=(join plan9_0_cover (join plan9_1_cover plan9_2_cover))
def plan10_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,6,11,12,0,121468125,12713971,782787142,10000000000,50940000000000,(2640666298253/525319558534266880),⟨1153125000,128125000,128125000,0,1209375000,1930802352,0,0⟩⟩
theorem plan10_0L_valid:Valid plan10_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan10_0L_cover:Covers 10 6 11 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan10_0L plan10_0L_valid (by unfold Priced;decide +kernel)
def plan10_0RA:Plan:=⟨(33903921/2796200),(40894421/3355440),2,8,10,6,11,12,0,133157373,12779507,728963158,100000000000,596200000115200,(2031488957297/305749308945203200),⟨15031250000,1531250000,1781250000,0,7640625000,7640625000,0,20833333⟩⟩
theorem plan10_0RA_valid:Valid plan10_0RA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan10_0RA_cover:Covers 10 6 11 12 0 (33903921/2796200) (40894421/3355440):=
  cover_leaf plan10_0RA plan10_0RA_valid (by unfold Priced;decide +kernel)
def plan10_0RB:Plan:=⟨(40894421/3355440),(51380171/4194300),2,8,10,6,11,12,0,133026301,12845043,728963158,100000000000,596200000115200,(106863537899/16092068891852800),⟨15031250000,1531250000,1781250000,0,7640625000,7640625000,0,20833333⟩⟩
theorem plan10_0RB_valid:Valid plan10_0RB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan10_0RB_cover:Covers 10 6 11 12 0 (40894421/3355440) (51380171/4194300):=
  cover_leaf plan10_0RB plan10_0RB_valid (by unfold Priced;decide +kernel)
theorem plan10_0R_cover:Covers 10 6 11 12 0 (33903921/2796200) (51380171/4194300):=
  join plan10_0RA_cover plan10_0RB_cover
theorem plan10_0_cover:Covers 10 6 11 12 0 (12582898/1048575) (51380171/4194300):=
 join plan10_0L_cover plan10_0R_cover
def plan10_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,6,11,12,0,138805389,12910579,703717654,10000000000,64160000195200,(1121346719357/147580288552140800),⟨1607291667,153125000,198958333,0,640833333,640833333,0,3819444⟩⟩
theorem plan10_1L_valid:Valid plan10_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan10_1L_cover:Covers 10 6 11 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan10_1L plan10_1L_valid (by unfold Priced;decide +kernel)
def plan10_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,10,10,6,11,12,0,144584475,12976116,682064779,100000000000,688599999996800,(224020394117/26007154825625600),⟨17114583333,1531250000,2197916667,0,5333946078,5333946078,0,55555556⟩⟩
theorem plan10_1R_valid:Valid plan10_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan10_1R_cover:Covers 10 6 11 12 0 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan10_1R plan10_1R_valid (by unfold Priced;decide +kernel)
theorem plan10_1_cover:Covers 10 6 11 12 0 (51380171/4194300) (103808921/8388600):=
  join plan10_1L_cover plan10_1R_cover
def plan10_2990A:Plan:=⟨(103808921/8388600),(138761421/11184800),2,11,10,6,11,12,0,150429099,13008884,659913799,100000000000,737200000000000,(5411737079541/553575817360179200),⟨18156250000,1531250000,2406250000,0,4351973684,4351973684,0,72916667⟩⟩
theorem plan10_2990A_valid:Valid plan10_2990A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan10_2990A_cover:Covers 10 6 11 12 0 (103808921/8388600) (138761421/11184800):=
  cover_leaf plan10_2990A plan10_2990A_valid (by unfold Priced;decide +kernel)
def plan10_2990B:Plan:=⟨(138761421/11184800),(208666421/16777200),2,11,10,6,11,12,0,150363563,13041652,659913799,100000000000,737200000000000,(5410340703989/553575817360179200),⟨18156250000,1531250000,2406250000,0,4351973684,4351973684,0,72916667⟩⟩
theorem plan10_2990B_valid:Valid plan10_2990B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan10_2990B_cover:Covers 10 6 11 12 0 (138761421/11184800) (208666421/16777200):=
  cover_leaf plan10_2990B plan10_2990B_valid (by unfold Priced;decide +kernel)
theorem plan10_2990_cover:Covers 10 6 11 12 0 (103808921/8388600) (208666421/16777200):=
  join plan10_2990A_cover plan10_2990B_cover
def plan10_2991A:Plan:=⟨(208666421/16777200),(418381421/33554400),2,13,10,6,11,12,0,162118347,13074420,622830477,100000000000,839199999996800,(12917025846247/1044936144401203200),⟨20239583333,1531250000,2822916667,0,2568840580,2568840580,0,107638889⟩⟩
theorem plan10_2991A_valid:Valid plan10_2991A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan10_2991A_cover:Covers 10 6 11 12 0 (208666421/16777200) (418381421/33554400):=
  cover_leaf plan10_2991A plan10_2991A_valid (by unfold Priced;decide +kernel)
def plan10_2991B:Plan:=⟨(418381421/33554400),(25/2),2,13,10,6,11,12,0,162052811,13107188,621243645,100000000000,839199999996800,(12913781093351/1042273882079232000),⟨20239583333,1531250000,2822916667,0,2568840580,2568840580,0,107638889⟩⟩
theorem plan10_2991B_valid:Valid plan10_2991B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan10_2991B_cover:Covers 10 6 11 12 0 (418381421/33554400) (25/2):=
  cover_leaf plan10_2991B plan10_2991B_valid (by unfold Priced;decide +kernel)
theorem plan10_2991_cover:Covers 10 6 11 12 0 (208666421/16777200) (25/2):=
  join plan10_2991A_cover plan10_2991B_cover
theorem plan10_2_cover:Covers 10 6 11 12 0 (103808921/8388600) (25/2):=
 join plan10_2990_cover plan10_2991_cover
theorem cover10:Covers 10 6 11 12 0 (12582898/1048575) (25/2):=(join plan10_0_cover (join plan10_1_cover plan10_2_cover))
def plan11_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,8,10,12,1,121468125,12713971,782787142,10000000000,50940000000000,(2640666298253/525319558534266880),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan11_0L_valid:Valid plan11_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan11_0L_cover:Covers 10 8 10 12 1 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan11_0L plan11_0L_valid (by unfold Priced;decide +kernel)
def plan11_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,7,10,8,10,12,1,127116141,12845043,753750186,100000000000,552310000000000,(14678846429873/2529165936112435200),⟨13903125000,1534375000,1565625000,0,9132812500,6250000,9164062500,3125000⟩⟩
theorem plan11_0R_valid:Valid plan11_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan11_0R_cover:Covers 10 8 10 12 1 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan11_0R plan11_0R_valid (by unfold Priced;decide +kernel)
theorem plan11_0_cover:Covers 10 8 10 12 1 (12582898/1048575) (51380171/4194300):=
 join plan11_0L_cover plan11_0R_cover
def plan11_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,8,10,12,1,138805389,12910579,703717654,10000000000,63109473664000,(1121346719357/147580288552140800),⟨0,0,0,0,419210526,140131579,419210526,11677632⟩⟩
theorem plan11_1L_valid:Valid plan11_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan11_1L_cover:Covers 10 8 10 12 1 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan11_1L plan11_1L_valid (by unfold Priced;decide +kernel)
def plan11_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,8,10,12,1,138674315,12976116,703717654,10000000000,63109473664000,(4483010047049/590321154208563200),⟨0,0,0,0,419210526,140131579,419210526,11677632⟩⟩
theorem plan11_1R_valid:Valid plan11_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan11_1R_cover:Covers 10 8 10 12 1 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan11_1R plan11_1R_valid (by unfold Priced;decide +kernel)
theorem plan11_1_cover:Covers 10 8 10 12 1 (51380171/4194300) (103808921/8388600):=
  join plan11_1L_cover plan11_1R_cover
def plan11_2L:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,8,10,12,1,138543243,13041652,703717654,10000000000,63109473664000,(4480633252937/590321154208563200),⟨0,0,0,0,419210526,140131579,419210526,11677632⟩⟩
theorem plan11_2L_valid:Valid plan11_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan11_2L_cover:Covers 10 8 10 12 1 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan11_2L plan11_2L_valid (by unfold Priced;decide +kernel)
def plan11_2R:Plan:=⟨(208666421/16777200),(25/2),2,10,10,8,10,12,1,144322331,13107188,680162225,100000000000,677305263409600,(2461663237559/285280714096640000),⟨0,0,0,0,2904895511,1598684211,2904895511,133223684⟩⟩
theorem plan11_2R_valid:Valid plan11_2R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan11_2R_cover:Covers 10 8 10 12 1 (208666421/16777200) (25/2):=
  cover_leaf plan11_2R plan11_2R_valid (by unfold Priced;decide +kernel)
theorem plan11_2_cover:Covers 10 8 10 12 1 (103808921/8388600) (25/2):=
  join plan11_2L_cover plan11_2R_cover
theorem cover11:Covers 10 8 10 12 1 (12582898/1048575) (25/2):=(join plan11_0_cover (join plan11_1_cover plan11_2_cover))
def plan12_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,8,11,12,1,121468125,12713971,782787142,10000000000,50940000000000,(2640666298253/525319558534266880),⟨1153125000,128125000,128125000,0,1209375000,1930802352,0,0⟩⟩
theorem plan12_0L_valid:Valid plan12_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan12_0L_cover:Covers 10 8 11 12 1 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan12_0L plan12_0L_valid (by unfold Priced;decide +kernel)
def plan12_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,7,10,8,11,12,1,127116141,12845043,753750186,100000000000,552320000000000,(14678846429873/2529165936112435200),⟨13931250000,1537500000,1568750000,0,9164062500,9170312500,0,3125000⟩⟩
theorem plan12_0R_valid:Valid plan12_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan12_0R_cover:Covers 10 8 11 12 1 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan12_0R plan12_0R_valid (by unfold Priced;decide +kernel)
theorem plan12_0_cover:Covers 10 8 11 12 1 (12582898/1048575) (51380171/4194300):=
 join plan12_0L_cover plan12_0R_cover
def plan12_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,8,11,12,1,138805389,12910579,703717654,10000000000,63275555550400,(1121346719357/147580288552140800),⟨369791667,0,123263889,0,528634259,553287037,0,12326389⟩⟩
theorem plan12_1L_valid:Valid plan12_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan12_1L_cover:Covers 10 8 11 12 1 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan12_1L plan12_1L_valid (by unfold Priced;decide +kernel)
def plan12_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,8,11,12,1,138674315,12976116,703717654,10000000000,63275555550400,(4483010047049/590321154208563200),⟨369791667,0,123263889,0,528634259,553287037,0,12326389⟩⟩
theorem plan12_1R_valid:Valid plan12_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan12_1R_cover:Covers 10 8 11 12 1 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan12_1R plan12_1R_valid (by unfold Priced;decide +kernel)
theorem plan12_1_cover:Covers 10 8 11 12 1 (51380171/4194300) (103808921/8388600):=
  join plan12_1L_cover plan12_1R_cover
def plan12_2990:Plan:=⟨(103808921/8388600),(208666421/16777200),2,10,10,8,11,12,1,144453403,13041652,680162225,100000000000,679200000000000,(2462943786423/285280714096640000),⟨4218750000,0,1406250000,0,4154411765,4435661765,0,140625000⟩⟩
theorem plan12_2990_valid:Valid plan12_2990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan12_2990_cover:Covers 10 8 11 12 1 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan12_2990 plan12_2990_valid (by unfold Priced;decide +kernel)
def plan12_2991:Plan:=⟨(208666421/16777200),(25/2),2,14,10,8,11,12,1,167962971,13107188,604307614,100000000000,888691538736000,(439732151217/31683123032883200),⟨17666105769,1549639423,2789423077,0,1239783654,1487740385,0,123978365⟩⟩
theorem plan12_2991_valid:Valid plan12_2991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan12_2991_cover:Covers 10 8 11 12 1 (208666421/16777200) (25/2):=
  cover_leaf plan12_2991 plan12_2991_valid (by unfold Priced;decide +kernel)
theorem plan12_2_cover:Covers 10 8 11 12 1 (103808921/8388600) (25/2):=
 join plan12_2990_cover plan12_2991_cover
theorem cover12:Covers 10 8 11 12 1 (12582898/1048575) (25/2):=(join plan12_0_cover (join plan12_1_cover plan12_2_cover))
def plan13_0a:Plan:=⟨(12582898/1048575),(33903921/2796200),2,7,10,10,11,12,1,127378285,12713971,756087398,10000000000,54291000000000,(14694785440433/2537008318224793600),⟨63750000,0,63750000,0,724305556,2030084141,0,7968750⟩⟩
theorem plan13_0a_valid:Valid plan13_0a:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan13_0a_cover:Covers 10 10 11 12 1 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan13_0a plan13_0a_valid (by unfold Priced;decide +kernel)
def plan13_0b:Plan:=⟨(33903921/2796200),(51380171/4194300),2,9,10,10,11,12,1,138936461,12845043,703717654,10000000000,63031000000000,(224388183577/29516057710428160),⟨88750000,0,88750000,0,496750000,541125000,0,11093750⟩⟩
theorem plan13_0b_valid:Valid plan13_0b:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan13_0b_cover:Covers 10 10 11 12 1 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan13_0b plan13_0b_valid (by unfold Priced;decide +kernel)
def plan13_1A:Plan:=⟨(51380171/4194300),(68856421/5592400),2,11,10,10,11,12,1,150625709,12910579,661704612,100000000000,724110000000000,(5415926248811/555078060186009600),⟨1137500000,0,1137500000,0,2703289474,3272039474,0,142187500⟩⟩
theorem plan13_1A_valid:Valid plan13_1A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan13_1A_cover:Covers 10 10 11 12 1 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan13_1A plan13_1A_valid (by unfold Priced;decide +kernel)
def plan13_1B:Plan:=⟨(68856421/5592400),(103808921/8388600),2,11,10,10,11,12,1,150494635,12976116,659913799,100000000000,724110000000000,(5413133455093/553575817360179200),⟨1137500000,0,1137500000,0,2703289474,3272039474,0,142187500⟩⟩
theorem plan13_1B_valid:Valid plan13_1B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan13_1B_cover:Covers 10 10 11 12 1 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan13_1B plan13_1B_valid (by unfold Priced;decide +kernel)
theorem plan13_1_cover:Covers 10 10 11 12 1 (51380171/4194300) (103808921/8388600):=
  join plan13_1A_cover plan13_1B_cover
def plan13_2L:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,10,11,12,1,138543243,13041652,703717654,10000000000,63031000000000,(4480633252937/590321154208563200),⟨88750000,0,88750000,0,496750000,541125000,0,11093750⟩⟩
theorem plan13_2L_valid:Valid plan13_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan13_2L_cover:Covers 10 10 11 12 1 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan13_2L plan13_2L_valid (by unfold Priced;decide +kernel)
def plan13_2R:Plan:=⟨(208666421/16777200),(25/2),2,9,10,10,11,12,1,138412171,13107188,701692565,10000000000,63031000000000,(179130258353/23544895457198080),⟨88750000,0,88750000,0,496750000,541125000,0,11093750⟩⟩
theorem plan13_2R_valid:Valid plan13_2R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan13_2R_cover:Covers 10 10 11 12 1 (208666421/16777200) (25/2):=
  cover_leaf plan13_2R plan13_2R_valid (by unfold Priced;decide +kernel)
theorem plan13_2_cover:Covers 10 10 11 12 1 (103808921/8388600) (25/2):=
  join plan13_2L_cover plan13_2R_cover
theorem cover13:Covers 10 10 11 12 1 (12582898/1048575) (25/2):=(join (join plan13_0a_cover plan13_0b_cover) (join plan13_1_cover plan13_2_cover))
def plan14_0:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,6,8,10,1,119752265,10616821,833634905,10000000000,46140624993600,(6082858026587/1398607286632448000),⟨1271679687,171289062,195507812,0,1178125000,36328125,1202343750,6054688⟩⟩
theorem plan14_0_valid:Valid plan14_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_0_cover:Covers 8 6 8 10 1 (10485748/1048575) (28311521/2796200):=
  cover_leaf plan14_0 plan14_0_valid (by unfold Priced;decide +kernel)
def plan14_1_L:Plan:=⟨(28311521/2796200),(34183541/3355440),2,9,8,6,8,10,1,143261833,10682357,722483479,10000000000,62826875457600,(2303545059631/303031534590361600),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_1_L_valid:Valid plan14_1_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_1_L_cover:Covers 8 6 8 10 1 (28311521/2796200) (34183541/3355440):=
  cover_leaf plan14_1_L plan14_1_L_valid (by unfold Priced;decide +kernel)
def plan14_1_R:Plan:=⟨(34183541/3355440),(42991571/4194300),2,9,8,6,8,10,1,143130761,10747893,720349109,10000000000,62826875457600,(460456554147/60427262985502720),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_1_R_valid:Valid plan14_1_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_1_R_cover:Covers 8 6 8 10 1 (34183541/3355440) (42991571/4194300):=
  cover_leaf plan14_1_R plan14_1_R_valid (by unfold Priced;decide +kernel)
theorem plan14_1_cover:Covers 8 6 8 10 1 (28311521/2796200) (42991571/4194300):=
  join plan14_1_L_cover plan14_1_R_cover
def plan14_2L:Plan:=⟨(42991571/4194300),(57671621/5592400),2,9,8,6,8,10,1,142999689,10813429,720349109,10000000000,62826875457600,(2301020481839/302136314927513600),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_2L_valid:Valid plan14_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_2L_cover:Covers 8 6 8 10 1 (42991571/4194300) (57671621/5592400):=
  cover_leaf plan14_2L plan14_2L_valid (by unfold Priced;decide +kernel)
def plan14_2R:Plan:=⟨(57671621/5592400),(87031721/8388600),2,9,8,6,8,10,1,142868615,10878966,720349109,10000000000,62826875457600,(60519951939/7950955655987200),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_2R_valid:Valid plan14_2R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_2R_cover:Covers 8 6 8 10 1 (57671621/5592400) (87031721/8388600):=
  cover_leaf plan14_2R plan14_2R_valid (by unfold Priced;decide +kernel)
theorem plan14_2_cover:Covers 8 6 8 10 1 (42991571/4194300) (87031721/8388600):=
  join plan14_2L_cover plan14_2R_cover
def plan14_3a:Plan:=⟨(87031721/8388600),(175112021/16777200),2,10,8,6,8,10,1,148647703,10944502,695686630,100000000000,674081250000000,(20208050864637/2334336971964416000),⟨14041015625,2005859375,2005859375,0,2878289474,1582031250,2878289474,158203125⟩⟩
theorem plan14_3a_valid:Valid plan14_3a:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_3a_cover:Covers 8 6 8 10 1 (87031721/8388600) (175112021/16777200):=
  cover_leaf plan14_3a plan14_3a_valid (by unfold Priced;decide +kernel)
def plan14_3b:Plan:=⟨(175112021/16777200),(21/2),2,13,8,6,8,10,1,166247111,11010038,634169407,100000000000,821118750000000,(3307933495477/265989928045772800),⟨15271484375,2181640625,2181640625,0,0,2167968750,0,216796875⟩⟩
theorem plan14_3b_valid:Valid plan14_3b:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_3b_cover:Covers 8 6 8 10 1 (175112021/16777200) (21/2):=
  cover_leaf plan14_3b plan14_3b_valid (by unfold Priced;decide +kernel)
theorem cover14:Covers 8 6 8 10 1 (10485748/1048575) (21/2):=(join (join plan14_0_cover plan14_1_cover) (join plan14_2_cover (join plan14_3a_cover plan14_3b_cover)))
def plan15_0:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,6,9,10,1,119752265,10616821,833634905,10000000000,46198749987200,(6082858026587/1398607286632448000),⟨1253515625,153125000,213671875,0,1178125000,1822555730,0,6054688⟩⟩
theorem plan15_0_valid:Valid plan15_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_0_cover:Covers 8 6 9 10 1 (10485748/1048575) (28311521/2796200):=
  cover_leaf plan15_0 plan15_0_valid (by unfold Priced;decide +kernel)
def plan15_1L:Plan:=⟨(28311521/2796200),(34183541/3355440),2,5,8,6,9,10,1,119621193,10682357,833634905,10000000000,46198749987200,(1215864838879/279721457326489600),⟨1253515625,153125000,213671875,0,1238671875,1238671875,0,6054688⟩⟩
theorem plan15_1L_valid:Valid plan15_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_1L_cover:Covers 8 6 9 10 1 (28311521/2796200) (34183541/3355440):=
  cover_leaf plan15_1L plan15_1L_valid (by unfold Priced;decide +kernel)
def plan15_1R_L:Plan:=⟨(34183541/3355440),(114294663/11184800),2,5,8,6,9,10,1,119555657,10715125,833634905,10000000000,46198749987200,(6077557278299/1398607286632448000),⟨1253515625,153125000,213671875,0,1238671875,1238671875,0,6054688⟩⟩
theorem plan15_1R_L_valid:Valid plan15_1R_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_1R_L_cover:Covers 8 6 9 10 1 (34183541/3355440) (114294663/11184800):=
  cover_leaf plan15_1R_L plan15_1R_L_valid (by unfold Priced;decide +kernel)
def plan15_1R_R:Plan:=⟨(114294663/11184800),(42991571/4194300),2,7,8,6,9,10,1,131310441,10747893,772862730,100000000000,543037500000000,(3767588427269/648324247977984000),⟨13707031250,1531250000,2527343750,0,7712002841,7712002841,0,99609375⟩⟩
theorem plan15_1R_R_valid:Valid plan15_1R_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_1R_R_cover:Covers 8 6 9 10 1 (114294663/11184800) (42991571/4194300):=
  cover_leaf plan15_1R_R plan15_1R_R_valid (by unfold Priced;decide +kernel)
theorem plan15_1R_cover:Covers 8 6 9 10 1 (34183541/3355440) (42991571/4194300):=
  join plan15_1R_L_cover plan15_1R_R_cover
theorem plan15_1_cover:Covers 8 6 9 10 1 (28311521/2796200) (42991571/4194300):=
  join plan15_1L_cover plan15_1R_cover
def plan15_2L:Plan:=⟨(42991571/4194300),(57671621/5592400),2,11,8,6,9,10,1,154820009,10813429,676388782,10000000000,72433750240000,(888506293237/90783365564727296),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem plan15_2L_valid:Valid plan15_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_2L_cover:Covers 8 6 9 10 1 (42991571/4194300) (57671621/5592400):=
  cover_leaf plan15_2L plan15_2L_valid (by unfold Priced;decide +kernel)
def plan15_2RA:Plan:=⟨(57671621/5592400),(69415661/6710880),2,11,8,6,9,10,1,154754471,10846198,676388782,100000000000,724337500000000,(22206751636207/2269584139118182400),⟨16050781250,1531250000,3308593750,0,3549665179,3549665179,0,177734375⟩⟩
theorem plan15_2RA_valid:Valid plan15_2RA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_2RA_cover:Covers 8 6 9 10 1 (57671621/5592400) (69415661/6710880):=
  cover_leaf plan15_2RA plan15_2RA_valid (by unfold Priced;decide +kernel)
def plan15_2RB:Plan:=⟨(69415661/6710880),(87031721/8388600),2,11,8,6,9,10,1,154688935,10878966,674517718,100000000000,724337500000000,(22200846121711/2263305890142617600),⟨16050781250,1531250000,3308593750,0,3549665179,3549665179,0,177734375⟩⟩
theorem plan15_2RB_valid:Valid plan15_2RB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_2RB_cover:Covers 8 6 9 10 1 (69415661/6710880) (87031721/8388600):=
  cover_leaf plan15_2RB plan15_2RB_valid (by unfold Priced;decide +kernel)
theorem plan15_2R_cover:Covers 8 6 9 10 1 (57671621/5592400) (87031721/8388600):=
  join plan15_2RA_cover plan15_2RB_cover
theorem plan15_2_cover:Covers 8 6 9 10 1 (42991571/4194300) (87031721/8388600):=
  join plan15_2L_cover plan15_2R_cover
def plan15_3990A:Plan:=⟨(87031721/8388600),(116391821/11184800),2,12,8,6,9,10,1,160533559,10911734,654599051,100000000000,773662500025600,(2430172617029/219646993440440320),⟨16636718750,1531250000,3503906250,0,2687144886,2687144886,0,197265625⟩⟩
theorem plan15_3990A_valid:Valid plan15_3990A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_3990A_cover:Covers 8 6 9 10 1 (87031721/8388600) (116391821/11184800):=
  cover_leaf plan15_3990A plan15_3990A_valid (by unfold Priced;decide +kernel)
def plan15_3990B:Plan:=⟨(116391821/11184800),(175112021/16777200),2,12,8,6,9,10,1,160468023,10944502,654599051,100000000000,773662500025600,(12147661962841/1098234967202201600),⟨16636718750,1531250000,3503906250,0,2687144886,2687144886,0,197265625⟩⟩
theorem plan15_3990B_valid:Valid plan15_3990B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_3990B_cover:Covers 8 6 9 10 1 (116391821/11184800) (175112021/16777200):=
  cover_leaf plan15_3990B plan15_3990B_valid (by unfold Priced;decide +kernel)
theorem plan15_3990_cover:Covers 8 6 9 10 1 (87031721/8388600) (175112021/16777200):=
  join plan15_3990A_cover plan15_3990B_cover
def plan15_3991_part1:Plan:=⟨(175112021/16777200),(351440393/33554400),2,11,8,6,9,10,1,154481841,10982513,674517718,10000000000,72433750240000,(22182184674277/2263305890142617600),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem plan15_3991_part1_valid:Valid plan15_3991_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_3991_part1_cover:Covers 8 6 9 10 1 (175112021/16777200) (351440393/33554400):=
  cover_leaf plan15_3991_part1 plan15_3991_part1_valid (by unfold Priced;decide +kernel)
def plan15_3991_part2:Plan:=⟨(351440393/33554400),(10510/1000),2,11,8,6,9,10,1,154405819,11020524,674517718,10000000000,72433750240000,(4435066851167/452661178028523520),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem plan15_3991_part2_valid:Valid plan15_3991_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_3991_part2_cover:Covers 8 6 9 10 1 (351440393/33554400) (10510/1000):=
  cover_leaf plan15_3991_part2 plan15_3991_part2_valid (by unfold Priced;decide +kernel)
theorem plan15_3991_cover:Covers 8 6 9 10 1 (175112021/16777200) (10510/1000):=
  (join plan15_3991_part1_cover plan15_3991_part2_cover)
theorem plan15_3_cover:Covers 8 6 9 10 1 (87031721/8388600) (10510/1000):=
 join plan15_3990_cover plan15_3991_cover
theorem cover15:Covers 8 6 9 10 1 (10485748/1048575) (10510/1000):=(join (join plan15_0_cover plan15_1_cover) (join plan15_2_cover plan15_3_cover))
def plan16_0L:Plan:=⟨(6291448/1048575),(105770743/17318400),2,5,4,4,5,6,0,128177731,6404088,881874221,10000000000,44122000000000,(6443833607271/1479539429054873600),⟨241875000,0,241875000,0,538636364,1908618391,0,40312500⟩⟩
theorem plan16_0L_valid:Valid plan16_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_0L_cover:Covers 4 4 5 6 0 (6291448/1048575) (105770743/17318400):=
  cover_leaf plan16_0L plan16_0L_valid (by unfold Priced;decide +kernel)
def plan16_0R:Plan:=⟨(105770743/17318400),(111218823/17895680),2,5,4,4,5,6,0,127952451,6516728,881874221,10000000000,44122000000000,(6436866372711/1479539429054873600),⟨241875000,0,241875000,0,780511364,780511364,0,40312500⟩⟩
theorem plan16_0R_valid:Valid plan16_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_0R_cover:Covers 4 4 5 6 0 (105770743/17318400) (111218823/17895680):=
  cover_leaf plan16_0R plan16_0R_valid (by unfold Priced;decide +kernel)
theorem plan16_0_cover:Covers 4 4 5 6 0 (6291448/1048575) (111218823/17895680):=
 join plan16_0L_cover plan16_0R_cover
def plan16_1:Plan:=⟨(111218823/17895680),(3394236347/536870400),2,10,4,4,5,6,0,157277971,6629368,731148957,100000000000,649220000000000,(2369968034249/272592088439193600),⟨3356250000,0,3356250000,0,3356250000,3356250000,0,559375000⟩⟩
theorem plan16_1_valid:Valid plan16_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_1_cover:Covers 4 4 5 6 0 (111218823/17895680) (3394236347/536870400):=
  cover_leaf plan16_1 plan16_1_valid (by unfold Priced;decide +kernel)
def plan16_2:Plan:=⟨(3394236347/536870400),(862977001/134217600),2,9,4,4,5,6,0,151142531,6742008,756087398,10000000000,60442000028800,(606470388037/79281509944524800),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem plan16_2_valid:Valid plan16_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_2_cover:Covers 4 4 5 6 0 (3394236347/536870400) (862977001/134217600):=
  cover_leaf plan16_2 plan16_2_valid (by unfold Priced;decide +kernel)
def plan16_3:Plan:=⟨(862977001/134217600),(1169859887/178956800),2,9,4,4,5,6,0,150917251,6854648,753750186,10000000000,60442000028800,(4835876146877/632291484028108800),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem plan16_3_valid:Valid plan16_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_3_cover:Covers 4 4 5 6 0 (862977001/134217600) (1169859887/178956800):=
  cover_leaf plan16_3 plan16_3_valid (by unfold Priced;decide +kernel)
def plan16_4:Plan:=⟨(1169859887/178956800),(1783625659/268435200),2,9,4,4,5,6,0,150691971,6967288,753750186,10000000000,60442000028800,(4831076105917/632291484028108800),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem plan16_4_valid:Valid plan16_4:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_4_cover:Covers 4 4 5 6 0 (1169859887/178956800) (1783625659/268435200):=
  cover_leaf plan16_4 plan16_4_valid (by unfold Priced;decide +kernel)
def plan16_5A:Plan:=⟨(1783625659/268435200),(144996919/21474816),2,8,4,4,5,6,0,144556531,7079928,780282220,100000000000,561220000000000,(4371223094077/654548167294976000),⟨0,0,0,0,1704044118,4685294118,0,496875000⟩⟩
theorem plan16_5A_valid:Valid plan16_5A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_5A_cover:Covers 4 4 5 6 0 (1783625659/268435200) (144996919/21474816):=
  cover_leaf plan16_5A plan16_5A_valid (by unfold Priced;decide +kernel)
def plan16_5B:Plan:=⟨(144996919/21474816),(153441443/22369600),0,5,4,4,5,6,0,118203199,7192568,925382286,100000000000,361940000000000,(11567094503/4043056899686400),⟨0,0,0,0,0,8868750000,0,1478125000⟩⟩
theorem plan16_5B_valid:Valid plan16_5B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_5B_cover:Covers 4 4 5 6 0 (144996919/21474816) (153441443/22369600):=
  cover_leaf plan16_5B plan16_5B_valid (by unfold Priced;decide +kernel)
theorem plan16_5_cover:Covers 4 4 5 6 0 (1783625659/268435200) (153441443/22369600):=
  join plan16_5A_cover plan16_5B_cover
def plan16_6:Plan:=⟨(153441443/22369600),(258997993/33554400),0,5,4,4,5,6,0,118203199,8093688,901435220,10000000000,36194000000000,(34701283509/11815291715584000),⟨0,0,0,0,0,886875000,0,147812500⟩⟩
theorem plan16_6_valid:Valid plan16_6:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_6_cover:Covers 4 4 5 6 0 (153441443/22369600) (258997993/33554400):=
  cover_leaf plan16_6 plan16_6_valid (by unfold Priced;decide +kernel)
def plan16_7:Plan:=⟨(258997993/33554400),(151/16),0,5,4,4,5,6,0,118203199,9895927,860099530,10000000000,36194000000000,(34701283509/11273496559616000),⟨0,0,0,0,0,886875000,0,147812500⟩⟩
theorem plan16_7_valid:Valid plan16_7:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_7_cover:Covers 4 4 5 6 0 (258997993/33554400) (151/16):=
  cover_leaf plan16_7 plan16_7_valid (by unfold Priced;decide +kernel)
theorem cover16:Covers 4 4 5 6 0 (6291448/1048575) (151/16):=(join (join (join plan16_0_cover plan16_1_cover) (join plan16_2_cover plan16_3_cover)) (join (join plan16_4_cover plan16_5_cover) (join plan16_6_cover plan16_7_cover)))
def plan17_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,4,10,12,0,121468125,12713971,782787142,10000000000,50940000000000,(2640666298253/525319558534266880),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan17_0L_valid:Valid plan17_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_0L_cover:Covers 10 4 10 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan17_0L plan17_0L_valid (by unfold Priced;decide +kernel)
def plan17_0RA:Plan:=⟨(33903921/2796200),(40894421/3355440),2,6,10,4,10,12,0,121337053,12779507,782787142,100000000000,509400000000000,(2639228307341/525319558534266880),⟨11531250000,1281250000,1281250000,0,12093750000,0,12093750000,0⟩⟩
theorem plan17_0RA_valid:Valid plan17_0RA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_0RA_cover:Covers 10 4 10 12 0 (33903921/2796200) (40894421/3355440):=
  cover_leaf plan17_0RA plan17_0RA_valid (by unfold Priced;decide +kernel)
def plan17_0RB:Plan:=⟨(40894421/3355440),(51380171/4194300),2,6,10,4,10,12,0,121205981,12845043,780282220,100000000000,509400000000000,(2637790316429/523638533835980800),⟨11531250000,1281250000,1281250000,0,12093750000,0,12093750000,0⟩⟩
theorem plan17_0RB_valid:Valid plan17_0RB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_0RB_cover:Covers 10 4 10 12 0 (40894421/3355440) (51380171/4194300):=
  cover_leaf plan17_0RB plan17_0RB_valid (by unfold Priced;decide +kernel)
theorem plan17_0R_cover:Covers 10 4 10 12 0 (33903921/2796200) (51380171/4194300):=
  join plan17_0RA_cover plan17_0RB_cover
theorem plan17_0_cover:Covers 10 4 10 12 0 (12582898/1048575) (51380171/4194300):=
 join plan17_0L_cover plan17_0R_cover
def plan17_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,4,10,12,0,138805389,12910579,703717654,10000000000,64270000000000,(1121346719357/147580288552140800),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan17_1L_valid:Valid plan17_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_1L_cover:Covers 10 4 10 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan17_1L plan17_1L_valid (by unfold Priced;decide +kernel)
def plan17_1RA:Plan:=⟨(68856421/5592400),(82837421/6710880),2,9,10,4,10,12,0,138739851,12943348,703717654,100000000000,642700000000000,(896839688821/118064230841712640),⟨17390625000,1531250000,2046875000,0,5950000000,0,6465625000,42968750⟩⟩
theorem plan17_1RA_valid:Valid plan17_1RA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_1RA_cover:Covers 10 4 10 12 0 (68856421/5592400) (82837421/6710880):=
  cover_leaf plan17_1RA plan17_1RA_valid (by unfold Priced;decide +kernel)
def plan17_1RB:Plan:=⟨(82837421/6710880),(103808921/8388600),2,9,10,4,10,12,0,138674315,12976116,703717654,100000000000,642700000000000,(4483010047049/590321154208563200),⟨17390625000,1531250000,2046875000,0,5950000000,0,6465625000,42968750⟩⟩
theorem plan17_1RB_valid:Valid plan17_1RB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_1RB_cover:Covers 10 4 10 12 0 (82837421/6710880) (103808921/8388600):=
  cover_leaf plan17_1RB plan17_1RB_valid (by unfold Priced;decide +kernel)
theorem plan17_1R_cover:Covers 10 4 10 12 0 (68856421/5592400) (103808921/8388600):=
  join plan17_1RA_cover plan17_1RB_cover
theorem plan17_1_cover:Covers 10 4 10 12 0 (51380171/4194300) (103808921/8388600):=
  join plan17_1L_cover plan17_1R_cover
def plan17_2_L:Plan:=⟨(103808921/8388600),(138761421/11184800),2,9,10,4,10,12,0,138608779,13008884,703717654,10000000000,64270000000000,(4481821649993/590321154208563200),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan17_2_L_valid:Valid plan17_2_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_2_L_cover:Covers 10 4 10 12 0 (103808921/8388600) (138761421/11184800):=
  cover_leaf plan17_2_L plan17_2_L_valid (by unfold Priced;decide +kernel)
def plan17_2_R:Plan:=⟨(138761421/11184800),(208666421/16777200),2,10,10,4,10,12,0,144453403,13041652,680162225,100000000000,690200000000000,(2462943786423/285280714096640000),⟨19031250000,1531250000,2281250000,0,5417279412,0,5417279412,62500000⟩⟩
theorem plan17_2_R_valid:Valid plan17_2_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_2_R_cover:Covers 10 4 10 12 0 (138761421/11184800) (208666421/16777200):=
  cover_leaf plan17_2_R plan17_2_R_valid (by unfold Priced;decide +kernel)
theorem plan17_2_cover:Covers 10 4 10 12 0 (103808921/8388600) (208666421/16777200):=
  join plan17_2_L_cover plan17_2_R_cover
def plan17_3L:Plan:=⟨(208666421/16777200),(418381421/33554400),2,11,10,4,10,12,0,150298027,13074420,659913799,100000000000,739300000012800,(5408944328437/553575817360179200),⟨20671875000,1531250000,2515625000,0,4461348684,0,4461348684,82031250⟩⟩
theorem plan17_3L_valid:Valid plan17_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_3L_cover:Covers 10 4 10 12 0 (208666421/16777200) (418381421/33554400):=
  cover_leaf plan17_3L plan17_3L_valid (by unfold Priced;decide +kernel)
def plan17_3R:Plan:=⟨(418381421/33554400),(25/2),2,14,10,4,10,12,0,167962971,13107188,604307614,100000000000,896200000000000,(439732151217/31683123032883200),⟨25593750000,1531250000,3218750000,0,238750000,0,1926250000,140625000⟩⟩
theorem plan17_3R_valid:Valid plan17_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_3R_cover:Covers 10 4 10 12 0 (418381421/33554400) (25/2):=
  cover_leaf plan17_3R plan17_3R_valid (by unfold Priced;decide +kernel)
theorem plan17_3_cover:Covers 10 4 10 12 0 (208666421/16777200) (25/2):=
  join plan17_3L_cover plan17_3R_cover
theorem cover17:Covers 10 4 10 12 0 (12582898/1048575) (25/2):=(join (join plan17_0_cover plan17_1_cover) (join plan17_2_cover plan17_3_cover))
def plan18_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,4,11,12,0,121468125,12713971,782787142,10000000000,50940000000000,(2640666298253/525319558534266880),⟨1153125000,128125000,128125000,0,1209375000,1930802352,0,0⟩⟩
theorem plan18_0L_valid:Valid plan18_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_0L_cover:Covers 10 4 11 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan18_0L plan18_0L_valid (by unfold Priced;decide +kernel)
def plan18_0R_part1:Plan:=⟨(33903921/2796200),(40894421/3355440),2,9,10,4,11,12,0,139067533,12779507,705754465,10000000000,64270000000000,(1122535116413/148007438778368000),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_0R_part1_valid:Valid plan18_0R_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_0R_part1_cover:Covers 10 4 11 12 0 (33903921/2796200) (40894421/3355440):=
  cover_leaf plan18_0R_part1 plan18_0R_part1_valid (by unfold Priced;decide +kernel)
def plan18_0R_part2:Plan:=⟨(40894421/3355440),(51380171/4194300),2,9,10,4,11,12,0,138936461,12845043,703717654,10000000000,64270000000000,(224388183577/29516057710428160),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_0R_part2_valid:Valid plan18_0R_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_0R_part2_cover:Covers 10 4 11 12 0 (40894421/3355440) (51380171/4194300):=
  cover_leaf plan18_0R_part2 plan18_0R_part2_valid (by unfold Priced;decide +kernel)
theorem plan18_0R_cover:Covers 10 4 11 12 0 (33903921/2796200) (51380171/4194300):=
  (join plan18_0R_part1_cover plan18_0R_part2_cover)
theorem plan18_0_cover:Covers 10 4 11 12 0 (12582898/1048575) (51380171/4194300):=
 join plan18_0L_cover plan18_0R_cover
def plan18_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,4,11,12,0,138805389,12910579,703717654,10000000000,64270000000000,(1121346719357/147580288552140800),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_1L_valid:Valid plan18_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_1L_cover:Covers 10 4 11 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan18_1L plan18_1L_valid (by unfold Priced;decide +kernel)
def plan18_1RA:Plan:=⟨(68856421/5592400),(82837421/6710880),2,9,10,4,11,12,0,138739851,12943348,703717654,100000000000,642700000000000,(896839688821/118064230841712640),⟨17390625000,1531250000,2046875000,0,6465625000,6465625000,0,42968750⟩⟩
theorem plan18_1RA_valid:Valid plan18_1RA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_1RA_cover:Covers 10 4 11 12 0 (68856421/5592400) (82837421/6710880):=
  cover_leaf plan18_1RA plan18_1RA_valid (by unfold Priced;decide +kernel)
def plan18_1RB:Plan:=⟨(82837421/6710880),(103808921/8388600),2,9,10,4,11,12,0,138674315,12976116,703717654,100000000000,642700000000000,(4483010047049/590321154208563200),⟨17390625000,1531250000,2046875000,0,6465625000,6465625000,0,42968750⟩⟩
theorem plan18_1RB_valid:Valid plan18_1RB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_1RB_cover:Covers 10 4 11 12 0 (82837421/6710880) (103808921/8388600):=
  cover_leaf plan18_1RB plan18_1RB_valid (by unfold Priced;decide +kernel)
theorem plan18_1R_cover:Covers 10 4 11 12 0 (68856421/5592400) (103808921/8388600):=
  join plan18_1RA_cover plan18_1RB_cover
theorem plan18_1_cover:Covers 10 4 11 12 0 (51380171/4194300) (103808921/8388600):=
  join plan18_1L_cover plan18_1R_cover
def plan18_2_L:Plan:=⟨(103808921/8388600),(138761421/11184800),2,9,10,4,11,12,0,138608779,13008884,703717654,10000000000,64270000000000,(4481821649993/590321154208563200),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_2_L_valid:Valid plan18_2_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_2_L_cover:Covers 10 4 11 12 0 (103808921/8388600) (138761421/11184800):=
  cover_leaf plan18_2_L plan18_2_L_valid (by unfold Priced;decide +kernel)
def plan18_2_R:Plan:=⟨(138761421/11184800),(208666421/16777200),2,10,10,4,11,12,0,144453403,13041652,680162225,100000000000,690200000000000,(2462943786423/285280714096640000),⟨19031250000,1531250000,2281250000,0,5417279412,5417279412,0,62500000⟩⟩
theorem plan18_2_R_valid:Valid plan18_2_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_2_R_cover:Covers 10 4 11 12 0 (138761421/11184800) (208666421/16777200):=
  cover_leaf plan18_2_R plan18_2_R_valid (by unfold Priced;decide +kernel)
theorem plan18_2_cover:Covers 10 4 11 12 0 (103808921/8388600) (208666421/16777200):=
  join plan18_2_L_cover plan18_2_R_cover
def plan18_3L:Plan:=⟨(208666421/16777200),(418381421/33554400),2,11,10,4,11,12,0,150298027,13074420,659913799,100000000000,739300000012800,(5408944328437/553575817360179200),⟨20671875000,1531250000,2515625000,0,4461348684,4461348684,0,82031250⟩⟩
theorem plan18_3L_valid:Valid plan18_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_3L_cover:Covers 10 4 11 12 0 (208666421/16777200) (418381421/33554400):=
  cover_leaf plan18_3L plan18_3L_valid (by unfold Priced;decide +kernel)
def plan18_3R:Plan:=⟨(418381421/33554400),(25/2),2,14,10,4,11,12,0,167962971,13107188,604307614,100000000000,896200000000000,(439732151217/31683123032883200),⟨25593750000,1531250000,3218750000,0,1926250000,1926250000,0,140625000⟩⟩
theorem plan18_3R_valid:Valid plan18_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_3R_cover:Covers 10 4 11 12 0 (418381421/33554400) (25/2):=
  cover_leaf plan18_3R plan18_3R_valid (by unfold Priced;decide +kernel)
theorem plan18_3_cover:Covers 10 4 11 12 0 (208666421/16777200) (25/2):=
  join plan18_3L_cover plan18_3R_cover
theorem cover18:Covers 10 4 11 12 0 (12582898/1048575) (25/2):=(join (join plan18_0_cover plan18_1_cover) (join plan18_2_cover plan18_3_cover))
def plan19_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,4,9,12,0,121468125,12713971,782787142,10000000000,50940000000000,(2640666298253/525319558534266880),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan19_0L_valid:Valid plan19_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_0L_cover:Covers 10 4 9 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan19_0L plan19_0L_valid (by unfold Priced;decide +kernel)
def plan19_0RA:Plan:=⟨(33903921/2796200),(40894421/3355440),2,6,10,4,9,12,0,121337053,12779507,782787142,100000000000,509400000000000,(2639228307341/525319558534266880),⟨11531250000,1281250000,1281250000,0,12093750000,0,12093750000,0⟩⟩
theorem plan19_0RA_valid:Valid plan19_0RA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_0RA_cover:Covers 10 4 9 12 0 (33903921/2796200) (40894421/3355440):=
  cover_leaf plan19_0RA plan19_0RA_valid (by unfold Priced;decide +kernel)
def plan19_0RB:Plan:=⟨(40894421/3355440),(51380171/4194300),2,6,10,4,9,12,0,121205981,12845043,780282220,100000000000,509400000000000,(2637790316429/523638533835980800),⟨11531250000,1281250000,1281250000,0,12093750000,0,12093750000,0⟩⟩
theorem plan19_0RB_valid:Valid plan19_0RB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_0RB_cover:Covers 10 4 9 12 0 (40894421/3355440) (51380171/4194300):=
  cover_leaf plan19_0RB plan19_0RB_valid (by unfold Priced;decide +kernel)
theorem plan19_0R_cover:Covers 10 4 9 12 0 (33903921/2796200) (51380171/4194300):=
  join plan19_0RA_cover plan19_0RB_cover
theorem plan19_0_cover:Covers 10 4 9 12 0 (12582898/1048575) (51380171/4194300):=
 join plan19_0L_cover plan19_0R_cover
def plan19_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,4,9,12,0,138805389,12910579,703717654,10000000000,64270000000000,(1121346719357/147580288552140800),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan19_1L_valid:Valid plan19_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_1L_cover:Covers 10 4 9 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan19_1L plan19_1L_valid (by unfold Priced;decide +kernel)
def plan19_1RA:Plan:=⟨(68856421/5592400),(82837421/6710880),2,9,10,4,9,12,0,138739851,12943348,703717654,100000000000,642700000000000,(896839688821/118064230841712640),⟨17390625000,1531250000,2046875000,0,6465625000,0,6465625000,42968750⟩⟩
theorem plan19_1RA_valid:Valid plan19_1RA:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_1RA_cover:Covers 10 4 9 12 0 (68856421/5592400) (82837421/6710880):=
  cover_leaf plan19_1RA plan19_1RA_valid (by unfold Priced;decide +kernel)
def plan19_1RB:Plan:=⟨(82837421/6710880),(103808921/8388600),2,9,10,4,9,12,0,138674315,12976116,703717654,100000000000,642700000000000,(4483010047049/590321154208563200),⟨17390625000,1531250000,2046875000,0,6465625000,0,6465625000,42968750⟩⟩
theorem plan19_1RB_valid:Valid plan19_1RB:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_1RB_cover:Covers 10 4 9 12 0 (82837421/6710880) (103808921/8388600):=
  cover_leaf plan19_1RB plan19_1RB_valid (by unfold Priced;decide +kernel)
theorem plan19_1R_cover:Covers 10 4 9 12 0 (68856421/5592400) (103808921/8388600):=
  join plan19_1RA_cover plan19_1RB_cover
theorem plan19_1_cover:Covers 10 4 9 12 0 (51380171/4194300) (103808921/8388600):=
  join plan19_1L_cover plan19_1R_cover
def plan19_2_L:Plan:=⟨(103808921/8388600),(138761421/11184800),2,9,10,4,9,12,0,138608779,13008884,703717654,10000000000,64270000000000,(4481821649993/590321154208563200),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan19_2_L_valid:Valid plan19_2_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_2_L_cover:Covers 10 4 9 12 0 (103808921/8388600) (138761421/11184800):=
  cover_leaf plan19_2_L plan19_2_L_valid (by unfold Priced;decide +kernel)
def plan19_2_R:Plan:=⟨(138761421/11184800),(208666421/16777200),2,10,10,4,9,12,0,144453403,13041652,680162225,100000000000,690200000000000,(2462943786423/285280714096640000),⟨19031250000,1531250000,2281250000,0,5417279412,0,5417279412,62500000⟩⟩
theorem plan19_2_R_valid:Valid plan19_2_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_2_R_cover:Covers 10 4 9 12 0 (138761421/11184800) (208666421/16777200):=
  cover_leaf plan19_2_R plan19_2_R_valid (by unfold Priced;decide +kernel)
theorem plan19_2_cover:Covers 10 4 9 12 0 (103808921/8388600) (208666421/16777200):=
  join plan19_2_L_cover plan19_2_R_cover
def plan19_3L:Plan:=⟨(208666421/16777200),(418381421/33554400),2,11,10,4,9,12,0,150298027,13074420,659913799,100000000000,739300000012800,(5408944328437/553575817360179200),⟨20671875000,1531250000,2515625000,0,3476973684,0,4461348684,82031250⟩⟩
theorem plan19_3L_valid:Valid plan19_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_3L_cover:Covers 10 4 9 12 0 (208666421/16777200) (418381421/33554400):=
  cover_leaf plan19_3L plan19_3L_valid (by unfold Priced;decide +kernel)
def plan19_3R:Plan:=⟨(418381421/33554400),(25/2),2,14,10,4,9,12,0,167962971,13107188,604307614,100000000000,896200000000000,(439732151217/31683123032883200),⟨25593750000,1531250000,3218750000,0,1926250000,0,1926250000,140625000⟩⟩
theorem plan19_3R_valid:Valid plan19_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_3R_cover:Covers 10 4 9 12 0 (418381421/33554400) (25/2):=
  cover_leaf plan19_3R plan19_3R_valid (by unfold Priced;decide +kernel)
theorem plan19_3_cover:Covers 10 4 9 12 0 (208666421/16777200) (25/2):=
  join plan19_3L_cover plan19_3R_cover
theorem cover19:Covers 10 4 9 12 0 (12582898/1048575) (25/2):=(join (join plan19_0_cover plan19_1_cover) (join plan19_2_cover plan19_3_cover))
def coverX20:Plan:=⟨(7340023/1048575),(71/10),2,4,4,4,6,7,0,120185981,7444883,904780066,10000000000,40571818225600,(5662977485007/1517969059977625600),⟨0,0,0,0,756250000,1768773654,236647727,33806818⟩⟩
theorem coverX20_valid:Valid coverX20:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX20_cover:Covers 4 4 6 7 0 (7340023/1048575) (71/10):=
  cover_leaf coverX20 coverX20_valid (by unfold Priced;decide +kernel)
def coverX21_part1:Plan:=⟨(11534323/1048575),(185681633/16777200),2,8,8,6,10,11,0,135506181,11605103,740024827,100000000000,588608823529600,(16515172317787/2483111273588326400),⟨4933823529,0,1233455882,0,5506944444,21655584470,0,112132353⟩⟩
theorem coverX21_part1_valid:Valid coverX21_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part1_cover:Covers 8 6 10 11 0 (11534323/1048575) (185681633/16777200):=
  cover_leaf coverX21_part1 coverX21_part1_valid (by unfold Priced;decide +kernel)
def coverX21_part2:Plan:=⟨(185681633/16777200),(31135683/2796200),2,8,8,6,10,11,0,135364623,11675882,737785717,100000000000,588608823529600,(1031585956309/154724879197798400),⟨4933823529,0,1233455882,0,5506944444,6740400327,0,112132353⟩⟩
theorem coverX21_part2_valid:Valid coverX21_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part2_cover:Covers 8 6 10 11 0 (185681633/16777200) (31135683/2796200):=
  cover_leaf coverX21_part2 coverX21_part2_valid (by unfold Priced;decide +kernel)
def coverX21_part3:Plan:=⟨(31135683/2796200),(187946563/16777200),2,8,8,6,10,11,0,135223065,11746661,737785717,100000000000,588608823529600,(128596623177/19340609899724800),⟨4933823529,0,1233455882,0,6740400327,6740400327,0,112132353⟩⟩
theorem coverX21_part3_valid:Valid coverX21_part3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part3_cover:Covers 8 6 10 11 0 (31135683/2796200) (187946563/16777200):=
  cover_leaf coverX21_part3 coverX21_part3_valid (by unfold Priced;decide +kernel)
def coverX21_part4A:Plan:=⟨(187946563/16777200),(125675197/11184800),2,9,8,6,10,11,0,141062447,11782050,714020998,100000000000,633567647056000,(4545820081159/598964225599078400),⟨5742647059,0,1435661765,0,5613081120,5613081120,0,130514706⟩⟩
theorem coverX21_part4A_valid:Valid coverX21_part4A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part4A_cover:Covers 8 6 10 11 0 (187946563/16777200) (125675197/11184800):=
  cover_leaf coverX21_part4A coverX21_part4A_valid (by unfold Priced;decide +kernel)
def coverX21_part4B:Plan:=⟨(125675197/11184800),(47269757/4194300),2,9,8,6,10,11,0,140991667,11817440,711936263,100000000000,633567647056000,(4544496990619/597215423129190400),⟨5742647059,0,1435661765,0,5613081120,5613081120,0,130514706⟩⟩
theorem coverX21_part4B_valid:Valid coverX21_part4B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part4B_cover:Covers 8 6 10 11 0 (125675197/11184800) (47269757/4194300):=
  cover_leaf coverX21_part4B coverX21_part4B_valid (by unfold Priced;decide +kernel)
theorem coverX21_part4_cover:Covers 8 6 10 11 0 (187946563/16777200) (47269757/4194300):=
  join coverX21_part4A_cover coverX21_part4B_cover
def coverX21_part5A:Plan:=⟨(47269757/4194300),(379290521/33554400),2,11,8,6,10,11,0,152741209,11852829,668966126,100000000000,728285294115200,(4387191720141/448935567703408640),⟨7360294118,0,1840073529,0,3657381222,3657381222,0,167279412⟩⟩
theorem coverX21_part5A_valid:Valid coverX21_part5A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part5A_cover:Covers 8 6 10 11 0 (47269757/4194300) (379290521/33554400):=
  cover_leaf coverX21_part5A coverX21_part5A_valid (by unfold Priced;decide +kernel)
def coverX21_part5B:Plan:=⟨(379290521/33554400),(63403831/5592400),2,11,8,6,10,11,0,152670429,11888219,668966126,100000000000,728285294115200,(4385950911351/448935567703408640),⟨7360294118,0,1840073529,0,3657381222,3657381222,0,167279412⟩⟩
theorem coverX21_part5B_valid:Valid coverX21_part5B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part5B_cover:Covers 8 6 10 11 0 (379290521/33554400) (63403831/5592400):=
  cover_leaf coverX21_part5B coverX21_part5B_valid (by unfold Priced;decide +kernel)
theorem coverX21_part5_cover:Covers 8 6 10 11 0 (47269757/4194300) (63403831/5592400):=
  join coverX21_part5A_cover coverX21_part5B_cover
def coverX21_part6A:Plan:=⟨(63403831/5592400),(381555451/33554400),2,13,8,6,10,11,0,164419971,11923608,629259702,100000000000,829402941174400,(2180736165279/175953765675827200),⟨8977941176,0,2244485294,0,2244485294,2244485294,0,204044118⟩⟩
theorem coverX21_part6A_valid:Valid coverX21_part6A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part6A_cover:Covers 8 6 10 11 0 (63403831/5592400) (381555451/33554400):=
  cover_leaf coverX21_part6A coverX21_part6A_valid (by unfold Priced;decide +kernel)
def coverX21_part6B:Plan:=⟨(381555451/33554400),(95671979/8388600),2,13,8,6,10,11,0,164349191,11958998,629259702,100000000000,829402941174400,(2180136694069/175953765675827200),⟨8977941176,0,2244485294,0,2244485294,2244485294,0,204044118⟩⟩
theorem coverX21_part6B_valid:Valid coverX21_part6B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part6B_cover:Covers 8 6 10 11 0 (381555451/33554400) (95671979/8388600):=
  cover_leaf coverX21_part6B coverX21_part6B_valid (by unfold Priced;decide +kernel)
theorem coverX21_part6_cover:Covers 8 6 10 11 0 (63403831/5592400) (95671979/8388600):=
  join coverX21_part6A_cover coverX21_part6B_cover
def coverX21_part7A:Plan:=⟨(95671979/8388600),(127940127/11184800),2,13,8,6,10,11,0,164278413,11994387,629259702,100000000000,830820098166400,(1089768619899/87976882837913600),⟨10948223039,307291667,2352941176,0,2045649510,2045649510,0,185968137⟩⟩
theorem coverX21_part7A_valid:Valid coverX21_part7A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part7A_cover:Covers 8 6 10 11 0 (95671979/8388600) (127940127/11184800):=
  cover_leaf coverX21_part7A coverX21_part7A_valid (by unfold Priced;decide +kernel)
def coverX21_part7B:Plan:=⟨(127940127/11184800),(192476423/16777200),2,13,8,6,10,11,0,164207633,12029777,629259702,100000000000,830820098166400,(544734442147/43988441418956800),⟨10948223039,307291667,2352941176,0,2045649510,2045649510,0,185968137⟩⟩
theorem coverX21_part7B_valid:Valid coverX21_part7B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part7B_cover:Covers 8 6 10 11 0 (127940127/11184800) (192476423/16777200):=
  cover_leaf coverX21_part7B coverX21_part7B_valid (by unfold Priced;decide +kernel)
theorem coverX21_part7_cover:Covers 8 6 10 11 0 (95671979/8388600) (192476423/16777200):=
  join coverX21_part7A_cover coverX21_part7B_cover
def coverX21_part8A:Plan:=⟨(192476423/16777200),(386085311/33554400),2,13,8,6,10,11,0,164136855,12065166,627639984,100000000000,830820098166400,(726112771439/58500286565580800),⟨10948223039,307291667,2352941176,0,2045649510,2045649510,0,185968137⟩⟩
theorem coverX21_part8A_valid:Valid coverX21_part8A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part8A_cover:Covers 8 6 10 11 0 (192476423/16777200) (386085311/33554400):=
  cover_leaf coverX21_part8A coverX21_part8A_valid (by unfold Priced;decide +kernel)
def coverX21_part8B:Plan:=⟨(386085311/33554400),(577/50),2,13,8,6,10,11,0,164066075,12100556,627639984,100000000000,830820098166400,(2177738843107/175500859696742400),⟨10948223039,307291667,2352941176,0,2045649510,2045649510,0,185968137⟩⟩
theorem coverX21_part8B_valid:Valid coverX21_part8B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part8B_cover:Covers 8 6 10 11 0 (386085311/33554400) (577/50):=
  cover_leaf coverX21_part8B coverX21_part8B_valid (by unfold Priced;decide +kernel)
theorem coverX21_part8_cover:Covers 8 6 10 11 0 (192476423/16777200) (577/50):=
  join coverX21_part8A_cover coverX21_part8B_cover
theorem coverX21_cover:Covers 8 6 10 11 0 (11534323/1048575) (577/50):=
  (join (join (join (join (join (join (join coverX21_part1_cover coverX21_part2_cover) coverX21_part3_cover) coverX21_part4_cover) coverX21_part5_cover) coverX21_part6_cover) coverX21_part7_cover) coverX21_part8_cover)
def coverX22:Plan:=⟨(13631473/1048575),(13200/1000),2,7,10,8,12,13,0,125123847,13841190,744544067,100000000000,552404762201600,(7249427809579/1249137663357747200),⟨13936011905,1531250000,1569940476,0,9788461538,19535331857,0,2976190⟩⟩
theorem coverX22_valid:Valid coverX22:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX22_cover:Covers 10 8 12 13 0 (13631473/1048575) (13200/1000):=
  cover_leaf coverX22 coverX22_valid (by unfold Priced;decide +kernel)
def coverX23:Plan:=⟨(25/2),(63/5),2,13,10,10,11,12,1,161843097,13212045,621243645,10000000000,82792576032000,(12903397943497/1042273882079232000),⟨535227273,59469697,59469697,0,0,172443182,0,14370265⟩⟩
theorem coverX23_valid:Valid coverX23:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX23_cover:Covers 10 10 11 12 1 (25/2) (63/5):=
  cover_leaf coverX23 coverX23_valid (by unfold Priced;decide +kernel)
def coverX24:Plan:=⟨(12582898/1048575),(1201/100),2,6,10,6,9,12,0,121709295,12593386,782787142,100000000000,509400000000000,(3311245381327/656649448167833600),⟨11531250000,1281250000,1281250000,0,19407098140,0,12093750000,0⟩⟩
theorem coverX24_valid:Valid coverX24:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX24_cover:Covers 10 6 9 12 0 (12582898/1048575) (1201/100):=
  cover_leaf coverX24 coverX24_valid (by unfold Priced;decide +kernel)
def coverX25A:Plan:=⟨(8388598/1048575),(8430542/1048575),2,6,6,2,7,8,0,130034983,8430542,825171598,100000000000,496300000000000,(699226173187/138440821367111680),⟨16796875000,828125000,3640625000,0,18763826890,18763826890,0,351562500⟩⟩
theorem coverX25A_valid:Valid coverX25A:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX25A_cover:Covers 6 2 7 8 0 (8388598/1048575) (8430542/1048575):=
  cover_leaf coverX25A coverX25A_valid (by unfold Priced;decide +kernel)
def coverX25B:Plan:=⟨(8430542/1048575),(202/25),2,6,6,2,7,8,0,129951095,8472486,825171598,100000000000,496300000000000,(13946729385737/2768816427342233600),⟨16796875000,828125000,3640625000,0,5348011364,8160511364,0,351562500⟩⟩
theorem coverX25B_valid:Valid coverX25B:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkPoints_of_fast _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX25B_cover:Covers 6 2 7 8 0 (8430542/1048575) (202/25):=
  cover_leaf coverX25B coverX25B_valid (by unfold Priced;decide +kernel)
theorem coverX25_cover:Covers 6 2 7 8 0 (8388598/1048575) (202/25):=
  join coverX25A_cover coverX25B_cover
def recovery0 (c:T3Cert):Bool:=
 c.d2 == 6 && c.dg == 6 && c.d1 == 7 && c.hasDStar && c.dStar == 8 && c.mode == 0 && c.cLoNum == 8388598 && c.cLoDen == 1048575 && c.cHiNum == 89 && c.cHiDen == 10
def recovery1 (c:T3Cert):Bool:=
 c.d2 == 8 && c.dg == 4 && c.d1 == 10 && c.hasDStar && c.dStar == 11 && c.mode == 0 && c.cLoNum == 11534323 && c.cLoDen == 1048575 && c.cHiNum == 11508 && c.cHiDen == 1000
def recovery2 (c:T3Cert):Bool:=
 c.d2 == 8 && c.dg == 8 && c.d1 == 9 && c.hasDStar && c.dStar == 10 && c.mode == 1 && c.cLoNum == 10485748 && c.cLoDen == 1048575 && c.cHiNum == 74448821 && c.cHiDen == 4194300
def recovery3 (c:T3Cert):Bool:=
 c.d2 == 6 && c.dg == 6 && c.d1 == 8 && c.hasDStar && c.dStar == 9 && c.mode == 0 && c.cLoNum == 9437173 && c.cLoDen == 1048575 && c.cHiNum == 19 && c.cHiDen == 2
def recovery4 (c:T3Cert):Bool:=
 c.d2 == 8 && c.dg == 4 && c.d1 == 8 && c.hasDStar && c.dStar == 10 && c.mode == 0 && c.cLoNum == 10485748 && c.cLoDen == 1048575 && c.cHiNum == 21 && c.cHiDen == 2
def recovery5 (c:T3Cert):Bool:=
 c.d2 == 8 && c.dg == 4 && c.d1 == 9 && c.hasDStar && c.dStar == 10 && c.mode == 0 && c.cLoNum == 10485748 && c.cLoDen == 1048575 && c.cHiNum == 107 && c.cHiDen == 10
def recovery6 (c:T3Cert):Bool:=
 c.d2 == 6 && c.dg == 4 && c.d1 == 8 && c.hasDStar && c.dStar == 9 && c.mode == 0 && c.cLoNum == 9437173 && c.cLoDen == 1048575 && c.cHiNum == 9508 && c.cHiDen == 1000
def recovery7 (c:T3Cert):Bool:=
 c.d2 == 6 && c.dg == 4 && c.d1 == 6 && c.hasDStar && c.dStar == 8 && c.mode == 0 && c.cLoNum == 8388598 && c.cLoDen == 1048575 && c.cHiNum == 17 && c.cHiDen == 2
def recovery8 (c:T3Cert):Bool:=
 c.d2 == 6 && c.dg == 4 && c.d1 == 7 && c.hasDStar && c.dStar == 8 && c.mode == 0 && c.cLoNum == 8388598 && c.cLoDen == 1048575 && c.cHiNum == 17 && c.cHiDen == 2
def recovery9 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 6 && c.d1 == 10 && c.hasDStar && c.dStar == 12 && c.mode == 0 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 25 && c.cHiDen == 2
def recovery10 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 6 && c.d1 == 11 && c.hasDStar && c.dStar == 12 && c.mode == 0 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 25 && c.cHiDen == 2
def recovery11 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 8 && c.d1 == 10 && c.hasDStar && c.dStar == 12 && c.mode == 1 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 25 && c.cHiDen == 2
def recovery12 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 8 && c.d1 == 11 && c.hasDStar && c.dStar == 12 && c.mode == 1 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 25 && c.cHiDen == 2
def recovery13 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 10 && c.d1 == 11 && c.hasDStar && c.dStar == 12 && c.mode == 1 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 25 && c.cHiDen == 2
def recovery14 (c:T3Cert):Bool:=
 c.d2 == 8 && c.dg == 6 && c.d1 == 8 && c.hasDStar && c.dStar == 10 && c.mode == 1 && c.cLoNum == 10485748 && c.cLoDen == 1048575 && c.cHiNum == 21 && c.cHiDen == 2
def recovery15 (c:T3Cert):Bool:=
 c.d2 == 8 && c.dg == 6 && c.d1 == 9 && c.hasDStar && c.dStar == 10 && c.mode == 1 && c.cLoNum == 10485748 && c.cLoDen == 1048575 && c.cHiNum == 10510 && c.cHiDen == 1000
def recovery16 (c:T3Cert):Bool:=
 c.d2 == 4 && c.dg == 4 && c.d1 == 5 && c.hasDStar && c.dStar == 6 && c.mode == 0 && c.cLoNum == 6291448 && c.cLoDen == 1048575 && c.cHiNum == 151 && c.cHiDen == 16
def recovery17 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 4 && c.d1 == 10 && c.hasDStar && c.dStar == 12 && c.mode == 0 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 25 && c.cHiDen == 2
def recovery18 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 4 && c.d1 == 11 && c.hasDStar && c.dStar == 12 && c.mode == 0 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 25 && c.cHiDen == 2
def recovery19 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 4 && c.d1 == 9 && c.hasDStar && c.dStar == 12 && c.mode == 0 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 25 && c.cHiDen == 2
def recovery20 (c:T3Cert):Bool:=
 c.d2 == 4 && c.dg == 4 && c.d1 == 6 && c.hasDStar && c.dStar == 7 && c.mode == 0 && c.cLoNum == 7340023 && c.cLoDen == 1048575 && c.cHiNum == 71 && c.cHiDen == 10
def recovery21 (c:T3Cert):Bool:=
 c.d2 == 8 && c.dg == 6 && c.d1 == 10 && c.hasDStar && c.dStar == 11 && c.mode == 0 && c.cLoNum == 11534323 && c.cLoDen == 1048575 && c.cHiNum == 577 && c.cHiDen == 50
def recovery22 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 8 && c.d1 == 12 && c.hasDStar && c.dStar == 13 && c.mode == 0 && c.cLoNum == 13631473 && c.cLoDen == 1048575 && c.cHiNum == 13200 && c.cHiDen == 1000
def recovery23 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 10 && c.d1 == 11 && c.hasDStar && c.dStar == 12 && c.mode == 1 && c.cLoNum == 25 && c.cLoDen == 2 && c.cHiNum == 63 && c.cHiDen == 5
def recovery24 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 6 && c.d1 == 9 && c.hasDStar && c.dStar == 12 && c.mode == 0 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 1201 && c.cHiDen == 100
def recovery25 (c:T3Cert):Bool:=
 c.d2 == 6 && c.dg == 2 && c.d1 == 7 && c.hasDStar && c.dStar == 8 && c.mode == 0 && c.cLoNum == 8388598 && c.cLoDen == 1048575 && c.cHiNum == 202 && c.cHiDen == 25
def recoveryRow (c:T3Cert):Bool:=
 recovery0 c || (recovery1 c || (recovery2 c || (recovery3 c || (recovery4 c || (recovery5 c || (recovery6 c || (recovery7 c || (recovery8 c || (recovery9 c || (recovery10 c || (recovery11 c || (recovery12 c || (recovery13 c || (recovery14 c || (recovery15 c || (recovery16 c || (recovery17 c || (recovery18 c || (recovery19 c || (recovery20 c || (recovery21 c || (recovery22 c || (recovery23 c || (recovery24 c || recovery25 c))))))))))))))))))))))))
def t2RecoveryRow (c:T2Cert):Bool:=
 c.d1 == 1 && c.d2 == 0 &&
  c.cLoNum == 229 && c.cLoDen == 100 && c.cHiNum == 29 && c.cHiDen == 10
structure T2Profile {E:Type*} [Fintype E] (k:E→ℕ) (S:Finset E) (c:ℚ):Prop where
 many:A≤S.card
 f1Fit:(∑ i∈S,((2*k i-1:ℕ):ℚ))≤(c-1)*wY+1
 lc1Lead:(∑ i,((2*k i-1-1:ℕ):ℚ))≤(c-2)*wY+1
def Recovery {E:Type*} [Fintype E] (WF:ℕ) (k:E→ℕ) (fits:Finset E):Prop:=
 (∃ (d2 dg d1 ds mode:ℕ) (l u:ℚ),Covers d2 dg d1 ds mode l u ∧
  ∃ r:E→ℕ,∃ g:ℚ,l≤(WF:ℚ)/wY∧(WF:ℚ)/wY≤u ∧
  (dg:ℚ)≤g∧g≤top d2 dg d1 ((WF:ℚ)/wY)∧Profile d2 dg d1 ds mode k r fits ((WF:ℚ)/wY) g) ∨
 ((229:ℚ)/100≤(WF:ℚ)/wY∧(WF:ℚ)/wY≤29/10∧T2Profile k fits ((WF:ℚ)/wY))
theorem t2_recovery_of_row {E:Type*} [Fintype E] (c:T2Cert) (W_F d1 d2:ℕ)
  (k:E→ℕ) (Az:Finset E)
  (recover:t2RecoveryRow c=true)
  (hcd1:c.d1=d1)
  (hc_lo:(c.cLoNum:ℚ)/c.cLoDen≤(W_F:ℚ)/wY)
  (hc_hi:(W_F:ℚ)/wY≤(c.cHiNum:ℚ)/c.cHiDen)
  (hAz:A≤Az.card)
  (hf1_sum:(∑ i∈Az,((2*k i-1:ℕ):ℚ))≤((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1)
  (hlc1_sum:(∑ i:E,((2*k i-1-c.d1:ℕ):ℚ)) ≤
    ((W_F:ℚ)/(wY:ℚ)-1-(c.d1:ℚ))*(wY:ℚ)+1):
  Recovery W_F k Az:=by
 simp only[t2RecoveryRow,Bool.and_eq_true,beq_iff_eq] at recover
 have e1:c.d1=1:=by clear * - recover;tauto
 have loN:c.cLoNum=229:=by clear * - recover;tauto
 have loD:c.cLoDen=100:=by clear * - recover;tauto
 have hiN:c.cHiNum=29:=by clear * - recover;tauto
 have hiD:c.cHiDen=10:=by clear * - recover;tauto
 refine Or.inr ⟨?_, ?_,⟨hAz,hf1_sum, ?_⟩⟩
 ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
 ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
 ·rw[e1] at hlc1_sum
  have hsub:((W_F:ℚ)/(wY:ℚ)-1-((1:ℕ):ℚ))=(W_F:ℚ)/(wY:ℚ)-2:=by norm_num;ring
  simpa only [hsub] using hlc1_sum
theorem recovery_of_row {E:Type*} [Fintype E] (c:T3Cert) (W_F d2 dg d1:ℕ)
  (k rr:E→ℕ) (Az:Finset E) (cgVal:ℚ)
  (recover:recoveryRow c=true)
  (hcd2:c.d2=d2) (hcdg:c.dg=dg) (hcd1:c.d1=d1)
  (hc_lo:(c.cLoNum:ℚ)/c.cLoDen≤(W_F:ℚ)/wY)
  (hc_hi:(W_F:ℚ)/wY≤(c.cHiNum:ℚ)/c.cHiDen)
  (hcg_lo:(dg:ℚ)≤cgVal)
  (hcg_hi:cgVal≤max (dg:ℚ) ((W_F:ℚ)/(wY:ℚ) -
    ((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ)))
  (hrr_le: ∀ i,rr i≤2*k i) (hAz:A≤Az.card)
  (hg_sum:(∑ i∈Az,(rr i:ℚ))≤cgVal*(wY:ℚ))
  (hh1_sum:(∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ))≤((W_F:ℚ)/(wY:ℚ)-1-cgVal)*(wY:ℚ)+1)
  (hh2_sum:(∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ))≤((W_F:ℚ)/(wY:ℚ)-2-cgVal)*(wY:ℚ)+2)
  (hlcg_sum:(∑ i:E,((B6407ParityT3.charge d2 dg d1 (rr i)):ℚ))≤(cgVal-(dg:ℚ))*(wY:ℚ))
  (hlch1_sum:(∑ i:E,((2*k i-1-rr i-(d1-dg):ℕ):ℚ)) ≤
    ((W_F:ℚ)/(wY:ℚ)-1-cgVal-((d1-dg:ℕ):ℚ))*(wY:ℚ)+1)
  (hlch2_sum:(∑ i:E,((2*k i-2-rr i-(d2-dg):ℕ):ℚ)) ≤
    ((W_F:ℚ)/(wY:ℚ)-2-cgVal-((d2-dg:ℕ):ℚ))*(wY:ℚ)+2)
  (hrf0:c.hasDStar=true →
   let dStarEff:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
   (∑ i:E,(t3Vrf0Ord c.mode c.dg dStarEff (k i) (rr i):ℚ)) ≤
    ((c.dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(dStarEff:ℚ))+(dStarEff:ℚ)*cgVal)*(wY:ℚ)):
  Recovery W_F k Az:=by
 simp only[recoveryRow,Bool.or_eq_true_iff] at recover
 rcases recover with tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag
 ·simp only[recovery0,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=8388598:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=89:=by clear * - tag;tauto
  have hiD:c.cHiDen=10:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover0,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery1,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=11:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=11534323:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=11508:=by clear * - tag;tauto
  have hiD:c.cHiDen=1000:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover1,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery2,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=10:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=10485748:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=74448821:=by clear * - tag;tauto
  have hiD:c.cHiDen=4194300:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover2,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery3,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=8:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=9:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=9437173:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=19:=by clear * - tag;tauto
  have hiD:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover3,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery4,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=8:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=10:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=10485748:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=21:=by clear * - tag;tauto
  have hiD:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover4,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery5,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=10:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=10485748:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=107:=by clear * - tag;tauto
  have hiD:c.cHiDen=10:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover5,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery6,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=8:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=9:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=9437173:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=9508:=by clear * - tag;tauto
  have hiD:c.cHiDen=1000:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover6,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery7,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=6:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=8388598:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=17:=by clear * - tag;tauto
  have hiD:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover7,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery8,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=8388598:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=17:=by clear * - tag;tauto
  have hiD:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover8,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery9,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=25:=by clear * - tag;tauto
  have hiD:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover9,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery10,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=25:=by clear * - tag;tauto
  have hiD:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover10,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery11,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=25:=by clear * - tag;tauto
  have hiD:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover11,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery12,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=25:=by clear * - tag;tauto
  have hiD:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover12,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery13,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=10:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=25:=by clear * - tag;tauto
  have hiD:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover13,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery14,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=8:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=10:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=10485748:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=21:=by clear * - tag;tauto
  have hiD:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover14,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery15,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=10:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=10485748:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=10510:=by clear * - tag;tauto
  have hiD:c.cHiDen=1000:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover15,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery16,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=4:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=5:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=6:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=6291448:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=151:=by clear * - tag;tauto
  have hiD:c.cHiDen=16:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover16,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery17,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=25:=by clear * - tag;tauto
  have hiD:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover17,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery18,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=25:=by clear * - tag;tauto
  have hiD:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover18,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery19,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=25:=by clear * - tag;tauto
  have hiD:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover19,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery20,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=4:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=6:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=7:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=7340023:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=71:=by clear * - tag;tauto
  have hiD:c.cHiDen=10:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,coverX20_cover,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery21,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=11:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=11534323:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=577:=by clear * - tag;tauto
  have hiD:c.cHiDen=50:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,coverX21_cover,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery22,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=12:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=13:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=13631473:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=13200:=by clear * - tag;tauto
  have hiD:c.cHiDen=1000:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,coverX22_cover,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery23,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=10:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=25:=by clear * - tag;tauto
  have loD:c.cLoDen=2:=by clear * - tag;tauto
  have hiN:c.cHiNum=63:=by clear * - tag;tauto
  have hiD:c.cHiDen=5:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,coverX23_cover,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery24,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=1201:=by clear * - tag;tauto
  have hiD:c.cHiDen=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,coverX24_cover,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[recovery25,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=2:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=8388598:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=202:=by clear * - tag;tauto
  have hiD:c.cHiDen=25:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,coverX25_cover,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
   ·simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
namespace Sector0
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 21 3 7 k) 8-rankKerDFast (mult 21 3 7 k-k) 6
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 21 3 7 k) 8-rankKerD (mult 21 3 7 k-k) 6:=by
 simp only[t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:21≤k):t2RankFee k=rankKerD 18 8:=by
 rw[t2RankFee_eq]
 unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:21-3≤k)]
 have h0:rankKerD 0 6=0:=by decide
 rw[h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k-1)+2*(2*k-1-1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+441*fit hit 2≤26200000000000+441*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 22).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤21):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤21
 ·exact bounded k hk
 ·have a1:2*21-1≤2*k-1:=by omega
  have a2:2*21-1-1≤2*k-1-1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp[fit,h]
  have growth:t2Rhs 21 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 21 le_rfl
  unfold t2Point at h ⊢
  rw[t2_fee_constant k (by omega),← t2_fee_constant 21 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c-1)*wY+1)+2*((c-2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (4024336620805:ℚ)/219722576475193344+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 106411481 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (229/100)<t2Quotient (229/100)∧t2Objective (12/5)<t2Quotient (12/5):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(229:ℚ)/100≤c) (hi:c≤12/5)
  (h:T2Profile k S c):
  (4024336620805:ℚ)/219722576475193344+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+441*fit (decide (i∈S)) 2)) ≤
  (∑ i,(26200000000000+441*u i)) at pt
 simp only[Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+441*(S.card:ℚ)*2 ≤
   (N:ℚ)*26200000000000+441*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+441*S.card*2 ≤
   N*26200000000000+441*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i-1))+2*(∑ i,(2*k i-1-1)):=by
  dsimp only[u,t2Rhs]
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ))-(S.card:ℚ)*2≤t2RawLinear c:=by
  rw[eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤2)
  linarith only[h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441) ≤
   (26200000000000:ℚ)/(441*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*26200000000000+441*t2RawLinear c:=by linarith only[pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only[raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*26200000000000+441*t2RawLinear c)
  exact clean.trans (by field_simp[nn.ne'];ring_nf;exact le_rfl)
 let t:=(c-229/100)/(12/5-229/100)
 have den:(0:ℚ)<12/5-229/100:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1-t)*(229/100)+t*(12/5):=by dsimp[t];field_simp[den.ne'];ring
 have aff:t2Objective c=(1-t)*t2Objective (229/100)+t*t2Objective (12/5):=by
  rw[cl];unfold t2Objective t2RawLinear;ring
 have sec:(1-t)*t2Quotient (229/100)+t*t2Quotient (12/5)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 106411481 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 106411481 8*(106411481/(wY-1))+N*rankKerD 39 6*(197+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((4024336620805:ℚ)/219722576475193344)*N*441*949361946:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤197):
  localSize (mult 21 3 7 k) 8 1 T-localSize (mult 21 3 7 k-k) 6 1 (T-H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
 let μ:=mult 21 3 7 k
 let a:=rankKerD (μ-k) 6
 have μmax:μ≤39:=mult_le 21 3 7 k (by decide)
 have hA:a≤rankKerD 39 6:=
  rankKerD_mono_left 6 ((Nat.sub_le μ k).trans μmax)
 have L:=local_cost (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H≤rankKerD 39 6*(197+8+2*39):=by
  have h₁:6+2*(μ-k)+H≤197+8+2*39:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ-k) 6:ℤ)+a*H≤(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
 unfold localSize
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
def t2Degree:ℕ:=(2*106411481+8*(2516580-2*(wY-1)))/wY
def t2Height:ℕ:=2*949361946+8*197
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤5000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (S:Finset I) (lo:(229:ℚ)/100≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤12/5)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2516580:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw[div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num[wY])
 have wf:f.WF≤2516580:=by exact_mod_cast wfQ
 have ww:f.WF≤106411481:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 106411481 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(4024336620805:ℚ)/219722576475193344+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 106411481 8:ℚ)-varsKerDExact wY (106411481-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 106411481 8:ℚ)-varsKerDExact wY (106411481-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤949361946:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 949361946 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (949361946-mixed 1 f.F))) <
   sourceSize wY 106411481 8 1 949361946-sourceSize wY (106411481-f.WF) 6 1 (949361946-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 106411481 8:ℤ)-varsKerDExact wY (106411481-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 949361946 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (949361946-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(949361946+1)+(N:ℤ)*(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 949361946 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 949361946 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (949361946-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(949361946+1) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 106411481 8:ℚ)≤(varsKerDExact wY 106411481 8:ℚ)*(106411481/(wY-1):ℕ):=by
   exact_mod_cast global_cost 106411481 8
  have cof:(varsKerDExact wY (106411481-f.WF) 6:ℚ)*((949361946:ℚ)-H+1) ≤
    (varsKerDExact wY (106411481-f.WF) 6:ℚ)*(949361946+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (106411481-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((4024336620805:ℚ)/219722576475193344)*N*441*(949361946+1):=by
   have hpos:(0:ℚ)<((4024336620805:ℚ)/219722576475193344)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 106411481 8:ℚ)*(106411481/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((4024336620805:ℚ)/219722576475193344)*N*441*(949361946+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(949361946+1)<(V:ℚ)*(949361946+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<949361946+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 106411481 8 1 949361946 -
    sourceSize wY (106411481-f.WF) 6 1 (949361946-H):ℤ):ℚ) =
    (varsKerDExact wY 106411481 8:ℚ)*(949361946+1)-gMoment wY 106411481 8 -
    ((varsKerDExact wY (106411481-f.WF) 6:ℚ)*((949361946:ℚ)-H+1) -
     gMoment wY (106411481-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤949361946:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:106411481/(wY-1)≤949361946-mixed 1 f.F+1:=by
  have hcap:197+106411481/(wY-1)≤949361946:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤949361946-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 106411481 949361946 2516580 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (fits:Finset I) (lo:(229:ℚ)/100≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤12/5)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤5000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector0
namespace Sector1
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 21 3 7 k) 8-rankKerDFast (mult 21 3 7 k-k) 6
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 21 3 7 k) 8-rankKerD (mult 21 3 7 k-k) 6:=by
 simp only[t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:21≤k):t2RankFee k=rankKerD 18 8:=by
 rw[t2RankFee_eq]
 unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:21-3≤k)]
 have h0:rankKerD 0 6=0:=by decide
 rw[h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k-1)+2*(2*k-1-1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+441*fit hit 2≤26200000000000+441*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 22).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤21):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤21
 ·exact bounded k hk
 ·have a1:2*21-1≤2*k-1:=by omega
  have a2:2*21-1-1≤2*k-1-1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp[fit,h]
  have growth:t2Rhs 21 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 21 le_rfl
  unfold t2Point at h ⊢
  rw[t2_fee_constant k (by omega),← t2_fee_constant 21 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c-1)*wY+1)+2*((c-2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (16084081684075:ℚ)/878890305900773376+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 106096907 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (12/5)<t2Quotient (12/5)∧t2Objective (5/2)<t2Quotient (5/2):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(12:ℚ)/5≤c) (hi:c≤5/2)
  (h:T2Profile k S c):
  (16084081684075:ℚ)/878890305900773376+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+441*fit (decide (i∈S)) 2)) ≤
  (∑ i,(26200000000000+441*u i)) at pt
 simp only[Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+441*(S.card:ℚ)*2 ≤
   (N:ℚ)*26200000000000+441*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+441*S.card*2 ≤
   N*26200000000000+441*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i-1))+2*(∑ i,(2*k i-1-1)):=by
  dsimp only[u,t2Rhs]
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ))-(S.card:ℚ)*2≤t2RawLinear c:=by
  rw[eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤2)
  linarith only[h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441) ≤
   (26200000000000:ℚ)/(441*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*26200000000000+441*t2RawLinear c:=by linarith only[pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only[raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*26200000000000+441*t2RawLinear c)
  exact clean.trans (by field_simp[nn.ne'];ring_nf;exact le_rfl)
 let t:=(c-12/5)/(5/2-12/5)
 have den:(0:ℚ)<5/2-12/5:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1-t)*(12/5)+t*(5/2):=by dsimp[t];field_simp[den.ne'];ring
 have aff:t2Objective c=(1-t)*t2Objective (12/5)+t*t2Objective (5/2):=by
  rw[cl];unfold t2Objective t2RawLinear;ring
 have sec:(1-t)*t2Quotient (12/5)+t*t2Quotient (5/2)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 106096907 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 106096907 8*(106096907/(wY-1))+N*rankKerD 39 6*(197+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((16084081684075:ℚ)/878890305900773376)*N*441*949361946:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤197):
  localSize (mult 21 3 7 k) 8 1 T-localSize (mult 21 3 7 k-k) 6 1 (T-H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
 let μ:=mult 21 3 7 k
 let a:=rankKerD (μ-k) 6
 have μmax:μ≤39:=mult_le 21 3 7 k (by decide)
 have hA:a≤rankKerD 39 6:=
  rankKerD_mono_left 6 ((Nat.sub_le μ k).trans μmax)
 have L:=local_cost (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H≤rankKerD 39 6*(197+8+2*39):=by
  have h₁:6+2*(μ-k)+H≤197+8+2*39:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ-k) 6:ℤ)+a*H≤(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
 unfold localSize
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
def t2Degree:ℕ:=(2*106096907+8*(2621438-2*(wY-1)))/wY
def t2Height:ℕ:=2*949361946+8*197
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤5000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (S:Finset I) (lo:(12:ℚ)/5≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤5/2)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2621438:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw[div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num[wY])
 have wf:f.WF≤2621438:=by exact_mod_cast wfQ
 have ww:f.WF≤106096907:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 106096907 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(16084081684075:ℚ)/878890305900773376+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 106096907 8:ℚ)-varsKerDExact wY (106096907-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 106096907 8:ℚ)-varsKerDExact wY (106096907-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤949361946:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 949361946 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (949361946-mixed 1 f.F))) <
   sourceSize wY 106096907 8 1 949361946-sourceSize wY (106096907-f.WF) 6 1 (949361946-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 106096907 8:ℤ)-varsKerDExact wY (106096907-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 949361946 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (949361946-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(949361946+1)+(N:ℤ)*(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 949361946 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 949361946 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (949361946-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(949361946+1) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 106096907 8:ℚ)≤(varsKerDExact wY 106096907 8:ℚ)*(106096907/(wY-1):ℕ):=by
   exact_mod_cast global_cost 106096907 8
  have cof:(varsKerDExact wY (106096907-f.WF) 6:ℚ)*((949361946:ℚ)-H+1) ≤
    (varsKerDExact wY (106096907-f.WF) 6:ℚ)*(949361946+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (106096907-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((16084081684075:ℚ)/878890305900773376)*N*441*(949361946+1):=by
   have hpos:(0:ℚ)<((16084081684075:ℚ)/878890305900773376)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 106096907 8:ℚ)*(106096907/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((16084081684075:ℚ)/878890305900773376)*N*441*(949361946+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(949361946+1)<(V:ℚ)*(949361946+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<949361946+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 106096907 8 1 949361946 -
    sourceSize wY (106096907-f.WF) 6 1 (949361946-H):ℤ):ℚ) =
    (varsKerDExact wY 106096907 8:ℚ)*(949361946+1)-gMoment wY 106096907 8 -
    ((varsKerDExact wY (106096907-f.WF) 6:ℚ)*((949361946:ℚ)-H+1) -
     gMoment wY (106096907-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤949361946:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:106096907/(wY-1)≤949361946-mixed 1 f.F+1:=by
  have hcap:197+106096907/(wY-1)≤949361946:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤949361946-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 106096907 949361946 2621438 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (fits:Finset I) (lo:(12:ℚ)/5≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤5/2)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤5000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector1
namespace Sector2
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 21 3 7 k) 8-rankKerDFast (mult 21 3 7 k-k) 6
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 21 3 7 k) 8-rankKerD (mult 21 3 7 k-k) 6:=by
 simp only[t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:21≤k):t2RankFee k=rankKerD 18 8:=by
 rw[t2RankFee_eq]
 unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:21-3≤k)]
 have h0:rankKerD 0 6=0:=by decide
 rw[h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k-1)+2*(2*k-1-1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+441*fit hit 2≤26200000000000+441*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 22).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤21):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤21
 ·exact bounded k hk
 ·have a1:2*21-1≤2*k-1:=by omega
  have a2:2*21-1-1≤2*k-1-1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp[fit,h]
  have growth:t2Rhs 21 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 21 le_rfl
  unfold t2Point at h ⊢
  rw[t2_fee_constant k (by omega),← t2_fee_constant 21 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c-1)*wY+1)+2*((c-2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (4012394751145:ℚ)/219722576475193344+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 105782336 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (5/2)<t2Quotient (5/2)∧t2Objective (13/5)<t2Quotient (13/5):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(5:ℚ)/2≤c) (hi:c≤13/5)
  (h:T2Profile k S c):
  (4012394751145:ℚ)/219722576475193344+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+441*fit (decide (i∈S)) 2)) ≤
  (∑ i,(26200000000000+441*u i)) at pt
 simp only[Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+441*(S.card:ℚ)*2 ≤
   (N:ℚ)*26200000000000+441*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+441*S.card*2 ≤
   N*26200000000000+441*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i-1))+2*(∑ i,(2*k i-1-1)):=by
  dsimp only[u,t2Rhs]
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ))-(S.card:ℚ)*2≤t2RawLinear c:=by
  rw[eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤2)
  linarith only[h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441) ≤
   (26200000000000:ℚ)/(441*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*26200000000000+441*t2RawLinear c:=by linarith only[pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only[raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*26200000000000+441*t2RawLinear c)
  exact clean.trans (by field_simp[nn.ne'];ring_nf;exact le_rfl)
 let t:=(c-5/2)/(13/5-5/2)
 have den:(0:ℚ)<13/5-5/2:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1-t)*(5/2)+t*(13/5):=by dsimp[t];field_simp[den.ne'];ring
 have aff:t2Objective c=(1-t)*t2Objective (5/2)+t*t2Objective (13/5):=by
  rw[cl];unfold t2Objective t2RawLinear;ring
 have sec:(1-t)*t2Quotient (5/2)+t*t2Quotient (13/5)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 105782336 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 105782336 8*(105782336/(wY-1))+N*rankKerD 39 6*(197+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((4012394751145:ℚ)/219722576475193344)*N*441*949361946:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤197):
  localSize (mult 21 3 7 k) 8 1 T-localSize (mult 21 3 7 k-k) 6 1 (T-H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
 let μ:=mult 21 3 7 k
 let a:=rankKerD (μ-k) 6
 have μmax:μ≤39:=mult_le 21 3 7 k (by decide)
 have hA:a≤rankKerD 39 6:=
  rankKerD_mono_left 6 ((Nat.sub_le μ k).trans μmax)
 have L:=local_cost (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H≤rankKerD 39 6*(197+8+2*39):=by
  have h₁:6+2*(μ-k)+H≤197+8+2*39:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ-k) 6:ℤ)+a*H≤(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
 unfold localSize
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
def t2Degree:ℕ:=(2*105782336+8*(2726295-2*(wY-1)))/wY
def t2Height:ℕ:=2*949361946+8*197
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤5000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (S:Finset I) (lo:(5:ℚ)/2≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤13/5)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2726295:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw[div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num[wY])
 have wf:f.WF≤2726295:=by exact_mod_cast wfQ
 have ww:f.WF≤105782336:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 105782336 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(4012394751145:ℚ)/219722576475193344+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 105782336 8:ℚ)-varsKerDExact wY (105782336-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 105782336 8:ℚ)-varsKerDExact wY (105782336-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤949361946:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 949361946 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (949361946-mixed 1 f.F))) <
   sourceSize wY 105782336 8 1 949361946-sourceSize wY (105782336-f.WF) 6 1 (949361946-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 105782336 8:ℤ)-varsKerDExact wY (105782336-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 949361946 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (949361946-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(949361946+1)+(N:ℤ)*(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 949361946 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 949361946 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (949361946-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(949361946+1) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 105782336 8:ℚ)≤(varsKerDExact wY 105782336 8:ℚ)*(105782336/(wY-1):ℕ):=by
   exact_mod_cast global_cost 105782336 8
  have cof:(varsKerDExact wY (105782336-f.WF) 6:ℚ)*((949361946:ℚ)-H+1) ≤
    (varsKerDExact wY (105782336-f.WF) 6:ℚ)*(949361946+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (105782336-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((4012394751145:ℚ)/219722576475193344)*N*441*(949361946+1):=by
   have hpos:(0:ℚ)<((4012394751145:ℚ)/219722576475193344)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 105782336 8:ℚ)*(105782336/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((4012394751145:ℚ)/219722576475193344)*N*441*(949361946+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(949361946+1)<(V:ℚ)*(949361946+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<949361946+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 105782336 8 1 949361946 -
    sourceSize wY (105782336-f.WF) 6 1 (949361946-H):ℤ):ℚ) =
    (varsKerDExact wY 105782336 8:ℚ)*(949361946+1)-gMoment wY 105782336 8 -
    ((varsKerDExact wY (105782336-f.WF) 6:ℚ)*((949361946:ℚ)-H+1) -
     gMoment wY (105782336-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤949361946:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:105782336/(wY-1)≤949361946-mixed 1 f.F+1:=by
  have hcap:197+105782336/(wY-1)≤949361946:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤949361946-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 105782336 949361946 2726295 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (fits:Finset I) (lo:(5:ℚ)/2≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤13/5)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤5000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector2
namespace Sector3
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 21 3 7 k) 8-rankKerDFast (mult 21 3 7 k-k) 6
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 21 3 7 k) 8-rankKerD (mult 21 3 7 k-k) 6:=by
 simp only[t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:21≤k):t2RankFee k=rankKerD 18 8:=by
 rw[t2RankFee_eq]
 unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:21-3≤k)]
 have h0:rankKerD 0 6=0:=by decide
 rw[h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k-1)+2*(2*k-1-1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+441*fit hit 2≤26200000000000+441*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 22).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤21):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤21
 ·exact bounded k hk
 ·have a1:2*21-1≤2*k-1:=by omega
  have a2:2*21-1-1≤2*k-1-1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp[fit,h]
  have growth:t2Rhs 21 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 21 le_rfl
  unfold t2Point at h ⊢
  rw[t2_fee_constant k (by omega),← t2_fee_constant 21 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c-1)*wY+1)+2*((c-2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (1002285710605:ℚ)/54930644118798336+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 105467762 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (13/5)<t2Quotient (13/5)∧t2Objective (27/10)<t2Quotient (27/10):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(13:ℚ)/5≤c) (hi:c≤27/10)
  (h:T2Profile k S c):
  (1002285710605:ℚ)/54930644118798336+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+441*fit (decide (i∈S)) 2)) ≤
  (∑ i,(26200000000000+441*u i)) at pt
 simp only[Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+441*(S.card:ℚ)*2 ≤
   (N:ℚ)*26200000000000+441*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+441*S.card*2 ≤
   N*26200000000000+441*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i-1))+2*(∑ i,(2*k i-1-1)):=by
  dsimp only[u,t2Rhs]
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ))-(S.card:ℚ)*2≤t2RawLinear c:=by
  rw[eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤2)
  linarith only[h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441) ≤
   (26200000000000:ℚ)/(441*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*26200000000000+441*t2RawLinear c:=by linarith only[pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only[raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*26200000000000+441*t2RawLinear c)
  exact clean.trans (by field_simp[nn.ne'];ring_nf;exact le_rfl)
 let t:=(c-13/5)/(27/10-13/5)
 have den:(0:ℚ)<27/10-13/5:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1-t)*(13/5)+t*(27/10):=by dsimp[t];field_simp[den.ne'];ring
 have aff:t2Objective c=(1-t)*t2Objective (13/5)+t*t2Objective (27/10):=by
  rw[cl];unfold t2Objective t2RawLinear;ring
 have sec:(1-t)*t2Quotient (13/5)+t*t2Quotient (27/10)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 105467762 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 105467762 8*(105467762/(wY-1))+N*rankKerD 39 6*(197+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((1002285710605:ℚ)/54930644118798336)*N*441*949361946:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤197):
  localSize (mult 21 3 7 k) 8 1 T-localSize (mult 21 3 7 k-k) 6 1 (T-H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
 let μ:=mult 21 3 7 k
 let a:=rankKerD (μ-k) 6
 have μmax:μ≤39:=mult_le 21 3 7 k (by decide)
 have hA:a≤rankKerD 39 6:=
  rankKerD_mono_left 6 ((Nat.sub_le μ k).trans μmax)
 have L:=local_cost (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H≤rankKerD 39 6*(197+8+2*39):=by
  have h₁:6+2*(μ-k)+H≤197+8+2*39:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ-k) 6:ℤ)+a*H≤(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
 unfold localSize
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
def t2Degree:ℕ:=(2*105467762+8*(2831153-2*(wY-1)))/wY
def t2Height:ℕ:=2*949361946+8*197
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤5000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (S:Finset I) (lo:(13:ℚ)/5≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤27/10)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2831153:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw[div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num[wY])
 have wf:f.WF≤2831153:=by exact_mod_cast wfQ
 have ww:f.WF≤105467762:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 105467762 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(1002285710605:ℚ)/54930644118798336+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 105467762 8:ℚ)-varsKerDExact wY (105467762-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 105467762 8:ℚ)-varsKerDExact wY (105467762-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤949361946:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 949361946 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (949361946-mixed 1 f.F))) <
   sourceSize wY 105467762 8 1 949361946-sourceSize wY (105467762-f.WF) 6 1 (949361946-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 105467762 8:ℤ)-varsKerDExact wY (105467762-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 949361946 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (949361946-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(949361946+1)+(N:ℤ)*(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 949361946 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 949361946 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (949361946-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(949361946+1) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 105467762 8:ℚ)≤(varsKerDExact wY 105467762 8:ℚ)*(105467762/(wY-1):ℕ):=by
   exact_mod_cast global_cost 105467762 8
  have cof:(varsKerDExact wY (105467762-f.WF) 6:ℚ)*((949361946:ℚ)-H+1) ≤
    (varsKerDExact wY (105467762-f.WF) 6:ℚ)*(949361946+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (105467762-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((1002285710605:ℚ)/54930644118798336)*N*441*(949361946+1):=by
   have hpos:(0:ℚ)<((1002285710605:ℚ)/54930644118798336)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 105467762 8:ℚ)*(105467762/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((1002285710605:ℚ)/54930644118798336)*N*441*(949361946+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(949361946+1)<(V:ℚ)*(949361946+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<949361946+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 105467762 8 1 949361946 -
    sourceSize wY (105467762-f.WF) 6 1 (949361946-H):ℤ):ℚ) =
    (varsKerDExact wY 105467762 8:ℚ)*(949361946+1)-gMoment wY 105467762 8 -
    ((varsKerDExact wY (105467762-f.WF) 6:ℚ)*((949361946:ℚ)-H+1) -
     gMoment wY (105467762-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤949361946:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:105467762/(wY-1)≤949361946-mixed 1 f.F+1:=by
  have hcap:197+105467762/(wY-1)≤949361946:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤949361946-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 105467762 949361946 2831153 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (fits:Finset I) (lo:(13:ℚ)/5≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤27/10)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤5000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector3
namespace Sector4
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 21 3 7 k) 8-rankKerDFast (mult 21 3 7 k-k) 6
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 21 3 7 k) 8-rankKerD (mult 21 3 7 k-k) 6:=by
 simp only[t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:21≤k):t2RankFee k=rankKerD 18 8:=by
 rw[t2RankFee_eq]
 unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:21-3≤k)]
 have h0:rankKerD 0 6=0:=by decide
 rw[h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k-1)+2*(2*k-1-1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+441*fit hit 2≤26200000000000+441*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 22).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤21):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤21
 ·exact bounded k hk
 ·have a1:2*21-1≤2*k-1:=by omega
  have a2:2*21-1-1≤2*k-1-1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp[fit,h]
  have growth:t2Rhs 21 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 21 le_rfl
  unfold t2Point at h ⊢
  rw[t2_fee_constant k (by omega),← t2_fee_constant 21 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c-1)*wY+1)+2*((c-2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (4005890965345:ℚ)/218658542491533312+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 105153191 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (27/10)<t2Quotient (27/10)∧t2Objective (14/5)<t2Quotient (14/5):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(27:ℚ)/10≤c) (hi:c≤14/5)
  (h:T2Profile k S c):
  (4005890965345:ℚ)/218658542491533312+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+441*fit (decide (i∈S)) 2)) ≤
  (∑ i,(26200000000000+441*u i)) at pt
 simp only[Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+441*(S.card:ℚ)*2 ≤
   (N:ℚ)*26200000000000+441*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+441*S.card*2 ≤
   N*26200000000000+441*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i-1))+2*(∑ i,(2*k i-1-1)):=by
  dsimp only[u,t2Rhs]
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ))-(S.card:ℚ)*2≤t2RawLinear c:=by
  rw[eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤2)
  linarith only[h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441) ≤
   (26200000000000:ℚ)/(441*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*26200000000000+441*t2RawLinear c:=by linarith only[pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only[raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*26200000000000+441*t2RawLinear c)
  exact clean.trans (by field_simp[nn.ne'];ring_nf;exact le_rfl)
 let t:=(c-27/10)/(14/5-27/10)
 have den:(0:ℚ)<14/5-27/10:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1-t)*(27/10)+t*(14/5):=by dsimp[t];field_simp[den.ne'];ring
 have aff:t2Objective c=(1-t)*t2Objective (27/10)+t*t2Objective (14/5):=by
  rw[cl];unfold t2Objective t2RawLinear;ring
 have sec:(1-t)*t2Quotient (27/10)+t*t2Quotient (14/5)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 105153191 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 105153191 8*(105153191/(wY-1))+N*rankKerD 39 6*(197+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((4005890965345:ℚ)/218658542491533312)*N*441*944764542:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤197):
  localSize (mult 21 3 7 k) 8 1 T-localSize (mult 21 3 7 k-k) 6 1 (T-H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
 let μ:=mult 21 3 7 k
 let a:=rankKerD (μ-k) 6
 have μmax:μ≤39:=mult_le 21 3 7 k (by decide)
 have hA:a≤rankKerD 39 6:=
  rankKerD_mono_left 6 ((Nat.sub_le μ k).trans μmax)
 have L:=local_cost (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H≤rankKerD 39 6*(197+8+2*39):=by
  have h₁:6+2*(μ-k)+H≤197+8+2*39:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ-k) 6:ℤ)+a*H≤(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
 unfold localSize
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
def t2Degree:ℕ:=(2*105153191+8*(2936010-2*(wY-1)))/wY
def t2Height:ℕ:=2*944764542+8*197
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤5000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (S:Finset I) (lo:(27:ℚ)/10≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤14/5)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2936010:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw[div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num[wY])
 have wf:f.WF≤2936010:=by exact_mod_cast wfQ
 have ww:f.WF≤105153191:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 105153191 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(4005890965345:ℚ)/218658542491533312+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 105153191 8:ℚ)-varsKerDExact wY (105153191-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 105153191 8:ℚ)-varsKerDExact wY (105153191-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤944764542:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 944764542 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (944764542-mixed 1 f.F))) <
   sourceSize wY 105153191 8 1 944764542-sourceSize wY (105153191-f.WF) 6 1 (944764542-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 105153191 8:ℤ)-varsKerDExact wY (105153191-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 944764542 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (944764542-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(944764542+1)+(N:ℤ)*(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 944764542 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 944764542 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (944764542-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(944764542+1) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 105153191 8:ℚ)≤(varsKerDExact wY 105153191 8:ℚ)*(105153191/(wY-1):ℕ):=by
   exact_mod_cast global_cost 105153191 8
  have cof:(varsKerDExact wY (105153191-f.WF) 6:ℚ)*((944764542:ℚ)-H+1) ≤
    (varsKerDExact wY (105153191-f.WF) 6:ℚ)*(944764542+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (105153191-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((4005890965345:ℚ)/218658542491533312)*N*441*(944764542+1):=by
   have hpos:(0:ℚ)<((4005890965345:ℚ)/218658542491533312)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 105153191 8:ℚ)*(105153191/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((4005890965345:ℚ)/218658542491533312)*N*441*(944764542+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(944764542+1)<(V:ℚ)*(944764542+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<944764542+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 105153191 8 1 944764542 -
    sourceSize wY (105153191-f.WF) 6 1 (944764542-H):ℤ):ℚ) =
    (varsKerDExact wY 105153191 8:ℚ)*(944764542+1)-gMoment wY 105153191 8 -
    ((varsKerDExact wY (105153191-f.WF) 6:ℚ)*((944764542:ℚ)-H+1) -
     gMoment wY (105153191-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤944764542:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:105153191/(wY-1)≤944764542-mixed 1 f.F+1:=by
  have hcap:197+105153191/(wY-1)≤944764542:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤944764542-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 105153191 944764542 2936010 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (fits:Finset I) (lo:(27:ℚ)/10≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤14/5)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤5000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector4
namespace Sector5
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 21 3 7 k) 8-rankKerDFast (mult 21 3 7 k-k) 6
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 21 3 7 k) 8-rankKerD (mult 21 3 7 k-k) 6:=by
 simp only[t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:21≤k):t2RankFee k=rankKerD 18 8:=by
 rw[t2RankFee_eq]
 unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:21-3≤k)]
 have h0:rankKerD 0 6=0:=by decide
 rw[h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k-1)+2*(2*k-1-1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+441*fit hit 2≤26200000000000+441*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 22).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤21):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤21
 ·exact bounded k hk
 ·have a1:2*21-1≤2*k-1:=by omega
  have a2:2*21-1-1≤2*k-1-1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp[fit,h]
  have growth:t2Rhs 21 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 21 le_rfl
  unfold t2Point at h ⊢
  rw[t2_fee_constant k (by omega),← t2_fee_constant 21 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c-1)*wY+1)+2*((c-2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (1000659764155:ℚ)/54664635622883328+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 104838617 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (14/5)<t2Quotient (14/5)∧t2Objective (29/10)<t2Quotient (29/10):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(14:ℚ)/5≤c) (hi:c≤29/10)
  (h:T2Profile k S c):
  (1000659764155:ℚ)/54664635622883328+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+441*fit (decide (i∈S)) 2)) ≤
  (∑ i,(26200000000000+441*u i)) at pt
 simp only[Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+441*(S.card:ℚ)*2 ≤
   (N:ℚ)*26200000000000+441*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+441*S.card*2 ≤
   N*26200000000000+441*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i-1))+2*(∑ i,(2*k i-1-1)):=by
  dsimp only[u,t2Rhs]
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ))-(S.card:ℚ)*2≤t2RawLinear c:=by
  rw[eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤2)
  linarith only[h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441) ≤
   (26200000000000:ℚ)/(441*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*26200000000000+441*t2RawLinear c:=by linarith only[pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only[raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*26200000000000+441*t2RawLinear c)
  exact clean.trans (by field_simp[nn.ne'];ring_nf;exact le_rfl)
 let t:=(c-14/5)/(29/10-14/5)
 have den:(0:ℚ)<29/10-14/5:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1-t)*(14/5)+t*(29/10):=by dsimp[t];field_simp[den.ne'];ring
 have aff:t2Objective c=(1-t)*t2Objective (14/5)+t*t2Objective (29/10):=by
  rw[cl];unfold t2Objective t2RawLinear;ring
 have sec:(1-t)*t2Quotient (14/5)+t*t2Quotient (29/10)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 104838617 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 104838617 8*(104838617/(wY-1))+N*rankKerD 39 6*(197+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((1000659764155:ℚ)/54664635622883328)*N*441*944764542:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤197):
  localSize (mult 21 3 7 k) 8 1 T-localSize (mult 21 3 7 k-k) 6 1 (T-H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
 let μ:=mult 21 3 7 k
 let a:=rankKerD (μ-k) 6
 have μmax:μ≤39:=mult_le 21 3 7 k (by decide)
 have hA:a≤rankKerD 39 6:=
  rankKerD_mono_left 6 ((Nat.sub_le μ k).trans μmax)
 have L:=local_cost (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H≤rankKerD 39 6*(197+8+2*39):=by
  have h₁:6+2*(μ-k)+H≤197+8+2*39:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ-k) 6:ℤ)+a*H≤(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
 unfold localSize
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
def t2Degree:ℕ:=(2*104838617+8*(3040868-2*(wY-1)))/wY
def t2Height:ℕ:=2*944764542+8*197
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤5000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (S:Finset I) (lo:(14:ℚ)/5≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤29/10)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤3040868:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw[div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num[wY])
 have wf:f.WF≤3040868:=by exact_mod_cast wfQ
 have ww:f.WF≤104838617:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 104838617 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(1000659764155:ℚ)/54664635622883328+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 104838617 8:ℚ)-varsKerDExact wY (104838617-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 104838617 8:ℚ)-varsKerDExact wY (104838617-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤944764542:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 944764542 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (944764542-mixed 1 f.F))) <
   sourceSize wY 104838617 8 1 944764542-sourceSize wY (104838617-f.WF) 6 1 (944764542-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 104838617 8:ℤ)-varsKerDExact wY (104838617-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 944764542 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (944764542-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(944764542+1)+(N:ℤ)*(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 944764542 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 944764542 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (944764542-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(944764542+1) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 104838617 8:ℚ)≤(varsKerDExact wY 104838617 8:ℚ)*(104838617/(wY-1):ℕ):=by
   exact_mod_cast global_cost 104838617 8
  have cof:(varsKerDExact wY (104838617-f.WF) 6:ℚ)*((944764542:ℚ)-H+1) ≤
    (varsKerDExact wY (104838617-f.WF) 6:ℚ)*(944764542+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (104838617-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((1000659764155:ℚ)/54664635622883328)*N*441*(944764542+1):=by
   have hpos:(0:ℚ)<((1000659764155:ℚ)/54664635622883328)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 104838617 8:ℚ)*(104838617/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((1000659764155:ℚ)/54664635622883328)*N*441*(944764542+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(944764542+1)<(V:ℚ)*(944764542+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<944764542+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 104838617 8 1 944764542 -
    sourceSize wY (104838617-f.WF) 6 1 (944764542-H):ℤ):ℚ) =
    (varsKerDExact wY 104838617 8:ℚ)*(944764542+1)-gMoment wY 104838617 8 -
    ((varsKerDExact wY (104838617-f.WF) 6:ℚ)*((944764542:ℚ)-H+1) -
     gMoment wY (104838617-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤944764542:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:104838617/(wY-1)≤944764542-mixed 1 f.F+1:=by
  have hcap:197+104838617/(wY-1)≤944764542:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤944764542-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 104838617 944764542 3040868 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (fits:Finset I) (lo:(14:ℚ)/5≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤29/10)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤5000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector5
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (fits:Finset I) (lo:(229:ℚ)/100≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤29/10)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤5000000000000000000:=by
 rcases le_total ((f.WF:ℚ)/wY) (12/5) with cut0 | cut0
 ·exact Sector0.labels_of_t2_recovery f seed fits lo cut0 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (5/2) with cut1 | cut1
 ·exact Sector1.labels_of_t2_recovery f seed fits cut0 cut1 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (13/5) with cut2 | cut2
 ·exact Sector2.labels_of_t2_recovery f seed fits cut1 cut2 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (27/10) with cut3 | cut3
 ·exact Sector3.labels_of_t2_recovery f seed fits cut2 cut3 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (14/5) with cut4 | cut4
 ·exact Sector4.labels_of_t2_recovery f seed fits cut3 cut4 geom S P Az deg many matchP onF nonzero bad
 exact Sector5.labels_of_t2_recovery f seed fits cut4 hi geom S P Az deg many matchP onF nonzero bad
