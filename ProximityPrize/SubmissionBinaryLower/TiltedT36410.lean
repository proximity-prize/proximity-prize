import ProximityPrize.SubmissionBinaryLower.WeightedQuadraticK6410
import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import ProximityPrize.SubmissionBinaryLower.GroupOfGridRouting6407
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
 rankKerDFast (mult 40 d knee k) 8 - rankKerDFast (mult 40 d knee k - k) 6
theorem rankFee_eq (d knee k:ℕ):
  rankFee d knee k=rankKerD (mult 40 d knee k) 8 - rankKerD (mult 40 d knee k - k) 6:=by
 simp only [rankFee,rankKerDFast_eq]
def fit (hit:Bool) (a:ℕ):=if hit then a else 0
/-- Allowed degree profiles for the tilted recovery rows. -/
def Shape (d2 dg d1 ds mode:ℕ):Prop:=
 (d2=6∧dg=6∧d1=7∧ds=8∧mode=0) ∨
 (d2=8∧dg=4∧d1=10∧ds=11∧mode=0) ∨
 (d2=8∧dg=8∧d1=9∧ds=10∧mode=1) ∨
 (d2=6∧dg=6∧d1=8∧ds=9∧mode=0) ∨
 (d2=8∧dg=4∧d1=8∧ds=10∧mode=0) ∨
 (d2=8∧dg=4∧d1=9∧ds=10∧mode=0) ∨
 (d2=6∧dg=4∧d1=8∧ds=9∧mode=0) ∨
 (d2=6∧dg=4∧d1=6∧ds=8∧mode=0) ∨
 (d2=6∧dg=4∧d1=7∧ds=8∧mode=0) ∨
 (d2=10∧dg=6∧d1=10∧ds=12∧mode=0) ∨
 (d2=10∧dg=6∧d1=11∧ds=12∧mode=0) ∨
 (d2=10∧dg=8∧d1=10∧ds=12∧mode=1) ∨
 (d2=10∧dg=8∧d1=11∧ds=12∧mode=1) ∨
 (d2=10∧dg=10∧d1=11∧ds=12∧mode=1) ∨
 (d2=8∧dg=6∧d1=8∧ds=10∧mode=1) ∨
 (d2=8∧dg=6∧d1=9∧ds=10∧mode=1) ∨
 (d2=4∧dg=4∧d1=5∧ds=6∧mode=0) ∨
 (d2=10∧dg=4∧d1=10∧ds=12∧mode=0) ∨
 (d2=10∧dg=4∧d1=11∧ds=12∧mode=0) ∨
 (d2=10∧dg=4∧d1=9∧ds=12∧mode=0)
def rfOrder (p:Plan) (k r:ℕ):ℕ:=
 if p.ds+3≤k then 2*p.dg*k+p.ds*r - p.ds*p.dg
 else t3Vrf0Ord p.mode p.dg p.ds k r
private theorem shape_bounds (p:Plan) (shape:Shape p.d2 p.dg p.d1 p.ds p.mode):
  (0<p.dg∧p.dg≤10∧2*(p.dg/2)=p.dg) ∧
  (0<p.ds∧p.ds≤12)∧p.mode≠3∧p.dg≤p.d2∧p.dg≤p.d1:=by
 rcases shape with ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ <;>
  rw [h2,hg,h1,hs,hm]<;>decide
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
 rw [rankFee_eq]
 unfold mult
 rw [if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le ((Nat.sub_le _ _).trans h)]
 simp [rankKerD]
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
  have a₁:2*40-1-r₀≤2*k-1-r:=by dsimp [r₀];omega
  have a₂:2*40-2-r₀≤2*k-2-r:=by dsimp [r₀];omega
  have a₃:B6407ParityT3.charge p.d2 p.dg p.d1 r₀ ≤
    B6407ParityT3.charge p.d2 p.dg p.d1 r:=by
   have h:=B6407ParityT3.charge_grows p.d2 p.dg p.d1 r₀ r (r-r₀)
    rle rfl (by dsimp [r₀];omega)
   omega
  have a₄:2*40-1-r₀-(p.d1-p.dg)≤2*k-1-r-(p.d1-p.dg):=by dsimp [r₀];omega
  have a₅:2*40-2-r₀-(p.d2-p.dg)≤2*k-2-r-(p.d2-p.dg):=by dsimp [r₀];omega
  have al:rfOrder p 40 r₀≤rfOrder p k r:=by
   simp only [rfOrder,if_pos (show p.ds+3≤40 by omega),
    if_pos (show p.ds+3≤k by omega)]
   exact Nat.sub_le_sub_right (Nat.add_le_add
    (Nat.mul_le_mul_left (2*p.dg) (by omega))
    (Nat.mul_le_mul_left p.ds rle)) _
  have fit_mono {a b:ℕ} (h:a≤ b):fit hit a≤ fit hit b:=by cases hit<;>simp [fit,h]
  have growth:rhs p 40 r₀ hit≤ rhs p k r hit:=by
   unfold rhs
   gcongr
   ·exact fit_mono rle
   ·exact fit_mono a₁
   ·exact fit_mono a₂
  have h:=bounded 40 r₀ le_rfl (by exact hr₀)
  unfold point at h ⊢
  rw [fee_constant p.d p.knee k hknee (by omega),←fee_constant p.d p.knee 40 hknee le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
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
 max (dg:ℚ) (c - ((max (2+(d2 - dg)) (1+(d1 - dg)):ℕ):ℚ)+2/(wY:ℚ))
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
 have cl:c=(1-t)*p.lo+t*p.hi:=by dsimp [t];field_simp [den.ne'];ring
 let sh:ℚ:=((max (2+(p.d2 - p.dg)) (1+(p.d1 - p.dg)):ℕ):ℚ)
 let ceiling:=(1-t)*top p.d2 p.dg p.d1 p.lo+t*top p.d2 p.dg p.d1 p.hi
 have mb:(p.dg:ℚ)≤ ceiling:=by
  have l:=mul_le_mul_of_nonneg_left (le_max_left ((p.dg:ℚ):ℚ) (p.lo-sh+2/wY)) (sub_nonneg.mpr t₁)
  have r:=mul_le_mul_of_nonneg_left (le_max_left ((p.dg:ℚ):ℚ) (p.hi-sh+2/wY)) t₀
  change (1-t)*(p.dg:ℚ)≤(1-t)*top p.d2 p.dg p.d1 p.lo at l
  change t*(p.dg:ℚ)≤ t*top p.d2 p.dg p.d1 p.hi at r
  dsimp only [ceiling]
  nlinarith only [l,r]
 have mc:g≤ ceiling:=by
  refine gu.trans (max_le mb ?_)
  have l:=mul_le_mul_of_nonneg_left (le_max_right ((p.dg:ℚ):ℚ) (p.lo-sh+2/wY)) (sub_nonneg.mpr t₁)
  have r:=mul_le_mul_of_nonneg_left (le_max_right ((p.dg:ℚ):ℚ) (p.hi-sh+2/wY)) t₀
  change _≤(1-t)*top p.d2 p.dg p.d1 p.lo at l
  change _≤ t*top p.d2 p.dg p.d1 p.hi at r
  rw [cl]
  dsimp only [ceiling,sh] at l r ⊢
  nlinarith only [l,r]
 have sec:(1-t)*quotient p p.lo+t*quotient p p.hi≤ quotient p c:=
  B6402ProfileSecant.vquotLbQ_ge_secant p.W 2 40 8 (by decide) low high span
 have bot:objective p c (p.dg:ℚ)< quotient p c:=by
  have ax:=affine p p.lo p.hi (p.dg:ℚ) (p.dg:ℚ) t
  rw [←cl,show (1-t)*((p.dg:ℚ):ℚ)+t*(p.dg:ℚ)=(p.dg:ℚ) by ring] at ax
  rw [ax]
  exact (between t₀ t₁ ok.1 ok.2.2.1).trans_le sec
 have cap:objective p c ceiling< quotient p c:=by
  have ax:=affine p p.lo p.hi (top p.d2 p.dg p.d1 p.lo) (top p.d2 p.dg p.d1 p.hi) t
  rw [←cl] at ax
  change objective p c ceiling=_ at ax
  rw [ax]
  exact (between t₀ t₁ ok.2.1 ok.2.2.2).trans_le sec
 by_cases z:(p.dg:ℚ)=ceiling
 ·have eq:g=(p.dg:ℚ):=le_antisymm (mc.trans z.symm.le) gl
  rwa [eq]
 ·have pos:0< ceiling-(p.dg:ℚ):=sub_pos.mpr (lt_of_le_of_ne mb z)
  let u:=(g-(p.dg:ℚ))/(ceiling-(p.dg:ℚ))
  have u₀:0≤ u:=div_nonneg (sub_nonneg.mpr gl) pos.le
  have u₁:u≤1:=(div_le_one pos).mpr (sub_le_sub_right mc _)
  have ge:g=(1-u)*(p.dg:ℚ)+u*ceiling:=by dsimp [u];field_simp [pos.ne'];ring
  have ax:=affine p c c (p.dg:ℚ) ceiling u
  rw [show (1-u)*c+u*c=c by ring,←ge] at ax
  rw [ax,←show (1-u)*quotient p c+u*quotient p c=quotient p c by ring]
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
 rw [show S=Finset.univ.filter (·∈S) by ext i;simp,Finset.sum_filter]
 simp [fit]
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
 simp only [Finset.sum_add_distrib,←Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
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
  dsimp only [u,v,rhs]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,sum_fit_eq,rfOrder_eq p shape]
 have eq:=congrArg (fun n:ℕ=> (n:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ))-(S.card:ℚ)*v.ua≤ rawLinear p c g:=by
  rw [eq]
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
  dsimp only [v] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
 have sp:(0:ℚ)< p.scale:=by exact_mod_cast scale
 have nn:(0:ℚ)< N:=by decide
 have un:(∑ i,(rankFee p.d p.knee (k i):ℚ))/((N:ℚ)*1600) ≤
   (p.offset:ℚ)/(1600*p.scale)+rawLinear p c g/((N:ℚ)*p.scale):=by
  have raw:(p.scale:ℚ)*(∑ i,(rankFee p.d p.knee (k i):ℚ))≤(N:ℚ)*p.offset+1600*rawLinear p c g:=by
   linarith only [pq,lin]
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ sp).mpr (by linarith only [raw]:
   (∑ i,(rankFee p.d p.knee (k i):ℚ))*p.scale≤(N:ℚ)*p.offset+1600*rawLinear p c g)
  exact clean.trans (by field_simp [sp.ne',nn.ne'];ring_nf;exact le_rfl)
 have h:=trapezoid p ok span c g low high gl gu
 unfold objective at h
 linarith only [h,un]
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
 varsKerDExact wY p.W 8*(p.W/(wY-1))+N*rankKerD (40+(p.knee-1)*p.d) 8*(392+8+2*(40+(p.knee-1)*p.d))
def degree (p:Plan):ℕ:=(2*p.W+8*(p.WFhi-2*(wY-1)))/wY
def height (p:Plan):ℕ:=2*p.T+8*392
structure Valid (p:Plan):Prop where
 span:p.lo< p.hi
 dcap:p.d≤40
 knee:2≤p.knee∧p.knee≤40
 shape:Shape p.d2 p.dg p.d1 p.ds p.mode
 scale:0< p.scale
 positive:0< p.delta
 upper:p.hi*wY≤ p.WFhi
 space:p.WFhi≤ p.W
 globalCap:p.W/(wY-1)+392≤ p.T
 localCap:8+2*(40+(p.knee-1)*p.d)+392≤ p.T
 cost:(loss p:ℚ)≤ p.delta*N*1600*p.T
 load:p.W+p.d*(p.WFhi-(wY-1))<(2*40+(2*p.knee-3)*p.d)*A
 points:checkPoints p=true
 corners:Corners p
private theorem global_cost (W s:ℕ):
  gMoment wY W s≤ varsKerDExact wY W s*(W/(wY-1)):=by
 unfold gMoment
 rw [←global_moment _ _ _ (by decide)]
 calc
  (∑ e:KerDIdx wY W s,grade e.1) ≤ ∑ _e:KerDIdx wY W s,W/(wY-1):=
  Finset.sum_le_sum fun e _=> global_grade_le _ _ _ (by decide) e
 _=_:=by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_kerDIdx _ _ _ (by decide),Nat.cast_id]
private theorem local_cost (m s:ℕ):localMoment m s≤ rankKerD m s*(s+2*m):=by
 rw [←local_moment]
 calc
  (∑ e:LocalBasisIdx m s,localWeight e.1) ≤ ∑ _e:LocalBasisIdx m s,(s+2*m):=
  Finset.sum_le_sum fun e _=> local_grade_le _ _ e
 _=_:=by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_localBasisIdx,Nat.cast_id]
private theorem rank_aux (μ k:ℕ):rankKerD (μ-k) 6≤ rankKerD μ 8:=
 (rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))
private theorem fee (d knee k T H:ℕ) (hd:d≤40) (ht:H≤ T) (hh:H≤392):
  localSize (mult 40 d knee k) 8 1 T-localSize (mult 40 d knee k-k) 6 1 (T-H) ≤
   (rankFee d knee k:ℤ)*(T+1)+(rankKerD (40+(knee-1)*d) 8:ℤ)*((392+8+2*(40+(knee-1)*d):ℕ):ℤ):=by
 let μ:=mult 40 d knee k
 let a:=rankKerD (μ-k) 6
 have μmax:μ≤40+(knee-1)*d:=mult_le 40 d knee k hd
 have A:a≤ rankKerD (40+(knee-1)*d) 8:=
  (rank_aux μ k).trans (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H≤ rankKerD (40+(knee-1)*d) 8*(392+8+2*(40+(knee-1)*d)):=by
  have h₁:6+2*(μ-k)+H≤392+8+2*(40+(knee-1)*d):=by omega
  have h₂:=Nat.mul_le_mul A h₁
  rw [Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have e:(rankFee d knee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw [rankFee_eq]
  exact Nat.cast_sub (rank_aux μ k)
 have LC:(localMoment (μ-k) 6:ℤ)+a*H≤
   (rankKerD (40+(knee-1)*d) 8:ℤ)*((392+8+2*(40+(knee-1)*d):ℕ):ℤ):=by exact_mod_cast LL
 have nn:(0:ℤ)≤ localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
 unfold localSize
 rw [e,Nat.cast_sub ht]
 dsimp only [a] at LC ⊢
 simp only [Nat.cast_one,one_mul]
 nlinarith only [LC,nn]
theorem graded {E:Type*} [Fintype E] (n:Fintype.card E=N) (p:Plan) (ok:Valid p)
  (WF H:ℕ) (ht:H≤ p.T) (hh:H≤392) (k:E→ℕ)
  (surplus:p.delta+(∑ i,(rankFee p.d p.knee (k i):ℚ))/((N:ℚ)*1600) <
   ((varsKerDExact wY p.W 8:ℚ)-varsKerDExact wY (p.W-WF) 6)/((N:ℚ)*1600)):
  (∑ i,(localSize (mult 40 p.d p.knee (k i)) 8 1 p.T -
   localSize (mult 40 p.d p.knee (k i)-k i) 6 1 (p.T-H))) <
   sourceSize wY p.W 8 1 p.T - sourceSize wY (p.W-WF) 6 1 (p.T-H):=by
 have npos:(0:ℚ)<(N:ℚ)*1600:=by norm_num [N]
 have paid:=mul_lt_mul_of_pos_right surplus npos
 rw [add_mul,div_mul_cancel₀ _ npos.ne',div_mul_cancel₀ _ npos.ne'] at paid
 have strict:=mul_lt_mul_of_pos_right paid (by positivity:(0:ℚ)< p.T+1)
 have slack:=mul_le_mul_of_nonneg_left
  (show (p.T:ℚ)≤ p.T+1 by linarith) (mul_nonneg ok.positive.le npos.le)
 have lc:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset E))=>
  fee p.d p.knee (k i) p.T H ok.dcap ht hh)
 simp only [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at lc
 have localQ:(∑ i,((localSize (mult 40 p.d p.knee (k i)) 8 1 p.T -
   localSize (mult 40 p.d p.knee (k i)-k i) 6 1 (p.T-H)):ℤ):ℚ) ≤
   (∑ i,(rankFee p.d p.knee (k i):ℚ))*(p.T+1)+(N:ℚ)*(rankKerD (40+(p.knee-1)*p.d) 8:ℚ)*((392+8+2*(40+(p.knee-1)*p.d):ℕ):ℚ):=by
  have hq:=(Int.cast_le (R:=ℚ)).mpr lc
  push_cast at hq ⊢
  nlinarith only [hq]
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
 rw [sc]
 push_cast at localQ ⊢
 nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]
theorem from_plan {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (p:Plan) (ok:Valid p) (r:I→ℕ) (S:Finset I) (g:ℚ)
  (lo:p.lo≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤ p.hi) (gl:(p.dg:ℚ)≤ g) (gu:g≤ top p.d2 p.dg p.d1 ((f.WF:ℚ)/wY))
  (geom:Profile p.d2 p.dg p.d1 p.ds p.mode f.k r S ((f.WF:ℚ)/wY) g):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤ degree p ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤ height p) ∧
   ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree≤ wY→A≤ Az.card →
    (∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0→triEval R z P=0:=by
 have n:Fintype.card I=N:=by rw [BinaryIRSProfile.card_index];rfl
 have pos:(0:ℚ)< wY:=by decide
 have wf:f.WF≤ p.WFhi:=by
  exact_mod_cast ((div_le_iff₀ pos).mp hi).trans ok.upper
 have ww:=wf.trans ok.space
 have span:=spatial n p ok.knee ok.shape ok.points ok.corners ok.span ok.scale f.k r S _ g lo hi gl gu geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact p.W 2 40 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤ f.WF by rw [div_mul_cancel₀ _ pos.ne'])
 have hs:p.delta+(∑ i,(rankFee p.d p.knee (f.k i):ℚ))/((N:ℚ)*1600) <
   ((varsKerDExact wY p.W 8:ℚ)-varsKerDExact wY (p.W-f.WF) 6)/((N:ℚ)*1600):=by
  change _≤((varsKerDExact wY p.W 8:ℚ)-varsKerDExact wY (p.W-f.WF) 6)/((N:ℚ)*40*40) at hQ
  rw [show (N:ℚ)*40*40=(N:ℚ)*1600 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤ p.T:=seed.trans ((Nat.le_add_left _ _).trans ok.globalCap)
 have cg:p.W/(wY-1)≤ p.T-mixed 1 f.F+1:=
  (Nat.le_sub_of_add_le ((Nat.add_le_add_left seed _).trans ok.globalCap)).trans (Nat.le_succ _)
 have cl:8+2*(40+(p.knee-1)*p.d)≤ p.T-mixed 1 f.F+1:=
  (Nat.le_sub_of_add_le ((Nat.add_le_add_left seed _).trans ok.localCap)).trans (Nat.le_succ _)
 exact B6410WeightedQuadratic.resultant_bound f 40 8 p.d p.knee p.W p.T p.WFhi ok.dcap (by decide)
  wf ok.space seed ht cg cl (graded n p ok f.WF _ ht seed f.k hs) ok.load
def Priced (p:Plan):Prop:=
 max (height p:ℚ) (B6410ArkLib.arklibBoundPowQ 1 (degree p) (height p))≤1000000000000000000 ∧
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
  {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (r:I→ℕ) (fits:Finset I) (g:ℚ)
  (lo:l≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤ u)
  (gl:(dg:ℚ)≤ g) (gu:g≤ top d2 dg d1 ((f.WF:ℚ)/wY))
  (geom:Profile d2 dg d1 ds mode f.k r fits ((f.WF:ℚ)/wY) g)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
 obtain ⟨p,ok,price,rfl,rfl,rfl,rfl,rfl,low,high⟩:=cover _ lo hi
 obtain ⟨R,ne,rb,cap,zero⟩:=from_plan f seed p ok r fits g low high gl gu geom
 apply le_trans _ price.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
def plan0_0:Plan:=⟨(8388598/1048575),(136105007/16777200),2,5,6,6,7,8,0,124070635,8506563,171829841,10000000000,45098571428800,(5642359729209/144141317885132800),⟨908482143,153125000,295982143,0,771093750,1791940529,0,17857143⟩⟩
theorem plan0_0_valid:Valid plan0_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan0_0_cover:Covers 6 6 7 8 0 (8388598/1048575) (136105007/16777200):=
  cover_leaf plan0_0 plan0_0_valid (by unfold Priced;decide +kernel)
def plan0_1:Plan:=⟨(136105007/16777200),(22998741/2796200),2,5,6,6,7,8,0,123834705,8624528,171829841,10000000000,45098571424000,(5638949361059/144141317885132800),⟨142857143,0,142857143,0,913950893,913950893,0,17857143⟩⟩
theorem plan0_1_valid:Valid plan0_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan0_1_cover:Covers 6 6 7 8 0 (136105007/16777200) (22998741/2796200):=
  cover_leaf plan0_1 plan0_1_valid (by unfold Priced;decide +kernel)
def plan0_2:Plan:=⟨(22998741/2796200),(27975977/3355440),2,9,6,6,7,8,0,147256071,8742493,147913820,10000000000,61612857254400,(1646607553171/24815821075251200),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem plan0_2_valid:Valid plan0_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan0_2_cover:Covers 6 6 7 8 0 (22998741/2796200) (27975977/3355440):=
  cover_leaf plan0_2 plan0_2_valid (by unfold Priced;decide +kernel)
def plan0_3:Plan:=⟨(27975977/3355440),(35441831/4194300),2,9,6,6,7,8,0,147020141,8860458,147467620,10000000000,61612857254400,(822821948543/12370480568729600),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem plan0_3_valid:Valid plan0_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan0_3_cover:Covers 6 6 7 8 0 (27975977/3355440) (35441831/4194300):=
  cover_leaf plan0_3 plan0_3_valid (by unfold Priced;decide +kernel)
def plan0_4:Plan:=⟨(35441831/4194300),(47884921/5592400),2,9,6,6,7,8,0,146784211,8978423,147467620,10000000000,61612857369600,(32851934213561/494819222749184000),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_4_valid:Valid plan0_4:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan0_4_cover:Covers 6 6 7 8 0 (35441831/4194300) (47884921/5592400):=
  cover_leaf plan0_4 plan0_4_valid (by unfold Priced;decide +kernel)
def plan0_5:Plan:=⟨(47884921/5592400),(72771101/8388600),2,9,6,6,7,8,0,146548281,9096388,147467620,10000000000,61612857369600,(32832946331231/494819222749184000),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_5_valid:Valid plan0_5:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan0_5_cover:Covers 6 6 7 8 0 (47884921/5592400) (72771101/8388600):=
  cover_leaf plan0_5 plan0_5_valid (by unfold Priced;decide +kernel)
def plan0_6:Plan:=⟨(72771101/8388600),(147429641/16777200),2,9,6,6,7,8,0,146312351,9214353,147024104,10000000000,61612857369600,(32813958448901/493331030002892800),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_6_valid:Valid plan0_6:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan0_6_cover:Covers 6 6 7 8 0 (72771101/8388600) (147429641/16777200):=
  cover_leaf plan0_6 plan0_6_valid (by unfold Priced;decide +kernel)
def plan0_7:Plan:=⟨(147429641/16777200),(89/10),2,9,6,6,7,8,0,146076421,9332318,147024104,10000000000,61612857369600,(32794970566571/493331030002892800),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_7_valid:Valid plan0_7:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan0_7_cover:Covers 6 6 7 8 0 (147429641/16777200) (89/10):=
  cover_leaf plan0_7 plan0_7_valid (by unfold Priced;decide +kernel)
theorem cover0:Covers 6 6 7 8 0 (8388598/1048575) (89/10):=(join (join (join plan0_0_cover plan0_1_cover) (join plan0_2_cover plan0_3_cover)) (join (join plan0_4_cover plan0_5_cover) (join plan0_6_cover plan0_7_cover)))
def plan1_0:Plan:=⟨(11534323/1048575),(31107721/2796200),2,5,8,4,10,11,0,117752969,11665396,164875450,10000000000,46480333358400,(55138114219/1383075518873600),⟨426250000,0,71041667,0,2427291667,2427291667,0,6458333⟩⟩
theorem plan1_0_valid:Valid plan1_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan1_0_cover:Covers 8 4 10 11 0 (11534323/1048575) (31107721/2796200):=
  cover_leaf plan1_0 plan1_0_valid (by unfold Priced;decide +kernel)
def plan1_1a:Plan:=⟨(31107721/2796200),(37538981/3355440),2,9,8,4,10,11,0,141279193,11730932,143149342,10000000000,63693666664000,(1611155121733/24016474309918720),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_1a_valid:Valid plan1_1a:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan1_1a_cover:Covers 8 4 10 11 0 (31107721/2796200) (37538981/3355440):=
  cover_leaf plan1_1a plan1_1a_valid (by unfold Priced;decide +kernel)
def plan1_1b:Plan:=⟨(37538981/3355440),(47185871/4194300),2,9,8,4,10,11,0,141148121,11796468,142731383,10000000000,63693666664000,(8053325479769/119731762128486400),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_1b_valid:Valid plan1_1b:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan1_1b_cover:Covers 8 4 10 11 0 (37538981/3355440) (47185871/4194300):=
  cover_leaf plan1_1b plan1_1b_valid (by unfold Priced;decide +kernel)
def plan1_2:Plan:=⟨(47185871/4194300),(63264021/5592400),2,9,8,4,10,11,0,141017049,11862004,142731383,10000000000,63693666664000,(8050875350873/119731762128486400),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_2_valid:Valid plan1_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan1_2_cover:Covers 8 4 10 11 0 (47185871/4194300) (63264021/5592400):=
  cover_leaf plan1_2 plan1_2_valid (by unfold Priced;decide +kernel)
def plan1_3:Plan:=⟨(63264021/5592400),(95420321/8388600),2,9,8,4,10,11,0,140885975,11927541,142731383,10000000000,63693666664000,(8048425184591/119731762128486400),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_3_valid:Valid plan1_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan1_3_cover:Covers 8 4 10 11 0 (63264021/5592400) (95420321/8388600):=
  cover_leaf plan1_3 plan1_3_valid (by unfold Priced;decide +kernel)
def plan1_4:Plan:=⟨(95420321/8388600),(191889221/16777200),2,9,8,4,10,11,0,140754903,11993077,142731383,10000000000,63693666664000,(1609195011139/23946352425697280),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_4_valid:Valid plan1_4:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan1_4_cover:Covers 8 4 10 11 0 (95420321/8388600) (191889221/16777200):=
  cover_leaf plan1_4 plan1_4_valid (by unfold Priced;decide +kernel)
def plan1_5a:Plan:=⟨(191889221/16777200),(384827021/33554400),2,9,8,4,10,11,0,140689367,12025845,142315858,10000000000,63693666664000,(8044749991247/119383194494566400),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_5a_valid:Valid plan1_5a:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan1_5a_cover:Covers 8 4 10 11 0 (191889221/16777200) (384827021/33554400):=
  cover_leaf plan1_5a plan1_5a_valid (by unfold Priced;decide +kernel)
def plan1_5b:Plan:=⟨(384827021/33554400),(23/2),2,9,8,4,10,11,0,140623831,12058613,142315858,10000000000,63693666664000,(8043524926799/119383194494566400),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_5b_valid:Valid plan1_5b:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan1_5b_cover:Covers 8 4 10 11 0 (384827021/33554400) (23/2):=
  cover_leaf plan1_5b plan1_5b_valid (by unfold Priced;decide +kernel)
theorem cover1:Covers 8 4 10 11 0 (11534323/1048575) (23/2):=(join (join plan1_0_cover (join (join plan1_1a_cover plan1_1b_cover) plan1_2_cover)) (join plan1_3_cover (join plan1_4_cover (join plan1_5a_cover plan1_5b_cover))))
def plan2_0:Plan:=⟨(10485748/1048575),(458227191/44739200),2,5,8,8,9,10,1,119604361,10739700,166560735,10000000000,46091111193600,(3701143174537/93147514273792000),⟨1461805556,174652778,413888889,0,1178125000,1609660396,0,5381944⟩⟩
theorem plan2_0_valid:Valid plan2_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan2_0_cover:Covers 8 8 9 10 1 (10485748/1048575) (458227191/44739200):=
  cover_leaf plan2_0 plan2_0_valid (by unfold Priced;decide +kernel)
def plan2_1:Plan:=⟨(458227191/44739200),(111274759/10737408),2,9,8,8,9,10,1,143007705,10866676,144418036,10000000000,62802222216000,(4054049627191/60573314606694400),⟨1767361111,202430556,552777778,0,755034722,527951389,0,12326389⟩⟩
theorem plan2_1_valid:Valid plan2_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan2_1_cover:Covers 8 8 9 10 1 (458227191/44739200) (111274759/10737408):=
  cover_leaf plan2_1 plan2_1_valid (by unfold Priced;decide +kernel)
def plan2_2:Plan:=⟨(111274759/10737408),(22696571/2164800),2,9,8,8,9,10,1,142753753,10993652,143992647,10000000000,61784285875200,(270106929497/4026326235217920),⟨321428571,0,321428571,0,450446429,396875000,0,26785714⟩⟩
theorem plan2_2_valid:Valid plan2_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan2_2_cover:Covers 8 8 9 10 1 (111274759/10737408) (22696571/2164800):=
  cover_leaf plan2_2 plan2_2_valid (by unfold Priced;decide +kernel)
def plan2_3:Plan:=⟨(22696571/2164800),(23145371/2182400),2,11,8,8,9,10,1,154328449,11120628,134856462,10000000000,71456111584000,(512676877855/6033375978586112),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_3_valid:Valid plan2_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan2_3_cover:Covers 8 8 9 10 1 (22696571/2164800) (23145371/2182400):=
  cover_leaf plan2_3 plan2_3_valid (by unfold Priced;decide +kernel)
def plan2_4990:Plan:=⟨(23145371/2182400),(1145253419/107374080),2,9,8,8,9,10,1,142372825,11184116,143992647,10000000000,61784286038400,(359382992119/5368434980290560),⟨0,0,0,0,129017857,396875000,0,26785714⟩⟩
theorem plan2_4990_valid:Valid plan2_4990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan2_4990_cover:Covers 8 8 9 10 1 (23145371/2182400) (1145253419/107374080):=
  cover_leaf plan2_4990 plan2_4990_valid (by unfold Priced;decide +kernel)
def plan2_4991:Plan:=⟨(1145253419/107374080),(1439693231/134217600),2,9,8,8,9,10,1,142245849,11247604,143569756,10000000000,61784286038400,(3233483562159/48174016149585920),⟨0,0,0,0,129017857,396875000,0,26785714⟩⟩
theorem plan2_4991_valid:Valid plan2_4991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan2_4991_cover:Covers 8 8 9 10 1 (1145253419/107374080) (1439693231/134217600):=
  cover_leaf plan2_4991 plan2_4991_valid (by unfold Priced;decide +kernel)
theorem plan2_4_cover:Covers 8 8 9 10 1 (23145371/2182400) (1439693231/134217600):=
 join plan2_4990_cover plan2_4991_cover
def plan2_5:Plan:=⟨(1439693231/134217600),(264717481/24403200),2,11,8,8,9,10,1,153820545,11374580,134485463,10000000000,71456111584000,(19179657557419/225629166161100800),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_5_valid:Valid plan2_5:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan2_5_cover:Covers 8 8 9 10 1 (1439693231/134217600) (264717481/24403200):=
  cover_leaf plan2_5 plan2_5_valid (by unfold Priced;decide +kernel)
def plan2_6:Plan:=⟨(264717481/24403200),(24536651/2236960),2,11,8,8,9,10,1,153566593,11501556,134485463,10000000000,71456111584000,(3833673522671/45125833232220160),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_6_valid:Valid plan2_6:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan2_6_cover:Covers 8 8 9 10 1 (264717481/24403200) (24536651/2236960):=
  cover_leaf plan2_6 plan2_6_valid (by unfold Priced;decide +kernel)
def plan2_7:Plan:=⟨(24536651/2236960),(2976903949/268435200),2,11,8,8,9,10,1,153312641,11628532,134116500,10000000000,71456111584000,(361454295647/4245474508800000),⟨0,0,0,0,0,251972854,0,25197285⟩⟩
theorem plan2_7_valid:Valid plan2_7:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan2_7_cover:Covers 8 8 9 10 1 (24536651/2236960) (2976903949/268435200):=
  cover_leaf plan2_7 plan2_7_valid (by unfold Priced;decide +kernel)
def plan2_8:Plan:=⟨(2976903949/268435200),(1504704889/134217600),2,11,8,8,9,10,1,153058691,11755507,134116500,10000000000,71456111584000,(3824619016307/45002029793280000),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_8_valid:Valid plan2_8:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan2_8_cover:Covers 8 8 9 10 1 (2976903949/268435200) (1504704889/134217600):=
  cover_leaf plan2_8 plan2_8_valid (by unfold Priced;decide +kernel)
def plan2_9:Plan:=⟨(1504704889/134217600),(768605359/67108800),0,5,8,8,9,10,1,118286479,12009459,162680748,10000000000,41006666662400,(40794562271/1421526066790400),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem plan2_9_valid:Valid plan2_9:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan2_9_cover:Covers 8 8 9 10 1 (1504704889/134217600) (768605359/67108800):=
  cover_leaf plan2_9 plan2_9_valid (by unfold Priced;decide +kernel)
def plan2_10:Plan:=⟨(768605359/67108800),(200277797/16777200),0,5,8,8,9,10,1,118286479,12517363,160543706,10000000000,41006666662400,(122383686813/4208556926566400),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem plan2_10_valid:Valid plan2_10:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan2_10_cover:Covers 8 8 9 10 1 (768605359/67108800) (200277797/16777200):=
  cover_leaf plan2_10 plan2_10_valid (by unfold Priced;decide +kernel)
def plan2_11:Plan:=⟨(200277797/16777200),(38797271/2796200),0,5,8,8,9,10,1,118286479,14548977,153006369,10000000000,41006666662400,(40794562271/1336990053171200),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem plan2_11_valid:Valid plan2_11:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan2_11_cover:Covers 8 8 9 10 1 (200277797/16777200) (38797271/2796200):=
  cover_leaf plan2_11 plan2_11_valid (by unfold Priced;decide +kernel)
def plan2_12:Plan:=⟨(38797271/2796200),(74448821/4194300),0,5,8,8,9,10,1,118286479,18612206,139473570,10000000000,41006666662400,(40794562271/1218738651136000),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem plan2_12_valid:Valid plan2_12:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan2_12_cover:Covers 8 8 9 10 1 (38797271/2796200) (74448821/4194300):=
  cover_leaf plan2_12 plan2_12_valid (by unfold Priced;decide +kernel)
theorem cover2:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):=(join (join (join plan2_0_cover (join plan2_1_cover plan2_2_cover)) (join plan2_3_cover (join plan2_4_cover plan2_5_cover))) (join (join plan2_6_cover (join plan2_7_cover plan2_8_cover)) (join (join plan2_9_cover plan2_10_cover) (join plan2_11_cover plan2_12_cover))))
def plan3_0:Plan:=⟨(9437173/1048575),(25515321/2796200),2,5,6,6,8,9,0,121947269,9568246,169447430,10000000000,45189999995200,(279887095399/7107140334387200),⟨0,0,0,0,830113636,1883493230,150000000,16666667⟩⟩
theorem plan3_0_valid:Valid plan3_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan3_0_cover:Covers 6 6 8 9 0 (9437173/1048575) (25515321/2796200):=
  cover_leaf plan3_0 plan3_0_valid (by unfold Priced;decide +kernel)
def plan3_1:Plan:=⟨(25515321/2796200),(38797271/4194300),2,5,6,6,8,9,0,121685125,9699318,168862114,10000000000,45189999995200,(1398520365059/35412952009932800),⟨0,0,0,0,830113636,830113636,150000000,16666667⟩⟩
theorem plan3_1_valid:Valid plan3_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan3_1_cover:Covers 6 6 8 9 0 (25515321/2796200) (38797271/4194300):=
  cover_leaf plan3_1 plan3_1_valid (by unfold Priced;decide +kernel)
def plan3_2:Plan:=⟨(38797271/4194300),(78643121/8388600),2,9,6,6,8,9,0,145080275,9830391,146145027,10000000000,61750000016000,(1089149206741/16346044568698880),⟨0,0,0,0,235535714,235535714,225000000,25000000⟩⟩
theorem plan3_2_valid:Valid plan3_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan3_2_cover:Covers 6 6 8 9 0 (38797271/4194300) (78643121/8388600):=
  cover_leaf plan3_2 plan3_2_valid (by unfold Priced;decide +kernel)
def plan3_3:Plan:=⟨(78643121/8388600),(19/2),2,9,6,6,8,9,0,144818131,9961463,145709418,10000000000,61750000016000,(1088455835861/16297322526801920),⟨0,0,0,0,235535714,235535714,225000000,25000000⟩⟩
theorem plan3_3_valid:Valid plan3_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan3_3_cover:Covers 6 6 8 9 0 (78643121/8388600) (19/2):=
  cover_leaf plan3_3 plan3_3_valid (by unfold Priced;decide +kernel)
theorem cover3:Covers 6 6 8 9 0 (9437173/1048575) (19/2):=(join (join plan3_0_cover plan3_1_cover) (join plan3_2_cover plan3_3_cover))
def plan4_0:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,4,8,10,0,119850119,10616821,167130179,10000000000,46337142854400,(11110055405049/280397911320166400),⟨1417857143,153125000,222321429,0,1178125000,0,1247321429,6919643⟩⟩
theorem plan4_0_valid:Valid plan4_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan4_0_cover:Covers 8 4 8 10 0 (10485748/1048575) (28311521/2796200):=
  cover_leaf plan4_0 plan4_0_valid (by unfold Priced;decide +kernel)
def plan4_1990:Plan:=⟨(28311521/2796200),(34183541/3355440),2,5,8,4,8,10,0,119719047,10682357,167130179,10000000000,46337142854400,(11106521572857/280397911320166400),⟨1417857143,153125000,222321429,0,1247321429,0,1247321429,6919643⟩⟩
theorem plan4_1990_valid:Valid plan4_1990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan4_1990_cover:Covers 8 4 8 10 0 (28311521/2796200) (34183541/3355440):=
  cover_leaf plan4_1990 plan4_1990_valid (by unfold Priced;decide +kernel)
def plan4_1991:Plan:=⟨(34183541/3355440),(42991571/4194300),2,5,8,4,8,10,0,119587975,10747893,166560735,10000000000,46337142854400,(740199182711/18629502854758400),⟨1417857143,153125000,222321429,0,1247321429,0,1247321429,6919643⟩⟩
theorem plan4_1991_valid:Valid plan4_1991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan4_1991_cover:Covers 8 4 8 10 0 (34183541/3355440) (42991571/4194300):=
  cover_leaf plan4_1991 plan4_1991_valid (by unfold Priced;decide +kernel)
theorem plan4_1_cover:Covers 8 4 8 10 0 (28311521/2796200) (42991571/4194300):=
 join plan4_1990_cover plan4_1991_cover
def plan4_2:Plan:=⟨(42991571/4194300),(57671621/5592400),2,9,8,4,8,10,0,143114199,10813429,144418036,10000000000,63365714508800,(2027537608829/30286657303347200),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_2_valid:Valid plan4_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan4_2_cover:Covers 8 4 8 10 0 (42991571/4194300) (57671621/5592400):=
  cover_leaf plan4_2 plan4_2_valid (by unfold Priced;decide +kernel)
def plan4_3:Plan:=⟨(57671621/5592400),(87031721/8388600),2,9,8,4,8,10,0,142983125,10878966,144418036,10000000000,63365714508800,(4053812909501/60573314606694400),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_3_valid:Valid plan4_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan4_3_cover:Covers 8 4 8 10 0 (57671621/5592400) (87031721/8388600):=
  cover_leaf plan4_3 plan4_3_valid (by unfold Priced;decide +kernel)
def plan4_4:Plan:=⟨(87031721/8388600),(175112021/16777200),2,9,8,4,8,10,0,142852053,10944502,144418036,10000000000,63365714508800,(810510124121/12114662921338880),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_4_valid:Valid plan4_4:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan4_4_cover:Covers 8 4 8 10 0 (87031721/8388600) (175112021/16777200):=
  cover_leaf plan4_4 plan4_4_valid (by unfold Priced;decide +kernel)
def plan4_5990:Plan:=⟨(175112021/16777200),(351272621/33554400),2,9,8,4,8,10,0,142786517,10977270,143992647,10000000000,63365714508800,(4051919476157/60394893528268800),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_5990_valid:Valid plan4_5990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan4_5990_cover:Covers 8 4 8 10 0 (175112021/16777200) (351272621/33554400):=
  cover_leaf plan4_5990 plan4_5990_valid (by unfold Priced;decide +kernel)
def plan4_5991:Plan:=⟨(351272621/33554400),(21/2),2,9,8,4,8,10,0,142720981,11010038,143992647,10000000000,63365714508800,(1350429443903/20131631176089600),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_5991_valid:Valid plan4_5991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan4_5991_cover:Covers 8 4 8 10 0 (351272621/33554400) (21/2):=
  cover_leaf plan4_5991 plan4_5991_valid (by unfold Priced;decide +kernel)
theorem plan4_5_cover:Covers 8 4 8 10 0 (175112021/16777200) (21/2):=
 join plan4_5990_cover plan4_5991_cover
theorem cover4:Covers 8 4 8 10 0 (10485748/1048575) (21/2):=(join (join plan4_0_cover (join plan4_1_cover plan4_2_cover)) (join plan4_3_cover (join plan4_4_cover plan4_5_cover)))
def plan5_0:Plan:=⟨(10485748/1048575),(28451331/2796200),2,5,8,4,9,10,0,119745261,10669250,167130179,10000000000,46337142854400,(11107228328511/280397911320166400),⟨1417857143,153125000,222321429,0,1178125000,1820016658,0,6919643⟩⟩
theorem plan5_0_valid:Valid plan5_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan5_0_cover:Covers 8 4 9 10 0 (10485748/1048575) (28451331/2796200):=
  cover_leaf plan5_0 plan5_0_valid (by unfold Priced;decide +kernel)
def plan5_1:Plan:=⟨(28451331/2796200),(34435199/3355440),2,9,8,4,9,10,0,143219057,10761000,144418036,10000000000,63365714355200,(4056085052627/60573314606694400),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem plan5_1_valid:Valid plan5_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan5_1_cover:Covers 8 4 9 10 0 (28451331/2796200) (34435199/3355440):=
  cover_leaf plan5_1 plan5_1_valid (by unfold Priced;decide +kernel)
def plan5_2:Plan:=⟨(34435199/3355440),(43411001/4194300),2,9,8,4,9,10,0,143035555,10852751,144418036,10000000000,63365714355200,(506789729577/7571664325836800),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem plan5_2_valid:Valid plan5_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan5_2_cover:Covers 8 4 9 10 0 (34435199/3355440) (43411001/4194300):=
  cover_leaf plan5_2 plan5_2_valid (by unfold Priced;decide +kernel)
def plan5_3:Plan:=⟨(43411001/4194300),(58370671/5592400),2,12,8,4,9,10,0,160595027,10944501,131236112,10000000000,77817142854400,(5223602815539/55044414950604800),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_3_valid:Valid plan5_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan5_3_cover:Covers 8 4 9 10 0 (43411001/4194300) (58370671/5592400):=
  cover_leaf plan5_3 plan5_3_valid (by unfold Priced;decide +kernel)
def plan5_4990:Plan:=⟨(58370671/5592400),(70338407/6710880),2,11,8,4,9,10,0,154588951,10990377,135229513,10000000000,72840000000000,(38474239934847/453754949835161600),⟨2087500000,153125000,356250000,0,380357143,380357143,0,20312500⟩⟩
theorem plan5_4990_valid:Valid plan5_4990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan5_4990_cover:Covers 8 4 9 10 0 (58370671/5592400) (70338407/6710880):=
  cover_leaf plan5_4990 plan5_4990_valid (by unfold Priced;decide +kernel)
def plan5_4991:Plan:=⟨(70338407/6710880),(88290011/8388600),2,11,8,4,9,10,0,154497201,11036252,135229513,10000000000,72840000000000,(38465972250597/453754949835161600),⟨2087500000,153125000,356250000,0,380357143,380357143,0,20312500⟩⟩
theorem plan5_4991_valid:Valid plan5_4991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan5_4991_cover:Covers 8 4 9 10 0 (70338407/6710880) (88290011/8388600):=
  cover_leaf plan5_4991 plan5_4991_valid (by unfold Priced;decide +kernel)
theorem plan5_4_cover:Covers 8 4 9 10 0 (58370671/5592400) (88290011/8388600):=
 join plan5_4990_cover plan5_4991_cover
def plan5_5990:Plan:=⟨(88290011/8388600),(118209351/11184800),2,12,8,4,9,10,0,160319775,11082127,130884740,10000000000,77817142854400,(2607005161307/27448519426048000),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_5990_valid:Valid plan5_5990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan5_5990_cover:Covers 8 4 9 10 0 (88290011/8388600) (118209351/11184800):=
  cover_leaf plan5_5990 plan5_5990_valid (by unfold Priced;decide +kernel)
def plan5_5991:Plan:=⟨(118209351/11184800),(178048031/16777200),2,12,8,4,9,10,0,160228025,11128002,130884740,10000000000,77817142854400,(5212904230489/54897038852096000),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_5991_valid:Valid plan5_5991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan5_5991_cover:Covers 8 4 9 10 0 (118209351/11184800) (178048031/16777200):=
  cover_leaf plan5_5991 plan5_5991_valid (by unfold Priced;decide +kernel)
theorem plan5_5_cover:Covers 8 4 9 10 0 (88290011/8388600) (178048031/16777200):=
 join plan5_5990_cover plan5_5991_cover
def plan5_6a:Plan:=⟨(178048031/16777200),(357564071/33554400),2,12,8,4,9,10,0,160136273,11173878,130884740,10000000000,77817142854400,(5211798114253/54897038852096000),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_6a_valid:Valid plan5_6a:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan5_6a_cover:Covers 8 4 9 10 0 (178048031/16777200) (357564071/33554400):=
  cover_leaf plan5_6a plan5_6a_valid (by unfold Priced;decide +kernel)
def plan5_6b:Plan:=⟨(357564071/33554400),(107/10),2,12,8,4,9,10,0,160044523,11219753,130884740,10000000000,77817142854400,(325668251383/3431064928256000),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_6b_valid:Valid plan5_6b:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan5_6b_cover:Covers 8 4 9 10 0 (357564071/33554400) (107/10):=
  cover_leaf plan5_6b plan5_6b_valid (by unfold Priced;decide +kernel)
theorem cover5:Covers 8 4 9 10 0 (10485748/1048575) (107/10):=(join (join plan5_0_cover (join plan5_1_cover plan5_2_cover)) (join (join plan5_3_cover plan5_4_cover) (join plan5_5_cover (join plan5_6a_cover plan5_6b_cover))))
def plan6_0:Plan:=⟨(9437173/1048575),(25515321/2796200),2,5,6,4,8,9,0,121947269,9568246,169447430,10000000000,45762307764800,(279887095399/7107140334387200),⟨692307692,0,173076923,0,830113636,1883493230,0,19230769⟩⟩
theorem plan6_0_valid:Valid plan6_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan6_0_cover:Covers 6 4 8 9 0 (9437173/1048575) (25515321/2796200):=
  cover_leaf plan6_0 plan6_0_valid (by unfold Priced;decide +kernel)
def plan6_1L:Plan:=⟨(25515321/2796200),(30828101/3355440),2,9,6,4,8,9,0,145473493,9633782,146583247,10000000000,62608461534400,(3270567805053/49185175938007040),⟨1038461538,0,259615385,0,495151099,495151099,0,28846154⟩⟩
theorem plan6_1L_valid:Valid plan6_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan6_1L_cover:Covers 6 4 8 9 0 (25515321/2796200) (30828101/3355440):=
  cover_leaf plan6_1L plan6_1L_valid (by unfold Priced;decide +kernel)
def plan6_1R:Plan:=⟨(30828101/3355440),(38797271/4194300),2,9,6,4,8,9,0,145342421,9699318,146145027,10000000000,62608461534400,(1089842582911/16346044568698880),⟨1038461538,0,259615385,0,495151099,495151099,0,28846154⟩⟩
theorem plan6_1R_valid:Valid plan6_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan6_1R_cover:Covers 6 4 8 9 0 (30828101/3355440) (38797271/4194300):=
  cover_leaf plan6_1R plan6_1R_valid (by unfold Priced;decide +kernel)
theorem plan6_1_cover:Covers 6 4 8 9 0 (25515321/2796200) (38797271/4194300):=
 join plan6_1L_cover plan6_1R_cover
def plan6_2:Plan:=⟨(38797271/4194300),(52079221/5592400),2,9,6,4,8,9,0,145211349,9764854,146145027,10000000000,62608461534400,(1089495897471/16346044568698880),⟨1038461538,0,259615385,0,495151099,495151099,0,28846154⟩⟩
theorem plan6_2_valid:Valid plan6_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan6_2_cover:Covers 6 4 8 9 0 (38797271/4194300) (52079221/5592400):=
  cover_leaf plan6_2 plan6_2_valid (by unfold Priced;decide +kernel)
def plan6_3:Plan:=⟨(52079221/5592400),(78643121/8388600),2,9,6,4,8,9,0,145080275,9830391,146145027,10000000000,62608461534400,(1089149206741/16346044568698880),⟨1038461538,0,259615385,0,495151099,495151099,0,28846154⟩⟩
theorem plan6_3_valid:Valid plan6_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan6_3_cover:Covers 6 4 8 9 0 (52079221/5592400) (78643121/8388600):=
  cover_leaf plan6_3 plan6_3_valid (by unfold Priced;decide +kernel)
def plan6_4:Plan:=⟨(78643121/8388600),(158334821/16777200),2,9,6,4,8,9,0,144949203,9895927,146145027,10000000000,62608461534400,(1088802521301/16346044568698880),⟨1038461538,0,259615385,0,495151099,495151099,0,28846154⟩⟩
theorem plan6_4_valid:Valid plan6_4:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan6_4_cover:Covers 6 4 8 9 0 (78643121/8388600) (158334821/16777200):=
  cover_leaf plan6_4 plan6_4_valid (by unfold Priced;decide +kernel)
def plan6_5:Plan:=⟨(158334821/16777200),(19/2),2,9,6,4,8,9,0,144818131,9961463,145709418,10000000000,62608461534400,(1088455835861/16297322526801920),⟨1038461538,0,259615385,0,495151099,495151099,0,28846154⟩⟩
theorem plan6_5_valid:Valid plan6_5:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan6_5_cover:Covers 6 4 8 9 0 (158334821/16777200) (19/2):=
  cover_leaf plan6_5 plan6_5_valid (by unfold Priced;decide +kernel)
theorem cover6:Covers 6 4 8 9 0 (9437173/1048575) (19/2):=(join (join plan6_0_cover (join plan6_1_cover plan6_2_cover)) (join plan6_3_cover (join plan6_4_cover plan6_5_cover)))
def plan7_0:Plan:=⟨(8388598/1048575),(22719121/2796200),2,5,6,4,6,8,0,124044419,8519671,171829841,10000000000,45403333452800,(5641980776929/144141317885132800),⟨1265625000,153125000,319791667,0,771093750,0,937760417,20833333⟩⟩
theorem plan7_0_valid:Valid plan7_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan7_0_cover:Covers 6 4 6 8 0 (8388598/1048575) (22719121/2796200):=
  cover_leaf plan7_0 plan7_0_valid (by unfold Priced;decide +kernel)
def plan7_1990:Plan:=⟨(22719121/2796200),(27472661/3355440),2,9,6,4,6,8,0,147570643,8585207,148362729,10000000000,62070000000000,(329578484501/4978227101564928),⟨750000000,0,250000000,0,478993056,0,478993056,31250000⟩⟩
theorem plan7_1990_valid:Valid plan7_1990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan7_1990_cover:Covers 6 4 6 8 0 (22719121/2796200) (27472661/3355440):=
  cover_leaf plan7_1990 plan7_1990_valid (by unfold Priced;decide +kernel)
def plan7_1991:Plan:=⟨(27472661/3355440),(34602971/4194300),2,9,6,4,6,8,0,147439571,8650743,147913820,10000000000,62070000000000,(1647357058921/24815821075251200),⟨750000000,0,250000000,0,478993056,0,478993056,31250000⟩⟩
theorem plan7_1991_valid:Valid plan7_1991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan7_1991_cover:Covers 6 4 6 8 0 (27472661/3355440) (34602971/4194300):=
  cover_leaf plan7_1991 plan7_1991_valid (by unfold Priced;decide +kernel)
theorem plan7_1_cover:Covers 6 4 6 8 0 (22719121/2796200) (34602971/4194300):=
 join plan7_1990_cover plan7_1991_cover
def plan7_2990:Plan:=⟨(34602971/4194300),(46486821/5592400),2,11,6,4,6,8,0,159137147,8716279,138289905,10000000000,70896666990400,(19543387210771/232011960680448000),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem plan7_2990_valid:Valid plan7_2990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan7_2990_cover:Covers 6 4 6 8 0 (34602971/4194300) (46486821/5592400):=
  cover_leaf plan7_2990 plan7_2990_valid (by unfold Priced;decide +kernel)
def plan7_2991:Plan:=⟨(46486821/5592400),(70254521/8388600),2,11,6,4,6,8,0,159006073,8781816,138289905,10000000000,70896666990400,(19537152675961/232011960680448000),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem plan7_2991_valid:Valid plan7_2991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan7_2991_cover:Covers 6 4 6 8 0 (46486821/5592400) (70254521/8388600):=
  cover_leaf plan7_2991 plan7_2991_valid (by unfold Priced;decide +kernel)
theorem plan7_2_cover:Covers 6 4 6 8 0 (34602971/4194300) (70254521/8388600):=
 join plan7_2990_cover plan7_2991_cover
def plan7_3:Plan:=⟨(70254521/8388600),(17/2),2,11,6,4,6,8,0,158743929,8912888,138289905,10000000000,70896666990400,(19524683796601/232011960680448000),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem plan7_3_valid:Valid plan7_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan7_3_cover:Covers 6 4 6 8 0 (70254521/8388600) (17/2):=
  cover_leaf plan7_3 plan7_3_valid (by unfold Priced;decide +kernel)
theorem cover7:Covers 6 4 6 8 0 (8388598/1048575) (17/2):=(join (join plan7_0_cover plan7_1_cover) (join plan7_2_cover plan7_3_cover))
def plan8_0:Plan:=⟨(8388598/1048575),(22719121/2796200),2,5,6,4,7,8,0,124044419,8519671,171829841,10000000000,45403333452800,(5641980776929/144141317885132800),⟨1265625000,153125000,319791667,0,771093750,1791305730,0,20833333⟩⟩
theorem plan8_0_valid:Valid plan8_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan8_0_cover:Covers 6 4 7 8 0 (8388598/1048575) (22719121/2796200):=
  cover_leaf plan8_0 plan8_0_valid (by unfold Priced;decide +kernel)
def plan8_1990:Plan:=⟨(22719121/2796200),(27472661/3355440),2,9,6,4,7,8,0,147570643,8585207,148362729,10000000000,62070000000000,(329578484501/4978227101564928),⟨750000000,0,250000000,0,478993056,478993056,0,31250000⟩⟩
theorem plan8_1990_valid:Valid plan8_1990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan8_1990_cover:Covers 6 4 7 8 0 (22719121/2796200) (27472661/3355440):=
  cover_leaf plan8_1990 plan8_1990_valid (by unfold Priced;decide +kernel)
def plan8_1991:Plan:=⟨(27472661/3355440),(34602971/4194300),2,9,6,4,7,8,0,147439571,8650743,147913820,10000000000,62070000000000,(1647357058921/24815821075251200),⟨750000000,0,250000000,0,478993056,478993056,0,31250000⟩⟩
theorem plan8_1991_valid:Valid plan8_1991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan8_1991_cover:Covers 6 4 7 8 0 (27472661/3355440) (34602971/4194300):=
  cover_leaf plan8_1991 plan8_1991_valid (by unfold Priced;decide +kernel)
theorem plan8_1_cover:Covers 6 4 7 8 0 (22719121/2796200) (34602971/4194300):=
 join plan8_1990_cover plan8_1991_cover
def plan8_2990:Plan:=⟨(34602971/4194300),(46486821/5592400),2,11,6,4,7,8,0,159137147,8716279,138289905,10000000000,71363333446400,(19543387210771/232011960680448000),⟨875000000,0,291666667,0,307717803,307717803,0,36458333⟩⟩
theorem plan8_2990_valid:Valid plan8_2990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan8_2990_cover:Covers 6 4 7 8 0 (34602971/4194300) (46486821/5592400):=
  cover_leaf plan8_2990 plan8_2990_valid (by unfold Priced;decide +kernel)
def plan8_2991:Plan:=⟨(46486821/5592400),(70254521/8388600),2,11,6,4,7,8,0,159006073,8781816,138289905,10000000000,71363333446400,(19537152675961/232011960680448000),⟨875000000,0,291666667,0,307717803,307717803,0,36458333⟩⟩
theorem plan8_2991_valid:Valid plan8_2991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan8_2991_cover:Covers 6 4 7 8 0 (46486821/5592400) (70254521/8388600):=
  cover_leaf plan8_2991 plan8_2991_valid (by unfold Priced;decide +kernel)
theorem plan8_2_cover:Covers 6 4 7 8 0 (34602971/4194300) (70254521/8388600):=
 join plan8_2990_cover plan8_2991_cover
def plan8_3a:Plan:=⟨(70254521/8388600),(141557621/16777200),2,11,6,4,7,8,0,158875001,8847352,138289905,10000000000,71363333446400,(19530918236281/232011960680448000),⟨875000000,0,291666667,0,307717803,307717803,0,36458333⟩⟩
theorem plan8_3a_valid:Valid plan8_3a:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan8_3a_cover:Covers 6 4 7 8 0 (70254521/8388600) (141557621/16777200):=
  cover_leaf plan8_3a plan8_3a_valid (by unfold Priced;decide +kernel)
def plan8_3b:Plan:=⟨(141557621/16777200),(17/2),2,11,6,4,7,8,0,158743929,8912888,138289905,10000000000,71363333446400,(19524683796601/232011960680448000),⟨875000000,0,291666667,0,307717803,307717803,0,36458333⟩⟩
theorem plan8_3b_valid:Valid plan8_3b:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan8_3b_cover:Covers 6 4 7 8 0 (141557621/16777200) (17/2):=
  cover_leaf plan8_3b plan8_3b_valid (by unfold Priced;decide +kernel)
theorem cover8:Covers 6 4 7 8 0 (8388598/1048575) (17/2):=(join (join plan8_0_cover plan8_1_cover) (join plan8_2_cover (join plan8_3a_cover plan8_3b_cover)))
def plan9_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,6,10,12,0,121570143,12713971,156935947,10000000000,50940000000000,(4836958422211/105317931239342080),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan9_0L_valid:Valid plan9_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan9_0L_cover:Covers 10 6 10 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan9_0L plan9_0L_valid (by unfold Priced;decide +kernel)
def plan9_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,6,10,6,10,12,0,121307999,12845043,156433747,10000000000,50940000000000,(4834082440387/104980910524334080),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan9_0R_valid:Valid plan9_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan9_0R_cover:Covers 10 6 10 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan9_0R plan9_0R_valid (by unfold Priced;decide +kernel)
theorem plan9_0_cover:Covers 10 6 10 12 0 (12582898/1048575) (51380171/4194300):=
 join plan9_0L_cover plan9_0R_cover
def plan9_1:Plan:=⟨(51380171/4194300),(103808921/8388600),2,9,10,6,10,12,0,138788825,12976116,141083673,10000000000,64160000435200,(1331831734777/19724927133286400),⟨1607291667,153125000,198958333,0,595000000,0,640833333,3819444⟩⟩
theorem plan9_1_valid:Valid plan9_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan9_1_cover:Covers 10 6 10 12 0 (51380171/4194300) (103808921/8388600):=
  cover_leaf plan9_1 plan9_1_valid (by unfold Priced;decide +kernel)
def plan9_2990:Plan:=⟨(103808921/8388600),(208666421/16777200),2,11,10,6,10,12,0,150486401,13041652,132301641,10000000000,73720000000000,(1896711776219/22196532082114560),⟨1815625000,153125000,240625000,0,347697368,0,435197368,7291667⟩⟩
theorem plan9_2990_valid:Valid plan9_2990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan9_2990_cover:Covers 10 6 10 12 0 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan9_2990 plan9_2990_valid (by unfold Priced;decide +kernel)
def plan9_2991:Plan:=⟨(208666421/16777200),(25/2),2,11,10,6,10,12,0,150355329,13107188,132301641,10000000000,73720000000000,(9480766129991/110982660410572800),⟨1815625000,153125000,240625000,0,347697368,0,435197368,7291667⟩⟩
theorem plan9_2991_valid:Valid plan9_2991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan9_2991_cover:Covers 10 6 10 12 0 (208666421/16777200) (25/2):=
  cover_leaf plan9_2991 plan9_2991_valid (by unfold Priced;decide +kernel)
theorem plan9_2_cover:Covers 10 6 10 12 0 (103808921/8388600) (25/2):=
 join plan9_2990_cover plan9_2991_cover
theorem cover9:Covers 10 6 10 12 0 (12582898/1048575) (25/2):=(join plan9_0_cover (join plan9_1_cover plan9_2_cover))
def plan10_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,6,11,12,0,121570143,12713971,156935947,10000000000,50940000000000,(4836958422211/105317931239342080),⟨1153125000,128125000,128125000,0,1209375000,1930802352,0,0⟩⟩
theorem plan10_0L_valid:Valid plan10_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan10_0L_cover:Covers 10 6 11 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan10_0L plan10_0L_valid (by unfold Priced;decide +kernel)
def plan10_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,9,10,6,11,12,0,139050971,12845043,141083673,10000000000,64160000195200,(2665248011051/39449854266572800),⟨1607291667,153125000,198958333,0,640833333,640833333,0,3819444⟩⟩
theorem plan10_0R_valid:Valid plan10_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan10_0R_cover:Covers 10 6 11 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan10_0R plan10_0R_valid (by unfold Priced;decide +kernel)
theorem plan10_0_cover:Covers 10 6 11 12 0 (12582898/1048575) (51380171/4194300):=
 join plan10_0L_cover plan10_0R_cover
def plan10_1:Plan:=⟨(51380171/4194300),(103808921/8388600),2,9,10,6,11,12,0,138788825,12976116,141083673,10000000000,64160000195200,(1331831734777/19724927133286400),⟨1607291667,153125000,198958333,0,640833333,640833333,0,3819444⟩⟩
theorem plan10_1_valid:Valid plan10_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan10_1_cover:Covers 10 6 11 12 0 (51380171/4194300) (103808921/8388600):=
  cover_leaf plan10_1 plan10_1_valid (by unfold Priced;decide +kernel)
def plan10_2990:Plan:=⟨(103808921/8388600),(208666421/16777200),2,11,10,6,11,12,0,150486401,13041652,132301641,10000000000,73720000000000,(1896711776219/22196532082114560),⟨1815625000,153125000,240625000,0,435197368,435197368,0,7291667⟩⟩
theorem plan10_2990_valid:Valid plan10_2990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan10_2990_cover:Covers 10 6 11 12 0 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan10_2990 plan10_2990_valid (by unfold Priced;decide +kernel)
def plan10_2991:Plan:=⟨(208666421/16777200),(25/2),2,11,10,6,11,12,0,150355329,13107188,132301641,10000000000,73720000000000,(9480766129991/110982660410572800),⟨1815625000,153125000,240625000,0,435197368,435197368,0,7291667⟩⟩
theorem plan10_2991_valid:Valid plan10_2991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan10_2991_cover:Covers 10 6 11 12 0 (208666421/16777200) (25/2):=
  cover_leaf plan10_2991 plan10_2991_valid (by unfold Priced;decide +kernel)
theorem plan10_2_cover:Covers 10 6 11 12 0 (103808921/8388600) (25/2):=
 join plan10_2990_cover plan10_2991_cover
theorem cover10:Covers 10 6 11 12 0 (12582898/1048575) (25/2):=(join plan10_0_cover (join plan10_1_cover plan10_2_cover))
def plan11_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,8,10,12,1,121570143,12713971,156935947,10000000000,50940000000000,(4836958422211/105317931239342080),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan11_0L_valid:Valid plan11_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan11_0L_cover:Covers 10 8 10 12 1 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan11_0L plan11_0L_valid (by unfold Priced;decide +kernel)
def plan11_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,6,10,8,10,12,1,121307999,12845043,156433747,10000000000,50940000000000,(4834082440387/104980910524334080),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan11_0R_valid:Valid plan11_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan11_0R_cover:Covers 10 8 10 12 1 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan11_0R plan11_0R_valid (by unfold Priced;decide +kernel)
theorem plan11_0_cover:Covers 10 8 10 12 1 (12582898/1048575) (51380171/4194300):=
 join plan11_0L_cover plan11_0R_cover
def plan11_1:Plan:=⟨(51380171/4194300),(103808921/8388600),2,9,10,8,10,12,1,138788825,12976116,141083673,10000000000,63109473664000,(1331831734777/19724927133286400),⟨0,0,0,0,419210526,140131579,419210526,11677632⟩⟩
theorem plan11_1_valid:Valid plan11_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan11_1_cover:Covers 10 8 10 12 1 (51380171/4194300) (103808921/8388600):=
  cover_leaf plan11_1 plan11_1_valid (by unfold Priced;decide +kernel)
def plan11_2L:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,8,10,12,1,138657753,13041652,141083673,10000000000,63109473664000,(53257424097/788997085331456),⟨0,0,0,0,419210526,140131579,419210526,11677632⟩⟩
theorem plan11_2L_valid:Valid plan11_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan11_2L_cover:Covers 10 8 10 12 1 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan11_2L plan11_2L_valid (by unfold Priced;decide +kernel)

def plan11_2R:Plan:=⟨(208666421/16777200),(25/2),2,9,10,8,10,12,1,138526681,13107188,140677672,10000000000,63109473664000,(3993118410219/59004492238028800),⟨0,0,0,0,419210526,140131579,419210526,11677632⟩⟩
theorem plan11_2R_valid:Valid plan11_2R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan11_2R_cover:Covers 10 8 10 12 1 (208666421/16777200) (25/2):=
  cover_leaf plan11_2R plan11_2R_valid (by unfold Priced;decide +kernel)

theorem plan11_2_cover:Covers 10 8 10 12 1 (103808921/8388600) (25/2):=
  join plan11_2L_cover plan11_2R_cover
theorem cover11:Covers 10 8 10 12 1 (12582898/1048575) (25/2):=(join plan11_0_cover (join plan11_1_cover plan11_2_cover))
def plan12_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,8,11,12,1,121570143,12713971,156935947,10000000000,50940000000000,(4836958422211/105317931239342080),⟨1153125000,128125000,128125000,0,1209375000,1930802352,0,0⟩⟩
theorem plan12_0L_valid:Valid plan12_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan12_0L_cover:Covers 10 8 11 12 1 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan12_0L plan12_0L_valid (by unfold Priced;decide +kernel)
def plan12_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,9,10,8,11,12,1,139050971,12845043,141083673,10000000000,63275555550400,(2665248011051/39449854266572800),⟨369791667,0,123263889,0,528634259,553287037,0,12326389⟩⟩
theorem plan12_0R_valid:Valid plan12_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan12_0R_cover:Covers 10 8 11 12 1 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan12_0R plan12_0R_valid (by unfold Priced;decide +kernel)
theorem plan12_0_cover:Covers 10 8 11 12 1 (12582898/1048575) (51380171/4194300):=
 join plan12_0L_cover plan12_0R_cover
def plan12_1:Plan:=⟨(51380171/4194300),(103808921/8388600),2,9,10,8,11,12,1,138788825,12976116,141083673,10000000000,63275555550400,(1331831734777/19724927133286400),⟨369791667,0,123263889,0,528634259,553287037,0,12326389⟩⟩
theorem plan12_1_valid:Valid plan12_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan12_1_cover:Covers 10 8 11 12 1 (51380171/4194300) (103808921/8388600):=
  cover_leaf plan12_1 plan12_1_valid (by unfold Priced;decide +kernel)
def plan12_2990:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,8,11,12,1,138657753,13041652,141083673,10000000000,63275555550400,(53257424097/788997085331456),⟨369791667,0,123263889,0,528634259,553287037,0,12326389⟩⟩
theorem plan12_2990_valid:Valid plan12_2990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan12_2990_cover:Covers 10 8 11 12 1 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan12_2990 plan12_2990_valid (by unfold Priced;decide +kernel)
def plan12_2991:Plan:=⟨(208666421/16777200),(25/2),2,9,10,8,11,12,1,138526681,13107188,140677672,10000000000,63275555550400,(3993118410219/59004492238028800),⟨369791667,0,123263889,0,528634259,553287037,0,12326389⟩⟩
theorem plan12_2991_valid:Valid plan12_2991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan12_2991_cover:Covers 10 8 11 12 1 (208666421/16777200) (25/2):=
  cover_leaf plan12_2991 plan12_2991_valid (by unfold Priced;decide +kernel)
theorem plan12_2_cover:Covers 10 8 11 12 1 (103808921/8388600) (25/2):=
 join plan12_2990_cover plan12_2991_cover
theorem cover12:Covers 10 8 11 12 1 (12582898/1048575) (25/2):=(join plan12_0_cover (join plan12_1_cover plan12_2_cover))
def plan13_0a:Plan:=⟨(12582898/1048575),(33903921/2796200),2,7,10,10,11,12,1,127484467,12713971,151114463,10000000000,54291000000000,(832755286213/15845499915468800),⟨63750000,0,63750000,0,724305556,2030084141,0,7968750⟩⟩
theorem plan13_0a_valid:Valid plan13_0a:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan13_0a_cover:Covers 10 10 11 12 1 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan13_0a plan13_0a_valid (by unfold Priced;decide +kernel)
def plan13_0b:Plan:=⟨(33903921/2796200),(51380171/4194300),2,9,10,10,11,12,1,139050971,12845043,141083673,10000000000,63031000000000,(2665248011051/39449854266572800),⟨88750000,0,88750000,0,496750000,541125000,0,11093750⟩⟩
theorem plan13_0b_valid:Valid plan13_0b:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan13_0b_cover:Covers 10 10 11 12 1 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan13_0b plan13_0b_valid (by unfold Priced;decide +kernel)
def plan13_1:Plan:=⟨(51380171/4194300),(103808921/8388600),2,9,10,10,11,12,1,138788825,12976116,141083673,10000000000,63031000000000,(1331831734777/19724927133286400),⟨88750000,0,88750000,0,496750000,541125000,0,11093750⟩⟩
theorem plan13_1_valid:Valid plan13_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan13_1_cover:Covers 10 10 11 12 1 (51380171/4194300) (103808921/8388600):=
  cover_leaf plan13_1 plan13_1_valid (by unfold Priced;decide +kernel)
def plan13_2:Plan:=⟨(103808921/8388600),(25/2),2,9,10,10,11,12,1,138526681,13107188,140677672,10000000000,63031000000000,(3993118410219/59004492238028800),⟨88750000,0,88750000,0,496750000,541125000,0,11093750⟩⟩
theorem plan13_2_valid:Valid plan13_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan13_2_cover:Covers 10 10 11 12 1 (103808921/8388600) (25/2):=
  cover_leaf plan13_2 plan13_2_valid (by unfold Priced;decide +kernel)
theorem cover13:Covers 10 10 11 12 1 (12582898/1048575) (25/2):=(join (join plan13_0a_cover plan13_0b_cover) (join plan13_1_cover plan13_2_cover))
def plan14_0:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,6,8,10,1,119850119,10616821,167130179,10000000000,46140624993600,(11110055405049/280397911320166400),⟨1271679687,171289062,195507812,0,1178125000,36328125,1202343750,6054688⟩⟩
theorem plan14_0_valid:Valid plan14_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan14_0_cover:Covers 8 6 8 10 1 (10485748/1048575) (28311521/2796200):=
  cover_leaf plan14_0 plan14_0_valid (by unfold Priced;decide +kernel)
def plan14_1:Plan:=⟨(28311521/2796200),(42991571/4194300),2,5,8,6,8,10,1,119587975,10747893,166560735,10000000000,46140624993600,(740199182711/18629502854758400),⟨1271679687,171289062,195507812,0,1178125000,36328125,1202343750,6054688⟩⟩
theorem plan14_1_valid:Valid plan14_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan14_1_cover:Covers 8 6 8 10 1 (28311521/2796200) (42991571/4194300):=
  cover_leaf plan14_1 plan14_1_valid (by unfold Priced;decide +kernel)
def plan14_2:Plan:=⟨(42991571/4194300),(87031721/8388600),2,9,8,6,8,10,1,142983125,10878966,144418036,10000000000,62826875457600,(4053812909501/60573314606694400),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_2_valid:Valid plan14_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan14_2_cover:Covers 8 6 8 10 1 (42991571/4194300) (87031721/8388600):=
  cover_leaf plan14_2 plan14_2_valid (by unfold Priced;decide +kernel)
def plan14_3a:Plan:=⟨(87031721/8388600),(175112021/16777200),2,9,8,6,8,10,1,142852053,10944502,144418036,10000000000,62826875457600,(810510124121/12114662921338880),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_3a_valid:Valid plan14_3a:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan14_3a_cover:Covers 8 6 8 10 1 (87031721/8388600) (175112021/16777200):=
  cover_leaf plan14_3a plan14_3a_valid (by unfold Priced;decide +kernel)
def plan14_3b:Plan:=⟨(175112021/16777200),(21/2),2,9,8,6,8,10,1,142720981,11010038,143992647,10000000000,62826875457600,(1350429443903/20131631176089600),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_3b_valid:Valid plan14_3b:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan14_3b_cover:Covers 8 6 8 10 1 (175112021/16777200) (21/2):=
  cover_leaf plan14_3b plan14_3b_valid (by unfold Priced;decide +kernel)
theorem cover14:Covers 8 6 8 10 1 (10485748/1048575) (21/2):=(join (join plan14_0_cover plan14_1_cover) (join plan14_2_cover (join plan14_3a_cover plan14_3b_cover)))
def plan15_0:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,6,9,10,1,119850119,10616821,167130179,10000000000,46198749987200,(11110055405049/280397911320166400),⟨1253515625,153125000,213671875,0,1178125000,1822555730,0,6054688⟩⟩
theorem plan15_0_valid:Valid plan15_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan15_0_cover:Covers 8 6 9 10 1 (10485748/1048575) (28311521/2796200):=
  cover_leaf plan15_0 plan15_0_valid (by unfold Priced;decide +kernel)
def plan15_1:Plan:=⟨(28311521/2796200),(42991571/4194300),2,5,8,6,9,10,1,119587975,10747893,166560735,10000000000,46198749987200,(740199182711/18629502854758400),⟨1253515625,153125000,213671875,0,1238671875,1238671875,0,6054688⟩⟩
theorem plan15_1_valid:Valid plan15_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan15_1_cover:Covers 8 6 9 10 1 (28311521/2796200) (42991571/4194300):=
  cover_leaf plan15_1 plan15_1_valid (by unfold Priced;decide +kernel)
def plan15_2L:Plan:=⟨(42991571/4194300),(57671621/5592400),2,11,8,6,9,10,1,154942847,10813429,135229513,10000000000,72433750240000,(38506129857303/453754949835161600),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem plan15_2L_valid:Valid plan15_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan15_2L_cover:Covers 8 6 9 10 1 (42991571/4194300) (57671621/5592400):=
  cover_leaf plan15_2L plan15_2L_valid (by unfold Priced;decide +kernel)

def plan15_2R:Plan:=⟨(57671621/5592400),(87031721/8388600),2,11,8,6,9,10,1,154811773,10878966,135229513,10000000000,72433750240000,(38494318648089/453754949835161600),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem plan15_2R_valid:Valid plan15_2R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan15_2R_cover:Covers 8 6 9 10 1 (57671621/5592400) (87031721/8388600):=
  cover_leaf plan15_2R plan15_2R_valid (by unfold Priced;decide +kernel)

theorem plan15_2_cover:Covers 8 6 9 10 1 (42991571/4194300) (87031721/8388600):=
  join plan15_2L_cover plan15_2R_cover
def plan15_3990:Plan:=⟨(87031721/8388600),(175112021/16777200),2,11,8,6,9,10,1,154680701,10944502,135229513,10000000000,72433750240000,(38482507619097/453754949835161600),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem plan15_3990_valid:Valid plan15_3990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan15_3990_cover:Covers 8 6 9 10 1 (87031721/8388600) (175112021/16777200):=
  cover_leaf plan15_3990 plan15_3990_valid (by unfold Priced;decide +kernel)
def plan15_3991:Plan:=⟨(175112021/16777200),(21/2),2,11,8,6,9,10,1,154549629,11010038,135229513,10000000000,72433750240000,(7694139318021/90750989967032320),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem plan15_3991_valid:Valid plan15_3991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan15_3991_cover:Covers 8 6 9 10 1 (175112021/16777200) (21/2):=
  cover_leaf plan15_3991 plan15_3991_valid (by unfold Priced;decide +kernel)
theorem plan15_3_cover:Covers 8 6 9 10 1 (87031721/8388600) (21/2):=
 join plan15_3990_cover plan15_3991_cover
theorem cover15:Covers 8 6 9 10 1 (10485748/1048575) (21/2):=(join (join plan15_0_cover plan15_1_cover) (join plan15_2_cover plan15_3_cover))
def plan16_0L:Plan:=⟨(6291448/1048575),(105770743/17318400),2,5,4,4,5,6,0,128275585,6404088,176801455,10000000000,44122000000000,(11471419074697/296623619964928000),⟨241875000,0,241875000,0,538636364,1908618391,0,40312500⟩⟩
theorem plan16_0L_valid:Valid plan16_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan16_0L_cover:Covers 4 4 5 6 0 (6291448/1048575) (105770743/17318400):=
  cover_leaf plan16_0L plan16_0L_valid (by unfold Priced;decide +kernel)
def plan16_0R:Plan:=⟨(105770743/17318400),(111218823/17895680),2,5,4,4,5,6,0,128050305,6516728,176801455,10000000000,44122000000000,(11464451840137/296623619964928000),⟨241875000,0,241875000,0,780511364,780511364,0,40312500⟩⟩
theorem plan16_0R_valid:Valid plan16_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan16_0R_cover:Covers 4 4 5 6 0 (105770743/17318400) (111218823/17895680):=
  cover_leaf plan16_0R plan16_0R_valid (by unfold Priced;decide +kernel)
theorem plan16_0_cover:Covers 4 4 5 6 0 (6291448/1048575) (111218823/17895680):=
 join plan16_0L_cover plan16_0R_cover
def plan16_1:Plan:=⟨(111218823/17895680),(3394236347/536870400),2,5,4,4,5,6,0,127825025,6629368,176164327,10000000000,44122000000000,(22883634017123/591109393114726400),⟨241875000,0,241875000,0,780511364,780511364,0,40312500⟩⟩
theorem plan16_1_valid:Valid plan16_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan16_1_cover:Covers 4 4 5 6 0 (111218823/17895680) (3394236347/536870400):=
  cover_leaf plan16_1 plan16_1_valid (by unfold Priced;decide +kernel)
def plan16_2:Plan:=⟨(3394236347/536870400),(862977001/134217600),2,9,4,4,5,6,0,151257041,6742008,151583039,10000000000,60442000028800,(2090035619001/31789267340492800),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem plan16_2_valid:Valid plan16_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan16_2_cover:Covers 4 4 5 6 0 (3394236347/536870400) (862977001/134217600):=
  cover_leaf plan16_2 plan16_2_valid (by unfold Priced;decide +kernel)
def plan16_3:Plan:=⟨(862977001/134217600),(1169859887/178956800),2,9,4,4,5,6,0,151031761,6854648,151114463,10000000000,60442000028800,(2088818093241/31690999830937600),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem plan16_3_valid:Valid plan16_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan16_3_cover:Covers 4 4 5 6 0 (862977001/134217600) (1169859887/178956800):=
  cover_leaf plan16_3 plan16_3_valid (by unfold Priced;decide +kernel)
def plan16_4:Plan:=⟨(1169859887/178956800),(1783625659/268435200),2,9,4,4,5,6,0,150806481,6967288,151114463,10000000000,60442000028800,(1667883973003/25352799864750080),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem plan16_4_valid:Valid plan16_4:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan16_4_cover:Covers 4 4 5 6 0 (1169859887/178956800) (1783625659/268435200):=
  cover_leaf plan16_4 plan16_4_valid (by unfold Priced;decide +kernel)
def plan16_5:Plan:=⟨(1783625659/268435200),(153441443/22369600),0,5,4,4,5,6,0,118286479,7192568,185524185,10000000000,36194000000000,(40794562271/1621135065088000),⟨0,0,0,0,0,886875000,0,147812500⟩⟩
theorem plan16_5_valid:Valid plan16_5:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan16_5_cover:Covers 4 4 5 6 0 (1783625659/268435200) (153441443/22369600):=
  cover_leaf plan16_5 plan16_5_valid (by unfold Priced;decide +kernel)
def plan16_6:Plan:=⟨(153441443/22369600),(258997993/33554400),0,5,4,4,5,6,0,118286479,8093688,180723149,10000000000,36194000000000,(122383686813/4737548917145600),⟨0,0,0,0,0,886875000,0,147812500⟩⟩
theorem plan16_6_valid:Valid plan16_6:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan16_6_cover:Covers 4 4 5 6 0 (153441443/22369600) (258997993/33554400):=
  cover_leaf plan16_6 plan16_6_valid (by unfold Priced;decide +kernel)
def plan16_7:Plan:=⟨(258997993/33554400),(151/16),0,5,4,4,5,6,0,118286479,9895927,171829841,10000000000,36194000000000,(122383686813/4504416183910400),⟨0,0,0,0,0,886875000,0,147812500⟩⟩
theorem plan16_7_valid:Valid plan16_7:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan16_7_cover:Covers 4 4 5 6 0 (258997993/33554400) (151/16):=
  cover_leaf plan16_7 plan16_7_valid (by unfold Priced;decide +kernel)
theorem cover16:Covers 4 4 5 6 0 (6291448/1048575) (151/16):=(join (join (join plan16_0_cover plan16_1_cover) (join plan16_2_cover plan16_3_cover)) (join (join plan16_4_cover plan16_5_cover) (join plan16_6_cover plan16_7_cover)))
def plan17_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,4,10,12,0,121570143,12713971,156935947,10000000000,50940000000000,(4836958422211/105317931239342080),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan17_0L_valid:Valid plan17_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan17_0L_cover:Covers 10 4 10 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan17_0L plan17_0L_valid (by unfold Priced;decide +kernel)
def plan17_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,6,10,4,10,12,0,121307999,12845043,156433747,10000000000,50940000000000,(4834082440387/104980910524334080),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan17_0R_valid:Valid plan17_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan17_0R_cover:Covers 10 4 10 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan17_0R plan17_0R_valid (by unfold Priced;decide +kernel)
theorem plan17_0_cover:Covers 10 4 10 12 0 (12582898/1048575) (51380171/4194300):=
 join plan17_0L_cover plan17_0R_cover
def plan17_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,4,10,12,0,138919899,12910579,141083673,10000000000,64270000000000,(2664455746347/39449854266572800),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan17_1L_valid:Valid plan17_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan17_1L_cover:Covers 10 4 10 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan17_1L plan17_1L_valid (by unfold Priced;decide +kernel)

def plan17_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,4,10,12,0,138788825,12976116,141083673,10000000000,64270000000000,(1331831734777/19724927133286400),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan17_1R_valid:Valid plan17_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan17_1R_cover:Covers 10 4 10 12 0 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan17_1R plan17_1R_valid (by unfold Priced;decide +kernel)

theorem plan17_1_cover:Covers 10 4 10 12 0 (51380171/4194300) (103808921/8388600):=
  join plan17_1L_cover plan17_1R_cover
def plan17_2:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,4,10,12,0,138657753,13041652,141083673,10000000000,64270000000000,(53257424097/788997085331456),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan17_2_valid:Valid plan17_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan17_2_cover:Covers 10 4 10 12 0 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan17_2 plan17_2_valid (by unfold Priced;decide +kernel)
def plan17_3:Plan:=⟨(208666421/16777200),(25/2),2,9,10,4,10,12,0,138526681,13107188,140677672,10000000000,64270000000000,(3993118410219/59004492238028800),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan17_3_valid:Valid plan17_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan17_3_cover:Covers 10 4 10 12 0 (208666421/16777200) (25/2):=
  cover_leaf plan17_3 plan17_3_valid (by unfold Priced;decide +kernel)
theorem cover17:Covers 10 4 10 12 0 (12582898/1048575) (25/2):=(join (join plan17_0_cover plan17_1_cover) (join plan17_2_cover plan17_3_cover))
def plan18_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,4,11,12,0,121570143,12713971,156935947,10000000000,50940000000000,(4836958422211/105317931239342080),⟨1153125000,128125000,128125000,0,1209375000,1930802352,0,0⟩⟩
theorem plan18_0L_valid:Valid plan18_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan18_0L_cover:Covers 10 4 11 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan18_0L plan18_0L_valid (by unfold Priced;decide +kernel)
def plan18_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,9,10,4,11,12,0,139050971,12845043,141083673,10000000000,64270000000000,(2665248011051/39449854266572800),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_0R_valid:Valid plan18_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan18_0R_cover:Covers 10 4 11 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan18_0R plan18_0R_valid (by unfold Priced;decide +kernel)
theorem plan18_0_cover:Covers 10 4 11 12 0 (12582898/1048575) (51380171/4194300):=
 join plan18_0L_cover plan18_0R_cover
def plan18_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,4,11,12,0,138919899,12910579,141083673,10000000000,64270000000000,(2664455746347/39449854266572800),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_1L_valid:Valid plan18_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan18_1L_cover:Covers 10 4 11 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan18_1L plan18_1L_valid (by unfold Priced;decide +kernel)

def plan18_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,4,11,12,0,138788825,12976116,141083673,10000000000,64270000000000,(1331831734777/19724927133286400),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_1R_valid:Valid plan18_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan18_1R_cover:Covers 10 4 11 12 0 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan18_1R plan18_1R_valid (by unfold Priced;decide +kernel)

theorem plan18_1_cover:Covers 10 4 11 12 0 (51380171/4194300) (103808921/8388600):=
  join plan18_1L_cover plan18_1R_cover
def plan18_2:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,4,11,12,0,138657753,13041652,141083673,10000000000,64270000000000,(53257424097/788997085331456),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_2_valid:Valid plan18_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan18_2_cover:Covers 10 4 11 12 0 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan18_2 plan18_2_valid (by unfold Priced;decide +kernel)
def plan18_3:Plan:=⟨(208666421/16777200),(25/2),2,9,10,4,11,12,0,138526681,13107188,140677672,10000000000,64270000000000,(3993118410219/59004492238028800),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_3_valid:Valid plan18_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan18_3_cover:Covers 10 4 11 12 0 (208666421/16777200) (25/2):=
  cover_leaf plan18_3 plan18_3_valid (by unfold Priced;decide +kernel)
theorem cover18:Covers 10 4 11 12 0 (12582898/1048575) (25/2):=(join (join plan18_0_cover plan18_1_cover) (join plan18_2_cover plan18_3_cover))
def plan19_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,4,9,12,0,121570143,12713971,156935947,10000000000,50940000000000,(4836958422211/105317931239342080),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan19_0L_valid:Valid plan19_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan19_0L_cover:Covers 10 4 9 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan19_0L plan19_0L_valid (by unfold Priced;decide +kernel)
def plan19_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,6,10,4,9,12,0,121307999,12845043,156433747,10000000000,50940000000000,(4834082440387/104980910524334080),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan19_0R_valid:Valid plan19_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan19_0R_cover:Covers 10 4 9 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan19_0R plan19_0R_valid (by unfold Priced;decide +kernel)
theorem plan19_0_cover:Covers 10 4 9 12 0 (12582898/1048575) (51380171/4194300):=
 join plan19_0L_cover plan19_0R_cover
def plan19_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,4,9,12,0,138919899,12910579,141083673,10000000000,64270000000000,(2664455746347/39449854266572800),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan19_1L_valid:Valid plan19_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan19_1L_cover:Covers 10 4 9 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan19_1L plan19_1L_valid (by unfold Priced;decide +kernel)

def plan19_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,4,9,12,0,138788825,12976116,141083673,10000000000,64270000000000,(1331831734777/19724927133286400),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan19_1R_valid:Valid plan19_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan19_1R_cover:Covers 10 4 9 12 0 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan19_1R plan19_1R_valid (by unfold Priced;decide +kernel)

theorem plan19_1_cover:Covers 10 4 9 12 0 (51380171/4194300) (103808921/8388600):=
  join plan19_1L_cover plan19_1R_cover
def plan19_2:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,4,9,12,0,138657753,13041652,141083673,10000000000,64270000000000,(53257424097/788997085331456),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan19_2_valid:Valid plan19_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan19_2_cover:Covers 10 4 9 12 0 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan19_2 plan19_2_valid (by unfold Priced;decide +kernel)
def plan19_3:Plan:=⟨(208666421/16777200),(25/2),2,9,10,4,9,12,0,138526681,13107188,140677672,10000000000,64270000000000,(3993118410219/59004492238028800),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan19_3_valid:Valid plan19_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)

theorem plan19_3_cover:Covers 10 4 9 12 0 (208666421/16777200) (25/2):=
  cover_leaf plan19_3 plan19_3_valid (by unfold Priced;decide +kernel)
theorem cover19:Covers 10 4 9 12 0 (12582898/1048575) (25/2):=(join (join plan19_0_cover plan19_1_cover) (join plan19_2_cover plan19_3_cover))
def recovery0 (c:T3Cert):Bool:=
 c.d2 == 6 && c.dg == 6 && c.d1 == 7 && c.hasDStar && c.dStar == 8 && c.mode == 0 && c.cLoNum == 8388598 && c.cLoDen == 1048575 && c.cHiNum == 89 && c.cHiDen == 10
def recovery1 (c:T3Cert):Bool:=
 c.d2 == 8 && c.dg == 4 && c.d1 == 10 && c.hasDStar && c.dStar == 11 && c.mode == 0 && c.cLoNum == 11534323 && c.cLoDen == 1048575 && c.cHiNum == 23 && c.cHiDen == 2
def recovery2 (c:T3Cert):Bool:=
 c.d2 == 8 && c.dg == 8 && c.d1 == 9 && c.hasDStar && c.dStar == 10 && c.mode == 1 && c.cLoNum == 10485748 && c.cLoDen == 1048575 && c.cHiNum == 74448821 && c.cHiDen == 4194300
def recovery3 (c:T3Cert):Bool:=
 c.d2 == 6 && c.dg == 6 && c.d1 == 8 && c.hasDStar && c.dStar == 9 && c.mode == 0 && c.cLoNum == 9437173 && c.cLoDen == 1048575 && c.cHiNum == 19 && c.cHiDen == 2
def recovery4 (c:T3Cert):Bool:=
 c.d2 == 8 && c.dg == 4 && c.d1 == 8 && c.hasDStar && c.dStar == 10 && c.mode == 0 && c.cLoNum == 10485748 && c.cLoDen == 1048575 && c.cHiNum == 21 && c.cHiDen == 2
def recovery5 (c:T3Cert):Bool:=
 c.d2 == 8 && c.dg == 4 && c.d1 == 9 && c.hasDStar && c.dStar == 10 && c.mode == 0 && c.cLoNum == 10485748 && c.cLoDen == 1048575 && c.cHiNum == 107 && c.cHiDen == 10
def recovery6 (c:T3Cert):Bool:=
 c.d2 == 6 && c.dg == 4 && c.d1 == 8 && c.hasDStar && c.dStar == 9 && c.mode == 0 && c.cLoNum == 9437173 && c.cLoDen == 1048575 && c.cHiNum == 19 && c.cHiDen == 2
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
 c.d2 == 8 && c.dg == 6 && c.d1 == 9 && c.hasDStar && c.dStar == 10 && c.mode == 1 && c.cLoNum == 10485748 && c.cLoDen == 1048575 && c.cHiNum == 21 && c.cHiDen == 2
def recovery16 (c:T3Cert):Bool:=
 c.d2 == 4 && c.dg == 4 && c.d1 == 5 && c.hasDStar && c.dStar == 6 && c.mode == 0 && c.cLoNum == 6291448 && c.cLoDen == 1048575 && c.cHiNum == 151 && c.cHiDen == 16
def recovery17 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 4 && c.d1 == 10 && c.hasDStar && c.dStar == 12 && c.mode == 0 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 25 && c.cHiDen == 2
def recovery18 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 4 && c.d1 == 11 && c.hasDStar && c.dStar == 12 && c.mode == 0 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 25 && c.cHiDen == 2
def recovery19 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 4 && c.d1 == 9 && c.hasDStar && c.dStar == 12 && c.mode == 0 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 25 && c.cHiDen == 2
def recoveryRow (c:T3Cert):Bool:=
 recovery0 c || (recovery1 c || (recovery2 c || (recovery3 c || (recovery4 c || (recovery5 c || (recovery6 c || (recovery7 c || (recovery8 c || (recovery9 c || (recovery10 c || (recovery11 c || (recovery12 c || (recovery13 c || (recovery14 c || (recovery15 c || (recovery16 c || (recovery17 c || (recovery18 c || (recovery19 c)))))))))))))))))))
def t2RecoveryRow (c:T2Cert):Bool:=
 c.d1 == 1 && c.d2 == 0 &&
  c.cLoNum == 23 && c.cLoDen == 10 && c.cHiNum == 277 && c.cHiDen == 100
structure T2Profile {E:Type*} [Fintype E] (k:E→ℕ) (S:Finset E) (c:ℚ):Prop where
 many:A≤S.card
 f1Fit:(∑ i∈S,((2*k i - 1:ℕ):ℚ))≤(c - 1)*wY+1
 lc1Lead:(∑ i,((2*k i - 1 - 1:ℕ):ℚ))≤(c - 2)*wY+1
def Recovery {E:Type*} [Fintype E] (WF:ℕ) (k:E→ℕ) (fits:Finset E):Prop:=
 (∃ (d2 dg d1 ds mode:ℕ) (l u:ℚ),Covers d2 dg d1 ds mode l u ∧
  ∃ r:E→ℕ,∃ g:ℚ,l≤(WF:ℚ)/wY∧(WF:ℚ)/wY≤u ∧
  (dg:ℚ)≤g∧g≤top d2 dg d1 ((WF:ℚ)/wY)∧Profile d2 dg d1 ds mode k r fits ((WF:ℚ)/wY) g) ∨
 ((23:ℚ)/10≤(WF:ℚ)/wY∧(WF:ℚ)/wY≤277/100∧T2Profile k fits ((WF:ℚ)/wY))
theorem t2_recovery_of_row {E:Type*} [Fintype E] (c:T2Cert) (W_F d1 d2:ℕ)
  (k:E→ℕ) (Az:Finset E)
  (recover:t2RecoveryRow c=true)
  (hcd1:c.d1=d1)
  (hc_lo:(c.cLoNum:ℚ)/c.cLoDen≤(W_F:ℚ)/wY)
  (hc_hi:(W_F:ℚ)/wY≤(c.cHiNum:ℚ)/c.cHiDen)
  (hAz:A≤Az.card)
  (hf1_sum:(∑ i∈Az,((2*k i - 1:ℕ):ℚ))≤((W_F:ℚ)/(wY:ℚ) - 1)*(wY:ℚ)+1)
  (hlc1_sum:(∑ i:E,((2*k i - 1 - c.d1:ℕ):ℚ)) ≤
    ((W_F:ℚ)/(wY:ℚ) - 1 - (c.d1:ℚ))*(wY:ℚ)+1):
  Recovery W_F k Az:=by
 simp only [t2RecoveryRow,Bool.and_eq_true,beq_iff_eq] at recover
 have e1:c.d1=1:=by clear * - recover;tauto
 have loN:c.cLoNum=23:=by clear * - recover;tauto
 have loD:c.cLoDen=10:=by clear * - recover;tauto
 have hiN:c.cHiNum=277:=by clear * - recover;tauto
 have hiD:c.cHiDen=100:=by clear * - recover;tauto
 refine Or.inr ⟨?_, ?_,⟨hAz,hf1_sum, ?_⟩⟩
 ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
 ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
 ·rw [e1] at hlc1_sum
  have hsub:((W_F:ℚ)/(wY:ℚ) - 1 - ((1:ℕ):ℚ))=(W_F:ℚ)/(wY:ℚ) - 2:=by norm_num;ring
  simpa only [hsub] using hlc1_sum
theorem recovery_of_row {E:Type*} [Fintype E] (c:T3Cert) (W_F d2 dg d1:ℕ)
  (k rr:E→ℕ) (Az:Finset E) (cgVal:ℚ)
  (recover:recoveryRow c=true)
  (hcd2:c.d2=d2) (hcdg:c.dg=dg) (hcd1:c.d1=d1)
  (hc_lo:(c.cLoNum:ℚ)/c.cLoDen≤(W_F:ℚ)/wY)
  (hc_hi:(W_F:ℚ)/wY≤(c.cHiNum:ℚ)/c.cHiDen)
  (hcg_lo:(dg:ℚ)≤cgVal)
  (hcg_hi:cgVal≤max (dg:ℚ) ((W_F:ℚ)/(wY:ℚ) -
    ((max (2+(d2 - dg)) (1+(d1 - dg)):ℕ):ℚ)+2/(wY:ℚ)))
  (hrr_le: ∀ i,rr i≤2*k i) (hAz:A≤Az.card)
  (hg_sum:(∑ i∈Az,(rr i:ℚ))≤cgVal*(wY:ℚ))
  (hh1_sum:(∑ i∈Az,((2*k i - 1 - rr i:ℕ):ℚ))≤((W_F:ℚ)/(wY:ℚ) - 1 - cgVal)*(wY:ℚ)+1)
  (hh2_sum:(∑ i∈Az,((2*k i - 2 - rr i:ℕ):ℚ))≤((W_F:ℚ)/(wY:ℚ) - 2 - cgVal)*(wY:ℚ)+2)
  (hlcg_sum:(∑ i:E,((B6407ParityT3.charge d2 dg d1 (rr i)):ℚ))≤(cgVal - (dg:ℚ))*(wY:ℚ))
  (hlch1_sum:(∑ i:E,((2*k i - 1 - rr i - (d1 - dg):ℕ):ℚ)) ≤
    ((W_F:ℚ)/(wY:ℚ) - 1 - cgVal - ((d1 - dg:ℕ):ℚ))*(wY:ℚ)+1)
  (hlch2_sum:(∑ i:E,((2*k i - 2 - rr i - (d2 - dg):ℕ):ℚ)) ≤
    ((W_F:ℚ)/(wY:ℚ) - 2 - cgVal - ((d2 - dg:ℕ):ℚ))*(wY:ℚ)+2)
  (hrf0:c.hasDStar=true →
   let dStarEff:ℕ:=if c.mode == 3 then c.dStar - 1 else c.dStar
   (∑ i:E,(t3Vrf0Ord c.mode c.dg dStarEff (k i) (rr i):ℚ)) ≤
    ((c.dg:ℚ)*((W_F:ℚ)/(wY:ℚ) - (dStarEff:ℚ))+(dStarEff:ℚ)*cgVal)*(wY:ℚ)):
  Recovery W_F k Az:=by
 simp only [recoveryRow,Bool.or_eq_true_iff] at recover
 rcases recover with tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag
 ·simp only [recovery0,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery1,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=11:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=11534323:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=23:=by clear * - tag;tauto
  have hiD:c.cHiDen=2:=by clear * - tag;tauto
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery2,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery3,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery4,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery5,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery6,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=8:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=9:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=9437173:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=19:=by clear * - tag;tauto
  have hiD:c.cHiDen=2:=by clear * - tag;tauto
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery7,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery8,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery9,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery10,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery11,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery12,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery13,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery14,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery15,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have hasStar:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=10:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=10485748:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have hiN:c.cHiNum=21:=by clear * - tag;tauto
  have hiD:c.cHiDen=2:=by clear * - tag;tauto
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery16,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery17,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery18,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only [recovery19,Bool.and_eq_true,beq_iff_eq] at tag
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
    rw [eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
namespace Sector0
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[23/10, 12/5]` (`m = 50, s = 9, d = 2, knee = 6`) -/
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7:=by
 simp only [t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:50≤k):t2RankFee k=rankKerD 48 9:=by
 rw [t2RankFee_eq]
 unfold mult
 rw [if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:50 - 2≤k)]
 have h0:rankKerD 0 7=0:=by decide
 rw [h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 1600000000*fit hit (2*k - 1)+864588235*(2*k - 1 - 1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+2500*fit hit 1600000000≤67640000025000+2500*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 51).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤50):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤50
 ·exact bounded k hk
 ·have a1:2*50 - 1≤2*k - 1:=by omega
  have a2:2*50 - 1 - 1≤2*k - 1 - 1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp [fit,h]
  have growth:t2Rhs 50 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 50 le_rfl
  unfold t2Point at h ⊢
  rw [t2_fee_constant k (by omega),← t2_fee_constant 50 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(1600000000:ℚ)*A+1600000000*((c - 1)*wY+1)+864588235*((c - 2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (45547034751467:ℚ)/777846957015040000+(67640000025000:ℚ)/(2500*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 171536545 2 50 9 c
private theorem t2Endpoints_ok:
  t2Objective (23/10)<t2Quotient (23/10)∧t2Objective (12/5)<t2Quotient (12/5):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(23:ℚ)/10≤c) (hi:c≤12/5)
  (h:T2Profile k S c):
  (45547034751467:ℚ)/777846957015040000+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+2500*fit (decide (i∈S)) 1600000000)) ≤
  (∑ i,(67640000025000+2500*u i)) at pt
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+2500*(S.card:ℚ)*1600000000 ≤
   (N:ℚ)*67640000025000+2500*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+2500*S.card*1600000000 ≤
   N*67640000025000+2500*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   1600000000*(∑ i∈S,(2*k i - 1))+864588235*(∑ i,(2*k i - 1 - 1)):=by
  dsimp only [u,t2Rhs]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ)) - (S.card:ℚ)*1600000000≤t2RawLinear c:=by
  rw [eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤1600000000)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤1600000000)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤864588235)
  linarith only [h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500) ≤
   (67640000025000:ℚ)/(2500*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*67640000025000+2500*t2RawLinear c:=by linarith only [pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only [raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*67640000025000+2500*t2RawLinear c)
  exact clean.trans (by field_simp [nn.ne'];ring_nf;exact le_rfl)
 let t:=(c - 23/10)/(12/5 - 23/10)
 have den:(0:ℚ)<12/5 - 23/10:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1 - t)*(23/10)+t*(12/5):=by dsimp [t];field_simp [den.ne'];ring
 have aff:t2Objective c=(1 - t)*t2Objective (23/10)+t*t2Objective (12/5):=by
  rw [cl];unfold t2Objective t2RawLinear;ring
 have sec:(1 - t)*t2Quotient (23/10)+t*t2Quotient (12/5)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 171536545 2 50 9 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw [aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only [objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 171536545 9*(171536545/(wY - 1))+N*rankKerD 60 9*(392+9+2*60)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((45547034751467:ℚ)/777846957015040000)*N*2500*148362533:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤392):
  localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
 let μ:=mult 50 2 6 k
 let a:=rankKerD (μ - k) 7
 have μmax:μ≤60:=mult_le 50 2 6 k (by decide)
 have hA:a≤rankKerD 60 9:=
  ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ - k) 7
 have LL:localMoment (μ - k) 7+a*H≤rankKerD 60 9*(392+9+2*60):=by
  have h₁:7+2*(μ - k)+H≤392+9+2*60:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw [Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 9:ℤ) - a:=by
  rw [t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ - k) 7:ℤ)+a*H≤(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 9:=Int.natCast_nonneg _
 change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H)≤_
 unfold localSize
 rw [rf,Nat.cast_sub ht]
 dsimp only [a] at LC ⊢
 simp only [Nat.cast_one,one_mul]
 nlinarith only [LC,nn]
def t2Degree:ℕ:=(2*171536545+9*(2516580 - 2*(wY - 1)))/wY
def t2Height:ℕ:=2*148362533+9*392
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (S:Finset I) (lo:(23:ℚ)/10≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤12/5)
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
  rw [div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num [wY])
 have wf:f.WF≤2516580:=by exact_mod_cast wfQ
 have ww:f.WF≤171536545:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw [BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 171536545 2 50 9 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw [div_mul_cancel₀ _ pos.ne'])
 have hs:(45547034751467:ℚ)/777846957015040000+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*2500) <
   ((varsKerDExact wY 171536545 9:ℚ) - varsKerDExact wY (171536545 - f.WF) 7)/((N:ℚ)*2500):=by
  change _≤((varsKerDExact wY 171536545 9:ℚ) - varsKerDExact wY (171536545 - f.WF) 7)/((N:ℚ)*50*50) at hQ
  rw [show (N:ℚ)*50*50=(N:ℚ)*2500 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤148362533:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 148362533 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (148362533 - mixed 1 f.F))) <
   sourceSize wY 171536545 9 1 148362533 - sourceSize wY (171536545 - f.WF) 7 1 (148362533 - mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 171536545 9:ℤ) - varsKerDExact wY (171536545 - f.WF) 7
  have lc:(∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 148362533 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (148362533 - H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(148362533+1)+(N:ℤ)*(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 148362533 H ht seed)
   simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 50 2 6 (f.k i)) 9 1 148362533 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (148362533 - H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(148362533+1) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only [hq]
  have gc:(gMoment wY 171536545 9:ℚ)≤(varsKerDExact wY 171536545 9:ℚ)*(171536545/(wY - 1):ℕ):=by
   exact_mod_cast global_cost 171536545 9
  have cof:(varsKerDExact wY (171536545 - f.WF) 7:ℚ)*((148362533:ℚ) - H+1) ≤
    (varsKerDExact wY (171536545 - f.WF) 7:ℚ)*(148362533+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (171536545 - f.WF) 7:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((45547034751467:ℚ)/777846957015040000)*N*2500*(148362533+1):=by
   have hpos:(0:ℚ)<((45547034751467:ℚ)/777846957015040000)*N*2500:=by norm_num [N]
   linarith only [t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 171536545 9:ℚ)*(171536545/(wY - 1):ℕ) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((45547034751467:ℚ)/777846957015040000)*N*2500*(148362533+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(148362533+1)<(V:ℚ)*(148362533+1):=by
   have nm:(0:ℚ)<(N:ℚ)*2500:=by norm_num [N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw [mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<148362533+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only [V];push_cast at fin ⊢;nlinarith only [fin]
  have sc:((sourceSize wY 171536545 9 1 148362533 -
    sourceSize wY (171536545 - f.WF) 7 1 (148362533 - H):ℤ):ℚ) =
    (varsKerDExact wY 171536545 9:ℚ)*(148362533+1) - gMoment wY 171536545 9 -
    ((varsKerDExact wY (171536545 - f.WF) 7:ℚ)*((148362533:ℚ) - H+1) -
     gMoment wY (171536545 - f.WF) 7):=by
   unfold sourceSize
   have ht':H≤148362533:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw [sc]
  push_cast at localQ ⊢
  dsimp only [V] at strict;push_cast at strict
  nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:171536545/(wY - 1)≤148362533 - mixed 1 f.F+1:=by
  have hcap:392+171536545/(wY - 1)≤148362533:=by decide
  omega
 have cl:9+2*(50+(6 - 1)*2)≤148362533 - mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 171536545 148362533 2516580 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (fits:Finset I) (lo:(23:ℚ)/10≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤12/5)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector0
namespace Sector1
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[12/5, 6057/2500]` (`m = 50, s = 9, d = 2, knee = 6`) -/
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7:=by
 simp only [t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:50≤k):t2RankFee k=rankKerD 48 9:=by
 rw [t2RankFee_eq]
 unfold mult
 rw [if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:50 - 2≤k)]
 have h0:rankKerD 0 7=0:=by decide
 rw [h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 1511866783*fit hit (2*k - 1)+864588235*(2*k - 1 - 1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+2500*fit hit 1511866783≤67640000025000+2500*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 51).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤50):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤50
 ·exact bounded k hk
 ·have a1:2*50 - 1≤2*k - 1:=by omega
  have a2:2*50 - 1 - 1≤2*k - 1 - 1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp [fit,h]
  have growth:t2Rhs 50 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 50 le_rfl
  unfold t2Point at h ⊢
  rw [t2_fee_constant k (by omega),← t2_fee_constant 50 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(1511866783:ℚ)*A+1511866783*((c - 1)*wY+1)+864588235*((c - 2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (9108223819879:ℚ)/155569391403008000+(67640000025000:ℚ)/(2500*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 171488729 2 50 9 c
private theorem t2Endpoints_ok:
  t2Objective (12/5)<t2Quotient (12/5)∧t2Objective (6057/2500)<t2Quotient (6057/2500):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(12:ℚ)/5≤c) (hi:c≤6057/2500)
  (h:T2Profile k S c):
  (9108223819879:ℚ)/155569391403008000+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+2500*fit (decide (i∈S)) 1511866783)) ≤
  (∑ i,(67640000025000+2500*u i)) at pt
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+2500*(S.card:ℚ)*1511866783 ≤
   (N:ℚ)*67640000025000+2500*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+2500*S.card*1511866783 ≤
   N*67640000025000+2500*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   1511866783*(∑ i∈S,(2*k i - 1))+864588235*(∑ i,(2*k i - 1 - 1)):=by
  dsimp only [u,t2Rhs]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ)) - (S.card:ℚ)*1511866783≤t2RawLinear c:=by
  rw [eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤1511866783)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤1511866783)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤864588235)
  linarith only [h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500) ≤
   (67640000025000:ℚ)/(2500*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*67640000025000+2500*t2RawLinear c:=by linarith only [pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only [raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*67640000025000+2500*t2RawLinear c)
  exact clean.trans (by field_simp [nn.ne'];ring_nf;exact le_rfl)
 let t:=(c - 12/5)/(6057/2500 - 12/5)
 have den:(0:ℚ)<6057/2500 - 12/5:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1 - t)*(12/5)+t*(6057/2500):=by dsimp [t];field_simp [den.ne'];ring
 have aff:t2Objective c=(1 - t)*t2Objective (12/5)+t*t2Objective (6057/2500):=by
  rw [cl];unfold t2Objective t2RawLinear;ring
 have sec:(1 - t)*t2Quotient (12/5)+t*t2Quotient (6057/2500)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 171488729 2 50 9 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw [aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only [objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 171488729 9*(171488729/(wY - 1))+N*rankKerD 60 9*(392+9+2*60)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((9108223819879:ℚ)/155569391403008000)*N*2500*148362533:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤392):
  localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
 let μ:=mult 50 2 6 k
 let a:=rankKerD (μ - k) 7
 have μmax:μ≤60:=mult_le 50 2 6 k (by decide)
 have hA:a≤rankKerD 60 9:=
  ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ - k) 7
 have LL:localMoment (μ - k) 7+a*H≤rankKerD 60 9*(392+9+2*60):=by
  have h₁:7+2*(μ - k)+H≤392+9+2*60:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw [Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 9:ℤ) - a:=by
  rw [t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ - k) 7:ℤ)+a*H≤(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 9:=Int.natCast_nonneg _
 change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H)≤_
 unfold localSize
 rw [rf,Nat.cast_sub ht]
 dsimp only [a] at LC ⊢
 simp only [Nat.cast_one,one_mul]
 nlinarith only [LC,nn]
def t2Degree:ℕ:=(2*171488729+9*(2540488 - 2*(wY - 1)))/wY
def t2Height:ℕ:=2*148362533+9*392
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (S:Finset I) (lo:(12:ℚ)/5≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤6057/2500)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2540488:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw [div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num [wY])
 have wf:f.WF≤2540488:=by exact_mod_cast wfQ
 have ww:f.WF≤171488729:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw [BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 171488729 2 50 9 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw [div_mul_cancel₀ _ pos.ne'])
 have hs:(9108223819879:ℚ)/155569391403008000+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*2500) <
   ((varsKerDExact wY 171488729 9:ℚ) - varsKerDExact wY (171488729 - f.WF) 7)/((N:ℚ)*2500):=by
  change _≤((varsKerDExact wY 171488729 9:ℚ) - varsKerDExact wY (171488729 - f.WF) 7)/((N:ℚ)*50*50) at hQ
  rw [show (N:ℚ)*50*50=(N:ℚ)*2500 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤148362533:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 148362533 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (148362533 - mixed 1 f.F))) <
   sourceSize wY 171488729 9 1 148362533 - sourceSize wY (171488729 - f.WF) 7 1 (148362533 - mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 171488729 9:ℤ) - varsKerDExact wY (171488729 - f.WF) 7
  have lc:(∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 148362533 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (148362533 - H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(148362533+1)+(N:ℤ)*(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 148362533 H ht seed)
   simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 50 2 6 (f.k i)) 9 1 148362533 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (148362533 - H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(148362533+1) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only [hq]
  have gc:(gMoment wY 171488729 9:ℚ)≤(varsKerDExact wY 171488729 9:ℚ)*(171488729/(wY - 1):ℕ):=by
   exact_mod_cast global_cost 171488729 9
  have cof:(varsKerDExact wY (171488729 - f.WF) 7:ℚ)*((148362533:ℚ) - H+1) ≤
    (varsKerDExact wY (171488729 - f.WF) 7:ℚ)*(148362533+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (171488729 - f.WF) 7:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((9108223819879:ℚ)/155569391403008000)*N*2500*(148362533+1):=by
   have hpos:(0:ℚ)<((9108223819879:ℚ)/155569391403008000)*N*2500:=by norm_num [N]
   linarith only [t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 171488729 9:ℚ)*(171488729/(wY - 1):ℕ) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((9108223819879:ℚ)/155569391403008000)*N*2500*(148362533+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(148362533+1)<(V:ℚ)*(148362533+1):=by
   have nm:(0:ℚ)<(N:ℚ)*2500:=by norm_num [N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw [mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<148362533+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only [V];push_cast at fin ⊢;nlinarith only [fin]
  have sc:((sourceSize wY 171488729 9 1 148362533 -
    sourceSize wY (171488729 - f.WF) 7 1 (148362533 - H):ℤ):ℚ) =
    (varsKerDExact wY 171488729 9:ℚ)*(148362533+1) - gMoment wY 171488729 9 -
    ((varsKerDExact wY (171488729 - f.WF) 7:ℚ)*((148362533:ℚ) - H+1) -
     gMoment wY (171488729 - f.WF) 7):=by
   unfold sourceSize
   have ht':H≤148362533:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw [sc]
  push_cast at localQ ⊢
  dsimp only [V] at strict;push_cast at strict
  nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:171488729/(wY - 1)≤148362533 - mixed 1 f.F+1:=by
  have hcap:392+171488729/(wY - 1)≤148362533:=by decide
  omega
 have cl:9+2*(50+(6 - 1)*2)≤148362533 - mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 171488729 148362533 2540488 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (fits:Finset I) (lo:(12:ℚ)/5≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤6057/2500)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector1
namespace Sector2
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[6057/2500, 12187/5000]` (`m = 50, s = 9, d = 2, knee = 6`) -/
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7:=by
 simp only [t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:50≤k):t2RankFee k=rankKerD 48 9:=by
 rw [t2RankFee_eq]
 unfold mult
 rw [if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:50 - 2≤k)]
 have h0:rankKerD 0 7=0:=by decide
 rw [h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k - 1)+864588235*(2*k - 1 - 1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+2500*fit hit 2≤67640000025000+2500*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 51).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤50):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤50
 ·exact bounded k hk
 ·have a1:2*50 - 1≤2*k - 1:=by omega
  have a2:2*50 - 1 - 1≤2*k - 1 - 1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp [fit,h]
  have growth:t2Rhs 50 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 50 le_rfl
  unfold t2Point at h ⊢
  rw [t2_fee_constant k (by omega),← t2_fee_constant 50 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c - 1)*wY+1)+864588235*((c - 2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (45537331132289:ℚ)/777846957015040000+(67640000025000:ℚ)/(2500*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 171458111 2 50 9 c
private theorem t2Endpoints_ok:
  t2Objective (6057/2500)<t2Quotient (6057/2500)∧t2Objective (12187/5000)<t2Quotient (12187/5000):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(6057:ℚ)/2500≤c) (hi:c≤12187/5000)
  (h:T2Profile k S c):
  (45537331132289:ℚ)/777846957015040000+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+2500*fit (decide (i∈S)) 2)) ≤
  (∑ i,(67640000025000+2500*u i)) at pt
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+2500*(S.card:ℚ)*2 ≤
   (N:ℚ)*67640000025000+2500*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+2500*S.card*2 ≤
   N*67640000025000+2500*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i - 1))+864588235*(∑ i,(2*k i - 1 - 1)):=by
  dsimp only [u,t2Rhs]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ)) - (S.card:ℚ)*2≤t2RawLinear c:=by
  rw [eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤864588235)
  linarith only [h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500) ≤
   (67640000025000:ℚ)/(2500*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*67640000025000+2500*t2RawLinear c:=by linarith only [pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only [raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*67640000025000+2500*t2RawLinear c)
  exact clean.trans (by field_simp [nn.ne'];ring_nf;exact le_rfl)
 let t:=(c - 6057/2500)/(12187/5000 - 6057/2500)
 have den:(0:ℚ)<12187/5000 - 6057/2500:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1 - t)*(6057/2500)+t*(12187/5000):=by dsimp [t];field_simp [den.ne'];ring
 have aff:t2Objective c=(1 - t)*t2Objective (6057/2500)+t*t2Objective (12187/5000):=by
  rw [cl];unfold t2Objective t2RawLinear;ring
 have sec:(1 - t)*t2Quotient (6057/2500)+t*t2Quotient (12187/5000)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 171458111 2 50 9 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw [aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only [objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 171458111 9*(171458111/(wY - 1))+N*rankKerD 60 9*(392+9+2*60)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((45537331132289:ℚ)/777846957015040000)*N*2500*148362533:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤392):
  localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
 let μ:=mult 50 2 6 k
 let a:=rankKerD (μ - k) 7
 have μmax:μ≤60:=mult_le 50 2 6 k (by decide)
 have hA:a≤rankKerD 60 9:=
  ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ - k) 7
 have LL:localMoment (μ - k) 7+a*H≤rankKerD 60 9*(392+9+2*60):=by
  have h₁:7+2*(μ - k)+H≤392+9+2*60:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw [Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 9:ℤ) - a:=by
  rw [t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ - k) 7:ℤ)+a*H≤(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 9:=Int.natCast_nonneg _
 change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H)≤_
 unfold localSize
 rw [rf,Nat.cast_sub ht]
 dsimp only [a] at LC ⊢
 simp only [Nat.cast_one,one_mul]
 nlinarith only [LC,nn]
def t2Degree:ℕ:=(2*171458111+9*(2555797 - 2*(wY - 1)))/wY
def t2Height:ℕ:=2*148362533+9*392
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (S:Finset I) (lo:(6057:ℚ)/2500≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤12187/5000)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2555797:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw [div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num [wY])
 have wf:f.WF≤2555797:=by exact_mod_cast wfQ
 have ww:f.WF≤171458111:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw [BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 171458111 2 50 9 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw [div_mul_cancel₀ _ pos.ne'])
 have hs:(45537331132289:ℚ)/777846957015040000+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*2500) <
   ((varsKerDExact wY 171458111 9:ℚ) - varsKerDExact wY (171458111 - f.WF) 7)/((N:ℚ)*2500):=by
  change _≤((varsKerDExact wY 171458111 9:ℚ) - varsKerDExact wY (171458111 - f.WF) 7)/((N:ℚ)*50*50) at hQ
  rw [show (N:ℚ)*50*50=(N:ℚ)*2500 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤148362533:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 148362533 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (148362533 - mixed 1 f.F))) <
   sourceSize wY 171458111 9 1 148362533 - sourceSize wY (171458111 - f.WF) 7 1 (148362533 - mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 171458111 9:ℤ) - varsKerDExact wY (171458111 - f.WF) 7
  have lc:(∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 148362533 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (148362533 - H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(148362533+1)+(N:ℤ)*(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 148362533 H ht seed)
   simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 50 2 6 (f.k i)) 9 1 148362533 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (148362533 - H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(148362533+1) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only [hq]
  have gc:(gMoment wY 171458111 9:ℚ)≤(varsKerDExact wY 171458111 9:ℚ)*(171458111/(wY - 1):ℕ):=by
   exact_mod_cast global_cost 171458111 9
  have cof:(varsKerDExact wY (171458111 - f.WF) 7:ℚ)*((148362533:ℚ) - H+1) ≤
    (varsKerDExact wY (171458111 - f.WF) 7:ℚ)*(148362533+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (171458111 - f.WF) 7:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((45537331132289:ℚ)/777846957015040000)*N*2500*(148362533+1):=by
   have hpos:(0:ℚ)<((45537331132289:ℚ)/777846957015040000)*N*2500:=by norm_num [N]
   linarith only [t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 171458111 9:ℚ)*(171458111/(wY - 1):ℕ) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((45537331132289:ℚ)/777846957015040000)*N*2500*(148362533+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(148362533+1)<(V:ℚ)*(148362533+1):=by
   have nm:(0:ℚ)<(N:ℚ)*2500:=by norm_num [N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw [mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<148362533+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only [V];push_cast at fin ⊢;nlinarith only [fin]
  have sc:((sourceSize wY 171458111 9 1 148362533 -
    sourceSize wY (171458111 - f.WF) 7 1 (148362533 - H):ℤ):ℚ) =
    (varsKerDExact wY 171458111 9:ℚ)*(148362533+1) - gMoment wY 171458111 9 -
    ((varsKerDExact wY (171458111 - f.WF) 7:ℚ)*((148362533:ℚ) - H+1) -
     gMoment wY (171458111 - f.WF) 7):=by
   unfold sourceSize
   have ht':H≤148362533:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw [sc]
  push_cast at localQ ⊢
  dsimp only [V] at strict;push_cast at strict
  nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:171458111/(wY - 1)≤148362533 - mixed 1 f.F+1:=by
  have hcap:392+171458111/(wY - 1)≤148362533:=by decide
  omega
 have cl:9+2*(50+(6 - 1)*2)≤148362533 - mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 171458111 148362533 2555797 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (fits:Finset I) (lo:(6057:ℚ)/2500≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤12187/5000)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector2
namespace Sector3
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[12187/5000, 24541/10000]` (`m = 50, s = 9, d = 2, knee = 6`) -/
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7:=by
 simp only [t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:50≤k):t2RankFee k=rankKerD 48 9:=by
 rw [t2RankFee_eq]
 unfold mult
 rw [if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:50 - 2≤k)]
 have h0:rankKerD 0 7=0:=by decide
 rw [h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k - 1)+864588235*(2*k - 1 - 1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+2500*fit hit 2≤67640000025000+2500*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 51).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤50):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤50
 ·exact bounded k hk
 ·have a1:2*50 - 1≤2*k - 1:=by omega
  have a2:2*50 - 1 - 1≤2*k - 1 - 1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp [fit,h]
  have growth:t2Rhs 50 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 50 le_rfl
  unfold t2Point at h ⊢
  rw [t2_fee_constant k (by omega),← t2_fee_constant 50 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c - 1)*wY+1)+864588235*((c - 2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (9106599663103:ℚ)/155098676199424000+(67640000025000:ℚ)/(2500*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 171423089 2 50 9 c
private theorem t2Endpoints_ok:
  t2Objective (12187/5000)<t2Quotient (12187/5000)∧t2Objective (24541/10000)<t2Quotient (24541/10000):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(12187:ℚ)/5000≤c) (hi:c≤24541/10000)
  (h:T2Profile k S c):
  (9106599663103:ℚ)/155098676199424000+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+2500*fit (decide (i∈S)) 2)) ≤
  (∑ i,(67640000025000+2500*u i)) at pt
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+2500*(S.card:ℚ)*2 ≤
   (N:ℚ)*67640000025000+2500*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+2500*S.card*2 ≤
   N*67640000025000+2500*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i - 1))+864588235*(∑ i,(2*k i - 1 - 1)):=by
  dsimp only [u,t2Rhs]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ)) - (S.card:ℚ)*2≤t2RawLinear c:=by
  rw [eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤864588235)
  linarith only [h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500) ≤
   (67640000025000:ℚ)/(2500*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*67640000025000+2500*t2RawLinear c:=by linarith only [pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only [raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*67640000025000+2500*t2RawLinear c)
  exact clean.trans (by field_simp [nn.ne'];ring_nf;exact le_rfl)
 let t:=(c - 12187/5000)/(24541/10000 - 12187/5000)
 have den:(0:ℚ)<24541/10000 - 12187/5000:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1 - t)*(12187/5000)+t*(24541/10000):=by dsimp [t];field_simp [den.ne'];ring
 have aff:t2Objective c=(1 - t)*t2Objective (12187/5000)+t*t2Objective (24541/10000):=by
  rw [cl];unfold t2Objective t2RawLinear;ring
 have sec:(1 - t)*t2Quotient (12187/5000)+t*t2Quotient (24541/10000)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 171423089 2 50 9 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw [aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only [objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 171423089 9*(171423089/(wY - 1))+N*rankKerD 60 9*(392+9+2*60)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((9106599663103:ℚ)/155098676199424000)*N*2500*147913624:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤392):
  localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
 let μ:=mult 50 2 6 k
 let a:=rankKerD (μ - k) 7
 have μmax:μ≤60:=mult_le 50 2 6 k (by decide)
 have hA:a≤rankKerD 60 9:=
  ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ - k) 7
 have LL:localMoment (μ - k) 7+a*H≤rankKerD 60 9*(392+9+2*60):=by
  have h₁:7+2*(μ - k)+H≤392+9+2*60:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw [Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 9:ℤ) - a:=by
  rw [t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ - k) 7:ℤ)+a*H≤(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 9:=Int.natCast_nonneg _
 change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H)≤_
 unfold localSize
 rw [rf,Nat.cast_sub ht]
 dsimp only [a] at LC ⊢
 simp only [Nat.cast_one,one_mul]
 nlinarith only [LC,nn]
def t2Degree:ℕ:=(2*171423089+9*(2573308 - 2*(wY - 1)))/wY
def t2Height:ℕ:=2*147913624+9*392
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (S:Finset I) (lo:(12187:ℚ)/5000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤24541/10000)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2573308:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw [div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num [wY])
 have wf:f.WF≤2573308:=by exact_mod_cast wfQ
 have ww:f.WF≤171423089:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw [BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 171423089 2 50 9 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw [div_mul_cancel₀ _ pos.ne'])
 have hs:(9106599663103:ℚ)/155098676199424000+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*2500) <
   ((varsKerDExact wY 171423089 9:ℚ) - varsKerDExact wY (171423089 - f.WF) 7)/((N:ℚ)*2500):=by
  change _≤((varsKerDExact wY 171423089 9:ℚ) - varsKerDExact wY (171423089 - f.WF) 7)/((N:ℚ)*50*50) at hQ
  rw [show (N:ℚ)*50*50=(N:ℚ)*2500 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤147913624:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - mixed 1 f.F))) <
   sourceSize wY 171423089 9 1 147913624 - sourceSize wY (171423089 - f.WF) 7 1 (147913624 - mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 171423089 9:ℤ) - varsKerDExact wY (171423089 - f.WF) 7
  have lc:(∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(147913624+1)+(N:ℤ)*(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 147913624 H ht seed)
   simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(147913624+1) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only [hq]
  have gc:(gMoment wY 171423089 9:ℚ)≤(varsKerDExact wY 171423089 9:ℚ)*(171423089/(wY - 1):ℕ):=by
   exact_mod_cast global_cost 171423089 9
  have cof:(varsKerDExact wY (171423089 - f.WF) 7:ℚ)*((147913624:ℚ) - H+1) ≤
    (varsKerDExact wY (171423089 - f.WF) 7:ℚ)*(147913624+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (171423089 - f.WF) 7:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((9106599663103:ℚ)/155098676199424000)*N*2500*(147913624+1):=by
   have hpos:(0:ℚ)<((9106599663103:ℚ)/155098676199424000)*N*2500:=by norm_num [N]
   linarith only [t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 171423089 9:ℚ)*(171423089/(wY - 1):ℕ) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((9106599663103:ℚ)/155098676199424000)*N*2500*(147913624+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(147913624+1)<(V:ℚ)*(147913624+1):=by
   have nm:(0:ℚ)<(N:ℚ)*2500:=by norm_num [N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw [mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<147913624+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only [V];push_cast at fin ⊢;nlinarith only [fin]
  have sc:((sourceSize wY 171423089 9 1 147913624 -
    sourceSize wY (171423089 - f.WF) 7 1 (147913624 - H):ℤ):ℚ) =
    (varsKerDExact wY 171423089 9:ℚ)*(147913624+1) - gMoment wY 171423089 9 -
    ((varsKerDExact wY (171423089 - f.WF) 7:ℚ)*((147913624:ℚ) - H+1) -
     gMoment wY (171423089 - f.WF) 7):=by
   unfold sourceSize
   have ht':H≤147913624:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw [sc]
  push_cast at localQ ⊢
  dsimp only [V] at strict;push_cast at strict
  nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:171423089/(wY - 1)≤147913624 - mixed 1 f.F+1:=by
  have hcap:392+171423089/(wY - 1)≤147913624:=by decide
  omega
 have cl:9+2*(50+(6 - 1)*2)≤147913624 - mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 171423089 147913624 2573308 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (fits:Finset I) (lo:(12187:ℚ)/5000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤24541/10000)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector3
namespace Sector4
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[24541/10000, 24731/10000]` (`m = 50, s = 9, d = 2, knee = 6`) -/
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7:=by
 simp only [t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:50≤k):t2RankFee k=rankKerD 48 9:=by
 rw [t2RankFee_eq]
 unfold mult
 rw [if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:50 - 2≤k)]
 have h0:rankKerD 0 7=0:=by decide
 rw [h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k - 1)+864588235*(2*k - 1 - 1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+2500*fit hit 2≤67640000025000+2500*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 51).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤50):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤50
 ·exact bounded k hk
 ·have a1:2*50 - 1≤2*k - 1:=by omega
  have a2:2*50 - 1 - 1≤2*k - 1 - 1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp [fit,h]
  have growth:t2Rhs 50 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 50 le_rfl
  unfold t2Point at h ⊢
  rw [t2_fee_constant k (by omega),← t2_fee_constant 50 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c - 1)*wY+1)+864588235*((c - 2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (45528068687933:ℚ)/775493380997120000+(67640000025000:ℚ)/(2500*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 171383243 2 50 9 c
private theorem t2Endpoints_ok:
  t2Objective (24541/10000)<t2Quotient (24541/10000)∧t2Objective (24731/10000)<t2Quotient (24731/10000):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(24541:ℚ)/10000≤c) (hi:c≤24731/10000)
  (h:T2Profile k S c):
  (45528068687933:ℚ)/775493380997120000+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+2500*fit (decide (i∈S)) 2)) ≤
  (∑ i,(67640000025000+2500*u i)) at pt
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+2500*(S.card:ℚ)*2 ≤
   (N:ℚ)*67640000025000+2500*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+2500*S.card*2 ≤
   N*67640000025000+2500*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i - 1))+864588235*(∑ i,(2*k i - 1 - 1)):=by
  dsimp only [u,t2Rhs]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ)) - (S.card:ℚ)*2≤t2RawLinear c:=by
  rw [eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤864588235)
  linarith only [h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500) ≤
   (67640000025000:ℚ)/(2500*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*67640000025000+2500*t2RawLinear c:=by linarith only [pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only [raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*67640000025000+2500*t2RawLinear c)
  exact clean.trans (by field_simp [nn.ne'];ring_nf;exact le_rfl)
 let t:=(c - 24541/10000)/(24731/10000 - 24541/10000)
 have den:(0:ℚ)<24731/10000 - 24541/10000:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1 - t)*(24541/10000)+t*(24731/10000):=by dsimp [t];field_simp [den.ne'];ring
 have aff:t2Objective c=(1 - t)*t2Objective (24541/10000)+t*t2Objective (24731/10000):=by
  rw [cl];unfold t2Objective t2RawLinear;ring
 have sec:(1 - t)*t2Quotient (24541/10000)+t*t2Quotient (24731/10000)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 171383243 2 50 9 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw [aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only [objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 171383243 9*(171383243/(wY - 1))+N*rankKerD 60 9*(392+9+2*60)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((45528068687933:ℚ)/775493380997120000)*N*2500*147913624:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤392):
  localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
 let μ:=mult 50 2 6 k
 let a:=rankKerD (μ - k) 7
 have μmax:μ≤60:=mult_le 50 2 6 k (by decide)
 have hA:a≤rankKerD 60 9:=
  ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ - k) 7
 have LL:localMoment (μ - k) 7+a*H≤rankKerD 60 9*(392+9+2*60):=by
  have h₁:7+2*(μ - k)+H≤392+9+2*60:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw [Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 9:ℤ) - a:=by
  rw [t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ - k) 7:ℤ)+a*H≤(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 9:=Int.natCast_nonneg _
 change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H)≤_
 unfold localSize
 rw [rf,Nat.cast_sub ht]
 dsimp only [a] at LC ⊢
 simp only [Nat.cast_one,one_mul]
 nlinarith only [LC,nn]
def t2Degree:ℕ:=(2*171383243+9*(2593231 - 2*(wY - 1)))/wY
def t2Height:ℕ:=2*147913624+9*392
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (S:Finset I) (lo:(24541:ℚ)/10000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤24731/10000)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2593231:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw [div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num [wY])
 have wf:f.WF≤2593231:=by exact_mod_cast wfQ
 have ww:f.WF≤171383243:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw [BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 171383243 2 50 9 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw [div_mul_cancel₀ _ pos.ne'])
 have hs:(45528068687933:ℚ)/775493380997120000+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*2500) <
   ((varsKerDExact wY 171383243 9:ℚ) - varsKerDExact wY (171383243 - f.WF) 7)/((N:ℚ)*2500):=by
  change _≤((varsKerDExact wY 171383243 9:ℚ) - varsKerDExact wY (171383243 - f.WF) 7)/((N:ℚ)*50*50) at hQ
  rw [show (N:ℚ)*50*50=(N:ℚ)*2500 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤147913624:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - mixed 1 f.F))) <
   sourceSize wY 171383243 9 1 147913624 - sourceSize wY (171383243 - f.WF) 7 1 (147913624 - mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 171383243 9:ℤ) - varsKerDExact wY (171383243 - f.WF) 7
  have lc:(∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(147913624+1)+(N:ℤ)*(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 147913624 H ht seed)
   simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(147913624+1) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only [hq]
  have gc:(gMoment wY 171383243 9:ℚ)≤(varsKerDExact wY 171383243 9:ℚ)*(171383243/(wY - 1):ℕ):=by
   exact_mod_cast global_cost 171383243 9
  have cof:(varsKerDExact wY (171383243 - f.WF) 7:ℚ)*((147913624:ℚ) - H+1) ≤
    (varsKerDExact wY (171383243 - f.WF) 7:ℚ)*(147913624+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (171383243 - f.WF) 7:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((45528068687933:ℚ)/775493380997120000)*N*2500*(147913624+1):=by
   have hpos:(0:ℚ)<((45528068687933:ℚ)/775493380997120000)*N*2500:=by norm_num [N]
   linarith only [t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 171383243 9:ℚ)*(171383243/(wY - 1):ℕ) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((45528068687933:ℚ)/775493380997120000)*N*2500*(147913624+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(147913624+1)<(V:ℚ)*(147913624+1):=by
   have nm:(0:ℚ)<(N:ℚ)*2500:=by norm_num [N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw [mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<147913624+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only [V];push_cast at fin ⊢;nlinarith only [fin]
  have sc:((sourceSize wY 171383243 9 1 147913624 -
    sourceSize wY (171383243 - f.WF) 7 1 (147913624 - H):ℤ):ℚ) =
    (varsKerDExact wY 171383243 9:ℚ)*(147913624+1) - gMoment wY 171383243 9 -
    ((varsKerDExact wY (171383243 - f.WF) 7:ℚ)*((147913624:ℚ) - H+1) -
     gMoment wY (171383243 - f.WF) 7):=by
   unfold sourceSize
   have ht':H≤147913624:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw [sc]
  push_cast at localQ ⊢
  dsimp only [V] at strict;push_cast at strict
  nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:171383243/(wY - 1)≤147913624 - mixed 1 f.F+1:=by
  have hcap:392+171383243/(wY - 1)≤147913624:=by decide
  omega
 have cl:9+2*(50+(6 - 1)*2)≤147913624 - mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 171383243 147913624 2593231 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (fits:Finset I) (lo:(24541:ℚ)/10000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤24731/10000)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector4
namespace Sector5
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[24731/10000, 24947/10000]` (`m = 50, s = 9, d = 2, knee = 6`) -/
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7:=by
 simp only [t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:50≤k):t2RankFee k=rankKerD 48 9:=by
 rw [t2RankFee_eq]
 unfold mult
 rw [if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:50 - 2≤k)]
 have h0:rankKerD 0 7=0:=by decide
 rw [h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k - 1)+864588235*(2*k - 1 - 1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+2500*fit hit 2≤67640000025000+2500*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 51).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤50):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤50
 ·exact bounded k hk
 ·have a1:2*50 - 1≤2*k - 1:=by omega
  have a2:2*50 - 1 - 1≤2*k - 1 - 1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp [fit,h]
  have growth:t2Rhs 50 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 50 le_rfl
  unfold t2Point at h ⊢
  rw [t2_fee_constant k (by omega),← t2_fee_constant 50 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c - 1)*wY+1)+864588235*((c - 2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (45522464307833:ℚ)/775493380997120000+(67640000025000:ℚ)/(2500*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 171337943 2 50 9 c
private theorem t2Endpoints_ok:
  t2Objective (24731/10000)<t2Quotient (24731/10000)∧t2Objective (24947/10000)<t2Quotient (24947/10000):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(24731:ℚ)/10000≤c) (hi:c≤24947/10000)
  (h:T2Profile k S c):
  (45522464307833:ℚ)/775493380997120000+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+2500*fit (decide (i∈S)) 2)) ≤
  (∑ i,(67640000025000+2500*u i)) at pt
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+2500*(S.card:ℚ)*2 ≤
   (N:ℚ)*67640000025000+2500*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+2500*S.card*2 ≤
   N*67640000025000+2500*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i - 1))+864588235*(∑ i,(2*k i - 1 - 1)):=by
  dsimp only [u,t2Rhs]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ)) - (S.card:ℚ)*2≤t2RawLinear c:=by
  rw [eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤864588235)
  linarith only [h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500) ≤
   (67640000025000:ℚ)/(2500*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*67640000025000+2500*t2RawLinear c:=by linarith only [pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only [raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*67640000025000+2500*t2RawLinear c)
  exact clean.trans (by field_simp [nn.ne'];ring_nf;exact le_rfl)
 let t:=(c - 24731/10000)/(24947/10000 - 24731/10000)
 have den:(0:ℚ)<24947/10000 - 24731/10000:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1 - t)*(24731/10000)+t*(24947/10000):=by dsimp [t];field_simp [den.ne'];ring
 have aff:t2Objective c=(1 - t)*t2Objective (24731/10000)+t*t2Objective (24947/10000):=by
  rw [cl];unfold t2Objective t2RawLinear;ring
 have sec:(1 - t)*t2Quotient (24731/10000)+t*t2Quotient (24947/10000)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 171337943 2 50 9 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw [aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only [objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 171337943 9*(171337943/(wY - 1))+N*rankKerD 60 9*(392+9+2*60)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((45522464307833:ℚ)/775493380997120000)*N*2500*147913624:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤392):
  localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
 let μ:=mult 50 2 6 k
 let a:=rankKerD (μ - k) 7
 have μmax:μ≤60:=mult_le 50 2 6 k (by decide)
 have hA:a≤rankKerD 60 9:=
  ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ - k) 7
 have LL:localMoment (μ - k) 7+a*H≤rankKerD 60 9*(392+9+2*60):=by
  have h₁:7+2*(μ - k)+H≤392+9+2*60:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw [Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 9:ℤ) - a:=by
  rw [t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ - k) 7:ℤ)+a*H≤(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 9:=Int.natCast_nonneg _
 change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H)≤_
 unfold localSize
 rw [rf,Nat.cast_sub ht]
 dsimp only [a] at LC ⊢
 simp only [Nat.cast_one,one_mul]
 nlinarith only [LC,nn]
def t2Degree:ℕ:=(2*171337943+9*(2615881 - 2*(wY - 1)))/wY
def t2Height:ℕ:=2*147913624+9*392
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (S:Finset I) (lo:(24731:ℚ)/10000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤24947/10000)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2615881:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw [div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num [wY])
 have wf:f.WF≤2615881:=by exact_mod_cast wfQ
 have ww:f.WF≤171337943:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw [BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 171337943 2 50 9 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw [div_mul_cancel₀ _ pos.ne'])
 have hs:(45522464307833:ℚ)/775493380997120000+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*2500) <
   ((varsKerDExact wY 171337943 9:ℚ) - varsKerDExact wY (171337943 - f.WF) 7)/((N:ℚ)*2500):=by
  change _≤((varsKerDExact wY 171337943 9:ℚ) - varsKerDExact wY (171337943 - f.WF) 7)/((N:ℚ)*50*50) at hQ
  rw [show (N:ℚ)*50*50=(N:ℚ)*2500 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤147913624:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - mixed 1 f.F))) <
   sourceSize wY 171337943 9 1 147913624 - sourceSize wY (171337943 - f.WF) 7 1 (147913624 - mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 171337943 9:ℤ) - varsKerDExact wY (171337943 - f.WF) 7
  have lc:(∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(147913624+1)+(N:ℤ)*(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 147913624 H ht seed)
   simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(147913624+1) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only [hq]
  have gc:(gMoment wY 171337943 9:ℚ)≤(varsKerDExact wY 171337943 9:ℚ)*(171337943/(wY - 1):ℕ):=by
   exact_mod_cast global_cost 171337943 9
  have cof:(varsKerDExact wY (171337943 - f.WF) 7:ℚ)*((147913624:ℚ) - H+1) ≤
    (varsKerDExact wY (171337943 - f.WF) 7:ℚ)*(147913624+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (171337943 - f.WF) 7:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((45522464307833:ℚ)/775493380997120000)*N*2500*(147913624+1):=by
   have hpos:(0:ℚ)<((45522464307833:ℚ)/775493380997120000)*N*2500:=by norm_num [N]
   linarith only [t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 171337943 9:ℚ)*(171337943/(wY - 1):ℕ) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((45522464307833:ℚ)/775493380997120000)*N*2500*(147913624+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(147913624+1)<(V:ℚ)*(147913624+1):=by
   have nm:(0:ℚ)<(N:ℚ)*2500:=by norm_num [N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw [mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<147913624+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only [V];push_cast at fin ⊢;nlinarith only [fin]
  have sc:((sourceSize wY 171337943 9 1 147913624 -
    sourceSize wY (171337943 - f.WF) 7 1 (147913624 - H):ℤ):ℚ) =
    (varsKerDExact wY 171337943 9:ℚ)*(147913624+1) - gMoment wY 171337943 9 -
    ((varsKerDExact wY (171337943 - f.WF) 7:ℚ)*((147913624:ℚ) - H+1) -
     gMoment wY (171337943 - f.WF) 7):=by
   unfold sourceSize
   have ht':H≤147913624:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw [sc]
  push_cast at localQ ⊢
  dsimp only [V] at strict;push_cast at strict
  nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:171337943/(wY - 1)≤147913624 - mixed 1 f.F+1:=by
  have hcap:392+171337943/(wY - 1)≤147913624:=by decide
  omega
 have cl:9+2*(50+(6 - 1)*2)≤147913624 - mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 171337943 147913624 2615881 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (fits:Finset I) (lo:(24731:ℚ)/10000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤24947/10000)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector5
namespace Sector6
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[24947/10000, 25193/10000]` (`m = 50, s = 9, d = 2, knee = 6`) -/
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7:=by
 simp only [t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:50≤k):t2RankFee k=rankKerD 48 9:=by
 rw [t2RankFee_eq]
 unfold mult
 rw [if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:50 - 2≤k)]
 have h0:rankKerD 0 7=0:=by decide
 rw [h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k - 1)+864588235*(2*k - 1 - 1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+2500*fit hit 2≤67640000025000+2500*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 51).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤50):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤50
 ·exact bounded k hk
 ·have a1:2*50 - 1≤2*k - 1:=by omega
  have a2:2*50 - 1 - 1≤2*k - 1 - 1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp [fit,h]
  have growth:t2Rhs 50 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 50 le_rfl
  unfold t2Point at h ⊢
  rw [t2_fee_constant k (by omega),← t2_fee_constant 50 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c - 1)*wY+1)+864588235*((c - 2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (45516081995237:ℚ)/775493380997120000+(67640000025000:ℚ)/(2500*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 171286355 2 50 9 c
private theorem t2Endpoints_ok:
  t2Objective (24947/10000)<t2Quotient (24947/10000)∧t2Objective (25193/10000)<t2Quotient (25193/10000):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(24947:ℚ)/10000≤c) (hi:c≤25193/10000)
  (h:T2Profile k S c):
  (45516081995237:ℚ)/775493380997120000+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+2500*fit (decide (i∈S)) 2)) ≤
  (∑ i,(67640000025000+2500*u i)) at pt
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+2500*(S.card:ℚ)*2 ≤
   (N:ℚ)*67640000025000+2500*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+2500*S.card*2 ≤
   N*67640000025000+2500*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i - 1))+864588235*(∑ i,(2*k i - 1 - 1)):=by
  dsimp only [u,t2Rhs]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ)) - (S.card:ℚ)*2≤t2RawLinear c:=by
  rw [eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤864588235)
  linarith only [h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500) ≤
   (67640000025000:ℚ)/(2500*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*67640000025000+2500*t2RawLinear c:=by linarith only [pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only [raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*67640000025000+2500*t2RawLinear c)
  exact clean.trans (by field_simp [nn.ne'];ring_nf;exact le_rfl)
 let t:=(c - 24947/10000)/(25193/10000 - 24947/10000)
 have den:(0:ℚ)<25193/10000 - 24947/10000:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1 - t)*(24947/10000)+t*(25193/10000):=by dsimp [t];field_simp [den.ne'];ring
 have aff:t2Objective c=(1 - t)*t2Objective (24947/10000)+t*t2Objective (25193/10000):=by
  rw [cl];unfold t2Objective t2RawLinear;ring
 have sec:(1 - t)*t2Quotient (24947/10000)+t*t2Quotient (25193/10000)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 171286355 2 50 9 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw [aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only [objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 171286355 9*(171286355/(wY - 1))+N*rankKerD 60 9*(392+9+2*60)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((45516081995237:ℚ)/775493380997120000)*N*2500*147913624:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤392):
  localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
 let μ:=mult 50 2 6 k
 let a:=rankKerD (μ - k) 7
 have μmax:μ≤60:=mult_le 50 2 6 k (by decide)
 have hA:a≤rankKerD 60 9:=
  ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ - k) 7
 have LL:localMoment (μ - k) 7+a*H≤rankKerD 60 9*(392+9+2*60):=by
  have h₁:7+2*(μ - k)+H≤392+9+2*60:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw [Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 9:ℤ) - a:=by
  rw [t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ - k) 7:ℤ)+a*H≤(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 9:=Int.natCast_nonneg _
 change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H)≤_
 unfold localSize
 rw [rf,Nat.cast_sub ht]
 dsimp only [a] at LC ⊢
 simp only [Nat.cast_one,one_mul]
 nlinarith only [LC,nn]
def t2Degree:ℕ:=(2*171286355+9*(2641675 - 2*(wY - 1)))/wY
def t2Height:ℕ:=2*147913624+9*392
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (S:Finset I) (lo:(24947:ℚ)/10000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤25193/10000)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2641675:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw [div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num [wY])
 have wf:f.WF≤2641675:=by exact_mod_cast wfQ
 have ww:f.WF≤171286355:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw [BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 171286355 2 50 9 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw [div_mul_cancel₀ _ pos.ne'])
 have hs:(45516081995237:ℚ)/775493380997120000+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*2500) <
   ((varsKerDExact wY 171286355 9:ℚ) - varsKerDExact wY (171286355 - f.WF) 7)/((N:ℚ)*2500):=by
  change _≤((varsKerDExact wY 171286355 9:ℚ) - varsKerDExact wY (171286355 - f.WF) 7)/((N:ℚ)*50*50) at hQ
  rw [show (N:ℚ)*50*50=(N:ℚ)*2500 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤147913624:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - mixed 1 f.F))) <
   sourceSize wY 171286355 9 1 147913624 - sourceSize wY (171286355 - f.WF) 7 1 (147913624 - mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 171286355 9:ℤ) - varsKerDExact wY (171286355 - f.WF) 7
  have lc:(∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(147913624+1)+(N:ℤ)*(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 147913624 H ht seed)
   simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(147913624+1) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only [hq]
  have gc:(gMoment wY 171286355 9:ℚ)≤(varsKerDExact wY 171286355 9:ℚ)*(171286355/(wY - 1):ℕ):=by
   exact_mod_cast global_cost 171286355 9
  have cof:(varsKerDExact wY (171286355 - f.WF) 7:ℚ)*((147913624:ℚ) - H+1) ≤
    (varsKerDExact wY (171286355 - f.WF) 7:ℚ)*(147913624+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (171286355 - f.WF) 7:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((45516081995237:ℚ)/775493380997120000)*N*2500*(147913624+1):=by
   have hpos:(0:ℚ)<((45516081995237:ℚ)/775493380997120000)*N*2500:=by norm_num [N]
   linarith only [t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 171286355 9:ℚ)*(171286355/(wY - 1):ℕ) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((45516081995237:ℚ)/775493380997120000)*N*2500*(147913624+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(147913624+1)<(V:ℚ)*(147913624+1):=by
   have nm:(0:ℚ)<(N:ℚ)*2500:=by norm_num [N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw [mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<147913624+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only [V];push_cast at fin ⊢;nlinarith only [fin]
  have sc:((sourceSize wY 171286355 9 1 147913624 -
    sourceSize wY (171286355 - f.WF) 7 1 (147913624 - H):ℤ):ℚ) =
    (varsKerDExact wY 171286355 9:ℚ)*(147913624+1) - gMoment wY 171286355 9 -
    ((varsKerDExact wY (171286355 - f.WF) 7:ℚ)*((147913624:ℚ) - H+1) -
     gMoment wY (171286355 - f.WF) 7):=by
   unfold sourceSize
   have ht':H≤147913624:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw [sc]
  push_cast at localQ ⊢
  dsimp only [V] at strict;push_cast at strict
  nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:171286355/(wY - 1)≤147913624 - mixed 1 f.F+1:=by
  have hcap:392+171286355/(wY - 1)≤147913624:=by decide
  omega
 have cl:9+2*(50+(6 - 1)*2)≤147913624 - mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 171286355 147913624 2641675 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (fits:Finset I) (lo:(24947:ℚ)/10000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤25193/10000)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector6
namespace Sector7
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[25193/10000, 1592/625]` (`m = 50, s = 9, d = 2, knee = 6`) -/
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7:=by
 simp only [t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:50≤k):t2RankFee k=rankKerD 48 9:=by
 rw [t2RankFee_eq]
 unfold mult
 rw [if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:50 - 2≤k)]
 have h0:rankKerD 0 7=0:=by decide
 rw [h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k - 1)+864588235*(2*k - 1 - 1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+2500*fit hit 2≤67640000025000+2500*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 51).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤50):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤50
 ·exact bounded k hk
 ·have a1:2*50 - 1≤2*k - 1:=by omega
  have a2:2*50 - 1 - 1≤2*k - 1 - 1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp [fit,h]
  have growth:t2Rhs 50 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 50 le_rfl
  unfold t2Point at h ⊢
  rw [t2_fee_constant k (by omega),← t2_fee_constant 50 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c - 1)*wY+1)+864588235*((c - 2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (45508843066133:ℚ)/775493380997120000+(67640000025000:ℚ)/(2500*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 171227843 2 50 9 c
private theorem t2Endpoints_ok:
  t2Objective (25193/10000)<t2Quotient (25193/10000)∧t2Objective (1592/625)<t2Quotient (1592/625):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(25193:ℚ)/10000≤c) (hi:c≤1592/625)
  (h:T2Profile k S c):
  (45508843066133:ℚ)/775493380997120000+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+2500*fit (decide (i∈S)) 2)) ≤
  (∑ i,(67640000025000+2500*u i)) at pt
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+2500*(S.card:ℚ)*2 ≤
   (N:ℚ)*67640000025000+2500*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+2500*S.card*2 ≤
   N*67640000025000+2500*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i - 1))+864588235*(∑ i,(2*k i - 1 - 1)):=by
  dsimp only [u,t2Rhs]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ)) - (S.card:ℚ)*2≤t2RawLinear c:=by
  rw [eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤864588235)
  linarith only [h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500) ≤
   (67640000025000:ℚ)/(2500*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*67640000025000+2500*t2RawLinear c:=by linarith only [pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only [raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*67640000025000+2500*t2RawLinear c)
  exact clean.trans (by field_simp [nn.ne'];ring_nf;exact le_rfl)
 let t:=(c - 25193/10000)/(1592/625 - 25193/10000)
 have den:(0:ℚ)<1592/625 - 25193/10000:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1 - t)*(25193/10000)+t*(1592/625):=by dsimp [t];field_simp [den.ne'];ring
 have aff:t2Objective c=(1 - t)*t2Objective (25193/10000)+t*t2Objective (1592/625):=by
  rw [cl];unfold t2Objective t2RawLinear;ring
 have sec:(1 - t)*t2Quotient (25193/10000)+t*t2Quotient (1592/625)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 171227843 2 50 9 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw [aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only [objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 171227843 9*(171227843/(wY - 1))+N*rankKerD 60 9*(392+9+2*60)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((45508843066133:ℚ)/775493380997120000)*N*2500*147913624:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤392):
  localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
 let μ:=mult 50 2 6 k
 let a:=rankKerD (μ - k) 7
 have μmax:μ≤60:=mult_le 50 2 6 k (by decide)
 have hA:a≤rankKerD 60 9:=
  ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ - k) 7
 have LL:localMoment (μ - k) 7+a*H≤rankKerD 60 9*(392+9+2*60):=by
  have h₁:7+2*(μ - k)+H≤392+9+2*60:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw [Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 9:ℤ) - a:=by
  rw [t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ - k) 7:ℤ)+a*H≤(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 9:=Int.natCast_nonneg _
 change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H)≤_
 unfold localSize
 rw [rf,Nat.cast_sub ht]
 dsimp only [a] at LC ⊢
 simp only [Nat.cast_one,one_mul]
 nlinarith only [LC,nn]
def t2Degree:ℕ:=(2*171227843+9*(2670931 - 2*(wY - 1)))/wY
def t2Height:ℕ:=2*147913624+9*392
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (S:Finset I) (lo:(25193:ℚ)/10000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤1592/625)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2670931:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw [div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num [wY])
 have wf:f.WF≤2670931:=by exact_mod_cast wfQ
 have ww:f.WF≤171227843:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw [BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 171227843 2 50 9 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw [div_mul_cancel₀ _ pos.ne'])
 have hs:(45508843066133:ℚ)/775493380997120000+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*2500) <
   ((varsKerDExact wY 171227843 9:ℚ) - varsKerDExact wY (171227843 - f.WF) 7)/((N:ℚ)*2500):=by
  change _≤((varsKerDExact wY 171227843 9:ℚ) - varsKerDExact wY (171227843 - f.WF) 7)/((N:ℚ)*50*50) at hQ
  rw [show (N:ℚ)*50*50=(N:ℚ)*2500 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤147913624:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - mixed 1 f.F))) <
   sourceSize wY 171227843 9 1 147913624 - sourceSize wY (171227843 - f.WF) 7 1 (147913624 - mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 171227843 9:ℤ) - varsKerDExact wY (171227843 - f.WF) 7
  have lc:(∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(147913624+1)+(N:ℤ)*(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 147913624 H ht seed)
   simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(147913624+1) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only [hq]
  have gc:(gMoment wY 171227843 9:ℚ)≤(varsKerDExact wY 171227843 9:ℚ)*(171227843/(wY - 1):ℕ):=by
   exact_mod_cast global_cost 171227843 9
  have cof:(varsKerDExact wY (171227843 - f.WF) 7:ℚ)*((147913624:ℚ) - H+1) ≤
    (varsKerDExact wY (171227843 - f.WF) 7:ℚ)*(147913624+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (171227843 - f.WF) 7:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((45508843066133:ℚ)/775493380997120000)*N*2500*(147913624+1):=by
   have hpos:(0:ℚ)<((45508843066133:ℚ)/775493380997120000)*N*2500:=by norm_num [N]
   linarith only [t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 171227843 9:ℚ)*(171227843/(wY - 1):ℕ) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((45508843066133:ℚ)/775493380997120000)*N*2500*(147913624+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(147913624+1)<(V:ℚ)*(147913624+1):=by
   have nm:(0:ℚ)<(N:ℚ)*2500:=by norm_num [N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw [mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<147913624+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only [V];push_cast at fin ⊢;nlinarith only [fin]
  have sc:((sourceSize wY 171227843 9 1 147913624 -
    sourceSize wY (171227843 - f.WF) 7 1 (147913624 - H):ℤ):ℚ) =
    (varsKerDExact wY 171227843 9:ℚ)*(147913624+1) - gMoment wY 171227843 9 -
    ((varsKerDExact wY (171227843 - f.WF) 7:ℚ)*((147913624:ℚ) - H+1) -
     gMoment wY (171227843 - f.WF) 7):=by
   unfold sourceSize
   have ht':H≤147913624:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw [sc]
  push_cast at localQ ⊢
  dsimp only [V] at strict;push_cast at strict
  nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:171227843/(wY - 1)≤147913624 - mixed 1 f.F+1:=by
  have hcap:392+171227843/(wY - 1)≤147913624:=by decide
  omega
 have cl:9+2*(50+(6 - 1)*2)≤147913624 - mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 171227843 147913624 2670931 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (fits:Finset I) (lo:(25193:ℚ)/10000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤1592/625)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector7
namespace Sector8
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[1592/625, 25787/10000]` (`m = 50, s = 9, d = 2, knee = 6`) -/
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7:=by
 simp only [t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:50≤k):t2RankFee k=rankKerD 48 9:=by
 rw [t2RankFee_eq]
 unfold mult
 rw [if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:50 - 2≤k)]
 have h0:rankKerD 0 7=0:=by decide
 rw [h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k - 1)+864588235*(2*k - 1 - 1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+2500*fit hit 2≤67640000025000+2500*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 51).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤50):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤50
 ·exact bounded k hk
 ·have a1:2*50 - 1≤2*k - 1:=by omega
  have a2:2*50 - 1 - 1≤2*k - 1 - 1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp [fit,h]
  have growth:t2Rhs 50 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 50 le_rfl
  unfold t2Point at h ⊢
  rw [t2_fee_constant k (by omega),← t2_fee_constant 50 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c - 1)*wY+1)+864588235*((c - 2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (45500670321113:ℚ)/775493380997120000+(67640000025000:ℚ)/(2500*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 171161783 2 50 9 c
private theorem t2Endpoints_ok:
  t2Objective (1592/625)<t2Quotient (1592/625)∧t2Objective (25787/10000)<t2Quotient (25787/10000):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(1592:ℚ)/625≤c) (hi:c≤25787/10000)
  (h:T2Profile k S c):
  (45500670321113:ℚ)/775493380997120000+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+2500*fit (decide (i∈S)) 2)) ≤
  (∑ i,(67640000025000+2500*u i)) at pt
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+2500*(S.card:ℚ)*2 ≤
   (N:ℚ)*67640000025000+2500*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+2500*S.card*2 ≤
   N*67640000025000+2500*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i - 1))+864588235*(∑ i,(2*k i - 1 - 1)):=by
  dsimp only [u,t2Rhs]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ)) - (S.card:ℚ)*2≤t2RawLinear c:=by
  rw [eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤864588235)
  linarith only [h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500) ≤
   (67640000025000:ℚ)/(2500*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*67640000025000+2500*t2RawLinear c:=by linarith only [pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only [raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*67640000025000+2500*t2RawLinear c)
  exact clean.trans (by field_simp [nn.ne'];ring_nf;exact le_rfl)
 let t:=(c - 1592/625)/(25787/10000 - 1592/625)
 have den:(0:ℚ)<25787/10000 - 1592/625:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1 - t)*(1592/625)+t*(25787/10000):=by dsimp [t];field_simp [den.ne'];ring
 have aff:t2Objective c=(1 - t)*t2Objective (1592/625)+t*t2Objective (25787/10000):=by
  rw [cl];unfold t2Objective t2RawLinear;ring
 have sec:(1 - t)*t2Quotient (1592/625)+t*t2Quotient (25787/10000)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 171161783 2 50 9 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw [aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only [objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 171161783 9*(171161783/(wY - 1))+N*rankKerD 60 9*(392+9+2*60)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((45500670321113:ℚ)/775493380997120000)*N*2500*147913624:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤392):
  localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
 let μ:=mult 50 2 6 k
 let a:=rankKerD (μ - k) 7
 have μmax:μ≤60:=mult_le 50 2 6 k (by decide)
 have hA:a≤rankKerD 60 9:=
  ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ - k) 7
 have LL:localMoment (μ - k) 7+a*H≤rankKerD 60 9*(392+9+2*60):=by
  have h₁:7+2*(μ - k)+H≤392+9+2*60:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw [Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 9:ℤ) - a:=by
  rw [t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ - k) 7:ℤ)+a*H≤(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 9:=Int.natCast_nonneg _
 change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H)≤_
 unfold localSize
 rw [rf,Nat.cast_sub ht]
 dsimp only [a] at LC ⊢
 simp only [Nat.cast_one,one_mul]
 nlinarith only [LC,nn]
def t2Degree:ℕ:=(2*171161783+9*(2703961 - 2*(wY - 1)))/wY
def t2Height:ℕ:=2*147913624+9*392
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (S:Finset I) (lo:(1592:ℚ)/625≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤25787/10000)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2703961:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw [div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num [wY])
 have wf:f.WF≤2703961:=by exact_mod_cast wfQ
 have ww:f.WF≤171161783:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw [BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 171161783 2 50 9 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw [div_mul_cancel₀ _ pos.ne'])
 have hs:(45500670321113:ℚ)/775493380997120000+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*2500) <
   ((varsKerDExact wY 171161783 9:ℚ) - varsKerDExact wY (171161783 - f.WF) 7)/((N:ℚ)*2500):=by
  change _≤((varsKerDExact wY 171161783 9:ℚ) - varsKerDExact wY (171161783 - f.WF) 7)/((N:ℚ)*50*50) at hQ
  rw [show (N:ℚ)*50*50=(N:ℚ)*2500 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤147913624:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - mixed 1 f.F))) <
   sourceSize wY 171161783 9 1 147913624 - sourceSize wY (171161783 - f.WF) 7 1 (147913624 - mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 171161783 9:ℤ) - varsKerDExact wY (171161783 - f.WF) 7
  have lc:(∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(147913624+1)+(N:ℤ)*(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 147913624 H ht seed)
   simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(147913624+1) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only [hq]
  have gc:(gMoment wY 171161783 9:ℚ)≤(varsKerDExact wY 171161783 9:ℚ)*(171161783/(wY - 1):ℕ):=by
   exact_mod_cast global_cost 171161783 9
  have cof:(varsKerDExact wY (171161783 - f.WF) 7:ℚ)*((147913624:ℚ) - H+1) ≤
    (varsKerDExact wY (171161783 - f.WF) 7:ℚ)*(147913624+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (171161783 - f.WF) 7:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((45500670321113:ℚ)/775493380997120000)*N*2500*(147913624+1):=by
   have hpos:(0:ℚ)<((45500670321113:ℚ)/775493380997120000)*N*2500:=by norm_num [N]
   linarith only [t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 171161783 9:ℚ)*(171161783/(wY - 1):ℕ) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((45500670321113:ℚ)/775493380997120000)*N*2500*(147913624+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(147913624+1)<(V:ℚ)*(147913624+1):=by
   have nm:(0:ℚ)<(N:ℚ)*2500:=by norm_num [N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw [mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<147913624+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only [V];push_cast at fin ⊢;nlinarith only [fin]
  have sc:((sourceSize wY 171161783 9 1 147913624 -
    sourceSize wY (171161783 - f.WF) 7 1 (147913624 - H):ℤ):ℚ) =
    (varsKerDExact wY 171161783 9:ℚ)*(147913624+1) - gMoment wY 171161783 9 -
    ((varsKerDExact wY (171161783 - f.WF) 7:ℚ)*((147913624:ℚ) - H+1) -
     gMoment wY (171161783 - f.WF) 7):=by
   unfold sourceSize
   have ht':H≤147913624:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw [sc]
  push_cast at localQ ⊢
  dsimp only [V] at strict;push_cast at strict
  nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:171161783/(wY - 1)≤147913624 - mixed 1 f.F+1:=by
  have hcap:392+171161783/(wY - 1)≤147913624:=by decide
  omega
 have cl:9+2*(50+(6 - 1)*2)≤147913624 - mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 171161783 147913624 2703961 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (fits:Finset I) (lo:(1592:ℚ)/625≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤25787/10000)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector8
namespace Sector9
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[25787/10000, 13071/5000]` (`m = 50, s = 9, d = 2, knee = 6`) -/
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7:=by
 simp only [t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:50≤k):t2RankFee k=rankKerD 48 9:=by
 rw [t2RankFee_eq]
 unfold mult
 rw [if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:50 - 2≤k)]
 have h0:rankKerD 0 7=0:=by decide
 rw [h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k - 1)+864588235*(2*k - 1 - 1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+2500*fit hit 2≤67640000025000+2500*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 51).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤50):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤50
 ·exact bounded k hk
 ·have a1:2*50 - 1≤2*k - 1:=by omega
  have a2:2*50 - 1 - 1≤2*k - 1 - 1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp [fit,h]
  have growth:t2Rhs 50 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 50 le_rfl
  unfold t2Point at h ⊢
  rw [t2_fee_constant k (by omega),← t2_fee_constant 50 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c - 1)*wY+1)+864588235*((c - 2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (45491459837897:ℚ)/775493380997120000+(67640000025000:ℚ)/(2500*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 171087335 2 50 9 c
private theorem t2Endpoints_ok:
  t2Objective (25787/10000)<t2Quotient (25787/10000)∧t2Objective (13071/5000)<t2Quotient (13071/5000):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(25787:ℚ)/10000≤c) (hi:c≤13071/5000)
  (h:T2Profile k S c):
  (45491459837897:ℚ)/775493380997120000+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+2500*fit (decide (i∈S)) 2)) ≤
  (∑ i,(67640000025000+2500*u i)) at pt
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+2500*(S.card:ℚ)*2 ≤
   (N:ℚ)*67640000025000+2500*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+2500*S.card*2 ≤
   N*67640000025000+2500*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i - 1))+864588235*(∑ i,(2*k i - 1 - 1)):=by
  dsimp only [u,t2Rhs]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ)) - (S.card:ℚ)*2≤t2RawLinear c:=by
  rw [eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤864588235)
  linarith only [h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500) ≤
   (67640000025000:ℚ)/(2500*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*67640000025000+2500*t2RawLinear c:=by linarith only [pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only [raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*67640000025000+2500*t2RawLinear c)
  exact clean.trans (by field_simp [nn.ne'];ring_nf;exact le_rfl)
 let t:=(c - 25787/10000)/(13071/5000 - 25787/10000)
 have den:(0:ℚ)<13071/5000 - 25787/10000:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1 - t)*(25787/10000)+t*(13071/5000):=by dsimp [t];field_simp [den.ne'];ring
 have aff:t2Objective c=(1 - t)*t2Objective (25787/10000)+t*t2Objective (13071/5000):=by
  rw [cl];unfold t2Objective t2RawLinear;ring
 have sec:(1 - t)*t2Quotient (25787/10000)+t*t2Quotient (13071/5000)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 171087335 2 50 9 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw [aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only [objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 171087335 9*(171087335/(wY - 1))+N*rankKerD 60 9*(392+9+2*60)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((45491459837897:ℚ)/775493380997120000)*N*2500*147913624:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤392):
  localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
 let μ:=mult 50 2 6 k
 let a:=rankKerD (μ - k) 7
 have μmax:μ≤60:=mult_le 50 2 6 k (by decide)
 have hA:a≤rankKerD 60 9:=
  ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ - k) 7
 have LL:localMoment (μ - k) 7+a*H≤rankKerD 60 9*(392+9+2*60):=by
  have h₁:7+2*(μ - k)+H≤392+9+2*60:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw [Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 9:ℤ) - a:=by
  rw [t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ - k) 7:ℤ)+a*H≤(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 9:=Int.natCast_nonneg _
 change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H)≤_
 unfold localSize
 rw [rf,Nat.cast_sub ht]
 dsimp only [a] at LC ⊢
 simp only [Nat.cast_one,one_mul]
 nlinarith only [LC,nn]
def t2Degree:ℕ:=(2*171087335+9*(2741185 - 2*(wY - 1)))/wY
def t2Height:ℕ:=2*147913624+9*392
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (S:Finset I) (lo:(25787:ℚ)/10000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤13071/5000)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2741185:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw [div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num [wY])
 have wf:f.WF≤2741185:=by exact_mod_cast wfQ
 have ww:f.WF≤171087335:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw [BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 171087335 2 50 9 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw [div_mul_cancel₀ _ pos.ne'])
 have hs:(45491459837897:ℚ)/775493380997120000+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*2500) <
   ((varsKerDExact wY 171087335 9:ℚ) - varsKerDExact wY (171087335 - f.WF) 7)/((N:ℚ)*2500):=by
  change _≤((varsKerDExact wY 171087335 9:ℚ) - varsKerDExact wY (171087335 - f.WF) 7)/((N:ℚ)*50*50) at hQ
  rw [show (N:ℚ)*50*50=(N:ℚ)*2500 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤147913624:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - mixed 1 f.F))) <
   sourceSize wY 171087335 9 1 147913624 - sourceSize wY (171087335 - f.WF) 7 1 (147913624 - mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 171087335 9:ℤ) - varsKerDExact wY (171087335 - f.WF) 7
  have lc:(∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(147913624+1)+(N:ℤ)*(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 147913624 H ht seed)
   simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 50 2 6 (f.k i)) 9 1 147913624 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147913624 - H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(147913624+1) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only [hq]
  have gc:(gMoment wY 171087335 9:ℚ)≤(varsKerDExact wY 171087335 9:ℚ)*(171087335/(wY - 1):ℕ):=by
   exact_mod_cast global_cost 171087335 9
  have cof:(varsKerDExact wY (171087335 - f.WF) 7:ℚ)*((147913624:ℚ) - H+1) ≤
    (varsKerDExact wY (171087335 - f.WF) 7:ℚ)*(147913624+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (171087335 - f.WF) 7:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((45491459837897:ℚ)/775493380997120000)*N*2500*(147913624+1):=by
   have hpos:(0:ℚ)<((45491459837897:ℚ)/775493380997120000)*N*2500:=by norm_num [N]
   linarith only [t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 171087335 9:ℚ)*(171087335/(wY - 1):ℕ) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((45491459837897:ℚ)/775493380997120000)*N*2500*(147913624+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(147913624+1)<(V:ℚ)*(147913624+1):=by
   have nm:(0:ℚ)<(N:ℚ)*2500:=by norm_num [N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw [mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<147913624+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only [V];push_cast at fin ⊢;nlinarith only [fin]
  have sc:((sourceSize wY 171087335 9 1 147913624 -
    sourceSize wY (171087335 - f.WF) 7 1 (147913624 - H):ℤ):ℚ) =
    (varsKerDExact wY 171087335 9:ℚ)*(147913624+1) - gMoment wY 171087335 9 -
    ((varsKerDExact wY (171087335 - f.WF) 7:ℚ)*((147913624:ℚ) - H+1) -
     gMoment wY (171087335 - f.WF) 7):=by
   unfold sourceSize
   have ht':H≤147913624:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw [sc]
  push_cast at localQ ⊢
  dsimp only [V] at strict;push_cast at strict
  nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:171087335/(wY - 1)≤147913624 - mixed 1 f.F+1:=by
  have hcap:392+171087335/(wY - 1)≤147913624:=by decide
  omega
 have cl:9+2*(50+(6 - 1)*2)≤147913624 - mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 171087335 147913624 2741185 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (fits:Finset I) (lo:(25787:ℚ)/10000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤13071/5000)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector9
namespace Sector10
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[13071/5000, 1327/500]` (`m = 50, s = 9, d = 2, knee = 6`) -/
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7:=by
 simp only [t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:50≤k):t2RankFee k=rankKerD 48 9:=by
 rw [t2RankFee_eq]
 unfold mult
 rw [if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:50 - 2≤k)]
 have h0:rankKerD 0 7=0:=by decide
 rw [h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k - 1)+864588235*(2*k - 1 - 1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+2500*fit hit 2≤67640000025000+2500*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 51).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤50):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤50
 ·exact bounded k hk
 ·have a1:2*50 - 1≤2*k - 1:=by omega
  have a2:2*50 - 1 - 1≤2*k - 1 - 1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp [fit,h]
  have growth:t2Rhs 50 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 50 le_rfl
  unfold t2Point at h ⊢
  rw [t2_fee_constant k (by omega),← t2_fee_constant 50 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c - 1)*wY+1)+864588235*((c - 2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (45481133427341:ℚ)/773154007941120000+(67640000025000:ℚ)/(2500*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 171003867 2 50 9 c
private theorem t2Endpoints_ok:
  t2Objective (13071/5000)<t2Quotient (13071/5000)∧t2Objective (1327/500)<t2Quotient (1327/500):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(13071:ℚ)/5000≤c) (hi:c≤1327/500)
  (h:T2Profile k S c):
  (45481133427341:ℚ)/773154007941120000+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+2500*fit (decide (i∈S)) 2)) ≤
  (∑ i,(67640000025000+2500*u i)) at pt
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+2500*(S.card:ℚ)*2 ≤
   (N:ℚ)*67640000025000+2500*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+2500*S.card*2 ≤
   N*67640000025000+2500*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i - 1))+864588235*(∑ i,(2*k i - 1 - 1)):=by
  dsimp only [u,t2Rhs]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ)) - (S.card:ℚ)*2≤t2RawLinear c:=by
  rw [eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤864588235)
  linarith only [h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500) ≤
   (67640000025000:ℚ)/(2500*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*67640000025000+2500*t2RawLinear c:=by linarith only [pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only [raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*67640000025000+2500*t2RawLinear c)
  exact clean.trans (by field_simp [nn.ne'];ring_nf;exact le_rfl)
 let t:=(c - 13071/5000)/(1327/500 - 13071/5000)
 have den:(0:ℚ)<1327/500 - 13071/5000:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1 - t)*(13071/5000)+t*(1327/500):=by dsimp [t];field_simp [den.ne'];ring
 have aff:t2Objective c=(1 - t)*t2Objective (13071/5000)+t*t2Objective (1327/500):=by
  rw [cl];unfold t2Objective t2RawLinear;ring
 have sec:(1 - t)*t2Quotient (13071/5000)+t*t2Quotient (1327/500)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 171003867 2 50 9 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw [aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only [objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 171003867 9*(171003867/(wY - 1))+N*rankKerD 60 9*(392+9+2*60)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((45481133427341:ℚ)/773154007941120000)*N*2500*147467424:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤392):
  localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
 let μ:=mult 50 2 6 k
 let a:=rankKerD (μ - k) 7
 have μmax:μ≤60:=mult_le 50 2 6 k (by decide)
 have hA:a≤rankKerD 60 9:=
  ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ - k) 7
 have LL:localMoment (μ - k) 7+a*H≤rankKerD 60 9*(392+9+2*60):=by
  have h₁:7+2*(μ - k)+H≤392+9+2*60:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw [Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 9:ℤ) - a:=by
  rw [t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ - k) 7:ℤ)+a*H≤(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 9:=Int.natCast_nonneg _
 change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H)≤_
 unfold localSize
 rw [rf,Nat.cast_sub ht]
 dsimp only [a] at LC ⊢
 simp only [Nat.cast_one,one_mul]
 nlinarith only [LC,nn]
def t2Degree:ℕ:=(2*171003867+9*(2782919 - 2*(wY - 1)))/wY
def t2Height:ℕ:=2*147467424+9*392
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (S:Finset I) (lo:(13071:ℚ)/5000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤1327/500)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2782919:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw [div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num [wY])
 have wf:f.WF≤2782919:=by exact_mod_cast wfQ
 have ww:f.WF≤171003867:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw [BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 171003867 2 50 9 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw [div_mul_cancel₀ _ pos.ne'])
 have hs:(45481133427341:ℚ)/773154007941120000+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*2500) <
   ((varsKerDExact wY 171003867 9:ℚ) - varsKerDExact wY (171003867 - f.WF) 7)/((N:ℚ)*2500):=by
  change _≤((varsKerDExact wY 171003867 9:ℚ) - varsKerDExact wY (171003867 - f.WF) 7)/((N:ℚ)*50*50) at hQ
  rw [show (N:ℚ)*50*50=(N:ℚ)*2500 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤147467424:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147467424 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147467424 - mixed 1 f.F))) <
   sourceSize wY 171003867 9 1 147467424 - sourceSize wY (171003867 - f.WF) 7 1 (147467424 - mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 171003867 9:ℤ) - varsKerDExact wY (171003867 - f.WF) 7
  have lc:(∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147467424 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147467424 - H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(147467424+1)+(N:ℤ)*(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 147467424 H ht seed)
   simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 50 2 6 (f.k i)) 9 1 147467424 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147467424 - H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(147467424+1) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only [hq]
  have gc:(gMoment wY 171003867 9:ℚ)≤(varsKerDExact wY 171003867 9:ℚ)*(171003867/(wY - 1):ℕ):=by
   exact_mod_cast global_cost 171003867 9
  have cof:(varsKerDExact wY (171003867 - f.WF) 7:ℚ)*((147467424:ℚ) - H+1) ≤
    (varsKerDExact wY (171003867 - f.WF) 7:ℚ)*(147467424+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (171003867 - f.WF) 7:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((45481133427341:ℚ)/773154007941120000)*N*2500*(147467424+1):=by
   have hpos:(0:ℚ)<((45481133427341:ℚ)/773154007941120000)*N*2500:=by norm_num [N]
   linarith only [t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 171003867 9:ℚ)*(171003867/(wY - 1):ℕ) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((45481133427341:ℚ)/773154007941120000)*N*2500*(147467424+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(147467424+1)<(V:ℚ)*(147467424+1):=by
   have nm:(0:ℚ)<(N:ℚ)*2500:=by norm_num [N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw [mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<147467424+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only [V];push_cast at fin ⊢;nlinarith only [fin]
  have sc:((sourceSize wY 171003867 9 1 147467424 -
    sourceSize wY (171003867 - f.WF) 7 1 (147467424 - H):ℤ):ℚ) =
    (varsKerDExact wY 171003867 9:ℚ)*(147467424+1) - gMoment wY 171003867 9 -
    ((varsKerDExact wY (171003867 - f.WF) 7:ℚ)*((147467424:ℚ) - H+1) -
     gMoment wY (171003867 - f.WF) 7):=by
   unfold sourceSize
   have ht':H≤147467424:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw [sc]
  push_cast at localQ ⊢
  dsimp only [V] at strict;push_cast at strict
  nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:171003867/(wY - 1)≤147467424 - mixed 1 f.F+1:=by
  have hcap:392+171003867/(wY - 1)≤147467424:=by decide
  omega
 have cl:9+2*(50+(6 - 1)*2)≤147467424 - mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 171003867 147467424 2782919 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (fits:Finset I) (lo:(13071:ℚ)/5000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤1327/500)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector10
namespace Sector11
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[1327/500, 13493/5000]` (`m = 50, s = 9, d = 2, knee = 6`) -/
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7:=by
 simp only [t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:50≤k):t2RankFee k=rankKerD 48 9:=by
 rw [t2RankFee_eq]
 unfold mult
 rw [if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:50 - 2≤k)]
 have h0:rankKerD 0 7=0:=by decide
 rw [h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k - 1)+864588235*(2*k - 1 - 1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+2500*fit hit 2≤67640000025000+2500*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 51).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤50):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤50
 ·exact bounded k hk
 ·have a1:2*50 - 1≤2*k - 1:=by omega
  have a2:2*50 - 1 - 1≤2*k - 1 - 1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp [fit,h]
  have growth:t2Rhs 50 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 50 le_rfl
  unfold t2Point at h ⊢
  rw [t2_fee_constant k (by omega),← t2_fee_constant 50 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c - 1)*wY+1)+864588235*((c - 2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (7567731413713:ℚ)/128859001323520000+(67640000025000:ℚ)/(2500*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 170910335 2 50 9 c
private theorem t2Endpoints_ok:
  t2Objective (1327/500)<t2Quotient (1327/500)∧t2Objective (13493/5000)<t2Quotient (13493/5000):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(1327:ℚ)/500≤c) (hi:c≤13493/5000)
  (h:T2Profile k S c):
  (7567731413713:ℚ)/128859001323520000+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+2500*fit (decide (i∈S)) 2)) ≤
  (∑ i,(67640000025000+2500*u i)) at pt
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+2500*(S.card:ℚ)*2 ≤
   (N:ℚ)*67640000025000+2500*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+2500*S.card*2 ≤
   N*67640000025000+2500*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i - 1))+864588235*(∑ i,(2*k i - 1 - 1)):=by
  dsimp only [u,t2Rhs]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ)) - (S.card:ℚ)*2≤t2RawLinear c:=by
  rw [eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤864588235)
  linarith only [h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500) ≤
   (67640000025000:ℚ)/(2500*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*67640000025000+2500*t2RawLinear c:=by linarith only [pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only [raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*67640000025000+2500*t2RawLinear c)
  exact clean.trans (by field_simp [nn.ne'];ring_nf;exact le_rfl)
 let t:=(c - 1327/500)/(13493/5000 - 1327/500)
 have den:(0:ℚ)<13493/5000 - 1327/500:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1 - t)*(1327/500)+t*(13493/5000):=by dsimp [t];field_simp [den.ne'];ring
 have aff:t2Objective c=(1 - t)*t2Objective (1327/500)+t*t2Objective (13493/5000):=by
  rw [cl];unfold t2Objective t2RawLinear;ring
 have sec:(1 - t)*t2Quotient (1327/500)+t*t2Quotient (13493/5000)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 170910335 2 50 9 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw [aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only [objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 170910335 9*(170910335/(wY - 1))+N*rankKerD 60 9*(392+9+2*60)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((7567731413713:ℚ)/128859001323520000)*N*2500*147467424:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤392):
  localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
 let μ:=mult 50 2 6 k
 let a:=rankKerD (μ - k) 7
 have μmax:μ≤60:=mult_le 50 2 6 k (by decide)
 have hA:a≤rankKerD 60 9:=
  ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ - k) 7
 have LL:localMoment (μ - k) 7+a*H≤rankKerD 60 9*(392+9+2*60):=by
  have h₁:7+2*(μ - k)+H≤392+9+2*60:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw [Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 9:ℤ) - a:=by
  rw [t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ - k) 7:ℤ)+a*H≤(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 9:=Int.natCast_nonneg _
 change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H)≤_
 unfold localSize
 rw [rf,Nat.cast_sub ht]
 dsimp only [a] at LC ⊢
 simp only [Nat.cast_one,one_mul]
 nlinarith only [LC,nn]
def t2Degree:ℕ:=(2*170910335+9*(2829685 - 2*(wY - 1)))/wY
def t2Height:ℕ:=2*147467424+9*392
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (S:Finset I) (lo:(1327:ℚ)/500≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤13493/5000)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2829685:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw [div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num [wY])
 have wf:f.WF≤2829685:=by exact_mod_cast wfQ
 have ww:f.WF≤170910335:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw [BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 170910335 2 50 9 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw [div_mul_cancel₀ _ pos.ne'])
 have hs:(7567731413713:ℚ)/128859001323520000+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*2500) <
   ((varsKerDExact wY 170910335 9:ℚ) - varsKerDExact wY (170910335 - f.WF) 7)/((N:ℚ)*2500):=by
  change _≤((varsKerDExact wY 170910335 9:ℚ) - varsKerDExact wY (170910335 - f.WF) 7)/((N:ℚ)*50*50) at hQ
  rw [show (N:ℚ)*50*50=(N:ℚ)*2500 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤147467424:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147467424 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147467424 - mixed 1 f.F))) <
   sourceSize wY 170910335 9 1 147467424 - sourceSize wY (170910335 - f.WF) 7 1 (147467424 - mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 170910335 9:ℤ) - varsKerDExact wY (170910335 - f.WF) 7
  have lc:(∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147467424 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147467424 - H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(147467424+1)+(N:ℤ)*(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 147467424 H ht seed)
   simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 50 2 6 (f.k i)) 9 1 147467424 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147467424 - H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(147467424+1) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only [hq]
  have gc:(gMoment wY 170910335 9:ℚ)≤(varsKerDExact wY 170910335 9:ℚ)*(170910335/(wY - 1):ℕ):=by
   exact_mod_cast global_cost 170910335 9
  have cof:(varsKerDExact wY (170910335 - f.WF) 7:ℚ)*((147467424:ℚ) - H+1) ≤
    (varsKerDExact wY (170910335 - f.WF) 7:ℚ)*(147467424+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (170910335 - f.WF) 7:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((7567731413713:ℚ)/128859001323520000)*N*2500*(147467424+1):=by
   have hpos:(0:ℚ)<((7567731413713:ℚ)/128859001323520000)*N*2500:=by norm_num [N]
   linarith only [t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 170910335 9:ℚ)*(170910335/(wY - 1):ℕ) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((7567731413713:ℚ)/128859001323520000)*N*2500*(147467424+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(147467424+1)<(V:ℚ)*(147467424+1):=by
   have nm:(0:ℚ)<(N:ℚ)*2500:=by norm_num [N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw [mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<147467424+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only [V];push_cast at fin ⊢;nlinarith only [fin]
  have sc:((sourceSize wY 170910335 9 1 147467424 -
    sourceSize wY (170910335 - f.WF) 7 1 (147467424 - H):ℤ):ℚ) =
    (varsKerDExact wY 170910335 9:ℚ)*(147467424+1) - gMoment wY 170910335 9 -
    ((varsKerDExact wY (170910335 - f.WF) 7:ℚ)*((147467424:ℚ) - H+1) -
     gMoment wY (170910335 - f.WF) 7):=by
   unfold sourceSize
   have ht':H≤147467424:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw [sc]
  push_cast at localQ ⊢
  dsimp only [V] at strict;push_cast at strict
  nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:170910335/(wY - 1)≤147467424 - mixed 1 f.F+1:=by
  have hcap:392+170910335/(wY - 1)≤147467424:=by decide
  omega
 have cl:9+2*(50+(6 - 1)*2)≤147467424 - mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 170910335 147467424 2829685 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (fits:Finset I) (lo:(1327:ℚ)/500≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤13493/5000)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector11
namespace Sector12
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[13493/5000, 13749/5000]` (`m = 50, s = 9, d = 2, knee = 6`) -/
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7:=by
 simp only [t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:50≤k):t2RankFee k=rankKerD 48 9:=by
 rw [t2RankFee_eq]
 unfold mult
 rw [if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:50 - 2≤k)]
 have h0:rankKerD 0 7=0:=by decide
 rw [h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k - 1)+864588235*(2*k - 1 - 1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+2500*fit hit 2≤67640000025000+2500*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 51).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤50):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤50
 ·exact bounded k hk
 ·have a1:2*50 - 1≤2*k - 1:=by omega
  have a2:2*50 - 1 - 1≤2*k - 1 - 1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp [fit,h]
  have growth:t2Rhs 50 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 50 le_rfl
  unfold t2Point at h ⊢
  rw [t2_fee_constant k (by omega),← t2_fee_constant 50 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c - 1)*wY+1)+864588235*((c - 2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (7565545493821:ℚ)/128859001323520000+(67640000025000:ℚ)/(2500*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 170802961 2 50 9 c
private theorem t2Endpoints_ok:
  t2Objective (13493/5000)<t2Quotient (13493/5000)∧t2Objective (13749/5000)<t2Quotient (13749/5000):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(13493:ℚ)/5000≤c) (hi:c≤13749/5000)
  (h:T2Profile k S c):
  (7565545493821:ℚ)/128859001323520000+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+2500*fit (decide (i∈S)) 2)) ≤
  (∑ i,(67640000025000+2500*u i)) at pt
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+2500*(S.card:ℚ)*2 ≤
   (N:ℚ)*67640000025000+2500*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+2500*S.card*2 ≤
   N*67640000025000+2500*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i - 1))+864588235*(∑ i,(2*k i - 1 - 1)):=by
  dsimp only [u,t2Rhs]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ)) - (S.card:ℚ)*2≤t2RawLinear c:=by
  rw [eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤864588235)
  linarith only [h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500) ≤
   (67640000025000:ℚ)/(2500*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*67640000025000+2500*t2RawLinear c:=by linarith only [pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only [raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*67640000025000+2500*t2RawLinear c)
  exact clean.trans (by field_simp [nn.ne'];ring_nf;exact le_rfl)
 let t:=(c - 13493/5000)/(13749/5000 - 13493/5000)
 have den:(0:ℚ)<13749/5000 - 13493/5000:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1 - t)*(13493/5000)+t*(13749/5000):=by dsimp [t];field_simp [den.ne'];ring
 have aff:t2Objective c=(1 - t)*t2Objective (13493/5000)+t*t2Objective (13749/5000):=by
  rw [cl];unfold t2Objective t2RawLinear;ring
 have sec:(1 - t)*t2Quotient (13493/5000)+t*t2Quotient (13749/5000)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 170802961 2 50 9 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw [aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only [objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 170802961 9*(170802961/(wY - 1))+N*rankKerD 60 9*(392+9+2*60)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((7565545493821:ℚ)/128859001323520000)*N*2500*147467424:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤392):
  localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
 let μ:=mult 50 2 6 k
 let a:=rankKerD (μ - k) 7
 have μmax:μ≤60:=mult_le 50 2 6 k (by decide)
 have hA:a≤rankKerD 60 9:=
  ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ - k) 7
 have LL:localMoment (μ - k) 7+a*H≤rankKerD 60 9*(392+9+2*60):=by
  have h₁:7+2*(μ - k)+H≤392+9+2*60:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw [Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 9:ℤ) - a:=by
  rw [t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ - k) 7:ℤ)+a*H≤(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 9:=Int.natCast_nonneg _
 change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H)≤_
 unfold localSize
 rw [rf,Nat.cast_sub ht]
 dsimp only [a] at LC ⊢
 simp only [Nat.cast_one,one_mul]
 nlinarith only [LC,nn]
def t2Degree:ℕ:=(2*170802961+9*(2883372 - 2*(wY - 1)))/wY
def t2Height:ℕ:=2*147467424+9*392
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (S:Finset I) (lo:(13493:ℚ)/5000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤13749/5000)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2883372:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw [div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num [wY])
 have wf:f.WF≤2883372:=by exact_mod_cast wfQ
 have ww:f.WF≤170802961:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw [BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 170802961 2 50 9 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw [div_mul_cancel₀ _ pos.ne'])
 have hs:(7565545493821:ℚ)/128859001323520000+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*2500) <
   ((varsKerDExact wY 170802961 9:ℚ) - varsKerDExact wY (170802961 - f.WF) 7)/((N:ℚ)*2500):=by
  change _≤((varsKerDExact wY 170802961 9:ℚ) - varsKerDExact wY (170802961 - f.WF) 7)/((N:ℚ)*50*50) at hQ
  rw [show (N:ℚ)*50*50=(N:ℚ)*2500 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤147467424:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147467424 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147467424 - mixed 1 f.F))) <
   sourceSize wY 170802961 9 1 147467424 - sourceSize wY (170802961 - f.WF) 7 1 (147467424 - mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 170802961 9:ℤ) - varsKerDExact wY (170802961 - f.WF) 7
  have lc:(∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147467424 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147467424 - H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(147467424+1)+(N:ℤ)*(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 147467424 H ht seed)
   simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 50 2 6 (f.k i)) 9 1 147467424 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147467424 - H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(147467424+1) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only [hq]
  have gc:(gMoment wY 170802961 9:ℚ)≤(varsKerDExact wY 170802961 9:ℚ)*(170802961/(wY - 1):ℕ):=by
   exact_mod_cast global_cost 170802961 9
  have cof:(varsKerDExact wY (170802961 - f.WF) 7:ℚ)*((147467424:ℚ) - H+1) ≤
    (varsKerDExact wY (170802961 - f.WF) 7:ℚ)*(147467424+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (170802961 - f.WF) 7:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((7565545493821:ℚ)/128859001323520000)*N*2500*(147467424+1):=by
   have hpos:(0:ℚ)<((7565545493821:ℚ)/128859001323520000)*N*2500:=by norm_num [N]
   linarith only [t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 170802961 9:ℚ)*(170802961/(wY - 1):ℕ) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((7565545493821:ℚ)/128859001323520000)*N*2500*(147467424+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(147467424+1)<(V:ℚ)*(147467424+1):=by
   have nm:(0:ℚ)<(N:ℚ)*2500:=by norm_num [N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw [mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<147467424+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only [V];push_cast at fin ⊢;nlinarith only [fin]
  have sc:((sourceSize wY 170802961 9 1 147467424 -
    sourceSize wY (170802961 - f.WF) 7 1 (147467424 - H):ℤ):ℚ) =
    (varsKerDExact wY 170802961 9:ℚ)*(147467424+1) - gMoment wY 170802961 9 -
    ((varsKerDExact wY (170802961 - f.WF) 7:ℚ)*((147467424:ℚ) - H+1) -
     gMoment wY (170802961 - f.WF) 7):=by
   unfold sourceSize
   have ht':H≤147467424:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw [sc]
  push_cast at localQ ⊢
  dsimp only [V] at strict;push_cast at strict
  nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:170802961/(wY - 1)≤147467424 - mixed 1 f.F+1:=by
  have hcap:392+170802961/(wY - 1)≤147467424:=by decide
  omega
 have cl:9+2*(50+(6 - 1)*2)≤147467424 - mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 170802961 147467424 2883372 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (fits:Finset I) (lo:(13493:ℚ)/5000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤13749/5000)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector12
namespace Sector13
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[13749/5000, 277/100]` (`m = 50, s = 9, d = 2, knee = 6`) -/
def t2RankFee (k:ℕ):ℕ:=
 rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7
theorem t2RankFee_eq (k:ℕ):
  t2RankFee k=rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7:=by
 simp only [t2RankFee,rankKerDFast_eq]
private theorem t2_fee_constant (k:ℕ) (h:50≤k):t2RankFee k=rankKerD 48 9:=by
 rw [t2RankFee_eq]
 unfold mult
 rw [if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:50 - 2≤k)]
 have h0:rankKerD 0 7=0:=by decide
 rw [h0,Nat.sub_zero]
def t2Rhs (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k - 1)+864588235*(2*k - 1 - 1)
def t2Point (k:ℕ) (hit:Bool):Prop:=
 10000000000*t2RankFee k+2500*fit hit 2≤67640000025000+2500*t2Rhs k hit
instance (k:ℕ) (hit:Bool):Decidable (t2Point k hit):=
 inferInstanceAs (Decidable (_≤_))
def checkT2Points:Bool:=
 (List.range 51).all fun k=> decide (t2Point k false) && decide (t2Point k true)
private theorem t2Points_ok:checkT2Points=true:=by decide +kernel
private theorem t2_point_sound (k:ℕ) (hit:Bool):t2Point k hit:=by
 have bounded (a:ℕ) (ha:a≤50):t2Point a hit:=by
  have h:=(List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤50
 ·exact bounded k hk
 ·have a1:2*50 - 1≤2*k - 1:=by omega
  have a2:2*50 - 1 - 1≤2*k - 1 - 1:=by omega
  have fit_mono {a b:ℕ} (h:a≤b):fit hit a≤fit hit b:=by cases hit<;>simp [fit,h]
  have growth:t2Rhs 50 hit≤t2Rhs k hit:=by
   unfold t2Rhs
   gcongr
   exact fit_mono a1
  have h:=bounded 50 le_rfl
  unfold t2Point at h ⊢
  rw [t2_fee_constant k (by omega),← t2_fee_constant 50 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def t2RawLinear (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c - 1)*wY+1)+864588235*((c - 2)*wY+1)
def t2Objective (c:ℚ):ℚ:=
 (302587323529:ℚ)/5154360052940800+(67640000025000:ℚ)/(2500*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 170760599 2 50 9 c
private theorem t2Endpoints_ok:
  t2Objective (13749/5000)<t2Quotient (13749/5000)∧t2Objective (277/100)<t2Quotient (277/100):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(13749:ℚ)/5000≤c) (hi:c≤277/100)
  (h:T2Profile k S c):
  (302587323529:ℚ)/5154360052940800+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500)<t2Quotient c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> t2_point_sound (k i) (decide (i∈S)))
 change (∑ i,(10000000000*t2RankFee (k i)+2500*fit (decide (i∈S)) 2)) ≤
  (∑ i,(67640000025000+2500*u i)) at pt
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ))+2500*(S.card:ℚ)*2 ≤
   (N:ℚ)*67640000025000+2500*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,t2RankFee (k i))+2500*S.card*2 ≤
   N*67640000025000+2500*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i - 1))+864588235*(∑ i,(2*k i - 1 - 1)):=by
  dsimp only [u,t2Rhs]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ)) - (S.card:ℚ)*2≤t2RawLinear c:=by
  rw [eq];unfold t2RawLinear
  have count:(A:ℚ)≤S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)≤2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)≤2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)≤864588235)
  linarith only [h0,h1,h2]
 have un:(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*2500) ≤
   (67640000025000:ℚ)/(2500*10000000000)+t2RawLinear c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(t2RankFee (k i):ℚ)) ≤
    (N:ℚ)*67640000025000+2500*t2RawLinear c:=by linarith only [pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only [raw]:
   (∑ i,(t2RankFee (k i):ℚ))*10000000000≤(N:ℚ)*67640000025000+2500*t2RawLinear c)
  exact clean.trans (by field_simp [nn.ne'];ring_nf;exact le_rfl)
 let t:=(c - 13749/5000)/(277/100 - 13749/5000)
 have den:(0:ℚ)<277/100 - 13749/5000:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1 - t)*(13749/5000)+t*(277/100):=by dsimp [t];field_simp [den.ne'];ring
 have aff:t2Objective c=(1 - t)*t2Objective (13749/5000)+t*t2Objective (277/100):=by
  rw [cl];unfold t2Objective t2RawLinear;ring
 have sec:(1 - t)*t2Quotient (13749/5000)+t*t2Quotient (277/100)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 170760599 2 50 9 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw [aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only [objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 170760599 9*(170760599/(wY - 1))+N*rankKerD 60 9*(392+9+2*60)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((302587323529:ℚ)/5154360052940800)*N*2500*147467424:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤392):
  localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
 let μ:=mult 50 2 6 k
 let a:=rankKerD (μ - k) 7
 have μmax:μ≤60:=mult_le 50 2 6 k (by decide)
 have hA:a≤rankKerD 60 9:=
  ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ - k) 7
 have LL:localMoment (μ - k) 7+a*H≤rankKerD 60 9*(392+9+2*60):=by
  have h₁:7+2*(μ - k)+H≤392+9+2*60:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw [Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 9:ℤ) - a:=by
  rw [t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ - k) 7:ℤ)+a*H≤(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 9:=Int.natCast_nonneg _
 change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H)≤_
 unfold localSize
 rw [rf,Nat.cast_sub ht]
 dsimp only [a] at LC ⊢
 simp only [Nat.cast_one,one_mul]
 nlinarith only [LC,nn]
def t2Degree:ℕ:=(2*170760599+9*(2904553 - 2*(wY - 1)))/wY
def t2Height:ℕ:=2*147467424+9*392
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (S:Finset I) (lo:(13749:ℚ)/5000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤277/100)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2904553:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw [div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num [wY])
 have wf:f.WF≤2904553:=by exact_mod_cast wfQ
 have ww:f.WF≤170760599:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw [BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 170760599 2 50 9 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw [div_mul_cancel₀ _ pos.ne'])
 have hs:(302587323529:ℚ)/5154360052940800+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*2500) <
   ((varsKerDExact wY 170760599 9:ℚ) - varsKerDExact wY (170760599 - f.WF) 7)/((N:ℚ)*2500):=by
  change _≤((varsKerDExact wY 170760599 9:ℚ) - varsKerDExact wY (170760599 - f.WF) 7)/((N:ℚ)*50*50) at hQ
  rw [show (N:ℚ)*50*50=(N:ℚ)*2500 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤147467424:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147467424 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147467424 - mixed 1 f.F))) <
   sourceSize wY 170760599 9 1 147467424 - sourceSize wY (170760599 - f.WF) 7 1 (147467424 - mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 170760599 9:ℤ) - varsKerDExact wY (170760599 - f.WF) 7
  have lc:(∑ i,(localSize (mult 50 2 6 (f.k i)) 9 1 147467424 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147467424 - H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(147467424+1)+(N:ℤ)*(rankKerD 60 9:ℤ)*((392+9+2*60:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 147467424 H ht seed)
   simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 50 2 6 (f.k i)) 9 1 147467424 -
    localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (147467424 - H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(147467424+1) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only [hq]
  have gc:(gMoment wY 170760599 9:ℚ)≤(varsKerDExact wY 170760599 9:ℚ)*(170760599/(wY - 1):ℕ):=by
   exact_mod_cast global_cost 170760599 9
  have cof:(varsKerDExact wY (170760599 - f.WF) 7:ℚ)*((147467424:ℚ) - H+1) ≤
    (varsKerDExact wY (170760599 - f.WF) 7:ℚ)*(147467424+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (170760599 - f.WF) 7:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((302587323529:ℚ)/5154360052940800)*N*2500*(147467424+1):=by
   have hpos:(0:ℚ)<((302587323529:ℚ)/5154360052940800)*N*2500:=by norm_num [N]
   linarith only [t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 170760599 9:ℚ)*(170760599/(wY - 1):ℕ) +
    (N:ℚ)*(rankKerD 60 9:ℚ)*((392+9+2*60:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((302587323529:ℚ)/5154360052940800)*N*2500*(147467424+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(147467424+1)<(V:ℚ)*(147467424+1):=by
   have nm:(0:ℚ)<(N:ℚ)*2500:=by norm_num [N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw [mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<147467424+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only [V];push_cast at fin ⊢;nlinarith only [fin]
  have sc:((sourceSize wY 170760599 9 1 147467424 -
    sourceSize wY (170760599 - f.WF) 7 1 (147467424 - H):ℤ):ℚ) =
    (varsKerDExact wY 170760599 9:ℚ)*(147467424+1) - gMoment wY 170760599 9 -
    ((varsKerDExact wY (170760599 - f.WF) 7:ℚ)*((147467424:ℚ) - H+1) -
     gMoment wY (170760599 - f.WF) 7):=by
   unfold sourceSize
   have ht':H≤147467424:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw [sc]
  push_cast at localQ ⊢
  dsimp only [V] at strict;push_cast at strict
  nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:170760599/(wY - 1)≤147467424 - mixed 1 f.F+1:=by
  have hcap:392+170760599/(wY - 1)≤147467424:=by decide
  omega
 have cl:9+2*(50+(6 - 1)*2)≤147467424 - mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 170760599 147467424 2904553 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (fits:Finset I) (lo:(13749:ℚ)/5000≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤277/100)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=from_t2_recovery f seed fits lo hi geom
 apply le_trans _ t2Priced.1
 exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
end Sector13
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤392)
  (fits:Finset I) (lo:(23:ℚ)/10≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤277/100)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
 rcases le_total ((f.WF:ℚ)/wY) (12/5) with cut0 | cut0
 ·exact Sector0.labels_of_t2_recovery f seed fits lo cut0 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (6057/2500) with cut1 | cut1
 ·exact Sector1.labels_of_t2_recovery f seed fits cut0 cut1 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (12187/5000) with cut2 | cut2
 ·exact Sector2.labels_of_t2_recovery f seed fits cut1 cut2 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (24541/10000) with cut3 | cut3
 ·exact Sector3.labels_of_t2_recovery f seed fits cut2 cut3 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (24731/10000) with cut4 | cut4
 ·exact Sector4.labels_of_t2_recovery f seed fits cut3 cut4 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (24947/10000) with cut5 | cut5
 ·exact Sector5.labels_of_t2_recovery f seed fits cut4 cut5 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (25193/10000) with cut6 | cut6
 ·exact Sector6.labels_of_t2_recovery f seed fits cut5 cut6 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (1592/625) with cut7 | cut7
 ·exact Sector7.labels_of_t2_recovery f seed fits cut6 cut7 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (25787/10000) with cut8 | cut8
 ·exact Sector8.labels_of_t2_recovery f seed fits cut7 cut8 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (13071/5000) with cut9 | cut9
 ·exact Sector9.labels_of_t2_recovery f seed fits cut8 cut9 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (1327/500) with cut10 | cut10
 ·exact Sector10.labels_of_t2_recovery f seed fits cut9 cut10 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (13493/5000) with cut11 | cut11
 ·exact Sector11.labels_of_t2_recovery f seed fits cut10 cut11 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (13749/5000) with cut12 | cut12
 ·exact Sector12.labels_of_t2_recovery f seed fits cut11 cut12 geom S P Az deg many matchP onF nonzero bad
 exact Sector13.labels_of_t2_recovery f seed fits cut12 hi geom S P Az deg many matchP onF nonzero bad
