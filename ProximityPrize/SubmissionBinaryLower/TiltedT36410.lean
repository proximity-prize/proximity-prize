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
 rankKerDFast (mult 40 d knee k) 8-rankKerDFast (mult 40 d knee k-k) 6
theorem rankFee_eq (d knee k:ℕ):
  rankFee d knee k=rankKerD (mult 40 d knee k) 8-rankKerD (mult 40 d knee k-k) 6:=by
 simp only[rankFee,rankKerDFast_eq]
def fit (hit:Bool) (a:ℕ):=if hit then a else 0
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
 (d2=10∧dg=4∧d1=9∧ds=12∧mode=0) ∨
 (d2=4∧dg=4∧d1=6∧ds=7∧mode=0) ∨
 (d2=8∧dg=6∧d1=10∧ds=11∧mode=0) ∨
 (d2=10∧dg=8∧d1=12∧ds=13∧mode=0) ∨
 (d2=10∧dg=10∧d1=11∧ds=12∧mode=1)
def rfOrder (p:Plan) (k r:ℕ):ℕ:=
 if p.ds+3≤k then 2*p.dg*k+p.ds*r-p.ds*p.dg
 else t3Vrf0Ord p.mode p.dg p.ds k r
private theorem shape_bounds (p:Plan) (shape:Shape p.d2 p.dg p.d1 p.ds p.mode):
  (0<p.dg∧p.dg≤10∧2*(p.dg/2)=p.dg) ∧
  (0<p.ds∧p.ds≤13)∧p.mode≠3∧p.dg≤p.d2∧p.dg≤p.d1:=by
 rcases shape with ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ | ⟨h2,hg,h1,hs,hm⟩ <;>
  rw[h2,hg,h1,hs,hm]<;>decide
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
 varsKerDExact wY p.W 8*(p.W/(wY-1))+N*rankKerD (40+(p.knee-1)*p.d) 8*(457+8+2*(40+(p.knee-1)*p.d))
def degree (p:Plan):ℕ:=(2*p.W+8*(p.WFhi-2*(wY-1)))/wY
def height (p:Plan):ℕ:=2*p.T+8*457
structure Valid (p:Plan):Prop where
 span:p.lo< p.hi
 dcap:p.d≤40
 knee:2≤p.knee∧p.knee≤40
 shape:Shape p.d2 p.dg p.d1 p.ds p.mode
 scale:0< p.scale
 positive:0< p.delta
 upper:p.hi*wY≤ p.WFhi
 space:p.WFhi≤ p.W
 globalCap:p.W/(wY-1)+457≤ p.T
 localCap:8+2*(40+(p.knee-1)*p.d)+457≤ p.T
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
private theorem fee (d knee k T H:ℕ) (hd:d≤40) (ht:H≤ T) (hh:H≤457):
  localSize (mult 40 d knee k) 8 1 T-localSize (mult 40 d knee k-k) 6 1 (T-H) ≤
   (rankFee d knee k:ℤ)*(T+1)+(rankKerD (40+(knee-1)*d) 8:ℤ)*((457+8+2*(40+(knee-1)*d):ℕ):ℤ):=by
 let μ:=mult 40 d knee k
 let a:=rankKerD (μ-k) 6
 have μmax:μ≤40+(knee-1)*d:=mult_le 40 d knee k hd
 have A:a≤ rankKerD (40+(knee-1)*d) 8:=
  (rank_aux μ k).trans (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H≤ rankKerD (40+(knee-1)*d) 8*(457+8+2*(40+(knee-1)*d)):=by
  have h₁:6+2*(μ-k)+H≤457+8+2*(40+(knee-1)*d):=by omega
  have h₂:=Nat.mul_le_mul A h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have e:(rankFee d knee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[rankFee_eq]
  exact Nat.cast_sub (rank_aux μ k)
 have LC:(localMoment (μ-k) 6:ℤ)+a*H≤
   (rankKerD (40+(knee-1)*d) 8:ℤ)*((457+8+2*(40+(knee-1)*d):ℕ):ℤ):=by exact_mod_cast LL
 have nn:(0:ℤ)≤ localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
 unfold localSize
 rw[e,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
theorem graded {E:Type*} [Fintype E] (n:Fintype.card E=N) (p:Plan) (ok:Valid p)
  (WF H:ℕ) (ht:H≤ p.T) (hh:H≤457) (k:E→ℕ)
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
   (∑ i,(rankFee p.d p.knee (k i):ℚ))*(p.T+1)+(N:ℚ)*(rankKerD (40+(p.knee-1)*p.d) 8:ℚ)*((457+8+2*(40+(p.knee-1)*p.d):ℕ):ℚ):=by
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
theorem from_plan {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤457)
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
  {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤457)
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
def plan0_0:Plan:=⟨(8388598/1048575),(136105007/16777200),2,5,6,6,7,8,0,124025515,8506563,171637772,10000000000,45098571428800,(6266983874169/143980198730137600),⟨908482143,153125000,295982143,0,771093750,1791940529,0,17857143⟩⟩
theorem plan0_0_valid:Valid plan0_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_0_cover:Covers 6 6 7 8 0 (8388598/1048575) (136105007/16777200):=
  cover_leaf plan0_0 plan0_0_valid (by unfold Priced;decide +kernel)
def plan0_1:Plan:=⟨(136105007/16777200),(22998741/2796200),2,9,6,6,7,8,0,147439201,8624528,147748448,10000000000,61612857254400,(227389037057/3098509532200960),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem plan0_1_valid:Valid plan0_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_1_cover:Covers 6 6 7 8 0 (136105007/16777200) (22998741/2796200):=
  cover_leaf plan0_1 plan0_1_valid (by unfold Priced;decide +kernel)
def plan0_2:Plan:=⟨(22998741/2796200),(27975977/3355440),2,9,6,6,7,8,0,147203271,8742493,147748448,10000000000,61612857254400,(1818148640371/24788076257607680),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem plan0_2_valid:Valid plan0_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_2_cover:Covers 6 6 7 8 0 (22998741/2796200) (27975977/3355440):=
  cover_leaf plan0_2 plan0_2_valid (by unfold Priced;decide +kernel)
def plan0_3L:Plan:=⟨(27975977/3355440),(93882403/11184800),2,9,6,6,7,8,0,147085305,8801476,147748448,10000000000,61612857254400,(454416702061/6197019064401920),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem plan0_3L_valid:Valid plan0_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_3L_cover:Covers 6 6 7 8 0 (27975977/3355440) (93882403/11184800):=
  cover_leaf plan0_3L plan0_3L_valid (by unfold Priced;decide +kernel)
def plan0_3R:Plan:=⟨(93882403/11184800),(35441831/4194300),2,9,6,6,7,8,0,146967341,8860458,147748448,10000000000,61612857254400,(908592492143/12394038128803840),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem plan0_3R_valid:Valid plan0_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_3R_cover:Covers 6 6 7 8 0 (93882403/11184800) (35441831/4194300):=
  cover_leaf plan0_3R plan0_3R_valid (by unfold Priced;decide +kernel)
theorem plan0_3_cover:Covers 6 6 7 8 0 (27975977/3355440) (35441831/4194300):=
  join plan0_3L_cover plan0_3R_cover
def plan0_4L:Plan:=⟨(35441831/4194300),(285422087/33554400),2,9,6,6,7,8,0,146849375,8919441,147302746,10000000000,61612857369600,(1816703152159/24713299870351360),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_4L_valid:Valid plan0_4L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_4L_cover:Covers 6 6 7 8 0 (35441831/4194300) (285422087/33554400):=
  cover_leaf plan0_4L plan0_4L_valid (by unfold Priced;decide +kernel)
def plan0_4R:Plan:=⟨(285422087/33554400),(47884921/5592400),2,9,6,6,7,8,0,146731411,8978423,147302746,10000000000,61612857369600,(36282819792761/494265997407027200),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_4R_valid:Valid plan0_4R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_4R_cover:Covers 6 6 7 8 0 (285422087/33554400) (47884921/5592400):=
  cover_leaf plan0_4R plan0_4R_valid (by unfold Priced;decide +kernel)
theorem plan0_4_cover:Covers 6 6 7 8 0 (35441831/4194300) (47884921/5592400):=
  join plan0_4L_cover plan0_4R_cover
def plan0_5L:Plan:=⟨(47884921/5592400),(57839393/6710880),2,9,6,6,7,8,0,146613445,9037406,147302746,10000000000,61612857369600,(7254665154223/98853199481405440),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_5L_valid:Valid plan0_5L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_5L_cover:Covers 6 6 7 8 0 (47884921/5592400) (57839393/6710880):=
  cover_leaf plan0_5L plan0_5L_valid (by unfold Priced;decide +kernel)
def plan0_5R:Plan:=⟨(57839393/6710880),(72771101/8388600),2,9,6,6,7,8,0,146495481,9096388,147302746,10000000000,61612857369600,(36263831910431/494265997407027200),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_5R_valid:Valid plan0_5R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_5R_cover:Covers 6 6 7 8 0 (57839393/6710880) (72771101/8388600):=
  cover_leaf plan0_5R plan0_5R_valid (by unfold Priced;decide +kernel)
theorem plan0_5_cover:Covers 6 6 7 8 0 (47884921/5592400) (72771101/8388600):=
  join plan0_5L_cover plan0_5R_cover
def plan0_6L:Plan:=⟨(72771101/8388600),(97657281/11184800),2,9,6,6,7,8,0,146377515,9155371,146859724,10000000000,61612857369600,(7250867577757/98555892449935360),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_6L_valid:Valid plan0_6L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_6L_cover:Covers 6 6 7 8 0 (72771101/8388600) (97657281/11184800):=
  cover_leaf plan0_6L plan0_6L_valid (by unfold Priced;decide +kernel)
def plan0_6R:Plan:=⟨(97657281/11184800),(147429641/16777200),2,9,6,6,7,8,0,146259551,9214353,146859724,10000000000,61612857369600,(36244844028101/492779462249676800),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_6R_valid:Valid plan0_6R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_6R_cover:Covers 6 6 7 8 0 (97657281/11184800) (147429641/16777200):=
  cover_leaf plan0_6R plan0_6R_valid (by unfold Priced;decide +kernel)
theorem plan0_6_cover:Covers 6 6 7 8 0 (72771101/8388600) (147429641/16777200):=
  join plan0_6L_cover plan0_6R_cover
def plan0_7L:Plan:=⟨(147429641/16777200),(296746721/33554400),2,9,6,6,7,8,0,146141585,9273336,146859724,10000000000,61612857369600,(7247070001291/98555892449935360),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_7L_valid:Valid plan0_7L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_7L_cover:Covers 6 6 7 8 0 (147429641/16777200) (296746721/33554400):=
  cover_leaf plan0_7L plan0_7L_valid (by unfold Priced;decide +kernel)
def plan0_7R:Plan:=⟨(296746721/33554400),(89/10),2,9,6,6,7,8,0,146023621,9332318,146859724,10000000000,61612857369600,(36225856145771/492779462249676800),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_7R_valid:Valid plan0_7R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_7R_cover:Covers 6 6 7 8 0 (296746721/33554400) (89/10):=
  cover_leaf plan0_7R plan0_7R_valid (by unfold Priced;decide +kernel)
theorem plan0_7_cover:Covers 6 6 7 8 0 (147429641/16777200) (89/10):=
  join plan0_7L_cover plan0_7R_cover
theorem cover0:Covers 6 6 7 8 0 (8388598/1048575) (89/10):=(join (join (join plan0_0_cover plan0_1_cover) (join plan0_2_cover plan0_3_cover)) (join (join plan0_4_cover plan0_5_cover) (join plan0_6_cover plan0_7_cover)))
def plan1_0:Plan:=⟨(11534323/1048575),(31107721/2796200),2,5,8,4,10,11,0,117707849,11665396,164691144,10000000000,46480333358400,(306925047287/6907647240437760),⟨426250000,0,71041667,0,2427291667,2427291667,0,6458333⟩⟩
theorem plan1_0_valid:Valid plan1_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_0_cover:Covers 8 4 10 11 0 (11534323/1048575) (31107721/2796200):=
  cover_leaf plan1_0 plan1_0_valid (by unfold Priced;decide +kernel)
def plan1_1a:Plan:=⟨(31107721/2796200),(37538981/3355440),2,9,8,4,10,11,0,141226393,11730932,142989288,10000000000,63693666664000,(1782714472453/23989621704622080),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_1a_valid:Valid plan1_1a:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_1a_cover:Covers 8 4 10 11 0 (31107721/2796200) (37538981/3355440):=
  cover_leaf plan1_1a plan1_1a_valid (by unfold Priced;decide +kernel)
def plan1_1b:Plan:=⟨(37538981/3355440),(47185871/4194300),2,9,8,4,10,11,0,141095321,11796468,142571796,10000000000,63693666664000,(8911122233369/119597890849996800),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_1b_valid:Valid plan1_1b:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_1b_cover:Covers 8 4 10 11 0 (37538981/3355440) (47185871/4194300):=
  cover_leaf plan1_1b plan1_1b_valid (by unfold Priced;decide +kernel)
def plan1_2L:Plan:=⟨(47185871/4194300),(378535547/33554400),2,9,8,4,10,11,0,141029785,11829236,142571796,10000000000,63693666664000,(8909897168921/119597890849996800),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_2L_valid:Valid plan1_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_2L_cover:Covers 8 4 10 11 0 (47185871/4194300) (378535547/33554400):=
  cover_leaf plan1_2L plan1_2L_valid (by unfold Priced;decide +kernel)
def plan1_2R:Plan:=⟨(378535547/33554400),(63264021/5592400),2,9,8,4,10,11,0,140964249,11862004,142571796,10000000000,63693666664000,(8908672104473/119597890849996800),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_2R_valid:Valid plan1_2R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_2R_cover:Covers 8 4 10 11 0 (378535547/33554400) (63264021/5592400):=
  cover_leaf plan1_2R plan1_2R_valid (by unfold Priced;decide +kernel)
theorem plan1_2_cover:Covers 8 4 10 11 0 (47185871/4194300) (63264021/5592400):=
  join plan1_2L_cover plan1_2R_cover
def plan1_3L:Plan:=⟨(63264021/5592400),(76126541/6710880),2,9,8,4,10,11,0,140898711,11894773,142571796,10000000000,63693666664000,(8907447002639/119597890849996800),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_3L_valid:Valid plan1_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_3L_cover:Covers 8 4 10 11 0 (63264021/5592400) (76126541/6710880):=
  cover_leaf plan1_3L plan1_3L_valid (by unfold Priced;decide +kernel)
def plan1_3R:Plan:=⟨(76126541/6710880),(95420321/8388600),2,9,8,4,10,11,0,140833175,11927541,142571796,10000000000,63693666664000,(8906221938191/119597890849996800),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_3R_valid:Valid plan1_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_3R_cover:Covers 8 4 10 11 0 (76126541/6710880) (95420321/8388600):=
  cover_leaf plan1_3R plan1_3R_valid (by unfold Priced;decide +kernel)
theorem plan1_3_cover:Covers 8 4 10 11 0 (63264021/5592400) (95420321/8388600):=
  join plan1_3L_cover plan1_3R_cover
def plan1_4L:Plan:=⟨(95420321/8388600),(127576621/11184800),2,9,8,4,10,11,0,140767639,11960309,142571796,10000000000,63693666664000,(8904996873743/119597890849996800),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_4L_valid:Valid plan1_4L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_4L_cover:Covers 8 4 10 11 0 (95420321/8388600) (127576621/11184800):=
  cover_leaf plan1_4L plan1_4L_valid (by unfold Priced;decide +kernel)
def plan1_4RL:Plan:=⟨(127576621/11184800),(153301661/13421760),2,9,8,4,10,11,0,140734871,11976693,142571796,10000000000,63693666664000,(8904384341519/119597890849996800),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_4RL_valid:Valid plan1_4RL:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_4RL_cover:Covers 8 4 10 11 0 (127576621/11184800) (153301661/13421760):=
  cover_leaf plan1_4RL plan1_4RL_valid (by unfold Priced;decide +kernel)
def plan1_4RR:Plan:=⟨(153301661/13421760),(191889221/16777200),2,9,8,4,10,11,0,140702103,11993077,142571796,10000000000,63693666664000,(1780754361859/23919578169999360),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_4RR_valid:Valid plan1_4RR:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_4RR_cover:Covers 8 4 10 11 0 (153301661/13421760) (191889221/16777200):=
  cover_leaf plan1_4RR plan1_4RR_valid (by unfold Priced;decide +kernel)
theorem plan1_4R_cover:Covers 8 4 10 11 0 (127576621/11184800) (191889221/16777200):=
  join plan1_4RL_cover plan1_4RR_cover
theorem plan1_4_cover:Covers 8 4 10 11 0 (95420321/8388600) (191889221/16777200):=
  join plan1_4L_cover plan1_4R_cover
def plan1_5aL:Plan:=⟨(191889221/16777200),(256201821/22369600),2,9,8,4,10,11,0,140669335,12009461,142571796,10000000000,63693666664000,(8903159277071/119597890849996800),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_5aL_valid:Valid plan1_5aL:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5aL_cover:Covers 8 4 10 11 0 (191889221/16777200) (256201821/22369600):=
  cover_leaf plan1_5aL plan1_5aL_valid (by unfold Priced;decide +kernel)
def plan1_5aR:Plan:=⟨(256201821/22369600),(384827021/33554400),2,9,8,4,10,11,0,140636567,12025845,142571796,10000000000,63693666664000,(8902546744847/119597890849996800),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_5aR_valid:Valid plan1_5aR:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5aR_cover:Covers 8 4 10 11 0 (256201821/22369600) (384827021/33554400):=
  cover_leaf plan1_5aR plan1_5aR_valid (by unfold Priced;decide +kernel)
theorem plan1_5a_cover:Covers 8 4 10 11 0 (191889221/16777200) (384827021/33554400):=
  join plan1_5aL_cover plan1_5aR_cover
def plan1_5bL:Plan:=⟨(384827021/33554400),(770702621/67108800),2,9,8,4,10,11,0,140603799,12042229,142156734,10000000000,63693666664000,(8901934212623/119249711608627200),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_5bL_valid:Valid plan1_5bL:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bL_cover:Covers 8 4 10 11 0 (384827021/33554400) (770702621/67108800):=
  cover_leaf plan1_5bL plan1_5bL_valid (by unfold Priced;decide +kernel)
def plan1_5bRL:Plan:=⟨(770702621/67108800),(1542453821/134217600),2,9,8,4,10,11,0,140587415,12050421,142156734,10000000000,63693666664000,(8901627946511/119249711608627200),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_5bRL_valid:Valid plan1_5bRL:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRL_cover:Covers 8 4 10 11 0 (770702621/67108800) (1542453821/134217600):=
  cover_leaf plan1_5bRL plan1_5bRL_valid (by unfold Priced;decide +kernel)
def plan1_5bRR:Plan:=⟨(1542453821/134217600),(23/2),2,9,8,4,10,11,0,140571031,12058613,142156734,10000000000,63693666664000,(8901321680399/119249711608627200),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_5bRR_valid:Valid plan1_5bRR:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_cover:Covers 8 4 10 11 0 (1542453821/134217600) (23/2):=
  cover_leaf plan1_5bRR plan1_5bRR_valid (by unfold Priced;decide +kernel)
theorem plan1_5bR_cover:Covers 8 4 10 11 0 (770702621/67108800) (23/2):=
  join plan1_5bRL_cover plan1_5bRR_cover
theorem plan1_5b_cover:Covers 8 4 10 11 0 (384827021/33554400) (23/2):=
  join plan1_5bL_cover plan1_5bR_cover
theorem cover1:Covers 8 4 10 11 0 (11534323/1048575) (23/2):=(join (join plan1_0_cover (join (join plan1_1a_cover plan1_1b_cover) plan1_2_cover)) (join plan1_3_cover (join plan1_4_cover (join plan1_5a_cover plan1_5b_cover))))
def plan2_0:Plan:=⟨(10485748/1048575),(458227191/44739200),2,5,8,8,9,10,1,119559241,10739700,166943356,10000000000,46091111193600,(12352765752411/280084474337689600),⟨1461805556,174652778,413888889,0,1178125000,1609660396,0,5381944⟩⟩
theorem plan2_0_valid:Valid plan2_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_0_cover:Covers 8 8 9 10 1 (10485748/1048575) (458227191/44739200):=
  cover_leaf plan2_0 plan2_0_valid (by unfold Priced;decide +kernel)
def plan2_1:Plan:=⟨(458227191/44739200),(111274759/10737408),2,9,8,8,9,10,1,142954905,10866676,144256565,10000000000,62802222216000,(4482933008791/60505588760576000),⟨1767361111,202430556,552777778,0,755034722,527951389,0,12326389⟩⟩
theorem plan2_1_valid:Valid plan2_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_1_cover:Covers 8 8 9 10 1 (458227191/44739200) (111274759/10737408):=
  cover_leaf plan2_1 plan2_1_valid (by unfold Priced;decide +kernel)
def plan2_2:Plan:=⟨(111274759/10737408),(22696571/2164800),2,11,8,8,9,10,1,154525761,10993652,135078300,10000000000,71456111584000,(4714034671853/50360840355840000),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_2_valid:Valid plan2_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_2_cover:Covers 8 8 9 10 1 (111274759/10737408) (22696571/2164800):=
  cover_leaf plan2_2 plan2_2_valid (by unfold Priced;decide +kernel)
def plan2_3:Plan:=⟨(22696571/2164800),(23145371/2182400),2,11,8,8,9,10,1,154271809,11120628,134705665,10000000000,71456111584000,(8480685635601/90399441525145600),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_3_valid:Valid plan2_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_3_cover:Covers 8 8 9 10 1 (22696571/2164800) (23145371/2182400):=
  cover_leaf plan2_3 plan2_3_valid (by unfold Priced;decide +kernel)
def plan2_4990:Plan:=⟨(23145371/2182400),(1145253419/107374080),2,9,8,8,9,10,1,142320025,11184116,143831651,10000000000,61784286038400,(3577559833071/48261893529272320),⟨0,0,0,0,129017857,396875000,0,26785714⟩⟩
theorem plan2_4990_valid:Valid plan2_4990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_4990_cover:Covers 8 8 9 10 1 (23145371/2182400) (1145253419/107374080):=
  cover_leaf plan2_4990 plan2_4990_valid (by unfold Priced;decide +kernel)
def plan2_4991:Plan:=⟨(1145253419/107374080),(1439693231/134217600),2,9,8,8,9,10,1,142193049,11247604,143409233,10000000000,61784286038400,(3576596466159/48120153568706560),⟨0,0,0,0,129017857,396875000,0,26785714⟩⟩
theorem plan2_4991_valid:Valid plan2_4991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_4991_cover:Covers 8 8 9 10 1 (1145253419/107374080) (1439693231/134217600):=
  cover_leaf plan2_4991 plan2_4991_valid (by unfold Priced;decide +kernel)
theorem plan2_4_cover:Covers 8 8 9 10 1 (23145371/2182400) (1439693231/134217600):=
 join plan2_4990_cover plan2_4991_cover
def plan2_5:Plan:=⟨(1439693231/134217600),(264717481/24403200),2,11,8,8,9,10,1,153763905,11374580,134335080,10000000000,71456111584000,(21156022625899/225376865353728000),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_5_valid:Valid plan2_5:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_5_cover:Covers 8 8 9 10 1 (1439693231/134217600) (264717481/24403200):=
  cover_leaf plan2_5 plan2_5_valid (by unfold Priced;decide +kernel)
def plan2_6:Plan:=⟨(264717481/24403200),(24536651/2236960),2,11,8,8,9,10,1,153509953,11501556,134335080,10000000000,71456111584000,(4228946536367/45075373070745600),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_6_valid:Valid plan2_6:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_6_cover:Covers 8 8 9 10 1 (264717481/24403200) (24536651/2236960):=
  cover_leaf plan2_6 plan2_6_valid (by unfold Priced;decide +kernel)
def plan2_7:Plan:=⟨(24536651/2236960),(2976903949/268435200),2,11,8,8,9,10,1,153256001,11628532,133966529,10000000000,71456111584000,(21133442737771/224758539380326400),⟨0,0,0,0,0,251972854,0,25197285⟩⟩
theorem plan2_7_valid:Valid plan2_7:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_7_cover:Covers 8 8 9 10 1 (24536651/2236960) (2976903949/268435200):=
  cover_leaf plan2_7 plan2_7_valid (by unfold Priced;decide +kernel)
def plan2_8:Plan:=⟨(2976903949/268435200),(1504704889/134217600),2,11,8,8,9,10,1,153002051,11755507,133966529,10000000000,71456111584000,(4219899175139/44951707876065280),⟨0,0,0,0,0,251972854,0,25197285⟩⟩
theorem plan2_8_valid:Valid plan2_8:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_8_cover:Covers 8 8 9 10 1 (2976903949/268435200) (1504704889/134217600):=
  cover_leaf plan2_8 plan2_8_valid (by unfold Priced;decide +kernel)
def plan2_9:Plan:=⟨(1504704889/134217600),(768605359/67108800),0,5,8,8,9,10,1,118248079,12009459,162498891,10000000000,41006666662400,(135769536253/4259810928230400),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem plan2_9_valid:Valid plan2_9:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_9_cover:Covers 8 8 9 10 1 (1504704889/134217600) (768605359/67108800):=
  cover_leaf plan2_9 plan2_9_valid (by unfold Priced;decide +kernel)
def plan2_10:Plan:=⟨(768605359/67108800),(200277797/16777200),0,5,8,8,9,10,1,118248079,12517363,160364235,10000000000,41006666662400,(135769536253/4203852201984000),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem plan2_10_valid:Valid plan2_10:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_10_cover:Covers 8 8 9 10 1 (768605359/67108800) (200277797/16777200):=
  cover_leaf plan2_10 plan2_10_valid (by unfold Priced;decide +kernel)
def plan2_11:Plan:=⟨(200277797/16777200),(38797271/2796200),0,5,8,8,9,10,1,118248079,14548977,152835312,10000000000,41006666662400,(135769536253/4006486002892800),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem plan2_11_valid:Valid plan2_11:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_11_cover:Covers 8 8 9 10 1 (200277797/16777200) (38797271/2796200):=
  cover_leaf plan2_11 plan2_11_valid (by unfold Priced;decide +kernel)
def plan2_12:Plan:=⟨(38797271/2796200),(74448821/4194300),0,5,8,8,9,10,1,118248079,18612206,139317619,10000000000,41006666662400,(135769536253/3652127791513600),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem plan2_12_valid:Valid plan2_12:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_12_cover:Covers 8 8 9 10 1 (38797271/2796200) (74448821/4194300):=
  cover_leaf plan2_12 plan2_12_valid (by unfold Priced;decide +kernel)
theorem cover2:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):=(join (join (join plan2_0_cover (join plan2_1_cover plan2_2_cover)) (join plan2_3_cover (join plan2_4_cover plan2_5_cover))) (join (join plan2_6_cover (join plan2_7_cover plan2_8_cover)) (join (join plan2_9_cover plan2_10_cover) (join plan2_11_cover plan2_12_cover))))
def plan3_0:Plan:=⟨(9437173/1048575),(25515321/2796200),2,5,6,6,8,9,0,121902149,9568246,169258020,10000000000,45189999995200,(311119411471/7099195903180800),⟨0,0,0,0,830113636,1883493230,150000000,16666667⟩⟩
theorem plan3_0_valid:Valid plan3_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan3_0_cover:Covers 6 6 8 9 0 (9437173/1048575) (25515321/2796200):=
  cover_leaf plan3_0 plan3_0_valid (by unfold Priced;decide +kernel)
def plan3_1:Plan:=⟨(25515321/2796200),(38797271/4194300),2,5,6,6,8,9,0,121640005,9699318,168673358,10000000000,45189999995200,(1554681945419/35373367007641600),⟨0,0,0,0,830113636,830113636,150000000,16666667⟩⟩
theorem plan3_1_valid:Valid plan3_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan3_1_cover:Covers 6 6 8 9 0 (25515321/2796200) (38797271/4194300):=
  cover_leaf plan3_1 plan3_1_valid (by unfold Priced;decide +kernel)
def plan3_2:Plan:=⟨(38797271/4194300),(78643121/8388600),2,9,6,6,8,9,0,145027475,9830391,145981628,10000000000,61750000016000,(3610542149823/48983306099752960),⟨0,0,0,0,235535714,235535714,225000000,25000000⟩⟩
theorem plan3_2_valid:Valid plan3_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan3_2_cover:Covers 6 6 8 9 0 (38797271/4194300) (78643121/8388600):=
  cover_leaf plan3_2 plan3_2_valid (by unfold Priced;decide +kernel)
def plan3_3:Plan:=⟨(78643121/8388600),(19/2),2,9,6,6,8,9,0,144765331,9961463,145546506,10000000000,61750000016000,(1202820679061/16279101128048640),⟨0,0,0,0,235535714,235535714,225000000,25000000⟩⟩
theorem plan3_3_valid:Valid plan3_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan3_3_cover:Covers 6 6 8 9 0 (78643121/8388600) (19/2):=
  cover_leaf plan3_3 plan3_3_valid (by unfold Priced;decide +kernel)
theorem cover3:Covers 6 6 8 9 0 (9437173/1048575) (19/2):=(join (join plan3_0_cover plan3_1_cover) (join plan3_2_cover plan3_3_cover))
def plan4_0:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,4,8,10,0,119804999,10616821,166943356,10000000000,46337142854400,(12359391633849/280084474337689600),⟨1417857143,153125000,222321429,0,1178125000,0,1247321429,6919643⟩⟩
theorem plan4_0_valid:Valid plan4_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_0_cover:Covers 8 4 8 10 0 (10485748/1048575) (28311521/2796200):=
  cover_leaf plan4_0 plan4_0_valid (by unfold Priced;decide +kernel)
def plan4_1990:Plan:=⟨(28311521/2796200),(34183541/3355440),2,5,8,4,8,10,0,119673927,10682357,166943356,10000000000,46337142854400,(12355857801657/280084474337689600),⟨1417857143,153125000,222321429,0,1247321429,0,1247321429,6919643⟩⟩
theorem plan4_1990_valid:Valid plan4_1990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_1990_cover:Covers 8 4 8 10 0 (28311521/2796200) (34183541/3355440):=
  cover_leaf plan4_1990 plan4_1990_valid (by unfold Priced;decide +kernel)
def plan4_1991:Plan:=⟨(34183541/3355440),(42991571/4194300),2,9,8,4,8,10,0,143192471,10747893,144256565,10000000000,63365714508800,(2242610444077/30252794380288000),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_1991_valid:Valid plan4_1991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_1991_cover:Covers 8 4 8 10 0 (34183541/3355440) (42991571/4194300):=
  cover_leaf plan4_1991 plan4_1991_valid (by unfold Priced;decide +kernel)
theorem plan4_1_cover:Covers 8 4 8 10 0 (28311521/2796200) (42991571/4194300):=
 join plan4_1990_cover plan4_1991_cover
def plan4_2:Plan:=⟨(42991571/4194300),(57671621/5592400),2,9,8,4,8,10,0,143061399,10813429,144256565,10000000000,63365714508800,(2241979299629/30252794380288000),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_2_valid:Valid plan4_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_2_cover:Covers 8 4 8 10 0 (42991571/4194300) (57671621/5592400):=
  cover_leaf plan4_2 plan4_2_valid (by unfold Priced;decide +kernel)
def plan4_3L:Plan:=⟨(57671621/5592400),(69415661/6710880),2,9,8,4,8,10,0,142995861,10846198,144256565,10000000000,63365714508800,(4483327435549/60505588760576000),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_3L_valid:Valid plan4_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_3L_cover:Covers 8 4 8 10 0 (57671621/5592400) (69415661/6710880):=
  cover_leaf plan4_3L plan4_3L_valid (by unfold Priced;decide +kernel)
def plan4_3R:Plan:=⟨(69415661/6710880),(87031721/8388600),2,9,8,4,8,10,0,142930325,10878966,144256565,10000000000,63365714508800,(4482696291101/60505588760576000),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_3R_valid:Valid plan4_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_3R_cover:Covers 8 4 8 10 0 (69415661/6710880) (87031721/8388600):=
  cover_leaf plan4_3R plan4_3R_valid (by unfold Priced;decide +kernel)
theorem plan4_3_cover:Covers 8 4 8 10 0 (57671621/5592400) (87031721/8388600):=
  join plan4_3L_cover plan4_3R_cover
def plan4_4L:Plan:=⟨(87031721/8388600),(116391821/11184800),2,9,8,4,8,10,0,142864789,10911734,144256565,10000000000,63365714508800,(4482065146653/60505588760576000),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_4L_valid:Valid plan4_4L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_4L_cover:Covers 8 4 8 10 0 (87031721/8388600) (116391821/11184800):=
  cover_leaf plan4_4L plan4_4L_valid (by unfold Priced;decide +kernel)
def plan4_4R:Plan:=⟨(116391821/11184800),(175112021/16777200),2,9,8,4,8,10,0,142799253,10944502,144256565,10000000000,63365714508800,(896286800441/12101117752115200),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_4R_valid:Valid plan4_4R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_4R_cover:Covers 8 4 8 10 0 (116391821/11184800) (175112021/16777200):=
  cover_leaf plan4_4R plan4_4R_valid (by unfold Priced;decide +kernel)
theorem plan4_4_cover:Covers 8 4 8 10 0 (87031721/8388600) (175112021/16777200):=
  join plan4_4L_cover plan4_4R_cover
def plan4_5990L:Plan:=⟨(175112021/16777200),(233832221/22369600),2,9,8,4,8,10,0,142766485,10960886,144256565,10000000000,63365714508800,(4481118429981/60505588760576000),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_5990L_valid:Valid plan4_5990L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5990L_cover:Covers 8 4 8 10 0 (175112021/16777200) (233832221/22369600):=
  cover_leaf plan4_5990L plan4_5990L_valid (by unfold Priced;decide +kernel)
def plan4_5990R:Plan:=⟨(233832221/22369600),(351272621/33554400),2,9,8,4,8,10,0,142733717,10977270,144256565,10000000000,63365714508800,(4480802857757/60505588760576000),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_5990R_valid:Valid plan4_5990R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5990R_cover:Covers 8 4 8 10 0 (233832221/22369600) (351272621/33554400):=
  cover_leaf plan4_5990R plan4_5990R_valid (by unfold Priced;decide +kernel)
theorem plan4_5990_cover:Covers 8 4 8 10 0 (175112021/16777200) (351272621/33554400):=
  join plan4_5990L_cover plan4_5990R_cover
def plan4_5991L:Plan:=⟨(351272621/33554400),(703593821/67108800),2,9,8,4,8,10,0,142700949,10993654,143831651,10000000000,63365714508800,(4480487285533/60327366911590400),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_5991L_valid:Valid plan4_5991L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5991L_cover:Covers 8 4 8 10 0 (351272621/33554400) (703593821/67108800):=
  cover_leaf plan4_5991L plan4_5991L_valid (by unfold Priced;decide +kernel)
def plan4_5991RL:Plan:=⟨(703593821/67108800),(1408236221/134217600),2,9,8,4,8,10,0,142684565,11001846,143831651,10000000000,63365714508800,(4480329499421/60327366911590400),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_5991RL_valid:Valid plan4_5991RL:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5991RL_cover:Covers 8 4 8 10 0 (703593821/67108800) (1408236221/134217600):=
  cover_leaf plan4_5991RL plan4_5991RL_valid (by unfold Priced;decide +kernel)
def plan4_5991RR:Plan:=⟨(1408236221/134217600),(21/2),2,9,8,4,8,10,0,142668181,11010038,143831651,10000000000,63365714508800,(4480171713309/60327366911590400),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem plan4_5991RR_valid:Valid plan4_5991RR:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan4_5991RR_cover:Covers 8 4 8 10 0 (1408236221/134217600) (21/2):=
  cover_leaf plan4_5991RR plan4_5991RR_valid (by unfold Priced;decide +kernel)
theorem plan4_5991R_cover:Covers 8 4 8 10 0 (703593821/67108800) (21/2):=
  join plan4_5991RL_cover plan4_5991RR_cover
theorem plan4_5991_cover:Covers 8 4 8 10 0 (351272621/33554400) (21/2):=
  join plan4_5991L_cover plan4_5991R_cover
theorem plan4_5_cover:Covers 8 4 8 10 0 (175112021/16777200) (21/2):=
 join plan4_5990_cover plan4_5991_cover
theorem cover4:Covers 8 4 8 10 0 (10485748/1048575) (21/2):=(join (join plan4_0_cover (join plan4_1_cover plan4_2_cover)) (join plan4_3_cover (join plan4_4_cover plan4_5_cover)))
def plan5_0:Plan:=⟨(10485748/1048575),(28451331/2796200),2,5,8,4,9,10,0,119700141,10669250,166943356,10000000000,46337142854400,(12356564557311/280084474337689600),⟨1417857143,153125000,222321429,0,1178125000,1820016658,0,6919643⟩⟩
theorem plan5_0_valid:Valid plan5_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_0_cover:Covers 8 4 9 10 0 (10485748/1048575) (28451331/2796200):=
  cover_leaf plan5_0 plan5_0_valid (by unfold Priced;decide +kernel)
def plan5_1L:Plan:=⟨(28451331/2796200),(31171271/3050400),2,9,8,4,9,10,0,143258007,10715125,144683998,10000000000,63365714355200,(2242926016301/30342433577369600),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem plan5_1L_valid:Valid plan5_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_1L_cover:Covers 8 4 9 10 0 (28451331/2796200) (31171271/3050400):=
  cover_leaf plan5_1L plan5_1L_valid (by unfold Priced;decide +kernel)
def plan5_1R:Plan:=⟨(31171271/3050400),(34435199/3355440),2,9,8,4,9,10,0,143166257,10761000,144256565,10000000000,63365714355200,(4484968434227/60505588760576000),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem plan5_1R_valid:Valid plan5_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_1R_cover:Covers 8 4 9 10 0 (31171271/3050400) (34435199/3355440):=
  cover_leaf plan5_1R plan5_1R_valid (by unfold Priced;decide +kernel)
theorem plan5_1_cover:Covers 8 4 9 10 0 (28451331/2796200) (34435199/3355440):=
  join plan5_1L_cover plan5_1R_cover
def plan5_2L:Plan:=⟨(34435199/3355440),(115273333/11184800),2,9,8,4,9,10,0,143074507,10806875,144256565,10000000000,63365714355200,(1121021208963/15126397190144000),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem plan5_2L_valid:Valid plan5_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_2L_cover:Covers 8 4 9 10 0 (34435199/3355440) (115273333/11184800):=
  cover_leaf plan5_2L plan5_2L_valid (by unfold Priced;decide +kernel)
def plan5_2R:Plan:=⟨(115273333/11184800),(43411001/4194300),2,9,8,4,9,10,0,142982755,10852751,144256565,10000000000,63365714355200,(560400152277/7563198595072000),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem plan5_2R_valid:Valid plan5_2R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_2R_cover:Covers 8 4 9 10 0 (115273333/11184800) (43411001/4194300):=
  cover_leaf plan5_2R plan5_2R_valid (by unfold Priced;decide +kernel)
theorem plan5_2_cover:Covers 8 4 9 10 0 (34435199/3355440) (43411001/4194300):=
  join plan5_2L_cover plan5_2R_cover
def plan5_3L:Plan:=⟨(43411001/4194300),(348756017/33554400),2,12,8,4,9,10,0,160628217,10898626,131089356,10000000000,77817142854400,(15341683613549/146620962727526400),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_3L_valid:Valid plan5_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_3L_cover:Covers 8 4 9 10 0 (43411001/4194300) (348756017/33554400):=
  cover_leaf plan5_3L plan5_3L_valid (by unfold Priced;decide +kernel)
def plan5_3R:Plan:=⟨(348756017/33554400),(58370671/5592400),2,12,8,4,9,10,0,160536467,10944501,131089356,10000000000,77817142854400,(1917336989053/18327620340940800),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_3R_valid:Valid plan5_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_3R_cover:Covers 8 4 9 10 0 (348756017/33554400) (58370671/5592400):=
  cover_leaf plan5_3R plan5_3R_valid (by unfold Priced;decide +kernel)
theorem plan5_3_cover:Covers 8 4 9 10 0 (43411001/4194300) (58370671/5592400):=
  join plan5_3L_cover plan5_3R_cover
def plan5_4990:Plan:=⟨(58370671/5592400),(70338407/6710880),2,11,8,4,9,10,0,154532311,10990377,135078300,10000000000,72840000000000,(14142300757909/151082521067520000),⟨2087500000,153125000,356250000,0,380357143,380357143,0,20312500⟩⟩
theorem plan5_4990_valid:Valid plan5_4990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_4990_cover:Covers 8 4 9 10 0 (58370671/5592400) (70338407/6710880):=
  cover_leaf plan5_4990 plan5_4990_valid (by unfold Priced;decide +kernel)
def plan5_4991:Plan:=⟨(70338407/6710880),(88290011/8388600),2,12,8,4,9,10,0,160352965,11036252,130738376,10000000000,77817142854400,(5743533690739/54835649341030400),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_4991_valid:Valid plan5_4991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_4991_cover:Covers 8 4 9 10 0 (70338407/6710880) (88290011/8388600):=
  cover_leaf plan5_4991 plan5_4991_valid (by unfold Priced;decide +kernel)
theorem plan5_4_cover:Covers 8 4 9 10 0 (58370671/5592400) (88290011/8388600):=
 join plan5_4990_cover plan5_4991_cover
def plan5_5990:Plan:=⟨(88290011/8388600),(118209351/11184800),2,12,8,4,9,10,0,160261215,11082127,130738376,10000000000,77817142854400,(2871213799307/27417824670515200),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_5990_valid:Valid plan5_5990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_5990_cover:Covers 8 4 9 10 0 (88290011/8388600) (118209351/11184800):=
  cover_leaf plan5_5990 plan5_5990_valid (by unfold Priced;decide +kernel)
def plan5_5991L:Plan:=⟨(118209351/11184800),(142144823/13421760),2,12,8,4,9,10,0,160215339,11105065,130738376,10000000000,77817142854400,(358867158781/3427228083814400),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_5991L_valid:Valid plan5_5991L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_5991L_cover:Covers 8 4 9 10 0 (118209351/11184800) (142144823/13421760):=
  cover_leaf plan5_5991L plan5_5991L_valid (by unfold Priced;decide +kernel)
def plan5_5991R:Plan:=⟨(142144823/13421760),(178048031/16777200),2,12,8,4,9,10,0,160169465,11128002,130738376,10000000000,77817142854400,(5741321506489/54835649341030400),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_5991R_valid:Valid plan5_5991R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_5991R_cover:Covers 8 4 9 10 0 (142144823/13421760) (178048031/16777200):=
  cover_leaf plan5_5991R plan5_5991R_valid (by unfold Priced;decide +kernel)
theorem plan5_5991_cover:Covers 8 4 9 10 0 (118209351/11184800) (178048031/16777200):=
  join plan5_5991L_cover plan5_5991R_cover
theorem plan5_5_cover:Covers 8 4 9 10 0 (88290011/8388600) (178048031/16777200):=
 join plan5_5990_cover plan5_5991_cover
def plan5_6aL:Plan:=⟨(178048031/16777200),(237886711/22369600),2,12,8,4,9,10,0,160123589,11150940,130738376,10000000000,77817142854400,(5740768448371/54835649341030400),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_6aL_valid:Valid plan5_6aL:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6aL_cover:Covers 8 4 9 10 0 (178048031/16777200) (237886711/22369600):=
  cover_leaf plan5_6aL plan5_6aL_valid (by unfold Priced;decide +kernel)
def plan5_6aR:Plan:=⟨(237886711/22369600),(357564071/33554400),2,12,8,4,9,10,0,160077713,11173878,130738376,10000000000,77817142854400,(5740215390253/54835649341030400),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_6aR_valid:Valid plan5_6aR:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6aR_cover:Covers 8 4 9 10 0 (237886711/22369600) (357564071/33554400):=
  cover_leaf plan5_6aR plan5_6aR_valid (by unfold Priced;decide +kernel)
theorem plan5_6a_cover:Covers 8 4 9 10 0 (178048031/16777200) (357564071/33554400):=
  join plan5_6aL_cover plan5_6aR_cover
def plan5_6bL:Plan:=⟨(357564071/33554400),(716596151/67108800),2,12,8,4,9,10,0,160031839,11196815,130738376,10000000000,77817142854400,(2869831178123/27417824670515200),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_6bL_valid:Valid plan5_6bL:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6bL_cover:Covers 8 4 9 10 0 (357564071/33554400) (716596151/67108800):=
  cover_leaf plan5_6bL plan5_6bL_valid (by unfold Priced;decide +kernel)
def plan5_6bR:Plan:=⟨(716596151/67108800),(107/10),2,12,8,4,9,10,0,159985963,11219753,130738376,10000000000,77817142854400,(358694331133/3427228083814400),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_6bR_valid:Valid plan5_6bR:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6bR_cover:Covers 8 4 9 10 0 (716596151/67108800) (107/10):=
  cover_leaf plan5_6bR plan5_6bR_valid (by unfold Priced;decide +kernel)
theorem plan5_6b_cover:Covers 8 4 9 10 0 (357564071/33554400) (107/10):=
  join plan5_6bL_cover plan5_6bR_cover
theorem cover5:Covers 8 4 9 10 0 (10485748/1048575) (107/10):=(join (join plan5_0_cover (join plan5_1_cover plan5_2_cover)) (join (join plan5_3_cover plan5_4_cover) (join plan5_5_cover (join plan5_6a_cover plan5_6b_cover))))
def plan6_0:Plan:=⟨(9437173/1048575),(25515321/2796200),2,5,6,4,8,9,0,121902149,9568246,169258020,10000000000,45762307764800,(311119411471/7099195903180800),⟨692307692,0,173076923,0,830113636,1883493230,0,19230769⟩⟩
theorem plan6_0_valid:Valid plan6_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_0_cover:Covers 6 4 8 9 0 (9437173/1048575) (25515321/2796200):=
  cover_leaf plan6_0 plan6_0_valid (by unfold Priced;decide +kernel)
def plan6_1L:Plan:=⟨(25515321/2796200),(30828101/3355440),2,9,6,4,8,9,0,145420693,9633782,146419360,10000000000,62608461534400,(3613662334653/49130184586035200),⟨1038461538,0,259615385,0,495151099,495151099,0,28846154⟩⟩
theorem plan6_1L_valid:Valid plan6_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_1L_cover:Covers 6 4 8 9 0 (25515321/2796200) (30828101/3355440):=
  cover_leaf plan6_1L plan6_1L_valid (by unfold Priced;decide +kernel)
def plan6_1R:Plan:=⟨(30828101/3355440),(38797271/4194300),2,9,6,4,8,9,0,145289621,9699318,145981628,10000000000,62608461534400,(3612622278333/48983306099752960),⟨1038461538,0,259615385,0,495151099,495151099,0,28846154⟩⟩
theorem plan6_1R_valid:Valid plan6_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_1R_cover:Covers 6 4 8 9 0 (30828101/3355440) (38797271/4194300):=
  cover_leaf plan6_1R plan6_1R_valid (by unfold Priced;decide +kernel)
theorem plan6_1_cover:Covers 6 4 8 9 0 (25515321/2796200) (38797271/4194300):=
 join plan6_1L_cover plan6_1R_cover
def plan6_2:Plan:=⟨(38797271/4194300),(52079221/5592400),2,9,6,4,8,9,0,145158549,9764854,145981628,10000000000,62608461534400,(3611582222013/48983306099752960),⟨1038461538,0,259615385,0,495151099,495151099,0,28846154⟩⟩
theorem plan6_2_valid:Valid plan6_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_2_cover:Covers 6 4 8 9 0 (38797271/4194300) (52079221/5592400):=
  cover_leaf plan6_2 plan6_2_valid (by unfold Priced;decide +kernel)
def plan6_3:Plan:=⟨(52079221/5592400),(78643121/8388600),2,9,6,4,8,9,0,145027475,9830391,145981628,10000000000,62608461534400,(3610542149823/48983306099752960),⟨1038461538,0,259615385,0,495151099,495151099,0,28846154⟩⟩
theorem plan6_3_valid:Valid plan6_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_3_cover:Covers 6 4 8 9 0 (52079221/5592400) (78643121/8388600):=
  cover_leaf plan6_3 plan6_3_valid (by unfold Priced;decide +kernel)
def plan6_4L:Plan:=⟨(78643121/8388600),(105207021/11184800),2,9,6,4,8,9,0,144961939,9863159,145981628,10000000000,62608461534400,(3610022121663/48983306099752960),⟨1038461538,0,259615385,0,495151099,495151099,0,28846154⟩⟩
theorem plan6_4L_valid:Valid plan6_4L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_4L_cover:Covers 6 4 8 9 0 (78643121/8388600) (105207021/11184800):=
  cover_leaf plan6_4L plan6_4L_valid (by unfold Priced;decide +kernel)
def plan6_4R:Plan:=⟨(105207021/11184800),(158334821/16777200),2,9,6,4,8,9,0,144896403,9895927,145981628,10000000000,62608461534400,(3609502093503/48983306099752960),⟨1038461538,0,259615385,0,495151099,495151099,0,28846154⟩⟩
theorem plan6_4R_valid:Valid plan6_4R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_4R_cover:Covers 6 4 8 9 0 (105207021/11184800) (158334821/16777200):=
  cover_leaf plan6_4R plan6_4R_valid (by unfold Priced;decide +kernel)
theorem plan6_4_cover:Covers 6 4 8 9 0 (78643121/8388600) (158334821/16777200):=
  join plan6_4L_cover plan6_4R_cover
def plan6_5L:Plan:=⟨(158334821/16777200),(317718221/33554400),2,9,6,4,8,9,0,144830867,9928695,145981628,10000000000,62608461534400,(3608982065343/48983306099752960),⟨1038461538,0,259615385,0,495151099,495151099,0,28846154⟩⟩
theorem plan6_5L_valid:Valid plan6_5L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_5L_cover:Covers 6 4 8 9 0 (158334821/16777200) (317718221/33554400):=
  cover_leaf plan6_5L plan6_5L_valid (by unfold Priced;decide +kernel)
def plan6_5R:Plan:=⟨(317718221/33554400),(19/2),2,9,6,4,8,9,0,144765331,9961463,145546506,10000000000,62608461534400,(1202820679061/16279101128048640),⟨1038461538,0,259615385,0,495151099,495151099,0,28846154⟩⟩
theorem plan6_5R_valid:Valid plan6_5R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan6_5R_cover:Covers 6 4 8 9 0 (317718221/33554400) (19/2):=
  cover_leaf plan6_5R plan6_5R_valid (by unfold Priced;decide +kernel)
theorem plan6_5_cover:Covers 6 4 8 9 0 (158334821/16777200) (19/2):=
  join plan6_5L_cover plan6_5R_cover
theorem cover6:Covers 6 4 8 9 0 (9437173/1048575) (19/2):=(join (join plan6_0_cover (join plan6_1_cover plan6_2_cover)) (join plan6_3_cover (join plan6_4_cover plan6_5_cover)))
def plan7_0:Plan:=⟨(8388598/1048575),(22719121/2796200),2,5,6,4,6,8,0,123999299,8519671,171637772,10000000000,45403333452800,(6266604921889/143980198730137600),⟨1265625000,153125000,319791667,0,771093750,0,937760417,20833333⟩⟩
theorem plan7_0_valid:Valid plan7_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_0_cover:Covers 6 4 6 8 0 (8388598/1048575) (22719121/2796200):=
  cover_leaf plan7_0 plan7_0_valid (by unfold Priced;decide +kernel)
def plan7_1990:Plan:=⟨(22719121/2796200),(27472661/3355440),2,9,6,4,6,8,0,147517843,8585207,148196855,10000000000,62070000000000,(363886701941/4972661293711360),⟨750000000,0,250000000,0,478993056,0,478993056,31250000⟩⟩
theorem plan7_1990_valid:Valid plan7_1990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_1990_cover:Covers 6 4 6 8 0 (22719121/2796200) (27472661/3355440):=
  cover_leaf plan7_1990 plan7_1990_valid (by unfold Priced;decide +kernel)
def plan7_1991:Plan:=⟨(27472661/3355440),(34602971/4194300),2,9,6,4,6,8,0,147386771,8650743,147748448,10000000000,62070000000000,(1818898146121/24788076257607680),⟨750000000,0,250000000,0,478993056,0,478993056,31250000⟩⟩
theorem plan7_1991_valid:Valid plan7_1991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_1991_cover:Covers 6 4 6 8 0 (27472661/3355440) (34602971/4194300):=
  cover_leaf plan7_1991 plan7_1991_valid (by unfold Priced;decide +kernel)
theorem plan7_1_cover:Covers 6 4 6 8 0 (22719121/2796200) (34602971/4194300):=
 join plan7_1990_cover plan7_1991_cover
def plan7_2990:Plan:=⟨(34602971/4194300),(46486821/5592400),2,11,6,4,6,8,0,159080507,8716279,138527154,10000000000,70896666990400,(21519576242131/232409998452326400),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem plan7_2990_valid:Valid plan7_2990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_2990_cover:Covers 6 4 6 8 0 (34602971/4194300) (46486821/5592400):=
  cover_leaf plan7_2990 plan7_2990_valid (by unfold Priced;decide +kernel)
def plan7_2991:Plan:=⟨(46486821/5592400),(70254521/8388600),2,11,6,4,6,8,0,158949433,8781816,138135276,10000000000,70896666990400,(21513341707321/231752536267161600),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem plan7_2991_valid:Valid plan7_2991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_2991_cover:Covers 6 4 6 8 0 (46486821/5592400) (70254521/8388600):=
  cover_leaf plan7_2991 plan7_2991_valid (by unfold Priced;decide +kernel)
theorem plan7_2_cover:Covers 6 4 6 8 0 (34602971/4194300) (70254521/8388600):=
 join plan7_2990_cover plan7_2991_cover
def plan7_3L:Plan:=⟨(70254521/8388600),(141557621/16777200),2,11,6,4,6,8,0,158818361,8847352,138135276,10000000000,70896666990400,(21507107267641/231752536267161600),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem plan7_3L_valid:Valid plan7_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_3L_cover:Covers 6 4 6 8 0 (70254521/8388600) (141557621/16777200):=
  cover_leaf plan7_3L plan7_3L_valid (by unfold Priced;decide +kernel)
def plan7_3R:Plan:=⟨(141557621/16777200),(17/2),2,11,6,4,6,8,0,158687289,8912888,138135276,10000000000,70896666990400,(21500872827961/231752536267161600),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem plan7_3R_valid:Valid plan7_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan7_3R_cover:Covers 6 4 6 8 0 (141557621/16777200) (17/2):=
  cover_leaf plan7_3R plan7_3R_valid (by unfold Priced;decide +kernel)
theorem plan7_3_cover:Covers 6 4 6 8 0 (70254521/8388600) (17/2):=
  join plan7_3L_cover plan7_3R_cover
theorem cover7:Covers 6 4 6 8 0 (8388598/1048575) (17/2):=(join (join plan7_0_cover plan7_1_cover) (join plan7_2_cover plan7_3_cover))
def plan8_0:Plan:=⟨(8388598/1048575),(22719121/2796200),2,5,6,4,7,8,0,123999299,8519671,171637772,10000000000,45403333452800,(6266604921889/143980198730137600),⟨1265625000,153125000,319791667,0,771093750,1791305730,0,20833333⟩⟩
theorem plan8_0_valid:Valid plan8_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_0_cover:Covers 6 4 7 8 0 (8388598/1048575) (22719121/2796200):=
  cover_leaf plan8_0 plan8_0_valid (by unfold Priced;decide +kernel)
def plan8_1990:Plan:=⟨(22719121/2796200),(27472661/3355440),2,9,6,4,7,8,0,147517843,8585207,148196855,10000000000,62070000000000,(363886701941/4972661293711360),⟨750000000,0,250000000,0,478993056,478993056,0,31250000⟩⟩
theorem plan8_1990_valid:Valid plan8_1990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_1990_cover:Covers 6 4 7 8 0 (22719121/2796200) (27472661/3355440):=
  cover_leaf plan8_1990 plan8_1990_valid (by unfold Priced;decide +kernel)
def plan8_1991:Plan:=⟨(27472661/3355440),(34602971/4194300),2,9,6,4,7,8,0,147386771,8650743,147748448,10000000000,62070000000000,(1818898146121/24788076257607680),⟨750000000,0,250000000,0,478993056,478993056,0,31250000⟩⟩
theorem plan8_1991_valid:Valid plan8_1991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_1991_cover:Covers 6 4 7 8 0 (27472661/3355440) (34602971/4194300):=
  cover_leaf plan8_1991 plan8_1991_valid (by unfold Priced;decide +kernel)
theorem plan8_1_cover:Covers 6 4 7 8 0 (22719121/2796200) (34602971/4194300):=
 join plan8_1990_cover plan8_1991_cover
def plan8_2990:Plan:=⟨(34602971/4194300),(46486821/5592400),2,11,6,4,7,8,0,159080507,8716279,138527154,10000000000,71363333446400,(21519576242131/232409998452326400),⟨875000000,0,291666667,0,307717803,307717803,0,36458333⟩⟩
theorem plan8_2990_valid:Valid plan8_2990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_2990_cover:Covers 6 4 7 8 0 (34602971/4194300) (46486821/5592400):=
  cover_leaf plan8_2990 plan8_2990_valid (by unfold Priced;decide +kernel)
def plan8_2991:Plan:=⟨(46486821/5592400),(70254521/8388600),2,11,6,4,7,8,0,158949433,8781816,138135276,10000000000,71363333446400,(21513341707321/231752536267161600),⟨875000000,0,291666667,0,307717803,307717803,0,36458333⟩⟩
theorem plan8_2991_valid:Valid plan8_2991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_2991_cover:Covers 6 4 7 8 0 (46486821/5592400) (70254521/8388600):=
  cover_leaf plan8_2991 plan8_2991_valid (by unfold Priced;decide +kernel)
theorem plan8_2_cover:Covers 6 4 7 8 0 (34602971/4194300) (70254521/8388600):=
 join plan8_2990_cover plan8_2991_cover
def plan8_3a:Plan:=⟨(70254521/8388600),(141557621/16777200),2,11,6,4,7,8,0,158818361,8847352,138135276,10000000000,71363333446400,(21507107267641/231752536267161600),⟨875000000,0,291666667,0,307717803,307717803,0,36458333⟩⟩
theorem plan8_3a_valid:Valid plan8_3a:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_3a_cover:Covers 6 4 7 8 0 (70254521/8388600) (141557621/16777200):=
  cover_leaf plan8_3a plan8_3a_valid (by unfold Priced;decide +kernel)
def plan8_3b:Plan:=⟨(141557621/16777200),(17/2),2,11,6,4,7,8,0,158687289,8912888,138135276,10000000000,71363333446400,(21500872827961/231752536267161600),⟨875000000,0,291666667,0,307717803,307717803,0,36458333⟩⟩
theorem plan8_3b_valid:Valid plan8_3b:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan8_3b_cover:Covers 6 4 7 8 0 (141557621/16777200) (17/2):=
  cover_leaf plan8_3b plan8_3b_valid (by unfold Priced;decide +kernel)
theorem cover8:Covers 6 4 7 8 0 (8388598/1048575) (17/2):=(join (join plan8_0_cover plan8_1_cover) (join plan8_2_cover (join plan8_3a_cover plan8_3b_cover)))
def plan9_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,6,10,12,0,121523103,12713971,156760503,10000000000,50940000000000,(1076116816871/21040038552797184),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan9_0L_valid:Valid plan9_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan9_0L_cover:Covers 10 6 10 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan9_0L plan9_0L_valid (by unfold Priced;decide +kernel)
def plan9_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,6,10,6,10,12,0,121260959,12845043,156258864,10000000000,50940000000000,(5377708102531/104863548529704960),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan9_0R_valid:Valid plan9_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan9_0R_cover:Covers 10 6 10 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan9_0R plan9_0R_valid (by unfold Priced;decide +kernel)
theorem plan9_0_cover:Covers 10 6 10 12 0 (12582898/1048575) (51380171/4194300):=
 join plan9_0L_cover plan9_0R_cover
def plan9_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,6,10,12,0,138867099,12910579,140925924,10000000000,64160000435200,(983465948249/13135248149708800),⟨1607291667,153125000,198958333,0,595000000,0,640833333,3819444⟩⟩
theorem plan9_1L_valid:Valid plan9_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan9_1L_cover:Covers 10 6 10 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan9_1L plan9_1L_valid (by unfold Priced;decide +kernel)
def plan9_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,6,10,12,0,138736025,12976116,140925924,10000000000,64160000435200,(1474802783977/19702872224563200),⟨1607291667,153125000,198958333,0,595000000,0,640833333,3819444⟩⟩
theorem plan9_1R_valid:Valid plan9_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan9_1R_cover:Covers 10 6 10 12 0 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan9_1R plan9_1R_valid (by unfold Priced;decide +kernel)
theorem plan9_1_cover:Covers 10 6 10 12 0 (51380171/4194300) (103808921/8388600):=
  join plan9_1L_cover plan9_1R_cover
def plan9_2990:Plan:=⟨(103808921/8388600),(208666421/16777200),2,11,10,6,10,12,0,150429761,13041652,132153696,10000000000,73720000000000,(2094358721819/22171711029903360),⟨1815625000,153125000,240625000,0,347697368,0,435197368,7291667⟩⟩
theorem plan9_2990_valid:Valid plan9_2990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan9_2990_cover:Covers 10 6 10 12 0 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan9_2990 plan9_2990_valid (by unfold Priced;decide +kernel)
def plan9_2991:Plan:=⟨(208666421/16777200),(25/2),2,11,10,6,10,12,0,150298689,13107188,132153696,10000000000,73720000000000,(10469000857991/110858555149516800),⟨1815625000,153125000,240625000,0,347697368,0,435197368,7291667⟩⟩
theorem plan9_2991_valid:Valid plan9_2991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan9_2991_cover:Covers 10 6 10 12 0 (208666421/16777200) (25/2):=
  cover_leaf plan9_2991 plan9_2991_valid (by unfold Priced;decide +kernel)
theorem plan9_2_cover:Covers 10 6 10 12 0 (103808921/8388600) (25/2):=
 join plan9_2990_cover plan9_2991_cover
theorem cover9:Covers 10 6 10 12 0 (12582898/1048575) (25/2):=(join plan9_0_cover (join plan9_1_cover plan9_2_cover))
def plan10_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,6,11,12,0,121523103,12713971,156760503,10000000000,50940000000000,(1076116816871/21040038552797184),⟨1153125000,128125000,128125000,0,1209375000,1930802352,0,0⟩⟩
theorem plan10_0L_valid:Valid plan10_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan10_0L_cover:Covers 10 6 11 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan10_0L plan10_0L_valid (by unfold Priced;decide +kernel)
def plan10_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,9,10,6,11,12,0,138998171,12845043,140925924,10000000000,64160000195200,(2951190109451/39405744449126400),⟨1607291667,153125000,198958333,0,640833333,640833333,0,3819444⟩⟩
theorem plan10_0R_valid:Valid plan10_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan10_0R_cover:Covers 10 6 11 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan10_0R plan10_0R_valid (by unfold Priced;decide +kernel)
theorem plan10_0_cover:Covers 10 6 11 12 0 (12582898/1048575) (51380171/4194300):=
 join plan10_0L_cover plan10_0R_cover
def plan10_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,6,11,12,0,138867099,12910579,140925924,10000000000,64160000195200,(983465948249/13135248149708800),⟨1607291667,153125000,198958333,0,640833333,640833333,0,3819444⟩⟩
theorem plan10_1L_valid:Valid plan10_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan10_1L_cover:Covers 10 6 11 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan10_1L plan10_1L_valid (by unfold Priced;decide +kernel)
def plan10_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,6,11,12,0,138736025,12976116,140925924,10000000000,64160000195200,(1474802783977/19702872224563200),⟨1607291667,153125000,198958333,0,640833333,640833333,0,3819444⟩⟩
theorem plan10_1R_valid:Valid plan10_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan10_1R_cover:Covers 10 6 11 12 0 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan10_1R plan10_1R_valid (by unfold Priced;decide +kernel)
theorem plan10_1_cover:Covers 10 6 11 12 0 (51380171/4194300) (103808921/8388600):=
  join plan10_1L_cover plan10_1R_cover
def plan10_2990:Plan:=⟨(103808921/8388600),(208666421/16777200),2,11,10,6,11,12,0,150429761,13041652,132153696,10000000000,73720000000000,(2094358721819/22171711029903360),⟨1815625000,153125000,240625000,0,435197368,435197368,0,7291667⟩⟩
theorem plan10_2990_valid:Valid plan10_2990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan10_2990_cover:Covers 10 6 11 12 0 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan10_2990 plan10_2990_valid (by unfold Priced;decide +kernel)
def plan10_2991:Plan:=⟨(208666421/16777200),(25/2),2,11,10,6,11,12,0,150298689,13107188,132153696,10000000000,73720000000000,(10469000857991/110858555149516800),⟨1815625000,153125000,240625000,0,435197368,435197368,0,7291667⟩⟩
theorem plan10_2991_valid:Valid plan10_2991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan10_2991_cover:Covers 10 6 11 12 0 (208666421/16777200) (25/2):=
  cover_leaf plan10_2991 plan10_2991_valid (by unfold Priced;decide +kernel)
theorem plan10_2_cover:Covers 10 6 11 12 0 (103808921/8388600) (25/2):=
 join plan10_2990_cover plan10_2991_cover
theorem cover10:Covers 10 6 11 12 0 (12582898/1048575) (25/2):=(join plan10_0_cover (join plan10_1_cover plan10_2_cover))
def plan11_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,8,10,12,1,121523103,12713971,156760503,10000000000,50940000000000,(1076116816871/21040038552797184),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan11_0L_valid:Valid plan11_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan11_0L_cover:Covers 10 8 10 12 1 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan11_0L plan11_0L_valid (by unfold Priced;decide +kernel)
def plan11_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,6,10,8,10,12,1,121260959,12845043,156258864,10000000000,50940000000000,(5377708102531/104863548529704960),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan11_0R_valid:Valid plan11_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan11_0R_cover:Covers 10 8 10 12 1 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan11_0R plan11_0R_valid (by unfold Priced;decide +kernel)
theorem plan11_0_cover:Covers 10 8 10 12 1 (12582898/1048575) (51380171/4194300):=
 join plan11_0L_cover plan11_0R_cover
def plan11_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,8,10,12,1,138867099,12910579,140925924,10000000000,63109473664000,(983465948249/13135248149708800),⟨0,0,0,0,419210526,140131579,419210526,11677632⟩⟩
theorem plan11_1L_valid:Valid plan11_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan11_1L_cover:Covers 10 8 10 12 1 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan11_1L plan11_1L_valid (by unfold Priced;decide +kernel)
def plan11_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,8,10,12,1,138736025,12976116,140925924,10000000000,63109473664000,(1474802783977/19702872224563200),⟨0,0,0,0,419210526,140131579,419210526,11677632⟩⟩
theorem plan11_1R_valid:Valid plan11_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan11_1R_cover:Covers 10 8 10 12 1 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan11_1R plan11_1R_valid (by unfold Priced;decide +kernel)
theorem plan11_1_cover:Covers 10 8 10 12 1 (51380171/4194300) (103808921/8388600):=
  join plan11_1L_cover plan11_1R_cover
def plan11_2L:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,8,10,12,1,138604953,13041652,140925924,10000000000,63109473664000,(19658755355/262704962994176),⟨0,0,0,0,419210526,140131579,419210526,11677632⟩⟩
theorem plan11_2L_valid:Valid plan11_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan11_2L_cover:Covers 10 8 10 12 1 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan11_2L plan11_2L_valid (by unfold Priced;decide +kernel)
def plan11_2R:Plan:=⟨(208666421/16777200),(25/2),2,9,10,8,10,12,1,138473881,13107188,140520377,10000000000,63109473664000,(4422031557819/58938517933260800),⟨0,0,0,0,419210526,140131579,419210526,11677632⟩⟩
theorem plan11_2R_valid:Valid plan11_2R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan11_2R_cover:Covers 10 8 10 12 1 (208666421/16777200) (25/2):=
  cover_leaf plan11_2R plan11_2R_valid (by unfold Priced;decide +kernel)
theorem plan11_2_cover:Covers 10 8 10 12 1 (103808921/8388600) (25/2):=
  join plan11_2L_cover plan11_2R_cover
theorem cover11:Covers 10 8 10 12 1 (12582898/1048575) (25/2):=(join plan11_0_cover (join plan11_1_cover plan11_2_cover))
def plan12_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,8,11,12,1,121523103,12713971,156760503,10000000000,50940000000000,(1076116816871/21040038552797184),⟨1153125000,128125000,128125000,0,1209375000,1930802352,0,0⟩⟩
theorem plan12_0L_valid:Valid plan12_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan12_0L_cover:Covers 10 8 11 12 1 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan12_0L plan12_0L_valid (by unfold Priced;decide +kernel)
def plan12_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,9,10,8,11,12,1,138998171,12845043,140925924,10000000000,63275555550400,(2951190109451/39405744449126400),⟨369791667,0,123263889,0,528634259,553287037,0,12326389⟩⟩
theorem plan12_0R_valid:Valid plan12_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan12_0R_cover:Covers 10 8 11 12 1 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan12_0R plan12_0R_valid (by unfold Priced;decide +kernel)
theorem plan12_0_cover:Covers 10 8 11 12 1 (12582898/1048575) (51380171/4194300):=
 join plan12_0L_cover plan12_0R_cover
def plan12_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,8,11,12,1,138867099,12910579,140925924,10000000000,63275555550400,(983465948249/13135248149708800),⟨369791667,0,123263889,0,528634259,553287037,0,12326389⟩⟩
theorem plan12_1L_valid:Valid plan12_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan12_1L_cover:Covers 10 8 11 12 1 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan12_1L plan12_1L_valid (by unfold Priced;decide +kernel)
def plan12_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,8,11,12,1,138736025,12976116,140925924,10000000000,63275555550400,(1474802783977/19702872224563200),⟨369791667,0,123263889,0,528634259,553287037,0,12326389⟩⟩
theorem plan12_1R_valid:Valid plan12_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan12_1R_cover:Covers 10 8 11 12 1 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan12_1R plan12_1R_valid (by unfold Priced;decide +kernel)
theorem plan12_1_cover:Covers 10 8 11 12 1 (51380171/4194300) (103808921/8388600):=
  join plan12_1L_cover plan12_1R_cover
def plan12_2990:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,8,11,12,1,138604953,13041652,140925924,10000000000,63275555550400,(19658755355/262704962994176),⟨369791667,0,123263889,0,528634259,553287037,0,12326389⟩⟩
theorem plan12_2990_valid:Valid plan12_2990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan12_2990_cover:Covers 10 8 11 12 1 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan12_2990 plan12_2990_valid (by unfold Priced;decide +kernel)
def plan12_2991:Plan:=⟨(208666421/16777200),(25/2),2,9,10,8,11,12,1,138473881,13107188,140520377,10000000000,63275555550400,(4422031557819/58938517933260800),⟨369791667,0,123263889,0,528634259,553287037,0,12326389⟩⟩
theorem plan12_2991_valid:Valid plan12_2991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan12_2991_cover:Covers 10 8 11 12 1 (208666421/16777200) (25/2):=
  cover_leaf plan12_2991 plan12_2991_valid (by unfold Priced;decide +kernel)
theorem plan12_2_cover:Covers 10 8 11 12 1 (103808921/8388600) (25/2):=
 join plan12_2990_cover plan12_2991_cover
theorem cover12:Covers 10 8 11 12 1 (12582898/1048575) (25/2):=(join plan12_0_cover (join plan12_1_cover plan12_2_cover))
def plan13_0a:Plan:=⟨(12582898/1048575),(33903921/2796200),2,7,10,10,11,12,1,127435507,12713971,150945517,10000000000,54291000000000,(231209169077/3956946160844800),⟨63750000,0,63750000,0,724305556,2030084141,0,7968750⟩⟩
theorem plan13_0a_valid:Valid plan13_0a:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan13_0a_cover:Covers 10 10 11 12 1 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan13_0a plan13_0a_valid (by unfold Priced;decide +kernel)
def plan13_0b:Plan:=⟨(33903921/2796200),(51380171/4194300),2,9,10,10,11,12,1,138998171,12845043,140925924,10000000000,63031000000000,(2951190109451/39405744449126400),⟨88750000,0,88750000,0,496750000,541125000,0,11093750⟩⟩
theorem plan13_0b_valid:Valid plan13_0b:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan13_0b_cover:Covers 10 10 11 12 1 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan13_0b plan13_0b_valid (by unfold Priced;decide +kernel)
def plan13_1:Plan:=⟨(51380171/4194300),(103808921/8388600),2,9,10,10,11,12,1,138736025,12976116,140925924,10000000000,63031000000000,(1474802783977/19702872224563200),⟨88750000,0,88750000,0,496750000,541125000,0,11093750⟩⟩
theorem plan13_1_valid:Valid plan13_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan13_1_cover:Covers 10 10 11 12 1 (51380171/4194300) (103808921/8388600):=
  cover_leaf plan13_1 plan13_1_valid (by unfold Priced;decide +kernel)
def plan13_2L:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,10,11,12,1,138604953,13041652,140925924,10000000000,63031000000000,(19658755355/262704962994176),⟨88750000,0,88750000,0,496750000,541125000,0,11093750⟩⟩
theorem plan13_2L_valid:Valid plan13_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan13_2L_cover:Covers 10 10 11 12 1 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan13_2L plan13_2L_valid (by unfold Priced;decide +kernel)
def plan13_2R:Plan:=⟨(208666421/16777200),(25/2),2,9,10,10,11,12,1,138473881,13107188,140520377,10000000000,63031000000000,(4422031557819/58938517933260800),⟨88750000,0,88750000,0,496750000,541125000,0,11093750⟩⟩
theorem plan13_2R_valid:Valid plan13_2R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan13_2R_cover:Covers 10 10 11 12 1 (208666421/16777200) (25/2):=
  cover_leaf plan13_2R plan13_2R_valid (by unfold Priced;decide +kernel)
theorem plan13_2_cover:Covers 10 10 11 12 1 (103808921/8388600) (25/2):=
  join plan13_2L_cover plan13_2R_cover
theorem cover13:Covers 10 10 11 12 1 (12582898/1048575) (25/2):=(join (join plan13_0a_cover plan13_0b_cover) (join plan13_1_cover plan13_2_cover))
def plan14_0:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,6,8,10,1,119804999,10616821,166943356,10000000000,46140624993600,(12359391633849/280084474337689600),⟨1271679687,171289062,195507812,0,1178125000,36328125,1202343750,6054688⟩⟩
theorem plan14_0_valid:Valid plan14_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_0_cover:Covers 8 6 8 10 1 (10485748/1048575) (28311521/2796200):=
  cover_leaf plan14_0 plan14_0_valid (by unfold Priced;decide +kernel)
def plan14_1:Plan:=⟨(28311521/2796200),(42991571/4194300),2,9,8,6,8,10,1,143192471,10747893,144256565,10000000000,62826875457600,(2242610444077/30252794380288000),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_1_valid:Valid plan14_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_1_cover:Covers 8 6 8 10 1 (28311521/2796200) (42991571/4194300):=
  cover_leaf plan14_1 plan14_1_valid (by unfold Priced;decide +kernel)
def plan14_2L:Plan:=⟨(42991571/4194300),(57671621/5592400),2,9,8,6,8,10,1,143061399,10813429,144256565,10000000000,62826875457600,(2241979299629/30252794380288000),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_2L_valid:Valid plan14_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_2L_cover:Covers 8 6 8 10 1 (42991571/4194300) (57671621/5592400):=
  cover_leaf plan14_2L plan14_2L_valid (by unfold Priced;decide +kernel)
def plan14_2R:Plan:=⟨(57671621/5592400),(87031721/8388600),2,9,8,6,8,10,1,142930325,10878966,144256565,10000000000,62826875457600,(4482696291101/60505588760576000),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_2R_valid:Valid plan14_2R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_2R_cover:Covers 8 6 8 10 1 (57671621/5592400) (87031721/8388600):=
  cover_leaf plan14_2R plan14_2R_valid (by unfold Priced;decide +kernel)
theorem plan14_2_cover:Covers 8 6 8 10 1 (42991571/4194300) (87031721/8388600):=
  join plan14_2L_cover plan14_2R_cover
def plan14_3a:Plan:=⟨(87031721/8388600),(175112021/16777200),2,9,8,6,8,10,1,142799253,10944502,144256565,10000000000,62826875457600,(896286800441/12101117752115200),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_3a_valid:Valid plan14_3a:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_3a_cover:Covers 8 6 8 10 1 (87031721/8388600) (175112021/16777200):=
  cover_leaf plan14_3a plan14_3a_valid (by unfold Priced;decide +kernel)
def plan14_3b:Plan:=⟨(175112021/16777200),(21/2),2,9,8,6,8,10,1,142668181,11010038,143831651,10000000000,62826875457600,(4480171713309/60327366911590400),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_3b_valid:Valid plan14_3b:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_3b_cover:Covers 8 6 8 10 1 (175112021/16777200) (21/2):=
  cover_leaf plan14_3b plan14_3b_valid (by unfold Priced;decide +kernel)
theorem cover14:Covers 8 6 8 10 1 (10485748/1048575) (21/2):=(join (join plan14_0_cover plan14_1_cover) (join plan14_2_cover (join plan14_3a_cover plan14_3b_cover)))
def plan15_0:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,6,9,10,1,119804999,10616821,166943356,10000000000,46198749987200,(12359391633849/280084474337689600),⟨1253515625,153125000,213671875,0,1178125000,1822555730,0,6054688⟩⟩
theorem plan15_0_valid:Valid plan15_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_0_cover:Covers 8 6 9 10 1 (10485748/1048575) (28311521/2796200):=
  cover_leaf plan15_0 plan15_0_valid (by unfold Priced;decide +kernel)
def plan15_1L:Plan:=⟨(28311521/2796200),(34183541/3355440),2,5,8,6,9,10,1,119673927,10682357,166943356,10000000000,46198749987200,(12355857801657/280084474337689600),⟨1253515625,153125000,213671875,0,1238671875,1238671875,0,6054688⟩⟩
theorem plan15_1L_valid:Valid plan15_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_1L_cover:Covers 8 6 9 10 1 (28311521/2796200) (34183541/3355440):=
  cover_leaf plan15_1L plan15_1L_valid (by unfold Priced;decide +kernel)
def plan15_1R:Plan:=⟨(34183541/3355440),(42991571/4194300),2,5,8,6,9,10,1,119542855,10747893,166374547,10000000000,46198749987200,(2470464793893/55826034238423040),⟨1253515625,153125000,213671875,0,1238671875,1238671875,0,6054688⟩⟩
theorem plan15_1R_valid:Valid plan15_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_1R_cover:Covers 8 6 9 10 1 (34183541/3355440) (42991571/4194300):=
  cover_leaf plan15_1R plan15_1R_valid (by unfold Priced;decide +kernel)
theorem plan15_1_cover:Covers 8 6 9 10 1 (28311521/2796200) (42991571/4194300):=
  join plan15_1L_cover plan15_1R_cover
def plan15_2L:Plan:=⟨(42991571/4194300),(57671621/5592400),2,11,8,6,9,10,1,154886207,10813429,135453002,10000000000,72433750240000,(42458792196183/454504854480486400),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem plan15_2L_valid:Valid plan15_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_2L_cover:Covers 8 6 9 10 1 (42991571/4194300) (57671621/5592400):=
  cover_leaf plan15_2L plan15_2L_valid (by unfold Priced;decide +kernel)
def plan15_2R:Plan:=⟨(57671621/5592400),(87031721/8388600),2,11,8,6,9,10,1,154755133,10878966,135078300,10000000000,72433750240000,(14148993662323/151082521067520000),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem plan15_2R_valid:Valid plan15_2R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_2R_cover:Covers 8 6 9 10 1 (57671621/5592400) (87031721/8388600):=
  cover_leaf plan15_2R plan15_2R_valid (by unfold Priced;decide +kernel)
theorem plan15_2_cover:Covers 8 6 9 10 1 (42991571/4194300) (87031721/8388600):=
  join plan15_2L_cover plan15_2R_cover
def plan15_3990:Plan:=⟨(87031721/8388600),(175112021/16777200),2,11,8,6,9,10,1,154624061,10944502,135078300,10000000000,72433750240000,(14145056652659/151082521067520000),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem plan15_3990_valid:Valid plan15_3990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_3990_cover:Covers 8 6 9 10 1 (87031721/8388600) (175112021/16777200):=
  cover_leaf plan15_3990 plan15_3990_valid (by unfold Priced;decide +kernel)
def plan15_3991:Plan:=⟨(175112021/16777200),(21/2),2,11,8,6,9,10,1,154492989,11010038,135078300,10000000000,72433750240000,(942741309533/10072168071168000),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem plan15_3991_valid:Valid plan15_3991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_3991_cover:Covers 8 6 9 10 1 (175112021/16777200) (21/2):=
  cover_leaf plan15_3991 plan15_3991_valid (by unfold Priced;decide +kernel)
theorem plan15_3_cover:Covers 8 6 9 10 1 (87031721/8388600) (21/2):=
 join plan15_3990_cover plan15_3991_cover
theorem cover15:Covers 8 6 9 10 1 (10485748/1048575) (21/2):=(join (join plan15_0_cover plan15_1_cover) (join plan15_2_cover plan15_3_cover))
def plan16_0L:Plan:=⟨(6291448/1048575),(105770743/17318400),2,5,4,4,5,6,0,128230465,6404088,176603836,10000000000,44122000000000,(12720576357577/296292070300057600),⟨241875000,0,241875000,0,538636364,1908618391,0,40312500⟩⟩
theorem plan16_0L_valid:Valid plan16_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_0L_cover:Covers 4 4 5 6 0 (6291448/1048575) (105770743/17318400):=
  cover_leaf plan16_0L plan16_0L_valid (by unfold Priced;decide +kernel)
def plan16_0R:Plan:=⟨(105770743/17318400),(111218823/17895680),2,5,4,4,5,6,0,128005185,6516728,176603836,10000000000,44122000000000,(12713609123017/296292070300057600),⟨241875000,0,241875000,0,780511364,780511364,0,40312500⟩⟩
theorem plan16_0R_valid:Valid plan16_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_0R_cover:Covers 4 4 5 6 0 (105770743/17318400) (111218823/17895680):=
  cover_leaf plan16_0R plan16_0R_valid (by unfold Priced;decide +kernel)
theorem plan16_0_cover:Covers 4 4 5 6 0 (6291448/1048575) (111218823/17895680):=
 join plan16_0L_cover plan16_0R_cover
def plan16_1:Plan:=⟨(111218823/17895680),(3394236347/536870400),2,5,4,4,5,6,0,127779905,6629368,175967420,10000000000,44122000000000,(25381996026563/590448682860544000),⟨241875000,0,241875000,0,780511364,780511364,0,40312500⟩⟩
theorem plan16_1_valid:Valid plan16_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_1_cover:Covers 4 4 5 6 0 (111218823/17895680) (3394236347/536870400):=
  cover_leaf plan16_1 plan16_1_valid (by unfold Priced;decide +kernel)
def plan16_2:Plan:=⟨(3394236347/536870400),(862977001/134217600),2,9,4,4,5,6,0,151204241,6742008,151413571,10000000000,60442000028800,(2304446197401/31753727324979200),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem plan16_2_valid:Valid plan16_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_2_cover:Covers 4 4 5 6 0 (3394236347/536870400) (862977001/134217600):=
  cover_leaf plan16_2 plan16_2_valid (by unfold Priced;decide +kernel)
def plan16_3:Plan:=⟨(862977001/134217600),(1169859887/178956800),2,9,4,4,5,6,0,150978961,6854648,150945517,10000000000,60442000028800,(368075145615/5064891085881344),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem plan16_3_valid:Valid plan16_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_3_cover:Covers 4 4 5 6 0 (862977001/134217600) (1169859887/178956800):=
  cover_leaf plan16_3 plan16_3_valid (by unfold Priced;decide +kernel)
def plan16_4:Plan:=⟨(1169859887/178956800),(1783625659/268435200),2,9,4,4,5,6,0,150753681,6967288,150945517,10000000000,60442000028800,(1839415719883/25324455429406720),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem plan16_4_valid:Valid plan16_4:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_4_cover:Covers 4 4 5 6 0 (1169859887/178956800) (1783625659/268435200):=
  cover_leaf plan16_4 plan16_4_valid (by unfold Priced;decide +kernel)
def plan16_5:Plan:=⟨(1783625659/268435200),(153441443/22369600),0,5,4,4,5,6,0,118248079,7192568,185316829,10000000000,36194000000000,(135769536253/4857969482137600),⟨0,0,0,0,0,886875000,0,147812500⟩⟩
theorem plan16_5_valid:Valid plan16_5:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_5_cover:Covers 4 4 5 6 0 (1783625659/268435200) (153441443/22369600):=
  cover_leaf plan16_5 plan16_5_valid (by unfold Priced;decide +kernel)
def plan16_6:Plan:=⟨(153441443/22369600),(258997993/33554400),0,5,4,4,5,6,0,118248079,8093688,180521152,10000000000,36194000000000,(135769536253/4732253686988800),⟨0,0,0,0,0,886875000,0,147812500⟩⟩
theorem plan16_6_valid:Valid plan16_6:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_6_cover:Covers 4 4 5 6 0 (153441443/22369600) (258997993/33554400):=
  cover_leaf plan16_6 plan16_6_valid (by unfold Priced;decide +kernel)
def plan16_7:Plan:=⟨(258997993/33554400),(151/16),0,5,4,4,5,6,0,118248079,9895927,171637772,10000000000,36194000000000,(135769536253/4499381210316800),⟨0,0,0,0,0,886875000,0,147812500⟩⟩
theorem plan16_7_valid:Valid plan16_7:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_7_cover:Covers 4 4 5 6 0 (258997993/33554400) (151/16):=
  cover_leaf plan16_7 plan16_7_valid (by unfold Priced;decide +kernel)
theorem cover16:Covers 4 4 5 6 0 (6291448/1048575) (151/16):=(join (join (join plan16_0_cover plan16_1_cover) (join plan16_2_cover plan16_3_cover)) (join (join plan16_4_cover plan16_5_cover) (join plan16_6_cover plan16_7_cover)))
def plan17_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,4,10,12,0,121523103,12713971,156760503,10000000000,50940000000000,(1076116816871/21040038552797184),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan17_0L_valid:Valid plan17_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_0L_cover:Covers 10 4 10 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan17_0L plan17_0L_valid (by unfold Priced;decide +kernel)
def plan17_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,6,10,4,10,12,0,121260959,12845043,156258864,10000000000,50940000000000,(5377708102531/104863548529704960),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan17_0R_valid:Valid plan17_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_0R_cover:Covers 10 4 10 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan17_0R plan17_0R_valid (by unfold Priced;decide +kernel)
theorem plan17_0_cover:Covers 10 4 10 12 0 (12582898/1048575) (51380171/4194300):=
 join plan17_0L_cover plan17_0R_cover
def plan17_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,4,10,12,0,138867099,12910579,140925924,10000000000,64270000000000,(983465948249/13135248149708800),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan17_1L_valid:Valid plan17_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_1L_cover:Covers 10 4 10 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan17_1L plan17_1L_valid (by unfold Priced;decide +kernel)
def plan17_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,4,10,12,0,138736025,12976116,140925924,10000000000,64270000000000,(1474802783977/19702872224563200),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan17_1R_valid:Valid plan17_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_1R_cover:Covers 10 4 10 12 0 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan17_1R plan17_1R_valid (by unfold Priced;decide +kernel)
theorem plan17_1_cover:Covers 10 4 10 12 0 (51380171/4194300) (103808921/8388600):=
  join plan17_1L_cover plan17_1R_cover
def plan17_2:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,4,10,12,0,138604953,13041652,140925924,10000000000,64270000000000,(19658755355/262704962994176),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan17_2_valid:Valid plan17_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_2_cover:Covers 10 4 10 12 0 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan17_2 plan17_2_valid (by unfold Priced;decide +kernel)
def plan17_3L:Plan:=⟨(208666421/16777200),(418381421/33554400),2,9,10,4,10,12,0,138539417,13074420,140925924,10000000000,64270000000000,(1474208585449/19702872224563200),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan17_3L_valid:Valid plan17_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_3L_cover:Covers 10 4 10 12 0 (208666421/16777200) (418381421/33554400):=
  cover_leaf plan17_3L plan17_3L_valid (by unfold Priced;decide +kernel)
def plan17_3R:Plan:=⟨(418381421/33554400),(25/2),2,9,10,4,10,12,0,138473881,13107188,140520377,10000000000,64270000000000,(4422031557819/58938517933260800),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan17_3R_valid:Valid plan17_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_3R_cover:Covers 10 4 10 12 0 (418381421/33554400) (25/2):=
  cover_leaf plan17_3R plan17_3R_valid (by unfold Priced;decide +kernel)
theorem plan17_3_cover:Covers 10 4 10 12 0 (208666421/16777200) (25/2):=
  join plan17_3L_cover plan17_3R_cover
theorem cover17:Covers 10 4 10 12 0 (12582898/1048575) (25/2):=(join (join plan17_0_cover plan17_1_cover) (join plan17_2_cover plan17_3_cover))
def plan18_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,4,11,12,0,121523103,12713971,156760503,10000000000,50940000000000,(1076116816871/21040038552797184),⟨1153125000,128125000,128125000,0,1209375000,1930802352,0,0⟩⟩
theorem plan18_0L_valid:Valid plan18_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_0L_cover:Covers 10 4 11 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan18_0L plan18_0L_valid (by unfold Priced;decide +kernel)
def plan18_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,9,10,4,11,12,0,138998171,12845043,140925924,10000000000,64270000000000,(2951190109451/39405744449126400),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_0R_valid:Valid plan18_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_0R_cover:Covers 10 4 11 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan18_0R plan18_0R_valid (by unfold Priced;decide +kernel)
theorem plan18_0_cover:Covers 10 4 11 12 0 (12582898/1048575) (51380171/4194300):=
 join plan18_0L_cover plan18_0R_cover
def plan18_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,4,11,12,0,138867099,12910579,140925924,10000000000,64270000000000,(983465948249/13135248149708800),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_1L_valid:Valid plan18_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_1L_cover:Covers 10 4 11 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan18_1L plan18_1L_valid (by unfold Priced;decide +kernel)
def plan18_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,4,11,12,0,138736025,12976116,140925924,10000000000,64270000000000,(1474802783977/19702872224563200),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_1R_valid:Valid plan18_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_1R_cover:Covers 10 4 11 12 0 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan18_1R plan18_1R_valid (by unfold Priced;decide +kernel)
theorem plan18_1_cover:Covers 10 4 11 12 0 (51380171/4194300) (103808921/8388600):=
  join plan18_1L_cover plan18_1R_cover
def plan18_2:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,4,11,12,0,138604953,13041652,140925924,10000000000,64270000000000,(19658755355/262704962994176),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_2_valid:Valid plan18_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_2_cover:Covers 10 4 11 12 0 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan18_2 plan18_2_valid (by unfold Priced;decide +kernel)
def plan18_3L:Plan:=⟨(208666421/16777200),(418381421/33554400),2,9,10,4,11,12,0,138539417,13074420,140925924,10000000000,64270000000000,(1474208585449/19702872224563200),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_3L_valid:Valid plan18_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_3L_cover:Covers 10 4 11 12 0 (208666421/16777200) (418381421/33554400):=
  cover_leaf plan18_3L plan18_3L_valid (by unfold Priced;decide +kernel)
def plan18_3R:Plan:=⟨(418381421/33554400),(25/2),2,9,10,4,11,12,0,138473881,13107188,140520377,10000000000,64270000000000,(4422031557819/58938517933260800),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_3R_valid:Valid plan18_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_3R_cover:Covers 10 4 11 12 0 (418381421/33554400) (25/2):=
  cover_leaf plan18_3R plan18_3R_valid (by unfold Priced;decide +kernel)
theorem plan18_3_cover:Covers 10 4 11 12 0 (208666421/16777200) (25/2):=
  join plan18_3L_cover plan18_3R_cover
theorem cover18:Covers 10 4 11 12 0 (12582898/1048575) (25/2):=(join (join plan18_0_cover plan18_1_cover) (join plan18_2_cover plan18_3_cover))
def plan19_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,4,9,12,0,121523103,12713971,156760503,10000000000,50940000000000,(1076116816871/21040038552797184),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan19_0L_valid:Valid plan19_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_0L_cover:Covers 10 4 9 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan19_0L plan19_0L_valid (by unfold Priced;decide +kernel)
def plan19_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,6,10,4,9,12,0,121260959,12845043,156258864,10000000000,50940000000000,(5377708102531/104863548529704960),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan19_0R_valid:Valid plan19_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_0R_cover:Covers 10 4 9 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan19_0R plan19_0R_valid (by unfold Priced;decide +kernel)
theorem plan19_0_cover:Covers 10 4 9 12 0 (12582898/1048575) (51380171/4194300):=
 join plan19_0L_cover plan19_0R_cover
def plan19_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,4,9,12,0,138867099,12910579,140925924,10000000000,64270000000000,(983465948249/13135248149708800),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan19_1L_valid:Valid plan19_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_1L_cover:Covers 10 4 9 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan19_1L plan19_1L_valid (by unfold Priced;decide +kernel)
def plan19_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,4,9,12,0,138736025,12976116,140925924,10000000000,64270000000000,(1474802783977/19702872224563200),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan19_1R_valid:Valid plan19_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_1R_cover:Covers 10 4 9 12 0 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan19_1R plan19_1R_valid (by unfold Priced;decide +kernel)
theorem plan19_1_cover:Covers 10 4 9 12 0 (51380171/4194300) (103808921/8388600):=
  join plan19_1L_cover plan19_1R_cover
def plan19_2:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,4,9,12,0,138604953,13041652,140925924,10000000000,64270000000000,(19658755355/262704962994176),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan19_2_valid:Valid plan19_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_2_cover:Covers 10 4 9 12 0 (103808921/8388600) (208666421/16777200):=
  cover_leaf plan19_2 plan19_2_valid (by unfold Priced;decide +kernel)
def plan19_3L:Plan:=⟨(208666421/16777200),(418381421/33554400),2,9,10,4,9,12,0,138539417,13074420,140925924,10000000000,64270000000000,(1474208585449/19702872224563200),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan19_3L_valid:Valid plan19_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_3L_cover:Covers 10 4 9 12 0 (208666421/16777200) (418381421/33554400):=
  cover_leaf plan19_3L plan19_3L_valid (by unfold Priced;decide +kernel)
def plan19_3R:Plan:=⟨(418381421/33554400),(25/2),2,9,10,4,9,12,0,138473881,13107188,140520377,10000000000,64270000000000,(4422031557819/58938517933260800),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan19_3R_valid:Valid plan19_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_3R_cover:Covers 10 4 9 12 0 (418381421/33554400) (25/2):=
  cover_leaf plan19_3R plan19_3R_valid (by unfold Priced;decide +kernel)
theorem plan19_3_cover:Covers 10 4 9 12 0 (208666421/16777200) (25/2):=
  join plan19_3L_cover plan19_3R_cover
theorem cover19:Covers 10 4 9 12 0 (12582898/1048575) (25/2):=(join (join plan19_0_cover plan19_1_cover) (join plan19_2_cover plan19_3_cover))
def coverX20:Plan:=⟨(7340023/1048575),(71/10),2,4,4,4,6,7,0,120236471,7444883,181190997,10000000000,40571818225600,(11392867768873/303988049392435200),⟨0,0,0,0,756250000,1768773654,236647727,33806818⟩⟩
theorem coverX20_valid:Valid coverX20:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX20_cover:Covers 4 4 6 7 0 (7340023/1048575) (71/10):=
  cover_leaf coverX20 coverX20_valid (by unfold Priced;decide +kernel)
def coverX21:Plan:=⟨(287/25),(577/50),2,13,8,6,10,11,0,164136761,12100556,125690492,10000000000,83082009801600,(1543251182311/13179603333939200),⟨1094822304,30729167,235294118,0,0,204564951,0,18596814⟩⟩
theorem coverX21_valid:Valid coverX21:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_cover:Covers 8 6 10 11 0 (287/25) (577/50):=
  cover_leaf coverX21 coverX21_valid (by unfold Priced;decide +kernel)
def coverX22:Plan:=⟨(13631473/1048575),(131/10),2,7,10,8,12,13,0,125390783,13736333,149558558,10000000000,55240476216000,(14705528339811/250917623221452800),⟨1393601190,153125000,156994048,0,978846154,1959245554,0,297619⟩⟩
theorem coverX22_valid:Valid coverX22:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX22_cover:Covers 10 8 12 13 0 (13631473/1048575) (131/10):=
  cover_leaf coverX22 coverX22_valid (by unfold Priced;decide +kernel)
def coverX23:Plan:=⟨(25/2),(63/5),2,13,10,10,11,12,1,161913783,13212045,124409551,10000000000,82792576032000,(4905778297183/41744918191800320),⟨535227273,59469697,59469697,0,0,172443182,0,14370265⟩⟩
theorem coverX23_valid:Valid coverX23:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX23_cover:Covers 10 10 11 12 1 (25/2) (63/5):=
  cover_leaf coverX23 coverX23_valid (by unfold Priced;decide +kernel)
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
def recovery20 (c:T3Cert):Bool:=
 c.d2 == 4 && c.dg == 4 && c.d1 == 6 && c.hasDStar && c.dStar == 7 && c.mode == 0 && c.cLoNum == 7340023 && c.cLoDen == 1048575 && c.cHiNum == 71 && c.cHiDen == 10
def recovery21 (c:T3Cert):Bool:=
 c.d2 == 8 && c.dg == 6 && c.d1 == 10 && c.hasDStar && c.dStar == 11 && c.mode == 0 && c.cLoNum == 287 && c.cLoDen == 25 && c.cHiNum == 577 && c.cHiDen == 50
def recovery22 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 8 && c.d1 == 12 && c.hasDStar && c.dStar == 13 && c.mode == 0 && c.cLoNum == 13631473 && c.cLoDen == 1048575 && c.cHiNum == 131 && c.cHiDen == 10
def recovery23 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 10 && c.d1 == 11 && c.hasDStar && c.dStar == 12 && c.mode == 1 && c.cLoNum == 25 && c.cLoDen == 2 && c.cHiNum == 63 && c.cHiDen == 5
def recoveryRow (c:T3Cert):Bool:=
 recovery0 c || (recovery1 c || (recovery2 c || (recovery3 c || (recovery4 c || (recovery5 c || (recovery6 c || (recovery7 c || (recovery8 c || (recovery9 c || (recovery10 c || (recovery11 c || (recovery12 c || (recovery13 c || (recovery14 c || (recovery15 c || (recovery16 c || (recovery17 c || (recovery18 c || (recovery19 c || (recovery20 c || (recovery21 c || (recovery22 c || recovery23 c))))))))))))))))))))))
def t2RecoveryRow (c:T2Cert):Bool:=
 c.d1 == 1 && c.d2 == 0 &&
  c.cLoNum == 23 && c.cLoDen == 10 && c.cHiNum == 29 && c.cHiDen == 10
structure T2Profile {E:Type*} [Fintype E] (k:E→ℕ) (S:Finset E) (c:ℚ):Prop where
 many:A≤S.card
 f1Fit:(∑ i∈S,((2*k i-1:ℕ):ℚ))≤(c-1)*wY+1
 lc1Lead:(∑ i,((2*k i-1-1:ℕ):ℚ))≤(c-2)*wY+1
def Recovery {E:Type*} [Fintype E] (WF:ℕ) (k:E→ℕ) (fits:Finset E):Prop:=
 (∃ (d2 dg d1 ds mode:ℕ) (l u:ℚ),Covers d2 dg d1 ds mode l u ∧
  ∃ r:E→ℕ,∃ g:ℚ,l≤(WF:ℚ)/wY∧(WF:ℚ)/wY≤u ∧
  (dg:ℚ)≤g∧g≤top d2 dg d1 ((WF:ℚ)/wY)∧Profile d2 dg d1 ds mode k r fits ((WF:ℚ)/wY) g) ∨
 ((23:ℚ)/10≤(WF:ℚ)/wY∧(WF:ℚ)/wY≤29/10∧T2Profile k fits ((WF:ℚ)/wY))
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
 have loN:c.cLoNum=23:=by clear * - recover;tauto
 have loD:c.cLoDen=10:=by clear * - recover;tauto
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
 rcases recover with tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag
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
  have loN:c.cLoNum=287:=by clear * - tag;tauto
  have loD:c.cLoDen=25:=by clear * - tag;tauto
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
  have hiN:c.cHiNum=131:=by clear * - tag;tauto
  have hiD:c.cHiDen=10:=by clear * - tag;tauto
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
 (3943019888695:ℚ)/54940562955436032+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 106453556 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (23/10)<t2Quotient (23/10)∧t2Objective (12/5)<t2Quotient (12/5):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(23:ℚ)/10≤c) (hi:c≤12/5)
  (h:T2Profile k S c):
  (3943019888695:ℚ)/54940562955436032+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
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
 let t:=(c-23/10)/(12/5-23/10)
 have den:(0:ℚ)<12/5-23/10:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1-t)*(23/10)+t*(12/5):=by dsimp[t];field_simp[den.ne'];ring
 have aff:t2Objective c=(1-t)*t2Objective (23/10)+t*t2Objective (12/5):=by
  rw[cl];unfold t2Objective t2RawLinear;ring
 have sec:(1-t)*t2Quotient (23/10)+t*t2Quotient (12/5)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 106453556 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 106453556 8*(106453556/(wY-1))+N*rankKerD 39 8*(457+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((3943019888695:ℚ)/54940562955436032)*N*441*237620879:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤457):
  localSize (mult 21 3 7 k) 8 1 T-localSize (mult 21 3 7 k-k) 6 1 (T-H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
 let μ:=mult 21 3 7 k
 let a:=rankKerD (μ-k) 6
 have μmax:μ≤39:=mult_le 21 3 7 k (by decide)
 have hA:a≤rankKerD 39 8:=
  ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H≤rankKerD 39 8*(457+8+2*39):=by
  have h₁:6+2*(μ-k)+H≤457+8+2*39:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ-k) 6:ℤ)+a*H≤(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
 unfold localSize
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
def t2Degree:ℕ:=(2*106453556+8*(2516580-2*(wY-1)))/wY
def t2Height:ℕ:=2*237620879+8*457
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤457)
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
  rw[div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num[wY])
 have wf:f.WF≤2516580:=by exact_mod_cast wfQ
 have ww:f.WF≤106453556:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 106453556 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(3943019888695:ℚ)/54940562955436032+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 106453556 8:ℚ)-varsKerDExact wY (106453556-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 106453556 8:ℚ)-varsKerDExact wY (106453556-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤237620879:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 237620879 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (237620879-mixed 1 f.F))) <
   sourceSize wY 106453556 8 1 237620879-sourceSize wY (106453556-f.WF) 6 1 (237620879-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 106453556 8:ℤ)-varsKerDExact wY (106453556-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 237620879 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (237620879-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(237620879+1)+(N:ℤ)*(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 237620879 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 237620879 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (237620879-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(237620879+1) +
    (N:ℚ)*(rankKerD 39 8:ℚ)*((457+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 106453556 8:ℚ)≤(varsKerDExact wY 106453556 8:ℚ)*(106453556/(wY-1):ℕ):=by
   exact_mod_cast global_cost 106453556 8
  have cof:(varsKerDExact wY (106453556-f.WF) 6:ℚ)*((237620879:ℚ)-H+1) ≤
    (varsKerDExact wY (106453556-f.WF) 6:ℚ)*(237620879+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (106453556-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((3943019888695:ℚ)/54940562955436032)*N*441*(237620879+1):=by
   have hpos:(0:ℚ)<((3943019888695:ℚ)/54940562955436032)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 106453556 8:ℚ)*(106453556/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 8:ℚ)*((457+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((3943019888695:ℚ)/54940562955436032)*N*441*(237620879+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(237620879+1)<(V:ℚ)*(237620879+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<237620879+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 106453556 8 1 237620879 -
    sourceSize wY (106453556-f.WF) 6 1 (237620879-H):ℤ):ℚ) =
    (varsKerDExact wY 106453556 8:ℚ)*(237620879+1)-gMoment wY 106453556 8 -
    ((varsKerDExact wY (106453556-f.WF) 6:ℚ)*((237620879:ℚ)-H+1) -
     gMoment wY (106453556-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤237620879:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:106453556/(wY-1)≤237620879-mixed 1 f.F+1:=by
  have hcap:457+106453556/(wY-1)≤237620879:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤237620879-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 106453556 237620879 2516580 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤457)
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
 (2251259250805:ℚ)/31394607403106304+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 106138982 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (12/5)<t2Quotient (12/5)∧t2Objective (5/2)<t2Quotient (5/2):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(12:ℚ)/5≤c) (hi:c≤5/2)
  (h:T2Profile k S c):
  (2251259250805:ℚ)/31394607403106304+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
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
  B6402ProfileSecant.vquotLbQ_ge_secant 106138982 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 106138982 8*(106138982/(wY-1))+N*rankKerD 39 8*(457+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((2251259250805:ℚ)/31394607403106304)*N*441*237620879:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤457):
  localSize (mult 21 3 7 k) 8 1 T-localSize (mult 21 3 7 k-k) 6 1 (T-H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
 let μ:=mult 21 3 7 k
 let a:=rankKerD (μ-k) 6
 have μmax:μ≤39:=mult_le 21 3 7 k (by decide)
 have hA:a≤rankKerD 39 8:=
  ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H≤rankKerD 39 8*(457+8+2*39):=by
  have h₁:6+2*(μ-k)+H≤457+8+2*39:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ-k) 6:ℤ)+a*H≤(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
 unfold localSize
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
def t2Degree:ℕ:=(2*106138982+8*(2621438-2*(wY-1)))/wY
def t2Height:ℕ:=2*237620879+8*457
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤457)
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
 have ww:f.WF≤106138982:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 106138982 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(2251259250805:ℚ)/31394607403106304+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 106138982 8:ℚ)-varsKerDExact wY (106138982-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 106138982 8:ℚ)-varsKerDExact wY (106138982-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤237620879:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 237620879 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (237620879-mixed 1 f.F))) <
   sourceSize wY 106138982 8 1 237620879-sourceSize wY (106138982-f.WF) 6 1 (237620879-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 106138982 8:ℤ)-varsKerDExact wY (106138982-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 237620879 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (237620879-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(237620879+1)+(N:ℤ)*(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 237620879 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 237620879 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (237620879-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(237620879+1) +
    (N:ℚ)*(rankKerD 39 8:ℚ)*((457+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 106138982 8:ℚ)≤(varsKerDExact wY 106138982 8:ℚ)*(106138982/(wY-1):ℕ):=by
   exact_mod_cast global_cost 106138982 8
  have cof:(varsKerDExact wY (106138982-f.WF) 6:ℚ)*((237620879:ℚ)-H+1) ≤
    (varsKerDExact wY (106138982-f.WF) 6:ℚ)*(237620879+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (106138982-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((2251259250805:ℚ)/31394607403106304)*N*441*(237620879+1):=by
   have hpos:(0:ℚ)<((2251259250805:ℚ)/31394607403106304)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 106138982 8:ℚ)*(106138982/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 8:ℚ)*((457+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((2251259250805:ℚ)/31394607403106304)*N*441*(237620879+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(237620879+1)<(V:ℚ)*(237620879+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<237620879+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 106138982 8 1 237620879 -
    sourceSize wY (106138982-f.WF) 6 1 (237620879-H):ℤ):ℚ) =
    (varsKerDExact wY 106138982 8:ℚ)*(237620879+1)-gMoment wY 106138982 8 -
    ((varsKerDExact wY (106138982-f.WF) 6:ℚ)*((237620879:ℚ)-H+1) -
     gMoment wY (106138982-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤237620879:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:106138982/(wY-1)≤237620879-mixed 1 f.F+1:=by
  have hcap:457+106138982/(wY-1)≤237620879:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤237620879-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 106138982 237620879 2621438 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤457)
  (fits:Finset I) (lo:(12:ℚ)/5≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤5/2)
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
 (3931076792785:ℚ)/54940562955436032+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 105824411 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (5/2)<t2Quotient (5/2)∧t2Objective (13/5)<t2Quotient (13/5):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(5:ℚ)/2≤c) (hi:c≤13/5)
  (h:T2Profile k S c):
  (3931076792785:ℚ)/54940562955436032+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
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
  B6402ProfileSecant.vquotLbQ_ge_secant 105824411 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 105824411 8*(105824411/(wY-1))+N*rankKerD 39 8*(457+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((3931076792785:ℚ)/54940562955436032)*N*441*237620879:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤457):
  localSize (mult 21 3 7 k) 8 1 T-localSize (mult 21 3 7 k-k) 6 1 (T-H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
 let μ:=mult 21 3 7 k
 let a:=rankKerD (μ-k) 6
 have μmax:μ≤39:=mult_le 21 3 7 k (by decide)
 have hA:a≤rankKerD 39 8:=
  ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H≤rankKerD 39 8*(457+8+2*39):=by
  have h₁:6+2*(μ-k)+H≤457+8+2*39:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ-k) 6:ℤ)+a*H≤(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
 unfold localSize
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
def t2Degree:ℕ:=(2*105824411+8*(2726295-2*(wY-1)))/wY
def t2Height:ℕ:=2*237620879+8*457
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤457)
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
 have ww:f.WF≤105824411:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 105824411 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(3931076792785:ℚ)/54940562955436032+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 105824411 8:ℚ)-varsKerDExact wY (105824411-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 105824411 8:ℚ)-varsKerDExact wY (105824411-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤237620879:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 237620879 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (237620879-mixed 1 f.F))) <
   sourceSize wY 105824411 8 1 237620879-sourceSize wY (105824411-f.WF) 6 1 (237620879-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 105824411 8:ℤ)-varsKerDExact wY (105824411-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 237620879 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (237620879-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(237620879+1)+(N:ℤ)*(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 237620879 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 237620879 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (237620879-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(237620879+1) +
    (N:ℚ)*(rankKerD 39 8:ℚ)*((457+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 105824411 8:ℚ)≤(varsKerDExact wY 105824411 8:ℚ)*(105824411/(wY-1):ℕ):=by
   exact_mod_cast global_cost 105824411 8
  have cof:(varsKerDExact wY (105824411-f.WF) 6:ℚ)*((237620879:ℚ)-H+1) ≤
    (varsKerDExact wY (105824411-f.WF) 6:ℚ)*(237620879+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (105824411-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((3931076792785:ℚ)/54940562955436032)*N*441*(237620879+1):=by
   have hpos:(0:ℚ)<((3931076792785:ℚ)/54940562955436032)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 105824411 8:ℚ)*(105824411/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 8:ℚ)*((457+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((3931076792785:ℚ)/54940562955436032)*N*441*(237620879+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(237620879+1)<(V:ℚ)*(237620879+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<237620879+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 105824411 8 1 237620879 -
    sourceSize wY (105824411-f.WF) 6 1 (237620879-H):ℤ):ℚ) =
    (varsKerDExact wY 105824411 8:ℚ)*(237620879+1)-gMoment wY 105824411 8 -
    ((varsKerDExact wY (105824411-f.WF) 6:ℚ)*((237620879:ℚ)-H+1) -
     gMoment wY (105824411-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤237620879:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:105824411/(wY-1)≤237620879-mixed 1 f.F+1:=by
  have hcap:457+105824411/(wY-1)≤237620879:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤237620879-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 105824411 237620879 2726295 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤457)
  (fits:Finset I) (lo:(5:ℚ)/2≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤13/5)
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
 (140279460145:ℚ)/1962162962694144+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 105509837 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (13/5)<t2Quotient (13/5)∧t2Objective (27/10)<t2Quotient (27/10):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(13:ℚ)/5≤c) (hi:c≤27/10)
  (h:T2Profile k S c):
  (140279460145:ℚ)/1962162962694144+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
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
  B6402ProfileSecant.vquotLbQ_ge_secant 105509837 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 105509837 8*(105509837/(wY-1))+N*rankKerD 39 8*(457+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((140279460145:ℚ)/1962162962694144)*N*441*237620879:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤457):
  localSize (mult 21 3 7 k) 8 1 T-localSize (mult 21 3 7 k-k) 6 1 (T-H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
 let μ:=mult 21 3 7 k
 let a:=rankKerD (μ-k) 6
 have μmax:μ≤39:=mult_le 21 3 7 k (by decide)
 have hA:a≤rankKerD 39 8:=
  ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H≤rankKerD 39 8*(457+8+2*39):=by
  have h₁:6+2*(μ-k)+H≤457+8+2*39:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ-k) 6:ℤ)+a*H≤(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
 unfold localSize
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
def t2Degree:ℕ:=(2*105509837+8*(2831153-2*(wY-1)))/wY
def t2Height:ℕ:=2*237620879+8*457
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤457)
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
 have ww:f.WF≤105509837:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 105509837 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(140279460145:ℚ)/1962162962694144+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 105509837 8:ℚ)-varsKerDExact wY (105509837-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 105509837 8:ℚ)-varsKerDExact wY (105509837-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤237620879:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 237620879 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (237620879-mixed 1 f.F))) <
   sourceSize wY 105509837 8 1 237620879-sourceSize wY (105509837-f.WF) 6 1 (237620879-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 105509837 8:ℤ)-varsKerDExact wY (105509837-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 237620879 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (237620879-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(237620879+1)+(N:ℤ)*(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 237620879 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 237620879 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (237620879-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(237620879+1) +
    (N:ℚ)*(rankKerD 39 8:ℚ)*((457+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 105509837 8:ℚ)≤(varsKerDExact wY 105509837 8:ℚ)*(105509837/(wY-1):ℕ):=by
   exact_mod_cast global_cost 105509837 8
  have cof:(varsKerDExact wY (105509837-f.WF) 6:ℚ)*((237620879:ℚ)-H+1) ≤
    (varsKerDExact wY (105509837-f.WF) 6:ℚ)*(237620879+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (105509837-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((140279460145:ℚ)/1962162962694144)*N*441*(237620879+1):=by
   have hpos:(0:ℚ)<((140279460145:ℚ)/1962162962694144)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 105509837 8:ℚ)*(105509837/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 8:ℚ)*((457+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((140279460145:ℚ)/1962162962694144)*N*441*(237620879+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(237620879+1)<(V:ℚ)*(237620879+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<237620879+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 105509837 8 1 237620879 -
    sourceSize wY (105509837-f.WF) 6 1 (237620879-H):ℤ):ℚ) =
    (varsKerDExact wY 105509837 8:ℚ)*(237620879+1)-gMoment wY 105509837 8 -
    ((varsKerDExact wY (105509837-f.WF) 6:ℚ)*((237620879:ℚ)-H+1) -
     gMoment wY (105509837-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤237620879:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:105509837/(wY-1)≤237620879-mixed 1 f.F+1:=by
  have hcap:457+105509837/(wY-1)≤237620879:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤237620879-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 105509837 237620879 2831153 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤457)
  (fits:Finset I) (lo:(13:ℚ)/5≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤27/10)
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
 (3924573006985:ℚ)/54674504749154304+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 105195266 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (27/10)<t2Quotient (27/10)∧t2Objective (14/5)<t2Quotient (14/5):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(27:ℚ)/10≤c) (hi:c≤14/5)
  (h:T2Profile k S c):
  (3924573006985:ℚ)/54674504749154304+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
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
  B6402ProfileSecant.vquotLbQ_ge_secant 105195266 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 105195266 8*(105195266/(wY-1))+N*rankKerD 39 8*(457+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((3924573006985:ℚ)/54674504749154304)*N*441*236470163:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤457):
  localSize (mult 21 3 7 k) 8 1 T-localSize (mult 21 3 7 k-k) 6 1 (T-H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
 let μ:=mult 21 3 7 k
 let a:=rankKerD (μ-k) 6
 have μmax:μ≤39:=mult_le 21 3 7 k (by decide)
 have hA:a≤rankKerD 39 8:=
  ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H≤rankKerD 39 8*(457+8+2*39):=by
  have h₁:6+2*(μ-k)+H≤457+8+2*39:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ-k) 6:ℤ)+a*H≤(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
 unfold localSize
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
def t2Degree:ℕ:=(2*105195266+8*(2936010-2*(wY-1)))/wY
def t2Height:ℕ:=2*236470163+8*457
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤457)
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
 have ww:f.WF≤105195266:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 105195266 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(3924573006985:ℚ)/54674504749154304+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 105195266 8:ℚ)-varsKerDExact wY (105195266-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 105195266 8:ℚ)-varsKerDExact wY (105195266-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤236470163:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 236470163 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (236470163-mixed 1 f.F))) <
   sourceSize wY 105195266 8 1 236470163-sourceSize wY (105195266-f.WF) 6 1 (236470163-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 105195266 8:ℤ)-varsKerDExact wY (105195266-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 236470163 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (236470163-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(236470163+1)+(N:ℤ)*(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 236470163 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 236470163 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (236470163-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(236470163+1) +
    (N:ℚ)*(rankKerD 39 8:ℚ)*((457+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 105195266 8:ℚ)≤(varsKerDExact wY 105195266 8:ℚ)*(105195266/(wY-1):ℕ):=by
   exact_mod_cast global_cost 105195266 8
  have cof:(varsKerDExact wY (105195266-f.WF) 6:ℚ)*((236470163:ℚ)-H+1) ≤
    (varsKerDExact wY (105195266-f.WF) 6:ℚ)*(236470163+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (105195266-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((3924573006985:ℚ)/54674504749154304)*N*441*(236470163+1):=by
   have hpos:(0:ℚ)<((3924573006985:ℚ)/54674504749154304)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 105195266 8:ℚ)*(105195266/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 8:ℚ)*((457+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((3924573006985:ℚ)/54674504749154304)*N*441*(236470163+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(236470163+1)<(V:ℚ)*(236470163+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<236470163+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 105195266 8 1 236470163 -
    sourceSize wY (105195266-f.WF) 6 1 (236470163-H):ℤ):ℚ) =
    (varsKerDExact wY 105195266 8:ℚ)*(236470163+1)-gMoment wY 105195266 8 -
    ((varsKerDExact wY (105195266-f.WF) 6:ℚ)*((236470163:ℚ)-H+1) -
     gMoment wY (105195266-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤236470163:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:105195266/(wY-1)≤236470163-mixed 1 f.F+1:=by
  have hcap:457+105195266/(wY-1)≤236470163:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤236470163-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 105195266 236470163 2936010 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤457)
  (fits:Finset I) (lo:(27:ℚ)/10≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤14/5)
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
 (980330274565:ℚ)/13668626187288576+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 104880692 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (14/5)<t2Quotient (14/5)∧t2Objective (29/10)<t2Quotient (29/10):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(14:ℚ)/5≤c) (hi:c≤29/10)
  (h:T2Profile k S c):
  (980330274565:ℚ)/13668626187288576+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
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
  B6402ProfileSecant.vquotLbQ_ge_secant 104880692 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 104880692 8*(104880692/(wY-1))+N*rankKerD 39 8*(457+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((980330274565:ℚ)/13668626187288576)*N*441*236470163:=by
 decide +kernel
private theorem t2_fee (k T H:ℕ) (ht:H≤T) (hh:H≤457):
  localSize (mult 21 3 7 k) 8 1 T-localSize (mult 21 3 7 k-k) 6 1 (T-H) ≤
   (t2RankFee k:ℤ)*(T+1)+(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
 let μ:=mult 21 3 7 k
 let a:=rankKerD (μ-k) 6
 have μmax:μ≤39:=mult_le 21 3 7 k (by decide)
 have hA:a≤rankKerD 39 8:=
  ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
   (rankKerD_mono_left _ μmax)
 have L:=local_cost (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H≤rankKerD 39 8*(457+8+2*39):=by
  have h₁:6+2*(μ-k)+H≤457+8+2*39:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(t2RankFee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[t2RankFee_eq]
  exact Nat.cast_sub ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
 have LC:(localMoment (μ-k) 6:ℤ)+a*H≤(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
 unfold localSize
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
def t2Degree:ℕ:=(2*104880692+8*(3040868-2*(wY-1)))/wY
def t2Height:ℕ:=2*236470163+8*457
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤1000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤457)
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
 have ww:f.WF≤104880692:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 104880692 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(980330274565:ℚ)/13668626187288576+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 104880692 8:ℚ)-varsKerDExact wY (104880692-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 104880692 8:ℚ)-varsKerDExact wY (104880692-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤236470163:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 236470163 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (236470163-mixed 1 f.F))) <
   sourceSize wY 104880692 8 1 236470163-sourceSize wY (104880692-f.WF) 6 1 (236470163-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 104880692 8:ℤ)-varsKerDExact wY (104880692-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 236470163 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (236470163-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(236470163+1)+(N:ℤ)*(rankKerD 39 8:ℤ)*((457+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 236470163 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 236470163 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (236470163-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(236470163+1) +
    (N:ℚ)*(rankKerD 39 8:ℚ)*((457+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 104880692 8:ℚ)≤(varsKerDExact wY 104880692 8:ℚ)*(104880692/(wY-1):ℕ):=by
   exact_mod_cast global_cost 104880692 8
  have cof:(varsKerDExact wY (104880692-f.WF) 6:ℚ)*((236470163:ℚ)-H+1) ≤
    (varsKerDExact wY (104880692-f.WF) 6:ℚ)*(236470163+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (104880692-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((980330274565:ℚ)/13668626187288576)*N*441*(236470163+1):=by
   have hpos:(0:ℚ)<((980330274565:ℚ)/13668626187288576)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 104880692 8:ℚ)*(104880692/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 8:ℚ)*((457+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((980330274565:ℚ)/13668626187288576)*N*441*(236470163+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(236470163+1)<(V:ℚ)*(236470163+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<236470163+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 104880692 8 1 236470163 -
    sourceSize wY (104880692-f.WF) 6 1 (236470163-H):ℤ):ℚ) =
    (varsKerDExact wY 104880692 8:ℚ)*(236470163+1)-gMoment wY 104880692 8 -
    ((varsKerDExact wY (104880692-f.WF) 6:ℚ)*((236470163:ℚ)-H+1) -
     gMoment wY (104880692-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤236470163:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:104880692/(wY-1)≤236470163-mixed 1 f.F+1:=by
  have hcap:457+104880692/(wY-1)≤236470163:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤236470163-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 104880692 236470163 3040868 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤457)
  (fits:Finset I) (lo:(14:ℚ)/5≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤29/10)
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
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤457)
  (fits:Finset I) (lo:(23:ℚ)/10≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤29/10)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤1000000000000000000:=by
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
