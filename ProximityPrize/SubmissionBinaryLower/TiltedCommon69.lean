import ProximityPrize.SubmissionBinaryLower.KeyLookup68
import ProximityPrize.SubmissionBinaryLower.WeightedQuadraticK6410
import ProximityPrize.SubmissionBinaryLower.ProfileSecant
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult azh)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
structure iUM where
 ua:ℕ
 vg:ℕ
 vh1:ℕ
 vh2:ℕ
 vlcg:ℕ
 vlch1:ℕ
 vlch2:ℕ
 vrf0:ℕ
structure Do where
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
 dual:iUM
def aUQ(d a k:ℕ):ℕ:=
 uun (mult 24 d a k) 8-uun (mult 24 d a k-k) 6
lemma fON(d a k:ℕ):
  aUQ d a k=rankKerD (mult 24 d a k) 8-rankKerD (mult 24 d a k-k) 6:=by
 simp only[aUQ,u8M]
def fit(b:Bool)(a:ℕ):=if b then a else 0
def Shape(d2 dg d1 ds mode:ℕ):Prop:=
 (0<dg/\dg<=12/\2*(dg/2)=dg)/\(0<ds/\ds<=14)/\mode≠3/\dg<=d2/\dg<=d1
def bPU(p:Do)(k r:ℕ):ℕ:=
 if p.ds+3<=k then 2*p.dg*k+p.ds*r-p.ds*p.dg
 else uja p.mode p.dg p.ds k r
private lemma ni4(p:Do)(a:Shape p.d2 p.dg p.d1 p.ds p.mode):
  (0<p.dg/\p.dg<=12/\2*(p.dg/2)=p.dg) /\
  (0<p.ds/\p.ds<=14)/\p.mode≠3/\p.dg<=p.d2/\p.dg<=p.d1:=by
 exact a
private lemma nuA(p:Do)(a:Shape p.d2 p.dg p.d1 p.ds p.mode)(k r:ℕ):
  bPU p k r=uja p.mode p.dg p.ds k r:=by
 obtain⟨hg,hs,hm,_,_⟩:=ni4 p a
 unfold bPU
 split_ifs with b
 ·exact(flJ _ _ _ _ _ hg.1 hs.1 hg.2.2 (fun e=>(hm e).elim) b).symm
 ·rfl
def rhs(p:Do)(k r:ℕ)(a:Bool):ℕ:=
 p.dual.vg*fit a r+p.dual.vh1*fit a (2*k-1-r)+p.dual.vh2*fit a (2*k-2-r)+
  p.dual.vlcg*ul8.charge p.d2 p.dg p.d1 r+
  p.dual.vlch1*(2*k-1-r-(p.d1-p.dg))+
  p.dual.vlch2*(2*k-2-r-(p.d2-p.dg))+
  p.dual.vrf0*bPU p k r
def DJ(p:Do)(k r:ℕ)(a:Bool):Prop:=
 p.scale*aUQ p.d p.knee k+576*fit a p.dual.ua<=p.offset+576*rhs p k r a
instance (p:Do)(k r:ℕ)(hit:Bool):Decidable (DJ p k r hit):=
 inferInstanceAs (Decidable (_<=_))
def ctc(p:Do):Bool:=(List.range 25).all fun k=>
 (List.range (2*k+1)).all fun r=>decide (DJ p k r false) && decide (DJ p k r true)
private lemma niY(d a k:ℕ)(b:2<=a/\a<=24)
  (h:24<=k):aUQ d a k=rankKerD (24-d) 8:=by
 rw[fON]
 unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le ((Nat.sub_le _ _).trans h)]
 simp[rankKerD]
lemma lJ8(p:Do)(m:2<=p.knee/\p.knee<=24)
  (s:Shape p.d2 p.dg p.d1 p.ds p.mode)(l:ctc p=true)
  (k r:ℕ)(z:r<=2*k)(j:Bool):DJ p k r j:=by
 obtain⟨hdg,hds,_,_,_⟩:=ni4 p s
 have g (a b:ℕ)(ha:a<=24)(hb:b<=2*a):DJ p a b j:=by
  have h:=(List.all_eq_true.mp l) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp ((List.all_eq_true.mp h) b (List.mem_range.mpr (by omega)))
  cases j
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases y:k<=24
 ·exact g k r y z
 ·let c:=min r 48
  have q:c<=r:=min_le_left _ _
  have o:c<=48:=min_le_right _ _
  have t:2*24-1-c<=2*k-1-r:=by dsimp[c];omega
  have u:2*24-2-c<=2*k-2-r:=by dsimp[c];omega
  have v:ul8.charge p.d2 p.dg p.d1 c <=
    ul8.charge p.d2 p.dg p.d1 r:=by
   have h:=ul8.hG1 p.d2 p.dg p.d1 c r (r-c)
    q rfl (by dsimp[c];omega)
   omega
  have w:2*24-1-c-(p.d1-p.dg)<=2*k-1-r-(p.d1-p.dg):=by dsimp[c];omega
  have x:2*24-2-c-(p.d2-p.dg)<=2*k-2-r-(p.d2-p.dg):=by dsimp[c];omega
  have A:bPU p 24 c<=bPU p k r:=by
   simp only[bPU,if_pos (show p.ds+3<=24 by omega),
    if_pos (show p.ds+3<=k by omega)]
   exact Nat.sub_le_sub_right (Nat.add_le_add
    (Nat.mul_le_mul_left (2*p.dg) (by omega))
    (Nat.mul_le_mul_left p.ds q)) _
  have f {a b:ℕ}(h:a<=b):fit j a<=fit j b:=by cases j<;>simp[fit,h]
  have n:rhs p 24 c j<=rhs p k r j:=by
   unfold rhs
   gcongr
   ·exact f q
   ·exact f t
   ·exact f u
  have h:=g 24 c le_rfl (by exact o)
  unfold DJ at h ⊢
  rw[niY p.d p.knee k m (by omega),<-niY p.d p.knee 24 m le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ n) _)
noncomputable def dzg (f:ℕ->Bool)(n:ℕ):Bool:=Nat.rec true (fun k a=>a && f k) n
lemma hDV(f:ℕ->Bool)(n:ℕ):dzg f n=(List.range n).all f:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
  show (dzg f n && f n)=_
  rw[List.range_succ,List.all_append,ih]
  simp
noncomputable def iYu (p:Do)(k r:ℕ)(a:Bool):ℕ:=
 Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
  (Nat.mul p.dual.vg (fit a r)) (Nat.mul p.dual.vh1 (fit a (2*k-1-r))))
  (Nat.mul p.dual.vh2 (fit a (2*k-2-r))))
  (Nat.mul p.dual.vlcg (ul8.charge p.d2 p.dg p.d1 r)))
  (Nat.mul p.dual.vlch1 (2*k-1-r-(p.d1-p.dg))))
  (Nat.mul p.dual.vlch2 (2*k-2-r-(p.d2-p.dg))))
  (Nat.mul p.dual.vrf0 (bPU p k r))
private lemma nVx(a b c d:ℕ):
    c*b+a*d-2*(a*c)<=utt a b c d:=by
 unfold utt
 by_cases f:(a == 0)=true
 · have:a=0:=by simpa using f
   simp[this]
 by_cases g:(c == 0)=true
 · have:c=0:=by simpa using g
   rw[if_neg f,if_pos g]
   simp[this]
 · rw[if_neg f,if_neg g]
   dsimp only
   have e (v w:ℕ):
       2*min (a*c) v+min (a*c-min (a*c) v) w<=2*(a*c):=by
    have h:=min_le_left (a*c) v
    have j:=min_le_left (a*c-min (a*c) v) w
    omega
   exact Nat.sub_le_sub_left (e _ _) _
private lemma nUL(p:Do)(k r:ℕ)(b:2*(p.dg/2)=p.dg)
    (d:p.mode≠3)(c:0 < k):
    2*p.dg*k+p.ds*r-p.ds*p.dg<=bPU p k r:=by
 have x:p.dg/2*(4*k+4)=2*p.dg*k+2*p.dg:=by
  calc
   _=2*(2*(p.dg/2))*k+2*(2*(p.dg/2)):=by ring
   _=_:=by rw[b]
 have y:2*(p.ds*(p.dg/2))=p.ds*p.dg:=by
  rw[mul_left_comm,b]
 have a:=nVx p.ds (4*k+4) (p.dg/2) r
 rw[x,y] at a
 have v:2*p.dg*k+p.ds*r-p.ds*p.dg <=
     utt p.ds (4*k+4) (p.dg/2) r-2*p.dg:=by omega
 unfold bPU
 split
 ·exact le_rfl
 · unfold uja
   rw[if_neg (by simpa using c.ne'),if_neg (by simpa using d)]
   split
   ·exact v.trans (le_max_left _ _)
   ·exact v
private noncomputable def m6O (p:Do)(k:ℕ)(g:Bool->ℕ):Bool:=
 decide (Nat.add (Nat.mul p.scale (aUQ p.d p.knee k)) (Nat.mul 576 (fit false p.dual.ua)) <=
   Nat.add p.offset (Nat.mul 576 (g false))) &&
 decide (Nat.add (Nat.mul p.scale (aUQ p.d p.knee k)) (Nat.mul 576 (fit true p.dual.ua)) <=
   Nat.add p.offset (Nat.mul 576 (g true)))
private lemma niS(p:Do)(k:ℕ)(g:Bool->ℕ)
  (h:m6O p k g=true)(b:Bool):
  p.scale*aUQ p.d p.knee k+576*fit b p.dual.ua<=p.offset+576*g b:=by
 have a:=(Bool.and_eq_true _ _).mp h
 cases b
 ·exact of_decide_eq_true a.1
 ·exact of_decide_eq_true a.2
structure cQv where
 a:ℕ
 b:ℕ
 c:ℕ
 d:ℕ
 e:ℕ
def edx(p:Do)(f:Bool)(u:cQv):Bool:=
  decide (u.a<=fit f p.dual.vh1/\u.b<=fit f p.dual.vh2 /\
    u.c<=p.dual.vlch1/\u.d<=p.dual.vlch2/\u.e<=p.dual.vlcg /\
    u.a+u.b+u.c+u.d<=fit f p.dual.vg+u.e+p.dual.vrf0*p.ds)
def uhy(p:Do)(u:cQv)(k:ℕ):ℕ:=
  2*k*(u.a+u.b+u.c+u.d+p.dual.vrf0*p.dg) -
    (u.a+2*u.b+u.c*(1+(p.d1-p.dg))+u.d*(2+(p.d2-p.dg)) +
     u.e*p.dg+p.dual.vrf0*p.ds*p.dg)
private lemma ias(n r d:ℕ){m w:ℕ}(h:m<=w):
    m*n<=w*(n-d-r)+m*d+m*r:=by
  calc
    _<=m*(n-d-r+d+r):=Nat.mul_le_mul_left _ (by omega)
    _=m*(n-d-r)+m*d+m*r:=by rw[Nat.mul_add,Nat.mul_add]
    _<=_:=Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _
private lemma nqv(p:Do)(f:Bool)(u:cQv)(k r:ℕ)
    (y:2*(p.dg/2)=p.dg)(B:p.mode≠3)
    (t:edx p f u=true):
    uhy p u k<=rhs p k r f:=by
  by_cases x:k=0
  · subst k
    simp[uhy]
  unfold edx at t
  obtain⟨ha,hb,hc,hd,he',bal⟩ := of_decide_eq_true t
  have o:=ias (2*k) r 1 ha
  have q:=ias (2*k) r 2 hb
  have l:=ias (2*k) r (1+(p.d1-p.dg)) hc
  have m:=ias (2*k) r (2+(p.d2-p.dg)) hd
  rw[show 2*k-(1+(p.d1-p.dg))-r=2*k-1-r-(p.d1-p.dg) by omega] at l
  rw[show 2*k-(2+(p.d2-p.dg))-r=2*k-2-r-(p.d2-p.dg) by omega] at m
  have v:r-p.dg<=ul8.charge p.d2 p.dg p.d1 r:=by
    unfold ul8.charge
    split_ifs
    ·exact le_max_left _ _
    ·exact le_rfl
  have A:u.e*r<=p.dual.vlcg*ul8.charge p.d2 p.dg p.d1 r+u.e*p.dg:=by
    calc
      _<=u.e*(r-p.dg+p.dg):=Nat.mul_le_mul_left _ (by omega)
      _<=_:=by
        rw[Nat.mul_add]
        exact Nat.add_le_add_right (Nat.mul_le_mul he' v) _
  have C:=Nat.mul_le_mul_left p.dual.vrf0
    (Nat.sub_le_iff_le_add.mp (nUL p k r y B (Nat.pos_of_ne_zero x)))
  have s:=Nat.mul_le_mul_right r bal
  have n:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add o q) (Nat.add_le_add l m))
    (Nat.add_le_add (Nat.add_le_add A C) s)
  have g (w z:ℕ):w*fit f z=fit f w*z:=by cases f<;>simp[fit]
  let j:=u.e*r+p.dual.vrf0*p.ds*r+(u.a+u.b+u.c+u.d)*r
  unfold uhy
  apply Nat.sub_le_iff_le_add.mpr
  suffices h:
      2*k*(u.a+u.b+u.c+u.d+p.dual.vrf0*p.dg)+j <=
      rhs p k r f+(u.a+2*u.b+u.c*(1+(p.d1-p.dg))+u.d*(2+(p.d2-p.dg)) +
       u.e*p.dg+p.dual.vrf0*p.ds*p.dg)+j from Nat.le_of_add_le_add_right h
  unfold rhs
  rw[g,g,g]
  exact le_trans (le_of_eq (by dsimp only[j];ring):_<=_) (le_trans n (le_of_eq (by dsimp only[j];ring)))
noncomputable def beL (p:Do)(x y:cQv)(k:ℕ):Bool:=
  (decide (p.scale*aUQ p.d p.knee k<=p.offset+576*uhy p x k) &&
   decide (p.scale*aUQ p.d p.knee k+576*p.dual.ua<=p.offset+576*uhy p y k)) ||
  dzg (fun r=>m6O p k (iYu p k r)) (2*k+1)
lemma EY(p:Do)(x y:cQv)
    (h:((decide (2*(p.dg/2)=p.dg/\p.mode≠3) && edx p false x &&
       edx p true y) && dzg (beL p x y) 25)=true):
    ctc p=true:=by
  obtain⟨h,rows⟩ := (Bool.and_eq_true _ _).mp h
  obtain⟨h,hy⟩ := (Bool.and_eq_true _ _).mp h
  obtain⟨h,hx⟩ := (Bool.and_eq_true _ _).mp h
  obtain⟨he,hm⟩ := of_decide_eq_true h
  rw[hDV] at rows
  unfold ctc
  apply List.all_eq_true.mpr
  intro k f
  have e:=List.all_eq_true.mp rows k f
  unfold beL at e
  apply List.all_eq_true.mpr
  intro r g
  apply(Bool.and_eq_true _ _).mpr
  rcases(Bool.or_eq_true _ _).mp e with d | c
  · obtain⟨h₁,h₂⟩ := (Bool.and_eq_true _ _).mp d
    have a:=(of_decide_eq_true h₁).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 576 (nqv p false x k r he hm hx)) p.offset)
    have b:=(of_decide_eq_true h₂).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 576 (nqv p true y k r he hm hy)) p.offset)
    constructor
    · apply decide_eq_true
      simpa only[DJ,fit,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.add_zero] using a
    ·exact decide_eq_true b
  · rw[hDV] at c
    have h:=List.all_eq_true.mp c r g
    exact⟨decide_eq_true (niS _ _ _ h false),decide_eq_true (niS _ _ _ h true)⟩
def bZ8(p:Do)(c g:ℚ):ℚ:=
 -(p.dual.ua:ℚ)*A+
 p.dual.vg*(g*wY)+p.dual.vh1*((c-1-g)*wY+1)+p.dual.vh2*((c-2-g)*wY+2)+
 p.dual.vlcg*((g-p.dg)*wY)+
 p.dual.vlch1*((c-1-g-((p.d1-p.dg:ℕ):ℚ))*wY+1)+
 p.dual.vlch2*((c-2-g-((p.d2-p.dg:ℕ):ℚ))*wY+2)+
 p.dual.vrf0*(((p.dg*(c-p.ds)+p.ds*g))*wY)
def a5t(p:Do)(c g:ℚ):ℚ:=
 p.delta+(p.offset:ℚ)/(576*p.scale)+bZ8 p c g/((N:ℚ)*p.scale)
def top(d2 dg d1:ℕ)(c:ℚ):ℚ:=
 max (dg:ℚ) (c-((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ))
def quotient(p:Do)(c:ℚ):ℚ:=uwN.aqM p.W 2 24 8 c
def esX(p:Do):Prop:=
 a5t p p.lo (p.dg:ℚ)< quotient p p.lo/\a5t p p.lo (top p.d2 p.dg p.d1 p.lo)< quotient p p.lo /\
 a5t p p.hi (p.dg:ℚ)< quotient p p.hi/\a5t p p.hi (top p.d2 p.dg p.d1 p.hi)< quotient p p.hi
private lemma cxi(p:Do)(x y a b t:ℚ):
  a5t p ((1-t)*x+t*y) ((1-t)*a+t*b)=(1-t)*a5t p x a+t*a5t p y b:=by
 unfold a5t bZ8
 ring
lemma dCS{a b c d t:ℚ}(e:0<=t)(f:t<=1)(j:a< c)(k:b< d):
  (1-t)*a+t*b<(1-t)*c+t*d:=by
 by_cases h:t=0
 ·simpa [h] using j
 have g:0< t:=lt_of_le_of_ne e (Ne.symm h)
 have m:=mul_lt_mul_of_pos_left k g
 have l:=mul_le_mul_of_nonneg_left j.le (sub_nonneg.mpr f)
 linarith
lemma iIz(p:Do)(v:esX p)(h:p.lo< p.hi)(c g:ℚ)
  (m:p.lo<=c)(f:c<=p.hi)(A:(p.dg:ℚ)<=g)(G:g<=top p.d2 p.dg p.d1 c):
  a5t p c g< quotient p c:=by
 let t:=(c-p.lo)/(p.hi-p.lo)
 have j:0< p.hi-p.lo:=sub_pos.mpr h
 have b:0<=t:=div_nonneg (sub_nonneg.mpr m) j.le
 have d:t<=1:=(div_le_one j).mpr (sub_le_sub_right f _)
 have y:c=(1-t)*p.lo+t*p.hi:=by dsimp[t];field_simp[j.ne'];ring
 let o:ℚ:=((max (2+(p.d2-p.dg)) (1+(p.d1-p.dg)):ℕ):ℚ)
 let a:=(1-t)*top p.d2 p.dg p.d1 p.lo+t*top p.d2 p.dg p.d1 p.hi
 have B:(p.dg:ℚ)<=a:=by
  have l:=mul_le_mul_of_nonneg_left (le_max_left ((p.dg:ℚ):ℚ) (p.lo-o+2/wY)) (sub_nonneg.mpr d)
  have r:=mul_le_mul_of_nonneg_left (le_max_left ((p.dg:ℚ):ℚ) (p.hi-o+2/wY)) b
  change (1-t)*(p.dg:ℚ)<=(1-t)*top p.d2 p.dg p.d1 p.lo at l
  change t*(p.dg:ℚ)<=t*top p.d2 p.dg p.d1 p.hi at r
  dsimp only[a]
  nlinarith only[l,r]
 have C:g<=a:=by
  refine G.trans (max_le B ?_)
  have l:=mul_le_mul_of_nonneg_left (le_max_right ((p.dg:ℚ):ℚ) (p.lo-o+2/wY)) (sub_nonneg.mpr d)
  have r:=mul_le_mul_of_nonneg_left (le_max_right ((p.dg:ℚ):ℚ) (p.hi-o+2/wY)) b
  change _<=(1-t)*top p.d2 p.dg p.d1 p.lo at l
  change _<=t*top p.d2 p.dg p.d1 p.hi at r
  rw[y]
  dsimp only[a,o] at l r ⊢
  nlinarith only[l,r]
 have n:(1-t)*quotient p p.lo+t*quotient p p.hi<=quotient p c:=
  uwN.u9G p.W 2 24 8 (by decide) m f h
 have w:a5t p c (p.dg:ℚ)< quotient p c:=by
  have e:=cxi p p.lo p.hi (p.dg:ℚ) (p.dg:ℚ) t
  rw[<-y,show (1-t)*((p.dg:ℚ):ℚ)+t*(p.dg:ℚ)=(p.dg:ℚ) by ring] at e
  rw[e]
  exact(dCS b d v.1 v.2.2.1).trans_le n
 have x:a5t p c a< quotient p c:=by
  have e:=cxi p p.lo p.hi (top p.d2 p.dg p.d1 p.lo) (top p.d2 p.dg p.d1 p.hi) t
  rw[<-y] at e
  change a5t p c a=_ at e
  rw[e]
  exact(dCS b d v.2.1 v.2.2.2).trans_le n
 by_cases z:(p.dg:ℚ)=a
 ·have D:g=(p.dg:ℚ):=le_antisymm (C.trans z.symm.le) A
  rwa [D]
 ·have k:0< a-(p.dg:ℚ):=sub_pos.mpr (lt_of_le_of_ne B z)
  let u:=(g-(p.dg:ℚ))/(a-(p.dg:ℚ))
  have q:0<=u:=div_nonneg (sub_nonneg.mpr A) k.le
  have s:u<=1:=(div_le_one k).mpr (sub_le_sub_right C _)
  have E:g=(1-u)*(p.dg:ℚ)+u*a:=by dsimp[u];field_simp[k.ne'];ring
  have e:=cxi p c c (p.dg:ℚ) a u
  rw[show (1-u)*c+u*c=c by ring,<-E] at e
  rw[e,<-show (1-u)*quotient p c+u*quotient p c=quotient p c by ring]
  exact dCS q s w x
structure Profile {I:Type*} [Fintype I](d2 dg d1 ds mode:ℕ)(k r:I->ℕ)(S:Finset I)(c g:ℚ):Prop where
 rcap: ∀ i,r i<=2*k i
 many:A<=S.card
 gFit:(∑ i∈S,(r i:ℚ))<=g*wY
 h1Fit:(∑ i∈S,((2*k i-1-r i:ℕ):ℚ))<=(c-1-g)*wY+1
 h2Fit:(∑ i∈S,((2*k i-2-r i:ℕ):ℚ))<=(c-2-g)*wY+2
 gLead:(∑ i,((ul8.charge d2 dg d1 (r i):ℕ):ℚ))<=(g-dg)*wY
 h1Lead:(∑ i,((2*k i-1-r i-(d1-dg):ℕ):ℚ))<=(c-1-g-((d1-dg:ℕ):ℚ))*wY+1
 h2Lead:(∑ i,((2*k i-2-r i-(d2-dg):ℕ):ℚ))<=(c-2-g-((d2-dg:ℕ):ℚ))*wY+2
 rf:(∑ i,(uja mode dg ds (k i) (r i):ℚ))<=((dg*(c-ds)+ds*g))*wY
lemma dx4{I:Type*} [Fintype I] [DecidableEq I](S:Finset I)(f:I->ℕ):
  (∑ i,fit (decide (i∈S)) (f i))=∑ i∈S,f i:=by
 rw[show S=Finset.univ.filter (·∈S) by ext i;simp,Finset.sum_filter]
 simp[fit]
lemma aBS{I:Type*} [Fintype I] [DecidableEq I](n:Fintype.card I=N)
  (p:Do)(j:2<=p.knee/\p.knee<=24)
  (a:Shape p.d2 p.dg p.d1 p.ds p.mode)(b:ctc p=true)(Q:esX p)
  (o:p.lo< p.hi)(scale:0< p.scale)
  (k r:I->ℕ)(S:Finset I)(c g:ℚ)(t:p.lo<=c)(m:c<=p.hi)
  (M:(p.dg:ℚ)<=g)(O:g<=top p.d2 p.dg p.d1 c)(h:Profile p.d2 p.dg p.d1 p.ds p.mode k r S c g):
  p.delta+(∑ i,(aUQ p.d p.knee (k i):ℚ))/((N:ℚ)*576)< quotient p c:=by
 classical
 let v:=p.dual
 let u (i:I):=rhs p (k i) (r i) (decide (i∈S))
 have w:=Finset.sum_le_sum (s:=Finset.univ) (fun(i:I) _=>
  lJ8 p j a b (k i) (r i) (h.rcap i) (decide (i∈S)))
 change (∑ i,(p.scale*aUQ p.d p.knee (k i)+576*fit (decide (i∈S)) v.ua))<=
  (∑ i,(p.offset+576*u i)) at w
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,dx4,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at w
 have R:(p.scale:ℚ)*(∑ i,(aUQ p.d p.knee (k i):ℚ))+576*(S.card:ℚ)*v.ua<=
   (N:ℚ)*p.offset+576*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show p.scale*(∑ i,aUQ p.d p.knee (k i))+576*S.card*v.ua<=N*p.offset+576*(∑ i,u i) by
   simpa only[mul_assoc] using w)
 have l:(∑ i,u i) =
   v.vg*(∑ i∈S,r i)+v.vh1*(∑ i∈S,(2*k i-1-r i))+v.vh2*(∑ i∈S,(2*k i-2-r i))+
   v.vlcg*(∑ i,ul8.charge p.d2 p.dg p.d1 (r i))+
   v.vlch1*(∑ i,(2*k i-1-r i-(p.d1-p.dg)))+
   v.vlch2*(∑ i,(2*k i-2-r i-(p.d2-p.dg)))+
   v.vrf0*(∑ i,uja p.mode p.dg p.ds (k i) (r i)):=by
  dsimp only[u,v,rhs]
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,dx4,nuA p a]
 have y:=congrArg (fun n:ℕ=>(n:ℚ)) l
 push_cast at y
 have q:(∑ i,(u i:ℚ))-(S.card:ℚ)*v.ua<=bZ8 p c g:=by
  rw[y]
  change _<=bZ8 p c g
  unfold bZ8
  have f:(A:ℚ)<=S.card:=by exact_mod_cast h.many
  have z:=mul_le_mul_of_nonneg_right f (Nat.cast_nonneg (α:=ℚ) v.ua)
  have B:=mul_le_mul_of_nonneg_left h.gFit (Nat.cast_nonneg (α:=ℚ) v.vg)
  have C:=mul_le_mul_of_nonneg_left h.h1Fit (Nat.cast_nonneg (α:=ℚ) v.vh1)
  have D:=mul_le_mul_of_nonneg_left h.h2Fit (Nat.cast_nonneg (α:=ℚ) v.vh2)
  have E:=mul_le_mul_of_nonneg_left h.gLead (Nat.cast_nonneg (α:=ℚ) v.vlcg)
  have G:=mul_le_mul_of_nonneg_left h.h1Lead (Nat.cast_nonneg (α:=ℚ) v.vlch1)
  have H:=mul_le_mul_of_nonneg_left h.h2Lead (Nat.cast_nonneg (α:=ℚ) v.vlch2)
  have J:=mul_le_mul_of_nonneg_left h.rf (Nat.cast_nonneg (α:=ℚ) v.vrf0)
  dsimp only[v] at z B C D E G H J ⊢
  linarith only[z,B,C,D,E,G,H,J]
 have L:(0:ℚ)< p.scale:=by exact_mod_cast scale
 have P:(0:ℚ)< N:=by decide
 have T:(∑ i,(aUQ p.d p.knee (k i):ℚ))/((N:ℚ)*576) <=
   (p.offset:ℚ)/(576*p.scale)+bZ8 p c g/((N:ℚ)*p.scale):=by
  have x:(p.scale:ℚ)*(∑ i,(aUQ p.d p.knee (k i):ℚ))<=(N:ℚ)*p.offset+576*bZ8 p c g:=by
   linarith only[R,q]
  apply(div_le_iff₀ (by positivity)).mpr
  have e:=(le_div_iff₀ L).mpr (by linarith only[x]:
   (∑ i,(aUQ p.d p.knee (k i):ℚ))*p.scale<=(N:ℚ)*p.offset+576*bZ8 p c g)
  exact e.trans (by field_simp[L.ne',P.ne'];ring_nf;exact le_rfl)
 have h:=iIz p Q o c g t m M O
 unfold a5t at h
 linarith only[h,T]
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open lK unw Sf uck ucK
open ukq (akE)
open up4 (Model)
open ukM (A mult azh)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def Di(p:Do):ℕ:=
 udw wY p.W 8*(p.W/(wY-1))+N*rankKerD (24+(p.knee-1)*p.d) 6*(197+8+2*(24+(p.knee-1)*p.d))
def degree(p:Do):ℕ:=(2*p.W+8*(p.WFhi-2*(wY-1)))/wY
def height(p:Do):ℕ:=2*p.T+8*197
structure Valid (p:Do):Prop where
 span:p.lo< p.hi
 dcap:p.d<=24
 knee:2<=p.knee/\p.knee<=24
 shape:Shape p.d2 p.dg p.d1 p.ds p.mode
 scale:0< p.scale
 positive:0< p.delta
 upper:p.hi*wY<=p.WFhi
 space:p.WFhi<=p.W
 globalCap:p.W/(wY-1)+197<=p.T
 localCap:8+2*(24+(p.knee-1)*p.d)+197<=p.T
 cost:(Di p:ℚ)<=p.delta*N*576*p.T
 load:p.W+p.d*(p.WFhi-(wY-1))<(2*24+(2*p.knee-3)*p.d)*A
 points:ctc p=true
 corners:esX p
lemma b92(W s:ℕ):
  aoK wY W s<=udw wY W s*(W/(wY-1)):=by
 unfold aoK
 rw[<-fsh _ _ _ (by decide)]
 calc
  (∑ e:KerDIdx wY W s,grade e.1) <= ∑ _e:KerDIdx wY W s,W/(wY-1):=
  Finset.sum_le_sum fun e _=>u7P _ _ _ (by decide) e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u3u _ _ _ (by decide),Nat.cast_id]
lemma ctK(m s:ℕ):tH m s<=rankKerD m s*(s+2*m):=by
 rw[<-ego]
 calc
  (∑ e:IL m s,akE e.1) <= ∑ _e:IL m s,(s+2*m):=
  Finset.sum_le_sum fun e _=>egn _ _ e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u3v,Nat.cast_id]
private lemma nv7(μ k:ℕ):rankKerD (μ-k) 6<=rankKerD μ 8:=
 (u04 6 (Nat.sub_le μ k)).trans (cpu μ (by decide))
private lemma kO(d b k T H:ℕ)(j:d<=24)(l:H<=T)(n:H<=197):
  acu (mult 24 d b k) 8 1 T-acu (mult 24 d b k-k) 6 1 (T-H) <=
   (aUQ d b k:ℤ)*(T+1)+(rankKerD (24+(b-1)*d) 6:ℤ)*((197+8+2*(24+(b-1)*d):ℕ):ℤ):=by
 let μ:=mult 24 d b k
 let a:=rankKerD (μ-k) 6
 have μmax:μ<=24+(b-1)*d:=azh 24 d b k j
 have A:a<=rankKerD (24+(b-1)*d) 6:=
  u04 6 ((Nat.sub_le μ k).trans μmax)
 have L:=ctK (μ-k) 6
 have h:tH (μ-k) 6+a*H<=rankKerD (24+(b-1)*d) 6*(197+8+2*(24+(b-1)*d)):=by
  have f:6+2*(μ-k)+H<=197+8+2*(24+(b-1)*d):=by omega
  have c:=Nat.mul_le_mul A f
  rw[Nat.mul_add] at c
  exact(Nat.add_le_add_right L _).trans c
 have e:(aUQ d b k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[fON]
  exact Nat.cast_sub (nv7 μ k)
 have g:(tH (μ-k) 6:ℤ)+a*H<=
   (rankKerD (24+(b-1)*d) 6:ℤ)*((197+8+2*(24+(b-1)*d):ℕ):ℤ):=by exact_mod_cast h
 have m:(0:ℤ)<=tH μ 8:=Int.natCast_nonneg _
 change acu μ 8 1 T-acu (μ-k) 6 1 (T-H)<=_
 unfold acu
 rw[e,Nat.cast_sub l]
 dsimp only[a] at g ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[g,m]
lemma ej8{E:Type*} [Fintype E](n:Fintype.card E=N)(p:Do)(l:Valid p)
  (WF H:ℕ)(o:H<=p.T)(u:H<=197)(k:E->ℕ)
  (e:p.delta+(∑ i,(aUQ p.d p.knee (k i):ℚ))/((N:ℚ)*576) <
   ((udw wY p.W 8:ℚ)-udw wY (p.W-WF) 6)/((N:ℚ)*576)):
  (∑ i,(acu (mult 24 p.d p.knee (k i)) 8 1 p.T -
   acu (mult 24 p.d p.knee (k i)-k i) 6 1 (p.T-H))) <
   agu wY p.W 8 1 p.T-agu wY (p.W-WF) 6 1 (p.T-H):=by
 have c:(0:ℚ)<(N:ℚ)*576:=by norm_num[N]
 have g:=mul_lt_mul_of_pos_right e c
 rw[add_mul,div_mul_cancel₀ _ c.ne',div_mul_cancel₀ _ c.ne'] at g
 have f:=mul_lt_mul_of_pos_right g (by positivity:(0:ℚ)< p.T+1)
 have h:=mul_le_mul_of_nonneg_left
  (show (p.T:ℚ)<=p.T+1 by linarith) (mul_nonneg l.positive.le c.le)
 have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset E))=>
  kO p.d p.knee (k i) p.T H l.dcap o u)
 simp only[Finset.sum_add_distrib,<-Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at q
 have b:(∑ i,((acu (mult 24 p.d p.knee (k i)) 8 1 p.T -
   acu (mult 24 p.d p.knee (k i)-k i) 6 1 (p.T-H)):ℤ):ℚ) <=
   (∑ i,(aUQ p.d p.knee (k i):ℚ))*(p.T+1)+(N:ℚ)*(rankKerD (24+(p.knee-1)*p.d) 6:ℚ)*((197+8+2*(24+(p.knee-1)*p.d):ℕ):ℚ):=by
  have m:=(Int.cast_le (R:=ℚ)).mpr q
  push_cast at m ⊢
  nlinarith only[m]
 have t:(aoK wY p.W 8:ℚ)<=(udw wY p.W 8:ℚ)*(p.W/(wY-1):ℕ):=by
  exact_mod_cast b92 p.W 8
 have j:(udw wY (p.W-WF) 6:ℚ)*(p.T-H+1)<=
   (udw wY (p.W-WF) 6:ℚ)*(p.T+1):=by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith
 have r:(0:ℚ)<=aoK wY (p.W-WF) 6:=by positivity
 have a:=l.cost
 unfold Di at a
 push_cast at a
 have v:((agu wY p.W 8 1 p.T-agu wY (p.W-WF) 6 1 (p.T-H):ℤ):ℚ) =
   (udw wY p.W 8:ℚ)*(p.T+1)-aoK wY p.W 8-
   ((udw wY (p.W-WF) 6:ℚ)*((p.T:ℚ)-H+1)-aoK wY (p.W-WF) 6):=by
  unfold agu
  push_cast [Nat.cast_sub o]
  ring
 apply(Int.cast_lt (R:=ℚ)).mp
 rw[v]
 push_cast at b ⊢
 nlinarith only[f,h,a,b,t,j,r]
lemma fQA{e h:I->K}(f:Model e h)(b:mixed 1 f.F<=197)
  (p:Do)(c:Valid p)(r:I->ℕ)(S:Finset I)(g:ℚ)
  (lo:p.lo<=(f.WF:ℚ)/wY)(hi:(f.WF:ℚ)/wY<=p.hi)(v:(p.dg:ℚ)<=g)(w:g<=top p.d2 p.dg p.d1 ((f.WF:ℚ)/wY))
  (l:Profile p.d2 p.dg p.d1 p.ds p.mode f.k r S ((f.WF:ℚ)/wY) g):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=degree p /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=height p) /\
   ∀ (z:K)(P:K[X])(Az:Finset I),P.natDegree<=wY->A<=Az.card ->
    (∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=e i+z*h i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0->triEval R z P=0:=by
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have m:(0:ℚ)< wY:=by decide
 have s:f.WF<=p.WFhi:=by
  exact_mod_cast ((div_le_iff₀ m).mp hi).trans c.upper
 have y:=s.trans c.space
 have span:=aBS n p c.knee c.shape c.points c.corners c.span c.scale f.k r S _ g lo hi v w l
 have o:=uwN.drG p.W 2 24 8 f.WF (by decide) y
  (show (f.WF:ℚ)/wY*wY<=f.WF by rw[div_mul_cancel₀ _ m.ne'])
 have x:p.delta+(∑ i,(aUQ p.d p.knee (f.k i):ℚ))/((N:ℚ)*576) <
   ((udw wY p.W 8:ℚ)-udw wY (p.W-f.WF) 6)/((N:ℚ)*576):=by
  change _<=((udw wY p.W 8:ℚ)-udw wY (p.W-f.WF) 6)/((N:ℚ)*24*24) at o
  rw[show (N:ℚ)*24*24=(N:ℚ)*576 by ring] at o
  exact span.trans_le o
 have q:mixed 1 f.F<=p.T:=b.trans ((Nat.le_add_left _ _).trans c.globalCap)
 have t:p.W/(wY-1)<=p.T-mixed 1 f.F+1:=
  (Nat.le_sub_of_add_le ((Nat.add_le_add_left b _).trans c.globalCap)).trans (Nat.le_succ _)
 have u:8+2*(24+(p.knee-1)*p.d)<=p.T-mixed 1 f.F+1:=
  (Nat.le_sub_of_add_le ((Nat.add_le_add_left b _).trans c.localCap)).trans (Nat.le_succ _)
 exact ukM.cNu f 24 8 p.d p.knee p.W p.T p.WFhi c.dcap (by decide)
  s c.space b q t u (ej8 n p c f.WF _ q b f.k x) c.load
def EI(p:Do):Prop:=
 max (height p:ℚ) (urM.uhQ 1 (degree p) (height p))<=5000000000000000000 /\
 degree p<=99950/\height p<2^192
namespace u6C
def fold(f:ℕ->ℕ):ℕ->ℕ
 | 0=>0
 | n+1=>fold f n+f n
lemma fold_eq(f:ℕ->ℕ)(n:ℕ):fold f n = ∑ i∈Finset.range n,f i:=by
 induction n with
 | zero=>simp[fold]
 | succ n ih=>rw[fold,ih,Finset.sum_range_succ]
def bm0(w W u:ℕ):ℕ:=
 if u<=W then
  let t:=W-u
  let b:=t/(2*w)
  (b+1)*(t/2+1)-w*b*(b+1)/2
 else 0
def bsi(w W s:ℕ):ℕ:=
  fold (fun k=>bm0 w W (k*(w-1)) +
    if k < s then bm0 w W (k*(w-1)+w) else 0) (s+1)
lemma dh3(w W s:ℕ):bsi w W s=udw w W s:=by
 unfold bsi udw
 rw[fold_eq]
 apply Finset.sum_congr rfl
 intro k a
 have h:k<=s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp a)
 rw[Finset.sum_range_succ,Finset.sum_range_one,Nat.add_zero k,if_pos h,
  zero_mul,add_zero,one_mul]
 rfl
def u2i(q B H:ℕ):ℕ:=
 ((2*B-1)*H+q*1048576*B)*427846+
  1048577*(q*B+H*(1+2097149*(2*B-1)+2*(B-2097151)))
lemma fuW(q B H L:ℕ)(c:0 < B)(h:u2i q B H<=L*427846):
 urM.uhQ q B H<=(L:ℚ):=by
 have b:(u2i q B H:ℚ)<=((L*427846:ℕ):ℚ):=by exact_mod_cast h
 have a:1<=2*B:=by omega
 unfold u2i at b
 push_cast [Nat.cast_sub a] at b
 change (2*(B:ℚ)-1)*(H:ℚ)+(((1048577:ℕ):ℚ)/((427846:ℕ):ℚ)) *
     ((q:ℚ)*(B:ℚ)+(H:ℚ)*(1+(2*((1048575:ℕ):ℚ)-1)*(2*(B:ℚ)-1)+
       2*((B-2097151:ℕ):ℚ)))+(q:ℚ)*((1048576:ℕ):ℚ)*(B:ℚ)<=(L:ℚ)
 simp only[Nat.cast_ofNat]
 linarith only[b]
end u6C
private def k38(z:ℚ):ℚ:=
 let d:ℤ:=z.den
 (Og.dqT wY (8-2) z.num d:ℚ) /
  ((8*(wY:ℤ)*d*d:ℤ):ℚ)
private lemma nUC(z:ℚ):
  k38 z=uqX wY z (8-2):=by
 have a:0 < (z.den:ℤ):=by exact_mod_cast z.den_pos
 unfold k38
 dsimp only
 rw[Og.hTC wY (8-2) (by decide) z.num _ a]
 rw[Int.cast_natCast,Rat.num_div_den]
private def fzg(p:Do)(c:ℚ):ℚ:=
 ((u6C.bsi wY p.W 8:ℚ)-k38 ((p.W:ℚ)-c*(wY:ℚ))) /
  ((N:ℚ)*(24:ℚ)*(24:ℚ))
private lemma nUJ(p:Do)(c:ℚ):fzg p c=quotient p c:=by
 simp only[fzg,nUC,u6C.dh3,quotient,
  uwN.aqM,Nat.cast_ofNat]
private def i9z(p:Do):ℕ:=
 u6C.bsi wY p.W 8*(p.W/(wY-1)) +
 N*uun (24+(p.knee-1)*p.d) 6*(197+8+2*(24+(p.knee-1)*p.d))
private lemma nT7(p:Do):i9z p=Di p:=by
 rw[i9z,Di,u6C.dh3,u8M]
def hTJ(p:Do):Bool:=
  decide (p.lo < p.hi/\p.d<=24/\(2<=p.knee/\p.knee<=24) /\
    ((0<p.dg/\p.dg<=12/\2*(p.dg/2)=p.dg)/\(0<p.ds/\p.ds<=14)/\p.mode≠3 /\
      p.dg<=p.d2/\p.dg<=p.d1) /\
    0 < p.scale/\0 < p.delta/\p.hi*wY<=p.WFhi/\p.WFhi<=p.W /\
    p.W/(wY-1)+197<=p.T/\8+2*(24+(p.knee-1)*p.d)+197<=p.T /\
    (i9z p:ℚ)<=p.delta*N*576*p.T /\
    p.W+p.d*(p.WFhi-(wY-1)) < (2*24+(2*p.knee-3)*p.d)*A /\
    (a5t p p.lo (p.dg:ℚ) < fzg p p.lo /\
     a5t p p.lo (top p.d2 p.dg p.d1 p.lo) < fzg p p.lo /\
     a5t p p.hi (p.dg:ℚ) < fzg p p.hi /\
     a5t p p.hi (top p.d2 p.dg p.d1 p.hi) < fzg p p.hi) /\
    0 < degree p/\height p<=5000000000000000000 /\
    u6C.u2i 1 (degree p) (height p)<=5000000000000000000*427846 /\
    degree p<=99950/\height p < 2^192)
lemma ET(p:Do)(h:hTJ p=true)
  (a:ctc p=true):Valid p/\EI p:=by
 unfold hTJ at h
 obtain⟨l,d,k,s,sc,pos,up,sp,gc,lc,cost,load,corn,dpos,heightLe,MS,deg,ht⟩ :=
  of_decide_eq_true h
 rw[nT7] at cost
 simp only[nUJ] at corn
 refine⟨⟨l,d,k,s,sc,pos,up,sp,gc,lc,cost,load,a,corn⟩,?_,deg,ht⟩
 have v:=u6C.fuW 1 (degree p) (height p) 5000000000000000000 dpos MS
 have q:=max_le (Nat.cast_le.mpr heightLe:(height p:ℚ)<=((5000000000000000000:ℕ):ℚ)) v
 simpa only[Nat.cast_ofNat] using q
def sV(d2 dg d1 ds mode:ℕ)(l u:ℚ):Prop:=
 ∀ c:ℚ,l<=c->c<=u -> ∃ p:Do,Valid p/\EI p /\
  p.d2=d2/\p.dg=dg/\p.d1=d1/\p.ds=ds/\p.mode=mode/\p.lo<=c/\c<=p.hi
lemma ER(p:Do)(b:Valid p)(a:EI p):
  sV p.d2 p.dg p.d1 p.ds p.mode p.lo p.hi:=
 fun _ lo hi=>⟨p,b,a,rfl,rfl,rfl,rfl,rfl,lo,hi⟩
lemma join{d2 dg d1 ds mode:ℕ}{l p u:ℚ}
  (left:sV d2 dg d1 ds mode l p)(right:sV d2 dg d1 ds mode p u):
  sV d2 dg d1 ds mode l u:=by
 intro c d b
 rcases le_total c p with a | a
 ·exact left c d a
 ·exact right c a b
lemma lZN{d2 dg d1 ds mode:ℕ}{l u:ℚ}(j:sV d2 dg d1 ds mode l u)
  {b c:I->K}(f:Model b c)(o:mixed 1 f.F<=197)
  (r:I->ℕ)(e:Finset I)(g:ℚ)
  (x:l<=(f.WF:ℚ)/wY)(s:(f.WF:ℚ)/wY<=u)
  (v:(dg:ℚ)<=g)(w:g<=top d2 dg d1 ((f.WF:ℚ)/wY))
  (n:Profile d2 dg d1 ds mode f.k r e ((f.WF:ℚ)/wY) g)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)(h: ∀ z∈S,A<=(Az z).card)
  (a: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=b i+z*c i)
  (t: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (d: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0)(q: ∀ z∈S,ufs b c (Az z)):
  (S.card:ℚ)<=5000000000000000000:=by
 obtain⟨p,ok,MS,rfl,rfl,rfl,rfl,rfl,low,high⟩:=j _ x s
 obtain⟨R,ne,rb,cap,zero⟩:=fQA f o p ok r e g low high v w n
 apply le_trans _ MS.1
 exact urM.un4 b c 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z m=>zero z _ _ (deg z m) (h z m) (a z m) (t z m) (d z m))
  h (fun z m i s=>by simpa only[pow_one] using a z m i s) q
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
