import ProximityPrize.SubmissionBinaryLower.KeyLookup68
import ProximityPrize.SubmissionBinaryLower.WeightedQuadraticK6410
import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import ProximityPrize.SubmissionBinaryLower.QuotRows67
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult Bc1)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
structure Ora where
 ua:ℕ
 vg:ℕ
 vh1:ℕ
 vh2:ℕ
 BGe:ℕ
 BF8:ℕ
 BHF:ℕ
 AuP:ℕ
structure Yf where
 lo:ℚ
 hi:ℚ
 d:ℕ
 Acv:ℕ
 d2:ℕ
 dg:ℕ
 d1:ℕ
 ds:ℕ
 mode:ℕ
 W:ℕ
 CHi:ℕ
 T:ℕ
 scale:ℕ
 offset:ℕ
 delta:ℚ
 dual:Ora
def CWn (d Acv k:ℕ):ℕ:=
 uun (mult 24 d Acv k) 8-uun (mult 24 d Acv k-k) 6
theorem LHh (d Acv k:ℕ):
  CWn d Acv k=Qc (mult 24 d Acv k) 8-Qc (mult 24 d Acv k-k) 6:=by
 simp only[CWn,u8M]
def SP (UZ:Bool) (a:ℕ):=if UZ then a else 0
def Shape (d2 dg d1 ds mode:ℕ):Prop:=
 (0<dg/\dg<=12/\2*(dg/2)=dg)/\ (0<ds/\ds<=14)/\mode≠3/\dg<=d2/\dg<=d1
def EXp (p:Yf) (k r:ℕ):ℕ:=
 if p.ds+3<=k then 2*p.dg*k+p.ds*r-p.ds*p.dg
 else uja p.mode p.dg p.ds k r
private theorem Kj (p:Yf) (shape:Shape p.d2 p.dg p.d1 p.ds p.mode):
  (0<p.dg/\p.dg<=12/\2*(p.dg/2)=p.dg)/\
  (0<p.ds/\p.ds<=14)/\p.mode≠3/\p.dg<=p.d2/\p.dg<=p.d1:=by
 exact shape
private theorem L6 (p:Yf) (shape:Shape p.d2 p.dg p.d1 p.ds p.mode) (k r:ℕ):
  EXp p k r=uja p.mode p.dg p.ds k r:=by
 obtain ⟨hg,hs,hm,_,_⟩:=Kj p shape
 unfold EXp
 split_ifs with hk
 .exact (JiC _ _ _ _ _ hg.1 hs.1 hg.2.2 (fun e=>(hm e).elim) hk).symm
 .rfl
def rhs (p:Yf) (k r:ℕ) (UZ:Bool):ℕ:=
 p.dual.vg*SP UZ r+p.dual.vh1*SP UZ (2*k-1-r)+p.dual.vh2*SP UZ (2*k-2-r)+
  p.dual.BGe*ul8.charge p.d2 p.dg p.d1 r+
  p.dual.BF8*(2*k-1-r-(p.d1-p.dg))+
  p.dual.BHF*(2*k-2-r-(p.d2-p.dg))+
  p.dual.AuP*EXp p k r
def jJ (p:Yf) (k r:ℕ) (UZ:Bool):Prop:=
 p.scale*CWn p.d p.Acv k+576*SP UZ p.dual.ua<=p.offset+576*rhs p k r UZ
instance (p:Yf) (k r:ℕ) (UZ:Bool):Decidable (jJ p k r UZ):=
 inferInstanceAs (Decidable (_<=_))
def Fkc (p:Yf):Bool:=(List.range 25).all fun k=>
 (List.range (2*k+1)).all fun r=>decide (jJ p k r false) && decide (jJ p k r true)
private theorem K9 (d Acv k:ℕ) (K3:2<=Acv/\Acv<=24)
  (h:24<=k):CWn d Acv k=Qc (24-d) 8:=by
 rw[LHh]
 unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le ((Nat.sub_le _ _).trans h)]
 simp[Qc]
theorem R9Y (p:Yf) (K3:2<=p.Acv/\p.Acv<=24)
  (shape:Shape p.d2 p.dg p.d1 p.ds p.mode) (checked:Fkc p=true)
  (k r:ℕ) (hr:r<=2*k) (UZ:Bool):jJ p k r UZ:=by
 obtain ⟨hdg,hds,_,_,_⟩:=Kj p shape
 have bounded (a b:ℕ) (ha:a<=24) (hb:b<=2*a):jJ p a b UZ:=by
  have h:=(List.all_eq_true.mp checked) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp ((List.all_eq_true.mp h) b (List.mem_range.mpr (by omega)))
  cases UZ
  .exact of_decide_eq_true e.1
  .exact of_decide_eq_true e.2
 by_cases hk:k<=24
 .exact bounded k r hk hr
 .let AE9:=min r 48
  have rle:AE9<=r:=min_le_left _ _
  have L8:AE9<=48:=min_le_right _ _
  have jS:2*24-1-AE9<=2*k-1-r:=by dsimp[AE9];omega
  have jO:2*24-2-AE9<=2*k-2-r:=by dsimp[AE9];omega
  have AGk:ul8.charge p.d2 p.dg p.d1 AE9<=
    ul8.charge p.d2 p.dg p.d1 r:=by
   have h:=ul8.Mve p.d2 p.dg p.d1 AE9 r (r-AE9)
    rle rfl (by dsimp[AE9];omega)
   omega
  have ANq:2*24-1-AE9-(p.d1-p.dg)<=2*k-1-r-(p.d1-p.dg):=by dsimp[AE9];omega
  have AN6:2*24-2-AE9-(p.d2-p.dg)<=2*k-2-r-(p.d2-p.dg):=by dsimp[AE9];omega
  have al:EXp p 24 AE9<=EXp p k r:=by
   simp only[EXp,if_pos (show p.ds+3<=24 by omega),
    if_pos (show p.ds+3<=k by omega)]
   exact Nat.sub_le_sub_right (Nat.add_le_add
    (Nat.mul_le_mul_left (2*p.dg) (by omega))
    (Nat.mul_le_mul_left p.ds rle)) _
  have fit_mono {a b:ℕ} (h:a<=b):SP UZ a<=SP UZ b:=by cases UZ<;>simp[SP,h]
  have Dnu:rhs p 24 AE9 UZ<=rhs p k r UZ:=by
   unfold rhs
   gcongr
   .exact fit_mono rle
   .exact fit_mono jS
   .exact fit_mono jO
  have h:=bounded 24 AE9 le_rfl (by exact L8)
  unfold jJ at h ⊢
  rw[K9 p.d p.Acv k K3 (by omega),<-K9 p.d p.Acv 24 K3 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ Dnu) _)
noncomputable def HT5 (f:ℕ->Bool) (n:ℕ):Bool:=Nat.rec true (fun k acc=>acc && f k) n
theorem Msx (f:ℕ->Bool) (n:ℕ):HT5 f n=(List.range n).all f:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
  show (HT5 f n && f n)=_
  rw[List.range_succ,List.all_append,ih]
  simp
noncomputable def Ot7 (p:Yf) (k r:ℕ) (UZ:Bool):ℕ:=
 Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
  (Nat.mul p.dual.vg (SP UZ r)) (Nat.mul p.dual.vh1 (SP UZ (2*k-1-r))))
  (Nat.mul p.dual.vh2 (SP UZ (2*k-2-r))))
  (Nat.mul p.dual.BGe (ul8.charge p.d2 p.dg p.d1 r)))
  (Nat.mul p.dual.BF8 (2*k-1-r-(p.d1-p.dg))))
  (Nat.mul p.dual.BHF (2*k-2-r-(p.d2-p.dg))))
  (Nat.mul p.dual.AuP (EXp p k r))
private theorem Lg (a b c d:ℕ):
    c*b+a*d -2*(a*c)<=utt a b c d:=by
 unfold utt
 by_cases ha:(a==0)=true
 . have:a=0:=by simpa using ha
   simp [this]
 by_cases hc:(c==0)=true
 . have:c=0:=by simpa using hc
   rw [if_neg ha,if_pos hc]
   simp [this]
 . rw [if_neg ha,if_neg hc]
   dsimp only
   have Kw (v w:ℕ):
       2*min (a*c) v+min (a*c -min (a*c) v) w<=2*(a*c):=by
    have ACX:=min_le_left (a*c) v
    have AM1:=min_le_left (a*c -min (a*c) v) w
    omega
   exact Nat.sub_le_sub_left (Kw _ _) _
private theorem LR (p:Yf) (k r:ℕ) (he:2*(p.dg/2)=p.dg)
    (hm:p.mode ≠ 3) (hk:0<k):
    2*p.dg*k+p.ds*r -p.ds*p.dg<=EXp p k r:=by
 have x:p.dg/2*(4*k+4)=2*p.dg*k+2*p.dg:=by
  calc
   _=2*(2*(p.dg/2))*k+2*(2*(p.dg/2)):=by ring
   _=_:=by rw [he]
 have y:2*(p.ds*(p.dg/2))=p.ds*p.dg:=by
  rw [mul_left_comm,he]
 have bound:=Lg p.ds (4*k+4) (p.dg/2) r
 rw [x,y] at bound
 have v:2*p.dg*k+p.ds*r -p.ds*p.dg<=
     utt p.ds (4*k+4) (p.dg/2) r -2*p.dg:=by omega
 unfold EXp
 split
 . exact le_rfl
 . unfold uja
   rw [if_neg (by simpa using hk.ne'),if_neg (by simpa using hm)]
   split
   . exact v.trans (le_max_left _ _)
   . exact v
private noncomputable def K7 (p:Yf) (k:ℕ) (g:Bool ->ℕ):Bool:=
 decide (Nat.add (Nat.mul p.scale (CWn p.d p.Acv k)) (Nat.mul 576 (SP false p.dual.ua))<=
   Nat.add p.offset (Nat.mul 576 (g false))) &&
 decide (Nat.add (Nat.mul p.scale (CWn p.d p.Acv k)) (Nat.mul 576 (SP true p.dual.ua))<=
   Nat.add p.offset (Nat.mul 576 (g true)))
private theorem K8 (p:Yf) (k:ℕ) (g:Bool ->ℕ)
    (h:K7 p k g=true) (b:Bool):
    p.scale*CWn p.d p.Acv k+576*SP b p.dual.ua<=p.offset+576*g b:=by
 have h':=(Bool.and_eq_true _ _).mp h
 cases b
 . exact of_decide_eq_true h'.1
 . exact of_decide_eq_true h'.2
structure GTP where
  a:ℕ
  b:ℕ
  c:ℕ
  d:ℕ
  e:ℕ
def IAE (p:Yf) (UZ:Bool) (u:GTP):Bool:=
  decide (u.a<=SP UZ p.dual.vh1/\ u.b<=SP UZ p.dual.vh2/\
    u.c<=p.dual.BF8/\ u.d<=p.dual.BHF/\ u.e<=p.dual.BGe/\
    u.a+u.b+u.c+u.d<=SP UZ p.dual.vg+u.e+p.dual.AuP*p.ds)
def uhy (p:Yf) (u:GTP) (k:ℕ):ℕ:=
  2*k*(u.a+u.b+u.c+u.d+p.dual.AuP*p.dg) -
    (u.a+2*u.b+u.c*(1+(p.d1-p.dg))+u.d*(2+(p.d2-p.dg))+
     u.e*p.dg+p.dual.AuP*p.ds*p.dg)
private theorem K4 (n r d:ℕ) {m w:ℕ} (h:m<=w):
    m*n<=w*(n-d-r)+m*d+m*r:=by
  calc
    _<=m*(n-d-r+d+r):=Nat.mul_le_mul_left _ (by omega)
    _=m*(n-d-r)+m*d+m*r:=by rw [Nat.mul_add,Nat.mul_add]
    _<=_:=Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _
private theorem L5 (p:Yf) (UZ:Bool) (u:GTP) (k r:ℕ)
    (he:2*(p.dg/2)=p.dg) (hm:p.mode ≠ 3)
    (ok:IAE p UZ u=true):
    uhy p u k<=rhs p k r UZ:=by
  by_cases h0:k=0
  . subst k
    simp [uhy]
  unfold IAE at ok
  obtain ⟨ha,hb,hc,hd,he',bal⟩:=of_decide_eq_true ok
  have ACX:=K4 (2*k) r 1 ha
  have AM1:=K4 (2*k) r 2 hb
  have BNz:=K4 (2*k) r (1+(p.d1-p.dg)) hc
  have Dru:=K4 (2*k) r (2+(p.d2-p.dg)) hd
  rw [show 2*k-(1+(p.d1-p.dg))-r=2*k-1-r-(p.d1-p.dg) by omega] at BNz
  rw [show 2*k-(2+(p.d2-p.dg))-r=2*k-2-r-(p.d2-p.dg) by omega] at Dru
  have ch:r-p.dg<=ul8.charge p.d2 p.dg p.d1 r:=by
    unfold ul8.charge
    split_ifs
    . exact le_max_left _ _
    . exact le_rfl
  have hg:u.e*r<=p.dual.BGe*ul8.charge p.d2 p.dg p.d1 r+u.e*p.dg:=by
    calc
      _<=u.e*(r-p.dg+p.dg):=Nat.mul_le_mul_left _ (by omega)
      _<=_:=by
        rw [Nat.mul_add]
        exact Nat.add_le_add_right (Nat.mul_le_mul he' ch) _
  have hr:=Nat.mul_le_mul_left p.dual.AuP
    (Nat.sub_le_iff_le_add.mp (LR p k r he hm (Nat.pos_of_ne_zero h0)))
  have hb':=Nat.mul_le_mul_right r bal
  have A3f:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ACX AM1) (Nat.add_le_add BNz Dru))
    (Nat.add_le_add (Nat.add_le_add hg hr) hb')
  have move (w z:ℕ):w*SP UZ z=SP UZ w*z:=by cases UZ<;>simp [SP]
  let O1:=u.e*r+p.dual.AuP*p.ds*r+(u.a+u.b+u.c+u.d)*r
  unfold uhy
  apply Nat.sub_le_iff_le_add.mpr
  suffices h:
      2*k*(u.a+u.b+u.c+u.d+p.dual.AuP*p.dg)+O1<=
      rhs p k r UZ+(u.a+2*u.b+u.c*(1+(p.d1-p.dg))+u.d*(2+(p.d2-p.dg))+
       u.e*p.dg+p.dual.AuP*p.ds*p.dg)+O1 from Nat.le_of_add_le_add_right h
  unfold rhs
  rw [move,move,move]
  exact le_trans (le_of_eq (by dsimp only [O1];ring):_<=_) (le_trans A3f (le_of_eq (by dsimp only [O1];ring)))
noncomputable def B1g (p:Yf) (x y:GTP) (k:ℕ):Bool:=
  (decide (p.scale*CWn p.d p.Acv k<=p.offset+576*uhy p x k) &&
   decide (p.scale*CWn p.d p.Acv k+576*p.dual.ua<=p.offset+576*uhy p y k)) ||
  HT5 (fun r=>K7 p k (Ot7 p k r)) (2*k+1)
theorem jT (p:Yf) (x y:GTP)
    (h:((decide (2*(p.dg/2)=p.dg/\ p.mode ≠ 3) && IAE p false x &&
       IAE p true y) && HT5 (B1g p x y) 25)=true):
    Fkc p=true:=by
  obtain ⟨h,rows⟩:=(Bool.and_eq_true _ _).mp h
  obtain ⟨h,hy⟩:=(Bool.and_eq_true _ _).mp h
  obtain ⟨h,hx⟩:=(Bool.and_eq_true _ _).mp h
  obtain ⟨he,hm⟩:=of_decide_eq_true h
  rw [Msx] at rows
  unfold Fkc
  apply List.all_eq_true.mpr
  intro k hk
  have row:=List.all_eq_true.mp rows k hk
  unfold B1g at row
  apply List.all_eq_true.mpr
  intro r hr
  apply (Bool.and_eq_true _ _).mpr
  rcases (Bool.or_eq_true _ _).mp row with line | exactRow
  . obtain ⟨ACX,AM1⟩:=(Bool.and_eq_true _ _).mp line
    have a:=(of_decide_eq_true ACX).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 576 (L5 p false x k r he hm hx)) p.offset)
    have b:=(of_decide_eq_true AM1).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 576 (L5 p true y k r he hm hy)) p.offset)
    constructor
    . apply decide_eq_true
      simpa only [jJ,SP,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.add_zero] using a
    . exact decide_eq_true b
  . rw [Msx] at exactRow
    have h:=List.all_eq_true.mp exactRow r hr
    exact ⟨decide_eq_true (K8 _ _ _ h false),decide_eq_true (K8 _ _ _ h true)⟩
def EqE (p:Yf) (c g:ℚ):ℚ:=
 -(p.dual.ua:ℚ)*A+
 p.dual.vg*(g*wY)+p.dual.vh1*((c-1-g)*wY+1)+p.dual.vh2*((c-2-g)*wY+2)+
 p.dual.BGe*((g-p.dg)*wY)+
 p.dual.BF8*((c-1-g-((p.d1-p.dg:ℕ):ℚ))*wY+1)+
 p.dual.BHF*((c-2-g-((p.d2-p.dg:ℕ):ℚ))*wY+2)+
 p.dual.AuP*(((p.dg*(c-p.ds)+p.ds*g))*wY)
def Cw2 (p:Yf) (c g:ℚ):ℚ:=
 p.delta+(p.offset:ℚ)/(576*p.scale)+EqE p c g/((N:ℚ)*p.scale)
def top (d2 dg d1:ℕ) (c:ℚ):ℚ:=
 max (dg:ℚ) (c-((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ))
def quotient (p:Yf) (c:ℚ):ℚ:=uwN.BF0 p.W 2 24 8 c
def Ifp (p:Yf):Prop:=
 Cw2 p p.lo (p.dg:ℚ)<quotient p p.lo/\Cw2 p p.lo (top p.d2 p.dg p.d1 p.lo)<quotient p p.lo/\
 Cw2 p p.hi (p.dg:ℚ)<quotient p p.hi/\Cw2 p p.hi (top p.d2 p.dg p.d1 p.hi)<quotient p p.hi
private theorem D1p (p:Yf) (x y a b t:ℚ):
  Cw2 p ((1-t)*x+t*y) ((1-t)*a+t*b)=(1-t)*Cw2 p x a+t*Cw2 p y b:=by
 unfold Cw2 EqE
 ring
theorem HWm {a b c d t:ℚ} (h₀:0<=t) (ACX:t<=1) (hl:a<c) (hr:b<d):
  (1-t)*a+t*b<(1-t)*c+t*d:=by
 by_cases h:t=0
 .simpa [h] using hl
 have pos:0<t:=lt_of_le_of_ne h₀ (Ne.symm h)
 have hm:=mul_lt_mul_of_pos_left hr pos
 have he:=mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr ACX)
 linarith
theorem OkS (p:Yf) (ok:Ifp p) (span:p.lo<p.hi) (c g:ℚ)
  (low:p.lo<=c) (high:c<=p.hi) (gl:(p.dg:ℚ)<=g) (gu:g<=top p.d2 p.dg p.d1 c):
  Cw2 p c g<quotient p c:=by
 let t:=(c-p.lo)/(p.hi-p.lo)
 have den:0<p.hi-p.lo:=sub_pos.mpr span
 have BCK:0<=t:=div_nonneg (sub_nonneg.mpr low) den.le
 have Ctu:t<=1:=(div_le_one den).mpr (sub_le_sub_right high _)
 have cl:c=(1-t)*p.lo+t*p.hi:=by dsimp[t];field_simp[den.ne'];ring
 let sh:ℚ:=((max (2+(p.d2-p.dg)) (1+(p.d1-p.dg)):ℕ):ℚ)
 let B43:=(1-t)*top p.d2 p.dg p.d1 p.lo+t*top p.d2 p.dg p.d1 p.hi
 have mb:(p.dg:ℚ)<=B43:=by
  have l:=mul_le_mul_of_nonneg_left (le_max_left ((p.dg:ℚ):ℚ) (p.lo-sh+2/wY)) (sub_nonneg.mpr Ctu)
  have r:=mul_le_mul_of_nonneg_left (le_max_left ((p.dg:ℚ):ℚ) (p.hi-sh+2/wY)) BCK
  change (1-t)*(p.dg:ℚ)<=(1-t)*top p.d2 p.dg p.d1 p.lo at l
  change t*(p.dg:ℚ)<=t*top p.d2 p.dg p.d1 p.hi at r
  dsimp only[B43]
  nlinarith only[l,r]
 have mc:g<=B43:=by
  refine gu.trans (max_le mb ?_)
  have l:=mul_le_mul_of_nonneg_left (le_max_right ((p.dg:ℚ):ℚ) (p.lo-sh+2/wY)) (sub_nonneg.mpr Ctu)
  have r:=mul_le_mul_of_nonneg_left (le_max_right ((p.dg:ℚ):ℚ) (p.hi-sh+2/wY)) BCK
  change _<=(1-t)*top p.d2 p.dg p.d1 p.lo at l
  change _<=t*top p.d2 p.dg p.d1 p.hi at r
  rw[cl]
  dsimp only[B43,sh] at l r ⊢
  nlinarith only[l,r]
 have sec:(1-t)*quotient p p.lo+t*quotient p p.hi<=quotient p c:=
  uwN.u9G p.W 2 24 8 (by decide) low high span
 have bot:Cw2 p c (p.dg:ℚ)<quotient p c:=by
  have ax:=D1p p p.lo p.hi (p.dg:ℚ) (p.dg:ℚ) t
  rw[<-cl,show (1-t)*((p.dg:ℚ):ℚ)+t*(p.dg:ℚ)=(p.dg:ℚ) by ring] at ax
  rw[ax]
  exact (HWm BCK Ctu ok.1 ok.2.2.1).trans_le sec
 have Kw:Cw2 p c B43<quotient p c:=by
  have ax:=D1p p p.lo p.hi (top p.d2 p.dg p.d1 p.lo) (top p.d2 p.dg p.d1 p.hi) t
  rw[<-cl] at ax
  change Cw2 p c B43=_ at ax
  rw[ax]
  exact (HWm BCK Ctu ok.2.1 ok.2.2.2).trans_le sec
 by_cases z:(p.dg:ℚ)=B43
 .have eq:g=(p.dg:ℚ):=le_antisymm (mc.trans z.symm.le) gl
  rwa [eq]
 .have pos:0<B43-(p.dg:ℚ):=sub_pos.mpr (lt_of_le_of_ne mb z)
  let u:=(g-(p.dg:ℚ))/(B43-(p.dg:ℚ))
  have Kc:0<=u:=div_nonneg (sub_nonneg.mpr gl) pos.le
  have Kl:u<=1:=(div_le_one pos).mpr (sub_le_sub_right mc _)
  have ge:g=(1-u)*(p.dg:ℚ)+u*B43:=by dsimp[u];field_simp[pos.ne'];ring
  have ax:=D1p p c c (p.dg:ℚ) B43 u
  rw[show (1-u)*c+u*c=c by ring,<-ge] at ax
  rw[ax,<-show (1-u)*quotient p c+u*quotient p c=quotient p c by ring]
  exact HWm Kc Kl bot Kw
structure Profile {I:Type*} [Fintype I] (d2 dg d1 ds mode:ℕ) (k r:I->ℕ) (S:Finset I) (c g:ℚ):Prop where
 CJh:∀ i,r i<=2*k i
 many:A<=S.card
 Pji:(∑ i∈S,(r i:ℚ))<=g*wY
 O9M:(∑ i∈S,((2*k i-1-r i:ℕ):ℚ))<=(c-1-g)*wY+1
 O9N:(∑ i∈S,((2*k i-2-r i:ℕ):ℚ))<=(c-2-g)*wY+2
 O9J:(∑ i,((ul8.charge d2 dg d1 (r i):ℕ):ℚ))<=(g-dg)*wY
 O1Y:(∑ i,((2*k i-1-r i-(d1-dg):ℕ):ℚ))<=(c-1-g-((d1-dg:ℕ):ℚ))*wY+1
 O1Z:(∑ i,((2*k i-2-r i-(d2-dg):ℕ):ℚ))<=(c-2-g-((d2-dg:ℕ):ℚ))*wY+2
 rf:(∑ i,(uja mode dg ds (k i) (r i):ℚ))<=((dg*(c-ds)+ds*g))*wY
theorem HTJ {I:Type*} [Fintype I] [DecidableEq I] (S:Finset I) (f:I->ℕ):
  (∑ i,SP (decide (i∈S)) (f i))=∑ i∈S,f i:=by
 rw[show S=Finset.univ.filter (·∈S) by ext i;simp,Finset.sum_filter]
 simp[SP]
theorem BfU {I:Type*} [Fintype I] [DecidableEq I] (n:Fintype.card I=N)
  (p:Yf) (K3:2<=p.Acv/\p.Acv<=24)
  (shape:Shape p.d2 p.dg p.d1 p.ds p.mode) (points:Fkc p=true) (ok:Ifp p)
  (span:p.lo<p.hi) (scale:0<p.scale)
  (k r:I->ℕ) (S:Finset I) (c g:ℚ) (low:p.lo<=c) (high:c<=p.hi)
  (gl:(p.dg:ℚ)<=g) (gu:g<=top p.d2 p.dg p.d1 c) (h:Profile p.d2 p.dg p.d1 p.ds p.mode k r S c g):
  p.delta+(∑ i,(CWn p.d p.Acv (k i):ℚ))/((N:ℚ)*576)<quotient p c:=by
 classical
 let v:=p.dual
 let u (i:I):=rhs p (k i) (r i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:I) _=>
  R9Y p K3 shape points (k i) (r i) (h.CJh i) (decide (i∈S)))
 change (∑ i,(p.scale*CWn p.d p.Acv (k i)+576*SP (decide (i∈S)) v.ua))<=
  (∑ i,(p.offset+576*u i)) at pt
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,HTJ,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(p.scale:ℚ)*(∑ i,(CWn p.d p.Acv (k i):ℚ))+576*(S.card:ℚ)*v.ua<=
   (N:ℚ)*p.offset+576*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show p.scale*(∑ i,CWn p.d p.Acv (k i))+576*S.card*v.ua<=N*p.offset+576*(∑ i,u i) by
   simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i)=
   v.vg*(∑ i∈S,r i)+v.vh1*(∑ i∈S,(2*k i-1-r i))+v.vh2*(∑ i∈S,(2*k i-2-r i))+
   v.BGe*(∑ i,ul8.charge p.d2 p.dg p.d1 (r i))+
   v.BF8*(∑ i,(2*k i-1-r i-(p.d1-p.dg)))+
   v.BHF*(∑ i,(2*k i-2-r i-(p.d2-p.dg)))+
   v.AuP*(∑ i,uja p.mode p.dg p.ds (k i) (r i)):=by
  dsimp only[u,v,rhs]
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,HTJ,L6 p shape]
 have eq:=congrArg (fun n:ℕ=>(n:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ))-(S.card:ℚ)*v.ua<=EqE p c g:=by
  rw[eq]
  change _<=EqE p c g
  unfold EqE
  have count:(A:ℚ)<=S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (Nat.cast_nonneg (α:=ℚ) v.ua)
  have h1:=mul_le_mul_of_nonneg_left h.Pji (Nat.cast_nonneg (α:=ℚ) v.vg)
  have h2:=mul_le_mul_of_nonneg_left h.O9M (Nat.cast_nonneg (α:=ℚ) v.vh1)
  have h3:=mul_le_mul_of_nonneg_left h.O9N (Nat.cast_nonneg (α:=ℚ) v.vh2)
  have h4:=mul_le_mul_of_nonneg_left h.O9J (Nat.cast_nonneg (α:=ℚ) v.BGe)
  have h5:=mul_le_mul_of_nonneg_left h.O1Y (Nat.cast_nonneg (α:=ℚ) v.BF8)
  have h6:=mul_le_mul_of_nonneg_left h.O1Z (Nat.cast_nonneg (α:=ℚ) v.BHF)
  have h7:=mul_le_mul_of_nonneg_left h.rf (Nat.cast_nonneg (α:=ℚ) v.AuP)
  dsimp only[v] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  linarith only[h0,h1,h2,h3,h4,h5,h6,h7]
 have sp:(0:ℚ)<p.scale:=by exact_mod_cast scale
 have nn:(0:ℚ)<N:=by decide
 have un:(∑ i,(CWn p.d p.Acv (k i):ℚ))/((N:ℚ)*576)<=
   (p.offset:ℚ)/(576*p.scale)+EqE p c g/((N:ℚ)*p.scale):=by
  have raw:(p.scale:ℚ)*(∑ i,(CWn p.d p.Acv (k i):ℚ))<=(N:ℚ)*p.offset+576*EqE p c g:=by
   linarith only[pq,lin]
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ sp).mpr (by linarith only[raw]:
   (∑ i,(CWn p.d p.Acv (k i):ℚ))*p.scale<=(N:ℚ)*p.offset+576*EqE p c g)
  exact clean.trans (by field_simp[sp.ne',nn.ne'];ring_nf;exact le_rfl)
 have h:=OkS p ok span c g low high gl gu
 unfold Cw2 at h
 linarith only[h,un]
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (A1d)
open up4 (Model)
open ukM (A mult Bc1)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def XC (p:Yf):ℕ:=
 udw wY p.W 8*(p.W/(wY-1))+N*Qc (24+(p.Acv-1)*p.d) 6*(197+8+2*(24+(p.Acv-1)*p.d))
def degree (p:Yf):ℕ:=(2*p.W+8*(p.CHi-2*(wY-1)))/wY
def height (p:Yf):ℕ:=2*p.T+8*197
structure Valid (p:Yf):Prop where
 span:p.lo<p.hi
 C8x:p.d<=24
 Acv:2<=p.Acv/\p.Acv<=24
 shape:Shape p.d2 p.dg p.d1 p.ds p.mode
 scale:0<p.scale
 positive:0<p.delta
 upper:p.hi*wY<=p.CHi
 space:p.CHi<=p.W
 GTc:p.W/(wY-1)+197<=p.T
 IfB:8+2*(24+(p.Acv-1)*p.d)+197<=p.T
 cost:(XC p:ℚ)<=p.delta*N*576*p.T
 load:p.W+p.d*(p.CHi-(wY-1))<(2*24+(2*p.Acv-3)*p.d)*A
 points:Fkc p=true
 Or7:Ifp p
theorem GBY (W s:ℕ):
  BK5 wY W s<=udw wY W s*(W/(wY-1)):=by
 unfold BK5
 rw[<-Jnw _ _ _ (by decide)]
 calc
  (∑ e:UK wY W s,ABY e.1)<=∑ _e:UK wY W s,W/(wY-1):=
  Finset.sum_le_sum fun e _=>u7P _ _ _ (by decide) e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u3u _ _ _ (by decide),Nat.cast_id]
theorem FlD (m s:ℕ):Sv m s<=Qc m s*(s+2*m):=by
 rw[<-ICG]
 calc
  (∑ e:AAY m s,A1d e.1)<=∑ _e:AAY m s,(s+2*m):=
  Finset.sum_le_sum fun e _=>ICF _ _ e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u3v,Nat.cast_id]
private theorem L7 (μ k:ℕ):Qc (μ-k) 6<=Qc μ 8:=
 (u04 6 (Nat.sub_le μ k)).trans (FW2 μ (by decide))
private theorem MO (d Acv k T H:ℕ) (hd:d<=24) (ht:H<=T) (hh:H<=197):
  AWo (mult 24 d Acv k) 8 1 T-AWo (mult 24 d Acv k-k) 6 1 (T-H)<=
   (CWn d Acv k:ℤ)*(T+1)+(Qc (24+(Acv-1)*d) 6:ℤ)*((197+8+2*(24+(Acv-1)*d):ℕ):ℤ):=by
 let μ:=mult 24 d Acv k
 let a:=Qc (μ-k) 6
 have EJk:μ<=24+(Acv-1)*d:=Bc1 24 d Acv k hd
 have A:a<=Qc (24+(Acv-1)*d) 6:=
  u04 6 ((Nat.sub_le μ k).trans EJk)
 have L:=FlD (μ-k) 6
 have LL:Sv (μ-k) 6+a*H<=Qc (24+(Acv-1)*d) 6*(197+8+2*(24+(Acv-1)*d)):=by
  have ACX:6+2*(μ-k)+H<=197+8+2*(24+(Acv-1)*d):=by omega
  have AM1:=Nat.mul_le_mul A ACX
  rw[Nat.mul_add] at AM1
  exact (Nat.add_le_add_right L _).trans AM1
 have e:(CWn d Acv k:ℤ)=(Qc μ 8:ℤ)-a:=by
  rw[LHh]
  exact Nat.cast_sub (L7 μ k)
 have LC:(Sv (μ-k) 6:ℤ)+a*H<=
   (Qc (24+(Acv-1)*d) 6:ℤ)*((197+8+2*(24+(Acv-1)*d):ℕ):ℤ):=by exact_mod_cast LL
 have nn:(0:ℤ)<=Sv μ 8:=Int.natCast_nonneg _
 change AWo μ 8 1 T-AWo (μ-k) 6 1 (T-H)<=_
 unfold AWo
 rw[e,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
theorem HZ3 {E:Type*} [Fintype E] (n:Fintype.card E=N) (p:Yf) (ok:Valid p)
  (WF H:ℕ) (ht:H<=p.T) (hh:H<=197) (k:E->ℕ)
  (AN3:p.delta+(∑ i,(CWn p.d p.Acv (k i):ℚ))/((N:ℚ)*576)<
   ((udw wY p.W 8:ℚ)-udw wY (p.W-WF) 6)/((N:ℚ)*576)):
  (∑ i,(AWo (mult 24 p.d p.Acv (k i)) 8 1 p.T -
   AWo (mult 24 p.d p.Acv (k i)-k i) 6 1 (p.T-H)))<
   ArJ wY p.W 8 1 p.T-ArJ wY (p.W-WF) 6 1 (p.T-H):=by
 have Gzr:(0:ℚ)<(N:ℚ)*576:=by norm_num[N]
 have RA:=mul_lt_mul_of_pos_right AN3 Gzr
 rw[add_mul,div_mul_cancel₀ _ Gzr.ne',div_mul_cancel₀ _ Gzr.ne'] at RA
 have strict:=mul_lt_mul_of_pos_right RA (by positivity:(0:ℚ)<p.T+1)
 have A2o:=mul_le_mul_of_nonneg_left
  (show (p.T:ℚ)<=p.T+1 by linarith) (mul_nonneg ok.positive.le Gzr.le)
 have lc:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset E))=>
  MO p.d p.Acv (k i) p.T H ok.C8x ht hh)
 simp only[Finset.sum_add_distrib,<-Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at lc
 have GYr:(∑ i,((AWo (mult 24 p.d p.Acv (k i)) 8 1 p.T -
   AWo (mult 24 p.d p.Acv (k i)-k i) 6 1 (p.T-H)):ℤ):ℚ)<=
   (∑ i,(CWn p.d p.Acv (k i):ℚ))*(p.T+1)+(N:ℚ)*(Qc (24+(p.Acv-1)*p.d) 6:ℚ)*((197+8+2*(24+(p.Acv-1)*p.d):ℕ):ℚ):=by
  have hq:=(Int.cast_le (R:=ℚ)).mpr lc
  push_cast at hq ⊢
  nlinarith only[hq]
 have gc:(BK5 wY p.W 8:ℚ)<=(udw wY p.W 8:ℚ)*(p.W/(wY-1):ℕ):=by
  exact_mod_cast GBY p.W 8
 have cof:(udw wY (p.W-WF) 6:ℚ)*(p.T-H+1)<=
   (udw wY (p.W-WF) 6:ℚ)*(p.T+1):=by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith
 have cm:(0:ℚ)<=BK5 wY (p.W-WF) 6:=by positivity
 have GYu:=ok.cost
 unfold XC at GYu
 push_cast at GYu
 have sc:((ArJ wY p.W 8 1 p.T-ArJ wY (p.W-WF) 6 1 (p.T-H):ℤ):ℚ)=
   (udw wY p.W 8:ℚ)*(p.T+1)-BK5 wY p.W 8-
   ((udw wY (p.W-WF) 6:ℚ)*((p.T:ℚ)-H+1)-BK5 wY (p.W-WF) 6):=by
  unfold ArJ
  push_cast [Nat.cast_sub ht]
  ring
 apply (Int.cast_lt (R:=ℚ)).mp
 rw[sc]
 push_cast at GYr ⊢
 nlinarith only[strict,A2o,GYu,GYr,gc,cof,cm]
theorem LIh {Kc Kl:I->K} (f:Model Kc Kl) (AAq:UT 1 f.F<=197)
  (p:Yf) (ok:Valid p) (r:I->ℕ) (S:Finset I) (g:ℚ)
  (lo:p.lo<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=p.hi) (gl:(p.dg:ℚ)<=g) (gu:g<=top p.d2 p.dg p.d1 ((f.WF:ℚ)/wY))
  (Axq:Profile p.d2 p.dg p.d1 p.ds p.mode f.k r S ((f.WF:ℚ)/wY) g):
  ∃ R:Nd (Polynomial K),R≠0/\R.natDegree<=degree p/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=height p)/\
   ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree<=wY→A<=Az.card ->
    (∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i) ->
    ABm (ZG f.F z) P=0->triEval (f.F.coeff 1) z P≠0->triEval R z P=0:=by
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have pos:(0:ℚ)<wY:=by decide
 have wf:f.WF<=p.CHi:=by
  exact_mod_cast ((div_le_iff₀ pos).mp hi).trans ok.upper
 have ww:=wf.trans ok.space
 have span:=BfU n p ok.Acv ok.shape ok.points ok.Or7 ok.span ok.scale f.k r S _ g lo hi gl gu Axq
 have hQ:=uwN.HCl p.W 2 24 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY<=f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:p.delta+(∑ i,(CWn p.d p.Acv (f.k i):ℚ))/((N:ℚ)*576)<
   ((udw wY p.W 8:ℚ)-udw wY (p.W-f.WF) 6)/((N:ℚ)*576):=by
  change _<=((udw wY p.W 8:ℚ)-udw wY (p.W-f.WF) 6)/((N:ℚ)*24*24) at hQ
  rw[show (N:ℚ)*24*24=(N:ℚ)*576 by ring] at hQ
  exact span.trans_le hQ
 have ht:UT 1 f.F<=p.T:=AAq.trans ((Nat.le_add_left _ _).trans ok.GTc)
 have cg:p.W/(wY-1)<=p.T-UT 1 f.F+1:=
  (Nat.le_sub_of_add_le ((Nat.add_le_add_left AAq _).trans ok.GTc)).trans (Nat.le_succ _)
 have cl:8+2*(24+(p.Acv-1)*p.d)<=p.T-UT 1 f.F+1:=
  (Nat.le_sub_of_add_le ((Nat.add_le_add_left AAq _).trans ok.IfB)).trans (Nat.le_succ _)
 exact ukM.IFD f 24 8 p.d p.Acv p.W p.T p.CHi ok.C8x (by decide)
  wf ok.space AAq ht cg cl (HZ3 n p ok f.WF _ ht AAq f.k hs) ok.load
def jE (p:Yf):Prop:=
 max (height p:ℚ) (urM.uhQ 1 (degree p) (height p))<=5000000000000000000/\
 degree p<=99950/\height p<2^192
namespace u6C
def fold (f:ℕ ->ℕ):ℕ ->ℕ
  | 0=>0
  | n+1=>fold f n+f n
theorem fold_eq (f:ℕ ->ℕ) (n:ℕ):fold f n=∑ i∈Finset.range n,f i:=by
  induction n with
  | zero=>simp [fold]
  | succ n ih=>rw [fold,ih,Finset.sum_range_succ]
def DaM (w W u:ℕ):ℕ:=
  if u<=W then
    let t:=W-u
    let b:=t/(2*w)
    (b+1)*(t/2+1)-w*b*(b+1)/2
  else 0
def DZW (w W s:ℕ):ℕ:=
  fold (fun k=>DaM w W (k*(w-1))+
    if k<s then DaM w W (k*(w-1)+w) else 0) (s+1)
theorem G2O (w W s:ℕ):DZW w W s=udw w W s:=by
  unfold DZW udw
  rw [fold_eq]
  apply Finset.sum_congr rfl
  intro k hk
  have h:k<=s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Finset.sum_range_succ,Finset.sum_range_one,Nat.add_zero k,if_pos h,
      zero_mul,add_zero,one_mul]
  rfl
def u2i (q B H:ℕ):ℕ:=
 ((2*B-1)*H+q*1048576*B)*428085+
  1048577*(q*B+H*(1+2097149*(2*B-1)+2*(B-2097151)))
theorem Jqu (q B H L:ℕ) (hB:0<B) (h:u2i q B H<=L*428085):
 urM.uhQ q B H<=(L:ℚ):=by
 have hh:(u2i q B H:ℚ)<=((L*428085:ℕ):ℚ):=by exact_mod_cast h
 have AGG:1<=2*B:=by omega
 unfold u2i at hh
 push_cast [Nat.cast_sub AGG] at hh
 change (2*(B:ℚ)-1)*(H:ℚ)+(((1048577:ℕ):ℚ)/((428085:ℕ):ℚ))*
     ((q:ℚ)*(B:ℚ)+(H:ℚ)*(1+(2*((1048575:ℕ):ℚ)-1)*(2*(B:ℚ)-1)+
       2*((B-2097151:ℕ):ℚ)))+(q:ℚ)*((1048576:ℕ):ℚ)*(B:ℚ)<=(L:ℚ)
 simp only [Nat.cast_ofNat]
 linarith only [hh]
end u6C
private def K6 (z:ℚ):ℚ:=
  let d:ℤ:=z.den
  (udo.HCA wY (8-2) z.num d:ℚ)/
    ((8*(wY:ℤ)*d*d:ℤ):ℚ)
private theorem LI (z:ℚ):
    K6 z=uqX wY z (8-2):=by
  have hd:0<(z.den:ℤ):=by exact_mod_cast z.den_pos
  unfold K6
  dsimp only
  rw [udo.M6I wY (8-2) (by decide) z.num _ hd]
  rw [Int.cast_natCast,Rat.num_div_den]
private def K2 (p:Yf) (c:ℚ):ℚ:=
  ((u6C.DZW wY p.W 8:ℚ)-K6 ((p.W:ℚ)-c*(wY:ℚ)))/
    ((N:ℚ)*(24:ℚ)*(24:ℚ))
private theorem LP (p:Yf) (c:ℚ):K2 p c=quotient p c:=by
  simp only [K2,LI,u6C.G2O,quotient,
    uwN.BF0,Nat.cast_ofNat]
private def K5 (p:Yf):ℕ:=
  u6C.DZW wY p.W 8*(p.W/(wY-1))+
  N*uun (24+(p.Acv-1)*p.d) 6*(197+8+2*(24+(p.Acv-1)*p.d))
private theorem L9 (p:Yf):K5 p=XC p:=by
  rw [K5,XC,u6C.G2O,u8M]
def M6P (p:Yf):Bool:=
  decide (p.lo<p.hi/\ p.d<=24/\ (2<=p.Acv/\ p.Acv<=24)/\
    ((0<p.dg/\ p.dg<=12/\ 2*(p.dg/2)=p.dg)/\ (0<p.ds/\ p.ds<=14)/\ p.mode≠3/\
      p.dg<=p.d2/\ p.dg<=p.d1)/\
    0<p.scale/\ 0<p.delta/\ p.hi*wY<=p.CHi/\ p.CHi<=p.W/\
    p.W/(wY-1)+197<=p.T/\ 8+2*(24+(p.Acv-1)*p.d)+197<=p.T/\
    (K5 p:ℚ)<=p.delta*N*576*p.T/\
    p.W+p.d*(p.CHi-(wY-1))<(2*24+(2*p.Acv-3)*p.d)*A/\
    (Cw2 p p.lo (p.dg:ℚ)<K2 p p.lo/\
     Cw2 p p.lo (top p.d2 p.dg p.d1 p.lo)<K2 p p.lo/\
     Cw2 p p.hi (p.dg:ℚ)<K2 p p.hi/\
     Cw2 p p.hi (top p.d2 p.dg p.d1 p.hi)<K2 p p.hi)/\
    0<degree p/\ height p<=5000000000000000000/\
    u6C.u2i 1 (degree p) (height p)<=5000000000000000000*428085/\
    degree p<=99950/\ height p<2^192)
theorem jV (p:Yf) (h:M6P p=true)
    (pts:Fkc p=true):Valid p/\ jE p:=by
  unfold M6P at h
  obtain ⟨l,d,k,s,sc,pos,up,sp,gc,lc,cost,load,corn,EMn,heightLe,X7,deg,ht⟩:=
    of_decide_eq_true h
  rw [L9] at cost
  simp only [LP] at corn
  refine ⟨⟨l,d,k,s,sc,pos,up,sp,gc,lc,cost,load,pts,corn⟩,?_,deg,ht⟩
  have v:=u6C.Jqu 1 (degree p) (height p) 5000000000000000000 EMn X7
  have q:=max_le (Nat.cast_le.mpr heightLe:(height p:ℚ)<=((5000000000000000000:ℕ):ℚ)) v
  simpa only [Nat.cast_ofNat] using q
def UO (d2 dg d1 ds mode:ℕ) (l u:ℚ):Prop:=
 ∀ c:ℚ,l<=c→c<=u ->∃ p:Yf,Valid p/\jE p/\
  p.d2=d2/\p.dg=dg/\p.d1=d1/\p.ds=ds/\p.mode=mode/\p.lo<=c/\c<=p.hi
theorem jR (p:Yf) (ok:Valid p) (X7:jE p):
  UO p.d2 p.dg p.d1 p.ds p.mode p.lo p.hi:=
 fun _ lo hi=>⟨p,ok,X7,rfl,rfl,rfl,rfl,rfl,lo,hi⟩
theorem join {d2 dg d1 ds mode:ℕ} {l p u:ℚ}
  (left:UO d2 dg d1 ds mode l p) (right:UO d2 dg d1 ds mode p u):
  UO d2 dg d1 ds mode l u:=by
 intro c low high
 rcases le_total c p with mid | mid
 .exact left c low mid
 .exact right c mid high
theorem SNr {d2 dg d1 ds mode:ℕ} {l u:ℚ} (cover:UO d2 dg d1 ds mode l u)
  {Kc Kl:I->K} (f:Model Kc Kl) (AAq:UT 1 f.F<=197)
  (r:I->ℕ) (AGy:Finset I) (g:ℚ)
  (lo:l<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=u)
  (gl:(dg:ℚ)<=g) (gu:g<=top d2 dg d1 ((f.WF:ℚ)/wY))
  (Axq:Profile d2 dg d1 ds mode f.k r AGy ((f.WF:ℚ)/wY) g)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg:∀ z∈S,(P z).natDegree<=wY) (many:∀ z∈S,A<=(Az z).card)
  (C6r:∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i)
  (onF:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (nonzero:∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (KG:∀ z∈S,ufs Kc Kl (Az z)):
  (S.card:ℚ)<=5000000000000000000:=by
 obtain ⟨p,ok,X7,rfl,rfl,rfl,rfl,rfl,low,high⟩:=cover _ lo hi
 obtain ⟨R,ne,rb,Kw,zero⟩:=LIh f AAq p ok r AGy g low high gl gu Axq
 apply le_trans _ X7.1
 exact urM.un4 Kc Kl 1 le_rfl R _ _ ne rb Kw S P Az deg
  (fun z hz=>zero z _ _ (deg z hz) (many z hz) (C6r z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=>by simpa only [pow_one] using C6r z hz i hi) KG
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
