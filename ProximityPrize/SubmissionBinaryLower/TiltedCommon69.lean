import ProximityPrize.SubmissionBinaryLower.KeyLookup68
import ProximityPrize.SubmissionBinaryLower.WeightedQuadraticK6410
import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import ProximityPrize.SubmissionBinaryLower.QuotRows67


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
 rankKerDFast (mult 24 d knee k) 8-rankKerDFast (mult 24 d knee k-k) 6
theorem rankFee_eq (d knee k:ℕ):
  rankFee d knee k=rankKerD (mult 24 d knee k) 8-rankKerD (mult 24 d knee k-k) 6:=by
 simp only[rankFee,rankKerDFast_eq]
def fit (hit:Bool) (a:ℕ):=if hit then a else 0
def Shape (d2 dg d1 ds mode:ℕ):Prop:=
 (0<dg∧dg≤12∧2*(dg/2)=dg) ∧ (0<ds∧ds≤14)∧mode≠3∧dg≤d2∧dg≤d1
def rfOrder (p:Plan) (k r:ℕ):ℕ:=
 if p.ds+3≤k then 2*p.dg*k+p.ds*r-p.ds*p.dg
 else t3Vrf0Ord p.mode p.dg p.ds k r
private theorem shape_bounds (p:Plan) (shape:Shape p.d2 p.dg p.d1 p.ds p.mode):
  (0<p.dg∧p.dg≤12∧2*(p.dg/2)=p.dg) ∧
  (0<p.ds∧p.ds≤14)∧p.mode≠3∧p.dg≤p.d2∧p.dg≤p.d1:=by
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
 p.scale*rankFee p.d p.knee k+576*fit hit p.dual.ua≤p.offset+576*rhs p k r hit
instance (p:Plan) (k r:ℕ) (hit:Bool):Decidable (point p k r hit):=
 inferInstanceAs (Decidable (_≤_))
def checkPoints (p:Plan):Bool:=(List.range 25).all fun k=>
 (List.range (2*k+1)).all fun r=> decide (point p k r false) && decide (point p k r true)
private theorem fee_constant (d knee k:ℕ) (hknee:2≤knee∧knee≤24)
  (h:24≤k):rankFee d knee k=rankKerD (24-d) 8:=by
 rw[rankFee_eq]
 unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le ((Nat.sub_le _ _).trans h)]
 simp[rankKerD]
theorem point_sound (p:Plan) (hknee:2≤p.knee∧p.knee≤24)
  (shape:Shape p.d2 p.dg p.d1 p.ds p.mode) (checked:checkPoints p=true)
  (k r:ℕ) (hr:r≤2*k) (hit:Bool):point p k r hit:=by
 obtain ⟨hdg,hds,_,_,_⟩:=shape_bounds p shape
 have bounded (a b:ℕ) (ha:a≤24) (hb:b≤2*a):point p a b hit:=by
  have h:=(List.all_eq_true.mp checked) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp ((List.all_eq_true.mp h) b (List.mem_range.mpr (by omega)))
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k≤24
 ·exact bounded k r hk hr
 ·let r₀:=min r 48
  have rle:r₀≤ r:=min_le_left _ _
  have hr₀:r₀≤48:=min_le_right _ _
  have a₁:2*24-1-r₀≤2*k-1-r:=by dsimp[r₀];omega
  have a₂:2*24-2-r₀≤2*k-2-r:=by dsimp[r₀];omega
  have a₃:B6407ParityT3.charge p.d2 p.dg p.d1 r₀ ≤
    B6407ParityT3.charge p.d2 p.dg p.d1 r:=by
   have h:=B6407ParityT3.charge_grows p.d2 p.dg p.d1 r₀ r (r-r₀)
    rle rfl (by dsimp[r₀];omega)
   omega
  have a₄:2*24-1-r₀-(p.d1-p.dg)≤2*k-1-r-(p.d1-p.dg):=by dsimp[r₀];omega
  have a₅:2*24-2-r₀-(p.d2-p.dg)≤2*k-2-r-(p.d2-p.dg):=by dsimp[r₀];omega
  have al:rfOrder p 24 r₀≤rfOrder p k r:=by
   simp only[rfOrder,if_pos (show p.ds+3≤24 by omega),
    if_pos (show p.ds+3≤k by omega)]
   exact Nat.sub_le_sub_right (Nat.add_le_add
    (Nat.mul_le_mul_left (2*p.dg) (by omega))
    (Nat.mul_le_mul_left p.ds rle)) _
  have fit_mono {a b:ℕ} (h:a≤ b):fit hit a≤ fit hit b:=by cases hit<;>simp[fit,h]
  have growth:rhs p 24 r₀ hit≤ rhs p k r hit:=by
   unfold rhs
   gcongr
   ·exact fit_mono rle
   ·exact fit_mono a₁
   ·exact fit_mono a₂
  have h:=bounded 24 r₀ le_rfl (by exact hr₀)
  unfold point at h ⊢
  rw[fee_constant p.d p.knee k hknee (by omega),←fee_constant p.d p.knee 24 hknee le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
/- The allBelow loop and rhsFast are from RKursatV 64.66. -/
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
/-- The two levels of the correction spend at most two units per slot. -/
private theorem slots68 (a b c d : ℕ) :
    c*b + a*d - 2*(a*c) ≤ resOrdWeighted2Fast a b c d := by
 unfold resOrdWeighted2Fast
 by_cases ha : (a == 0) = true
 · have : a = 0 := by simpa using ha
   simp [this]
 by_cases hc : (c == 0) = true
 · have : c = 0 := by simpa using hc
   rw [if_neg ha, if_pos hc]
   simp [this]
 · rw [if_neg ha, if_neg hc]
   dsimp only
   have cap (v w : ℕ) :
       2 * min (a*c) v + min (a*c - min (a*c) v) w ≤ 2*(a*c) := by
    have h₁ := min_le_left (a*c) v
    have h₂ := min_le_left (a*c - min (a*c) v) w
    omega
   exact Nat.sub_le_sub_left (cap _ _) _

/-- A lower bound suffices for the point test, also before the formula becomes exact. -/
private theorem rf_floor68 (p : Plan) (k r : ℕ) (he : 2*(p.dg/2) = p.dg)
    (hm : p.mode ≠ 3) (hk : 0 < k) :
    2*p.dg*k + p.ds*r - p.ds*p.dg ≤ rfOrder p k r := by
 have x : p.dg/2 * (4*k+4) = 2*p.dg*k + 2*p.dg := by
  calc
   _ = 2*(2*(p.dg/2))*k + 2*(2*(p.dg/2)) := by ring
   _ = _ := by rw [he]
 have y : 2*(p.ds*(p.dg/2)) = p.ds*p.dg := by
  rw [mul_left_comm, he]
 have bound := slots68 p.ds (4*k+4) (p.dg/2) r
 rw [x,y] at bound
 have v : 2*p.dg*k + p.ds*r - p.ds*p.dg ≤
     resOrdWeighted2Fast p.ds (4*k+4) (p.dg/2) r - 2*p.dg := by omega
 unfold rfOrder
 split
 · exact le_rfl
 · unfold t3Vrf0Ord
   rw [if_neg (by simpa using hk.ne'), if_neg (by simpa using hm)]
   split
   · exact v.trans (le_max_left _ _)
   · exact v

private noncomputable def both67 (p : Plan) (k : ℕ) (g : Bool → ℕ) : Bool :=
 decide (Nat.add (Nat.mul p.scale (rankFee p.d p.knee k)) (Nat.mul 576 (fit false p.dual.ua)) ≤
   Nat.add p.offset (Nat.mul 576 (g false))) &&
 decide (Nat.add (Nat.mul p.scale (rankFee p.d p.knee k)) (Nat.mul 576 (fit true p.dual.ua)) ≤
   Nat.add p.offset (Nat.mul 576 (g true)))
private theorem both_sound67 (p : Plan) (k : ℕ) (g : Bool → ℕ)
    (h : both67 p k g = true) (b : Bool) :
    p.scale*rankFee p.d p.knee k + 576*fit b p.dual.ua ≤ p.offset + 576*g b := by
 have h' := (Bool.and_eq_true _ _).mp h
 cases b
 · exact of_decide_eq_true h'.1
 · exact of_decide_eq_true h'.2

/-- Coefficients paid for by the four decreasing terms and the increasing
parity term. The slope condition lets us eliminate the column index. -/
structure Support68 where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def admissible68 (p : Plan) (hit : Bool) (u : Support68) : Bool :=
  decide (u.a ≤ fit hit p.dual.vh1 ∧ u.b ≤ fit hit p.dual.vh2 ∧
    u.c ≤ p.dual.vlch1 ∧ u.d ≤ p.dual.vlch2 ∧ u.e ≤ p.dual.vlcg ∧
    u.a + u.b + u.c + u.d ≤ fit hit p.dual.vg + u.e + p.dual.vrf0 * p.ds)

def bound68 (p : Plan) (u : Support68) (k : ℕ) : ℕ :=
  2*k*(u.a + u.b + u.c + u.d + p.dual.vrf0*p.dg) -
    (u.a + 2*u.b + u.c*(1+(p.d1-p.dg)) + u.d*(2+(p.d2-p.dg)) +
     u.e*p.dg + p.dual.vrf0*p.ds*p.dg)

private theorem hinge68 (n r d : ℕ) {m w : ℕ} (h : m ≤ w) :
    m*n ≤ w*(n-d-r) + m*d + m*r := by
  calc
    _ ≤ m*(n-d-r+d+r) := Nat.mul_le_mul_left _ (by omega)
    _ = m*(n-d-r) + m*d + m*r := by rw [Nat.mul_add, Nat.mul_add]
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _

private theorem support68 (p : Plan) (hit : Bool) (u : Support68) (k r : ℕ)
    (he : 2*(p.dg/2) = p.dg) (hm : p.mode ≠ 3)
    (ok : admissible68 p hit u = true) :
    bound68 p u k ≤ rhs p k r hit := by
  by_cases h0 : k = 0
  · subst k
    simp [bound68]
  unfold admissible68 at ok
  obtain ⟨ha,hb,hc,hd,he',bal⟩ := of_decide_eq_true ok
  have h₁ := hinge68 (2*k) r 1 ha
  have h₂ := hinge68 (2*k) r 2 hb
  have h₃ := hinge68 (2*k) r (1+(p.d1-p.dg)) hc
  have h₄ := hinge68 (2*k) r (2+(p.d2-p.dg)) hd
  rw [show 2*k-(1+(p.d1-p.dg))-r = 2*k-1-r-(p.d1-p.dg) by omega] at h₃
  rw [show 2*k-(2+(p.d2-p.dg))-r = 2*k-2-r-(p.d2-p.dg) by omega] at h₄
  have ch : r-p.dg ≤ B6407ParityT3.charge p.d2 p.dg p.d1 r := by
    unfold B6407ParityT3.charge
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hg : u.e*r ≤ p.dual.vlcg * B6407ParityT3.charge p.d2 p.dg p.d1 r + u.e*p.dg := by
    calc
      _ ≤ u.e*(r-p.dg+p.dg) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by
        rw [Nat.mul_add]
        exact Nat.add_le_add_right (Nat.mul_le_mul he' ch) _
  have hr := Nat.mul_le_mul_left p.dual.vrf0
    (Nat.sub_le_iff_le_add.mp (rf_floor68 p k r he hm (Nat.pos_of_ne_zero h0)))
  have hb' := Nat.mul_le_mul_right r bal
  have hall := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) (Nat.add_le_add h₃ h₄))
    (Nat.add_le_add (Nat.add_le_add hg hr) hb')
  have move (w z : ℕ) : w * fit hit z = fit hit w * z := by cases hit <;> simp [fit]
  let gap := u.e*r + p.dual.vrf0*p.ds*r + (u.a+u.b+u.c+u.d)*r
  unfold bound68
  apply Nat.sub_le_iff_le_add.mpr
  suffices h :
      2*k*(u.a+u.b+u.c+u.d+p.dual.vrf0*p.dg) + gap ≤
      rhs p k r hit + (u.a + 2*u.b + u.c*(1+(p.d1-p.dg)) + u.d*(2+(p.d2-p.dg)) +
       u.e*p.dg + p.dual.vrf0*p.ds*p.dg) + gap from Nat.le_of_add_le_add_right h
  unfold rhs
  rw [move,move,move]
  exact le_trans (le_of_eq (by dsimp only [gap]; ring) : _ ≤ _) (le_trans hall (le_of_eq (by dsimp only [gap]; ring)))

noncomputable def row68 (p : Plan) (x y : Support68) (k : ℕ) : Bool :=
  (decide (p.scale*rankFee p.d p.knee k ≤ p.offset + 576*bound68 p x k) &&
   decide (p.scale*rankFee p.d p.knee k + 576*p.dual.ua ≤ p.offset + 576*bound68 p y k)) ||
  allBelow (fun r => both67 p k (rhsFast p k r)) (2*k+1)

theorem fastPoints68 (p : Plan) (x y : Support68)
    (h : ((decide (2*(p.dg/2) = p.dg ∧ p.mode ≠ 3) && admissible68 p false x &&
       admissible68 p true y) && allBelow (row68 p x y) 25) = true) :
    checkPoints p = true := by
  obtain ⟨h, rows⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h, hy⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h, hx⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨he, hm⟩ := of_decide_eq_true h
  rw [allBelow_eq] at rows
  unfold checkPoints
  apply List.all_eq_true.mpr
  intro k hk
  have row := List.all_eq_true.mp rows k hk
  unfold row68 at row
  apply List.all_eq_true.mpr
  intro r hr
  apply (Bool.and_eq_true _ _).mpr
  rcases (Bool.or_eq_true _ _).mp row with line | exactRow
  · obtain ⟨h₁, h₂⟩ := (Bool.and_eq_true _ _).mp line
    have a := (of_decide_eq_true h₁).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 576 (support68 p false x k r he hm hx)) p.offset)
    have b := (of_decide_eq_true h₂).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 576 (support68 p true y k r he hm hy)) p.offset)
    constructor
    · apply decide_eq_true
      simpa only [point, fit, Bool.false_eq_true, if_false, Nat.mul_zero, Nat.add_zero] using a
    · exact decide_eq_true b
  · rw [allBelow_eq] at exactRow
    have h := List.all_eq_true.mp exactRow r hr
    exact ⟨decide_eq_true (both_sound67 _ _ _ h false), decide_eq_true (both_sound67 _ _ _ h true)⟩

def rawLinear (p:Plan) (c g:ℚ):ℚ:=
 -(p.dual.ua:ℚ)*A+
 p.dual.vg*(g*wY)+p.dual.vh1*((c-1-g)*wY+1)+p.dual.vh2*((c-2-g)*wY+2)+
 p.dual.vlcg*((g-p.dg)*wY)+
 p.dual.vlch1*((c-1-g-((p.d1-p.dg:ℕ):ℚ))*wY+1)+
 p.dual.vlch2*((c-2-g-((p.d2-p.dg:ℕ):ℚ))*wY+2)+
 p.dual.vrf0*(((p.dg*(c-p.ds)+p.ds*g))*wY)
def objective (p:Plan) (c g:ℚ):ℚ:=
 p.delta+(p.offset:ℚ)/(576*p.scale)+rawLinear p c g/((N:ℚ)*p.scale)
def top (d2 dg d1:ℕ) (c:ℚ):ℚ:=
 max (dg:ℚ) (c-((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ))
def quotient (p:Plan) (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ p.W 2 24 8 c
def Corners (p:Plan):Prop:=
 objective p p.lo (p.dg:ℚ)< quotient p p.lo∧objective p p.lo (top p.d2 p.dg p.d1 p.lo)< quotient p p.lo ∧
 objective p p.hi (p.dg:ℚ)< quotient p p.hi∧objective p p.hi (top p.d2 p.dg p.d1 p.hi)< quotient p p.hi
private theorem affine (p:Plan) (x y a b t:ℚ):
  objective p ((1-t)*x+t*y) ((1-t)*a+t*b)=(1-t)*objective p x a+t*objective p y b:=by
 unfold objective rawLinear
 ring
theorem between {a b c d t:ℚ} (h₀:0≤ t) (h₁:t≤1) (hl:a< c) (hr:b< d):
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
  B6402ProfileSecant.vquotLbQ_ge_secant p.W 2 24 8 (by decide) low high span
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
theorem sum_fit_eq {I:Type*} [Fintype I] [DecidableEq I] (S:Finset I) (f:I→ℕ):
  (∑ i,fit (decide (i∈S)) (f i))=∑ i∈S,f i:=by
 rw[show S=Finset.univ.filter (·∈S) by ext i;simp,Finset.sum_filter]
 simp[fit]
theorem spatial {I:Type*} [Fintype I] [DecidableEq I] (n:Fintype.card I=N)
  (p:Plan) (hknee:2≤p.knee∧p.knee≤24)
  (shape:Shape p.d2 p.dg p.d1 p.ds p.mode) (points:checkPoints p=true) (ok:Corners p)
  (span:p.lo< p.hi) (scale:0< p.scale)
  (k r:I→ℕ) (S:Finset I) (c g:ℚ) (low:p.lo≤ c) (high:c≤ p.hi)
  (gl:(p.dg:ℚ)≤ g) (gu:g≤ top p.d2 p.dg p.d1 c) (h:Profile p.d2 p.dg p.d1 p.ds p.mode k r S c g):
  p.delta+(∑ i,(rankFee p.d p.knee (k i):ℚ))/((N:ℚ)*576)< quotient p c:=by
 classical
 let v:=p.dual
 let u (i:I):=rhs p (k i) (r i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:I) _=>
  point_sound p hknee shape points (k i) (r i) (h.rcap i) (decide (i∈S)))
 change (∑ i,(p.scale*rankFee p.d p.knee (k i)+576*fit (decide (i∈S)) v.ua))≤
  (∑ i,(p.offset+576*u i)) at pt
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(p.scale:ℚ)*(∑ i,(rankFee p.d p.knee (k i):ℚ))+576*(S.card:ℚ)*v.ua≤
   (N:ℚ)*p.offset+576*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show p.scale*(∑ i,rankFee p.d p.knee (k i))+576*S.card*v.ua≤ N*p.offset+576*(∑ i,u i) by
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
 have un:(∑ i,(rankFee p.d p.knee (k i):ℚ))/((N:ℚ)*576) ≤
   (p.offset:ℚ)/(576*p.scale)+rawLinear p c g/((N:ℚ)*p.scale):=by
  have raw:(p.scale:ℚ)*(∑ i,(rankFee p.d p.knee (k i):ℚ))≤(N:ℚ)*p.offset+576*rawLinear p c g:=by
   linarith only[pq,lin]
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ sp).mpr (by linarith only[raw]:
   (∑ i,(rankFee p.d p.knee (k i):ℚ))*p.scale≤(N:ℚ)*p.offset+576*rawLinear p c g)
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
 varsKerDExact wY p.W 8*(p.W/(wY-1))+N*rankKerD (24+(p.knee-1)*p.d) 6*(197+8+2*(24+(p.knee-1)*p.d))
def degree (p:Plan):ℕ:=(2*p.W+8*(p.WFhi-2*(wY-1)))/wY
def height (p:Plan):ℕ:=2*p.T+8*197
structure Valid (p:Plan):Prop where
 span:p.lo< p.hi
 dcap:p.d≤24
 knee:2≤p.knee∧p.knee≤24
 shape:Shape p.d2 p.dg p.d1 p.ds p.mode
 scale:0< p.scale
 positive:0< p.delta
 upper:p.hi*wY≤ p.WFhi
 space:p.WFhi≤ p.W
 globalCap:p.W/(wY-1)+197≤ p.T
 localCap:8+2*(24+(p.knee-1)*p.d)+197≤ p.T
 cost:(loss p:ℚ)≤ p.delta*N*576*p.T
 load:p.W+p.d*(p.WFhi-(wY-1))<(2*24+(2*p.knee-3)*p.d)*A
 points:checkPoints p=true
 corners:Corners p
theorem global_cost (W s:ℕ):
  gMoment wY W s≤ varsKerDExact wY W s*(W/(wY-1)):=by
 unfold gMoment
 rw[←global_moment _ _ _ (by decide)]
 calc
  (∑ e:KerDIdx wY W s,grade e.1) ≤ ∑ _e:KerDIdx wY W s,W/(wY-1):=
  Finset.sum_le_sum fun e _=> global_grade_le _ _ _ (by decide) e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_kerDIdx _ _ _ (by decide),Nat.cast_id]
theorem local_cost (m s:ℕ):localMoment m s≤ rankKerD m s*(s+2*m):=by
 rw[←local_moment]
 calc
  (∑ e:LocalBasisIdx m s,localWeight e.1) ≤ ∑ _e:LocalBasisIdx m s,(s+2*m):=
  Finset.sum_le_sum fun e _=> local_grade_le _ _ e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_localBasisIdx,Nat.cast_id]
private theorem rank_aux (μ k:ℕ):rankKerD (μ-k) 6≤ rankKerD μ 8:=
 (rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))
private theorem fee (d knee k T H:ℕ) (hd:d≤24) (ht:H≤ T) (hh:H≤197):
  localSize (mult 24 d knee k) 8 1 T-localSize (mult 24 d knee k-k) 6 1 (T-H) ≤
   (rankFee d knee k:ℤ)*(T+1)+(rankKerD (24+(knee-1)*d) 6:ℤ)*((197+8+2*(24+(knee-1)*d):ℕ):ℤ):=by
 let μ:=mult 24 d knee k
 let a:=rankKerD (μ-k) 6
 have μmax:μ≤24+(knee-1)*d:=mult_le 24 d knee k hd
 have A:a≤ rankKerD (24+(knee-1)*d) 6:=
  rankKerD_mono_left 6 ((Nat.sub_le μ k).trans μmax)
 have L:=local_cost (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H≤ rankKerD (24+(knee-1)*d) 6*(197+8+2*(24+(knee-1)*d)):=by
  have h₁:6+2*(μ-k)+H≤197+8+2*(24+(knee-1)*d):=by omega
  have h₂:=Nat.mul_le_mul A h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have e:(rankFee d knee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[rankFee_eq]
  exact Nat.cast_sub (rank_aux μ k)
 have LC:(localMoment (μ-k) 6:ℤ)+a*H≤
   (rankKerD (24+(knee-1)*d) 6:ℤ)*((197+8+2*(24+(knee-1)*d):ℕ):ℤ):=by exact_mod_cast LL
 have nn:(0:ℤ)≤ localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
 unfold localSize
 rw[e,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
theorem graded {E:Type*} [Fintype E] (n:Fintype.card E=N) (p:Plan) (ok:Valid p)
  (WF H:ℕ) (ht:H≤ p.T) (hh:H≤197) (k:E→ℕ)
  (surplus:p.delta+(∑ i,(rankFee p.d p.knee (k i):ℚ))/((N:ℚ)*576) <
   ((varsKerDExact wY p.W 8:ℚ)-varsKerDExact wY (p.W-WF) 6)/((N:ℚ)*576)):
  (∑ i,(localSize (mult 24 p.d p.knee (k i)) 8 1 p.T -
   localSize (mult 24 p.d p.knee (k i)-k i) 6 1 (p.T-H))) <
   sourceSize wY p.W 8 1 p.T-sourceSize wY (p.W-WF) 6 1 (p.T-H):=by
 have npos:(0:ℚ)<(N:ℚ)*576:=by norm_num[N]
 have paid:=mul_lt_mul_of_pos_right surplus npos
 rw[add_mul,div_mul_cancel₀ _ npos.ne',div_mul_cancel₀ _ npos.ne'] at paid
 have strict:=mul_lt_mul_of_pos_right paid (by positivity:(0:ℚ)< p.T+1)
 have slack:=mul_le_mul_of_nonneg_left
  (show (p.T:ℚ)≤ p.T+1 by linarith) (mul_nonneg ok.positive.le npos.le)
 have lc:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset E))=>
  fee p.d p.knee (k i) p.T H ok.dcap ht hh)
 simp only[Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at lc
 have localQ:(∑ i,((localSize (mult 24 p.d p.knee (k i)) 8 1 p.T -
   localSize (mult 24 p.d p.knee (k i)-k i) 6 1 (p.T-H)):ℤ):ℚ) ≤
   (∑ i,(rankFee p.d p.knee (k i):ℚ))*(p.T+1)+(N:ℚ)*(rankKerD (24+(p.knee-1)*p.d) 6:ℚ)*((197+8+2*(24+(p.knee-1)*p.d):ℕ):ℚ):=by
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
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact p.W 2 24 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤ f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:p.delta+(∑ i,(rankFee p.d p.knee (f.k i):ℚ))/((N:ℚ)*576) <
   ((varsKerDExact wY p.W 8:ℚ)-varsKerDExact wY (p.W-f.WF) 6)/((N:ℚ)*576):=by
  change _≤((varsKerDExact wY p.W 8:ℚ)-varsKerDExact wY (p.W-f.WF) 6)/((N:ℚ)*24*24) at hQ
  rw[show (N:ℚ)*24*24=(N:ℚ)*576 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤ p.T:=seed.trans ((Nat.le_add_left _ _).trans ok.globalCap)
 have cg:p.W/(wY-1)≤ p.T-mixed 1 f.F+1:=
  (Nat.le_sub_of_add_le ((Nat.add_le_add_left seed _).trans ok.globalCap)).trans (Nat.le_succ _)
 have cl:8+2*(24+(p.knee-1)*p.d)≤ p.T-mixed 1 f.F+1:=
  (Nat.le_sub_of_add_le ((Nat.add_le_add_left seed _).trans ok.localCap)).trans (Nat.le_succ _)
 exact B6410WeightedQuadratic.resultant_bound f 24 8 p.d p.knee p.W p.T p.WFhi ok.dcap (by decide)
  wf ok.space seed ht cg cl (graded n p ok f.WF _ ht seed f.k hs) ok.load
def Priced (p:Plan):Prop:=
 max (height p:ℚ) (B6410ArkLib.arklibBoundPowQ 1 (degree p) (height p))≤5000000000000000000 ∧
 degree p≤99950∧height p<2^192
namespace TiltedArithmetic69
def fold (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fold f n + f n

theorem fold_eq (f : ℕ → ℕ) (n : ℕ) : fold f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [fold]
  | succ n ih => rw [fold, ih, Finset.sum_range_succ]

def exactAt (w W u : ℕ) : ℕ :=
  if u ≤ W then
    let t := W-u
    let b := t/(2*w)
    (b+1)*(t/2+1)-w*b*(b+1)/2
  else 0

def exactCount (w W s : ℕ) : ℕ :=
  fold (fun k => exactAt w W (k*(w-1)) +
    if k < s then exactAt w W (k*(w-1)+w) else 0) (s+1)

theorem exactCount_eq (w W s : ℕ) : exactCount w W s = varsKerDExact w W s := by
  unfold exactCount varsKerDExact
  rw [fold_eq]
  apply Finset.sum_congr rfl
  intro k hk
  have h : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.add_zero k, if_pos h,
      zero_mul, add_zero, one_mul]
  rfl

def priceNum67 (q B H : ℕ) : ℕ :=
 ((2*B-1)*H+q*1048576*B)*428645+
  1048577*(q*B+H*(1+2097149*(2*B-1)+2*(B-2097151)))
theorem priceNum67_bound (q B H L : ℕ) (hB : 0 < B) (h : priceNum67 q B H ≤ L*428645) :
 B6410ArkLib.arklibBoundPowQ q B H ≤ (L : ℚ) := by
 have hh : (priceNum67 q B H:ℚ) ≤ ((L*428645 : ℕ) : ℚ) := by exact_mod_cast h
 have hpos : 1 ≤ 2*B := by omega
 unfold priceNum67 at hh
 push_cast [Nat.cast_sub hpos] at hh
 change (2*(B:ℚ)-1)*(H:ℚ) + (((1048577:ℕ):ℚ)/((428645:ℕ):ℚ)) *
     ((q:ℚ)*(B:ℚ)+(H:ℚ)*(1+(2*((1048575:ℕ):ℚ)-1)*(2*(B:ℚ)-1)+
       2*((B-2097151:ℕ):ℚ))) + (q:ℚ)*((1048576:ℕ):ℚ)*(B:ℚ) ≤ (L:ℚ)
 simp only [Nat.cast_ofNat]
 linarith only [hh]
end TiltedArithmetic69
private def upper68 (z : ℚ) : ℚ :=
  let d : ℤ := z.den
  (B6407IntFarkas.varsKerDUpperNum wY (8-2) z.num d : ℚ) /
    ((8*(wY:ℤ)*d*d:ℤ):ℚ)

private theorem upper68_eq (z : ℚ) :
    upper68 z = varsKerDUpperQ wY z (8-2) := by
  have hd : 0 < (z.den:ℤ) := by exact_mod_cast z.den_pos
  unfold upper68
  dsimp only
  rw [B6407IntFarkas.varsKerDUpperNum_eq wY (8-2) (by decide) z.num _ hd]
  rw [Int.cast_natCast, Rat.num_div_den]

private def quot68 (p : Plan) (c : ℚ) : ℚ :=
  ((TiltedArithmetic69.exactCount wY p.W 8:ℚ)-upper68 ((p.W:ℚ)-c*(wY:ℚ))) /
    ((N:ℚ)*(24:ℚ)*(24:ℚ))

private theorem quot68_eq (p : Plan) (c : ℚ) : quot68 p c = quotient p c := by
  simp only [quot68, upper68_eq, TiltedArithmetic69.exactCount_eq, quotient,
    B6402ProfileSecant.vquotLbQ, Nat.cast_ofNat]

private def loss68 (p : Plan) : ℕ :=
  TiltedArithmetic69.exactCount wY p.W 8*(p.W/(wY-1)) +
  N*rankKerDFast (24+(p.knee-1)*p.d) 6*(197+8+2*(24+(p.knee-1)*p.d))

private theorem loss68_eq (p : Plan) : loss68 p = loss p := by
  rw [loss68, loss, TiltedArithmetic69.exactCount_eq, rankKerDFast_eq]

def tested68 (p : Plan) : Bool :=
  decide (p.lo < p.hi ∧ p.d ≤ 24 ∧ (2 ≤ p.knee ∧ p.knee ≤ 24) ∧
    ((0<p.dg ∧ p.dg≤12 ∧ 2*(p.dg/2)=p.dg) ∧ (0<p.ds ∧ p.ds≤14) ∧ p.mode≠3 ∧
      p.dg≤p.d2 ∧ p.dg≤p.d1) ∧
    0 < p.scale ∧ 0 < p.delta ∧ p.hi*wY ≤ p.WFhi ∧ p.WFhi ≤ p.W ∧
    p.W/(wY-1)+197 ≤ p.T ∧ 8+2*(24+(p.knee-1)*p.d)+197 ≤ p.T ∧
    (loss68 p:ℚ) ≤ p.delta*N*576*p.T ∧
    p.W+p.d*(p.WFhi-(wY-1)) < (2*24+(2*p.knee-3)*p.d)*A ∧
    (objective p p.lo (p.dg:ℚ) < quot68 p p.lo ∧
     objective p p.lo (top p.d2 p.dg p.d1 p.lo) < quot68 p p.lo ∧
     objective p p.hi (p.dg:ℚ) < quot68 p p.hi ∧
     objective p p.hi (top p.d2 p.dg p.d1 p.hi) < quot68 p p.hi) ∧
    0 < degree p ∧ height p ≤ 5000000000000000000 ∧
    TiltedArithmetic69.priceNum67 1 (degree p) (height p) ≤ 5000000000000000000*428645 ∧
    degree p ≤ 99950 ∧ height p < 2^192)

theorem tested68_sound (p : Plan) (h : tested68 p = true)
    (pts : checkPoints p = true) : Valid p ∧ Priced p := by
  unfold tested68 at h
  obtain ⟨l,d,k,s,sc,pos,up,sp,gc,lc,cost,load,corn,dpos,heightLe,price,deg,ht⟩ :=
    of_decide_eq_true h
  rw [loss68_eq] at cost
  simp only [quot68_eq] at corn
  refine ⟨⟨l,d,k,s,sc,pos,up,sp,gc,lc,cost,load,pts,corn⟩,?_,deg,ht⟩
  have v := TiltedArithmetic69.priceNum67_bound 1 (degree p) (height p) 5000000000000000000 dpos price
  have q := max_le (Nat.cast_le.mpr heightLe : (height p:ℚ) ≤ ((5000000000000000000:ℕ):ℚ)) v
  simpa only [Nat.cast_ofNat] using q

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
/- Each interval is covered by a chain of plans. The endpoint checks and the
   pointwise bounds are certified independently of how the weights were found. -/
