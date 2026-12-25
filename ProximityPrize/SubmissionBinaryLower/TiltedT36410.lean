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
/- A discrete minimum either occurs at an endpoint or where the
   two neighbours do not average to the centre.  Among all minimizers
   take the leftmost one so flat intervals need no special treatment. -/
private theorem reach67 (f : ℕ → ℕ) (N L : ℕ)
    (first : L ≤ f 0) (last : L ≤ f N)
    (mid : ∀ j, 0 < j → j < N → L ≤ f j ∨
       f (j-1) + f (j+1) = f j + f j) :
    ∀ r, r ≤ N → L ≤ f r := by
 classical
 let v : ℕ → Prop := fun u => ∃ i, i ≤ N ∧ f i = u
 have hv : ∃ u, v u := ⟨f 0, 0, Nat.zero_le _, rfl⟩
 let m := Nat.find hv
 have low (i : ℕ) (hi : i ≤ N) : m ≤ f i :=
   Nat.find_min' hv ⟨i, hi, rfl⟩
 have w : ∃ i, i ≤ N ∧ f i = m := Nat.find_spec hv
 let j := Nat.find w
 have hj : j ≤ N ∧ f j = m := Nat.find_spec w
 intro r hr
 apply le_trans _ (low r hr)
 rw [← hj.2]
 by_cases jz : j = 0
 · rwa [jz]
 by_cases jn : j = N
 · rwa [jn]
 have h0 : 0 < j := by omega
 have hN : j < N := by omega
 rcases mid j h0 hN with win | he
 · exact win
 have hi := low (j+1) (by omega)
 have lo := low (j-1) (by omega)
 have eq : f (j-1) = m := by omega
 have hj' : j ≤ j - 1 := Nat.find_min' w ⟨by omega, eq⟩
 omega

private def centered67 (r : ℕ) (f : ℕ → ℕ) :=
 f (r-1) + f (r+1) = f r + f r
private theorem cAdd67 {r f g} (hf : centered67 r f) (hg : centered67 r g) :
    centered67 r (fun x => f x + g x) := by
 simp only [centered67] at *
 omega
private theorem cMul67 (c : ℕ) {r f} (h : centered67 r f) :
    centered67 r (fun x => Nat.mul c (f x)) := by
 change c * f (r-1) + c * f (r+1) = c * f r + c * f r
 rw [← Nat.mul_add, ← Nat.mul_add, show f (r-1) + f (r+1) = _ from h]

/-- Drop the possible extra parity charge and use the lower bound on the order. -/
private noncomputable def floorRhs67 (p : Plan) (k r : ℕ) (hit : Bool) : ℕ :=
 Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
  (Nat.mul p.dual.vg (fit hit r)) (Nat.mul p.dual.vh1 (fit hit (2*k-1-r))))
  (Nat.mul p.dual.vh2 (fit hit (2*k-2-r))))
  (Nat.mul p.dual.vlcg (r-p.dg)))
  (Nat.mul p.dual.vlch1 (2*k-1-r-(p.d1-p.dg))))
  (Nat.mul p.dual.vlch2 (2*k-2-r-(p.d2-p.dg))))
  (Nat.mul p.dual.vrf0 (2*p.dg*k+p.ds*r-p.ds*p.dg))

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

private theorem floor_le67 (p : Plan) (k r : ℕ) (hit : Bool)
    (he : 2*(p.dg/2) = p.dg) (hm : p.mode ≠ 3) (hk : 0 < k) :
    floorRhs67 p k r hit ≤ rhs p k r hit := by
 have ch : r-p.dg ≤ B6407ParityT3.charge p.d2 p.dg p.d1 r := by
  unfold B6407ParityT3.charge
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl
 unfold floorRhs67 rhs
 apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (rf_floor68 p k r he hm hk))
 exact Nat.add_le_add_right (Nat.add_le_add_right
     (Nat.add_le_add_left (Nat.mul_le_mul_left _ ch) _) _) _

private theorem inside67 (p : Plan) (k r : ℕ) (hit : Bool)
    (hk : p.ds ≤ 2*k) (hr : 0 < r)
    (e₁ : r ≠ 2*k-1) (e₂ : r ≠ 2*k-2) (eg : r ≠ p.dg)
    (t₁ : r ≠ 2*k-1-(p.d1-p.dg)) (t₂ : r ≠ 2*k-2-(p.d2-p.dg)) :
    centered67 r (fun z => p.offset + 1600 * floorRhs67 p k z hit) := by
 unfold floorRhs67
 apply cAdd67
 · unfold centered67; rfl
 apply cMul67
 apply cAdd67
 · apply cAdd67
   · apply cAdd67
     · apply cAdd67
       · apply cAdd67
         · apply cAdd67
           · apply cMul67; cases hit <;> simp [centered67, fit] <;> omega
           · apply cMul67; cases hit <;> simp [centered67, fit] <;> omega
         · apply cMul67; cases hit <;> simp [centered67, fit] <;> omega
       · apply cMul67; simp only [centered67]; omega
     · apply cMul67; simp only [centered67]; omega
   · apply cMul67; simp only [centered67]; omega
 · apply cMul67
   simp only [centered67]
   have h : p.ds*p.dg ≤ 2*p.dg*k := by
    calc
     _ ≤ (2*k)*p.dg := Nat.mul_le_mul_right _ hk
     _ = _ := by ring
   have e : p.ds ≤ p.ds * r := by simpa using Nat.mul_le_mul_left p.ds (show 1 ≤ r by omega)
   rw [Nat.mul_sub, Nat.mul_add, Nat.mul_one]
   omega

private noncomputable def both67 (p : Plan) (k : ℕ) (g : Bool → ℕ) : Bool :=
 decide (Nat.add (Nat.mul p.scale (rankFee p.d p.knee k)) (Nat.mul 1600 (fit false p.dual.ua)) ≤
   Nat.add p.offset (Nat.mul 1600 (g false))) &&
 decide (Nat.add (Nat.mul p.scale (rankFee p.d p.knee k)) (Nat.mul 1600 (fit true p.dual.ua)) ≤
   Nat.add p.offset (Nat.mul 1600 (g true)))
private theorem both_sound67 (p : Plan) (k : ℕ) (g : Bool → ℕ)
    (h : both67 p k g = true) (b : Bool) :
    p.scale*rankFee p.d p.knee k + 1600*fit b p.dual.ua ≤ p.offset + 1600*g b := by
 have h' := (Bool.and_eq_true _ _).mp h
 cases b
 · exact of_decide_eq_true h'.1
 · exact of_decide_eq_true h'.2

private noncomputable def row67 (p : Plan) (k : ℕ) : Bool :=
 if p.ds ≤ 2*k ∧ 2*(p.dg/2) = p.dg ∧ p.mode ≠ 3 ∧ 0 < k then
  let c := fun r => both67 p k (floorRhs67 p k r)
  c 0 && c (2*k) && c (2*k-1) && c (2*k-2) && c p.dg &&
   c (2*k-1-(p.d1-p.dg)) && c (2*k-2-(p.d2-p.dg))
 else
  allBelow (fun r => both67 p k (rhsFast p k r)) (2*k+1)
private theorem row_sound67 (p : Plan) (k r : ℕ) (h : row67 p k = true)
    (hr : r ≤ 2*k) (b : Bool) : point p k r b := by
 unfold row67 at h
 split_ifs at h with hk
 · obtain ⟨hk,he,hm,hk0⟩ := hk
   simp only [Bool.and_eq_true] at h
   obtain ⟨⟨⟨⟨⟨⟨a,z⟩,a₁⟩,a₂⟩,a₃⟩,a₄⟩,a₅⟩ := h
   unfold point
   refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (floor_le67 p k r b he hm hk0)) _)
   refine reach67 (fun t => p.offset + 1600 * floorRhs67 p k t b) (2*k) _
     (both_sound67 _ _ _ a b) (both_sound67 _ _ _ z b) ?_ r hr
   intro j j0 jn
   by_cases e₁ : j = 2*k-1
   · subst j; exact Or.inl (both_sound67 _ _ _ a₁ b)
   by_cases e₂ : j = 2*k-2
   · subst j; exact Or.inl (both_sound67 _ _ _ a₂ b)
   by_cases eg : j = p.dg
   · subst j; exact Or.inl (both_sound67 _ _ _ a₃ b)
   by_cases t₁ : j = 2*k-1-(p.d1-p.dg)
   · subst j; exact Or.inl (both_sound67 _ _ _ a₄ b)
   by_cases t₂ : j = 2*k-2-(p.d2-p.dg)
   · subst j; exact Or.inl (both_sound67 _ _ _ a₅ b)
   exact Or.inr (inside67 p k j b hk j0 e₁ e₂ eg t₁ t₂)
 · rw [allBelow_eq] at h
   exact both_sound67 _ _ _ (List.all_eq_true.mp h r (List.mem_range.mpr (by omega))) b

private theorem fastPoints67 (p : Plan) (h : allBelow (row67 p) 41 = true) :
    checkPoints p = true := by
 rw [allBelow_eq] at h
 unfold checkPoints
 apply List.all_eq_true.mpr
 intro k hk
 apply List.all_eq_true.mpr
 intro r hr
 have le : r ≤ 2*k := Nat.le_of_lt_succ (List.mem_range.mp hr)
 apply (Bool.and_eq_true _ _).mpr
 exact ⟨decide_eq_true (row_sound67 p k r (List.all_eq_true.mp h k hk) le false),
    decide_eq_true (row_sound67 p k r (List.all_eq_true.mp h k hk) le true)⟩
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
def slice0_0can:Plan:=⟨(8388598/1048575),(136105007/16777200),2,5,6,6,7,8,0,123965261,8506563,856916489,10000000000,45098571428800,(625711395931/143766730299146240),⟨908482143,153125000,295982143,0,771093750,1791940529,0,17857143⟩⟩
theorem slice0_0can_valid:Valid slice0_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_0can_cover:Covers 6 6 7 8 0 (8388598/1048575) (136105007/16777200):=
  cover_leaf slice0_0can slice0_0can_valid (by unfold Priced;decide +kernel)
def slice0_1can:Plan:=⟨(136105007/16777200),(274097453/33554400),2,9,6,6,7,8,0,147486655,8565546,739886815,100000000000,616128571424000,(4731842973067/620662045540352000),⟨2142857143,0,2142857143,0,4432787698,4432787698,0,267857143⟩⟩
theorem slice0_1can_valid:Valid slice0_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_1can_cover:Covers 6 6 7 8 0 (136105007/16777200) (274097453/33554400):=
  cover_leaf slice0_1can slice0_1can_valid (by unfold Priced;decide +kernel)
def slice0_2can:Plan:=⟨(274097453/33554400),(22998741/2796200),2,9,6,6,7,8,0,147368691,8624528,739886815,100000000000,616128571424000,(4729433853277/620662045540352000),⟨2142857143,0,2142857143,0,4432787698,4432787698,0,267857143⟩⟩
theorem slice0_2can_valid:Valid slice0_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_2can_cover:Covers 6 6 7 8 0 (274097453/33554400) (22998741/2796200):=
  cover_leaf slice0_2can slice0_2can_valid (by unfold Priced;decide +kernel)
def slice0_3can:Plan:=⟨(22998741/2796200),(25261121/3050400),2,9,6,6,7,8,0,147250725,8683511,737648124,10000000000,61612857254400,(2363512346321/309392047708569600),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem slice0_3can_valid:Valid slice0_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_3can_cover:Covers 6 6 7 8 0 (22998741/2796200) (25261121/3050400):=
  cover_leaf slice0_3can slice0_3can_valid (by unfold Priced;decide +kernel)
def slice0_4can:Plan:=⟨(25261121/3050400),(27975977/3355440),2,9,6,6,7,8,0,147132761,8742493,737648124,10000000000,61612857254400,(1181153893213/154696023854284800),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem slice0_4can_valid:Valid slice0_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_4can_cover:Covers 6 6 7 8 0 (25261121/3050400) (27975977/3355440):=
  cover_leaf slice0_4can slice0_4can_valid (by unfold Priced;decide +kernel)
def slice0_5can:Plan:=⟨(27975977/3355440),(93882403/11184800),2,9,6,6,7,8,0,147014795,8801476,737648124,10000000000,61612857254400,(4722206412217/618784095417139200),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem slice0_5can_valid:Valid slice0_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_5can_cover:Covers 6 6 7 8 0 (27975977/3355440) (93882403/11184800):=
  cover_leaf slice0_5can slice0_5can_valid (by unfold Priced;decide +kernel)
def slice0_6can:Plan:=⟨(93882403/11184800),(35441831/4194300),2,9,6,6,7,8,0,146896831,8860458,737648124,10000000000,61612857254400,(4719797292427/618784095417139200),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem slice0_6can_valid:Valid slice0_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_6can_cover:Covers 6 6 7 8 0 (93882403/11184800) (35441831/4194300):=
  cover_leaf slice0_6can slice0_6can_valid (by unfold Priced;decide +kernel)
def slice0_7can:Plan:=⟨(35441831/4194300),(285422087/33554400),2,9,6,6,7,8,0,146778865,8919441,735422938,10000000000,61612857369600,(18827888384023/2467669896436121600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem slice0_7can_valid:Valid slice0_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_7can_cover:Covers 6 6 7 8 0 (35441831/4194300) (285422087/33554400):=
  cover_leaf slice0_7can slice0_7can_valid (by unfold Priced;decide +kernel)
def slice0_8can:Plan:=⟨(285422087/33554400),(47884921/5592400),2,9,6,6,7,8,0,146660901,8978423,735422938,10000000000,61612857369600,(18818394523339/2467669896436121600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem slice0_8can_valid:Valid slice0_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_8can_cover:Covers 6 6 7 8 0 (285422087/33554400) (47884921/5592400):=
  cover_leaf slice0_8can slice0_8can_valid (by unfold Priced;decide +kernel)
def slice0_9can:Plan:=⟨(47884921/5592400),(57839393/6710880),2,9,6,6,7,8,0,146542935,9037406,735422938,10000000000,61612857369600,(18808900501693/2467669896436121600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem slice0_9can_valid:Valid slice0_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_9can_cover:Covers 6 6 7 8 0 (47884921/5592400) (57839393/6710880):=
  cover_leaf slice0_9can slice0_9can_valid (by unfold Priced;decide +kernel)
def slice0_10can:Plan:=⟨(57839393/6710880),(72771101/8388600),2,9,6,6,7,8,0,146424971,9096388,735422938,10000000000,61612857369600,(18799406641009/2467669896436121600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem slice0_10can_valid:Valid slice0_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_10can_cover:Covers 6 6 7 8 0 (57839393/6710880) (72771101/8388600):=
  cover_leaf slice0_10can slice0_10can_valid (by unfold Priced;decide +kernel)
def slice0_11can:Plan:=⟨(72771101/8388600),(97657281/11184800),2,9,6,6,7,8,0,146307005,9155371,735422938,10000000000,61612857369600,(18789912619363/2467669896436121600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem slice0_11can_valid:Valid slice0_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_11can_cover:Covers 6 6 7 8 0 (72771101/8388600) (97657281/11184800):=
  cover_leaf slice0_11can slice0_11can_valid (by unfold Priced;decide +kernel)
def slice0_12can:Plan:=⟨(97657281/11184800),(147429641/16777200),2,9,6,6,7,8,0,146189041,9214353,733211138,10000000000,61612857369600,(18780418758679/2460248327166361600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem slice0_12can_valid:Valid slice0_12can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_12can_cover:Covers 6 6 7 8 0 (97657281/11184800) (147429641/16777200):=
  cover_leaf slice0_12can slice0_12can_valid (by unfold Priced;decide +kernel)
def slice0_13can:Plan:=⟨(147429641/16777200),(296746721/33554400),2,9,6,6,7,8,0,146071075,9273336,733211138,10000000000,61612857369600,(18770924737033/2460248327166361600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem slice0_13can_valid:Valid slice0_13can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_13can_cover:Covers 6 6 7 8 0 (147429641/16777200) (296746721/33554400):=
  cover_leaf slice0_13can slice0_13can_valid (by unfold Priced;decide +kernel)
def slice0_14can:Plan:=⟨(296746721/33554400),(89/10),2,9,6,6,7,8,0,145953111,9332318,733211138,10000000000,61612857369600,(18761430876349/2460248327166361600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem slice0_14can_valid:Valid slice0_14can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_14can_cover:Covers 6 6 7 8 0 (296746721/33554400) (89/10):=
  cover_leaf slice0_14can slice0_14can_valid (by unfold Priced;decide +kernel)
theorem cover0:Covers 6 6 7 8 0 (8388598/1048575) (89/10):=(join (join (join slice0_0can_cover (join slice0_1can_cover slice0_2can_cover)) (join (join slice0_3can_cover slice0_4can_cover) (join slice0_5can_cover slice0_6can_cover))) (join (join (join slice0_7can_cover slice0_8can_cover) (join slice0_9can_cover slice0_10can_cover)) (join (join slice0_11can_cover slice0_12can_cover) (join slice0_13can_cover slice0_14can_cover))))
def slice1_0can:Plan:=⟨(11534323/1048575),(185597747/16777200),2,5,8,4,10,11,0,117778667,11599860,822235183,100000000000,464803333364800,(53604751459/12316801132134400),⟨4262500000,0,710416667,0,23562500000,24272916667,0,64583333⟩⟩
theorem slice1_0can_valid:Valid slice1_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_0can_cover:Covers 8 4 10 11 0 (11534323/1048575) (185597747/16777200):=
  cover_leaf slice1_0can slice1_0can_valid (by unfold Priced;decide +kernel)
def slice1_1can:Plan:=⟨(185597747/16777200),(31107721/2796200),2,7,8,4,10,11,0,129467275,11665396,765440233,100000000000,547670000000000,(14887328486253/2568391224826265600),⟨7012500000,0,1168750000,0,7035714286,8204464286,0,106250000⟩⟩
theorem slice1_1can_valid:Valid slice1_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_1can_cover:Covers 8 4 10 11 0 (185597747/16777200) (31107721/2796200):=
  cover_leaf slice1_1can slice1_1can_valid (by unfold Priced;decide +kernel)
def slice1_2can:Plan:=⟨(31107721/2796200),(37538981/3355440),2,7,8,4,10,11,0,129336203,11730932,763044487,10000000000,54767000000000,(14879090217837/2560352435201638400),⟨701250000,0,116875000,0,820446429,820446429,0,10625000⟩⟩
theorem slice1_2can_valid:Valid slice1_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_2can_cover:Covers 8 4 10 11 0 (31107721/2796200) (37538981/3355440):=
  cover_leaf slice1_2can slice1_2can_valid (by unfold Priced;decide +kernel)
def slice1_3can:Plan:=⟨(37538981/3355440),(125479463/11184800),2,8,8,4,10,11,0,135180507,11763700,737648124,100000000000,591503333419200,(21428993507/3222833830297600),⟨8387500000,0,1397916667,0,6904861111,6904861111,0,127083333⟩⟩
theorem slice1_3can_valid:Valid slice1_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_3can_cover:Covers 8 4 10 11 0 (37538981/3355440) (125479463/11184800):=
  cover_leaf slice1_3can slice1_3can_valid (by unfold Priced;decide +kernel)
def slice1_4can:Plan:=⟨(125479463/11184800),(47185871/4194300),2,8,8,4,10,11,0,135114971,11796468,737648124,100000000000,591503333419200,(21423177187/3222833830297600),⟨8387500000,0,1397916667,0,6904861111,6904861111,0,127083333⟩⟩
theorem slice1_4can_valid:Valid slice1_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_4can_cover:Covers 8 4 10 11 0 (125479463/11184800) (47185871/4194300):=
  cover_leaf slice1_4can slice1_4can_valid (by unfold Priced;decide +kernel)
def slice1_5can:Plan:=⟨(47185871/4194300),(50401501/4473920),2,9,8,4,10,11,0,140992043,11812852,711803490,10000000000,63693666664000,(4544504019187/597104045064192000),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem slice1_5can_valid:Valid slice1_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_5can_cover:Covers 8 4 10 11 0 (47185871/4194300) (50401501/4473920):=
  cover_leaf slice1_5can slice1_5can_valid (by unfold Priced;decide +kernel)
def slice1_6can:Plan:=⟨(50401501/4473920),(378535547/33554400),2,9,8,4,10,11,0,140959275,11829236,711803490,10000000000,63693666664000,(4543891486963/597104045064192000),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem slice1_6can_valid:Valid slice1_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_6can_cover:Covers 8 4 10 11 0 (50401501/4473920) (378535547/33554400):=
  cover_leaf slice1_6can slice1_6can_valid (by unfold Priced;decide +kernel)
def slice1_7can:Plan:=⟨(378535547/33554400),(758119673/67108800),2,9,8,4,10,11,0,140926507,11845620,711803490,100000000000,636936666664000,(4543278954739/597104045064192000),⟨9762500000,0,1627083333,0,5804502688,5804502688,0,147916667⟩⟩
theorem slice1_7can_valid:Valid slice1_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_7can_cover:Covers 8 4 10 11 0 (378535547/33554400) (758119673/67108800):=
  cover_leaf slice1_7can slice1_7can_valid (by unfold Priced;decide +kernel)
def slice1_8can:Plan:=⟨(758119673/67108800),(63264021/5592400),2,9,8,4,10,11,0,140893739,11862004,711803490,100000000000,636936666664000,(908533284503/119420809012838400),⟨9762500000,0,1627083333,0,5804502688,5804502688,0,147916667⟩⟩
theorem slice1_8can_valid:Valid slice1_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_8can_cover:Covers 8 4 10 11 0 (758119673/67108800) (63264021/5592400):=
  cover_leaf slice1_8can slice1_8can_valid (by unfold Priced;decide +kernel)
def slice1_9can:Plan:=⟨(63264021/5592400),(69110621/6100800),2,11,8,4,10,11,0,152680651,11878388,668841367,100000000000,732603333438400,(2193065054061/224425921677885440),⟨12512500000,0,2085416667,0,3902724359,3902724359,0,189583333⟩⟩
theorem slice1_9can_valid:Valid slice1_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_9can_cover:Covers 8 4 10 11 0 (63264021/5592400) (69110621/6100800):=
  cover_leaf slice1_9can slice1_9can_valid (by unfold Priced;decide +kernel)
def slice1_10can:Plan:=⟨(69110621/6100800),(76126541/6710880),2,11,8,4,10,11,0,152647881,11894773,668841367,100000000000,732603333438400,(4385555633637/448851843355770880),⟨12512500000,0,2085416667,0,3902724359,3902724359,0,189583333⟩⟩
theorem slice1_10can_valid:Valid slice1_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_10can_cover:Covers 8 4 10 11 0 (69110621/6100800) (76126541/6710880):=
  cover_leaf slice1_10can slice1_10can_valid (by unfold Priced;decide +kernel)
def slice1_11can:Plan:=⟨(76126541/6710880),(254104663/22369600),2,11,8,4,10,11,0,152615113,11911157,668841367,100000000000,732603333438400,(4384981194213/448851843355770880),⟨12512500000,0,2085416667,0,3902724359,3902724359,0,189583333⟩⟩
theorem slice1_11can_valid:Valid slice1_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_11can_cover:Covers 8 4 10 11 0 (76126541/6710880) (254104663/22369600):=
  cover_leaf slice1_11can slice1_11can_valid (by unfold Priced;decide +kernel)
def slice1_12can:Plan:=⟨(254104663/22369600),(1525676557/134217600),2,11,8,4,10,11,0,152598729,11919349,668841367,10000000000,73260333433600,(4384693974501/448851843355770880),⟨1251250000,0,208541667,0,390272436,390272436,0,18958333⟩⟩
theorem slice1_12can_valid:Valid slice1_12can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_12can_cover:Covers 8 4 10 11 0 (254104663/22369600) (1525676557/134217600):=
  cover_leaf slice1_12can slice1_12can_valid (by unfold Priced;decide +kernel)
def slice1_13can:Plan:=⟨(1525676557/134217600),(95420321/8388600),2,11,8,4,10,11,0,152582345,11927541,667011429,10000000000,73260333433600,(1461468918263/149207930917355520),⟨1251250000,0,208541667,0,390272436,390272436,0,18958333⟩⟩
theorem slice1_13can_valid:Valid slice1_13can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_13can_cover:Covers 8 4 10 11 0 (1525676557/134217600) (95420321/8388600):=
  cover_leaf slice1_13can slice1_13can_valid (by unfold Priced;decide +kernel)
def slice1_14can:Plan:=⟨(95420321/8388600),(101851581/8947840),2,11,8,4,10,11,0,152565961,11935733,667011429,10000000000,73260333433600,(1461373178359/149207930917355520),⟨1251250000,0,208541667,0,390272436,390272436,0,18958333⟩⟩
theorem slice1_14can_valid:Valid slice1_14can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_14can_cover:Covers 8 4 10 11 0 (95420321/8388600) (101851581/8947840):=
  cover_leaf slice1_14can slice1_14can_valid (by unfold Priced;decide +kernel)
def slice1_15can:Plan:=⟨(101851581/8947840),(764411147/67108800),2,11,8,4,10,11,0,152549577,11943925,667011429,10000000000,73260333433600,(97418495897/9947195394490368),⟨1251250000,0,208541667,0,390272436,390272436,0,18958333⟩⟩
theorem slice1_15can_valid:Valid slice1_15can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_15can_cover:Covers 8 4 10 11 0 (101851581/8947840) (764411147/67108800):=
  cover_leaf slice1_15can slice1_15can_valid (by unfold Priced;decide +kernel)
def slice1_16can:Plan:=⟨(764411147/67108800),(1529870873/134217600),2,11,8,4,10,11,0,152533193,11952117,667011429,10000000000,73260333433600,(1461181698551/149207930917355520),⟨1251250000,0,208541667,0,390272436,390272436,0,18958333⟩⟩
theorem slice1_16can_valid:Valid slice1_16can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_16can_cover:Covers 8 4 10 11 0 (764411147/67108800) (1529870873/134217600):=
  cover_leaf slice1_16can slice1_16can_valid (by unfold Priced;decide +kernel)
def slice1_17can:Plan:=⟨(1529870873/134217600),(127576621/11184800),2,11,8,4,10,11,0,152516809,11960309,667011429,10000000000,73260333433600,(208726565521/21315418702479360),⟨1251250000,0,208541667,0,390272436,390272436,0,18958333⟩⟩
theorem slice1_17can_valid:Valid slice1_17can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_17can_cover:Covers 8 4 10 11 0 (1529870873/134217600) (127576621/11184800):=
  cover_leaf slice1_17can slice1_17can_valid (by unfold Priced;decide +kernel)
def slice1_18can:Plan:=⟨(127576621/11184800),(139269821/12201600),2,12,8,4,10,11,0,158410265,11968501,647523688,10000000000,78283666664000,(11999392004249/1086364477869260800),⟨1388750000,0,231458333,0,304568798,304568798,0,21041667⟩⟩
theorem slice1_18can_valid:Valid slice1_18can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_18can_cover:Covers 8 4 10 11 0 (127576621/11184800) (139269821/12201600):=
  cover_leaf slice1_18can slice1_18can_valid (by unfold Priced;decide +kernel)
def slice1_19can:Plan:=⟨(139269821/12201600),(153301661/13421760),2,12,8,4,10,11,0,158393881,11976693,647523688,10000000000,78283666664000,(11998612699289/1086364477869260800),⟨1388750000,0,231458333,0,304568798,304568798,0,21041667⟩⟩
theorem slice1_19can_valid:Valid slice1_19can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_19can_cover:Covers 8 4 10 11 0 (139269821/12201600) (153301661/13421760):=
  cover_leaf slice1_19can slice1_19can_valid (by unfold Priced;decide +kernel)
def slice1_20can:Plan:=⟨(153301661/13421760),(511355063/44739200),2,13,8,4,10,11,0,164287337,11984885,629142348,10000000000,83562055556800,(136225801351/10995059444940800),⟨1667604167,30729167,262569444,0,231840278,231840278,0,21076389⟩⟩
theorem slice1_20can_valid:Valid slice1_20can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_20can_cover:Covers 8 4 10 11 0 (153301661/13421760) (511355063/44739200):=
  cover_leaf slice1_20can slice1_20can_valid (by unfold Priced;decide +kernel)
def slice1_21can:Plan:=⟨(511355063/44739200),(191889221/16777200),2,13,8,4,10,11,0,164270953,11993077,629142348,10000000000,83562055556800,(136217128583/10995059444940800),⟨1667604167,30729167,262569444,0,231840278,231840278,0,21076389⟩⟩
theorem slice1_21can_valid:Valid slice1_21can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_21can_cover:Covers 8 4 10 11 0 (511355063/44739200) (191889221/16777200):=
  cover_leaf slice1_21can slice1_21can_valid (by unfold Priced;decide +kernel)
def slice1_22can:Plan:=⟨(191889221/16777200),(1536162347/134217600),2,13,8,4,10,11,0,164254569,12001269,629142348,10000000000,83562055556800,(27241691163/2199011888988160),⟨1667604167,30729167,262569444,0,231840278,231840278,0,21076389⟩⟩
theorem slice1_22can_valid:Valid slice1_22can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_22can_cover:Covers 8 4 10 11 0 (191889221/16777200) (1536162347/134217600):=
  cover_leaf slice1_22can slice1_22can_valid (by unfold Priced;decide +kernel)
def slice1_23can:Plan:=⟨(1536162347/134217600),(256201821/22369600),2,13,8,4,10,11,0,164238185,12009461,629142348,10000000000,83562055556800,(136199783047/10995059444940800),⟨1667604167,30729167,262569444,0,231840278,231840278,0,21076389⟩⟩
theorem slice1_23can_valid:Valid slice1_23can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_23can_cover:Covers 8 4 10 11 0 (1536162347/134217600) (256201821/22369600):=
  cover_leaf slice1_23can slice1_23can_valid (by unfold Priced;decide +kernel)
def slice1_24can:Plan:=⟨(256201821/22369600),(307651901/26843520),2,12,8,4,10,11,0,158311961,12017653,647523688,10000000000,78283666664000,(5985199024919/543182238934630400),⟨1388750000,0,231458333,0,304568798,304568798,0,21041667⟩⟩
theorem slice1_24can_valid:Valid slice1_24can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_24can_cover:Covers 8 4 10 11 0 (256201821/22369600) (307651901/26843520):=
  cover_leaf slice1_24can slice1_24can_valid (by unfold Priced;decide +kernel)
def slice1_25can:Plan:=⟨(307651901/26843520),(384827021/33554400),2,13,8,4,10,11,0,164205417,12025845,629142348,100000000000,835620555556800,(136182437511/10995059444940800),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem slice1_25can_valid:Valid slice1_25can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_25can_cover:Covers 8 4 10 11 0 (307651901/26843520) (384827021/33554400):=
  cover_leaf slice1_25can slice1_25can_valid (by unfold Priced;decide +kernel)
def slice1_26can:Plan:=⟨(384827021/33554400),(513452221/44739200),2,13,8,4,10,11,0,164189033,12034037,629142348,100000000000,835620555556800,(136173764743/10995059444940800),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem slice1_26can_valid:Valid slice1_26can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_26can_cover:Covers 8 4 10 11 0 (384827021/33554400) (513452221/44739200):=
  cover_leaf slice1_26can slice1_26can_valid (by unfold Priced;decide +kernel)
def slice1_27can:Plan:=⟨(513452221/44739200),(1027953021/89478400),2,13,8,4,10,11,0,164164457,12046325,627522932,10000000000,83562055556800,(408482266773/32900274297241600),⟨1667604167,30729167,262569444,0,231840278,231840278,0,21076389⟩⟩
theorem slice1_27can_valid:Valid slice1_27can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_27can_cover:Covers 8 4 10 11 0 (513452221/44739200) (1027953021/89478400):=
  cover_leaf slice1_27can slice1_27can_valid (by unfold Priced;decide +kernel)
def slice1_28can:Plan:=⟨(1027953021/89478400),(61729987637/5368704000),2,13,8,4,10,11,0,164143829,12056639,627522932,10000000000,83562055556800,(653519214183/52640438875586560),⟨1667604167,30729167,262569444,0,231840278,231840278,0,21076389⟩⟩
theorem slice1_28can_valid:Valid slice1_28can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_28can_cover:Covers 8 4 10 11 0 (1027953021/89478400) (61729987637/5368704000):=
  cover_leaf slice1_28can slice1_28can_valid (by unfold Priced;decide +kernel)
def slice1_29can:Plan:=⟨(61729987637/5368704000),(2877/250),2,13,8,4,10,11,0,164123103,12067002,627522932,10000000000,83562055556800,(6534665525259/526404388755865600),⟨1667604167,30729167,262569444,0,231840278,231840278,0,21076389⟩⟩
theorem slice1_29can_valid:Valid slice1_29can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_29can_cover:Covers 8 4 10 11 0 (61729987637/5368704000) (2877/250):=
  cover_leaf slice1_29can slice1_29can_valid (by unfold Priced;decide +kernel)
theorem cover1:Covers 8 4 10 11 0 (11534323/1048575) (2877/250):=(join (join (join (join slice1_0can_cover (join slice1_1can_cover slice1_2can_cover)) (join (join slice1_3can_cover slice1_4can_cover) (join slice1_5can_cover slice1_6can_cover))) (join (join (join slice1_7can_cover slice1_8can_cover) (join slice1_9can_cover slice1_10can_cover)) (join (join slice1_11can_cover slice1_12can_cover) (join slice1_13can_cover slice1_14can_cover)))) (join (join (join slice1_15can_cover (join slice1_16can_cover slice1_17can_cover)) (join (join slice1_18can_cover slice1_19can_cover) (join slice1_20can_cover slice1_21can_cover))) (join (join (join slice1_22can_cover slice1_23can_cover) (join slice1_24can_cover slice1_25can_cover)) (join (join slice1_26can_cover slice1_27can_cover) (join slice1_28can_cover slice1_29can_cover)))))
def slice2_0can:Plan:=⟨(10485748/1048575),(458227191/44739200),1,7,8,8,9,10,1,124757733,10739700,805926370,100000000000,474133333376000,(2924225183087/676060039479296000),⟨28229166667,2864583333,11041666667,0,10832226256,7082226256,0,442708333⟩⟩
theorem slice2_0can_valid:Valid slice2_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_0can_cover:Covers 8 8 9 10 1 (10485748/1048575) (458227191/44739200):=
  cover_leaf slice2_0can slice2_0can_valid (by unfold Priced;decide +kernel)
def slice2_1can:Plan:=⟨(458227191/44739200),(111274759/10737408),2,11,8,8,9,10,1,154704075,10866676,676262639,10000000000,72117777849600,(22202210402251/2269160873446604800),⟨1920138889,216319444,622222222,0,583134921,335218254,0,15798611⟩⟩
theorem slice2_1can_valid:Valid slice2_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_1can_cover:Covers 8 8 9 10 1 (458227191/44739200) (111274759/10737408):=
  cover_leaf slice2_1can slice2_1can_valid (by unfold Priced;decide +kernel)
def slice2_2can:Plan:=⟨(111274759/10737408),(1865414593/178956800),2,11,8,8,9,10,1,154577099,10930164,674391924,10000000000,71456111584000,(4438153693583/452576759104143360),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem slice2_2can_valid:Valid slice2_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_2can_cover:Covers 8 8 9 10 1 (111274759/10737408) (1865414593/178956800):=
  cover_leaf slice2_2can slice2_2can_valid (by unfold Priced;decide +kernel)
def slice2_3can:Plan:=⟨(1865414593/178956800),(22696571/2164800),2,11,8,8,9,10,1,154450123,10993652,674391924,10000000000,71456111584000,(22179326533579/2262883795520716800),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem slice2_3can_valid:Valid slice2_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_3can_cover:Covers 8 8 9 10 1 (1865414593/178956800) (22696571/2164800):=
  cover_leaf slice2_3can slice2_3can_valid (by unfold Priced;decide +kernel)
def slice2_4can:Plan:=⟨(22696571/2164800),(5661255437/536870400),2,11,8,8,9,10,1,154323147,11057140,674391924,10000000000,71456111584000,(22167884599243/2262883795520716800),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem slice2_4can_valid:Valid slice2_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_4can_cover:Covers 8 8 9 10 1 (22696571/2164800) (5661255437/536870400):=
  cover_leaf slice2_4can slice2_4can_valid (by unfold Priced;decide +kernel)
def slice2_5can:Plan:=⟨(5661255437/536870400),(23145371/2182400),2,11,8,8,9,10,1,154196171,11120628,674391924,10000000000,71456111584000,(22156442664907/2262883795520716800),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem slice2_5can_valid:Valid slice2_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_5can_cover:Covers 8 8 9 10 1 (5661255437/536870400) (23145371/2182400):=
  cover_leaf slice2_5can slice2_5can_valid (by unfold Priced;decide +kernel)
def slice2_6can:Plan:=⟨(23145371/2182400),(1145253419/107374080),2,10,8,8,9,10,1,148159355,11184116,695556888,100000000000,663271429104000,(6722532445729/777967210017587200),⟨0,0,0,0,44642857,2946428571,0,290178571⟩⟩
theorem slice2_6can_valid:Valid slice2_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_6can_cover:Covers 8 8 9 10 1 (23145371/2182400) (1145253419/107374080):=
  cover_leaf slice2_6can slice2_6can_valid (by unfold Priced;decide +kernel)
def slice2_7can:Plan:=⟨(1145253419/107374080),(1439693231/134217600),2,10,8,8,9,10,1,148032379,11247604,693578061,100000000000,663271429104000,(6719026320929/775753929483878400),⟨0,0,0,0,44642857,2946428571,0,290178571⟩⟩
theorem slice2_7can_valid:Valid slice2_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_7can_cover:Covers 8 8 9 10 1 (1145253419/107374080) (1439693231/134217600):=
  cover_leaf slice2_7can slice2_7can_valid (by unfold Priced;decide +kernel)
def slice2_8can:Plan:=⟨(1439693231/134217600),(1930426251/178956800),2,11,8,8,9,10,1,153815243,11311092,672531530,10000000000,71456111584000,(441528804429/45132826982481920),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem slice2_8can_valid:Valid slice2_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_8can_cover:Covers 8 8 9 10 1 (1439693231/134217600) (1930426251/178956800):=
  cover_leaf slice2_8can slice2_8can_valid (by unfold Priced;decide +kernel)
def slice2_9can:Plan:=⟨(1930426251/178956800),(264717481/24403200),2,11,8,8,9,10,1,153688267,11374580,672531530,10000000000,71456111584000,(11032575138693/1128320674562048000),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem slice2_9can_valid:Valid slice2_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_9can_cover:Covers 8 8 9 10 1 (1930426251/178956800) (264717481/24403200):=
  cover_leaf slice2_9can slice2_9can_valid (by unfold Priced;decide +kernel)
def slice2_10can:Plan:=⟨(264717481/24403200),(5856290411/536870400),2,11,8,8,9,10,1,153561291,11438068,670681372,10000000000,71456111584000,(11026930166661/1125216624522035200),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem slice2_10can_valid:Valid slice2_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_10can_cover:Covers 8 8 9 10 1 (264717481/24403200) (5856290411/536870400):=
  cover_leaf slice2_10can slice2_10can_valid (by unfold Priced;decide +kernel)
def slice2_11can:Plan:=⟨(5856290411/536870400),(24536651/2236960),2,11,8,8,9,10,1,153434315,11501556,670681372,10000000000,71456111584000,(11021285194629/1125216624522035200),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem slice2_11can_valid:Valid slice2_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_11can_cover:Covers 8 8 9 10 1 (5856290411/536870400) (24536651/2236960):=
  cover_leaf slice2_11can slice2_11can_valid (by unfold Priced;decide +kernel)
def slice2_12can:Plan:=⟨(24536651/2236960),(5921302069/536870400),2,11,8,8,9,10,1,153307339,11565044,670681372,10000000000,71456111584000,(11015640222597/1125216624522035200),⟨0,0,0,0,0,251972854,0,25197285⟩⟩
theorem slice2_12can_valid:Valid slice2_12can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_12can_cover:Covers 8 8 9 10 1 (24536651/2236960) (5921302069/536870400):=
  cover_leaf slice2_12can slice2_12can_valid (by unfold Priced;decide +kernel)
def slice2_13can:Plan:=⟨(5921302069/536870400),(2976903949/268435200),2,11,8,8,9,10,1,153180363,11628532,670681372,10000000000,71456111584000,(2201999050113/225043324904407040),⟨0,0,0,0,0,251972854,0,25197285⟩⟩
theorem slice2_13can_valid:Valid slice2_13can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_13can_cover:Covers 8 8 9 10 1 (5921302069/536870400) (2976903949/268435200):=
  cover_leaf slice2_13can slice2_13can_valid (by unfold Priced;decide +kernel)
def slice2_14can:Plan:=⟨(2976903949/268435200),(1504704889/134217600),2,13,8,8,9,10,1,164746093,11755507,630770144,100000000000,820733333376000,(2625482799269/211651339044782080),⟨0,0,0,0,0,1927083333,0,192708333⟩⟩
theorem slice2_14can_valid:Valid slice2_14can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_14can_cover:Covers 8 8 9 10 1 (2976903949/268435200) (1504704889/134217600):=
  cover_leaf slice2_14can slice2_14can_valid (by unfold Priced;decide +kernel)
def slice2_15can:Plan:=⟨(1504704889/134217600),(1013971869/89478400),2,12,8,8,9,10,1,158582301,11882483,647523688,100000000000,767482609241600,(12007574896589/1086364477869260800),⟨0,0,0,0,0,2133152174,0,213315217⟩⟩
theorem slice2_15can_valid:Valid slice2_15can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_15can_cover:Covers 8 8 9 10 1 (1504704889/134217600) (1013971869/89478400):=
  cover_leaf slice2_15can slice2_15can_valid (by unfold Priced;decide +kernel)
def slice2_16can:Plan:=⟨(1013971869/89478400),(74448821/4194300),0,5,8,8,9,10,1,118196799,18612206,695556888,10000000000,41006666662400,(34699982909/9116803242393600),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem slice2_16can_valid:Valid slice2_16can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_16can_cover:Covers 8 8 9 10 1 (1013971869/89478400) (74448821/4194300):=
  cover_leaf slice2_16can slice2_16can_valid (by unfold Priced;decide +kernel)
theorem cover2:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):=(join (join (join (join slice2_0can_cover slice2_1can_cover) (join slice2_2can_cover slice2_3can_cover)) (join (join slice2_4can_cover slice2_5can_cover) (join slice2_6can_cover slice2_7can_cover))) (join (join (join slice2_8can_cover slice2_9can_cover) (join slice2_10can_cover slice2_11can_cover)) (join (join slice2_12can_cover slice2_13can_cover) (join slice2_14can_cover (join slice2_15can_cover slice2_16can_cover)))))
def slice3_0can:Plan:=⟨(9437173/1048575),(25515321/2796200),2,5,6,6,8,9,0,121841895,9568246,845035487,10000000000,45189999995200,(3083990949747/708867144653209600),⟨0,0,0,0,830113636,1883493230,150000000,16666667⟩⟩
theorem slice3_0can_valid:Valid slice3_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice3_0can_cover:Covers 6 6 8 9 0 (9437173/1048575) (25515321/2796200):=
  cover_leaf slice3_0can slice3_0can_valid (by unfold Priced;decide +kernel)
def slice3_1can:Plan:=⟨(25515321/2796200),(38797271/4194300),2,7,6,6,8,9,0,133399431,9699318,782641155,100000000000,531500000228800,(477355401409/82065873174528000),⟨0,0,0,0,4852500000,4852500000,1875000000,208333333⟩⟩
theorem slice3_1can_valid:Valid slice3_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice3_1can_cover:Covers 6 6 8 9 0 (25515321/2796200) (38797271/4194300):=
  cover_leaf slice3_1can slice3_1can_valid (by unfold Priced;decide +kernel)
def slice3_2can:Plan:=⟨(38797271/4194300),(78643121/8388600),2,9,6,6,8,9,0,144956965,9830391,728827210,10000000000,61750000016000,(9320537987809/1222769152884736000),⟨0,0,0,0,235535714,235535714,225000000,25000000⟩⟩
theorem slice3_2can_valid:Valid slice3_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice3_2can_cover:Covers 6 6 8 9 0 (38797271/4194300) (78643121/8388600):=
  cover_leaf slice3_2can slice3_2can_valid (by unfold Priced;decide +kernel)
def slice3_3can:Plan:=⟨(78643121/8388600),(19/2),2,10,6,6,8,9,0,150604661,9961463,703586414,10000000000,66290000334400,(1022973877991/118042212423434240),⟨0,0,0,0,123397436,123397436,243750000,27083333⟩⟩
theorem slice3_3can_valid:Valid slice3_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice3_3can_cover:Covers 6 6 8 9 0 (78643121/8388600) (19/2):=
  cover_leaf slice3_3can slice3_3can_valid (by unfold Priced;decide +kernel)
theorem cover3:Covers 6 6 8 9 0 (9437173/1048575) (19/2):=(join (join slice3_0can_cover slice3_1can_cover) (join slice3_2can_cover slice3_3can_cover))
def slice4_0can:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,4,8,10,0,119744745,10616821,833479435,10000000000,46337142854400,(6082655279867/1398346451255296000),⟨1417857143,153125000,222321429,0,1178125000,0,1247321429,6919643⟩⟩
theorem slice4_0can_valid:Valid slice4_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_0can_cover:Covers 8 4 8 10 0 (10485748/1048575) (28311521/2796200):=
  cover_leaf slice4_0can slice4_0can_valid (by unfold Priced;decide +kernel)
def slice4_1can:Plan:=⟨(28311521/2796200),(34183541/3355440),2,5,8,4,8,10,0,119613673,10682357,833479435,10000000000,46337142854400,(5173720381/1190082086174720),⟨1417857143,153125000,222321429,0,1247321429,0,1247321429,6919643⟩⟩
theorem slice4_1can_valid:Valid slice4_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_1can_cover:Covers 8 4 8 10 0 (28311521/2796200) (34183541/3355440):=
  cover_leaf slice4_1can slice4_1can_valid (by unfold Priced;decide +kernel)
def slice4_2can:Plan:=⟨(34183541/3355440),(114294663/11184800),2,9,8,4,8,10,0,143187497,10715125,722348739,100000000000,633657142854400,(767609722261/100991673512755200),⟨18642857143,1531250000,3116071429,0,5631696429,0,5631696429,158482143⟩⟩
theorem slice4_2can_valid:Valid slice4_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_2can_cover:Covers 8 4 8 10 0 (34183541/3355440) (114294663/11184800):=
  cover_leaf slice4_2can slice4_2can_valid (by unfold Priced;decide +kernel)
def slice4_3can:Plan:=⟨(114294663/11184800),(42991571/4194300),2,9,8,4,8,10,0,143121961,10747893,722348739,100000000000,633657142854400,(460439604467/60595004107653120),⟨18642857143,1531250000,3116071429,0,5631696429,0,5631696429,158482143⟩⟩
theorem slice4_3can_valid:Valid slice4_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_3can_cover:Covers 8 4 8 10 0 (114294663/11184800) (42991571/4194300):=
  cover_leaf slice4_3can slice4_3can_valid (by unfold Priced;decide +kernel)
def slice4_4can:Plan:=⟨(42991571/4194300),(344981147/33554400),2,9,8,4,8,10,0,143056425,10780661,720214767,10000000000,63365714508800,(2301566877887/302079967808716800),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem slice4_4can_valid:Valid slice4_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_4can_cover:Covers 8 4 8 10 0 (42991571/4194300) (344981147/33554400):=
  cover_leaf slice4_4can slice4_4can_valid (by unfold Priced;decide +kernel)
def slice4_5can:Plan:=⟨(344981147/33554400),(691010873/67108800),2,9,8,4,8,10,0,143023657,10797045,720214767,10000000000,63365714508800,(2301251305663/302079967808716800),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem slice4_5can_valid:Valid slice4_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_5can_cover:Covers 8 4 8 10 0 (344981147/33554400) (691010873/67108800):=
  cover_leaf slice4_5can slice4_5can_valid (by unfold Priced;decide +kernel)
def slice4_6can:Plan:=⟨(691010873/67108800),(57671621/5592400),2,9,8,4,8,10,0,142990889,10813429,720214767,10000000000,63365714508800,(766978577813/100693322602905600),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem slice4_6can_valid:Valid slice4_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_6can_cover:Covers 8 4 8 10 0 (691010873/67108800) (57671621/5592400):=
  cover_leaf slice4_6can slice4_6can_valid (by unfold Priced;decide +kernel)
def slice4_7can:Plan:=⟨(57671621/5592400),(63009821/6100800),2,9,8,4,8,10,0,142958121,10829813,720214767,100000000000,633657142854400,(460124032243/60415993561743360),⟨18642857143,1531250000,3116071429,0,4046875000,0,5631696429,158482143⟩⟩
theorem slice4_7can_valid:Valid slice4_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_7can_cover:Covers 8 4 8 10 0 (57671621/5592400) (63009821/6100800):=
  cover_leaf slice4_7can slice4_7can_valid (by unfold Priced;decide +kernel)
def slice4_8can:Plan:=⟨(63009821/6100800),(69415661/6710880),2,9,8,4,8,10,0,142925351,10846198,720214767,100000000000,633657142854400,(76676818991/10069332260290560),⟨18642857143,1531250000,3116071429,0,4046875000,0,5631696429,158482143⟩⟩
theorem slice4_8can_valid:Valid slice4_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_8can_cover:Covers 8 4 8 10 0 (63009821/6100800) (69415661/6710880):=
  cover_leaf slice4_8can slice4_8can_valid (by unfold Priced;decide +kernel)
def slice4_9can:Plan:=⟨(69415661/6710880),(231735063/22369600),2,11,8,4,8,10,0,154712263,10862582,676262639,100000000000,728400000000000,(22202948231119/2269160873446604800),⟨20875000000,1531250000,3562500000,0,1772321429,0,3803571429,203125000⟩⟩
theorem slice4_9can_valid:Valid slice4_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_9can_cover:Covers 8 4 8 10 0 (69415661/6710880) (231735063/22369600):=
  cover_leaf slice4_9can slice4_9can_valid (by unfold Priced;decide +kernel)
def slice4_10can:Plan:=⟨(231735063/22369600),(87031721/8388600),2,11,8,4,8,10,0,154679495,10878966,674391924,100000000000,728400000000000,(22199995473871/2262883795520716800),⟨20875000000,1531250000,3562500000,0,1772321429,0,3803571429,203125000⟩⟩
theorem slice4_10can_valid:Valid slice4_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_10can_cover:Covers 8 4 8 10 0 (231735063/22369600) (87031721/8388600):=
  cover_leaf slice4_10can slice4_10can_valid (by unfold Priced;decide +kernel)
def slice4_11can:Plan:=⟨(87031721/8388600),(697302347/67108800),2,11,8,4,8,10,0,154646727,10895350,674391924,10000000000,72840000000000,(22197042716623/2262883795520716800),⟨2087500000,153125000,356250000,0,177232143,0,380357143,20312500⟩⟩
theorem slice4_11can_valid:Valid slice4_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_11can_cover:Covers 8 4 8 10 0 (87031721/8388600) (697302347/67108800):=
  cover_leaf slice4_11can slice4_11can_valid (by unfold Priced;decide +kernel)
def slice4_12can:Plan:=⟨(697302347/67108800),(116391821/11184800),2,11,8,4,8,10,0,154613959,10911734,674391924,100000000000,728400000000000,(887763598375/90515351820828672),⟨20875000000,1531250000,3562500000,0,1772321429,0,3803571429,203125000⟩⟩
theorem slice4_12can_valid:Valid slice4_12can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_12can_cover:Covers 8 4 8 10 0 (697302347/67108800) (116391821/11184800):=
  cover_leaf slice4_12can slice4_12can_valid (by unfold Priced;decide +kernel)
def slice4_13can:Plan:=⟨(116391821/11184800),(139879901/13421760),2,12,8,4,8,10,0,160491031,10928118,654476971,10000000000,77817142854400,(12148785794353/1098030150949273600),⟨2199107143,153125000,378571429,0,71448864,0,296895292,22544643⟩⟩
theorem slice4_13can_valid:Valid slice4_13can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_13can_cover:Covers 8 4 8 10 0 (116391821/11184800) (139879901/13421760):=
  cover_leaf slice4_13can slice4_13can_valid (by unfold Priced;decide +kernel)
def slice4_14can:Plan:=⟨(139879901/13421760),(175112021/16777200),2,13,8,4,8,10,0,166368103,10944502,635704467,100000000000,829542857156800,(3309510626197/266633778875596800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem slice4_14can_valid:Valid slice4_14can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_14can_cover:Covers 8 4 8 10 0 (139879901/13421760) (175112021/16777200):=
  cover_leaf slice4_14can slice4_14can_valid (by unfold Priced;decide +kernel)
def slice4_15can:Plan:=⟨(175112021/16777200),(233832221/22369600),2,13,8,4,8,10,0,166335335,10960886,635704467,100000000000,829542857156800,(3309083495317/266633778875596800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem slice4_15can_valid:Valid slice4_15can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_15can_cover:Covers 8 4 8 10 0 (175112021/16777200) (233832221/22369600):=
  cover_leaf slice4_15can slice4_15can_valid (by unfold Priced;decide +kernel)
def slice4_16can:Plan:=⟨(233832221/22369600),(280808381/26843520),2,11,8,4,8,10,0,154499271,10969078,674391924,100000000000,728400000000000,(22183755309007/2262883795520716800),⟨20875000000,1531250000,3562500000,0,1772321429,0,3803571429,203125000⟩⟩
theorem slice4_16can_valid:Valid slice4_16can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_16can_cover:Covers 8 4 8 10 0 (233832221/22369600) (280808381/26843520):=
  cover_leaf slice4_16can slice4_16can_valid (by unfold Priced;decide +kernel)
def slice4_17can:Plan:=⟨(280808381/26843520),(351272621/33554400),2,13,8,4,8,10,0,166302567,10977270,635704467,100000000000,829542857156800,(3308656364437/266633778875596800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem slice4_17can_valid:Valid slice4_17can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_17can_cover:Covers 8 4 8 10 0 (280808381/26843520) (351272621/33554400):=
  cover_leaf slice4_17can slice4_17can_valid (by unfold Priced;decide +kernel)
def slice4_18can:Plan:=⟨(351272621/33554400),(562665341/53687040),2,13,8,4,8,10,0,166277991,10989558,635704467,10000000000,82954285715200,(3308336016277/266633778875596800),⟨2310714286,153125000,400892857,0,0,0,247767857,24776786⟩⟩
theorem slice4_18can_valid:Valid slice4_18can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_18can_cover:Covers 8 4 8 10 0 (351272621/33554400) (562665341/53687040):=
  cover_leaf slice4_18can slice4_18can_valid (by unfold Priced;decide +kernel)
def slice4_19can:Plan:=⟨(562665341/53687040),(1877997821/178956800),2,13,8,4,8,10,0,166249319,11003894,634051137,10000000000,82954285715200,(3307962276757/265940322012364800),⟨2310714286,153125000,400892857,0,0,0,247767857,24776786⟩⟩
theorem slice4_19can_valid:Valid slice4_19can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_19can_cover:Covers 8 4 8 10 0 (562665341/53687040) (1877997821/178956800):=
  cover_leaf slice4_19can slice4_19can_valid (by unfold Priced;decide +kernel)
def slice4_20can:Plan:=⟨(1877997821/178956800),(21/2),2,13,8,4,8,10,0,166237031,11010038,634051137,10000000000,82954285715200,(3307802102677/265940322012364800),⟨2310714286,153125000,400892857,0,0,0,247767857,24776786⟩⟩
theorem slice4_20can_valid:Valid slice4_20can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_20can_cover:Covers 8 4 8 10 0 (1877997821/178956800) (21/2):=
  cover_leaf slice4_20can slice4_20can_valid (by unfold Priced;decide +kernel)
theorem cover4:Covers 8 4 8 10 0 (10485748/1048575) (21/2):=(join (join (join (join slice4_0can_cover slice4_1can_cover) (join slice4_2can_cover (join slice4_3can_cover slice4_4can_cover))) (join (join slice4_5can_cover slice4_6can_cover) (join slice4_7can_cover (join slice4_8can_cover slice4_9can_cover)))) (join (join (join slice4_10can_cover slice4_11can_cover) (join slice4_12can_cover (join slice4_13can_cover slice4_14can_cover))) (join (join slice4_15can_cover (join slice4_16can_cover slice4_17can_cover)) (join slice4_18can_cover (join slice4_19can_cover slice4_20can_cover)))))
def slice5_0can:Plan:=⟨(10485748/1048575),(169239977/16777200),2,9,8,4,9,10,0,143462749,10577499,722348739,10000000000,63365714355200,(2305479981169/302975020538265600),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem slice5_0can_valid:Valid slice5_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_0can_cover:Covers 8 4 9 10 0 (10485748/1048575) (169239977/16777200):=
  cover_leaf slice5_0can slice5_0can_valid (by unfold Priced;decide +kernel)
def slice5_1can:Plan:=⟨(169239977/16777200),(28451331/2796200),2,7,8,4,9,10,0,131459567,10669250,772718595,100000000000,545314285713600,(15080037578701/2592813355106304000),⟨16410714286,1531250000,2669642857,0,6715909091,7854301948,0,113839286⟩⟩
theorem slice5_1can_valid:Valid slice5_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_1can_cover:Covers 8 4 9 10 0 (169239977/16777200) (28451331/2796200):=
  cover_leaf slice5_1can slice5_1can_valid (by unfold Priced;decide +kernel)
def slice5_2can:Plan:=⟨(28451331/2796200),(31171271/3050400),2,9,8,4,9,10,0,143187497,10715125,722348739,10000000000,63365714355200,(767609722261/100991673512755200),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem slice5_2can_valid:Valid slice5_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_2can_cover:Covers 8 4 9 10 0 (28451331/2796200) (31171271/3050400):=
  cover_leaf slice5_2can slice5_2can_valid (by unfold Priced;decide +kernel)
def slice5_3can:Plan:=⟨(31171271/3050400),(229078657/22369600),2,9,8,4,9,10,0,143141621,10738063,722348739,10000000000,63365714355200,(153492490531/20198334702551040),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem slice5_3can_valid:Valid slice5_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_3can_cover:Covers 8 4 9 10 0 (31171271/3050400) (229078657/22369600):=
  cover_leaf slice5_3can slice5_3can_valid (by unfold Priced;decide +kernel)
def slice5_4can:Plan:=⟨(229078657/22369600),(34435199/3355440),2,9,8,4,9,10,0,143095747,10761000,720214767,10000000000,63365714355200,(287743196051/37759995976089600),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem slice5_4can_valid:Valid slice5_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_4can_cover:Covers 8 4 9 10 0 (229078657/22369600) (34435199/3355440):=
  cover_leaf slice5_4can slice5_4can_valid (by unfold Priced;decide +kernel)
def slice5_5can:Plan:=⟨(34435199/3355440),(690171989/67108800),2,9,8,4,9,10,0,143049871,10783938,720214767,100000000000,633657142854400,(230150375959/30207996780871680),⟨18642857143,1531250000,3116071429,0,5631696429,5631696429,0,158482143⟩⟩
theorem slice5_5can_valid:Valid slice5_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_5can_cover:Covers 8 4 9 10 0 (34435199/3355440) (690171989/67108800):=
  cover_leaf slice5_5can slice5_5can_valid (by unfold Priced;decide +kernel)
def slice5_6can:Plan:=⟨(690171989/67108800),(115273333/11184800),2,9,8,4,9,10,0,143003997,10806875,720214767,100000000000,633657142854400,(2301061970033/302079967808716800),⟨18642857143,1531250000,3116071429,0,5631696429,5631696429,0,158482143⟩⟩
theorem slice5_6can_valid:Valid slice5_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_6can_cover:Covers 8 4 9 10 0 (690171989/67108800) (115273333/11184800):=
  cover_leaf slice5_6can slice5_6can_valid (by unfold Priced;decide +kernel)
def slice5_7can:Plan:=⟨(115273333/11184800),(693108007/67108800),2,12,8,4,9,10,0,160687641,10829813,654476971,100000000000,778171428568000,(24316778517911/2196060301898547200),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem slice5_7can_valid:Valid slice5_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_7can_cover:Covers 8 4 9 10 0 (115273333/11184800) (693108007/67108800):=
  cover_leaf slice5_7can slice5_7can_valid (by unfold Priced;decide +kernel)
def slice5_8can:Plan:=⟨(693108007/67108800),(43411001/4194300),2,12,8,4,9,10,0,160641765,10852751,654476971,100000000000,778171428568000,(24312296868533/2196060301898547200),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem slice5_8can_valid:Valid slice5_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_8can_cover:Covers 8 4 9 10 0 (693108007/67108800) (43411001/4194300):=
  cover_leaf slice5_8can slice5_8can_valid (by unfold Priced;decide +kernel)
def slice5_9can:Plan:=⟨(43411001/4194300),(9280587/894784),2,12,8,4,9,10,0,160595891,10875688,654476971,100000000000,778171428568000,(3038476926817/274507537737318400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem slice5_9can_valid:Valid slice5_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_9can_cover:Covers 8 4 9 10 0 (43411001/4194300) (9280587/894784):=
  cover_leaf slice5_9can slice5_9can_valid (by unfold Priced;decide +kernel)
def slice5_10can:Plan:=⟨(9280587/894784),(1393556059/134217600),2,12,8,4,9,10,0,160572953,10887157,654476971,10000000000,77817142854400,(24305574589847/2196060301898547200),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_10can_valid:Valid slice5_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_10can_cover:Covers 8 4 9 10 0 (9280587/894784) (1393556059/134217600):=
  cover_leaf slice5_10can slice5_10can_valid (by unfold Priced;decide +kernel)
def slice5_11can:Plan:=⟨(1393556059/134217600),(348756017/33554400),2,12,8,4,9,10,0,160550015,10898626,654476971,10000000000,77817142854400,(12151666882579/1098030150949273600),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_11can_valid:Valid slice5_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_11can_cover:Covers 8 4 9 10 0 (1393556059/134217600) (348756017/33554400):=
  cover_leaf slice5_11can slice5_11can_valid (by unfold Priced;decide +kernel)
def slice5_12can:Plan:=⟨(348756017/33554400),(465497359/44739200),2,12,8,4,9,10,0,160527077,10910095,654476971,10000000000,77817142854400,(24301092940469/2196060301898547200),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_12can_valid:Valid slice5_12can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_12can_cover:Covers 8 4 9 10 0 (348756017/33554400) (465497359/44739200):=
  cover_leaf slice5_12can slice5_12can_valid (by unfold Priced;decide +kernel)
def slice5_13can:Plan:=⟨(465497359/44739200),(698980043/67108800),2,12,8,4,9,10,0,160504139,10921564,654476971,10000000000,77817142854400,(1214942605789/109803015094927360),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_13can_valid:Valid slice5_13can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_13can_cover:Covers 8 4 9 10 0 (465497359/44739200) (698980043/67108800):=
  cover_leaf slice5_13can slice5_13can_valid (by unfold Priced;decide +kernel)
def slice5_14can:Plan:=⟨(698980043/67108800),(279885619/26843520),2,12,8,4,9,10,0,160481203,10933032,654476971,10000000000,77817142854400,(3037076435809/274507537737318400),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_14can_valid:Valid slice5_14can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_14can_cover:Covers 8 4 9 10 0 (698980043/67108800) (279885619/26843520):=
  cover_leaf slice5_14can slice5_14can_valid (by unfold Priced;decide +kernel)
def slice5_15can:Plan:=⟨(279885619/26843520),(58370671/5592400),2,12,8,4,9,10,0,160458265,10944501,654476971,10000000000,77817142854400,(24294370661783/2196060301898547200),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_15can_valid:Valid slice5_15can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_15can_cover:Covers 8 4 9 10 0 (279885619/26843520) (58370671/5592400):=
  cover_leaf slice5_15can slice5_15can_valid (by unfold Priced;decide +kernel)
def slice5_16can:Plan:=⟨(58370671/5592400),(1402364113/134217600),2,12,8,4,9,10,0,160435327,10955970,654476971,10000000000,77817142854400,(12146064918547/1098030150949273600),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_16can_valid:Valid slice5_16can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_16can_cover:Covers 8 4 9 10 0 (58370671/5592400) (1402364113/134217600):=
  cover_leaf slice5_16can slice5_16can_valid (by unfold Priced;decide +kernel)
def slice5_17can:Plan:=⟨(1402364113/134217600),(63810551/6100800),2,12,8,4,9,10,0,160412389,10967439,654476971,10000000000,77817142854400,(9044747437/819425485783040),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_17can_valid:Valid slice5_17can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_17can_cover:Covers 8 4 9 10 0 (1402364113/134217600) (63810551/6100800):=
  cover_leaf slice5_17can slice5_17can_valid (by unfold Priced;decide +kernel)
def slice5_18can:Plan:=⟨(63810551/6100800),(468433377/44739200),2,12,8,4,9,10,0,160389451,10978908,654476971,100000000000,778171428568000,(47339279099/4289180277145600),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem slice5_18can_valid:Valid slice5_18can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_18can_cover:Covers 8 4 9 10 0 (63810551/6100800) (468433377/44739200):=
  cover_leaf slice5_18can slice5_18can_valid (by unfold Priced;decide +kernel)
def slice5_19can:Plan:=⟨(468433377/44739200),(70338407/6710880),2,12,8,4,9,10,0,160366513,10990377,654476971,100000000000,778171428568000,(3029437333277/274507537737318400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem slice5_19can_valid:Valid slice5_19can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_19can_cover:Covers 8 4 9 10 0 (468433377/44739200) (70338407/6710880):=
  cover_leaf slice5_19can slice5_19can_valid (by unfold Priced;decide +kernel)
def slice5_20can:Plan:=⟨(70338407/6710880),(1408236149/134217600),2,12,8,4,9,10,0,160343577,11001845,654476971,100000000000,778171428568000,(3029160828329/274507537737318400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem slice5_20can_valid:Valid slice5_20can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_20can_cover:Covers 8 4 9 10 0 (70338407/6710880) (1408236149/134217600):=
  cover_leaf slice5_20can slice5_20can_valid (by unfold Priced;decide +kernel)
def slice5_21can:Plan:=⟨(1408236149/134217600),(234950693/22369600),2,12,8,4,9,10,0,160320639,11013314,654476971,100000000000,778171428568000,(302888429927/27450753773731840),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem slice5_21can_valid:Valid slice5_21can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_21can_cover:Covers 8 4 9 10 0 (1408236149/134217600) (234950693/22369600):=
  cover_leaf slice5_21can slice5_21can_valid (by unfold Priced;decide +kernel)
def slice5_22can:Plan:=⟨(234950693/22369600),(1411172167/134217600),2,12,8,4,9,10,0,160297701,11024783,654476971,100000000000,778171428568000,(3028607770211/274507537737318400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem slice5_22can_valid:Valid slice5_22can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_22can_cover:Covers 8 4 9 10 0 (234950693/22369600) (1411172167/134217600):=
  cover_leaf slice5_22can slice5_22can_valid (by unfold Priced;decide +kernel)
def slice5_23can:Plan:=⟨(1411172167/134217600),(88290011/8388600),2,13,8,4,9,10,0,166184603,11036252,634051137,10000000000,82954285715200,(3307118703697/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_23can_valid:Valid slice5_23can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_23can_cover:Covers 8 4 9 10 0 (1411172167/134217600) (88290011/8388600):=
  cover_leaf slice5_23can slice5_23can_valid (by unfold Priced;decide +kernel)
def slice5_24can:Plan:=⟨(88290011/8388600),(94273879/8947840),2,13,8,4,9,10,0,166161665,11047721,634051137,10000000000,82954285715200,(3306819706867/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_24can_valid:Valid slice5_24can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_24can_cover:Covers 8 4 9 10 0 (88290011/8388600) (94273879/8947840):=
  cover_leaf slice5_24can slice5_24can_valid (by unfold Priced;decide +kernel)
def slice5_25can:Plan:=⟨(94273879/8947840),(707788097/67108800),2,13,8,4,9,10,0,166138727,11059190,634051137,10000000000,82954285715200,(3306520710037/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_25can_valid:Valid slice5_25can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_25can_cover:Covers 8 4 9 10 0 (94273879/8947840) (707788097/67108800):=
  cover_leaf slice5_25can slice5_25can_valid (by unfold Priced;decide +kernel)
def slice5_26can:Plan:=⟨(707788097/67108800),(944206799/89478400),2,12,8,4,9,10,0,160217419,11064924,652724688,10000000000,77817142854400,(1351624969/122219900436480),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_26can_valid:Valid slice5_26can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_26can_cover:Covers 8 4 9 10 0 (707788097/67108800) (944206799/89478400):=
  cover_leaf slice5_26can slice5_26can_valid (by unfold Priced;decide +kernel)
def slice5_27can:Plan:=⟨(944206799/89478400),(1417044203/134217600),2,12,8,4,9,10,0,160205951,11070658,652724688,10000000000,77817142854400,(1513750839043/136886288488857600),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_27can_valid:Valid slice5_27can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_27can_cover:Covers 8 4 9 10 0 (944206799/89478400) (1417044203/134217600):=
  cover_leaf slice5_27can slice5_27can_valid (by unfold Priced;decide +kernel)
def slice5_28can:Plan:=⟨(1417044203/134217600),(567111283/53687040),2,12,8,4,9,10,0,160194481,11076393,652724688,10000000000,77817142854400,(3027363401501/273772576977715200),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_28can_valid:Valid slice5_28can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_28can_cover:Covers 8 4 9 10 0 (1417044203/134217600) (567111283/53687040):=
  cover_leaf slice5_28can slice5_28can_valid (by unfold Priced;decide +kernel)
def slice5_29can:Plan:=⟨(567111283/53687040),(118209351/11184800),2,12,8,4,9,10,0,160183013,11082127,652724688,10000000000,77817142854400,(3027225149027/273772576977715200),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_29can_valid:Valid slice5_29can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_29can_cover:Covers 8 4 9 10 0 (567111283/53687040) (118209351/11184800):=
  cover_leaf slice5_29can slice5_29can_valid (by unfold Priced;decide +kernel)
def slice5_30can:Plan:=⟨(118209351/11184800),(2838492433/268435200),2,13,8,4,9,10,0,166081383,11087862,634051137,10000000000,82954285715200,(3305773230997/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_30can_valid:Valid slice5_30can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_30can_cover:Covers 8 4 9 10 0 (118209351/11184800) (2838492433/268435200):=
  cover_leaf slice5_30can slice5_30can_valid (by unfold Priced;decide +kernel)
def slice5_31can:Plan:=⟨(2838492433/268435200),(129089111/12201600),2,13,8,4,9,10,0,166069915,11093596,634051137,10000000000,82954285715200,(3305623745617/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_31can_valid:Valid slice5_31can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_31can_cover:Covers 8 4 9 10 0 (2838492433/268435200) (129089111/12201600):=
  cover_leaf slice5_31can slice5_31can_valid (by unfold Priced;decide +kernel)
def slice5_32can:Plan:=⟨(129089111/12201600),(947142817/89478400),2,13,8,4,9,10,0,166058447,11099330,634051137,10000000000,82954285715200,(3305474260237/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_32can_valid:Valid slice5_32can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_32can_cover:Covers 8 4 9 10 0 (129089111/12201600) (947142817/89478400):=
  cover_leaf slice5_32can slice5_32can_valid (by unfold Priced;decide +kernel)
def slice5_33can:Plan:=⟨(947142817/89478400),(142144823/13421760),2,13,8,4,9,10,0,166046977,11105065,634051137,10000000000,82954285715200,(3305324748787/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_33can_valid:Valid slice5_33can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_33can_cover:Covers 8 4 9 10 0 (947142817/89478400) (142144823/13421760):=
  cover_leaf slice5_33can slice5_33can_valid (by unfold Priced;decide +kernel)
def slice5_34can:Plan:=⟨(142144823/13421760),(2844364469/268435200),2,13,8,4,9,10,0,166035509,11110799,634051137,10000000000,82954285715200,(3305175263407/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_34can_valid:Valid slice5_34can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_34can_cover:Covers 8 4 9 10 0 (142144823/13421760) (2844364469/268435200):=
  cover_leaf slice5_34can slice5_34can_valid (by unfold Priced;decide +kernel)
def slice5_35can:Plan:=⟨(2844364469/268435200),(474305413/44739200),2,13,8,4,9,10,0,166024039,11116534,634051137,10000000000,82954285715200,(3305025751957/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_35can_valid:Valid slice5_35can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_35can_cover:Covers 8 4 9 10 0 (2844364469/268435200) (474305413/44739200):=
  cover_leaf slice5_35can slice5_35can_valid (by unfold Priced;decide +kernel)
def slice5_36can:Plan:=⟨(474305413/44739200),(2847300487/268435200),2,13,8,4,9,10,0,166012571,11122268,634051137,10000000000,82954285715200,(3304876266577/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_36can_valid:Valid slice5_36can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_36can_cover:Covers 8 4 9 10 0 (474305413/44739200) (2847300487/268435200):=
  cover_leaf slice5_36can slice5_36can_valid (by unfold Priced;decide +kernel)
def slice5_37can:Plan:=⟨(2847300487/268435200),(178048031/16777200),2,13,8,4,9,10,0,166001103,11128002,634051137,10000000000,82954285715200,(3304726781197/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_37can_valid:Valid slice5_37can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_37can_cover:Covers 8 4 9 10 0 (2847300487/268435200) (178048031/16777200):=
  cover_leaf slice5_37can slice5_37can_valid (by unfold Priced;decide +kernel)
def slice5_38can:Plan:=⟨(178048031/16777200),(190015767/17895680),2,13,8,4,9,10,0,165989633,11133737,634051137,10000000000,82954285715200,(3304577269747/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_38can_valid:Valid slice5_38can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_38can_cover:Covers 8 4 9 10 0 (178048031/16777200) (190015767/17895680):=
  cover_leaf slice5_38can slice5_38can_valid (by unfold Priced;decide +kernel)
def slice5_39can:Plan:=⟨(190015767/17895680),(1425852257/134217600),2,13,8,4,9,10,0,165978165,11139471,634051137,10000000000,82954285715200,(3304427784367/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_39can_valid:Valid slice5_39can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_39can_cover:Covers 8 4 9 10 0 (190015767/17895680) (1425852257/134217600):=
  cover_leaf slice5_39can slice5_39can_valid (by unfold Priced;decide +kernel)
def slice5_40can:Plan:=⟨(1425852257/134217600),(2853172523/268435200),2,13,8,4,9,10,0,165966695,11145206,634051137,10000000000,82954285715200,(3304278272917/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_40can_valid:Valid slice5_40can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_40can_cover:Covers 8 4 9 10 0 (1425852257/134217600) (2853172523/268435200):=
  cover_leaf slice5_40can slice5_40can_valid (by unfold Priced;decide +kernel)
def slice5_41can:Plan:=⟨(2853172523/268435200),(237886711/22369600),2,13,8,4,9,10,0,165955227,11150940,634051137,10000000000,82954285715200,(3304128787537/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_41can_valid:Valid slice5_41can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_41can_cover:Covers 8 4 9 10 0 (2853172523/268435200) (237886711/22369600):=
  cover_leaf slice5_41can slice5_41can_valid (by unfold Priced;decide +kernel)
def slice5_42can:Plan:=⟨(237886711/22369600),(259646231/24403200),2,13,8,4,9,10,0,165943759,11156674,634051137,100000000000,829542857152000,(3303979302157/265940322012364800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem slice5_42can_valid:Valid slice5_42can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_42can_cover:Covers 8 4 9 10 0 (237886711/22369600) (259646231/24403200):=
  cover_leaf slice5_42can slice5_42can_valid (by unfold Priced;decide +kernel)
def slice5_43can:Plan:=⟨(259646231/24403200),(1904561697/178956800),2,13,8,4,9,10,0,165938023,11159542,634051137,10000000000,82954285715200,(3303904533397/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_43can_valid:Valid slice5_43can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_43can_cover:Covers 8 4 9 10 0 (259646231/24403200) (1904561697/178956800):=
  cover_leaf slice5_43can slice5_43can_valid (by unfold Priced;decide +kernel)
def slice5_44can:Plan:=⟨(1904561697/178956800),(57151531/5368704),2,13,8,4,9,10,0,165932289,11162409,634051137,10000000000,82954285715200,(3303829790707/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_44can_valid:Valid slice5_44can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_44can_cover:Covers 8 4 9 10 0 (1904561697/178956800) (57151531/5368704):=
  cover_leaf slice5_44can slice5_44can_valid (by unfold Priced;decide +kernel)
def slice5_45can:Plan:=⟨(57151531/5368704),(5716621109/536870400),2,13,8,4,9,10,0,165926555,11165276,634051137,10000000000,82954285715200,(3303755048017/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_45can_valid:Valid slice5_45can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_45can_cover:Covers 8 4 9 10 0 (57151531/5368704) (5716621109/536870400):=
  cover_leaf slice5_45can slice5_45can_valid (by unfold Priced;decide +kernel)
def slice5_46can:Plan:=⟨(5716621109/536870400),(953014853/89478400),2,13,8,4,9,10,0,165920821,11168143,634051137,10000000000,82954285715200,(3303680305327/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_46can_valid:Valid slice5_46can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_46can_cover:Covers 8 4 9 10 0 (5716621109/536870400) (953014853/89478400):=
  cover_leaf slice5_46can slice5_46can_valid (by unfold Priced;decide +kernel)
def slice5_47can:Plan:=⟨(953014853/89478400),(5719557127/536870400),2,13,8,4,9,10,0,165915085,11171011,634051137,10000000000,82954285715200,(3303605536567/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_47can_valid:Valid slice5_47can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_47can_cover:Covers 8 4 9 10 0 (953014853/89478400) (5719557127/536870400):=
  cover_leaf slice5_47can slice5_47can_valid (by unfold Priced;decide +kernel)
def slice5_48can:Plan:=⟨(5719557127/536870400),(357564071/33554400),2,13,8,4,9,10,0,165909351,11173878,634051137,10000000000,82954285715200,(3303530793877/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_48can_valid:Valid slice5_48can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_48can_cover:Covers 8 4 9 10 0 (5719557127/536870400) (357564071/33554400):=
  cover_leaf slice5_48can slice5_48can_valid (by unfold Priced;decide +kernel)
def slice5_49can:Plan:=⟨(357564071/33554400),(381499543/35791360),2,13,8,4,9,10,0,165903617,11176745,634051137,10000000000,82954285715200,(3303456051187/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_49can_valid:Valid slice5_49can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_49can_cover:Covers 8 4 9 10 0 (357564071/33554400) (381499543/35791360):=
  cover_leaf slice5_49can slice5_49can_valid (by unfold Priced;decide +kernel)
def slice5_50can:Plan:=⟨(381499543/35791360),(2861980577/268435200),2,13,8,4,9,10,0,165897883,11179612,634051137,10000000000,82954285715200,(3303381308497/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_50can_valid:Valid slice5_50can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_50can_cover:Covers 8 4 9 10 0 (381499543/35791360) (2861980577/268435200):=
  cover_leaf slice5_50can slice5_50can_valid (by unfold Priced;decide +kernel)
def slice5_51can:Plan:=⟨(2861980577/268435200),(5725429163/536870400),2,13,8,4,9,10,0,165892149,11182479,634051137,10000000000,82954285715200,(3303306565807/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_51can_valid:Valid slice5_51can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_51can_cover:Covers 8 4 9 10 0 (2861980577/268435200) (5725429163/536870400):=
  cover_leaf slice5_51can slice5_51can_valid (by unfold Priced;decide +kernel)
def slice5_52can:Plan:=⟨(5725429163/536870400),(477241431/44739200),2,13,8,4,9,10,0,165886413,11185347,634051137,10000000000,82954285715200,(3303231797047/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_52can_valid:Valid slice5_52can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_52can_cover:Covers 8 4 9 10 0 (5725429163/536870400) (477241431/44739200):=
  cover_leaf slice5_52can slice5_52can_valid (by unfold Priced;decide +kernel)
def slice5_53can:Plan:=⟨(477241431/44739200),(520760471/48806400),2,13,8,4,9,10,0,165880679,11188214,634051137,10000000000,82954285715200,(3303157054357/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_53can_valid:Valid slice5_53can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_53can_cover:Covers 8 4 9 10 0 (477241431/44739200) (520760471/48806400):=
  cover_leaf slice5_53can slice5_53can_valid (by unfold Priced;decide +kernel)
def slice5_54can:Plan:=⟨(520760471/48806400),(572983319/53687040),2,13,8,4,9,10,0,165874945,11191081,634051137,10000000000,82954285715200,(3303082311667/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_54can_valid:Valid slice5_54can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_54can_cover:Covers 8 4 9 10 0 (520760471/48806400) (572983319/53687040):=
  cover_leaf slice5_54can slice5_54can_valid (by unfold Priced;decide +kernel)
def slice5_55can:Plan:=⟨(572983319/53687040),(1910433733/178956800),2,13,8,4,9,10,0,165869211,11193948,634051137,10000000000,82954285715200,(3303007568977/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_55can_valid:Valid slice5_55can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_55can_cover:Covers 8 4 9 10 0 (572983319/53687040) (1910433733/178956800):=
  cover_leaf slice5_55can slice5_55can_valid (by unfold Priced;decide +kernel)
def slice5_56can:Plan:=⟨(1910433733/178956800),(716596151/67108800),2,13,8,4,9,10,0,165863477,11196815,634051137,10000000000,82954285715200,(3302932826287/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_56can_valid:Valid slice5_56can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_56can_cover:Covers 8 4 9 10 0 (1910433733/178956800) (716596151/67108800):=
  cover_leaf slice5_56can slice5_56can_valid (by unfold Priced;decide +kernel)
def slice5_57can:Plan:=⟨(716596151/67108800),(5734237217/536870400),2,13,8,4,9,10,0,165857741,11199683,634051137,10000000000,82954285715200,(3302858057527/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_57can_valid:Valid slice5_57can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_57can_cover:Covers 8 4 9 10 0 (716596151/67108800) (5734237217/536870400):=
  cover_leaf slice5_57can slice5_57can_valid (by unfold Priced;decide +kernel)
def slice5_58can:Plan:=⟨(5734237217/536870400),(11469942443/1073740800),2,13,8,4,9,10,0,165854875,11201116,634051137,10000000000,82954285715200,(3302820699217/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_58can_valid:Valid slice5_58can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_58can_cover:Covers 8 4 9 10 0 (5734237217/536870400) (11469942443/1073740800):=
  cover_leaf slice5_58can slice5_58can_valid (by unfold Priced;decide +kernel)
def slice5_59can:Plan:=⟨(11469942443/1073740800),(955950871/89478400),2,13,8,4,9,10,0,165852007,11202550,634051137,10000000000,82954285715200,(3302783314837/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_59can_valid:Valid slice5_59can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_59can_cover:Covers 8 4 9 10 0 (11469942443/1073740800) (955950871/89478400):=
  cover_leaf slice5_59can slice5_59can_valid (by unfold Priced;decide +kernel)
def slice5_60can:Plan:=⟨(955950871/89478400),(1042988951/97612800),2,13,8,4,9,10,0,165849141,11203983,634051137,10000000000,82954285715200,(3302745956527/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_60can_valid:Valid slice5_60can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_60can_cover:Covers 8 4 9 10 0 (955950871/89478400) (1042988951/97612800):=
  cover_leaf slice5_60can slice5_60can_valid (by unfold Priced;decide +kernel)
def slice5_61can:Plan:=⟨(1042988951/97612800),(1147434647/107374080),2,13,8,4,9,10,0,165846273,11205417,634051137,10000000000,82954285715200,(3302708572147/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_61can_valid:Valid slice5_61can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_61can_cover:Covers 8 4 9 10 0 (1042988951/97612800) (1147434647/107374080):=
  cover_leaf slice5_61can slice5_61can_valid (by unfold Priced;decide +kernel)
def slice5_62can:Plan:=⟨(1147434647/107374080),(3825271493/357913600),2,13,8,4,9,10,0,165843405,11206851,634051137,10000000000,82954285715200,(3302671187767/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_62can_valid:Valid slice5_62can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_62can_cover:Covers 8 4 9 10 0 (1147434647/107374080) (3825271493/357913600):=
  cover_leaf slice5_62can slice5_62can_valid (by unfold Priced;decide +kernel)
def slice5_63can:Plan:=⟨(3825271493/357913600),(1434660311/134217600),2,13,8,4,9,10,0,165840539,11208284,634051137,10000000000,82954285715200,(3302633829457/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_63can_valid:Valid slice5_63can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_63can_cover:Covers 8 4 9 10 0 (3825271493/357913600) (1434660311/134217600):=
  cover_leaf slice5_63can slice5_63can_valid (by unfold Priced;decide +kernel)
def slice5_64can:Plan:=⟨(1434660311/134217600),(11478750497/1073740800),2,13,8,4,9,10,0,165837671,11209718,634051137,10000000000,82954285715200,(3302596445077/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_64can_valid:Valid slice5_64can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_64can_cover:Covers 8 4 9 10 0 (1434660311/134217600) (11478750497/1073740800):=
  cover_leaf slice5_64can slice5_64can_valid (by unfold Priced;decide +kernel)
def slice5_65can:Plan:=⟨(11478750497/1073740800),(1913369751/178956800),2,13,8,4,9,10,0,165834805,11211151,634051137,10000000000,82954285715200,(3302559086767/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_65can_valid:Valid slice5_65can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_65can_cover:Covers 8 4 9 10 0 (11478750497/1073740800) (1913369751/178956800):=
  cover_leaf slice5_65can slice5_65can_valid (by unfold Priced;decide +kernel)
def slice5_66can:Plan:=⟨(1913369751/178956800),(2296337303/214748160),2,13,8,4,9,10,0,165831937,11212585,634051137,10000000000,82954285715200,(3302521702387/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_66can_valid:Valid slice5_66can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_66can_cover:Covers 8 4 9 10 0 (1913369751/178956800) (2296337303/214748160):=
  cover_leaf slice5_66can slice5_66can_valid (by unfold Priced;decide +kernel)
def slice5_67can:Plan:=⟨(2296337303/214748160),(2870788631/268435200),2,13,8,4,9,10,0,165829069,11214019,634051137,10000000000,82954285715200,(3302484318007/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_67can_valid:Valid slice5_67can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_67can_cover:Covers 8 4 9 10 0 (2296337303/214748160) (2870788631/268435200):=
  cover_leaf slice5_67can slice5_67can_valid (by unfold Priced;decide +kernel)
def slice5_68can:Plan:=⟨(2870788631/268435200),(3828207511/357913600),2,13,8,4,9,10,0,165826203,11215452,634051137,10000000000,82954285715200,(3302446959697/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_68can_valid:Valid slice5_68can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_68can_cover:Covers 8 4 9 10 0 (2870788631/268435200) (3828207511/357913600):=
  cover_leaf slice5_68can slice5_68can_valid (by unfold Priced;decide +kernel)
def slice5_69can:Plan:=⟨(3828207511/357913600),(5743045271/536870400),2,13,8,4,9,10,0,165823335,11216886,634051137,10000000000,82954285715200,(3302409575317/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_69can_valid:Valid slice5_69can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_69can_cover:Covers 8 4 9 10 0 (3828207511/357913600) (5743045271/536870400):=
  cover_leaf slice5_69can slice5_69can_valid (by unfold Priced;decide +kernel)
def slice5_70can:Plan:=⟨(5743045271/536870400),(11487558551/1073740800),2,13,8,4,9,10,0,165820469,11218319,634051137,10000000000,82954285715200,(3302372217007/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_70can_valid:Valid slice5_70can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_70can_cover:Covers 8 4 9 10 0 (5743045271/536870400) (11487558551/1073740800):=
  cover_leaf slice5_70can slice5_70can_valid (by unfold Priced;decide +kernel)
def slice5_71can:Plan:=⟨(11487558551/1073740800),(107/10),2,13,8,4,9,10,0,165817601,11219753,634051137,10000000000,82954285715200,(3302334832627/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_71can_valid:Valid slice5_71can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_71can_cover:Covers 8 4 9 10 0 (11487558551/1073740800) (107/10):=
  cover_leaf slice5_71can slice5_71can_valid (by unfold Priced;decide +kernel)
theorem cover5:Covers 8 4 9 10 0 (10485748/1048575) (107/10):=(join (join (join (join (join (join slice5_0can_cover slice5_1can_cover) (join slice5_2can_cover slice5_3can_cover)) (join (join slice5_4can_cover slice5_5can_cover) (join slice5_6can_cover (join slice5_7can_cover slice5_8can_cover)))) (join (join (join slice5_9can_cover slice5_10can_cover) (join slice5_11can_cover slice5_12can_cover)) (join (join slice5_13can_cover slice5_14can_cover) (join slice5_15can_cover (join slice5_16can_cover slice5_17can_cover))))) (join (join (join (join slice5_18can_cover slice5_19can_cover) (join slice5_20can_cover slice5_21can_cover)) (join (join slice5_22can_cover slice5_23can_cover) (join slice5_24can_cover (join slice5_25can_cover slice5_26can_cover)))) (join (join (join slice5_27can_cover slice5_28can_cover) (join slice5_29can_cover slice5_30can_cover)) (join (join slice5_31can_cover slice5_32can_cover) (join slice5_33can_cover (join slice5_34can_cover slice5_35can_cover)))))) (join (join (join (join (join slice5_36can_cover slice5_37can_cover) (join slice5_38can_cover slice5_39can_cover)) (join (join slice5_40can_cover slice5_41can_cover) (join slice5_42can_cover (join slice5_43can_cover slice5_44can_cover)))) (join (join (join slice5_45can_cover slice5_46can_cover) (join slice5_47can_cover slice5_48can_cover)) (join (join slice5_49can_cover slice5_50can_cover) (join slice5_51can_cover (join slice5_52can_cover slice5_53can_cover))))) (join (join (join (join slice5_54can_cover slice5_55can_cover) (join slice5_56can_cover slice5_57can_cover)) (join (join slice5_58can_cover slice5_59can_cover) (join slice5_60can_cover (join slice5_61can_cover slice5_62can_cover)))) (join (join (join slice5_63can_cover slice5_64can_cover) (join slice5_65can_cover slice5_66can_cover)) (join (join slice5_67can_cover slice5_68can_cover) (join slice5_69can_cover (join slice5_70can_cover slice5_71can_cover)))))))
def slice6_0can:Plan:=⟨(9437173/1048575),(25515321/2796200),2,5,6,4,8,9,0,121841895,9568246,845035487,10000000000,45762307764800,(3083990949747/708867144653209600),⟨692307692,0,173076923,0,830113636,1883493230,0,19230769⟩⟩
theorem slice6_0can_valid:Valid slice6_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_0can_cover:Covers 6 4 8 9 0 (9437173/1048575) (25515321/2796200):=
  cover_leaf slice6_0can slice6_0can_valid (by unfold Priced;decide +kernel)
def slice6_1can:Plan:=⟨(25515321/2796200),(30828101/3355440),2,7,6,4,8,9,0,133530503,9633782,782641155,10000000000,53865384609600,(95526012557/16413174634905600),⟨865384615,0,216346154,0,701596154,701596154,0,24038462⟩⟩
theorem slice6_1can_valid:Valid slice6_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_1can_cover:Covers 6 4 8 9 0 (25515321/2796200) (30828101/3355440):=
  cover_leaf slice6_1can slice6_1can_valid (by unfold Priced;decide +kernel)
def slice6_2can:Plan:=⟨(30828101/3355440),(103109863/11184800),2,9,6,4,8,9,0,145284647,9666550,731012601,100000000000,626084615515200,(9333538771159/1226435630569881600),⟨10384615385,0,2596153846,0,4951510989,4951510989,0,288461538⟩⟩
theorem slice6_2can_valid:Valid slice6_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_2can_cover:Covers 6 4 8 9 0 (30828101/3355440) (103109863/11184800):=
  cover_leaf slice6_2can slice6_2can_valid (by unfold Priced;decide +kernel)
def slice6_3can:Plan:=⟨(103109863/11184800),(38797271/4194300),2,9,6,4,8,9,0,145219111,9699318,731012601,100000000000,626084615515200,(9330938630359/1226435630569881600),⟨10384615385,0,2596153846,0,4951510989,4951510989,0,288461538⟩⟩
theorem slice6_3can_valid:Valid slice6_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_3can_cover:Covers 6 4 8 9 0 (103109863/11184800) (38797271/4194300):=
  cover_leaf slice6_3can slice6_3can_valid (by unfold Priced;decide +kernel)
def slice6_4can:Plan:=⟨(38797271/4194300),(311426747/33554400),2,11,6,4,8,9,0,156973255,9732086,683850447,100000000000,719915384609600,(642969374189/65560609491517440),⟨12115384615,0,3028846154,0,3193090340,3193090340,0,336538462⟩⟩
theorem slice6_4can_valid:Valid slice6_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_4can_cover:Covers 6 4 8 9 0 (38797271/4194300) (311426747/33554400):=
  cover_leaf slice6_4can slice6_4can_valid (by unfold Priced;decide +kernel)
def slice6_5can:Plan:=⟨(311426747/33554400),(52079221/5592400),2,11,6,4,8,9,0,156907719,9764854,683850447,100000000000,719915384609600,(2499762137071/254957925800345600),⟨12115384615,0,3028846154,0,3193090340,3193090340,0,336538462⟩⟩
theorem slice6_5can_valid:Valid slice6_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_5can_cover:Covers 6 4 8 9 0 (311426747/33554400) (52079221/5592400):=
  cover_leaf slice6_5can slice6_5can_valid (by unfold Priced;decide +kernel)
def slice6_6can:Plan:=⟨(52079221/5592400),(62704781/6710880),2,10,6,4,8,9,0,150932341,9797623,705622845,10000000000,67220000000000,(341456751181/39461289616998400),⟨1125000000,0,281250000,0,404647436,404647436,0,31250000⟩⟩
theorem slice6_6can_valid:Valid slice6_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_6can_cover:Covers 6 4 8 9 0 (52079221/5592400) (62704781/6710880):=
  cover_leaf slice6_6can slice6_6can_valid (by unfold Priced;decide +kernel)
def slice6_7can:Plan:=⟨(62704781/6710880),(78643121/8388600),2,10,6,4,8,9,0,150866805,9830391,705622845,100000000000,672200000000000,(5120454892163/591919344254976000),⟨11250000000,0,2812500000,0,4046474359,4046474359,0,312500000⟩⟩
theorem slice6_7can_valid:Valid slice6_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_7can_cover:Covers 6 4 8 9 0 (62704781/6710880) (78643121/8388600):=
  cover_leaf slice6_7can slice6_7can_valid (by unfold Priced;decide +kernel)
def slice6_8can:Plan:=⟨(78643121/8388600),(105207021/11184800),2,11,6,4,8,9,0,156711109,9863159,681937577,10000000000,71991538512000,(1404978278719/143012675348070400),⟨1211538462,0,302884615,0,319309034,319309034,0,33653846⟩⟩
theorem slice6_8can_valid:Valid slice6_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_8can_cover:Covers 6 4 8 9 0 (78643121/8388600) (105207021/11184800):=
  cover_leaf slice6_8can slice6_8can_valid (by unfold Priced;decide +kernel)
def slice6_9can:Plan:=⟨(105207021/11184800),(158334821/16777200),2,11,6,4,8,9,0,156645573,9895927,681937577,100000000000,719915384609600,(1404598974783/143012675348070400),⟨12115384615,0,3028846154,0,3193090340,3193090340,0,336538462⟩⟩
theorem slice6_9can_valid:Valid slice6_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_9can_cover:Covers 6 4 8 9 0 (105207021/11184800) (158334821/16777200):=
  cover_leaf slice6_9can slice6_9can_valid (by unfold Priced;decide +kernel)
def slice6_10can:Plan:=⟨(158334821/16777200),(317718221/33554400),2,12,6,4,8,9,0,162489877,9928695,661581207,100000000000,771630769228800,(1753203113131/158564154448281600),⟨16567725753,847826087,3506061873,0,2658235786,2658235786,0,295359532⟩⟩
theorem slice6_10can_valid:Valid slice6_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_10can_cover:Covers 6 4 8 9 0 (158334821/16777200) (317718221/33554400):=
  cover_leaf slice6_10can slice6_10can_valid (by unfold Priced;decide +kernel)
def slice6_11can:Plan:=⟨(317718221/33554400),(3183767281/335544000),2,11,6,4,8,9,0,156538881,9949273,681937577,10000000000,71991538512000,(11231851771953/1144101402784563200),⟨1211538462,0,302884615,0,319309034,319309034,0,33653846⟩⟩
theorem slice6_11can_valid:Valid slice6_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_11can_cover:Covers 6 4 8 9 0 (317718221/33554400) (3183767281/335544000):=
  cover_leaf slice6_11can slice6_11can_valid (by unfold Priced;decide +kernel)
def slice6_12can:Plan:=⟨(3183767281/335544000),(2377/250),2,11,6,4,8,9,0,156497723,9969852,681937577,10000000000,71991538512000,(22459892169053/2288202805569126400),⟨1211538462,0,302884615,0,319309034,319309034,0,33653846⟩⟩
theorem slice6_12can_valid:Valid slice6_12can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_12can_cover:Covers 6 4 8 9 0 (3183767281/335544000) (2377/250):=
  cover_leaf slice6_12can slice6_12can_valid (by unfold Priced;decide +kernel)
theorem cover6:Covers 6 4 8 9 0 (9437173/1048575) (2377/250):=(join (join (join slice6_0can_cover (join slice6_1can_cover slice6_2can_cover)) (join slice6_3can_cover (join slice6_4can_cover slice6_5can_cover))) (join (join slice6_6can_cover (join slice6_7can_cover slice6_8can_cover)) (join (join slice6_9can_cover slice6_10can_cover) (join slice6_11can_cover slice6_12can_cover))))
def slice7_0can:Plan:=⟨(8388598/1048575),(135266147/16777200),2,5,6,4,6,8,0,124070117,8454135,856916489,100000000000,454033333376000,(626014534627/143766730299146240),⟨12656250000,1531250000,3197916667,0,17924383073,0,9377604167,208333333⟩⟩
theorem slice7_0can_valid:Valid slice7_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_0can_cover:Covers 6 4 6 8 0 (8388598/1048575) (135266147/16777200):=
  cover_leaf slice7_0can slice7_0can_valid (by unfold Priced;decide +kernel)
def slice7_1can:Plan:=⟨(135266147/16777200),(22719121/2796200),2,5,6,4,6,8,0,123939045,8519671,856916489,100000000000,454033333376000,(125127121095/28753346059829248),⟨5000000000,0,1666666667,0,9377604167,0,9377604167,208333333⟩⟩
theorem slice7_1can_valid:Valid slice7_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_1can_cover:Covers 6 4 6 8 0 (135266147/16777200) (22719121/2796200):=
  cover_leaf slice7_1can slice7_1can_valid (by unfold Priced;decide +kernel)
def slice7_2can:Plan:=⟨(22719121/2796200),(24879821/3050400),2,9,6,4,6,8,0,147512869,8552439,739886815,100000000000,620700000000000,(2366189164241/310331022770176000),⟨7500000000,0,2500000000,0,4789930556,0,4789930556,312500000⟩⟩
theorem slice7_2can_valid:Valid slice7_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_2can_cover:Covers 6 4 6 8 0 (22719121/2796200) (24879821/3050400):=
  cover_leaf slice7_2can slice7_2can_valid (by unfold Priced;decide +kernel)
def slice7_3can:Plan:=⟨(24879821/3050400),(27472661/3355440),2,9,6,4,6,8,0,147447333,8585207,739886815,100000000000,620700000000000,(2365519959761/310331022770176000),⟨7500000000,0,2500000000,0,4789930556,0,4789930556,312500000⟩⟩
theorem slice7_3can_valid:Valid slice7_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_3can_cover:Covers 6 4 6 8 0 (24879821/3050400) (27472661/3355440):=
  cover_leaf slice7_3can slice7_3can_valid (by unfold Priced;decide +kernel)
def slice7_4can:Plan:=⟨(27472661/3355440),(91925063/11184800),2,9,6,4,6,8,0,147381797,8617975,739886815,100000000000,620700000000000,(2364850755281/310331022770176000),⟨7500000000,0,2500000000,0,2289930556,0,4789930556,312500000⟩⟩
theorem slice7_4can_valid:Valid slice7_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_4can_cover:Covers 6 4 6 8 0 (27472661/3355440) (91925063/11184800):=
  cover_leaf slice7_4can slice7_4can_valid (by unfold Priced;decide +kernel)
def slice7_5can:Plan:=⟨(91925063/11184800),(34602971/4194300),2,9,6,4,6,8,0,147316261,8650743,739886815,100000000000,620700000000000,(2364181550801/310331022770176000),⟨7500000000,0,2500000000,0,4789930556,0,4789930556,312500000⟩⟩
theorem slice7_5can_valid:Valid slice7_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_5can_cover:Covers 6 4 6 8 0 (91925063/11184800) (34602971/4194300):=
  cover_leaf slice7_5can slice7_5can_valid (by unfold Priced;decide +kernel)
def slice7_6can:Plan:=⟨(34602971/4194300),(277872347/33554400),2,11,6,4,6,8,0,159070405,8683511,691610461,100000000000,708966666939200,(11399010891861/1160329809205657600),⟨0,0,0,0,160511364,2916666667,160511364,364583333⟩⟩
theorem slice7_6can_valid:Valid slice7_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_6can_cover:Covers 6 4 6 8 0 (34602971/4194300) (277872347/33554400):=
  cover_leaf slice7_6can slice7_6can_valid (by unfold Priced;decide +kernel)
def slice7_7can:Plan:=⟨(277872347/33554400),(46486821/5592400),2,11,6,4,6,8,0,159004869,8716279,691610461,100000000000,708966666939200,(11395893672021/1160329809205657600),⟨0,0,0,0,160511364,2916666667,160511364,364583333⟩⟩
theorem slice7_7can_valid:Valid slice7_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_7can_cover:Covers 6 4 6 8 0 (277872347/33554400) (46486821/5592400):=
  cover_leaf slice7_7can slice7_7can_valid (by unfold Priced;decide +kernel)
def slice7_8can:Plan:=⟨(46486821/5592400),(55993901/6710880),2,11,6,4,6,8,0,158939331,8749048,691610461,10000000000,70896666990400,(11392776357051/1160329809205657600),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem slice7_8can_valid:Valid slice7_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_8can_cover:Covers 6 4 6 8 0 (46486821/5592400) (55993901/6710880):=
  cover_leaf slice7_8can slice7_8can_valid (by unfold Priced;decide +kernel)
def slice7_9can:Plan:=⟨(55993901/6710880),(70254521/8388600),2,11,6,4,6,8,0,158873795,8781816,689653994,10000000000,70896666990400,(11389659137211/1157047402260070400),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem slice7_9can_valid:Valid slice7_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_9can_cover:Covers 6 4 6 8 0 (55993901/6710880) (70254521/8388600):=
  cover_leaf slice7_9can slice7_9can_valid (by unfold Priced;decide +kernel)
def slice7_10can:Plan:=⟨(70254521/8388600),(141557621/16777200),2,11,6,4,6,8,0,158742723,8847352,689653994,10000000000,70896666990400,(11383424697531/1157047402260070400),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem slice7_10can_valid:Valid slice7_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_10can_cover:Covers 6 4 6 8 0 (70254521/8388600) (141557621/16777200):=
  cover_leaf slice7_10can slice7_10can_valid (by unfold Priced;decide +kernel)
def slice7_11can:Plan:=⟨(141557621/16777200),(17/2),2,11,6,4,6,8,0,158611651,8912888,689653994,10000000000,70896666990400,(11377190257851/1157047402260070400),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem slice7_11can_valid:Valid slice7_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_11can_cover:Covers 6 4 6 8 0 (141557621/16777200) (17/2):=
  cover_leaf slice7_11can slice7_11can_valid (by unfold Priced;decide +kernel)
theorem cover7:Covers 6 4 6 8 0 (8388598/1048575) (17/2):=(join (join (join slice7_0can_cover (join slice7_1can_cover slice7_2can_cover)) (join slice7_3can_cover (join slice7_4can_cover slice7_5can_cover))) (join (join slice7_6can_cover (join slice7_7can_cover slice7_8can_cover)) (join slice7_9can_cover (join slice7_10can_cover slice7_11can_cover))))
def slice8_0can:Plan:=⟨(8388598/1048575),(135266147/16777200),2,5,6,4,7,8,0,124070117,8454135,856916489,100000000000,454033333350400,(626014534627/143766730299146240),⟨12656250000,1531250000,3197916667,0,17924383073,17924383073,0,208333333⟩⟩
theorem slice8_0can_valid:Valid slice8_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice8_0can_cover:Covers 6 4 7 8 0 (8388598/1048575) (135266147/16777200):=
  cover_leaf slice8_0can slice8_0can_valid (by unfold Priced;decide +kernel)
def slice8_1can:Plan:=⟨(135266147/16777200),(22719121/2796200),2,5,6,4,7,8,0,123939045,8519671,856916489,100000000000,454033333376000,(125127121095/28753346059829248),⟨5000000000,0,1666666667,0,9377604167,9377604167,0,208333333⟩⟩
theorem slice8_1can_valid:Valid slice8_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice8_1can_cover:Covers 6 4 7 8 0 (135266147/16777200) (22719121/2796200):=
  cover_leaf slice8_1can slice8_1can_valid (by unfold Priced;decide +kernel)
def slice8_2can:Plan:=⟨(22719121/2796200),(24879821/3050400),2,9,6,4,7,8,0,147512869,8552439,739886815,100000000000,620700000000000,(2366189164241/310331022770176000),⟨7500000000,0,2500000000,0,4789930556,4789930556,0,312500000⟩⟩
theorem slice8_2can_valid:Valid slice8_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice8_2can_cover:Covers 6 4 7 8 0 (22719121/2796200) (24879821/3050400):=
  cover_leaf slice8_2can slice8_2can_valid (by unfold Priced;decide +kernel)
def slice8_3can:Plan:=⟨(24879821/3050400),(27472661/3355440),2,9,6,4,7,8,0,147447333,8585207,739886815,100000000000,620700000000000,(2365519959761/310331022770176000),⟨7500000000,0,2500000000,0,4789930556,4789930556,0,312500000⟩⟩
theorem slice8_3can_valid:Valid slice8_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice8_3can_cover:Covers 6 4 7 8 0 (24879821/3050400) (27472661/3355440):=
  cover_leaf slice8_3can slice8_3can_valid (by unfold Priced;decide +kernel)
def slice8_4can:Plan:=⟨(27472661/3355440),(91925063/11184800),2,9,6,4,7,8,0,147381797,8617975,739886815,100000000000,620700000000000,(2364850755281/310331022770176000),⟨7500000000,0,2500000000,0,4789930556,4789930556,0,312500000⟩⟩
theorem slice8_4can_valid:Valid slice8_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice8_4can_cover:Covers 6 4 7 8 0 (27472661/3355440) (91925063/11184800):=
  cover_leaf slice8_4can slice8_4can_valid (by unfold Priced;decide +kernel)
def slice8_5can:Plan:=⟨(91925063/11184800),(34602971/4194300),2,9,6,4,7,8,0,147316261,8650743,739886815,100000000000,620700000000000,(2364181550801/310331022770176000),⟨7500000000,0,2500000000,0,4789930556,4789930556,0,312500000⟩⟩
theorem slice8_5can_valid:Valid slice8_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice8_5can_cover:Covers 6 4 7 8 0 (91925063/11184800) (34602971/4194300):=
  cover_leaf slice8_5can slice8_5can_valid (by unfold Priced;decide +kernel)
def slice8_6can:Plan:=⟨(34602971/4194300),(277872347/33554400),2,11,6,4,7,8,0,159070405,8683511,691610461,100000000000,713633333465600,(11399010891861/1160329809205657600),⟨8750000000,0,2916666667,0,3077178030,3077178030,0,364583333⟩⟩
theorem slice8_6can_valid:Valid slice8_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice8_6can_cover:Covers 6 4 7 8 0 (34602971/4194300) (277872347/33554400):=
  cover_leaf slice8_6can slice8_6can_valid (by unfold Priced;decide +kernel)
def slice8_7can:Plan:=⟨(277872347/33554400),(46486821/5592400),2,11,6,4,7,8,0,159004869,8716279,691610461,100000000000,713633333465600,(11395893672021/1160329809205657600),⟨8750000000,0,2916666667,0,3077178030,3077178030,0,364583333⟩⟩
theorem slice8_7can_valid:Valid slice8_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice8_7can_cover:Covers 6 4 7 8 0 (277872347/33554400) (46486821/5592400):=
  cover_leaf slice8_7can slice8_7can_valid (by unfold Priced;decide +kernel)
def slice8_8can:Plan:=⟨(46486821/5592400),(55993901/6710880),2,11,6,4,7,8,0,158939331,8749048,691610461,100000000000,713633333465600,(11392776357051/1160329809205657600),⟨8750000000,0,2916666667,0,3077178030,3077178030,0,364583333⟩⟩
theorem slice8_8can_valid:Valid slice8_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice8_8can_cover:Covers 6 4 7 8 0 (46486821/5592400) (55993901/6710880):=
  cover_leaf slice8_8can slice8_8can_valid (by unfold Priced;decide +kernel)
def slice8_9can:Plan:=⟨(55993901/6710880),(70254521/8388600),2,11,6,4,7,8,0,158873795,8781816,689653994,100000000000,713633333465600,(11389659137211/1157047402260070400),⟨8750000000,0,2916666667,0,3077178030,3077178030,0,364583333⟩⟩
theorem slice8_9can_valid:Valid slice8_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice8_9can_cover:Covers 6 4 7 8 0 (55993901/6710880) (70254521/8388600):=
  cover_leaf slice8_9can slice8_9can_valid (by unfold Priced;decide +kernel)
def slice8_10can:Plan:=⟨(70254521/8388600),(94022221/11184800),2,11,6,4,7,8,0,158808259,8814584,689653994,100000000000,713633333465600,(11386541917371/1157047402260070400),⟨8750000000,0,2916666667,0,3077178030,3077178030,0,364583333⟩⟩
theorem slice8_10can_valid:Valid slice8_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice8_10can_cover:Covers 6 4 7 8 0 (70254521/8388600) (94022221/11184800):=
  cover_leaf slice8_10can slice8_10can_valid (by unfold Priced;decide +kernel)
def slice8_11can:Plan:=⟨(94022221/11184800),(141557621/16777200),2,11,6,4,7,8,0,158742723,8847352,689653994,100000000000,713633333465600,(11383424697531/1157047402260070400),⟨8750000000,0,2916666667,0,3077178030,3077178030,0,364583333⟩⟩
theorem slice8_11can_valid:Valid slice8_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice8_11can_cover:Covers 6 4 7 8 0 (94022221/11184800) (141557621/16777200):=
  cover_leaf slice8_11can slice8_11can_valid (by unfold Priced;decide +kernel)
def slice8_12can:Plan:=⟨(141557621/16777200),(284163821/33554400),2,11,6,4,7,8,0,158677187,8880120,689653994,100000000000,713633333465600,(11380307477691/1157047402260070400),⟨8750000000,0,2916666667,0,3077178030,3077178030,0,364583333⟩⟩
theorem slice8_12can_valid:Valid slice8_12can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice8_12can_cover:Covers 6 4 7 8 0 (141557621/16777200) (284163821/33554400):=
  cover_leaf slice8_12can slice8_12can_valid (by unfold Priced;decide +kernel)
def slice8_13can:Plan:=⟨(284163821/33554400),(17/2),2,11,6,4,7,8,0,158611651,8912888,689653994,100000000000,713633333465600,(11377190257851/1157047402260070400),⟨8750000000,0,2916666667,0,3077178030,3077178030,0,364583333⟩⟩
theorem slice8_13can_valid:Valid slice8_13can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice8_13can_cover:Covers 6 4 7 8 0 (284163821/33554400) (17/2):=
  cover_leaf slice8_13can slice8_13can_valid (by unfold Priced;decide +kernel)
theorem cover8:Covers 6 4 7 8 0 (8388598/1048575) (17/2):=(join (join (join slice8_0can_cover (join slice8_1can_cover slice8_2can_cover)) (join (join slice8_3can_cover slice8_4can_cover) (join slice8_5can_cover slice8_6can_cover))) (join (join slice8_7can_cover (join slice8_8can_cover slice8_9can_cover)) (join (join slice8_10can_cover slice8_11can_cover) (join slice8_12can_cover slice8_13can_cover))))
def slice9_0can:Plan:=⟨(12582898/1048575),(40894421/3355440),2,6,10,6,10,12,0,121329213,12779507,782641155,10000000000,50940000000000,(2639142294701/525221588316979200),⟨1153125000,128125000,128125000,0,1931240577,0,1209375000,0⟩⟩
theorem slice9_0can_valid:Valid slice9_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice9_0can_cover:Covers 10 6 10 12 0 (12582898/1048575) (40894421/3355440):=
  cover_leaf slice9_0can slice9_0can_valid (by unfold Priced;decide +kernel)
def slice9_1can:Plan:=⟨(40894421/3355440),(51380171/4194300),2,6,10,6,10,12,0,121198141,12845043,780136701,100000000000,509400000000000,(2637704303789/523540877688176640),⟨11531250000,1281250000,1281250000,0,12093750000,0,12093750000,0⟩⟩
theorem slice9_1can_valid:Valid slice9_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice9_1can_cover:Covers 10 6 10 12 0 (40894421/3355440) (51380171/4194300):=
  cover_leaf slice9_1can slice9_1can_valid (by unfold Priced;decide +kernel)
def slice9_2can:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,6,10,12,0,138796589,12910579,703586414,10000000000,64160000435200,(1121306825657/147552765529292800),⟨1607291667,153125000,198958333,0,595000000,0,640833333,3819444⟩⟩
theorem slice9_2can_valid:Valid slice9_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice9_2can_cover:Covers 10 6 10 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf slice9_2can slice9_2can_valid (by unfold Priced;decide +kernel)
def slice9_3can:Plan:=⟨(68856421/5592400),(82837421/6710880),2,10,10,6,10,12,0,144640891,12943348,681937577,10000000000,68859999996800,(2464775509029/286025350696140800),⟨1711458333,153125000,219791667,0,466727941,0,533394608,5555556⟩⟩
theorem slice9_3can_valid:Valid slice9_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice9_3can_cover:Covers 10 6 10 12 0 (68856421/5592400) (82837421/6710880):=
  cover_leaf slice9_3can slice9_3can_valid (by unfold Priced;decide +kernel)
def slice9_4can:Plan:=⟨(82837421/6710880),(103808921/8388600),2,10,10,6,10,12,0,144575355,12976116,681937577,10000000000,68859999996800,(2464135234597/286025350696140800),⟨1711458333,153125000,219791667,0,466727941,0,533394608,5555556⟩⟩
theorem slice9_4can_valid:Valid slice9_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice9_4can_cover:Covers 10 6 10 12 0 (82837421/6710880) (103808921/8388600):=
  cover_leaf slice9_4can slice9_4can_valid (by unfold Priced;decide +kernel)
def slice9_5can:Plan:=⟨(103808921/8388600),(138761421/11184800),2,11,10,6,10,12,0,150419659,13008884,659790728,100000000000,737200000000000,(47889698597/4897987415244800),⟨18156250000,1531250000,2406250000,0,3476973684,0,4351973684,72916667⟩⟩
theorem slice9_5can_valid:Valid slice9_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice9_5can_cover:Covers 10 6 10 12 0 (103808921/8388600) (138761421/11184800):=
  cover_leaf slice9_5can slice9_5can_valid (by unfold Priced;decide +kernel)
def slice9_6can:Plan:=⟨(138761421/11184800),(208666421/16777200),2,11,10,6,10,12,0,150354123,13041652,659790728,100000000000,737200000000000,(5410139565909/553472577922662400),⟨18156250000,1531250000,2406250000,0,3476973684,0,4351973684,72916667⟩⟩
theorem slice9_6can_valid:Valid slice9_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice9_6can_cover:Covers 10 6 10 12 0 (138761421/11184800) (208666421/16777200):=
  cover_leaf slice9_6can slice9_6can_valid (by unfold Priced;decide +kernel)
def slice9_7can:Plan:=⟨(208666421/16777200),(418381421/33554400),2,13,10,6,10,12,0,162108267,13074420,622714321,100000000000,839199999996800,(12916526775367/1044741266971033600),⟨20239583333,1531250000,2822916667,0,1277173913,0,2568840580,107638889⟩⟩
theorem slice9_7can_valid:Valid slice9_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice9_7can_cover:Covers 10 6 10 12 0 (208666421/16777200) (418381421/33554400):=
  cover_leaf slice9_7can slice9_7can_valid (by unfold Priced;decide +kernel)
def slice9_8can:Plan:=⟨(418381421/33554400),(25/2),2,13,10,6,10,12,0,162042731,13107188,621127786,100000000000,839199999996800,(12913282022471/1042079502932377600),⟨20239583333,1531250000,2822916667,0,1277173913,0,2568840580,107638889⟩⟩
theorem slice9_8can_valid:Valid slice9_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice9_8can_cover:Covers 10 6 10 12 0 (418381421/33554400) (25/2):=
  cover_leaf slice9_8can slice9_8can_valid (by unfold Priced;decide +kernel)
theorem cover9:Covers 10 6 10 12 0 (12582898/1048575) (25/2):=(join (join (join slice9_0can_cover slice9_1can_cover) (join slice9_2can_cover slice9_3can_cover)) (join (join slice9_4can_cover slice9_5can_cover) (join slice9_6can_cover (join slice9_7can_cover slice9_8can_cover))))
def slice10_0can:Plan:=⟨(12582898/1048575),(40894421/3355440),2,6,10,6,11,12,0,121329213,12779507,782641155,10000000000,50940000000000,(2639142294701/525221588316979200),⟨1153125000,128125000,128125000,0,1931240577,1931240577,0,0⟩⟩
theorem slice10_0can_valid:Valid slice10_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_0can_cover:Covers 10 6 11 12 0 (12582898/1048575) (40894421/3355440):=
  cover_leaf slice10_0can slice10_0can_valid (by unfold Priced;decide +kernel)
def slice10_1can:Plan:=⟨(40894421/3355440),(51380171/4194300),2,8,10,6,11,12,0,133017821,12845043,728827210,100000000000,596200000115200,(2030337234641/305692288221184000),⟨15031250000,1531250000,1781250000,0,7640625000,7640625000,0,20833333⟩⟩
theorem slice10_1can_valid:Valid slice10_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_1can_cover:Covers 10 6 11 12 0 (40894421/3355440) (51380171/4194300):=
  cover_leaf slice10_1can slice10_1can_valid (by unfold Priced;decide +kernel)
def slice10_2can:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,6,11,12,0,138796589,12910579,703586414,10000000000,64160000195200,(1121306825657/147552765529292800),⟨1607291667,153125000,198958333,0,640833333,640833333,0,3819444⟩⟩
theorem slice10_2can_valid:Valid slice10_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_2can_cover:Covers 10 6 11 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf slice10_2can slice10_2can_valid (by unfold Priced;decide +kernel)
def slice10_3can:Plan:=⟨(68856421/5592400),(82837421/6710880),2,10,10,6,11,12,0,144640891,12943348,681937577,10000000000,68859999996800,(2464775509029/286025350696140800),⟨1711458333,153125000,219791667,0,533394608,533394608,0,5555556⟩⟩
theorem slice10_3can_valid:Valid slice10_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_3can_cover:Covers 10 6 11 12 0 (68856421/5592400) (82837421/6710880):=
  cover_leaf slice10_3can slice10_3can_valid (by unfold Priced;decide +kernel)
def slice10_4can:Plan:=⟨(82837421/6710880),(103808921/8388600),2,10,10,6,11,12,0,144575355,12976116,681937577,10000000000,68859999996800,(2464135234597/286025350696140800),⟨1711458333,153125000,219791667,0,533394608,533394608,0,5555556⟩⟩
theorem slice10_4can_valid:Valid slice10_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_4can_cover:Covers 10 6 11 12 0 (82837421/6710880) (103808921/8388600):=
  cover_leaf slice10_4can slice10_4can_valid (by unfold Priced;decide +kernel)
def slice10_5can:Plan:=⟨(103808921/8388600),(138761421/11184800),2,11,10,6,11,12,0,150419659,13008884,659790728,100000000000,737200000000000,(47889698597/4897987415244800),⟨18156250000,1531250000,2406250000,0,4351973684,4351973684,0,72916667⟩⟩
theorem slice10_5can_valid:Valid slice10_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_5can_cover:Covers 10 6 11 12 0 (103808921/8388600) (138761421/11184800):=
  cover_leaf slice10_5can slice10_5can_valid (by unfold Priced;decide +kernel)
def slice10_6can:Plan:=⟨(138761421/11184800),(208666421/16777200),2,11,10,6,11,12,0,150354123,13041652,659790728,100000000000,737200000000000,(5410139565909/553472577922662400),⟨18156250000,1531250000,2406250000,0,4351973684,4351973684,0,72916667⟩⟩
theorem slice10_6can_valid:Valid slice10_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_6can_cover:Covers 10 6 11 12 0 (138761421/11184800) (208666421/16777200):=
  cover_leaf slice10_6can slice10_6can_valid (by unfold Priced;decide +kernel)
def slice10_7can:Plan:=⟨(208666421/16777200),(418381421/33554400),2,13,10,6,11,12,0,162108267,13074420,622714321,100000000000,839199999996800,(12916526775367/1044741266971033600),⟨20239583333,1531250000,2822916667,0,2568840580,2568840580,0,107638889⟩⟩
theorem slice10_7can_valid:Valid slice10_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_7can_cover:Covers 10 6 11 12 0 (208666421/16777200) (418381421/33554400):=
  cover_leaf slice10_7can slice10_7can_valid (by unfold Priced;decide +kernel)
def slice10_8can:Plan:=⟨(418381421/33554400),(25/2),2,13,10,6,11,12,0,162042731,13107188,621127786,100000000000,839199999996800,(12913282022471/1042079502932377600),⟨20239583333,1531250000,2822916667,0,2568840580,2568840580,0,107638889⟩⟩
theorem slice10_8can_valid:Valid slice10_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_8can_cover:Covers 10 6 11 12 0 (418381421/33554400) (25/2):=
  cover_leaf slice10_8can slice10_8can_valid (by unfold Priced;decide +kernel)
theorem cover10:Covers 10 6 11 12 0 (12582898/1048575) (25/2):=(join (join (join slice10_0can_cover slice10_1can_cover) (join slice10_2can_cover slice10_3can_cover)) (join (join slice10_4can_cover slice10_5can_cover) (join slice10_6can_cover (join slice10_7can_cover slice10_8can_cover))))
def slice11_0can:Plan:=⟨(12582898/1048575),(40894421/3355440),2,6,10,8,10,12,1,121329213,12779507,782641155,10000000000,50940000000000,(2639142294701/525221588316979200),⟨1153125000,128125000,128125000,0,1931240577,0,1209375000,0⟩⟩
theorem slice11_0can_valid:Valid slice11_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice11_0can_cover:Covers 10 8 10 12 1 (12582898/1048575) (40894421/3355440):=
  cover_leaf slice11_0can slice11_0can_valid (by unfold Priced;decide +kernel)
def slice11_1can:Plan:=⟨(40894421/3355440),(51380171/4194300),2,7,10,8,10,12,1,127107981,12845043,753609615,10000000000,54481578942400,(14678350281473/2528694258106368000),⟨251644737,0,83881579,0,732693713,16776316,816575292,8388158⟩⟩
theorem slice11_1can_valid:Valid slice11_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice11_1can_cover:Covers 10 8 10 12 1 (40894421/3355440) (51380171/4194300):=
  cover_leaf slice11_1can slice11_1can_valid (by unfold Priced;decide +kernel)
def slice11_2can:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,8,10,12,1,138796589,12910579,703586414,10000000000,63109473664000,(1121306825657/147552765529292800),⟨0,0,0,0,419210526,140131579,419210526,11677632⟩⟩
theorem slice11_2can_valid:Valid slice11_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice11_2can_cover:Covers 10 8 10 12 1 (51380171/4194300) (68856421/5592400):=
  cover_leaf slice11_2can slice11_2can_valid (by unfold Priced;decide +kernel)
def slice11_3can:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,8,10,12,1,138665515,12976116,703586414,10000000000,63109473664000,(4482850472249/590211062117171200),⟨0,0,0,0,419210526,140131579,419210526,11677632⟩⟩
theorem slice11_3can_valid:Valid slice11_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice11_3can_cover:Covers 10 8 10 12 1 (68856421/5592400) (103808921/8388600):=
  cover_leaf slice11_3can slice11_3can_valid (by unfold Priced;decide +kernel)
def slice11_4can:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,8,10,12,1,138534443,13041652,703586414,10000000000,63109473664000,(4480473678137/590211062117171200),⟨0,0,0,0,419210526,140131579,419210526,11677632⟩⟩
theorem slice11_4can_valid:Valid slice11_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice11_4can_cover:Covers 10 8 10 12 1 (103808921/8388600) (208666421/16777200):=
  cover_leaf slice11_4can slice11_4can_valid (by unfold Priced;decide +kernel)
def slice11_5can:Plan:=⟨(208666421/16777200),(25/2),2,10,10,8,10,12,1,144313211,13107188,680035377,100000000000,677305263409600,(2461574136869/285227510189260800),⟨0,0,0,0,2904895511,1598684211,2904895511,133223684⟩⟩
theorem slice11_5can_valid:Valid slice11_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice11_5can_cover:Covers 10 8 10 12 1 (208666421/16777200) (25/2):=
  cover_leaf slice11_5can slice11_5can_valid (by unfold Priced;decide +kernel)
theorem cover11:Covers 10 8 10 12 1 (12582898/1048575) (25/2):=(join (join slice11_0can_cover (join slice11_1can_cover slice11_2can_cover)) (join slice11_3can_cover (join slice11_4can_cover slice11_5can_cover)))
def slice12_0can:Plan:=⟨(12582898/1048575),(40894421/3355440),2,6,10,8,11,12,1,121329213,12779507,782641155,10000000000,50940000000000,(2639142294701/525221588316979200),⟨1153125000,128125000,128125000,0,1931240577,1931240577,0,0⟩⟩
theorem slice12_0can_valid:Valid slice12_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice12_0can_cover:Covers 10 8 11 12 1 (12582898/1048575) (40894421/3355440):=
  cover_leaf slice12_0can slice12_0can_valid (by unfold Priced;decide +kernel)
def slice12_1can:Plan:=⟨(40894421/3355440),(51380171/4194300),2,7,10,8,11,12,1,127107981,12845043,753609615,10000000000,55232000000000,(14678350281473/2528694258106368000),⟨1393125000,153750000,156875000,0,916406250,917031250,0,312500⟩⟩
theorem slice12_1can_valid:Valid slice12_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice12_1can_cover:Covers 10 8 11 12 1 (40894421/3355440) (51380171/4194300):=
  cover_leaf slice12_1can slice12_1can_valid (by unfold Priced;decide +kernel)
def slice12_2can:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,8,11,12,1,138796589,12910579,703586414,10000000000,63275555550400,(1121306825657/147552765529292800),⟨369791667,0,123263889,0,528634259,553287037,0,12326389⟩⟩
theorem slice12_2can_valid:Valid slice12_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice12_2can_cover:Covers 10 8 11 12 1 (51380171/4194300) (68856421/5592400):=
  cover_leaf slice12_2can slice12_2can_valid (by unfold Priced;decide +kernel)
def slice12_3can:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,8,11,12,1,138665515,12976116,703586414,10000000000,63275555550400,(4482850472249/590211062117171200),⟨369791667,0,123263889,0,528634259,553287037,0,12326389⟩⟩
theorem slice12_3can_valid:Valid slice12_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice12_3can_cover:Covers 10 8 11 12 1 (68856421/5592400) (103808921/8388600):=
  cover_leaf slice12_3can slice12_3can_valid (by unfold Priced;decide +kernel)
def slice12_4can:Plan:=⟨(103808921/8388600),(208666421/16777200),2,10,10,8,11,12,1,144444283,13041652,680035377,100000000000,679200000000000,(820951561911/95075836729753600),⟨4218750000,0,1406250000,0,4154411765,4435661765,0,140625000⟩⟩
theorem slice12_4can_valid:Valid slice12_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice12_4can_cover:Covers 10 8 11 12 1 (103808921/8388600) (208666421/16777200):=
  cover_leaf slice12_4can slice12_4can_valid (by unfold Priced;decide +kernel)
def slice12_5can:Plan:=⟨(208666421/16777200),(25/2),2,14,10,8,11,12,1,167952571,13107188,604194913,100000000000,888691538736000,(439714770217/31677214254694400),⟨17666105769,1549639423,2789423077,0,1239783654,1487740385,0,123978365⟩⟩
theorem slice12_5can_valid:Valid slice12_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice12_5can_cover:Covers 10 8 11 12 1 (208666421/16777200) (25/2):=
  cover_leaf slice12_5can slice12_5can_valid (by unfold Priced;decide +kernel)
theorem cover12:Covers 10 8 11 12 1 (12582898/1048575) (25/2):=(join (join slice12_0can_cover (join slice12_1can_cover slice12_2can_cover)) (join slice12_3can_cover (join slice12_4can_cover slice12_5can_cover)))
def slice13_0can:Plan:=⟨(12582898/1048575),(33903921/2796200),2,7,10,10,11,12,1,127370125,12713971,755946391,10000000000,54291000000000,(14694289292033/2536535177245491200),⟨63750000,0,63750000,0,724305556,2030084141,0,7968750⟩⟩
theorem slice13_0can_valid:Valid slice13_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice13_0can_cover:Covers 10 10 11 12 1 (12582898/1048575) (33903921/2796200):=
  cover_leaf slice13_0can slice13_0can_valid (by unfold Priced;decide +kernel)
def slice13_1can:Plan:=⟨(33903921/2796200),(51380171/4194300),2,9,10,10,11,12,1,138927661,12845043,705622845,10000000000,63031000000000,(224380204837/29595967212748800),⟨88750000,0,88750000,0,496750000,541125000,0,11093750⟩⟩
theorem slice13_1can_valid:Valid slice13_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice13_1can_cover:Covers 10 10 11 12 1 (33903921/2796200) (51380171/4194300):=
  cover_leaf slice13_1can slice13_1can_valid (by unfold Priced;decide +kernel)
def slice13_2can:Plan:=⟨(51380171/4194300),(68856421/5592400),2,11,10,10,11,12,1,150616269,12910579,661581207,100000000000,724110000000000,(1805241703577/184991513522995200),⟨1137500000,0,1137500000,0,2703289474,3272039474,0,142187500⟩⟩
theorem slice13_2can_valid:Valid slice13_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice13_2can_cover:Covers 10 10 11 12 1 (51380171/4194300) (68856421/5592400):=
  cover_leaf slice13_2can slice13_2can_valid (by unfold Priced;decide +kernel)
def slice13_3can:Plan:=⟨(68856421/5592400),(103808921/8388600),2,11,10,10,11,12,1,150485195,12976116,659790728,100000000000,724110000000000,(5412932317013/553472577922662400),⟨1137500000,0,1137500000,0,2703289474,3272039474,0,142187500⟩⟩
theorem slice13_3can_valid:Valid slice13_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice13_3can_cover:Covers 10 10 11 12 1 (68856421/5592400) (103808921/8388600):=
  cover_leaf slice13_3can slice13_3can_valid (by unfold Priced;decide +kernel)
def slice13_4can:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,10,11,12,1,138534443,13041652,703586414,10000000000,63031000000000,(4480473678137/590211062117171200),⟨88750000,0,88750000,0,496750000,541125000,0,11093750⟩⟩
theorem slice13_4can_valid:Valid slice13_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice13_4can_cover:Covers 10 10 11 12 1 (103808921/8388600) (208666421/16777200):=
  cover_leaf slice13_4can slice13_4can_valid (by unfold Priced;decide +kernel)
def slice13_5can:Plan:=⟨(208666421/16777200),(25/2),2,9,10,10,11,12,1,138403371,13107188,703586414,10000000000,63031000000000,(3575088043739/472168849693736960),⟨88750000,0,88750000,0,496750000,541125000,0,11093750⟩⟩
theorem slice13_5can_valid:Valid slice13_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice13_5can_cover:Covers 10 10 11 12 1 (208666421/16777200) (25/2):=
  cover_leaf slice13_5can slice13_5can_valid (by unfold Priced;decide +kernel)
theorem cover13:Covers 10 10 11 12 1 (12582898/1048575) (25/2):=(join (join slice13_0can_cover (join slice13_1can_cover slice13_2can_cover)) (join slice13_3can_cover (join slice13_4can_cover slice13_5can_cover)))
def slice14_0can:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,6,8,10,1,119744745,10616821,833479435,10000000000,46140624993600,(6082655279867/1398346451255296000),⟨1271679687,171289062,195507812,0,1178125000,36328125,1202343750,6054688⟩⟩
theorem slice14_0can_valid:Valid slice14_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice14_0can_cover:Covers 8 6 8 10 1 (10485748/1048575) (28311521/2796200):=
  cover_leaf slice14_0can slice14_0can_valid (by unfold Priced;decide +kernel)
def slice14_1can:Plan:=⟨(28311521/2796200),(34183541/3355440),2,9,8,6,8,10,1,143253033,10682357,722348739,10000000000,62826875457600,(2303460311231/302975020538265600),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem slice14_1can_valid:Valid slice14_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice14_1can_cover:Covers 8 6 8 10 1 (28311521/2796200) (34183541/3355440):=
  cover_leaf slice14_1can slice14_1can_valid (by unfold Priced;decide +kernel)
def slice14_2can:Plan:=⟨(34183541/3355440),(42991571/4194300),2,9,8,6,8,10,1,143121961,10747893,722348739,10000000000,62826875457600,(460439604467/60595004107653120),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem slice14_2can_valid:Valid slice14_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice14_2can_cover:Covers 8 6 8 10 1 (34183541/3355440) (42991571/4194300):=
  cover_leaf slice14_2can slice14_2can_valid (by unfold Priced;decide +kernel)
def slice14_3can:Plan:=⟨(42991571/4194300),(57671621/5592400),2,9,8,6,8,10,1,142990889,10813429,720214767,10000000000,62826875457600,(766978577813/100693322602905600),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem slice14_3can_valid:Valid slice14_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice14_3can_cover:Covers 8 6 8 10 1 (42991571/4194300) (57671621/5592400):=
  cover_leaf slice14_3can slice14_3can_valid (by unfold Priced;decide +kernel)
def slice14_4can:Plan:=⟨(57671621/5592400),(87031721/8388600),2,10,8,6,8,10,1,148769655,10878966,697547038,10000000000,67408124987200,(20218153063437/2340579465337241600),⟨1404101563,200585938,200585938,0,287828947,158203125,287828947,15820313⟩⟩
theorem slice14_4can_valid:Valid slice14_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice14_4can_cover:Covers 8 6 8 10 1 (57671621/5592400) (87031721/8388600):=
  cover_leaf slice14_4can slice14_4can_valid (by unfold Priced;decide +kernel)
def slice14_5can:Plan:=⟨(87031721/8388600),(175112021/16777200),2,10,8,6,8,10,1,148638583,10944502,695556888,100000000000,674081250000000,(6735765128879/777967210017587200),⟨14041015625,2005859375,2005859375,0,2878289474,1582031250,2878289474,158203125⟩⟩
theorem slice14_5can_valid:Valid slice14_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice14_5can_cover:Covers 8 6 8 10 1 (87031721/8388600) (175112021/16777200):=
  cover_leaf slice14_5can slice14_5can_valid (by unfold Priced;decide +kernel)
def slice14_6can:Plan:=⟨(175112021/16777200),(21/2),2,13,8,6,8,10,1,166237031,11010038,634051137,100000000000,821118750000000,(3307802102677/265940322012364800),⟨15271484375,2181640625,2181640625,0,0,2167968750,0,216796875⟩⟩
theorem slice14_6can_valid:Valid slice14_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice14_6can_cover:Covers 8 6 8 10 1 (175112021/16777200) (21/2):=
  cover_leaf slice14_6can slice14_6can_valid (by unfold Priced;decide +kernel)
theorem cover14:Covers 8 6 8 10 1 (10485748/1048575) (21/2):=(join (join slice14_0can_cover (join slice14_1can_cover slice14_2can_cover)) (join (join slice14_3can_cover slice14_4can_cover) (join slice14_5can_cover slice14_6can_cover)))
def slice15_0can:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,6,9,10,1,119744745,10616821,833479435,10000000000,46198749987200,(6082655279867/1398346451255296000),⟨1253515625,153125000,213671875,0,1178125000,1822555730,0,6054688⟩⟩
theorem slice15_0can_valid:Valid slice15_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_0can_cover:Covers 8 6 9 10 1 (10485748/1048575) (28311521/2796200):=
  cover_leaf slice15_0can slice15_0can_valid (by unfold Priced;decide +kernel)
def slice15_1can:Plan:=⟨(28311521/2796200),(34183541/3355440),2,5,8,6,9,10,1,119613673,10682357,833479435,10000000000,46198749987200,(5173720381/1190082086174720),⟨1253515625,153125000,213671875,0,1238671875,1238671875,0,6054688⟩⟩
theorem slice15_1can_valid:Valid slice15_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_1can_cover:Covers 8 6 9 10 1 (28311521/2796200) (34183541/3355440):=
  cover_leaf slice15_1can slice15_1can_valid (by unfold Priced;decide +kernel)
def slice15_2can:Plan:=⟨(34183541/3355440),(114294663/11184800),2,5,8,6,9,10,1,119548137,10715125,833479435,10000000000,46198749987200,(6077354531579/1398346451255296000),⟨1253515625,153125000,213671875,0,1238671875,1238671875,0,6054688⟩⟩
theorem slice15_2can_valid:Valid slice15_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_2can_cover:Covers 8 6 9 10 1 (34183541/3355440) (114294663/11184800):=
  cover_leaf slice15_2can slice15_2can_valid (by unfold Priced;decide +kernel)
def slice15_3can:Plan:=⟨(114294663/11184800),(42991571/4194300),2,7,8,6,9,10,1,131302281,10747893,772718595,100000000000,543037500000000,(3767455954769/648203338776576000),⟨13707031250,1531250000,2527343750,0,7712002841,7712002841,0,99609375⟩⟩
theorem slice15_3can_valid:Valid slice15_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_3can_cover:Covers 8 6 9 10 1 (114294663/11184800) (42991571/4194300):=
  cover_leaf slice15_3can slice15_3can_valid (by unfold Priced;decide +kernel)
def slice15_4can:Plan:=⟨(42991571/4194300),(344981147/33554400),2,11,8,6,9,10,1,154876105,10780661,676262639,10000000000,72433750240000,(22217712197581/2269160873446604800),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem slice15_4can_valid:Valid slice15_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_4can_cover:Covers 8 6 9 10 1 (42991571/4194300) (344981147/33554400):=
  cover_leaf slice15_4can slice15_4can_valid (by unfold Priced;decide +kernel)
def slice15_5can:Plan:=⟨(344981147/33554400),(57671621/5592400),2,11,8,6,9,10,1,154810569,10813429,676262639,10000000000,72433750240000,(4442361336617/453832174689320960),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem slice15_5can_valid:Valid slice15_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_5can_cover:Covers 8 6 9 10 1 (344981147/33554400) (57671621/5592400):=
  cover_leaf slice15_5can slice15_5can_valid (by unfold Priced;decide +kernel)
def slice15_6can:Plan:=⟨(57671621/5592400),(69415661/6710880),2,11,8,6,9,10,1,154745031,10846198,676262639,100000000000,724337500000000,(22205900988367/2269160873446604800),⟨16050781250,1531250000,3308593750,0,3549665179,3549665179,0,177734375⟩⟩
theorem slice15_6can_valid:Valid slice15_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_6can_cover:Covers 8 6 9 10 1 (57671621/5592400) (69415661/6710880):=
  cover_leaf slice15_6can slice15_6can_valid (by unfold Priced;decide +kernel)
def slice15_7can:Plan:=⟨(69415661/6710880),(87031721/8388600),2,11,8,6,9,10,1,154679495,10878966,674391924,100000000000,724337500000000,(22199995473871/2262883795520716800),⟨16050781250,1531250000,3308593750,0,3549665179,3549665179,0,177734375⟩⟩
theorem slice15_7can_valid:Valid slice15_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_7can_cover:Covers 8 6 9 10 1 (69415661/6710880) (87031721/8388600):=
  cover_leaf slice15_7can slice15_7can_valid (by unfold Priced;decide +kernel)
def slice15_8can:Plan:=⟨(87031721/8388600),(116391821/11184800),2,12,8,6,9,10,1,160523799,10911734,654476971,100000000000,773662500025600,(2430077271101/219606030189854720),⟨16636718750,1531250000,3503906250,0,2687144886,2687144886,0,197265625⟩⟩
theorem slice15_8can_valid:Valid slice15_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_8can_cover:Covers 8 6 9 10 1 (87031721/8388600) (116391821/11184800):=
  cover_leaf slice15_8can slice15_8can_valid (by unfold Priced;decide +kernel)
def slice15_9can:Plan:=⟨(116391821/11184800),(175112021/16777200),2,12,8,6,9,10,1,160458263,10944502,654476971,100000000000,773662500025600,(12147185233201/1098030150949273600),⟨16636718750,1531250000,3503906250,0,2687144886,2687144886,0,197265625⟩⟩
theorem slice15_9can_valid:Valid slice15_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_9can_cover:Covers 8 6 9 10 1 (116391821/11184800) (175112021/16777200):=
  cover_leaf slice15_9can slice15_9can_valid (by unfold Priced;decide +kernel)
def slice15_10can:Plan:=⟨(175112021/16777200),(351440393/33554400),2,11,8,6,9,10,1,154472401,10982513,674391924,10000000000,72433750240000,(22181334026437/2262883795520716800),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem slice15_10can_valid:Valid slice15_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_10can_cover:Covers 8 6 9 10 1 (175112021/16777200) (351440393/33554400):=
  cover_leaf slice15_10can slice15_10can_valid (by unfold Priced;decide +kernel)
def slice15_11can:Plan:=⟨(351440393/33554400),(1051/100),2,11,8,6,9,10,1,154396379,11020524,674391924,10000000000,72433750240000,(4434896721599/452576759104143360),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem slice15_11can_valid:Valid slice15_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_11can_cover:Covers 8 6 9 10 1 (351440393/33554400) (1051/100):=
  cover_leaf slice15_11can slice15_11can_valid (by unfold Priced;decide +kernel)
theorem cover15:Covers 8 6 9 10 1 (10485748/1048575) (1051/100):=(join (join (join slice15_0can_cover (join slice15_1can_cover slice15_2can_cover)) (join slice15_3can_cover (join slice15_4can_cover slice15_5can_cover))) (join (join slice15_6can_cover (join slice15_7can_cover slice15_8can_cover)) (join slice15_9can_cover (join slice15_10can_cover slice15_11can_cover))))
def slice16_0can:Plan:=⟨(6291448/1048575),(105770743/17318400),2,5,4,4,5,6,0,128170211,6404088,881709756,10000000000,44122000000000,(2147867012077/493087834190643200),⟨241875000,0,241875000,0,538636364,1908618391,0,40312500⟩⟩
theorem slice16_0can_valid:Valid slice16_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice16_0can_cover:Covers 4 4 5 6 0 (6291448/1048575) (105770743/17318400):=
  cover_leaf slice16_0can slice16_0can_valid (by unfold Priced;decide +kernel)
def slice16_1can:Plan:=⟨(105770743/17318400),(111218823/17895680),2,5,4,4,5,6,0,127944931,6516728,881709756,10000000000,44122000000000,(2145544600557/493087834190643200),⟨241875000,0,241875000,0,780511364,780511364,0,40312500⟩⟩
theorem slice16_1can_valid:Valid slice16_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice16_1can_cover:Covers 4 4 5 6 0 (105770743/17318400) (111218823/17895680):=
  cover_leaf slice16_1can slice16_1can_valid (by unfold Priced;decide +kernel)
def slice16_2can:Plan:=⟨(111218823/17895680),(3394236347/536870400),2,10,4,4,5,6,0,157268851,6629368,731012601,100000000000,649220000000000,(7109622588107/817623753713254400),⟨3356250000,0,3356250000,0,3356250000,3356250000,0,559375000⟩⟩
theorem slice16_2can_valid:Valid slice16_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice16_2can_cover:Covers 4 4 5 6 0 (111218823/17895680) (3394236347/536870400):=
  cover_leaf slice16_2can slice16_2can_valid (by unfold Priced;decide +kernel)
def slice16_3can:Plan:=⟨(3394236347/536870400),(862977001/134217600),2,9,4,4,5,6,0,151133731,6742008,755946391,10000000000,60442000028800,(606446608237/79266724288921600),⟨316875000,0,316875000,0,380690789,380690789,0,52812500⟩⟩
theorem slice16_3can_valid:Valid slice16_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice16_3can_cover:Covers 4 4 5 6 0 (3394236347/536870400) (862977001/134217600):=
  cover_leaf slice16_3can slice16_3can_valid (by unfold Priced;decide +kernel)
def slice16_4can:Plan:=⟨(862977001/134217600),(1169859887/178956800),2,9,4,4,5,6,0,150908451,6854648,753609615,10000000000,60442000028800,(4835688645277/632173564526592000),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem slice16_4can_valid:Valid slice16_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice16_4can_cover:Covers 4 4 5 6 0 (862977001/134217600) (1169859887/178956800):=
  cover_leaf slice16_4can slice16_4can_valid (by unfold Priced;decide +kernel)
def slice16_5can:Plan:=⟨(1169859887/178956800),(1783625659/268435200),2,9,4,4,5,6,0,150683171,6967288,753609615,10000000000,60442000028800,(1610296201439/210724521508864000),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem slice16_5can_valid:Valid slice16_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice16_5can_cover:Covers 4 4 5 6 0 (1169859887/178956800) (1783625659/268435200):=
  cover_leaf slice16_5can slice16_5can_valid (by unfold Priced;decide +kernel)
def slice16_6can:Plan:=⟨(1783625659/268435200),(144996919/21474816),2,9,4,4,5,6,0,150457891,7079928,753609615,10000000000,60442000028800,(4826088563357/632173564526592000),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem slice16_6can_valid:Valid slice16_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice16_6can_cover:Covers 4 4 5 6 0 (1783625659/268435200) (144996919/21474816):=
  cover_leaf slice16_6can slice16_6can_valid (by unfold Priced;decide +kernel)
def slice16_7can:Plan:=⟨(144996919/21474816),(151/16),0,5,4,4,5,6,0,118196799,9895927,859939125,10000000000,36194000000000,(34699982909/11271394099200000),⟨0,0,0,0,0,886875000,0,147812500⟩⟩
theorem slice16_7can_valid:Valid slice16_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice16_7can_cover:Covers 4 4 5 6 0 (144996919/21474816) (151/16):=
  cover_leaf slice16_7can slice16_7can_valid (by unfold Priced;decide +kernel)
theorem cover16:Covers 4 4 5 6 0 (6291448/1048575) (151/16):=(join (join (join slice16_0can_cover slice16_1can_cover) (join slice16_2can_cover slice16_3can_cover)) (join (join slice16_4can_cover slice16_5can_cover) (join slice16_6can_cover slice16_7can_cover)))
def slice17_0can:Plan:=⟨(12582898/1048575),(40894421/3355440),2,6,10,4,10,12,0,121329213,12779507,782641155,10000000000,50940000000000,(2639142294701/525221588316979200),⟨1153125000,128125000,128125000,0,1931240577,0,1209375000,0⟩⟩
theorem slice17_0can_valid:Valid slice17_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice17_0can_cover:Covers 10 4 10 12 0 (12582898/1048575) (40894421/3355440):=
  cover_leaf slice17_0can slice17_0can_valid (by unfold Priced;decide +kernel)
def slice17_1can:Plan:=⟨(40894421/3355440),(51380171/4194300),2,6,10,4,10,12,0,121198141,12845043,780136701,100000000000,509400000000000,(2637704303789/523540877688176640),⟨11531250000,1281250000,1281250000,0,12093750000,0,12093750000,0⟩⟩
theorem slice17_1can_valid:Valid slice17_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice17_1can_cover:Covers 10 4 10 12 0 (40894421/3355440) (51380171/4194300):=
  cover_leaf slice17_1can slice17_1can_valid (by unfold Priced;decide +kernel)
def slice17_2can:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,4,10,12,0,138796589,12910579,703586414,10000000000,64270000000000,(1121306825657/147552765529292800),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem slice17_2can_valid:Valid slice17_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice17_2can_cover:Covers 10 4 10 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf slice17_2can slice17_2can_valid (by unfold Priced;decide +kernel)
def slice17_3can:Plan:=⟨(68856421/5592400),(82837421/6710880),2,9,10,4,10,12,0,138731051,12943348,703586414,100000000000,642700000000000,(896807773861/118042212423434240),⟨17390625000,1531250000,2046875000,0,5950000000,0,6465625000,42968750⟩⟩
theorem slice17_3can_valid:Valid slice17_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice17_3can_cover:Covers 10 4 10 12 0 (68856421/5592400) (82837421/6710880):=
  cover_leaf slice17_3can slice17_3can_valid (by unfold Priced;decide +kernel)
def slice17_4can:Plan:=⟨(82837421/6710880),(103808921/8388600),2,9,10,4,10,12,0,138665515,12976116,703586414,100000000000,642700000000000,(4482850472249/590211062117171200),⟨17390625000,1531250000,2046875000,0,5950000000,0,6465625000,42968750⟩⟩
theorem slice17_4can_valid:Valid slice17_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice17_4can_cover:Covers 10 4 10 12 0 (82837421/6710880) (103808921/8388600):=
  cover_leaf slice17_4can slice17_4can_valid (by unfold Priced;decide +kernel)
def slice17_5can:Plan:=⟨(103808921/8388600),(138761421/11184800),2,9,10,4,10,12,0,138599979,13008884,703586414,10000000000,64270000000000,(4481662075193/590211062117171200),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem slice17_5can_valid:Valid slice17_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice17_5can_cover:Covers 10 4 10 12 0 (103808921/8388600) (138761421/11184800):=
  cover_leaf slice17_5can slice17_5can_valid (by unfold Priced;decide +kernel)
def slice17_6can:Plan:=⟨(138761421/11184800),(208666421/16777200),2,11,10,4,10,12,0,150354123,13041652,659790728,10000000000,73930000025600,(5410139565909/553472577922662400),⟨2067187500,153125000,251562500,0,446134868,0,446134868,8203125⟩⟩
theorem slice17_6can_valid:Valid slice17_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice17_6can_cover:Covers 10 4 10 12 0 (138761421/11184800) (208666421/16777200):=
  cover_leaf slice17_6can slice17_6can_valid (by unfold Priced;decide +kernel)
def slice17_7can:Plan:=⟨(208666421/16777200),(278571421/22369600),2,11,10,4,10,12,0,150321355,13058036,659790728,10000000000,73930000025600,(5409441378133/553472577922662400),⟨2067187500,153125000,251562500,0,446134868,0,446134868,8203125⟩⟩
theorem slice17_7can_valid:Valid slice17_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice17_7can_cover:Covers 10 4 10 12 0 (208666421/16777200) (278571421/22369600):=
  cover_leaf slice17_7can slice17_7can_valid (by unfold Priced;decide +kernel)
def slice17_8can:Plan:=⟨(278571421/22369600),(418381421/33554400),2,11,10,4,10,12,0,150288587,13074420,659790728,10000000000,73930000025600,(5408743190357/553472577922662400),⟨2067187500,153125000,251562500,0,446134868,0,446134868,8203125⟩⟩
theorem slice17_8can_valid:Valid slice17_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice17_8can_cover:Covers 10 4 10 12 0 (278571421/22369600) (418381421/33554400):=
  cover_leaf slice17_8can slice17_8can_valid (by unfold Priced;decide +kernel)
def slice17_9can:Plan:=⟨(418381421/33554400),(837811421/67108800),2,14,10,4,10,12,0,167985339,13090804,604194913,10000000000,89620000000000,(439769533737/31677214254694400),⟨2559375000,153125000,321875000,0,23875000,0,192625000,14062500⟩⟩
theorem slice17_9can_valid:Valid slice17_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice17_9can_cover:Covers 10 4 10 12 0 (418381421/33554400) (837811421/67108800):=
  cover_leaf slice17_9can slice17_9can_valid (by unfold Priced;decide +kernel)
def slice17_10can:Plan:=⟨(837811421/67108800),(25/2),2,14,10,4,10,12,0,167952571,13107188,604194913,10000000000,89620000000000,(439714770217/31677214254694400),⟨2559375000,153125000,321875000,0,23875000,0,192625000,14062500⟩⟩
theorem slice17_10can_valid:Valid slice17_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice17_10can_cover:Covers 10 4 10 12 0 (837811421/67108800) (25/2):=
  cover_leaf slice17_10can slice17_10can_valid (by unfold Priced;decide +kernel)
theorem cover17:Covers 10 4 10 12 0 (12582898/1048575) (25/2):=(join (join (join slice17_0can_cover slice17_1can_cover) (join slice17_2can_cover (join slice17_3can_cover slice17_4can_cover))) (join (join slice17_5can_cover (join slice17_6can_cover slice17_7can_cover)) (join slice17_8can_cover (join slice17_9can_cover slice17_10can_cover))))
def slice18_0can:Plan:=⟨(12582898/1048575),(40894421/3355440),2,6,10,4,11,12,0,121329213,12779507,782641155,10000000000,50940000000000,(2639142294701/525221588316979200),⟨1153125000,128125000,128125000,0,1931240577,1931240577,0,0⟩⟩
theorem slice18_0can_valid:Valid slice18_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_0can_cover:Covers 10 4 11 12 0 (12582898/1048575) (40894421/3355440):=
  cover_leaf slice18_0can slice18_0can_valid (by unfold Priced;decide +kernel)
def slice18_1can:Plan:=⟨(40894421/3355440),(51380171/4194300),2,9,10,4,11,12,0,138927661,12845043,705622845,10000000000,64270000000000,(224380204837/29595967212748800),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem slice18_1can_valid:Valid slice18_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_1can_cover:Covers 10 4 11 12 0 (40894421/3355440) (51380171/4194300):=
  cover_leaf slice18_1can slice18_1can_valid (by unfold Priced;decide +kernel)
def slice18_2can:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,4,11,12,0,138796589,12910579,703586414,10000000000,64270000000000,(1121306825657/147552765529292800),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem slice18_2can_valid:Valid slice18_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_2can_cover:Covers 10 4 11 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf slice18_2can slice18_2can_valid (by unfold Priced;decide +kernel)
def slice18_3can:Plan:=⟨(68856421/5592400),(82837421/6710880),2,9,10,4,11,12,0,138731051,12943348,703586414,100000000000,642700000000000,(896807773861/118042212423434240),⟨17390625000,1531250000,2046875000,0,6465625000,6465625000,0,42968750⟩⟩
theorem slice18_3can_valid:Valid slice18_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_3can_cover:Covers 10 4 11 12 0 (68856421/5592400) (82837421/6710880):=
  cover_leaf slice18_3can slice18_3can_valid (by unfold Priced;decide +kernel)
def slice18_4can:Plan:=⟨(82837421/6710880),(103808921/8388600),2,9,10,4,11,12,0,138665515,12976116,703586414,100000000000,642700000000000,(4482850472249/590211062117171200),⟨17390625000,1531250000,2046875000,0,6465625000,6465625000,0,42968750⟩⟩
theorem slice18_4can_valid:Valid slice18_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_4can_cover:Covers 10 4 11 12 0 (82837421/6710880) (103808921/8388600):=
  cover_leaf slice18_4can slice18_4can_valid (by unfold Priced;decide +kernel)
def slice18_5can:Plan:=⟨(103808921/8388600),(138761421/11184800),2,9,10,4,11,12,0,138599979,13008884,703586414,10000000000,64270000000000,(4481662075193/590211062117171200),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem slice18_5can_valid:Valid slice18_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_5can_cover:Covers 10 4 11 12 0 (103808921/8388600) (138761421/11184800):=
  cover_leaf slice18_5can slice18_5can_valid (by unfold Priced;decide +kernel)
def slice18_6can:Plan:=⟨(138761421/11184800),(208666421/16777200),2,11,10,4,11,12,0,150354123,13041652,659790728,10000000000,73930000025600,(5410139565909/553472577922662400),⟨2067187500,153125000,251562500,0,446134868,446134868,0,8203125⟩⟩
theorem slice18_6can_valid:Valid slice18_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_6can_cover:Covers 10 4 11 12 0 (138761421/11184800) (208666421/16777200):=
  cover_leaf slice18_6can slice18_6can_valid (by unfold Priced;decide +kernel)
def slice18_7can:Plan:=⟨(208666421/16777200),(278571421/22369600),2,11,10,4,11,12,0,150321355,13058036,659790728,10000000000,73930000025600,(5409441378133/553472577922662400),⟨2067187500,153125000,251562500,0,446134868,446134868,0,8203125⟩⟩
theorem slice18_7can_valid:Valid slice18_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_7can_cover:Covers 10 4 11 12 0 (208666421/16777200) (278571421/22369600):=
  cover_leaf slice18_7can slice18_7can_valid (by unfold Priced;decide +kernel)
def slice18_8can:Plan:=⟨(278571421/22369600),(418381421/33554400),2,11,10,4,11,12,0,150288587,13074420,659790728,10000000000,73930000025600,(5408743190357/553472577922662400),⟨2067187500,153125000,251562500,0,446134868,446134868,0,8203125⟩⟩
theorem slice18_8can_valid:Valid slice18_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_8can_cover:Covers 10 4 11 12 0 (278571421/22369600) (418381421/33554400):=
  cover_leaf slice18_8can slice18_8can_valid (by unfold Priced;decide +kernel)
def slice18_9can:Plan:=⟨(418381421/33554400),(837811421/67108800),2,14,10,4,11,12,0,167985339,13090804,604194913,10000000000,89620000000000,(439769533737/31677214254694400),⟨2559375000,153125000,321875000,0,192625000,192625000,0,14062500⟩⟩
theorem slice18_9can_valid:Valid slice18_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_9can_cover:Covers 10 4 11 12 0 (418381421/33554400) (837811421/67108800):=
  cover_leaf slice18_9can slice18_9can_valid (by unfold Priced;decide +kernel)
def slice18_10can:Plan:=⟨(837811421/67108800),(25/2),2,14,10,4,11,12,0,167952571,13107188,604194913,10000000000,89620000000000,(439714770217/31677214254694400),⟨2559375000,153125000,321875000,0,192625000,192625000,0,14062500⟩⟩
theorem slice18_10can_valid:Valid slice18_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_10can_cover:Covers 10 4 11 12 0 (837811421/67108800) (25/2):=
  cover_leaf slice18_10can slice18_10can_valid (by unfold Priced;decide +kernel)
theorem cover18:Covers 10 4 11 12 0 (12582898/1048575) (25/2):=(join (join (join slice18_0can_cover slice18_1can_cover) (join slice18_2can_cover (join slice18_3can_cover slice18_4can_cover))) (join (join slice18_5can_cover (join slice18_6can_cover slice18_7can_cover)) (join slice18_8can_cover (join slice18_9can_cover slice18_10can_cover))))
def slice19_0can:Plan:=⟨(12582898/1048575),(40894421/3355440),2,6,10,4,9,12,0,121329213,12779507,782641155,10000000000,50940000000000,(2639142294701/525221588316979200),⟨1153125000,128125000,128125000,0,1931240577,0,1209375000,0⟩⟩
theorem slice19_0can_valid:Valid slice19_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice19_0can_cover:Covers 10 4 9 12 0 (12582898/1048575) (40894421/3355440):=
  cover_leaf slice19_0can slice19_0can_valid (by unfold Priced;decide +kernel)
def slice19_1can:Plan:=⟨(40894421/3355440),(51380171/4194300),2,6,10,4,9,12,0,121198141,12845043,780136701,100000000000,509400000000000,(2637704303789/523540877688176640),⟨11531250000,1281250000,1281250000,0,12093750000,0,12093750000,0⟩⟩
theorem slice19_1can_valid:Valid slice19_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice19_1can_cover:Covers 10 4 9 12 0 (40894421/3355440) (51380171/4194300):=
  cover_leaf slice19_1can slice19_1can_valid (by unfold Priced;decide +kernel)
def slice19_2can:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,4,9,12,0,138796589,12910579,703586414,10000000000,64270000000000,(1121306825657/147552765529292800),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem slice19_2can_valid:Valid slice19_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice19_2can_cover:Covers 10 4 9 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf slice19_2can slice19_2can_valid (by unfold Priced;decide +kernel)
def slice19_3can:Plan:=⟨(68856421/5592400),(82837421/6710880),2,9,10,4,9,12,0,138731051,12943348,703586414,100000000000,642700000000000,(896807773861/118042212423434240),⟨17390625000,1531250000,2046875000,0,6465625000,0,6465625000,42968750⟩⟩
theorem slice19_3can_valid:Valid slice19_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice19_3can_cover:Covers 10 4 9 12 0 (68856421/5592400) (82837421/6710880):=
  cover_leaf slice19_3can slice19_3can_valid (by unfold Priced;decide +kernel)
def slice19_4can:Plan:=⟨(82837421/6710880),(103808921/8388600),2,9,10,4,9,12,0,138665515,12976116,703586414,100000000000,642700000000000,(4482850472249/590211062117171200),⟨17390625000,1531250000,2046875000,0,6465625000,0,6465625000,42968750⟩⟩
theorem slice19_4can_valid:Valid slice19_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice19_4can_cover:Covers 10 4 9 12 0 (82837421/6710880) (103808921/8388600):=
  cover_leaf slice19_4can slice19_4can_valid (by unfold Priced;decide +kernel)
def slice19_5can:Plan:=⟨(103808921/8388600),(138761421/11184800),2,9,10,4,9,12,0,138599979,13008884,703586414,10000000000,64270000000000,(4481662075193/590211062117171200),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem slice19_5can_valid:Valid slice19_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice19_5can_cover:Covers 10 4 9 12 0 (103808921/8388600) (138761421/11184800):=
  cover_leaf slice19_5can slice19_5can_valid (by unfold Priced;decide +kernel)
def slice19_6can:Plan:=⟨(138761421/11184800),(208666421/16777200),2,11,10,4,9,12,0,150354123,13041652,659790728,10000000000,73930000025600,(5410139565909/553472577922662400),⟨2067187500,153125000,251562500,0,347697368,0,446134868,8203125⟩⟩
theorem slice19_6can_valid:Valid slice19_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice19_6can_cover:Covers 10 4 9 12 0 (138761421/11184800) (208666421/16777200):=
  cover_leaf slice19_6can slice19_6can_valid (by unfold Priced;decide +kernel)
def slice19_7can:Plan:=⟨(208666421/16777200),(278571421/22369600),2,11,10,4,9,12,0,150321355,13058036,659790728,10000000000,73930000025600,(5409441378133/553472577922662400),⟨2067187500,153125000,251562500,0,347697368,0,446134868,8203125⟩⟩
theorem slice19_7can_valid:Valid slice19_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice19_7can_cover:Covers 10 4 9 12 0 (208666421/16777200) (278571421/22369600):=
  cover_leaf slice19_7can slice19_7can_valid (by unfold Priced;decide +kernel)
def slice19_8can:Plan:=⟨(278571421/22369600),(418381421/33554400),2,11,10,4,9,12,0,150288587,13074420,659790728,10000000000,73930000025600,(5408743190357/553472577922662400),⟨2067187500,153125000,251562500,0,347697368,0,446134868,8203125⟩⟩
theorem slice19_8can_valid:Valid slice19_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice19_8can_cover:Covers 10 4 9 12 0 (278571421/22369600) (418381421/33554400):=
  cover_leaf slice19_8can slice19_8can_valid (by unfold Priced;decide +kernel)
def slice19_9can:Plan:=⟨(418381421/33554400),(837811421/67108800),2,14,10,4,9,12,0,167985339,13090804,604194913,10000000000,89620000000000,(439769533737/31677214254694400),⟨2559375000,153125000,321875000,0,192625000,0,192625000,14062500⟩⟩
theorem slice19_9can_valid:Valid slice19_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice19_9can_cover:Covers 10 4 9 12 0 (418381421/33554400) (837811421/67108800):=
  cover_leaf slice19_9can slice19_9can_valid (by unfold Priced;decide +kernel)
def slice19_10can:Plan:=⟨(837811421/67108800),(25/2),2,14,10,4,9,12,0,167952571,13107188,604194913,10000000000,89620000000000,(439714770217/31677214254694400),⟨2559375000,153125000,321875000,0,192625000,0,192625000,14062500⟩⟩
theorem slice19_10can_valid:Valid slice19_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice19_10can_cover:Covers 10 4 9 12 0 (837811421/67108800) (25/2):=
  cover_leaf slice19_10can slice19_10can_valid (by unfold Priced;decide +kernel)
theorem cover19:Covers 10 4 9 12 0 (12582898/1048575) (25/2):=(join (join (join slice19_0can_cover slice19_1can_cover) (join slice19_2can_cover (join slice19_3can_cover slice19_4can_cover))) (join (join slice19_5can_cover (join slice19_6can_cover slice19_7can_cover)) (join slice19_8can_cover (join slice19_9can_cover slice19_10can_cover))))
def slice20_0can:Plan:=⟨(7340023/1048575),(71/10),2,4,4,4,6,7,0,120178781,7444883,904611328,10000000000,40571818225600,(5662783365807/1517685964590284800),⟨0,0,0,0,756250000,1768773654,236647727,33806818⟩⟩
theorem slice20_0can_valid:Valid slice20_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice20_0can_cover:Covers 4 4 6 7 0 (7340023/1048575) (71/10):=
  cover_leaf slice20_0can slice20_0can_valid (by unfold Priced;decide +kernel)
theorem coverX20_cover:Covers 4 4 6 7 0 (7340023/1048575) (71/10):=slice20_0can_cover
def slice21_0can:Plan:=⟨(11534323/1048575),(185681633/16777200),2,8,8,6,10,11,0,135497701,11605103,739886815,100000000000,588608823529600,(16514585429707/2482648182161408000),⟨4933823529,0,1233455882,0,5506944444,21655584470,0,112132353⟩⟩
theorem slice21_0can_valid:Valid slice21_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_0can_cover:Covers 8 6 10 11 0 (11534323/1048575) (185681633/16777200):=
  cover_leaf slice21_0can slice21_0can_valid (by unfold Priced;decide +kernel)
def slice21_1can:Plan:=⟨(185681633/16777200),(31135683/2796200),2,8,8,6,10,11,0,135356143,11675882,737648124,100000000000,588608823529600,(257887318951/38674005963571200),⟨4933823529,0,1233455882,0,5506944444,6740400327,0,112132353⟩⟩
theorem slice21_1can_valid:Valid slice21_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_1can_cover:Covers 8 6 10 11 0 (185681633/16777200) (31135683/2796200):=
  cover_leaf slice21_1can slice21_1can_valid (by unfold Priced;decide +kernel)
def slice21_2can:Plan:=⟨(31135683/2796200),(187946563/16777200),2,8,8,6,10,11,0,135214585,11746661,737648124,100000000000,588608823529600,(42864035859/6445667660595200),⟨4933823529,0,1233455882,0,6740400327,6740400327,0,112132353⟩⟩
theorem slice21_2can_valid:Valid slice21_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_2can_cover:Covers 8 6 10 11 0 (31135683/2796200) (187946563/16777200):=
  cover_leaf slice21_2can slice21_2can_valid (by unfold Priced;decide +kernel)
def slice21_3can:Plan:=⟨(187946563/16777200),(125675197/11184800),2,9,8,6,10,11,0,141053647,11782050,713887837,100000000000,633567647056000,(4545655582759/598852522056089600),⟨5742647059,0,1435661765,0,5613081120,5613081120,0,130514706⟩⟩
theorem slice21_3can_valid:Valid slice21_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_3can_cover:Covers 8 6 10 11 0 (187946563/16777200) (125675197/11184800):=
  cover_leaf slice21_3can slice21_3can_valid (by unfold Priced;decide +kernel)
def slice21_4can:Plan:=⟨(125675197/11184800),(47269757/4194300),2,9,8,6,10,11,0,140982867,11817440,711803490,100000000000,633567647056000,(4544332492219/597104045064192000),⟨5742647059,0,1435661765,0,5613081120,5613081120,0,130514706⟩⟩
theorem slice21_4can_valid:Valid slice21_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_4can_cover:Covers 8 6 10 11 0 (125675197/11184800) (47269757/4194300):=
  cover_leaf slice21_4can slice21_4can_valid (by unfold Priced;decide +kernel)
def slice21_5can:Plan:=⟨(47269757/4194300),(379290521/33554400),2,11,8,6,10,11,0,152731769,11852829,668841367,100000000000,728285294115200,(4387026232221/448851843355770880),⟨7360294118,0,1840073529,0,3657381222,3657381222,0,167279412⟩⟩
theorem slice21_5can_valid:Valid slice21_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_5can_cover:Covers 8 6 10 11 0 (47269757/4194300) (379290521/33554400):=
  cover_leaf slice21_5can slice21_5can_valid (by unfold Priced;decide +kernel)
def slice21_6can:Plan:=⟨(379290521/33554400),(63403831/5592400),2,11,8,6,10,11,0,152660989,11888219,668841367,100000000000,728285294115200,(4385785423431/448851843355770880),⟨7360294118,0,1840073529,0,3657381222,3657381222,0,167279412⟩⟩
theorem slice21_6can_valid:Valid slice21_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_6can_cover:Covers 8 6 10 11 0 (379290521/33554400) (63403831/5592400):=
  cover_leaf slice21_6can slice21_6can_valid (by unfold Priced;decide +kernel)
def slice21_7can:Plan:=⟨(63403831/5592400),(381555451/33554400),2,13,8,6,10,11,0,164409891,11923608,629142348,100000000000,829402941174400,(2180650792719/175920951119052800),⟨8977941176,0,2244485294,0,2244485294,2244485294,0,204044118⟩⟩
theorem slice21_7can_valid:Valid slice21_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_7can_cover:Covers 8 6 10 11 0 (63403831/5592400) (381555451/33554400):=
  cover_leaf slice21_7can slice21_7can_valid (by unfold Priced;decide +kernel)
def slice21_8can:Plan:=⟨(381555451/33554400),(95671979/8388600),2,13,8,6,10,11,0,164339111,11958998,629142348,100000000000,829402941174400,(2180051321509/175920951119052800),⟨8977941176,0,2244485294,0,2244485294,2244485294,0,204044118⟩⟩
theorem slice21_8can_valid:Valid slice21_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_8can_cover:Covers 8 6 10 11 0 (381555451/33554400) (95671979/8388600):=
  cover_leaf slice21_8can slice21_8can_valid (by unfold Priced;decide +kernel)
def slice21_9can:Plan:=⟨(95671979/8388600),(127940127/11184800),2,13,8,6,10,11,0,164268333,11994387,629142348,100000000000,830820098166400,(1089725933619/87960475559526400),⟨10948223039,307291667,2352941176,0,2045649510,2045649510,0,185968137⟩⟩
theorem slice21_9can_valid:Valid slice21_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_9can_cover:Covers 8 6 10 11 0 (95671979/8388600) (127940127/11184800):=
  cover_leaf slice21_9can slice21_9can_valid (by unfold Priced;decide +kernel)
def slice21_10can:Plan:=⟨(127940127/11184800),(192476423/16777200),2,13,8,6,10,11,0,164197553,12029777,629142348,100000000000,830820098166400,(544713099007/43980237779763200),⟨10948223039,307291667,2352941176,0,2045649510,2045649510,0,185968137⟩⟩
theorem slice21_10can_valid:Valid slice21_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_10can_cover:Covers 8 6 10 11 0 (127940127/11184800) (192476423/16777200):=
  cover_leaf slice21_10can slice21_10can_valid (by unfold Priced;decide +kernel)
def slice21_11can:Plan:=⟨(192476423/16777200),(386085311/33554400),2,13,8,6,10,11,0,164126775,12065166,627522932,100000000000,830820098166400,(6534758825271/526404388755865600),⟨10948223039,307291667,2352941176,0,2045649510,2045649510,0,185968137⟩⟩
theorem slice21_11can_valid:Valid slice21_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_11can_cover:Covers 8 6 10 11 0 (192476423/16777200) (386085311/33554400):=
  cover_leaf slice21_11can slice21_11can_valid (by unfold Priced;decide +kernel)
def slice21_12can:Plan:=⟨(386085311/33554400),(577/50),2,13,8,6,10,11,0,164055995,12100556,627522932,100000000000,830820098166400,(6532960411641/526404388755865600),⟨10948223039,307291667,2352941176,0,2045649510,2045649510,0,185968137⟩⟩
theorem slice21_12can_valid:Valid slice21_12can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_12can_cover:Covers 8 6 10 11 0 (386085311/33554400) (577/50):=
  cover_leaf slice21_12can slice21_12can_valid (by unfold Priced;decide +kernel)
theorem coverX21_cover:Covers 8 6 10 11 0 (11534323/1048575) (577/50):=(join (join (join slice21_0can_cover (join slice21_1can_cover slice21_2can_cover)) (join slice21_3can_cover (join slice21_4can_cover slice21_5can_cover))) (join (join slice21_6can_cover (join slice21_7can_cover slice21_8can_cover)) (join (join slice21_9can_cover slice21_10can_cover) (join slice21_11can_cover slice21_12can_cover))))
def slice22_0can:Plan:=⟨(13631473/1048575),(66/5),2,7,10,8,12,13,0,125115687,13841190,744405213,100000000000,552404762201600,(7249187962699/1248904705002700800),⟨13936011905,1531250000,1569940476,0,9788461538,19535331857,0,2976190⟩⟩
theorem slice22_0can_valid:Valid slice22_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice22_0can_cover:Covers 10 8 12 13 0 (13631473/1048575) (66/5):=
  cover_leaf slice22_0can slice22_0can_valid (by unfold Priced;decide +kernel)
theorem coverX22_cover:Covers 10 8 12 13 0 (13631473/1048575) (66/5):=slice22_0can_cover
def slice23_0can:Plan:=⟨(25/2),(1261/100),2,13,10,10,11,12,1,161812045,13222531,621127786,100000000000,827925757545600,(516074421117/41683180117295104),⟨5352272727,594696970,594696970,0,0,1724431818,0,143702652⟩⟩
theorem slice23_0can_valid:Valid slice23_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice23_0can_cover:Covers 10 10 11 12 1 (25/2) (1261/100):=
  cover_leaf slice23_0can slice23_0can_valid (by unfold Priced;decide +kernel)
theorem coverX23_cover:Covers 10 10 11 12 1 (25/2) (1261/100):=slice23_0can_cover
def slice24_0can:Plan:=⟨(12582898/1048575),(601/50),2,6,10,6,9,12,0,121680483,12603872,782641155,100000000000,509400000000000,(662168612993/131305397079244800),⟨11531250000,1281250000,1281250000,0,19397463734,0,12093750000,0⟩⟩
theorem slice24_0can_valid:Valid slice24_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice24_0can_cover:Covers 10 6 9 12 0 (12582898/1048575) (601/50):=
  cover_leaf slice24_0can slice24_0can_valid (by unfold Priced;decide +kernel)
theorem coverX24_cover:Covers 10 6 9 12 0 (12582898/1048575) (601/50):=slice24_0can_cover
def slice25_0can:Plan:=⟨(8388598/1048575),(8430542/1048575),2,6,6,2,7,8,0,130027143,8430542,825017707,100000000000,496300000000000,(699201115763/138415002741637120),⟨16796875000,828125000,3640625000,0,18763826890,18763826890,0,351562500⟩⟩
theorem slice25_0can_valid:Valid slice25_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice25_0can_cover:Covers 6 2 7 8 0 (8388598/1048575) (8430542/1048575):=
  cover_leaf slice25_0can slice25_0can_valid (by unfold Priced;decide +kernel)
def slice25_1can:Plan:=⟨(8430542/1048575),(202/25),2,6,6,2,7,8,0,129943255,8472486,825017707,100000000000,496300000000000,(13946236618217/2768300054832742400),⟨16796875000,828125000,3640625000,0,5348011364,8160511364,0,351562500⟩⟩
theorem slice25_1can_valid:Valid slice25_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice25_1can_cover:Covers 6 2 7 8 0 (8430542/1048575) (202/25):=
  cover_leaf slice25_1can slice25_1can_valid (by unfold Priced;decide +kernel)
theorem coverX25_cover:Covers 6 2 7 8 0 (8388598/1048575) (202/25):=(join slice25_0can_cover slice25_1can_cover)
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
 c.d2 == 10 && c.dg == 10 && c.d1 == 11 && c.hasDStar && c.dStar == 12 && c.mode == 1 && c.cLoNum == 25 && c.cLoDen == 2 && c.cHiNum == 1261 && c.cHiDen == 100
def recovery24 (c:T3Cert):Bool:=
 c.d2 == 10 && c.dg == 6 && c.d1 == 9 && c.hasDStar && c.dStar == 12 && c.mode == 0 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 601 && c.cHiDen == 50
def recovery25 (c:T3Cert):Bool:=
 c.d2 == 6 && c.dg == 2 && c.d1 == 7 && c.hasDStar && c.dStar == 8 && c.mode == 0 && c.cLoNum == 8388598 && c.cLoDen == 1048575 && c.cHiNum == 202 && c.cHiDen == 25
def recoveryRow (c:T3Cert):Bool:=
 recovery0 c || (recovery1 c || (recovery2 c || (recovery3 c || (recovery4 c || (recovery5 c || (recovery6 c || (recovery7 c || (recovery8 c || (recovery9 c || (recovery10 c || (recovery11 c || (recovery12 c || (recovery13 c || (recovery14 c || (recovery15 c || (recovery16 c || (recovery17 c || (recovery18 c || (recovery19 c || (recovery20 c || (recovery21 c || (recovery22 c || (recovery23 c || (recovery24 c || recovery25 c))))))))))))))))))))))))
def t2RecoveryRow (c:T2Cert):Bool:=
 c.d1 == 1 && c.d2 == 0 &&
  c.cLoNum == 1143 && c.cLoDen == 500 && c.cHiNum == 29 && c.cHiDen == 10
structure T2Profile {E:Type*} [Fintype E] (k:E→ℕ) (S:Finset E) (c:ℚ):Prop where
 many:A≤S.card
 f1Fit:(∑ i∈S,((2*k i-1:ℕ):ℚ))≤(c-1)*wY+1
 lc1Lead:(∑ i,((2*k i-1-1:ℕ):ℚ))≤(c-2)*wY+1
def Recovery {E:Type*} [Fintype E] (WF:ℕ) (k:E→ℕ) (fits:Finset E):Prop:=
 (∃ (d2 dg d1 ds mode:ℕ) (l u:ℚ),Covers d2 dg d1 ds mode l u ∧
  ∃ r:E→ℕ,∃ g:ℚ,l≤(WF:ℚ)/wY∧(WF:ℚ)/wY≤u ∧
  (dg:ℚ)≤g∧g≤top d2 dg d1 ((WF:ℚ)/wY)∧Profile d2 dg d1 ds mode k r fits ((WF:ℚ)/wY) g) ∨
 ((1143:ℚ)/500≤(WF:ℚ)/wY∧(WF:ℚ)/wY≤29/10∧T2Profile k fits ((WF:ℚ)/wY))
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
 have loN:c.cLoNum=1143:=by clear * - recover;tauto
 have loD:c.cLoDen=500:=by clear * - recover;tauto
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
  ·exact hc_hi.trans (by norm_num [hiN,hiD])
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
  ·exact hc_hi.trans (by norm_num [hiN,hiD])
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
  ·exact hc_hi.trans (by norm_num [hiN,hiD])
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
  ·exact hc_hi.trans (by norm_num [hiN,hiD])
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
  have hiN:c.cHiNum=1261:=by clear * - tag;tauto
  have hiD:c.cHiDen=100:=by clear * - tag;tauto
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
  have hiN:c.cHiNum=601:=by clear * - tag;tauto
  have hiD:c.cHiDen=50:=by clear * - tag;tauto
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
 (3863695762393:ℚ)/548589583711862784+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 106436936 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (1143/500)<t2Quotient (1143/500)∧t2Objective (239/100)<t2Quotient (239/100):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(1143:ℚ)/500≤c) (hi:c≤239/100)
  (h:T2Profile k S c):
  (3863695762393:ℚ)/548589583711862784+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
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
 let t:=(c-1143/500)/(239/100-1143/500)
 have den:(0:ℚ)<239/100-1143/500:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1-t)*(1143/500)+t*(239/100):=by dsimp[t];field_simp[den.ne'];ring
 have aff:t2Objective c=(1-t)*t2Objective (1143/500)+t*t2Objective (239/100):=by
  rw[cl];unfold t2Objective t2RawLinear;ring
 have sec:(1-t)*t2Quotient (1143/500)+t*t2Quotient (239/100)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 106436936 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 106436936 8*(106436936/(wY-1))+N*rankKerD 39 6*(197+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((3863695762393:ℚ)/548589583711862784)*N*441*1186339674:=by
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
def t2Degree:ℕ:=(2*106436936+8*(2506095-2*(wY-1)))/wY
def t2Height:ℕ:=2*1186339674+8*197
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤5000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (S:Finset I) (lo:(1143:ℚ)/500≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤239/100)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤t2Degree ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤t2Height) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)≤2506095:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw[div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans (by norm_num[wY])
 have wf:f.WF≤2506095:=by exact_mod_cast wfQ
 have ww:f.WF≤106436936:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 106436936 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(3863695762393:ℚ)/548589583711862784+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 106436936 8:ℚ)-varsKerDExact wY (106436936-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 106436936 8:ℚ)-varsKerDExact wY (106436936-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤1186339674:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 1186339674 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1186339674-mixed 1 f.F))) <
   sourceSize wY 106436936 8 1 1186339674-sourceSize wY (106436936-f.WF) 6 1 (1186339674-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 106436936 8:ℤ)-varsKerDExact wY (106436936-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 1186339674 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1186339674-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(1186339674+1)+(N:ℤ)*(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 1186339674 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 1186339674 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1186339674-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(1186339674+1) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 106436936 8:ℚ)≤(varsKerDExact wY 106436936 8:ℚ)*(106436936/(wY-1):ℕ):=by
   exact_mod_cast global_cost 106436936 8
  have cof:(varsKerDExact wY (106436936-f.WF) 6:ℚ)*((1186339674:ℚ)-H+1) ≤
    (varsKerDExact wY (106436936-f.WF) 6:ℚ)*(1186339674+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (106436936-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((3863695762393:ℚ)/548589583711862784)*N*441*(1186339674+1):=by
   have hpos:(0:ℚ)<((3863695762393:ℚ)/548589583711862784)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 106436936 8:ℚ)*(106436936/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((3863695762393:ℚ)/548589583711862784)*N*441*(1186339674+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(1186339674+1)<(V:ℚ)*(1186339674+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<1186339674+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 106436936 8 1 1186339674 -
    sourceSize wY (106436936-f.WF) 6 1 (1186339674-H):ℤ):ℚ) =
    (varsKerDExact wY 106436936 8:ℚ)*(1186339674+1)-gMoment wY 106436936 8 -
    ((varsKerDExact wY (106436936-f.WF) 6:ℚ)*((1186339674:ℚ)-H+1) -
     gMoment wY (106436936-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤1186339674:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:106436936/(wY-1)≤1186339674-mixed 1 f.F+1:=by
  have hcap:197+106436936/(wY-1)≤1186339674:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤1186339674-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 106436936 1186339674 2506095 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (fits:Finset I) (lo:(1143:ℚ)/500≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤239/100)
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
 (593292334181:ℚ)/84398397494132736+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 106090907 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (239/100)<t2Quotient (239/100)∧t2Objective (5/2)<t2Quotient (5/2):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(239:ℚ)/100≤c) (hi:c≤5/2)
  (h:T2Profile k S c):
  (593292334181:ℚ)/84398397494132736+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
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
 let t:=(c-239/100)/(5/2-239/100)
 have den:(0:ℚ)<5/2-239/100:=by norm_num
 have t0:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t≤1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1-t)*(239/100)+t*(5/2):=by dsimp[t];field_simp[den.ne'];ring
 have aff:t2Objective c=(1-t)*t2Objective (239/100)+t*t2Objective (5/2):=by
  rw[cl];unfold t2Objective t2RawLinear;ring
 have sec:(1-t)*t2Quotient (239/100)+t*t2Quotient (5/2)≤t2Quotient c:=
  B6402ProfileSecant.vquotLbQ_ge_secant 106090907 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 106090907 8*(106090907/(wY-1))+N*rankKerD 39 6*(197+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((593292334181:ℚ)/84398397494132736)*N*441*1186339674:=by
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
def t2Degree:ℕ:=(2*106090907+8*(2621438-2*(wY-1)))/wY
def t2Height:ℕ:=2*1186339674+8*197
theorem t2Priced:
  max (t2Height:ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height)≤5000000000000000000 ∧
  t2Degree≤99950∧t2Height<2^192:=by
 decide +kernel
theorem from_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (S:Finset I) (lo:(239:ℚ)/100≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤5/2)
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
 have ww:f.WF≤106090907:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 106090907 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(593292334181:ℚ)/84398397494132736+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 106090907 8:ℚ)-varsKerDExact wY (106090907-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 106090907 8:ℚ)-varsKerDExact wY (106090907-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤1186339674:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 1186339674 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1186339674-mixed 1 f.F))) <
   sourceSize wY 106090907 8 1 1186339674-sourceSize wY (106090907-f.WF) 6 1 (1186339674-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 106090907 8:ℤ)-varsKerDExact wY (106090907-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 1186339674 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1186339674-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(1186339674+1)+(N:ℤ)*(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 1186339674 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 1186339674 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1186339674-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(1186339674+1) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 106090907 8:ℚ)≤(varsKerDExact wY 106090907 8:ℚ)*(106090907/(wY-1):ℕ):=by
   exact_mod_cast global_cost 106090907 8
  have cof:(varsKerDExact wY (106090907-f.WF) 6:ℚ)*((1186339674:ℚ)-H+1) ≤
    (varsKerDExact wY (106090907-f.WF) 6:ℚ)*(1186339674+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (106090907-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((593292334181:ℚ)/84398397494132736)*N*441*(1186339674+1):=by
   have hpos:(0:ℚ)<((593292334181:ℚ)/84398397494132736)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 106090907 8:ℚ)*(106090907/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((593292334181:ℚ)/84398397494132736)*N*441*(1186339674+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(1186339674+1)<(V:ℚ)*(1186339674+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<1186339674+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 106090907 8 1 1186339674 -
    sourceSize wY (106090907-f.WF) 6 1 (1186339674-H):ℤ):ℚ) =
    (varsKerDExact wY 106090907 8:ℚ)*(1186339674+1)-gMoment wY 106090907 8 -
    ((varsKerDExact wY (106090907-f.WF) 6:ℚ)*((1186339674:ℚ)-H+1) -
     gMoment wY (106090907-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤1186339674:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:106090907/(wY-1)≤1186339674-mixed 1 f.F+1:=by
  have hcap:197+106090907/(wY-1)≤1186339674:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤1186339674-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 106090907 1186339674 2621438 (by decide) (by decide)
  wf (by decide) seed ht cg cl budget (by decide)
theorem labels_of_t2_recovery {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (fits:Finset I) (lo:(239:ℚ)/100≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤5/2)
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
 (959791508287:ℚ)/137147395927965696+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 105776336 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (5/2)<t2Quotient (5/2)∧t2Objective (13/5)<t2Quotient (13/5):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(5:ℚ)/2≤c) (hi:c≤13/5)
  (h:T2Profile k S c):
  (959791508287:ℚ)/137147395927965696+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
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
  B6402ProfileSecant.vquotLbQ_ge_secant 105776336 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 105776336 8*(105776336/(wY-1))+N*rankKerD 39 6*(197+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((959791508287:ℚ)/137147395927965696)*N*441*1186339674:=by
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
def t2Degree:ℕ:=(2*105776336+8*(2726295-2*(wY-1)))/wY
def t2Height:ℕ:=2*1186339674+8*197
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
 have ww:f.WF≤105776336:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 105776336 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(959791508287:ℚ)/137147395927965696+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 105776336 8:ℚ)-varsKerDExact wY (105776336-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 105776336 8:ℚ)-varsKerDExact wY (105776336-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤1186339674:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 1186339674 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1186339674-mixed 1 f.F))) <
   sourceSize wY 105776336 8 1 1186339674-sourceSize wY (105776336-f.WF) 6 1 (1186339674-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 105776336 8:ℤ)-varsKerDExact wY (105776336-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 1186339674 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1186339674-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(1186339674+1)+(N:ℤ)*(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 1186339674 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 1186339674 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1186339674-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(1186339674+1) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 105776336 8:ℚ)≤(varsKerDExact wY 105776336 8:ℚ)*(105776336/(wY-1):ℕ):=by
   exact_mod_cast global_cost 105776336 8
  have cof:(varsKerDExact wY (105776336-f.WF) 6:ℚ)*((1186339674:ℚ)-H+1) ≤
    (varsKerDExact wY (105776336-f.WF) 6:ℚ)*(1186339674+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (105776336-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((959791508287:ℚ)/137147395927965696)*N*441*(1186339674+1):=by
   have hpos:(0:ℚ)<((959791508287:ℚ)/137147395927965696)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 105776336 8:ℚ)*(105776336/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((959791508287:ℚ)/137147395927965696)*N*441*(1186339674+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(1186339674+1)<(V:ℚ)*(1186339674+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<1186339674+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 105776336 8 1 1186339674 -
    sourceSize wY (105776336-f.WF) 6 1 (1186339674-H):ℤ):ℚ) =
    (varsKerDExact wY 105776336 8:ℚ)*(1186339674+1)-gMoment wY 105776336 8 -
    ((varsKerDExact wY (105776336-f.WF) 6:ℚ)*((1186339674:ℚ)-H+1) -
     gMoment wY (105776336-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤1186339674:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:105776336/(wY-1)≤1186339674-mixed 1 f.F+1:=by
  have hcap:197+105776336/(wY-1)≤1186339674:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤1186339674-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 105776336 1186339674 2726295 (by decide) (by decide)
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
 (1916331107849:ℚ)/274294791855931392+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 105461762 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (13/5)<t2Quotient (13/5)∧t2Objective (27/10)<t2Quotient (27/10):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(13:ℚ)/5≤c) (hi:c≤27/10)
  (h:T2Profile k S c):
  (1916331107849:ℚ)/274294791855931392+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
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
  B6402ProfileSecant.vquotLbQ_ge_secant 105461762 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 105461762 8*(105461762/(wY-1))+N*rankKerD 39 6*(197+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((1916331107849:ℚ)/274294791855931392)*N*441*1186339674:=by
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
def t2Degree:ℕ:=(2*105461762+8*(2831153-2*(wY-1)))/wY
def t2Height:ℕ:=2*1186339674+8*197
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
 have ww:f.WF≤105461762:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 105461762 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(1916331107849:ℚ)/274294791855931392+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 105461762 8:ℚ)-varsKerDExact wY (105461762-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 105461762 8:ℚ)-varsKerDExact wY (105461762-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤1186339674:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 1186339674 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1186339674-mixed 1 f.F))) <
   sourceSize wY 105461762 8 1 1186339674-sourceSize wY (105461762-f.WF) 6 1 (1186339674-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 105461762 8:ℤ)-varsKerDExact wY (105461762-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 1186339674 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1186339674-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(1186339674+1)+(N:ℤ)*(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 1186339674 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 1186339674 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1186339674-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(1186339674+1) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 105461762 8:ℚ)≤(varsKerDExact wY 105461762 8:ℚ)*(105461762/(wY-1):ℕ):=by
   exact_mod_cast global_cost 105461762 8
  have cof:(varsKerDExact wY (105461762-f.WF) 6:ℚ)*((1186339674:ℚ)-H+1) ≤
    (varsKerDExact wY (105461762-f.WF) 6:ℚ)*(1186339674+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (105461762-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((1916331107849:ℚ)/274294791855931392)*N*441*(1186339674+1):=by
   have hpos:(0:ℚ)<((1916331107849:ℚ)/274294791855931392)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 105461762 8:ℚ)*(105461762/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((1916331107849:ℚ)/274294791855931392)*N*441*(1186339674+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(1186339674+1)<(V:ℚ)*(1186339674+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<1186339674+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 105461762 8 1 1186339674 -
    sourceSize wY (105461762-f.WF) 6 1 (1186339674-H):ℤ):ℚ) =
    (varsKerDExact wY 105461762 8:ℚ)*(1186339674+1)-gMoment wY 105461762 8 -
    ((varsKerDExact wY (105461762-f.WF) 6:ℚ)*((1186339674:ℚ)-H+1) -
     gMoment wY (105461762-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤1186339674:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:105461762/(wY-1)≤1186339674-mixed 1 f.F+1:=by
  have hcap:197+105461762/(wY-1)≤1186339674:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤1186339674-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 105461762 1186339674 2831153 (by decide) (by decide)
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
 (1913079229499:ℚ)/274294791855931392+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 105147191 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (27/10)<t2Quotient (27/10)∧t2Objective (14/5)<t2Quotient (14/5):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(27:ℚ)/10≤c) (hi:c≤14/5)
  (h:T2Profile k S c):
  (1913079229499:ℚ)/274294791855931392+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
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
  B6402ProfileSecant.vquotLbQ_ge_secant 105147191 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 105147191 8*(105147191/(wY-1))+N*rankKerD 39 6*(197+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((1913079229499:ℚ)/274294791855931392)*N*441*1186339674:=by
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
def t2Degree:ℕ:=(2*105147191+8*(2936010-2*(wY-1)))/wY
def t2Height:ℕ:=2*1186339674+8*197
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
 have ww:f.WF≤105147191:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 105147191 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(1913079229499:ℚ)/274294791855931392+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 105147191 8:ℚ)-varsKerDExact wY (105147191-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 105147191 8:ℚ)-varsKerDExact wY (105147191-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤1186339674:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 1186339674 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1186339674-mixed 1 f.F))) <
   sourceSize wY 105147191 8 1 1186339674-sourceSize wY (105147191-f.WF) 6 1 (1186339674-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 105147191 8:ℤ)-varsKerDExact wY (105147191-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 1186339674 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1186339674-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(1186339674+1)+(N:ℤ)*(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 1186339674 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 1186339674 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1186339674-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(1186339674+1) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 105147191 8:ℚ)≤(varsKerDExact wY 105147191 8:ℚ)*(105147191/(wY-1):ℕ):=by
   exact_mod_cast global_cost 105147191 8
  have cof:(varsKerDExact wY (105147191-f.WF) 6:ℚ)*((1186339674:ℚ)-H+1) ≤
    (varsKerDExact wY (105147191-f.WF) 6:ℚ)*(1186339674+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (105147191-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((1913079229499:ℚ)/274294791855931392)*N*441*(1186339674+1):=by
   have hpos:(0:ℚ)<((1913079229499:ℚ)/274294791855931392)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 105147191 8:ℚ)*(105147191/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((1913079229499:ℚ)/274294791855931392)*N*441*(1186339674+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(1186339674+1)<(V:ℚ)*(1186339674+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<1186339674+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 105147191 8 1 1186339674 -
    sourceSize wY (105147191-f.WF) 6 1 (1186339674-H):ℤ):ℚ) =
    (varsKerDExact wY 105147191 8:ℚ)*(1186339674+1)-gMoment wY 105147191 8 -
    ((varsKerDExact wY (105147191-f.WF) 6:ℚ)*((1186339674:ℚ)-H+1) -
     gMoment wY (105147191-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤1186339674:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:105147191/(wY-1)≤1186339674-mixed 1 f.F+1:=by
  have hcap:197+105147191/(wY-1)≤1186339674:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤1186339674-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 105147191 1186339674 2936010 (by decide) (by decide)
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
 (7618454573353:ℚ)/1091865947708325888+(26200000000000:ℚ)/(441*10000000000) +
  t2RawLinear c/((N:ℚ)*10000000000)
def t2Quotient (c:ℚ):ℚ:=B6402ProfileSecant.vquotLbQ 104832617 2 21 8 c
private theorem t2Endpoints_ok:
  t2Objective (14/5)<t2Quotient (14/5)∧t2Objective (29/10)<t2Quotient (29/10):=by
 decide +kernel
private theorem t2_spatial {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E→ℕ) (S:Finset E) (c:ℚ) (lo:(14:ℚ)/5≤c) (hi:c≤29/10)
  (h:T2Profile k S c):
  (7618454573353:ℚ)/1091865947708325888+(∑ i,(t2RankFee (k i):ℚ))/((N:ℚ)*441)<t2Quotient c:=by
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
  B6402ProfileSecant.vquotLbQ_ge_secant 104832617 2 21 8 (by decide) lo hi (by norm_num)
 have objLt:t2Objective c<t2Quotient c:=by
  rw[aff]
  exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
 unfold t2Objective at objLt
 linarith only[objLt,un]
private def t2Loss:ℕ:=
 varsKerDExact wY 104832617 8*(104832617/(wY-1))+N*rankKerD 39 6*(197+8+2*39)
private theorem t2Loss_ok:
  (t2Loss:ℚ)≤((7618454573353:ℚ)/1091865947708325888)*N*441*1180594684:=by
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
def t2Degree:ℕ:=(2*104832617+8*(3040868-2*(wY-1)))/wY
def t2Height:ℕ:=2*1180594684+8*197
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
 have ww:f.WF≤104832617:=wf.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=t2_spatial n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=B6402ProfileSecant.vquotLbQ_le_exact 104832617 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY≤f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:(7618454573353:ℚ)/1091865947708325888+(∑ i,(t2RankFee (f.k i):ℚ))/((N:ℚ)*441) <
   ((varsKerDExact wY 104832617 8:ℚ)-varsKerDExact wY (104832617-f.WF) 6)/((N:ℚ)*441):=by
  change _≤((varsKerDExact wY 104832617 8:ℚ)-varsKerDExact wY (104832617-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤1180594684:=seed.trans (by decide)
 have budget:
   (∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 1180594684 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1180594684-mixed 1 f.F))) <
   sourceSize wY 104832617 8 1 1180594684-sourceSize wY (104832617-f.WF) 6 1 (1180594684-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(varsKerDExact wY 104832617 8:ℤ)-varsKerDExact wY (104832617-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 7 (f.k i)) 8 1 1180594684 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1180594684-H))) ≤
    (∑ i,(t2RankFee (f.k i):ℤ))*(1180594684+1)+(N:ℤ)*(rankKerD 39 6:ℤ)*((197+8+2*39:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) 1180594684 H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 7 (f.k i)) 8 1 1180594684 -
    localSize (mult 21 3 7 (f.k i)-f.k i) 6 1 (1180594684-H):ℤ):ℚ)) ≤
    (∑ i,(t2RankFee (f.k i):ℚ))*(1180594684+1) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY 104832617 8:ℚ)≤(varsKerDExact wY 104832617 8:ℚ)*(104832617/(wY-1):ℕ):=by
   exact_mod_cast global_cost 104832617 8
  have cof:(varsKerDExact wY (104832617-f.WF) 6:ℚ)*((1180594684:ℚ)-H+1) ≤
    (varsKerDExact wY (104832617-f.WF) 6:ℚ)*(1180594684+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)≤H:=by positivity
   linarith
  have cm:(0:ℚ)≤(gMoment wY (104832617-f.WF) 6:ℚ):=by positivity
  have slack:(t2Loss:ℚ)<((7618454573353:ℚ)/1091865947708325888)*N*441*(1180594684+1):=by
   have hpos:(0:ℚ)<((7618454573353:ℚ)/1091865947708325888)*N*441:=by norm_num[N]
   linarith only[t2Loss_ok,hpos]
  have lossOK:(varsKerDExact wY 104832617 8:ℚ)*(104832617/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 39 6:ℚ)*((197+8+2*39:ℕ):ℚ)=(t2Loss:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have strict:((7618454573353:ℚ)/1091865947708325888)*N*441*(1180594684+1) +
    (∑ i,(t2RankFee (f.k i):ℚ))*(1180594684+1)<(V:ℚ)*(1180594684+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<1180594684+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY 104832617 8 1 1180594684 -
    sourceSize wY (104832617-f.WF) 6 1 (1180594684-H):ℤ):ℚ) =
    (varsKerDExact wY 104832617 8:ℚ)*(1180594684+1)-gMoment wY 104832617 8 -
    ((varsKerDExact wY (104832617-f.WF) 6:ℚ)*((1180594684:ℚ)-H+1) -
     gMoment wY (104832617-f.WF) 6):=by
   unfold sourceSize
   have ht':H≤1180594684:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:104832617/(wY-1)≤1180594684-mixed 1 f.F+1:=by
  have hcap:197+104832617/(wY-1)≤1180594684:=by decide
  omega
 have cl:8+2*(21+(7-1)*3)≤1180594684-mixed 1 f.F+1:=by omega
 exact B6410WeightedQuadratic.resultant_bound f 21 8 3 7 104832617 1180594684 3040868 (by decide) (by decide)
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
  (fits:Finset I) (lo:(1143:ℚ)/500≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤29/10)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY) (many: ∀ z∈S,A≤(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  (S.card:ℚ)≤5000000000000000000:=by
 rcases le_total ((f.WF:ℚ)/wY) (239/100) with cut0 | cut0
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
