import ProximityPrize.SubmissionBinaryLower.WeightedQuadraticK6410
import ProximityPrize.SubmissionBinaryLower.TiltedT36407
import ProximityPrize.SubmissionBinaryLower.Binary6407IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
open B6401Params hiding A
open B6401ContactKerD B6407IntSmallCerts
open B6410WeightedQuadratic (A mult mult_le)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

structure Weights where
  ua : ℕ
  vg : ℕ
  vh1 : ℕ
  vh2 : ℕ
  vlcg : ℕ
  vlch1 : ℕ
  vlch2 : ℕ
  vrf0 : ℕ

structure Plan where
  lo : ℚ
  hi : ℚ
  d : ℕ
  knee : ℕ
  d2 : ℕ
  dg : ℕ
  d1 : ℕ
  ds : ℕ
  mode : ℕ
  W : ℕ
  WFhi : ℕ
  T : ℕ
  scale : ℕ
  offset : ℕ
  delta : ℚ
  dual : Weights

def rankFee (d knee k : ℕ) : ℕ :=
  rankKerDFast (mult 40 d knee k) 8 - rankKerDFast (mult 40 d knee k - k) 6

theorem rankFee_eq (d knee k : ℕ) :
    rankFee d knee k = rankKerD (mult 40 d knee k) 8 - rankKerD (mult 40 d knee k - k) 6 := by
  simp only [rankFee, rankKerDFast_eq]

def fit (hit : Bool) (a : ℕ) := if hit then a else 0

/-- Allowed degree profiles for the three hard rows. -/
def Shape (d2 dg d1 ds mode : ℕ) : Prop :=
  (d2 = 6 ∧ dg = 6 ∧ d1 = 7 ∧ ds = 8 ∧ mode = 0) ∨
  (d2 = 8 ∧ dg = 4 ∧ d1 = 10 ∧ ds = 11 ∧ mode = 0) ∨
  (d2 = 8 ∧ dg = 8 ∧ d1 = 9 ∧ ds = 10 ∧ mode = 1) ∨
  (d2=6 ∧ dg=6 ∧ d1=8 ∧ ds=9 ∧ mode=0) ∨
  (d2=0 ∧ dg=0 ∧ d1=1 ∧ ds=1 ∧ mode=0)

def profileOrder (mode dg ds k r : ℕ) : ℕ :=
  if dg=0 then 0 else t3Vrf0Ord mode dg ds k r

def rfOrder (p : Plan) (k r : ℕ) : ℕ :=
  if p.dg=0 then 0 else if p.ds + 3 ≤ k then 2 * p.dg * k + p.ds * r - p.ds * p.dg
  else t3Vrf0Ord p.mode p.dg p.ds k r

private theorem shape_bounds (p : Plan) (shape : Shape p.d2 p.dg p.d1 p.ds p.mode) :
    (p.dg ≤ 8 ∧ 2 * (p.dg / 2) = p.dg) ∧
    (0 < p.ds ∧ p.ds ≤ 11) ∧ p.mode ≠ 3 ∧ p.dg ≤ p.d2 ∧ p.dg ≤ p.d1 := by
  rcases shape with ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ <;>
    rw [h2, hg, h1, hs, hm] <;> decide

private theorem rfOrder_eq (p : Plan) (shape : Shape p.d2 p.dg p.d1 p.ds p.mode) (k r : ℕ) :
    rfOrder p k r = profileOrder p.mode p.dg p.ds k r := by
  by_cases hzero : p.dg=0
  · simp [rfOrder,profileOrder,hzero]
  simp only [rfOrder,profileOrder,if_neg hzero]
  obtain ⟨hg, hs, hm, _, _⟩ := shape_bounds p shape
  split_ifs with hk
  · exact (t3Vrf0Ord_eq_large _ _ _ _ _ (Nat.pos_of_ne_zero hzero) hs.1 hg.2 (fun e => (hm e).elim) hk).symm
  · rfl

def rhs (p : Plan) (k r : ℕ) (hit : Bool) : ℕ :=
  p.dual.vg*fit hit r+p.dual.vh1*fit hit (2*k-1-r)+p.dual.vh2*fit hit (2*k-2-r)+
    p.dual.vlcg*B6407ParityT3.charge p.d2 p.dg p.d1 r+
    p.dual.vlch1*(2*k-1-r-(p.d1-p.dg))+
    p.dual.vlch2*(2*k-2-r-(p.d2-p.dg))+
    p.dual.vrf0*rfOrder p k r

def point (p : Plan) (k r : ℕ) (hit : Bool) : Prop :=
  p.scale*rankFee p.d p.knee k+1600*fit hit p.dual.ua ≤ p.offset+1600*rhs p k r hit

instance (p : Plan) (k r : ℕ) (hit : Bool) : Decidable (point p k r hit) :=
  inferInstanceAs (Decidable (_≤_))

def checkPoints (p : Plan) : Bool := (List.range 41).all fun k =>
  (List.range (2*k+1)).all fun r => decide (point p k r false) && decide (point p k r true)

private theorem fee_constant (d knee k : ℕ) (hknee : 2 ≤ knee ∧ knee ≤ 40)
    (h : 40 ≤ k) : rankFee d knee k = rankKerD (40-d) 8 := by
  rw [rankFee_eq]
  unfold mult
  rw [if_neg (by omega), Nat.min_eq_right (by omega), Nat.sub_self, zero_mul, add_zero,
    Nat.sub_eq_zero_of_le ((Nat.sub_le _ _).trans h)]
  simp [rankKerD]

theorem point_sound (p : Plan) (hknee : 2 ≤ p.knee ∧ p.knee ≤ 40)
    (shape : Shape p.d2 p.dg p.d1 p.ds p.mode) (checked : checkPoints p = true)
    (k r : ℕ) (hr : r ≤ 2*k) (hit : Bool) : point p k r hit := by
  obtain ⟨hdg, hds, _, _, _⟩ := shape_bounds p shape
  have bounded (a b : ℕ) (ha : a≤40) (hb : b≤2*a) : point p a b hit := by
    have h := (List.all_eq_true.mp checked) a (List.mem_range.mpr (by omega))
    have e := (Bool.and_eq_true _ _).mp ((List.all_eq_true.mp h) b (List.mem_range.mpr (by omega)))
    cases hit
    · exact of_decide_eq_true e.1
    · exact of_decide_eq_true e.2
  by_cases hk : k≤40
  · exact bounded k r hk hr
  · let r₀ := min r 80
    have rle : r₀≤r := min_le_left _ _
    have hr₀ : r₀≤80 := min_le_right _ _
    have a₁ : 2*40-1-r₀≤2*k-1-r := by dsimp [r₀]; omega
    have a₂ : 2*40-2-r₀≤2*k-2-r := by dsimp [r₀]; omega
    have a₃ : B6407ParityT3.charge p.d2 p.dg p.d1 r₀ ≤
        B6407ParityT3.charge p.d2 p.dg p.d1 r := by
      have h := B6407ParityT3.charge_grows p.d2 p.dg p.d1 r₀ r (r-r₀)
        rle rfl (by dsimp [r₀]; omega)
      omega
    have a₄ : 2*40-1-r₀-(p.d1-p.dg) ≤ 2*k-1-r-(p.d1-p.dg) := by dsimp [r₀]; omega
    have a₅ : 2*40-2-r₀-(p.d2-p.dg) ≤ 2*k-2-r-(p.d2-p.dg) := by dsimp [r₀]; omega
    have al : rfOrder p 40 r₀ ≤ rfOrder p k r := by
      by_cases hzero : p.dg=0
      · simp [rfOrder,hzero]
      simp only [rfOrder, if_neg hzero, if_pos (show p.ds + 3 ≤ 40 by omega),
        if_pos (show p.ds + 3 ≤ k by omega)]
      exact Nat.sub_le_sub_right (Nat.add_le_add
        (Nat.mul_le_mul_left (2*p.dg) (by omega))
        (Nat.mul_le_mul_left p.ds rle)) _
    have fit_mono {a b : ℕ} (h : a≤b) : fit hit a≤fit hit b := by cases hit <;> simp [fit,h]
    have growth : rhs p 40 r₀ hit≤rhs p k r hit := by
      unfold rhs
      gcongr
      · exact fit_mono rle
      · exact fit_mono a₁
      · exact fit_mono a₂
    have h := bounded 40 r₀ le_rfl (by exact hr₀)
    unfold point at h ⊢
    rw [fee_constant p.d p.knee k hknee (by omega),←fee_constant p.d p.knee 40 hknee le_rfl]
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)

def rawLinear (p : Plan) (c g : ℚ) : ℚ :=
  -(p.dual.ua:ℚ)*A+
  p.dual.vg*(g*wY)+p.dual.vh1*((c-1-g)*wY+1)+p.dual.vh2*((c-2-g)*wY+2)+
  p.dual.vlcg*((g-p.dg)*wY)+
  p.dual.vlch1*((c-1-g-((p.d1-p.dg:ℕ):ℚ))*wY+1)+
  p.dual.vlch2*((c-2-g-((p.d2-p.dg:ℕ):ℚ))*wY+2)+
  p.dual.vrf0*(((p.dg*(c-p.ds)+p.ds*g))*wY)

def objective (p : Plan) (c g : ℚ) : ℚ :=
  p.delta+(p.offset:ℚ)/(1600*p.scale)+rawLinear p c g/((N:ℚ)*p.scale)

def positiveTop (d2 dg d1 : ℕ) (c : ℚ) : ℚ :=
  max (dg : ℚ) (c - ((max (2 + (d2 - dg)) (1 + (d1 - dg)) : ℕ) : ℚ) + 2 / (wY : ℚ))

def quotient (p : Plan) (c : ℚ) : ℚ := B6402ProfileSecant.vquotLbQ p.W 2 40 8 c

def PositiveCorners (p : Plan) : Prop :=
  objective p p.lo (p.dg:ℚ)<quotient p p.lo ∧ objective p p.lo (positiveTop p.d2 p.dg p.d1 p.lo)<quotient p p.lo ∧
  objective p p.hi (p.dg:ℚ)<quotient p p.hi ∧ objective p p.hi (positiveTop p.d2 p.dg p.d1 p.hi)<quotient p p.hi

private theorem affine (p : Plan) (x y a b t : ℚ) :
    objective p ((1-t)*x+t*y) ((1-t)*a+t*b) = (1-t)*objective p x a+t*objective p y b := by
  unfold objective rawLinear
  ring

private theorem between {a b c d t : ℚ} (h₀ : 0≤t) (h₁ : t≤1) (hl : a<c) (hr : b<d) :
    (1-t)*a+t*b<(1-t)*c+t*d := by
  by_cases h : t=0
  · simpa [h] using hl
  have pos : 0<t := lt_of_le_of_ne h₀ (Ne.symm h)
  have hm := mul_lt_mul_of_pos_left hr pos
  have he := mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr h₁)
  linarith

private theorem positiveTrapezoid (p : Plan) (ok : PositiveCorners p) (span : p.lo<p.hi) (c g : ℚ)
    (low : p.lo≤c) (high : c≤p.hi) (gl : (p.dg:ℚ)≤g) (gu : g≤positiveTop p.d2 p.dg p.d1 c) :
    objective p c g<quotient p c := by
  let t := (c-p.lo)/(p.hi-p.lo)
  have den : 0<p.hi-p.lo := sub_pos.mpr span
  have t₀ : 0≤t := div_nonneg (sub_nonneg.mpr low) den.le
  have t₁ : t≤1 := (div_le_one den).mpr (sub_le_sub_right high _)
  have cl : c=(1-t)*p.lo+t*p.hi := by dsimp [t]; field_simp [den.ne']; ring
  let sh : ℚ := ((max (2 + (p.d2 - p.dg)) (1 + (p.d1 - p.dg)) : ℕ) : ℚ)
  let ceiling := (1-t)*positiveTop p.d2 p.dg p.d1 p.lo+t*positiveTop p.d2 p.dg p.d1 p.hi
  have mb : (p.dg:ℚ)≤ceiling := by
    have l := mul_le_mul_of_nonneg_left (le_max_left ((p.dg:ℚ):ℚ) (p.lo-sh+2/wY)) (sub_nonneg.mpr t₁)
    have r := mul_le_mul_of_nonneg_left (le_max_left ((p.dg:ℚ):ℚ) (p.hi-sh+2/wY)) t₀
    change (1-t)*(p.dg:ℚ)≤(1-t)*positiveTop p.d2 p.dg p.d1 p.lo at l
    change t*(p.dg:ℚ)≤t*positiveTop p.d2 p.dg p.d1 p.hi at r
    dsimp only [ceiling]
    nlinarith only [l, r]
  have mc : g≤ceiling := by
    refine gu.trans (max_le mb ?_)
    have l := mul_le_mul_of_nonneg_left (le_max_right ((p.dg:ℚ):ℚ) (p.lo-sh+2/wY)) (sub_nonneg.mpr t₁)
    have r := mul_le_mul_of_nonneg_left (le_max_right ((p.dg:ℚ):ℚ) (p.hi-sh+2/wY)) t₀
    change _≤(1-t)*positiveTop p.d2 p.dg p.d1 p.lo at l
    change _≤t*positiveTop p.d2 p.dg p.d1 p.hi at r
    rw [cl]
    dsimp only [ceiling, sh] at l r ⊢
    nlinarith only [l,r]
  have sec : (1-t)*quotient p p.lo+t*quotient p p.hi≤quotient p c :=
    B6402ProfileSecant.vquotLbQ_ge_secant p.W 2 40 8 (by decide) low high span
  have bot : objective p c (p.dg:ℚ)<quotient p c := by
    have ax := affine p p.lo p.hi (p.dg:ℚ) (p.dg:ℚ) t
    rw [←cl,show (1-t)*((p.dg:ℚ):ℚ)+t*(p.dg:ℚ)=(p.dg:ℚ) by ring] at ax
    rw [ax]
    exact (between t₀ t₁ ok.1 ok.2.2.1).trans_le sec
  have cap : objective p c ceiling<quotient p c := by
    have ax := affine p p.lo p.hi (positiveTop p.d2 p.dg p.d1 p.lo) (positiveTop p.d2 p.dg p.d1 p.hi) t
    rw [←cl] at ax
    change objective p c ceiling=_ at ax
    rw [ax]
    exact (between t₀ t₁ ok.2.1 ok.2.2.2).trans_le sec
  by_cases z : (p.dg:ℚ)=ceiling
  · have eq : g=(p.dg:ℚ) := le_antisymm (mc.trans z.symm.le) gl
    rwa [eq]
  · have pos : 0<ceiling-(p.dg:ℚ) := sub_pos.mpr (lt_of_le_of_ne mb z)
    let u := (g-(p.dg:ℚ))/(ceiling-(p.dg:ℚ))
    have u₀ : 0≤u := div_nonneg (sub_nonneg.mpr gl) pos.le
    have u₁ : u≤1 := (div_le_one pos).mpr (sub_le_sub_right mc _)
    have ge : g=(1-u)*(p.dg:ℚ)+u*ceiling := by dsimp [u]; field_simp [pos.ne']; ring
    have ax := affine p c c (p.dg:ℚ) ceiling u
    rw [show (1-u)*c+u*c=c by ring,←ge] at ax
    rw [ax,←show (1-u)*quotient p c+u*quotient p c=quotient p c by ring]
    exact between u₀ u₁ bot cap

def top (d2 dg d1 : ℕ) (c : ℚ) : ℚ :=
  if dg=0 then 0 else positiveTop d2 dg d1 c

def Corners (p : Plan) : Prop :=
  objective p p.lo (p.dg:ℚ)<quotient p p.lo ∧ objective p p.lo (top p.d2 p.dg p.d1 p.lo)<quotient p p.lo ∧
  objective p p.hi (p.dg:ℚ)<quotient p p.hi ∧ objective p p.hi (top p.d2 p.dg p.d1 p.hi)<quotient p p.hi

theorem trapezoid (p : Plan) (ok : Corners p) (span : p.lo<p.hi) (c g : ℚ)
    (low : p.lo≤c) (high : c≤p.hi) (gl : (p.dg:ℚ)≤g) (gu : g≤top p.d2 p.dg p.d1 c) :
    objective p c g<quotient p c := by
  by_cases hd : p.dg=0
  · have z : g=0 := by
      simpa [top,hd] using le_antisymm (show g≤0 by simpa [top,hd] using gu) (show 0≤g by simpa [hd] using gl)
    subst g
    let t := (c-p.lo)/(p.hi-p.lo)
    have den : 0<p.hi-p.lo := sub_pos.mpr span
    have ht : 0≤t := div_nonneg (sub_nonneg.mpr low) den.le
    have ht1 : t≤1 := (div_le_one den).mpr (sub_le_sub_right high _)
    have cl : c=(1-t)*p.lo+t*p.hi := by dsimp [t]; field_simp [den.ne']; ring
    have pair := affine p p.lo p.hi 0 0 t
    rw [←cl,show (1-t)*0+t*0=(0:ℚ) by ring] at pair
    rw [pair]
    have l := ok.1
    have r := ok.2.2.1
    rw [hd,Nat.cast_zero] at l r
    exact (between ht ht1 l r).trans_le (B6402ProfileSecant.vquotLbQ_ge_secant p.W 2 40 8 (by decide) low high span)
  · refine positiveTrapezoid p ?_ span c g low high gl ?_
    · simpa only [Corners,PositiveCorners,top,if_neg hd] using ok
    · simpa only [top,if_neg hd] using gu

structure Profile {I : Type*} [Fintype I] (d2 dg d1 ds mode : ℕ) (k r : I → ℕ) (S : Finset I) (c g : ℚ) : Prop where
  rcap : ∀ i, r i≤2*k i
  many : A≤S.card
  gFit : (∑ i∈S,(r i:ℚ))≤g*wY
  h1Fit : (∑ i∈S,((2*k i-1-r i:ℕ):ℚ))≤(c-1-g)*wY+1
  h2Fit : (∑ i∈S,((2*k i-2-r i:ℕ):ℚ))≤(c-2-g)*wY+2
  gLead : (∑ i,((B6407ParityT3.charge d2 dg d1 (r i):ℕ):ℚ))≤(g-dg)*wY
  h1Lead : (∑ i,((2*k i-1-r i-(d1-dg):ℕ):ℚ))≤(c-1-g-((d1-dg:ℕ):ℚ))*wY+1
  h2Lead : (∑ i,((2*k i-2-r i-(d2-dg):ℕ):ℚ))≤(c-2-g-((d2-dg:ℕ):ℚ))*wY+2
  rf : (∑ i,(profileOrder mode dg ds (k i) (r i):ℚ))≤((dg*(c-ds)+ds*g))*wY

private theorem sum_fit_eq {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (f : I → ℕ) :
    (∑ i,fit (decide (i∈S)) (f i))=∑ i∈S,f i := by
  rw [show S=Finset.univ.filter (·∈S) by ext i; simp, Finset.sum_filter]
  simp [fit]

theorem spatial {I : Type*} [Fintype I] [DecidableEq I] (n : Fintype.card I=N)
    (p : Plan) (hknee : 2 ≤ p.knee ∧ p.knee ≤ 40)
    (shape : Shape p.d2 p.dg p.d1 p.ds p.mode) (points : checkPoints p=true) (ok : Corners p)
    (span : p.lo<p.hi) (scale : 0<p.scale)
    (k r : I → ℕ) (S : Finset I) (c g : ℚ) (low : p.lo≤c) (high : c≤p.hi)
    (gl : (p.dg : ℚ)≤g) (gu : g≤top p.d2 p.dg p.d1 c) (h : Profile p.d2 p.dg p.d1 p.ds p.mode k r S c g) :
    p.delta+(∑ i,(rankFee p.d p.knee (k i):ℚ))/((N:ℚ)*1600)<quotient p c := by
  classical
  let v := p.dual
  let u (i : I) := rhs p (k i) (r i) (decide (i∈S))
  have pt := Finset.sum_le_sum (s:=Finset.univ) (fun (i : I) _ =>
    point_sound p hknee shape points (k i) (r i) (h.rcap i) (decide (i∈S)))
  change (∑ i, (p.scale*rankFee p.d p.knee (k i)+1600*fit (decide (i∈S)) v.ua))≤
    (∑ i,(p.offset+1600*u i)) at pt
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
    nsmul_eq_mul,Nat.cast_id] at pt
  have pq : (p.scale:ℚ)*(∑ i,(rankFee p.d p.knee (k i):ℚ))+1600*(S.card:ℚ)*v.ua≤
      (N:ℚ)*p.offset+1600*(∑ i,(u i:ℚ)) := by
    exact_mod_cast (show p.scale*(∑ i,rankFee p.d p.knee (k i))+1600*S.card*v.ua≤N*p.offset+1600*(∑ i,u i) by
      simpa only [mul_assoc] using pt)
  have expr : (∑ i,u i) =
      v.vg*(∑ i∈S,r i)+v.vh1*(∑ i∈S,(2*k i-1-r i))+v.vh2*(∑ i∈S,(2*k i-2-r i))+
      v.vlcg*(∑ i,B6407ParityT3.charge p.d2 p.dg p.d1 (r i))+
      v.vlch1*(∑ i,(2*k i-1-r i-(p.d1-p.dg)))+
      v.vlch2*(∑ i,(2*k i-2-r i-(p.d2-p.dg)))+
      v.vrf0*(∑ i,profileOrder p.mode p.dg p.ds (k i) (r i)) := by
    dsimp only [u,v,rhs]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,sum_fit_eq,rfOrder_eq p shape]
  have eq := congrArg (fun n : ℕ => (n:ℚ)) expr
  push_cast at eq
  have lin : (∑ i,(u i:ℚ))-(S.card:ℚ)*v.ua≤rawLinear p c g := by
    rw [eq]
    change _≤rawLinear p c g
    unfold rawLinear
    have count : (A:ℚ)≤S.card := by exact_mod_cast h.many
    have h0 := mul_le_mul_of_nonneg_right count (Nat.cast_nonneg (α:=ℚ) v.ua)
    have h1 := mul_le_mul_of_nonneg_left h.gFit (Nat.cast_nonneg (α:=ℚ) v.vg)
    have h2 := mul_le_mul_of_nonneg_left h.h1Fit (Nat.cast_nonneg (α:=ℚ) v.vh1)
    have h3 := mul_le_mul_of_nonneg_left h.h2Fit (Nat.cast_nonneg (α:=ℚ) v.vh2)
    have h4 := mul_le_mul_of_nonneg_left h.gLead (Nat.cast_nonneg (α:=ℚ) v.vlcg)
    have h5 := mul_le_mul_of_nonneg_left h.h1Lead (Nat.cast_nonneg (α:=ℚ) v.vlch1)
    have h6 := mul_le_mul_of_nonneg_left h.h2Lead (Nat.cast_nonneg (α:=ℚ) v.vlch2)
    have h7 := mul_le_mul_of_nonneg_left h.rf (Nat.cast_nonneg (α:=ℚ) v.vrf0)
    dsimp only [v] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
    linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
  have sp : (0:ℚ)<p.scale := by exact_mod_cast scale
  have nn : (0:ℚ)<N := by decide
  have un : (∑ i,(rankFee p.d p.knee (k i):ℚ))/((N:ℚ)*1600) ≤
      (p.offset:ℚ)/(1600*p.scale)+rawLinear p c g/((N:ℚ)*p.scale) := by
    have raw : (p.scale:ℚ)*(∑ i,(rankFee p.d p.knee (k i):ℚ))≤(N:ℚ)*p.offset+1600*rawLinear p c g := by
      linarith only [pq,lin]
    apply (div_le_iff₀ (by positivity)).mpr
    have clean := (le_div_iff₀ sp).mpr (by linarith only [raw] :
      (∑ i,(rankFee p.d p.knee (k i):ℚ))*p.scale≤(N:ℚ)*p.offset+1600*rawLinear p c g)
    exact clean.trans (by field_simp [sp.ne',nn.ne']; ring_nf; exact le_rfl)
  have h := trapezoid p ok span c g low high gl gu
  unfold objective at h
  linarith only [h,un]

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402DimensionBudget B6402Moments B6402LocalMoments B6402SeedCoordinates B6402MixedDegree
open B6402FilteredJets (localWeight)
open B6407WeightedQuadratic (Model)
open B6410WeightedQuadratic (A mult mult_le)
open B6407HybridP64 (BadOn6407)
open BCHKSSubstitutionVanish
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1700000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def loss (p : Plan) : ℕ :=
  varsKerDExact wY p.W 8*(p.W/(wY-1)) + N*rankKerD (40+(p.knee-1)*p.d) 8*(208+8+2*(40+(p.knee-1)*p.d))

def degree (p : Plan) : ℕ := (2*p.W+8*(p.WFhi-2*(wY-1)))/wY

def height (p : Plan) : ℕ := 2*p.T+8*208

structure Valid (p : Plan) : Prop where
  span : p.lo<p.hi
  dcap : p.d≤40
  knee : 2 ≤ p.knee ∧ p.knee ≤ 40
  shape : Shape p.d2 p.dg p.d1 p.ds p.mode
  scale : 0<p.scale
  positive : 0<p.delta
  upper : p.hi*wY≤p.WFhi
  space : p.WFhi≤p.W
  globalCap : p.W/(wY-1)+208≤p.T
  localCap : 8+2*(40+(p.knee-1)*p.d)+208≤p.T
  cost : (loss p:ℚ)≤p.delta*N*1600*p.T
  load : p.W+p.d*(p.WFhi-(wY-1))<(2*40+(2*p.knee-3)*p.d)*A
  points : checkPoints p=true
  corners : Corners p

private theorem global_cost (W s : ℕ) :
    gMoment wY W s≤varsKerDExact wY W s*(W/(wY-1)) := by
  unfold gMoment
  rw [←global_moment _ _ _ (by decide)]
  calc (∑ e : KerDIdx wY W s,grade e.1) ≤ ∑ _e : KerDIdx wY W s,W/(wY-1) :=
    Finset.sum_le_sum fun e _ => global_grade_le _ _ _ (by decide) e
  _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_kerDIdx _ _ _ (by decide),Nat.cast_id]

private theorem local_cost (m s : ℕ) : localMoment m s≤rankKerD m s*(s+2*m) := by
  rw [←local_moment]
  calc (∑ e : LocalBasisIdx m s,localWeight e.1) ≤ ∑ _e : LocalBasisIdx m s,(s+2*m) :=
    Finset.sum_le_sum fun e _ => local_grade_le _ _ e
  _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_localBasisIdx,Nat.cast_id]

private theorem rank_aux (μ k : ℕ) : rankKerD (μ-k) 6≤rankKerD μ 8 :=
  (rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))

private theorem fee (d knee k T H : ℕ) (hd : d≤40) (ht : H≤T) (hh : H≤208) :
    localSize (mult 40 d knee k) 8 1 T-localSize (mult 40 d knee k-k) 6 1 (T-H) ≤
      (rankFee d knee k:ℤ)*(T+1)+(rankKerD (40+(knee-1)*d) 8:ℤ)*((208+8+2*(40+(knee-1)*d):ℕ):ℤ) := by
  let μ := mult 40 d knee k
  let a := rankKerD (μ-k) 6
  have μmax : μ≤40+(knee-1)*d := mult_le 40 d knee k hd
  have A : a≤rankKerD (40+(knee-1)*d) 8 :=
    (rank_aux μ k).trans (rankKerD_mono_left _ μmax)
  have L := local_cost (μ-k) 6
  have LL : localMoment (μ-k) 6+a*H≤rankKerD (40+(knee-1)*d) 8*(208+8+2*(40+(knee-1)*d)) := by
    have h₁ : 6+2*(μ-k)+H≤208+8+2*(40+(knee-1)*d) := by omega
    have h₂ := Nat.mul_le_mul A h₁
    rw [Nat.mul_add] at h₂
    exact (Nat.add_le_add_right L _).trans h₂
  have e : (rankFee d knee k:ℤ)=(rankKerD μ 8:ℤ)-a := by
    rw [rankFee_eq]
    exact Nat.cast_sub (rank_aux μ k)
  have LC : (localMoment (μ-k) 6:ℤ)+a*H≤
      (rankKerD (40+(knee-1)*d) 8:ℤ)*((208+8+2*(40+(knee-1)*d):ℕ):ℤ) := by exact_mod_cast LL
  have nn : (0:ℤ)≤localMoment μ 8 := Int.natCast_nonneg _
  change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
  unfold localSize
  rw [e,Nat.cast_sub ht]
  dsimp only [a] at LC ⊢
  simp only [Nat.cast_one,one_mul]
  nlinarith only [LC,nn]

theorem graded {E : Type*} [Fintype E] (n : Fintype.card E=N) (p : Plan) (ok : Valid p)
    (WF H : ℕ) (ht : H≤p.T) (hh : H≤208) (k : E → ℕ)
    (surplus : p.delta+(∑ i,(rankFee p.d p.knee (k i):ℚ))/((N:ℚ)*1600) <
      ((varsKerDExact wY p.W 8:ℚ)-varsKerDExact wY (p.W-WF) 6)/((N:ℚ)*1600)) :
    (∑ i,(localSize (mult 40 p.d p.knee (k i)) 8 1 p.T -
      localSize (mult 40 p.d p.knee (k i)-k i) 6 1 (p.T-H))) <
      sourceSize wY p.W 8 1 p.T - sourceSize wY (p.W-WF) 6 1 (p.T-H) := by
  have npos : (0:ℚ)<(N:ℚ)*1600 := by norm_num [N]
  have paid := mul_lt_mul_of_pos_right surplus npos
  rw [add_mul,div_mul_cancel₀ _ npos.ne',div_mul_cancel₀ _ npos.ne'] at paid
  have strict := mul_lt_mul_of_pos_right paid (by positivity : (0:ℚ)<p.T+1)
  have slack := mul_le_mul_of_nonneg_left
    (show (p.T:ℚ)≤p.T+1 by linarith) (mul_nonneg ok.positive.le npos.le)
  have lc := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈(Finset.univ : Finset E)) =>
    fee p.d p.knee (k i) p.T H ok.dcap ht hh)
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at lc
  have localQ : (∑ i,((localSize (mult 40 p.d p.knee (k i)) 8 1 p.T -
      localSize (mult 40 p.d p.knee (k i)-k i) 6 1 (p.T-H)):ℤ):ℚ) ≤
      (∑ i,(rankFee p.d p.knee (k i):ℚ))*(p.T+1)+(N:ℚ)*(rankKerD (40+(p.knee-1)*p.d) 8:ℚ)*((208+8+2*(40+(p.knee-1)*p.d):ℕ):ℚ) := by
    have hq := (Int.cast_le (R:=ℚ)).mpr lc
    push_cast at hq ⊢
    nlinarith only [hq]
  have gc : (gMoment wY p.W 8:ℚ)≤(varsKerDExact wY p.W 8:ℚ)*(p.W/(wY-1):ℕ) := by
    exact_mod_cast global_cost p.W 8
  have cof : (varsKerDExact wY (p.W-WF) 6:ℚ)*(p.T-H+1)≤
      (varsKerDExact wY (p.W-WF) 6:ℚ)*(p.T+1) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have cm : (0:ℚ)≤gMoment wY (p.W-WF) 6 := by positivity
  have lossOK := ok.cost
  unfold loss at lossOK
  push_cast at lossOK
  have sc : ((sourceSize wY p.W 8 1 p.T-sourceSize wY (p.W-WF) 6 1 (p.T-H):ℤ):ℚ) =
      (varsKerDExact wY p.W 8:ℚ)*(p.T+1)-gMoment wY p.W 8-
      ((varsKerDExact wY (p.W-WF) 6:ℚ)*((p.T:ℚ)-H+1)-gMoment wY (p.W-WF) 6) := by
    unfold sourceSize
    push_cast [Nat.cast_sub ht]
    ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw [sc]
  push_cast at localQ ⊢
  nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]

theorem from_plan {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F≤208)
    (p : Plan) (ok : Valid p) (r : I → ℕ) (S : Finset I) (g : ℚ)
    (lo : p.lo≤(f.WF:ℚ)/wY) (hi : (f.WF:ℚ)/wY≤p.hi) (gl : (p.dg:ℚ)≤g) (gu : g≤top p.d2 p.dg p.d1 ((f.WF:ℚ)/wY))
    (geom : Profile p.d2 p.dg p.d1 p.ds p.mode f.k r S ((f.WF:ℚ)/wY) g) :
    ∃ R : BiPoly (Polynomial K), R≠0 ∧ R.natDegree≤degree p ∧
      (∀ j a,((R.coeff j).coeff a).natDegree≤height p) ∧
      ∀ (z : K) (P : K[X]) (Az : Finset I), P.natDegree≤wY → A≤Az.card →
        (∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
        evalContact (evalZContact f.F z) P=0 → triEval (f.F.coeff 1) z P≠0 → triEval R z P=0 := by
  have n : Fintype.card I=N := by rw [BinaryIRSProfile.card_index]; rfl
  have pos : (0:ℚ)<wY := by decide
  have wf : f.WF≤p.WFhi := by
    exact_mod_cast ((div_le_iff₀ pos).mp hi).trans ok.upper
  have ww := wf.trans ok.space
  have span := spatial n p ok.knee ok.shape ok.points ok.corners ok.span ok.scale f.k r S _ g lo hi gl gu geom
  have hQ := B6402ProfileSecant.vquotLbQ_le_exact p.W 2 40 8 f.WF (by decide) ww
    (show (f.WF:ℚ)/wY*wY≤f.WF by rw [div_mul_cancel₀ _ pos.ne'])
  have hs : p.delta+(∑ i,(rankFee p.d p.knee (f.k i):ℚ))/((N:ℚ)*1600) <
      ((varsKerDExact wY p.W 8:ℚ)-varsKerDExact wY (p.W-f.WF) 6)/((N:ℚ)*1600) := by
    change _≤((varsKerDExact wY p.W 8:ℚ)-varsKerDExact wY (p.W-f.WF) 6)/((N:ℚ)*40*40) at hQ
    rw [show (N:ℚ)*40*40=(N:ℚ)*1600 by ring] at hQ
    exact span.trans_le hQ
  have ht : mixed 1 f.F≤p.T := seed.trans ((Nat.le_add_left _ _).trans ok.globalCap)
  have cg : p.W/(wY-1)≤p.T-mixed 1 f.F+1 :=
    (Nat.le_sub_of_add_le ((Nat.add_le_add_left seed _).trans ok.globalCap)).trans (Nat.le_succ _)
  have cl : 8+2*(40+(p.knee-1)*p.d)≤p.T-mixed 1 f.F+1 :=
    (Nat.le_sub_of_add_le ((Nat.add_le_add_left seed _).trans ok.localCap)).trans (Nat.le_succ _)
  exact B6410WeightedQuadratic.resultant_bound f 40 8 p.d p.knee p.W p.T p.WFhi ok.dcap (by decide)
    wf ok.space seed ht cg cl (graded n p ok f.WF _ ht seed f.k hs) ok.load

def Priced (p : Plan) : Prop :=
  max (height p:ℚ) (B6410ArkLib.arklibBoundPowQ 1 (degree p) (height p))≤1000000000000000000 ∧
  degree p≤99950 ∧ height p<2^192

def Covers (d2 dg d1 ds mode : ℕ) (l u : ℚ) : Prop :=
  ∀ c : ℚ, l≤c → c≤u → ∃ p : Plan, Valid p ∧ Priced p ∧
    p.d2 = d2 ∧ p.dg = dg ∧ p.d1 = d1 ∧ p.ds = ds ∧ p.mode = mode ∧ p.lo≤c ∧ c≤p.hi

theorem cover_leaf (p : Plan) (ok : Valid p) (price : Priced p) :
    Covers p.d2 p.dg p.d1 p.ds p.mode p.lo p.hi :=
  fun _ lo hi => ⟨p,ok,price,rfl,rfl,rfl,rfl,rfl,lo,hi⟩

theorem join {d2 dg d1 ds mode : ℕ} {l p u : ℚ}
    (left : Covers d2 dg d1 ds mode l p) (right : Covers d2 dg d1 ds mode p u) :
    Covers d2 dg d1 ds mode l u := by
  intro c low high
  rcases le_total c p with mid | mid
  · exact left c low mid
  · exact right c mid high

theorem labels_of_cover {d2 dg d1 ds mode : ℕ} {l u : ℚ} (cover : Covers d2 dg d1 ds mode l u)
    {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F≤208)
    (r : I → ℕ) (fits : Finset I) (g : ℚ)
    (lo : l≤(f.WF:ℚ)/wY) (hi : (f.WF:ℚ)/wY≤u)
    (gl : (dg:ℚ)≤g) (gu : g≤top d2 dg d1 ((f.WF:ℚ)/wY))
    (geom : Profile d2 dg d1 ds mode f.k r fits ((f.WF:ℚ)/wY) g)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (matchP : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (nonzero : ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    (S.card:ℚ)≤1000000000000000000 := by
  obtain ⟨p,ok,price,rfl,rfl,rfl,rfl,rfl,low,high⟩ := cover _ lo hi
  obtain ⟨R,ne,rb,cap,zero⟩ := from_plan f seed p ok r fits g low high gl gu geom
  apply le_trans _ price.1
  exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
    (fun z hz => zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
    many (fun z hz i hi => by simpa only [pow_one] using matchP z hz i hi) bad


def firstRecovery (c : T3Cert) : Bool :=
  c.d2 == 6 && c.dg == 6 && c.d1 == 7 && c.hasDStar && c.dStar == 8 && c.mode == 0 &&
    c.cLoNum == 8388598 && c.cLoDen == 1048575 && c.cHiNum == 89 && c.cHiDen == 10

def secondRecovery (c : T3Cert) : Bool :=
  c.d2 == 8 && c.dg == 4 && c.d1 == 10 && c.hasDStar && c.dStar == 11 && c.mode == 0 &&
    c.cLoNum == 11534323 && c.cLoDen == 1048575 && c.cHiNum == 111 && c.cHiDen == 10

def thirdRecovery (c : T3Cert) : Bool :=
  c.d2 == 8 && c.dg == 8 && c.d1 == 9 && c.hasDStar && c.dStar == 10 && c.mode == 1 &&
    c.cLoNum == 10485748 && c.cLoDen == 1048575 && c.cHiNum == 74448821 && c.cHiDen == 4194300

def fourthRecovery (c : T3Cert) : Bool :=
  c.d2 == 6 && c.dg == 6 && c.d1 == 8 && c.hasDStar && c.dStar == 9 && c.mode == 0 &&
    c.cLoNum == 9437173 && c.cLoDen == 1048575 && c.cHiNum == 1979 && c.cHiDen == 100

def scalarRecovery (c : T2Cert) : Bool :=
  c.d1 == 1 && c.d2 == 0 && c.cLoNum == 2097148 && c.cLoDen == 1048575 && c.cHiNum == 1979 && c.cHiDen == 100

def recoveryRow (c : T3Cert) : Bool :=
  (firstRecovery c || secondRecovery c || thirdRecovery c) || fourthRecovery c

def Recovery {E : Type*} [Fintype E] (WF : ℕ) (k : E → ℕ) (fits : Finset E) : Prop :=
  (∃ r : E → ℕ, ∃ g : ℚ, (8388598:ℚ)/1048575 ≤ (WF:ℚ)/wY ∧ (WF:ℚ)/wY ≤ 89/10 ∧
    6 ≤ g ∧ g ≤ top 6 6 7 ((WF:ℚ)/wY) ∧ Profile 6 6 7 8 0 k r fits ((WF:ℚ)/wY) g) ∨
  (∃ r : E → ℕ, ∃ g : ℚ, (11534323:ℚ)/1048575 ≤ (WF:ℚ)/wY ∧ (WF:ℚ)/wY ≤ 111/10 ∧
    4 ≤ g ∧ g ≤ top 8 4 10 ((WF:ℚ)/wY) ∧ Profile 8 4 10 11 0 k r fits ((WF:ℚ)/wY) g) ∨
  (∃ r : E → ℕ, ∃ g : ℚ, (10485748:ℚ)/1048575 ≤ (WF:ℚ)/wY ∧ (WF:ℚ)/wY ≤ 74448821/4194300 ∧
    8 ≤ g ∧ g ≤ top 8 8 9 ((WF:ℚ)/wY) ∧ Profile 8 8 9 10 1 k r fits ((WF:ℚ)/wY) g) ∨
  (∃ r : E → ℕ, ∃ g : ℚ, (9437173:ℚ)/1048575 ≤ (WF:ℚ)/wY ∧ (WF:ℚ)/wY ≤ 1979/100 ∧
    6 ≤ g ∧ g ≤ top 6 6 8 ((WF:ℚ)/wY) ∧ Profile 6 6 8 9 0 k r fits ((WF:ℚ)/wY) g) ∨
  (∃ r : E → ℕ, ∃ g : ℚ, (2097148:ℚ)/1048575 ≤ (WF:ℚ)/wY ∧ (WF:ℚ)/wY ≤ 1979/100 ∧
    0 ≤ g ∧ g ≤ top 0 0 1 ((WF:ℚ)/wY) ∧ Profile 0 0 1 1 0 k r fits ((WF:ℚ)/wY) g)


/-- The three tagged table rows provide the fitted and leading-order bounds
needed by their tilted interpolation plans. -/
theorem recovery_of_row {E : Type*} [Fintype E] (c : T3Cert) (W_F d2 dg d1 : ℕ)
    (k rr : E → ℕ) (Az : Finset E) (cgVal : ℚ)
    (recover : recoveryRow c = true)
    (hcd2 : c.d2 = d2) (hcdg : c.dg = dg) (hcd1 : c.d1 = d1)
    (hc_lo : (c.cLoNum : ℚ) / c.cLoDen ≤ (W_F : ℚ) / wY)
    (hc_hi : (W_F : ℚ) / wY ≤ (c.cHiNum : ℚ) / c.cHiDen)
    (hcg_lo : (dg : ℚ) ≤ cgVal)
    (hcg_hi : cgVal ≤ max (dg : ℚ) ((W_F : ℚ) / (wY : ℚ) -
        ((max (2 + (d2 - dg)) (1 + (d1 - dg)) : ℕ) : ℚ) + 2 / (wY : ℚ)))
    (hrr_le : ∀ i, rr i ≤ 2 * k i) (hAz : A ≤ Az.card)
    (hg_sum : (∑ i ∈ Az, (rr i : ℚ)) ≤ cgVal * (wY : ℚ))
    (hh1_sum : (∑ i ∈ Az, ((2 * k i - 1 - rr i : ℕ) : ℚ)) ≤ ((W_F : ℚ) / (wY : ℚ) - 1 - cgVal) * (wY : ℚ) + 1)
    (hh2_sum : (∑ i ∈ Az, ((2 * k i - 2 - rr i : ℕ) : ℚ)) ≤ ((W_F : ℚ) / (wY : ℚ) - 2 - cgVal) * (wY : ℚ) + 2)
    (hlcg_sum : (∑ i : E, ((B6407ParityT3.charge d2 dg d1 (rr i)) : ℚ)) ≤ (cgVal - (dg : ℚ)) * (wY : ℚ))
    (hlch1_sum : (∑ i : E, ((2 * k i - 1 - rr i - (d1 - dg) : ℕ) : ℚ)) ≤
        ((W_F : ℚ) / (wY : ℚ) - 1 - cgVal - ((d1 - dg : ℕ) : ℚ)) * (wY : ℚ) + 1)
    (hlch2_sum : (∑ i : E, ((2 * k i - 2 - rr i - (d2 - dg) : ℕ) : ℚ)) ≤
        ((W_F : ℚ) / (wY : ℚ) - 2 - cgVal - ((d2 - dg : ℕ) : ℚ)) * (wY : ℚ) + 2)
    (hrf0 : c.hasDStar = true →
      let dStarEff : ℕ := if c.mode == 3 then c.dStar - 1 else c.dStar
      (∑ i : E, (t3Vrf0Ord c.mode c.dg dStarEff (k i) (rr i) : ℚ)) ≤
        ((c.dg : ℚ) * ((W_F : ℚ) / (wY : ℚ) - (dStarEff : ℚ)) + (dStarEff : ℚ) * cgVal) * (wY : ℚ)) :
    Recovery W_F k Az := by
  rcases Bool.or_eq_true_iff.mp recover with old | more
  ·
    have hr := Bool.or_eq_true_iff.mp old
    rcases hr with fst12 | trd
    · rcases Bool.or_eq_true_iff.mp fst12 with fst | snd
      · simp only [firstRecovery, Bool.and_eq_true, beq_iff_eq] at fst
        have e2 : c.d2 = 6 := by clear * - fst; tauto
        have eg : c.dg = 6 := by clear * - fst; tauto
        have e1 : c.d1 = 7 := by clear * - fst; tauto
        have hasStar : c.hasDStar = true := by clear * - fst; tauto
        have star : c.dStar = 8 := by clear * - fst; tauto
        have mode : c.mode = 0 := by clear * - fst; tauto
        have loN : c.cLoNum = 8388598 := by clear * - fst; tauto
        have loD : c.cLoDen = 1048575 := by clear * - fst; tauto
        have hiN : c.cHiNum = 89 := by clear * - fst; tauto
        have hiD : c.cHiDen = 10 := by clear * - fst; tauto
        refine Or.inl ⟨rr,cgVal,?_,?_,?_,?_,?_⟩
        · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
        · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
        · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
        · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,positiveTop,Nat.cast_ofNat, if_neg (by decide : (6:ℕ) ≠ 0),if_neg (by decide : (4:ℕ) ≠ 0),if_neg (by decide : (8:ℕ) ≠ 0), ↓reduceIte] using hcg_hi
        · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
          · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
          · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
          · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
          · have b := hrf0 hasStar
            rw [eg,star,mode] at b
            simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat,profileOrder,if_neg (by decide : (6:ℕ) ≠ 0),if_neg (by decide : (4:ℕ) ≠ 0),if_neg (by decide : (8:ℕ) ≠ 0),↓reduceIte] using b
      · simp only [secondRecovery, Bool.and_eq_true, beq_iff_eq] at snd
        have e2 : c.d2 = 8 := by clear * - snd; tauto
        have eg : c.dg = 4 := by clear * - snd; tauto
        have e1 : c.d1 = 10 := by clear * - snd; tauto
        have hasStar : c.hasDStar = true := by clear * - snd; tauto
        have star : c.dStar = 11 := by clear * - snd; tauto
        have mode : c.mode = 0 := by clear * - snd; tauto
        have loN : c.cLoNum = 11534323 := by clear * - snd; tauto
        have loD : c.cLoDen = 1048575 := by clear * - snd; tauto
        have hiN : c.cHiNum = 111 := by clear * - snd; tauto
        have hiD : c.cHiDen = 10 := by clear * - snd; tauto
        refine Or.inr (Or.inl ⟨rr,cgVal,?_,?_,?_,?_,?_⟩)
        · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
        · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
        · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
        · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,positiveTop,Nat.cast_ofNat, if_neg (by decide : (6:ℕ) ≠ 0),if_neg (by decide : (4:ℕ) ≠ 0),if_neg (by decide : (8:ℕ) ≠ 0), ↓reduceIte] using hcg_hi
        · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
          · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
          · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
          · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
          · have b := hrf0 hasStar
            rw [eg,star,mode] at b
            simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat,profileOrder,if_neg (by decide : (6:ℕ) ≠ 0),if_neg (by decide : (4:ℕ) ≠ 0),if_neg (by decide : (8:ℕ) ≠ 0),↓reduceIte] using b
    · simp only [thirdRecovery, Bool.and_eq_true, beq_iff_eq] at trd
      have e2 : c.d2 = 8 := by clear * - trd; tauto
      have eg : c.dg = 8 := by clear * - trd; tauto
      have e1 : c.d1 = 9 := by clear * - trd; tauto
      have hasStar : c.hasDStar = true := by clear * - trd; tauto
      have star : c.dStar = 10 := by clear * - trd; tauto
      have mode : c.mode = 1 := by clear * - trd; tauto
      have loN : c.cLoNum = 10485748 := by clear * - trd; tauto
      have loD : c.cLoDen = 1048575 := by clear * - trd; tauto
      have hiN : c.cHiNum = 74448821 := by clear * - trd; tauto
      have hiD : c.cHiDen = 4194300 := by clear * - trd; tauto
      refine Or.inr (Or.inr (Or.inl ⟨rr,cgVal,?_,?_,?_,?_,?_⟩))
      · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
      · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
      · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,positiveTop,Nat.cast_ofNat, if_neg (by decide : (6:ℕ) ≠ 0),if_neg (by decide : (4:ℕ) ≠ 0),if_neg (by decide : (8:ℕ) ≠ 0), ↓reduceIte] using hcg_hi
      · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
        · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
        · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
        · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
        · have b := hrf0 hasStar
          rw [eg,star,mode] at b
          simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat,profileOrder,if_neg (by decide : (6:ℕ) ≠ 0),if_neg (by decide : (4:ℕ) ≠ 0),if_neg (by decide : (8:ℕ) ≠ 0),↓reduceIte] using b
  · simp only [fourthRecovery, Bool.and_eq_true, beq_iff_eq] at more
    have e2 : c.d2 = 6 := by clear * - more; tauto
    have eg : c.dg = 6 := by clear * - more; tauto
    have e1 : c.d1 = 8 := by clear * - more; tauto
    have hasStar : c.hasDStar = true := by clear * - more; tauto
    have star : c.dStar = 9 := by clear * - more; tauto
    have mode : c.mode = 0 := by clear * - more; tauto
    have loN : c.cLoNum = 9437173 := by clear * - more; tauto
    have loD : c.cLoDen = 1048575 := by clear * - more; tauto
    have hiN : c.cHiNum = 1979 := by clear * - more; tauto
    have hiD : c.cHiDen = 100 := by clear * - more; tauto
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rr,cgVal,?_,?_,?_,?_,?_⟩)))
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,positiveTop,Nat.cast_ofNat, if_neg (by decide : (6:ℕ) ≠ 0),if_neg (by decide : (4:ℕ) ≠ 0),if_neg (by decide : (8:ℕ) ≠ 0), ↓reduceIte] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat,profileOrder,if_neg (by decide : (6:ℕ) ≠ 0),if_neg (by decide : (4:ℕ) ≠ 0),if_neg (by decide : (8:ℕ) ≠ 0),↓reduceIte] using b


theorem recovery_of_scalar {E : Type*} [Fintype E] (c : T2Cert) (W_F : ℕ) (k : E → ℕ) (Az : Finset E)
    (tag : scalarRecovery c = true)
    (lo : (c.cLoNum:ℚ)/c.cLoDen≤(W_F:ℚ)/wY) (hi : (W_F:ℚ)/wY≤(c.cHiNum:ℚ)/c.cHiDen)
    (many : A≤Az.card)
    (f1 : (∑ i∈Az,((2*k i-1:ℕ):ℚ))≤((W_F:ℚ)/wY-1)*wY+1)
    (f2 : (∑ i∈Az,((2*k i-2:ℕ):ℚ))≤((W_F:ℚ)/wY-2)*wY+2)
    (l1 : (∑ i,((2*k i-1-c.d1:ℕ):ℚ))≤((W_F:ℚ)/wY-1-(c.d1:ℚ))*wY+1)
    (l2 : (∑ i,((2*k i-2-c.d2:ℕ):ℚ))≤((W_F:ℚ)/wY-2-(c.d2:ℚ))*wY+2) :
    Recovery W_F k Az := by
  simp only [scalarRecovery,Bool.and_eq_true,beq_iff_eq] at tag
  obtain ⟨⟨⟨⟨⟨a,b⟩,ln⟩,ld⟩,hn⟩,hd⟩ := tag
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨fun _ => 0,0,?_,?_,le_rfl,?_,?_⟩)))
  · simpa only [ln,ld,Nat.cast_ofNat] using lo
  · simpa only [hn,hd,Nat.cast_ofNat] using hi
  · simp [top]
  · refine ⟨fun i => Nat.zero_le _,many,?_,?_,?_,?_,?_,?_,?_⟩
    · simp
    · simpa using f1
    · simpa using f2
    · simp [B6407ParityT3.charge]
    · simpa [a] using l1
    · simpa [b] using l2
    · simp [profileOrder]

-- Generated plans follow (T calibrated for seedCap = 208 = D_ZF + 2).
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

def plan0_0 : Plan := ⟨(8388598/1048575), (22998741/2796200), 2, 5, 6, 6, 7, 8, 0, 124128549, 8624528, 1055385, 10000000000, 45098571428800, (42477514445451301167021104147/9709385450655716474880000000000), ⟨908482143, 153125000, 295982143, 0, 1792067326, 1792067326, 0, 17857143⟩⟩
theorem plan0_0_valid : Valid plan0_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan0_0_cover : Covers 6 6 7 8 0 (8388598/1048575) (22998741/2796200) :=
  cover_leaf plan0_0 plan0_0_valid (by unfold Priced; decide +kernel)

def plan0_1 : Plan := ⟨(22998741/2796200), (35441831/4194300), 2, 5, 6, 6, 7, 8, 0, 123656689, 8860458, 34506233, 10000000000, 45098571424000, (1289927510128841113044330859/9675495670599615774720000000000), ⟨142857143, 0, 142857143, 0, 913950893, 913950893, 0, 17857143⟩⟩
theorem plan0_1_valid : Valid plan0_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan0_1_cover : Covers 6 6 7 8 0 (22998741/2796200) (35441831/4194300) :=
  cover_leaf plan0_1 plan0_1_valid (by unfold Priced; decide +kernel)

def plan0_2 : Plan := ⟨(35441831/4194300), (72771101/8388600), 2, 7, 6, 6, 7, 8, 0, 135038485, 9096388, 44733546, 10000000000, 53035714272000, (141851482358815161169230223/1119559136025111429120000000000), ⟨0, 0, 0, 0, 467187500, 645758929, 0, 22321429⟩⟩
theorem plan0_2_valid : Valid plan0_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan0_2_cover : Covers 6 6 7 8 0 (35441831/4194300) (72771101/8388600) :=
  cover_leaf plan0_2 plan0_2_valid (by unfold Priced; decide +kernel)

def plan0_3 : Plan := ⟨(72771101/8388600), (89/10), 2, 9, 6, 6, 7, 8, 0, 146420281, 9332318, 2132667, 10000000000, 61612857369600, (2682958654838967061776376093/831192595515964391424000000000), ⟨0, 0, 0, 0, 228993056, 443278770, 0, 26785714⟩⟩
theorem plan0_3_valid : Valid plan0_3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan0_3_cover : Covers 6 6 7 8 0 (72771101/8388600) (89/10) :=
  cover_leaf plan0_3 plan0_3_valid (by unfold Priced; decide +kernel)

theorem cover0 : Covers 6 6 7 8 0 (8388598/1048575) (89/10) := (join (join plan0_0_cover plan0_1_cover) (join plan0_2_cover plan0_3_cover))

def plan1_0 : Plan := ⟨(11534323/1048575), (111/10), 2, 5, 8, 4, 10, 11, 0, 118099239, 11639183, 477503, 10000000000, 46480333364800, (268516181882907225854883/28694704572858368000000000), ⟨426250000, 0, 71041667, 0, 2356250000, 2427291667, 0, 6458333⟩⟩
theorem plan1_0_valid : Valid plan1_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan1_0_cover : Covers 8 4 10 11 0 (11534323/1048575) (111/10) :=
  cover_leaf plan1_0 plan1_0_valid (by unfold Priced; decide +kernel)

theorem cover1 : Covers 8 4 10 11 0 (11534323/1048575) (111/10) := plan1_0_cover

def plan2_0 : Plan := ⟨(10485748/1048575), (22696571/2164800), 1, 6, 8, 8, 9, 10, 1, 121926844, 10993652, 1511369, 10000000000, 45220040320000, (1762429880578670813573793133/656711107869923082240000000000), ⟨2394375385, 229837554, 1015350062, 0, 1045893838, 723443792, 0, 46306246⟩⟩
theorem plan2_0_valid : Valid plan2_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_0_cover : Covers 8 8 9 10 1 (10485748/1048575) (22696571/2164800) :=
  cover_leaf plan2_0 plan2_0_valid (by unfold Priced; decide +kernel)

def plan2_1 : Plan := ⟨(22696571/2164800), (1439693231/134217600), 2, 9, 8, 8, 9, 10, 1, 142589709, 11247604, 3061165, 10000000000, 61784286038400, (5980513729575789124026130109/2713682800616606269440000000000), ⟨0, 0, 0, 0, 129017857, 396875000, 0, 26785714⟩⟩
theorem plan2_1_valid : Valid plan2_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_1_cover : Covers 8 8 9 10 1 (22696571/2164800) (1439693231/134217600) :=
  cover_leaf plan2_1 plan2_1_valid (by unfold Priced; decide +kernel)

def plan2_2 : Plan := ⟨(1439693231/134217600), (24536651/2236960), 2, 9, 8, 8, 9, 10, 1, 142081805, 11501556, 5116372, 10000000000, 61784286038400, (303926310995289552663346410499/230889504045858627256320000000000), ⟨0, 0, 0, 0, 129017857, 396875000, 0, 26785714⟩⟩
theorem plan2_2_valid : Valid plan2_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_2_cover : Covers 8 8 9 10 1 (1439693231/134217600) (24536651/2236960) :=
  cover_leaf plan2_2 plan2_2_valid (by unfold Priced; decide +kernel)

def plan2_3 : Plan := ⟨(24536651/2236960), (200277797/16777200), 0, 5, 8, 8, 9, 10, 1, 118536559, 12517363, 1094698, 10000000000, 41006666662400, (6722060779545458886712531477/2275885596196491755520000000000), ⟨0, 0, 0, 0, 0, 776041667, 0, 77604167⟩⟩
theorem plan2_3_valid : Valid plan2_3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_3_cover : Covers 8 8 9 10 1 (24536651/2236960) (200277797/16777200) :=
  cover_leaf plan2_3 plan2_3_valid (by unfold Priced; decide +kernel)

def plan2_4 : Plan := ⟨(200277797/16777200), (38797271/2796200), 0, 5, 8, 8, 9, 10, 1, 118536559, 14548977, 179591, 10000000000, 41006666662400, (69207093683573170000842383729/3844032461924498145280000000000), ⟨0, 0, 0, 0, 0, 776041667, 0, 77604167⟩⟩
theorem plan2_4_valid : Valid plan2_4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_4_cover : Covers 8 8 9 10 1 (200277797/16777200) (38797271/2796200) :=
  cover_leaf plan2_4 plan2_4_valid (by unfold Priced; decide +kernel)

def plan2_5 : Plan := ⟨(38797271/2796200), (74448821/4194300), 0, 5, 8, 8, 9, 10, 1, 118536559, 18612206, 69274, 10000000000, 41006666662400, (368087076798240726877721964197/7886277255443628687360000000000), ⟨0, 0, 0, 0, 0, 776041667, 0, 77604167⟩⟩
theorem plan2_5_valid : Valid plan2_5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_5_cover : Covers 8 8 9 10 1 (38797271/2796200) (74448821/4194300) :=
  cover_leaf plan2_5 plan2_5_valid (by unfold Priced; decide +kernel)

theorem cover2 : Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300) := (join (join (join plan2_0_cover plan2_1_cover) (join plan2_2_cover plan2_3_cover)) (join plan2_4_cover plan2_5_cover))

def plan3_0 : Plan := ⟨(9437173/1048575), (297/32), 1, 4, 6, 6, 8, 9, 0, 117261581, 9732087, 175547906, 1000000000000, 4029199999995200, (3044071720421/147260256865484800), ⟨0, 0, 0, 0, 106875000000, 121867966918, 49312500000, 5479166667⟩⟩

theorem plan3_0_valid : Valid plan3_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan3_0_cover : Covers 6 6 8 9 0 (9437173/1048575) (297/32) :=
  cover_leaf plan3_0 plan3_0_valid (by unfold Priced; decide +kernel)

def plan3_1 : Plan := ⟨(297/32), (77/8), 0, 2, 6, 6, 8, 9, 0, 118536559, 10092535, 171871493, 1000000000000, 3911000000025600, (2712290308103/144176258115174400), ⟨0, 0, 0, 0, 0, 0, 86250000000, 9583333333⟩⟩

theorem plan3_1_valid : Valid plan3_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan3_1_cover : Covers 6 6 8 9 0 (297/32) (77/8) :=
  cover_leaf plan3_1 plan3_1_valid (by unfold Priced; decide +kernel)

def plan3_2 : Plan := ⟨(77/8), (165/16), 0, 2, 6, 6, 8, 9, 0, 118536559, 10813430, 168923425, 1000000000000, 3911000000025600, (2712290308103/141703239434240000), ⟨0, 0, 0, 0, 0, 0, 86250000000, 9583333333⟩⟩

theorem plan3_2_valid : Valid plan3_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan3_2_cover : Covers 6 6 8 9 0 (77/8) (165/16) :=
  cover_leaf plan3_2 plan3_2_valid (by unfold Priced; decide +kernel)

def plan3_3 : Plan := ⟨(165/16), (373/32), 0, 2, 6, 6, 8, 9, 0, 118536559, 12222453, 162780725, 1000000000000, 3911000000025600, (2712290308103/136550369198080000), ⟨0, 0, 0, 0, 0, 0, 86250000000, 9583333333⟩⟩

theorem plan3_3_valid : Valid plan3_3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan3_3_cover : Covers 6 6 8 9 0 (165/16) (373/32) :=
  cover_leaf plan3_3 plan3_3_valid (by unfold Priced; decide +kernel)

def plan3_4 : Plan := ⟨(373/32), (115/8), 0, 2, 6, 6, 8, 9, 0, 118536559, 15073266, 151744687, 1000000000000, 3931800000000000, (2712290308103/127292669532569600), ⟨0, 0, 0, 0, 0, 0, 83812500000, 9312500000⟩⟩

theorem plan3_4_valid : Valid plan3_4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan3_4_cover : Covers 6 6 8 9 0 (373/32) (115/8) :=
  cover_leaf plan3_4 plan3_4_valid (by unfold Priced; decide +kernel)

def plan3_5 : Plan := ⟨(115/8), (1979/100), 0, 2, 6, 6, 8, 9, 0, 118536559, 20751300, 133989429, 1000000000000, 3931800000000000, (2712290308103/112398479602483200), ⟨0, 0, 0, 0, 0, 0, 83812500000, 9312500000⟩⟩

theorem plan3_5_valid : Valid plan3_5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan3_5_cover : Covers 6 6 8 9 0 (115/8) (1979/100) :=
  cover_leaf plan3_5 plan3_5_valid (by unfold Priced; decide +kernel)

theorem cover3 : Covers 6 6 8 9 0 (9437173/1048575) (1979/100) := (join (join (join plan3_0_cover plan3_1_cover) (join plan3_2_cover plan3_3_cover)) (join plan3_4_cover plan3_5_cover))

def plan4_0 : Plan := ⟨(2097148/1048575), (5/2), 1, 5, 0, 0, 1, 1, 0, 127335644, 2621438, 200575221, 1000000000000, 3726000000000000, (2708383914557/134603752278589440), ⟨128535798323, 0, 128535798323, 0, 237567048323, 109031250000, 0, 0⟩⟩

theorem plan4_0_valid : Valid plan4_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan4_0_cover : Covers 0 0 1 1 0 (2097148/1048575) (5/2) :=
  cover_leaf plan4_0 plan4_0_valid (by unfold Priced; decide +kernel)

def plan4_1 : Plan := ⟨(5/2), (89/32), 2, 12, 0, 0, 1, 1, 0, 177032701, 2916350, 143769740, 1000000000000, 7228000000000000, (810229133817/12060279911219200), ⟨0, 0, 0, 0, 77500000000, 77500000000, 0, 0⟩⟩

theorem plan4_1_valid : Valid plan4_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan4_1_cover : Covers 0 0 1 1 0 (5/2) (89/32) :=
  cover_leaf plan4_1 plan4_1_valid (by unfold Priced; decide +kernel)

def plan4_2 : Plan := ⟨(89/32), (49/16), 0, 2, 0, 0, 1, 1, 0, 118536559, 3211261, 210883198, 1000000000000, 3228000000000000, (2712290308103/176901648180838400), ⟨0, 0, 0, 0, 151875000000, 151875000000, 0, 0⟩⟩

theorem plan4_2_valid : Valid plan4_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan4_2_cover : Covers 0 0 1 1 0 (89/32) (49/16) :=
  cover_leaf plan4_2 plan4_2_valid (by unfold Priced; decide +kernel)

def plan4_3 : Plan := ⟨(49/16), (67/16), 0, 2, 0, 0, 1, 1, 0, 118536559, 4390908, 203056574, 1000000000000, 3228000000000000, (2712290308103/170336200110899200), ⟨0, 0, 0, 0, 151875000000, 151875000000, 0, 0⟩⟩

theorem plan4_3_valid : Valid plan4_3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan4_3_cover : Covers 0 0 1 1 0 (49/16) (67/16) :=
  cover_leaf plan4_3 plan4_3_valid (by unfold Priced; decide +kernel)

def plan4_4 : Plan := ⟨(67/16), (205/32), 0, 2, 0, 0, 1, 1, 0, 118536559, 6717434, 189025736, 1000000000000, 3228000000000000, (2712290308103/158566280121548800), ⟨0, 0, 0, 0, 151875000000, 151875000000, 0, 0⟩⟩

theorem plan4_4_valid : Valid plan4_4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan4_4_cover : Covers 0 0 1 1 0 (67/16) (205/32) :=
  cover_leaf plan4_4 plan4_4_valid (by unfold Priced; decide +kernel)

def plan4_5 : Plan := ⟨(205/32), (87/8), 0, 2, 0, 0, 1, 1, 0, 118536559, 11403254, 166074787, 1000000000000, 3241000000000000, (2712290308103/139313628682649600), ⟨0, 0, 0, 0, 147812500000, 147812500000, 0, 0⟩⟩

theorem plan4_5_valid : Valid plan4_5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan4_5_cover : Covers 0 0 1 1 0 (205/32) (87/8) :=
  cover_leaf plan4_5 plan4_5_valid (by unfold Priced; decide +kernel)

def plan4_6 : Plan := ⟨(87/8), (1979/100), 0, 2, 0, 0, 1, 1, 0, 118536559, 20751300, 133989429, 1000000000000, 3267000000000000, (2712290308103/112398479602483200), ⟨0, 0, 0, 0, 143750000000, 143750000000, 0, 0⟩⟩

theorem plan4_6_valid : Valid plan4_6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan4_6_cover : Covers 0 0 1 1 0 (87/8) (1979/100) :=
  cover_leaf plan4_6 plan4_6_valid (by unfold Priced; decide +kernel)

theorem cover4 : Covers 0 0 1 1 0 (2097148/1048575) (1979/100) := (join (join (join plan4_0_cover plan4_1_cover) (join plan4_2_cover plan4_3_cover)) (join (join plan4_4_cover plan4_5_cover) plan4_6_cover))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
