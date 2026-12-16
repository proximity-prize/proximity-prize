import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedQuadratic6407
import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import ProximityPrize.SubmissionBinaryLower.GroupOfGridRouting6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TiltedT3
open B6401Params hiding A
open B6401ContactKerD B6407IntSmallCerts
open B6407HybridP64 (A)
open B6407WeightedQuadratic (mult)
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
  W : ℕ
  WFhi : ℕ
  T : ℕ
  scale : ℕ
  offset : ℕ
  delta : ℚ
  dual : Weights

def rankFee (d k : ℕ) : ℕ :=
  rankKerD (mult 40 d k) 8-rankKerD (mult 40 d k-k) 6

def fit (hit : Bool) (a : ℕ) := if hit then a else 0

def rhs (p : Plan) (k r : ℕ) (hit : Bool) : ℕ :=
  p.dual.vg*fit hit r+p.dual.vh1*fit hit (2*k-1-r)+p.dual.vh2*fit hit (2*k-2-r)+
    p.dual.vlcg*(r-8)+p.dual.vlch1*(2*k-2-r)+p.dual.vlch2*(2*k-2-r)+
    p.dual.vrf0*t3Vrf0Ord 1 8 10 k r

def point (p : Plan) (k r : ℕ) (hit : Bool) : Prop :=
  p.scale*rankFee p.d k+1600*fit hit p.dual.ua ≤ p.offset+1600*rhs p k r hit

instance (p : Plan) (k r : ℕ) (hit : Bool) : Decidable (point p k r hit) :=
  inferInstanceAs (Decidable (_≤_))

def checkPoints (p : Plan) : Bool := (List.range 41).all fun k =>
  (List.range (2*k+1)).all fun r => decide (point p k r false) && decide (point p k r true)

private theorem fee_constant (d k : ℕ) (h : 40≤ k) : rankFee d k=rankKerD (40-d) 8 := by
  unfold rankFee mult
  rw [Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,Nat.sub_eq_zero_of_le ((Nat.sub_le _ _).trans h)]
  simp [rankKerD]

theorem point_sound (p : Plan) (checked : checkPoints p=true) (k r : ℕ) (hr : r≤2*k)
    (hit : Bool) : point p k r hit := by
  have bounded (a b : ℕ) (ha : a≤40) (hb : b≤2*a) : point p a b hit := by
    have h := (List.all_eq_true.mp checked) a (List.mem_range.mpr (by omega))
    have e := (Bool.and_eq_true _ _).mp ((List.all_eq_true.mp h) b (List.mem_range.mpr (by omega)))
    cases hit
    · exact of_decide_eq_true e.1
    · exact of_decide_eq_true e.2
  by_cases hk : k≤40
  · exact bounded k r hk hr
  · let r₀ := min r 80
    have rle : r₀≤ r := min_le_left _ _
    have hr₀ : r₀≤80 := min_le_right _ _
    have a₁ : 2*40-1-r₀≤2*k-1-r := by dsimp [r₀]; omega
    have a₂ : 2*40-2-r₀≤2*k-2-r := by dsimp [r₀]; omega
    have a₃ : r₀-8≤ r-8 := Nat.sub_le_sub_right rle _
    have al : t3Vrf0Ord 1 8 10 40 r₀≤ t3Vrf0Ord 1 8 10 k r := by
      rw [t3Vrf0Ord_eq_large _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
        t3Vrf0Ord_eq_large _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by omega)]
      omega
    have fit_mono {a b : ℕ} (h : a≤ b) : fit hit a≤ fit hit b := by cases hit <;> simp [fit,h]
    have growth : rhs p 40 r₀ hit≤ rhs p k r hit := by
      unfold rhs
      gcongr
      · exact fit_mono rle
      · exact fit_mono a₁
      · exact fit_mono a₂
    have h := bounded 40 r₀ le_rfl (by exact hr₀)
    unfold point at h ⊢
    rw [fee_constant p.d k (by omega),←fee_constant p.d 40 le_rfl]
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)

def rawLinear (p : Plan) (c g : ℚ) : ℚ :=
  -(p.dual.ua:ℚ)*A+
  p.dual.vg*(g*wY)+p.dual.vh1*((c-1-g)*wY+1)+p.dual.vh2*((c-2-g)*wY+2)+
  p.dual.vlcg*((g-8)*wY)+p.dual.vlch1*((c-2-g)*wY+1)+p.dual.vlch2*((c-2-g)*wY+2)+
  p.dual.vrf0*((8*(c-10)+10*g)*wY)

def objective (p : Plan) (c g : ℚ) : ℚ :=
  p.delta+(p.offset:ℚ)/(1600*p.scale)+rawLinear p c g/((N:ℚ)*p.scale)

def top (c : ℚ) : ℚ := max 8 (c-2+2/(wY:ℚ))

def quotient (p : Plan) (c : ℚ) : ℚ := B6402ProfileSecant.vquotLbQ p.W 2 40 8 c

def Corners (p : Plan) : Prop :=
  objective p p.lo 8< quotient p p.lo ∧ objective p p.lo (top p.lo)< quotient p p.lo ∧
  objective p p.hi 8< quotient p p.hi ∧ objective p p.hi (top p.hi)< quotient p p.hi

private theorem affine (p : Plan) (x y a b t : ℚ) :
    objective p ((1-t)*x+t*y) ((1-t)*a+t*b) = (1-t)*objective p x a+t*objective p y b := by
  unfold objective rawLinear
  ring

private theorem between {a b c d t : ℚ} (h₀ : 0≤ t) (h₁ : t≤1) (hl : a< c) (hr : b< d) :
    (1-t)*a+t*b<(1-t)*c+t*d := by
  by_cases h : t=0
  · simpa [h] using hl
  have pos : 0< t := lt_of_le_of_ne h₀ (Ne.symm h)
  have hm := mul_lt_mul_of_pos_left hr pos
  have he := mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr h₁)
  linarith

theorem trapezoid (p : Plan) (ok : Corners p) (span : p.lo< p.hi) (c g : ℚ)
    (low : p.lo≤ c) (high : c≤ p.hi) (gl : 8≤ g) (gu : g≤ top c) :
    objective p c g< quotient p c := by
  let t := (c-p.lo)/(p.hi-p.lo)
  have den : 0< p.hi-p.lo := sub_pos.mpr span
  have t₀ : 0≤ t := div_nonneg (sub_nonneg.mpr low) den.le
  have t₁ : t≤1 := (div_le_one den).mpr (sub_le_sub_right high _)
  have cl : c=(1-t)*p.lo+t*p.hi := by dsimp [t]; field_simp [den.ne']; ring
  let ceiling := (1-t)*top p.lo+t*top p.hi
  have mb : 8≤ ceiling := by
    have l := mul_le_mul_of_nonneg_left (le_max_left (8:ℚ) (p.lo-2+2/wY)) (sub_nonneg.mpr t₁)
    have r := mul_le_mul_of_nonneg_left (le_max_left (8:ℚ) (p.hi-2+2/wY)) t₀
    change (1-t)*8≤(1-t)*top p.lo at l
    change t*8≤ t*top p.hi at r
    dsimp only [ceiling]
    linarith
  have mc : g≤ ceiling := by
    refine gu.trans (max_le mb ?_)
    have l := mul_le_mul_of_nonneg_left (le_max_right (8:ℚ) (p.lo-2+2/wY)) (sub_nonneg.mpr t₁)
    have r := mul_le_mul_of_nonneg_left (le_max_right (8:ℚ) (p.hi-2+2/wY)) t₀
    change _≤(1-t)*top p.lo at l
    change _≤ t*top p.hi at r
    rw [cl]
    dsimp only [ceiling]
    nlinarith only [l,r]
  have sec : (1-t)*quotient p p.lo+t*quotient p p.hi≤ quotient p c :=
    B6402ProfileSecant.vquotLbQ_ge_secant p.W 2 40 8 (by decide) low high span
  have bot : objective p c 8< quotient p c := by
    have ax := affine p p.lo p.hi 8 8 t
    rw [←cl,show (1-t)*(8:ℚ)+t*8=8 by ring] at ax
    rw [ax]
    exact (between t₀ t₁ ok.1 ok.2.2.1).trans_le sec
  have cap : objective p c ceiling< quotient p c := by
    have ax := affine p p.lo p.hi (top p.lo) (top p.hi) t
    rw [←cl] at ax
    change objective p c ceiling=_ at ax
    rw [ax]
    exact (between t₀ t₁ ok.2.1 ok.2.2.2).trans_le sec
  by_cases z : 8=ceiling
  · have eq : g=8 := le_antisymm (mc.trans z.symm.le) gl
    rwa [eq]
  · have pos : 0< ceiling-8 := sub_pos.mpr (lt_of_le_of_ne mb z)
    let u := (g-8)/(ceiling-8)
    have u₀ : 0≤ u := div_nonneg (sub_nonneg.mpr gl) pos.le
    have u₁ : u≤1 := (div_le_one pos).mpr (sub_le_sub_right mc _)
    have ge : g=(1-u)*8+u*ceiling := by dsimp [u]; field_simp [pos.ne']; ring
    have ax := affine p c c 8 ceiling u
    rw [show (1-u)*c+u*c=c by ring,←ge] at ax
    rw [ax,←show (1-u)*quotient p c+u*quotient p c=quotient p c by ring]
    exact between u₀ u₁ bot cap

structure Profile {I : Type*} [Fintype I] (k r : I → ℕ) (S : Finset I) (c g : ℚ) : Prop where
  rcap : ∀ i, r i≤2*k i
  many : A≤ S.card
  gFit : (∑ i∈S,(r i:ℚ))≤ g*wY
  h1Fit : (∑ i∈S,((2*k i-1-r i:ℕ):ℚ))≤(c-1-g)*wY+1
  h2Fit : (∑ i∈S,((2*k i-2-r i:ℕ):ℚ))≤(c-2-g)*wY+2
  gLead : (∑ i,((r i-8:ℕ):ℚ))≤(g-8)*wY
  h1Lead : (∑ i,((2*k i-2-r i:ℕ):ℚ))≤(c-2-g)*wY+1
  rf : (∑ i,(t3Vrf0Ord 1 8 10 (k i) (r i):ℚ))≤(8*(c-10)+10*g)*wY

private theorem sum_fit_eq {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (f : I → ℕ) :
    (∑ i,fit (decide (i∈S)) (f i))=∑ i∈S,f i := by
  rw [show S=Finset.univ.filter (·∈S) by ext i; simp, Finset.sum_filter]
  simp [fit]

theorem spatial {I : Type*} [Fintype I] [DecidableEq I] (n : Fintype.card I=N)
    (p : Plan) (points : checkPoints p=true) (ok : Corners p)
    (span : p.lo< p.hi) (scale : 0< p.scale)
    (k r : I → ℕ) (S : Finset I) (c g : ℚ) (low : p.lo≤ c) (high : c≤ p.hi)
    (gl : 8≤ g) (gu : g≤ top c) (h : Profile k r S c g) :
    p.delta+(∑ i,(rankFee p.d (k i):ℚ))/((N:ℚ)*1600)< quotient p c := by
  classical
  let v := p.dual
  let u (i : I) := rhs p (k i) (r i) (decide (i∈S))
  have pt := Finset.sum_le_sum (s:=Finset.univ) (fun (i : I) _ =>
    point_sound p points (k i) (r i) (h.rcap i) (decide (i∈S)))
  change (∑ i, (p.scale*rankFee p.d (k i)+1600*fit (decide (i∈S)) v.ua))≤
    (∑ i,(p.offset+1600*u i)) at pt
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
    nsmul_eq_mul,Nat.cast_id] at pt
  have pq : (p.scale:ℚ)*(∑ i,(rankFee p.d (k i):ℚ))+1600*(S.card:ℚ)*v.ua≤
      (N:ℚ)*p.offset+1600*(∑ i,(u i:ℚ)) := by
    exact_mod_cast (show p.scale*(∑ i,rankFee p.d (k i))+1600*S.card*v.ua≤ N*p.offset+1600*(∑ i,u i) by
      simpa only [mul_assoc] using pt)
  have expr : (∑ i,u i) =
      v.vg*(∑ i∈S,r i)+v.vh1*(∑ i∈S,(2*k i-1-r i))+v.vh2*(∑ i∈S,(2*k i-2-r i))+
      v.vlcg*(∑ i,(r i-8))+v.vlch1*(∑ i,(2*k i-2-r i))+v.vlch2*(∑ i,(2*k i-2-r i))+
      v.vrf0*(∑ i,t3Vrf0Ord 1 8 10 (k i) (r i)) := by
    dsimp only [u,v,rhs]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,sum_fit_eq]
  have eq := congrArg (fun n : ℕ => (n:ℚ)) expr
  push_cast at eq
  have lin : (∑ i,(u i:ℚ))-(S.card:ℚ)*v.ua≤ rawLinear p c g := by
    rw [eq]
    change _≤ rawLinear p c g
    unfold rawLinear
    have count : (A:ℚ)≤ S.card := by exact_mod_cast h.many
    have h0 := mul_le_mul_of_nonneg_right count (Nat.cast_nonneg (α:=ℚ) v.ua)
    have h1 := mul_le_mul_of_nonneg_left h.gFit (Nat.cast_nonneg (α:=ℚ) v.vg)
    have h2 := mul_le_mul_of_nonneg_left h.h1Fit (Nat.cast_nonneg (α:=ℚ) v.vh1)
    have h3 := mul_le_mul_of_nonneg_left h.h2Fit (Nat.cast_nonneg (α:=ℚ) v.vh2)
    have h4 := mul_le_mul_of_nonneg_left h.gLead (Nat.cast_nonneg (α:=ℚ) v.vlcg)
    have h5 := mul_le_mul_of_nonneg_left h.h1Lead (Nat.cast_nonneg (α:=ℚ) v.vlch1)
    have h6 := mul_le_mul_of_nonneg_left (h.h1Lead.trans (by linarith : (c-2-g)*wY+1≤(c-2-g)*wY+2))
      (Nat.cast_nonneg (α:=ℚ) v.vlch2)
    have h7 := mul_le_mul_of_nonneg_left h.rf (Nat.cast_nonneg (α:=ℚ) v.vrf0)
    dsimp only [v] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
    linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
  have sp : (0:ℚ)< p.scale := by exact_mod_cast scale
  have nn : (0:ℚ)< N := by decide
  have un : (∑ i,(rankFee p.d (k i):ℚ))/((N:ℚ)*1600) ≤
      (p.offset:ℚ)/(1600*p.scale)+rawLinear p c g/((N:ℚ)*p.scale) := by
    have raw : (p.scale:ℚ)*(∑ i,(rankFee p.d (k i):ℚ))≤(N:ℚ)*p.offset+1600*rawLinear p c g := by
      linarith only [pq,lin]
    apply (div_le_iff₀ (by positivity)).mpr
    have clean := (le_div_iff₀ sp).mpr (by linarith only [raw] :
      (∑ i,(rankFee p.d (k i):ℚ))*p.scale≤(N:ℚ)*p.offset+1600*rawLinear p c g)
    exact clean.trans (by field_simp [sp.ne',nn.ne']; ring_nf; exact le_rfl)
  have h := trapezoid p ok span c g low high gl gu
  unfold objective at h
  linarith only [h,un]

def recoveryRow (c : T3Cert) : Bool :=
  c.d2==8 && c.dg==8 && c.d1==9 && c.hasDStar && c.dStar==10 && c.mode==1 &&
    c.cLoNum==10485748 && c.cLoDen==1048575 && c.cHiNum==74448821 && c.cHiDen==4194300

def Recovery {E : Type*} [Fintype E] (WF : ℕ) (k : E → ℕ) (fits : Finset E) : Prop :=
  ∃ r : E → ℕ, ∃ g : ℚ,
    (10485748:ℚ)/1048575≤(WF:ℚ)/wY ∧ (WF:ℚ)/wY≤74448821/4194300 ∧
    8≤ g ∧ g≤ top ((WF:ℚ)/wY) ∧ Profile k r fits ((WF:ℚ)/wY) g

end ProximityPrize.SubmissionBinaryLower.B6407TiltedT3
