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
set_option synthInstance.maxSize 1024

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

/-- Allowed degree profiles for the tilted recovery rows. -/
def Shape (d2 dg d1 ds mode : ℕ) : Prop :=
  (d2 = 6 ∧ dg = 6 ∧ d1 = 7 ∧ ds = 8 ∧ mode = 0) ∨
  (d2 = 8 ∧ dg = 4 ∧ d1 = 10 ∧ ds = 11 ∧ mode = 0) ∨
  (d2 = 8 ∧ dg = 8 ∧ d1 = 9 ∧ ds = 10 ∧ mode = 1) ∨
  (d2 = 6 ∧ dg = 6 ∧ d1 = 8 ∧ ds = 9 ∧ mode = 0) ∨
  (d2 = 8 ∧ dg = 4 ∧ d1 = 8 ∧ ds = 10 ∧ mode = 0) ∨
  (d2 = 8 ∧ dg = 4 ∧ d1 = 9 ∧ ds = 10 ∧ mode = 0) ∨
  (d2 = 6 ∧ dg = 4 ∧ d1 = 8 ∧ ds = 9 ∧ mode = 0) ∨
  (d2 = 6 ∧ dg = 4 ∧ d1 = 6 ∧ ds = 8 ∧ mode = 0) ∨
  (d2 = 6 ∧ dg = 4 ∧ d1 = 7 ∧ ds = 8 ∧ mode = 0) ∨
  (d2 = 10 ∧ dg = 6 ∧ d1 = 10 ∧ ds = 12 ∧ mode = 0) ∨
  (d2 = 10 ∧ dg = 6 ∧ d1 = 11 ∧ ds = 12 ∧ mode = 0) ∨
  (d2 = 10 ∧ dg = 8 ∧ d1 = 10 ∧ ds = 12 ∧ mode = 1) ∨
  (d2 = 10 ∧ dg = 8 ∧ d1 = 11 ∧ ds = 12 ∧ mode = 1) ∨
  (d2 = 10 ∧ dg = 10 ∧ d1 = 11 ∧ ds = 12 ∧ mode = 1) ∨
  (d2 = 8 ∧ dg = 6 ∧ d1 = 8 ∧ ds = 10 ∧ mode = 1) ∨
  (d2 = 8 ∧ dg = 6 ∧ d1 = 9 ∧ ds = 10 ∧ mode = 1)

def rfOrder (p : Plan) (k r : ℕ) : ℕ :=
  if p.ds + 3 ≤ k then 2 * p.dg * k + p.ds * r - p.ds * p.dg
  else t3Vrf0Ord p.mode p.dg p.ds k r

private theorem shape_bounds (p : Plan) (shape : Shape p.d2 p.dg p.d1 p.ds p.mode) :
    (0 < p.dg ∧ p.dg ≤ 10 ∧ 2 * (p.dg / 2) = p.dg) ∧
    (0 < p.ds ∧ p.ds ≤ 12) ∧ p.mode ≠ 3 ∧ p.dg ≤ p.d2 ∧ p.dg ≤ p.d1 := by
  rcases shape with ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ | ⟨h2, hg, h1, hs, hm⟩ <;>
    rw [h2, hg, h1, hs, hm] <;> decide

private theorem rfOrder_eq (p : Plan) (shape : Shape p.d2 p.dg p.d1 p.ds p.mode) (k r : ℕ) :
    rfOrder p k r = t3Vrf0Ord p.mode p.dg p.ds k r := by
  obtain ⟨hg, hs, hm, _, _⟩ := shape_bounds p shape
  unfold rfOrder
  split_ifs with hk
  · exact (t3Vrf0Ord_eq_large _ _ _ _ _ hg.1 hs.1 hg.2.2 (fun e => (hm e).elim) hk).symm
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
      simp only [rfOrder, if_pos (show p.ds + 3 ≤ 40 by omega),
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

def top (d2 dg d1 : ℕ) (c : ℚ) : ℚ :=
  max (dg : ℚ) (c - ((max (2 + (d2 - dg)) (1 + (d1 - dg)) : ℕ) : ℚ) + 2 / (wY : ℚ))

def quotient (p : Plan) (c : ℚ) : ℚ := B6402ProfileSecant.vquotLbQ p.W 2 40 8 c

def Corners (p : Plan) : Prop :=
  objective p p.lo (p.dg:ℚ)<quotient p p.lo ∧ objective p p.lo (top p.d2 p.dg p.d1 p.lo)<quotient p p.lo ∧
  objective p p.hi (p.dg:ℚ)<quotient p p.hi ∧ objective p p.hi (top p.d2 p.dg p.d1 p.hi)<quotient p p.hi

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

theorem trapezoid (p : Plan) (ok : Corners p) (span : p.lo<p.hi) (c g : ℚ)
    (low : p.lo≤c) (high : c≤p.hi) (gl : (p.dg:ℚ)≤g) (gu : g≤top p.d2 p.dg p.d1 c) :
    objective p c g<quotient p c := by
  let t := (c-p.lo)/(p.hi-p.lo)
  have den : 0<p.hi-p.lo := sub_pos.mpr span
  have t₀ : 0≤t := div_nonneg (sub_nonneg.mpr low) den.le
  have t₁ : t≤1 := (div_le_one den).mpr (sub_le_sub_right high _)
  have cl : c=(1-t)*p.lo+t*p.hi := by dsimp [t]; field_simp [den.ne']; ring
  let sh : ℚ := ((max (2 + (p.d2 - p.dg)) (1 + (p.d1 - p.dg)) : ℕ) : ℚ)
  let ceiling := (1-t)*top p.d2 p.dg p.d1 p.lo+t*top p.d2 p.dg p.d1 p.hi
  have mb : (p.dg:ℚ)≤ceiling := by
    have l := mul_le_mul_of_nonneg_left (le_max_left ((p.dg:ℚ):ℚ) (p.lo-sh+2/wY)) (sub_nonneg.mpr t₁)
    have r := mul_le_mul_of_nonneg_left (le_max_left ((p.dg:ℚ):ℚ) (p.hi-sh+2/wY)) t₀
    change (1-t)*(p.dg:ℚ)≤(1-t)*top p.d2 p.dg p.d1 p.lo at l
    change t*(p.dg:ℚ)≤t*top p.d2 p.dg p.d1 p.hi at r
    dsimp only [ceiling]
    nlinarith only [l, r]
  have mc : g≤ceiling := by
    refine gu.trans (max_le mb ?_)
    have l := mul_le_mul_of_nonneg_left (le_max_right ((p.dg:ℚ):ℚ) (p.lo-sh+2/wY)) (sub_nonneg.mpr t₁)
    have r := mul_le_mul_of_nonneg_left (le_max_right ((p.dg:ℚ):ℚ) (p.hi-sh+2/wY)) t₀
    change _≤(1-t)*top p.d2 p.dg p.d1 p.lo at l
    change _≤t*top p.d2 p.dg p.d1 p.hi at r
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
    have ax := affine p p.lo p.hi (top p.d2 p.dg p.d1 p.lo) (top p.d2 p.dg p.d1 p.hi) t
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

structure Profile {I : Type*} [Fintype I] (d2 dg d1 ds mode : ℕ) (k r : I → ℕ) (S : Finset I) (c g : ℚ) : Prop where
  rcap : ∀ i, r i≤2*k i
  many : A≤S.card
  gFit : (∑ i∈S,(r i:ℚ))≤g*wY
  h1Fit : (∑ i∈S,((2*k i-1-r i:ℕ):ℚ))≤(c-1-g)*wY+1
  h2Fit : (∑ i∈S,((2*k i-2-r i:ℕ):ℚ))≤(c-2-g)*wY+2
  gLead : (∑ i,((B6407ParityT3.charge d2 dg d1 (r i):ℕ):ℚ))≤(g-dg)*wY
  h1Lead : (∑ i,((2*k i-1-r i-(d1-dg):ℕ):ℚ))≤(c-1-g-((d1-dg:ℕ):ℚ))*wY+1
  h2Lead : (∑ i,((2*k i-2-r i-(d2-dg):ℕ):ℚ))≤(c-2-g-((d2-dg:ℕ):ℚ))*wY+2
  rf : (∑ i,(t3Vrf0Ord mode dg ds (k i) (r i):ℚ))≤((dg*(c-ds)+ds*g))*wY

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
      v.vrf0*(∑ i,t3Vrf0Ord p.mode p.dg p.ds (k i) (r i)) := by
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
  varsKerDExact wY p.W 8*(p.W/(wY-1)) + N*rankKerD (40+(p.knee-1)*p.d) 8*(291+8+2*(40+(p.knee-1)*p.d))

def degree (p : Plan) : ℕ := (2*p.W+8*(p.WFhi-2*(wY-1)))/wY

def height (p : Plan) : ℕ := 2*p.T+8*291

structure Valid (p : Plan) : Prop where
  span : p.lo<p.hi
  dcap : p.d≤40
  knee : 2 ≤ p.knee ∧ p.knee ≤ 40
  shape : Shape p.d2 p.dg p.d1 p.ds p.mode
  scale : 0<p.scale
  positive : 0<p.delta
  upper : p.hi*wY≤p.WFhi
  space : p.WFhi≤p.W
  globalCap : p.W/(wY-1)+291≤p.T
  localCap : 8+2*(40+(p.knee-1)*p.d)+291≤p.T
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

private theorem fee (d knee k T H : ℕ) (hd : d≤40) (ht : H≤T) (hh : H≤291) :
    localSize (mult 40 d knee k) 8 1 T-localSize (mult 40 d knee k-k) 6 1 (T-H) ≤
      (rankFee d knee k:ℤ)*(T+1)+(rankKerD (40+(knee-1)*d) 8:ℤ)*((291+8+2*(40+(knee-1)*d):ℕ):ℤ) := by
  let μ := mult 40 d knee k
  let a := rankKerD (μ-k) 6
  have μmax : μ≤40+(knee-1)*d := mult_le 40 d knee k hd
  have A : a≤rankKerD (40+(knee-1)*d) 8 :=
    (rank_aux μ k).trans (rankKerD_mono_left _ μmax)
  have L := local_cost (μ-k) 6
  have LL : localMoment (μ-k) 6+a*H≤rankKerD (40+(knee-1)*d) 8*(291+8+2*(40+(knee-1)*d)) := by
    have h₁ : 6+2*(μ-k)+H≤291+8+2*(40+(knee-1)*d) := by omega
    have h₂ := Nat.mul_le_mul A h₁
    rw [Nat.mul_add] at h₂
    exact (Nat.add_le_add_right L _).trans h₂
  have e : (rankFee d knee k:ℤ)=(rankKerD μ 8:ℤ)-a := by
    rw [rankFee_eq]
    exact Nat.cast_sub (rank_aux μ k)
  have LC : (localMoment (μ-k) 6:ℤ)+a*H≤
      (rankKerD (40+(knee-1)*d) 8:ℤ)*((291+8+2*(40+(knee-1)*d):ℕ):ℤ) := by exact_mod_cast LL
  have nn : (0:ℤ)≤localMoment μ 8 := Int.natCast_nonneg _
  change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
  unfold localSize
  rw [e,Nat.cast_sub ht]
  dsimp only [a] at LC ⊢
  simp only [Nat.cast_one,one_mul]
  nlinarith only [LC,nn]

theorem graded {E : Type*} [Fintype E] (n : Fintype.card E=N) (p : Plan) (ok : Valid p)
    (WF H : ℕ) (ht : H≤p.T) (hh : H≤291) (k : E → ℕ)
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
      (∑ i,(rankFee p.d p.knee (k i):ℚ))*(p.T+1)+(N:ℚ)*(rankKerD (40+(p.knee-1)*p.d) 8:ℚ)*((291+8+2*(40+(p.knee-1)*p.d):ℕ):ℚ) := by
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

theorem from_plan {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F≤291)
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
    {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F≤291)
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


set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

def plan0_0 : Plan := ⟨(8388598/1048575), (22998741/2796200), 2, 5, 6, 6, 7, 8, 0, 123947599, 8624528, 4800770, 10000000000, 45098571428800, (10009838014214/8633842432752347), ⟨908482143, 153125000, 295982143, 0, 771093750, 1788125027, 0, 17857143⟩⟩
theorem plan0_0_valid : Valid plan0_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan0_0_cover : Covers 6 6 7 8 0 (8388598/1048575) (22998741/2796200) :=
  cover_leaf plan0_0 plan0_0_valid (by unfold Priced; decide +kernel)

def plan0_1a : Plan := ⟨(22998741/2796200), (83/10), 2, 11, 6, 6, 7, 8, 0, 159305079, 8703172, 627101, 10000000000, 70830000025600, (146914989899094/9381197563659215), ⟨250000000, 0, 250000000, 0, 266051136, 266051136, 0, 31250000⟩⟩
theorem plan0_1a_valid : Valid plan0_1a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan0_1a_cover : Covers 6 6 7 8 0 (22998741/2796200) (83/10) :=
  cover_leaf plan0_1a plan0_1a_valid (by unfold Priced; decide +kernel)

def plan0_1b : Plan := ⟨(83/10), (35441831/4194300), 2, 11, 6, 6, 7, 8, 0, 158990509, 8860457, 1262993, 10000000000, 70830000025600, (27696695629651/3565154450200643), ⟨250000000, 0, 250000000, 0, 266051136, 266051136, 0, 31250000⟩⟩
theorem plan0_1b_valid : Valid plan0_1b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan0_1b_cover : Covers 6 6 7 8 0 (83/10) (35441831/4194300) :=
  cover_leaf plan0_1b plan0_1b_valid (by unfold Priced; decide +kernel)

def plan0_2 : Plan := ⟨(35441831/4194300), (72771101/8388600), 2, 11, 6, 6, 7, 8, 0, 158518647, 9096388, 54607439, 10000000000, 70830000025600, (1384918151117/7718236453006224), ⟨0, 0, 0, 0, 16051136, 266051136, 0, 31250000⟩⟩
theorem plan0_2_valid : Valid plan0_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan0_2_cover : Covers 6 6 7 8 0 (35441831/4194300) (72771101/8388600) :=
  cover_leaf plan0_2 plan0_2_valid (by unfold Priced; decide +kernel)

def plan0_3 : Plan := ⟨(72771101/8388600), (89/10), 2, 11, 6, 6, 7, 8, 0, 158046787, 9332318, 3356723, 10000000000, 70830000025600, (19229450748779/6606285841757374), ⟨0, 0, 0, 0, 16051136, 266051136, 0, 31250000⟩⟩
theorem plan0_3_valid : Valid plan0_3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan0_3_cover : Covers 6 6 7 8 0 (72771101/8388600) (89/10) :=
  cover_leaf plan0_3 plan0_3_valid (by unfold Priced; decide +kernel)

theorem cover0 : Covers 6 6 7 8 0 (8388598/1048575) (89/10) := (join (join plan0_0_cover (join plan0_1a_cover plan0_1b_cover)) (join plan0_2_cover plan0_3_cover))

def plan1_0 : Plan := ⟨(11534323/1048575), (31107721/2796200), 2, 5, 8, 4, 10, 11, 0, 117865863, 11665396, 666820, 10000000000, 46480333358400, (67160592584351/8268056328957510), ⟨426250000, 0, 71041667, 0, 2427291667, 2427291667, 0, 6458333⟩⟩
theorem plan1_0_valid : Valid plan1_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan1_0_cover : Covers 8 4 10 11 0 (11534323/1048575) (31107721/2796200) :=
  cover_leaf plan1_0 plan1_0_valid (by unfold Priced; decide +kernel)

def plan1_1 : Plan := ⟨(31107721/2796200), (47185871/4194300), 2, 9, 8, 4, 10, 11, 0, 141280231, 11796468, 1532188, 10000000000, 63693666664000, (34924339574613/6678388928642678), ⟨976250000, 0, 162708333, 0, 580450269, 580450269, 0, 14791667⟩⟩
theorem plan1_1_valid : Valid plan1_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan1_1_cover : Covers 8 4 10 11 0 (31107721/2796200) (47185871/4194300) :=
  cover_leaf plan1_1 plan1_1_valid (by unfold Priced; decide +kernel)

def plan1_2 : Plan := ⟨(47185871/4194300), (95420321/8388600), 2, 9, 8, 4, 10, 11, 0, 141018085, 11927541, 2881846, 10000000000, 63693666664000, (27219929113076/9797291885178173), ⟨976250000, 0, 162708333, 0, 580450269, 580450269, 0, 14791667⟩⟩
theorem plan1_2_valid : Valid plan1_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan1_2_cover : Covers 8 4 10 11 0 (47185871/4194300) (95420321/8388600) :=
  cover_leaf plan1_2 plan1_2_valid (by unfold Priced; decide +kernel)

def plan1_3 : Plan := ⟨(95420321/8388600), (23/2), 2, 9, 8, 4, 10, 11, 0, 140755941, 12058613, 43378173, 10000000000, 63693666664000, (142936166197/774959005755842), ⟨976250000, 0, 162708333, 0, 580450269, 580450269, 0, 14791667⟩⟩
theorem plan1_3_valid : Valid plan1_3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan1_3_cover : Covers 8 4 10 11 0 (95420321/8388600) (23/2) :=
  cover_leaf plan1_3 plan1_3_valid (by unfold Priced; decide +kernel)

theorem cover1 : Covers 8 4 10 11 0 (11534323/1048575) (23/2) := (join (join plan1_0_cover plan1_1_cover) (join plan1_2_cover plan1_3_cover))

def plan2_0 : Plan := ⟨(10485748/1048575), (458227191/44739200), 2, 5, 8, 8, 9, 10, 1, 119717255, 10739700, 709934, 10000000000, 46091111193600, (57636316446523/7491723521619376), ⟨1461805556, 174652778, 413888889, 0, 1178125000, 1611557799, 0, 5381944⟩⟩
theorem plan2_0_valid : Valid plan2_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_0_cover : Covers 8 8 9 10 1 (10485748/1048575) (458227191/44739200) :=
  cover_leaf plan2_0 plan2_0_valid (by unfold Priced; decide +kernel)

def plan2_1L : Plan := ⟨(458227191/44739200), (111274759/10737408), 2, 9, 8, 8, 9, 10, 1, 143139815, 10866676, 687643, 10000000000, 62802222216000, (94128312162285/8012818430514977), ⟨1767361111, 202430556, 552777778, 0, 755034722, 527951389, 0, 12326389⟩⟩
theorem plan2_1L_valid : Valid plan2_1L := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_1L_cover : Covers 8 8 9 10 1 (458227191/44739200) (111274759/10737408) :=
  cover_leaf plan2_1L plan2_1L_valid (by unfold Priced; decide +kernel)

def plan2_1R : Plan := ⟨(111274759/10737408), (22696571/2164800), 2, 9, 8, 8, 9, 10, 1, 142885863, 10993652, 1086570, 10000000000, 62802222216000, (41271925321065/5555562644051201), ⟨1767361111, 202430556, 552777778, 0, 755034722, 527951389, 0, 12326389⟩⟩
theorem plan2_1R_valid : Valid plan2_1R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_1R_cover : Covers 8 8 9 10 1 (111274759/10737408) (22696571/2164800) :=
  cover_leaf plan2_1R plan2_1R_valid (by unfold Priced; decide +kernel)

theorem plan2_1_cover : Covers 8 8 9 10 1 (458227191/44739200) (22696571/2164800) := join plan2_1L_cover plan2_1R_cover

def plan2_2 : Plan := ⟨(22696571/2164800), (23145371/2182400), 2, 9, 8, 8, 9, 10, 1, 142631911, 11120628, 1255648, 10000000000, 61784291038400, (61284854780367/9540046218050573), ⟨0, 0, 0, 0, 129017857, 396875000, 0, 26785714⟩⟩
theorem plan2_2_valid : Valid plan2_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_2_cover : Covers 8 8 9 10 1 (22696571/2164800) (23145371/2182400) :=
  cover_leaf plan2_2 plan2_2_valid (by unfold Priced; decide +kernel)

def plan2_3 : Plan := ⟨(23145371/2182400), (1439693231/134217600), 2, 9, 8, 8, 9, 10, 1, 142377959, 11247604, 1441449, 10000000000, 61784291038400, (26916450219993/4820447348585824), ⟨0, 0, 0, 0, 129017857, 396875000, 0, 26785714⟩⟩
theorem plan2_3_valid : Valid plan2_3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_3_cover : Covers 8 8 9 10 1 (23145371/2182400) (1439693231/134217600) :=
  cover_leaf plan2_3 plan2_3_valid (by unfold Priced; decide +kernel)

def plan2_4L : Plan := ⟨(1439693231/134217600), (264717481/24403200), 2, 12, 8, 8, 9, 10, 1, 159881391, 11374580, 807210, 10000000000, 76748260860800, (31644755323615/2442445503284406), ⟨1190760870, 170108696, 170108696, 0, 0, 213315217, 0, 21331522⟩⟩
theorem plan2_4L_valid : Valid plan2_4L := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_4L_cover : Covers 8 8 9 10 1 (1439693231/134217600) (264717481/24403200) :=
  cover_leaf plan2_4L plan2_4L_valid (by unfold Priced; decide +kernel)

def plan2_4R : Plan := ⟨(264717481/24403200), (24536651/2236960), 2, 12, 8, 8, 9, 10, 1, 159627439, 11501556, 804595, 10000000000, 76748260860800, (129379805407870/9960555719887317), ⟨1190760870, 170108696, 170108696, 0, 0, 213315217, 0, 21331522⟩⟩
theorem plan2_4R_valid : Valid plan2_4R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_4R_cover : Covers 8 8 9 10 1 (264717481/24403200) (24536651/2236960) :=
  cover_leaf plan2_4R plan2_4R_valid (by unfold Priced; decide +kernel)

theorem plan2_4_cover : Covers 8 8 9 10 1 (1439693231/134217600) (24536651/2236960) := join plan2_4L_cover plan2_4R_cover

def plan2_5 : Plan := ⟨(24536651/2236960), (1504704889/134217600), 1, 10, 8, 8, 9, 10, 1, 132831920, 11755507, 4935511, 10000000000, 53473333376000, (4595327583528/3763833903776239), ⟨0, 0, 0, 0, 0, 489583333, 0, 48958333⟩⟩
theorem plan2_5_valid : Valid plan2_5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_5_cover : Covers 8 8 9 10 1 (24536651/2236960) (1504704889/134217600) :=
  cover_leaf plan2_5 plan2_5_valid (by unfold Priced; decide +kernel)

def plan2_6 : Plan := ⟨(1504704889/134217600), (768605359/67108800), 0, 5, 8, 8, 9, 10, 1, 118382559, 12009459, 555887, 10000000000, 41006666662400, (34022240609057/4879777412277455), ⟨0, 0, 0, 0, 0, 776041667, 0, 77604167⟩⟩
theorem plan2_6_valid : Valid plan2_6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_6_cover : Covers 8 8 9 10 1 (1504704889/134217600) (768605359/67108800) :=
  cover_leaf plan2_6 plan2_6_valid (by unfold Priced; decide +kernel)

def plan2_7 : Plan := ⟨(768605359/67108800), (200277797/16777200), 0, 5, 8, 8, 9, 10, 1, 118382559, 12517363, 267465, 10000000000, 41006666662400, (101118664606747/6978274085046304), ⟨0, 0, 0, 0, 0, 776041667, 0, 77604167⟩⟩
theorem plan2_7_valid : Valid plan2_7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_7_cover : Covers 8 8 9 10 1 (768605359/67108800) (200277797/16777200) :=
  cover_leaf plan2_7 plan2_7_valid (by unfold Priced; decide +kernel)

def plan2_8 : Plan := ⟨(200277797/16777200), (38797271/2796200), 0, 5, 8, 8, 9, 10, 1, 118382559, 14548977, 132058, 10000000000, 41006666662400, (228030431620966/7769719877161637), ⟨0, 0, 0, 0, 0, 776041667, 0, 77604167⟩⟩
theorem plan2_8_valid : Valid plan2_8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_8_cover : Covers 8 8 9 10 1 (200277797/16777200) (38797271/2796200) :=
  cover_leaf plan2_8 plan2_8_valid (by unfold Priced; decide +kernel)

def plan2_9 : Plan := ⟨(38797271/2796200), (74448821/4194300), 0, 5, 8, 8, 9, 10, 1, 118382559, 18612206, 44859, 10000000000, 41006666662400, (153330383856757/1774694113367647), ⟨0, 0, 0, 0, 0, 776041667, 0, 77604167⟩⟩
theorem plan2_9_valid : Valid plan2_9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan2_9_cover : Covers 8 8 9 10 1 (38797271/2796200) (74448821/4194300) :=
  cover_leaf plan2_9 plan2_9_valid (by unfold Priced; decide +kernel)

theorem cover2 : Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300) := (join (join (join plan2_0_cover plan2_1_cover) (join plan2_2_cover (join plan2_3_cover plan2_4_cover))) (join (join plan2_5_cover plan2_6_cover) (join plan2_7_cover (join plan2_8_cover plan2_9_cover))))

def plan3_0 : Plan := ⟨(9437173/1048575), (38797271/4194300), 2, 5, 6, 6, 8, 9, 0, 121798019, 9699318, 2867328, 10000000000, 45189999995200, (18521708600053/9634371744149645), ⟨0, 0, 0, 0, 830113636, 1879042966, 150000000, 16666667⟩⟩
theorem plan3_0_valid : Valid plan3_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan3_0_cover : Covers 6 6 8 9 0 (9437173/1048575) (38797271/4194300) :=
  cover_leaf plan3_0 plan3_0_valid (by unfold Priced; decide +kernel)

def plan3_1 : Plan := ⟨(38797271/4194300), (19/2), 2, 10, 6, 6, 8, 9, 0, 150869369, 9961463, 9411330, 10000000000, 66290000334400, (7238150321912/7650895446112417), ⟨0, 0, 0, 0, 123397436, 123397436, 243750000, 27083333⟩⟩
theorem plan3_1_valid : Valid plan3_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan3_1_cover : Covers 6 6 8 9 0 (38797271/4194300) (19/2) :=
  cover_leaf plan3_1 plan3_1_valid (by unfold Priced; decide +kernel)

theorem cover3 : Covers 6 6 8 9 0 (9437173/1048575) (19/2) := (join plan3_0_cover plan3_1_cover)

def plan4_0 : Plan := ⟨(10485748/1048575), (42991571/4194300), 2, 5, 8, 4, 8, 10, 0, 119700869, 10747893, 9659024, 10000000000, 46337142854400, (2853452260396/5046525289912493), ⟨1417857143, 153125000, 222321429, 0, 1178125000, 0, 1247321429, 6919643⟩⟩
theorem plan4_0_valid : Valid plan4_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan4_0_cover : Covers 8 4 8 10 0 (10485748/1048575) (42991571/4194300) :=
  cover_leaf plan4_0 plan4_0_valid (by unfold Priced; decide +kernel)

def plan4_1 : Plan := ⟨(42991571/4194300), (87031721/8388600), 2, 9, 8, 4, 8, 10, 0, 143115235, 10878966, 2373992, 10000000000, 63365714508800, (19526295963106/5738936414745613), ⟨1864285714, 153125000, 311607143, 0, 404687500, 0, 563169643, 15848214⟩⟩
theorem plan4_1_valid : Valid plan4_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan4_1_cover : Covers 8 4 8 10 0 (42991571/4194300) (87031721/8388600) :=
  cover_leaf plan4_1 plan4_1_valid (by unfold Priced; decide +kernel)

def plan4_2 : Plan := ⟨(87031721/8388600), (21/2), 2, 9, 8, 4, 8, 10, 0, 142853091, 11010038, 18425673, 10000000000, 63365714508800, (851890719721/1944748016333493), ⟨1864285714, 153125000, 311607143, 0, 404687500, 0, 563169643, 15848214⟩⟩
theorem plan4_2_valid : Valid plan4_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan4_2_cover : Covers 8 4 8 10 0 (87031721/8388600) (21/2) :=
  cover_leaf plan4_2 plan4_2_valid (by unfold Priced; decide +kernel)

theorem cover4 : Covers 8 4 8 10 0 (10485748/1048575) (21/2) := (join plan4_0_cover (join plan4_1_cover plan4_2_cover))

def plan5_0 : Plan := ⟨(10485748/1048575), (42991571/4194300), 2, 5, 8, 4, 9, 10, 0, 119700869, 10747893, 9720533, 10000000000, 46337142854400, (5465779963375/9728162793846567), ⟨1417857143, 153125000, 222321429, 0, 1178125000, 1818105466, 0, 6919643⟩⟩
theorem plan5_0_valid : Valid plan5_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan5_0_cover : Covers 8 4 9 10 0 (10485748/1048575) (42991571/4194300) :=
  cover_leaf plan5_0 plan5_0_valid (by unfold Priced; decide +kernel)

def plan5_1 : Plan := ⟨(42991571/4194300), (87031721/8388600), 2, 9, 8, 4, 9, 10, 0, 143115235, 10878966, 2373967, 10000000000, 63365714355200, (19760904620624/5807827572728383), ⟨1864285714, 153125000, 311607143, 0, 563169643, 563169643, 0, 15848214⟩⟩
theorem plan5_1_valid : Valid plan5_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan5_1_cover : Covers 8 4 9 10 0 (42991571/4194300) (87031721/8388600) :=
  cover_leaf plan5_1 plan5_1_valid (by unfold Priced; decide +kernel)

def plan5_2 : Plan := ⟨(87031721/8388600), (21/2), 2, 9, 8, 4, 9, 10, 0, 142853091, 11010038, 18424139, 10000000000, 63365714355200, (910174936217/2077629877835137), ⟨1864285714, 153125000, 311607143, 0, 563169643, 563169643, 0, 15848214⟩⟩
theorem plan5_2_valid : Valid plan5_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan5_2_cover : Covers 8 4 9 10 0 (87031721/8388600) (21/2) :=
  cover_leaf plan5_2 plan5_2_valid (by unfold Priced; decide +kernel)

theorem cover5 : Covers 8 4 9 10 0 (10485748/1048575) (21/2) := (join plan5_0_cover (join plan5_1_cover plan5_2_cover))

def plan6_0 : Plan := ⟨(9437173/1048575), (25515321/2796200), 2, 5, 6, 4, 8, 9, 0, 122060163, 9568246, 598415, 10000000000, 45762307764800, (92152345661837/9996077981575963), ⟨692307692, 0, 173076923, 0, 830113636, 1885390632, 0, 19230769⟩⟩
theorem plan6_0_valid : Valid plan6_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan6_0_cover : Covers 6 4 8 9 0 (9437173/1048575) (25515321/2796200) :=
  cover_leaf plan6_0 plan6_0_valid (by unfold Priced; decide +kernel)

def plan6_1 : Plan := ⟨(25515321/2796200), (38797271/4194300), 2, 5, 6, 4, 8, 9, 0, 121798019, 9699318, 1467389, 10000000000, 45762307729600, (1159823608833/308746648946626), ⟨692307692, 0, 173076923, 0, 1003190559, 1003190559, 0, 19230769⟩⟩
theorem plan6_1_valid : Valid plan6_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan6_1_cover : Covers 6 4 8 9 0 (25515321/2796200) (38797271/4194300) :=
  cover_leaf plan6_1 plan6_1_valid (by unfold Priced; decide +kernel)

def plan6_2 : Plan := ⟨(38797271/4194300), (78643121/8388600), 2, 9, 6, 4, 8, 9, 0, 145212385, 9830391, 2094319, 10000000000, 62608461534400, (23047624282181/5922493025271924), ⟨1038461538, 0, 259615385, 0, 495151099, 495151099, 0, 28846154⟩⟩
theorem plan6_2_valid : Valid plan6_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan6_2_cover : Covers 6 4 8 9 0 (38797271/4194300) (78643121/8388600) :=
  cover_leaf plan6_2 plan6_2_valid (by unfold Priced; decide +kernel)

def plan6_3 : Plan := ⟨(78643121/8388600), (19/2), 2, 9, 6, 4, 8, 9, 0, 144950241, 9961463, 4448318, 10000000000, 62608461534400, (18263175403762/9975579485563607), ⟨1038461538, 0, 259615385, 0, 495151099, 495151099, 0, 28846154⟩⟩
theorem plan6_3_valid : Valid plan6_3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan6_3_cover : Covers 6 4 8 9 0 (78643121/8388600) (19/2) :=
  cover_leaf plan6_3 plan6_3_valid (by unfold Priced; decide +kernel)

theorem cover6 : Covers 6 4 8 9 0 (9437173/1048575) (19/2) := (join (join plan6_0_cover plan6_1_cover) (join plan6_2_cover plan6_3_cover))

def plan7_0 : Plan := ⟨(8388598/1048575), (22719121/2796200), 2, 5, 6, 4, 6, 8, 0, 124157313, 8519671, 727628, 10000000000, 45403333452800, (63248316375319/8263084168188190), ⟨1265625000, 153125000, 319791667, 0, 771093750, 0, 937760417, 20833333⟩⟩
theorem plan7_0_valid : Valid plan7_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan7_0_cover : Covers 6 4 6 8 0 (8388598/1048575) (22719121/2796200) :=
  cover_leaf plan7_0 plan7_0_valid (by unfold Priced; decide +kernel)

def plan7_1 : Plan := ⟨(22719121/2796200), (34602971/4194300), 2, 5, 6, 4, 6, 8, 0, 123895169, 8650743, 2101795, 10000000000, 45403333452800, (16417527832199/6200613181646040), ⟨500000000, 0, 166666667, 0, 771093750, 0, 937760417, 20833333⟩⟩
theorem plan7_1_valid : Valid plan7_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan7_1_cover : Covers 6 4 6 8 0 (22719121/2796200) (34602971/4194300) :=
  cover_leaf plan7_1 plan7_1_valid (by unfold Priced; decide +kernel)

def plan7_2 : Plan := ⟨(34602971/4194300), (70254521/8388600), 2, 9, 6, 4, 6, 8, 0, 147309535, 8781816, 1904024, 10000000000, 61670000000000, (7389009975247/1710477793951980), ⟨0, 0, 0, 0, 228993056, 250000000, 228993056, 31250000⟩⟩
theorem plan7_2_valid : Valid plan7_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan7_2_cover : Covers 6 4 6 8 0 (34602971/4194300) (70254521/8388600) :=
  cover_leaf plan7_2 plan7_2_valid (by unfold Priced; decide +kernel)

def plan7_3 : Plan := ⟨(70254521/8388600), (17/2), 2, 9, 6, 4, 6, 8, 0, 147047391, 8912888, 1867429, 10000000000, 61670000000000, (25796790125552/5861459162099037), ⟨0, 0, 0, 0, 228993056, 250000000, 228993056, 31250000⟩⟩
theorem plan7_3_valid : Valid plan7_3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan7_3_cover : Covers 6 4 6 8 0 (70254521/8388600) (17/2) :=
  cover_leaf plan7_3 plan7_3_valid (by unfold Priced; decide +kernel)

theorem cover7 : Covers 6 4 6 8 0 (8388598/1048575) (17/2) := (join (join plan7_0_cover plan7_1_cover) (join plan7_2_cover plan7_3_cover))

def plan8_0 : Plan := ⟨(8388598/1048575), (22719121/2796200), 2, 5, 6, 4, 7, 8, 0, 124157313, 8519671, 727794, 10000000000, 45403333452800, (75927571670607/9921831296913887), ⟨1265625000, 153125000, 319791667, 0, 771093750, 1793203132, 0, 20833333⟩⟩
theorem plan8_0_valid : Valid plan8_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan8_0_cover : Covers 6 4 7 8 0 (8388598/1048575) (22719121/2796200) :=
  cover_leaf plan8_0 plan8_0_valid (by unfold Priced; decide +kernel)

def plan8_1 : Plan := ⟨(22719121/2796200), (34602971/4194300), 2, 5, 6, 4, 7, 8, 0, 123895169, 8650743, 2101755, 10000000000, 45403333376000, (22613399372140/8540525802628729), ⟨500000000, 0, 166666667, 0, 937760417, 937760417, 0, 20833333⟩⟩
theorem plan8_1_valid : Valid plan8_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan8_1_cover : Covers 6 4 7 8 0 (22719121/2796200) (34602971/4194300) :=
  cover_leaf plan8_1 plan8_1_valid (by unfold Priced; decide +kernel)

def plan8_2 : Plan := ⟨(34602971/4194300), (70254521/8388600), 2, 9, 6, 4, 7, 8, 0, 147309535, 8781816, 1998314, 10000000000, 62070000000000, (11576618474859/2812576197100016), ⟨750000000, 0, 250000000, 0, 478993056, 478993056, 0, 31250000⟩⟩
theorem plan8_2_valid : Valid plan8_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan8_2_cover : Covers 6 4 7 8 0 (34602971/4194300) (70254521/8388600) :=
  cover_leaf plan8_2 plan8_2_valid (by unfold Priced; decide +kernel)

def plan8_3 : Plan := ⟨(70254521/8388600), (17/2), 2, 9, 6, 4, 7, 8, 0, 147047391, 8912888, 3119335, 10000000000, 62070000000000, (16597395794407/6299381501405652), ⟨750000000, 0, 250000000, 0, 478993056, 478993056, 0, 31250000⟩⟩
theorem plan8_3_valid : Valid plan8_3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan8_3_cover : Covers 6 4 7 8 0 (70254521/8388600) (17/2) :=
  cover_leaf plan8_3 plan8_3_valid (by unfold Priced; decide +kernel)

theorem cover8 : Covers 6 4 7 8 0 (8388598/1048575) (17/2) := (join (join plan8_0_cover plan8_1_cover) (join plan8_2_cover plan8_3_cover))

def plan9_0 : Plan := ⟨(12582898/1048575), (51380171/4194300), 2, 9, 10, 6, 10, 12, 0, 139183081, 12845043, 7009921, 10000000000, 64160000435200, (7476059882663/6597188756130568), ⟨1607291667, 153125000, 198958333, 0, 595000000, 0, 640833333, 3819444⟩⟩
theorem plan9_0_valid : Valid plan9_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan9_0_cover : Covers 10 6 10 12 0 (12582898/1048575) (51380171/4194300) :=
  cover_leaf plan9_0 plan9_0_valid (by unfold Priced; decide +kernel)

def plan9_1 : Plan := ⟨(51380171/4194300), (103808921/8388600), 2, 9, 10, 6, 10, 12, 0, 138920935, 12976116, 1062555, 10000000000, 64160000435200, (40672873576050/5444259658048951), ⟨1607291667, 153125000, 198958333, 0, 595000000, 0, 640833333, 3819444⟩⟩
theorem plan9_1_valid : Valid plan9_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan9_1_cover : Covers 10 6 10 12 0 (51380171/4194300) (103808921/8388600) :=
  cover_leaf plan9_1 plan9_1_valid (by unfold Priced; decide +kernel)

def plan9_2 : Plan := ⟨(103808921/8388600), (25/2), 2, 9, 10, 6, 10, 12, 0, 138658791, 13107188, 1972749, 10000000000, 64160000435200, (3593911889419/893783374343091), ⟨1607291667, 153125000, 198958333, 0, 595000000, 0, 640833333, 3819444⟩⟩
theorem plan9_2_valid : Valid plan9_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan9_2_cover : Covers 10 6 10 12 0 (103808921/8388600) (25/2) :=
  cover_leaf plan9_2 plan9_2_valid (by unfold Priced; decide +kernel)

theorem cover9 : Covers 10 6 10 12 0 (12582898/1048575) (25/2) := (join plan9_0_cover (join plan9_1_cover plan9_2_cover))

def plan10_0 : Plan := ⟨(12582898/1048575), (51380171/4194300), 2, 9, 10, 6, 11, 12, 0, 139183081, 12845043, 7035900, 10000000000, 64160000435200, (465380789753/412193475521314), ⟨1607291667, 153125000, 198958333, 0, 595000000, 2183055583, 0, 3819444⟩⟩
theorem plan10_0_valid : Valid plan10_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan10_0_cover : Covers 10 6 11 12 0 (12582898/1048575) (51380171/4194300) :=
  cover_leaf plan10_0 plan10_0_valid (by unfold Priced; decide +kernel)

def plan10_1 : Plan := ⟨(51380171/4194300), (103808921/8388600), 2, 9, 10, 6, 11, 12, 0, 138920935, 12976116, 1062548, 10000000000, 64160000195200, (30906363126893/4136940056038311), ⟨1607291667, 153125000, 198958333, 0, 640833333, 640833333, 0, 3819444⟩⟩
theorem plan10_1_valid : Valid plan10_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan10_1_cover : Covers 10 6 11 12 0 (51380171/4194300) (103808921/8388600) :=
  cover_leaf plan10_1 plan10_1_valid (by unfold Priced; decide +kernel)

def plan10_2 : Plan := ⟨(103808921/8388600), (25/2), 2, 9, 10, 6, 11, 12, 0, 138658791, 13107188, 1972727, 10000000000, 64160000195200, (18109276739659/4503612662570734), ⟨1607291667, 153125000, 198958333, 0, 640833333, 640833333, 0, 3819444⟩⟩
theorem plan10_2_valid : Valid plan10_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan10_2_cover : Covers 10 6 11 12 0 (103808921/8388600) (25/2) :=
  cover_leaf plan10_2 plan10_2_valid (by unfold Priced; decide +kernel)

theorem cover10 : Covers 10 6 11 12 0 (12582898/1048575) (25/2) := (join plan10_0_cover (join plan10_1_cover plan10_2_cover))

def plan11_0 : Plan := ⟨(12582898/1048575), (51380171/4194300), 2, 9, 10, 8, 10, 12, 1, 139183081, 12845043, 4120748, 10000000000, 64061000000000, (17899598937151/9285223662553813), ⟨1512187500, 156562500, 190937500, 0, 595000000, 6875000, 629375000, 3437500⟩⟩
theorem plan11_0_valid : Valid plan11_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan11_0_cover : Covers 10 8 10 12 1 (12582898/1048575) (51380171/4194300) :=
  cover_leaf plan11_0 plan11_0_valid (by unfold Priced; decide +kernel)

def plan11_1 : Plan := ⟨(51380171/4194300), (103808921/8388600), 2, 9, 10, 8, 10, 12, 1, 138920935, 12976116, 911596, 10000000000, 63109473664000, (71929893106120/8260279288099319), ⟨0, 0, 0, 0, 419210526, 140131579, 419210526, 11677632⟩⟩
theorem plan11_1_valid : Valid plan11_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan11_1_cover : Covers 10 8 10 12 1 (51380171/4194300) (103808921/8388600) :=
  cover_leaf plan11_1 plan11_1_valid (by unfold Priced; decide +kernel)

def plan11_2 : Plan := ⟨(103808921/8388600), (25/2), 2, 9, 10, 8, 10, 12, 1, 138658791, 13107188, 1207318, 10000000000, 63109473664000, (53382507836987/8124818450022604), ⟨0, 0, 0, 0, 419210526, 140131579, 419210526, 11677632⟩⟩
theorem plan11_2_valid : Valid plan11_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan11_2_cover : Covers 10 8 10 12 1 (103808921/8388600) (25/2) :=
  cover_leaf plan11_2 plan11_2_valid (by unfold Priced; decide +kernel)

theorem cover11 : Covers 10 8 10 12 1 (12582898/1048575) (25/2) := (join plan11_0_cover (join plan11_1_cover plan11_2_cover))

def plan12_0 : Plan := ⟨(12582898/1048575), (51380171/4194300), 2, 9, 10, 8, 11, 12, 1, 139183081, 12845043, 4243039, 10000000000, 64072000000000, (14768418054633/7888311189153599), ⟨1543125000, 160000000, 194375000, 0, 595000000, 2183055583, 0, 3437500⟩⟩
theorem plan12_0_valid : Valid plan12_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan12_0_cover : Covers 10 8 11 12 1 (12582898/1048575) (51380171/4194300) :=
  cover_leaf plan12_0 plan12_0_valid (by unfold Priced; decide +kernel)

def plan12_1 : Plan := ⟨(51380171/4194300), (103808921/8388600), 2, 9, 10, 8, 11, 12, 1, 138920935, 12976116, 957827, 10000000000, 63275555550400, (42270583909622/5100443316699269), ⟨369791667, 0, 123263889, 0, 529134259, 553287037, 0, 12326389⟩⟩
theorem plan12_1_valid : Valid plan12_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan12_1_cover : Covers 10 8 11 12 1 (51380171/4194300) (103808921/8388600) :=
  cover_leaf plan12_1 plan12_1_valid (by unfold Priced; decide +kernel)

def plan12_2 : Plan := ⟨(103808921/8388600), (25/2), 2, 9, 10, 8, 11, 12, 1, 138658791, 13107188, 1473913, 10000000000, 63275555550400, (29926040609277/5560504089070276), ⟨369791667, 0, 123263889, 0, 529134259, 553287037, 0, 12326389⟩⟩
theorem plan12_2_valid : Valid plan12_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan12_2_cover : Covers 10 8 11 12 1 (103808921/8388600) (25/2) :=
  cover_leaf plan12_2 plan12_2_valid (by unfold Priced; decide +kernel)

theorem cover12 : Covers 10 8 11 12 1 (12582898/1048575) (25/2) := (join plan12_0_cover (join plan12_1_cover plan12_2_cover))

def plan13_0 : Plan := ⟨(12582898/1048575), (51380171/4194300), 2, 9, 10, 10, 11, 12, 1, 139183081, 12845043, 2676467, 10000000000, 63031000000000, (151446009283/51026140105167), ⟨88750000, 0, 88750000, 0, 408000000, 2205243083, 0, 11093750⟩⟩
theorem plan13_0_valid : Valid plan13_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan13_0_cover : Covers 10 10 11 12 1 (12582898/1048575) (51380171/4194300) :=
  cover_leaf plan13_0 plan13_0_valid (by unfold Priced; decide +kernel)

def plan13_1L : Plan := ⟨(51380171/4194300), (103808921/8388600), 2, 11, 10, 10, 11, 12, 1, 150759191, 12976116, 722442, 10000000000, 72411000022400, (125339322117511/9552286453082935), ⟨113750000, 0, 113750000, 0, 270328947, 327203947, 0, 14218750⟩⟩
theorem plan13_1L_valid : Valid plan13_1L := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan13_1L_cover : Covers 10 10 11 12 1 (51380171/4194300) (103808921/8388600) :=
  cover_leaf plan13_1L plan13_1L_valid (by unfold Priced; decide +kernel)

def plan13_1R : Plan := ⟨(103808921/8388600), (25/2), 2, 11, 10, 10, 11, 12, 1, 150497047, 13107188, 783786, 10000000000, 72411000022400, (104665981977202/8660147879293401), ⟨113750000, 0, 113750000, 0, 270328947, 327203947, 0, 14218750⟩⟩
theorem plan13_1R_valid : Valid plan13_1R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan13_1R_cover : Covers 10 10 11 12 1 (103808921/8388600) (25/2) :=
  cover_leaf plan13_1R plan13_1R_valid (by unfold Priced; decide +kernel)

theorem plan13_1_cover : Covers 10 10 11 12 1 (51380171/4194300) (25/2) := join plan13_1L_cover plan13_1R_cover

theorem cover13 : Covers 10 10 11 12 1 (12582898/1048575) (25/2) := (join plan13_0_cover plan13_1_cover)

def plan14_0 : Plan := ⟨(10485748/1048575), (42991571/4194300), 2, 5, 8, 6, 8, 10, 1, 119700869, 10747893, 2898012, 10000000000, 46140624993600, (6502263171576/3450271770720815), ⟨1271679687, 171289062, 195507812, 0, 1178125000, 36328125, 1202343750, 6054688⟩⟩
theorem plan14_0_valid : Valid plan14_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan14_0_cover : Covers 8 6 8 10 1 (10485748/1048575) (42991571/4194300) :=
  cover_leaf plan14_0 plan14_0_valid (by unfold Priced; decide +kernel)

def plan14_1 : Plan := ⟨(42991571/4194300), (87031721/8388600), 2, 9, 8, 6, 8, 10, 1, 143115235, 10878966, 1116188, 10000000000, 62826875457600, (46909039496102/6482253683396905), ⟨1363085938, 194726563, 194726563, 0, 404687500, 138671875, 404687500, 13867187⟩⟩
theorem plan14_1_valid : Valid plan14_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan14_1_cover : Covers 8 6 8 10 1 (42991571/4194300) (87031721/8388600) :=
  cover_leaf plan14_1 plan14_1_valid (by unfold Priced; decide +kernel)

def plan14_2 : Plan := ⟨(87031721/8388600), (21/2), 2, 9, 8, 6, 8, 10, 1, 142853091, 11010038, 1613406, 10000000000, 62826875457600, (36916627945775/7379409191941721), ⟨1363085938, 194726563, 194726563, 0, 404687500, 138671875, 404687500, 13867187⟩⟩
theorem plan14_2_valid : Valid plan14_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan14_2_cover : Covers 8 6 8 10 1 (87031721/8388600) (21/2) :=
  cover_leaf plan14_2 plan14_2_valid (by unfold Priced; decide +kernel)

theorem cover14 : Covers 8 6 8 10 1 (10485748/1048575) (21/2) := (join plan14_0_cover (join plan14_1_cover plan14_2_cover))

def plan15_0 : Plan := ⟨(10485748/1048575), (42991571/4194300), 2, 5, 8, 6, 9, 10, 1, 119700869, 10747893, 3622867, 10000000000, 46198749987200, (8342166709879/5533754004555066), ⟨1253515625, 153125000, 213671875, 0, 1178125000, 1818105466, 0, 6054688⟩⟩
theorem plan15_0_valid : Valid plan15_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan15_0_cover : Covers 8 6 9 10 1 (10485748/1048575) (42991571/4194300) :=
  cover_leaf plan15_0 plan15_0_valid (by unfold Priced; decide +kernel)

def plan15_1 : Plan := ⟨(42991571/4194300), (87031721/8388600), 2, 9, 8, 6, 9, 10, 1, 143115235, 10878966, 1388827, 10000000000, 63048750201600, (5949672051146/1022995031587987), ⟨1487890625, 153125000, 291796875, 0, 543359375, 543359375, 0, 13867187⟩⟩
theorem plan15_1_valid : Valid plan15_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan15_1_cover : Covers 8 6 9 10 1 (42991571/4194300) (87031721/8388600) :=
  cover_leaf plan15_1 plan15_1_valid (by unfold Priced; decide +kernel)

def plan15_2 : Plan := ⟨(87031721/8388600), (21/2), 2, 9, 8, 6, 9, 10, 1, 142853091, 11010038, 2712707, 10000000000, 63048750201600, (19977739251007/6714370442069042), ⟨1487890625, 153125000, 291796875, 0, 543359375, 543359375, 0, 13867187⟩⟩
theorem plan15_2_valid : Valid plan15_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)

theorem plan15_2_cover : Covers 8 6 9 10 1 (87031721/8388600) (21/2) :=
  cover_leaf plan15_2 plan15_2_valid (by unfold Priced; decide +kernel)

theorem cover15 : Covers 8 6 9 10 1 (10485748/1048575) (21/2) := (join plan15_0_cover (join plan15_1_cover plan15_2_cover))

def recovery0 (c : T3Cert) : Bool :=
  c.d2 == 6 && c.dg == 6 && c.d1 == 7 && c.hasDStar && c.dStar == 8 && c.mode == 0 && c.cLoNum == 8388598 && c.cLoDen == 1048575 && c.cHiNum == 89 && c.cHiDen == 10

def recovery1 (c : T3Cert) : Bool :=
  c.d2 == 8 && c.dg == 4 && c.d1 == 10 && c.hasDStar && c.dStar == 11 && c.mode == 0 && c.cLoNum == 11534323 && c.cLoDen == 1048575 && c.cHiNum == 23 && c.cHiDen == 2

def recovery2 (c : T3Cert) : Bool :=
  c.d2 == 8 && c.dg == 8 && c.d1 == 9 && c.hasDStar && c.dStar == 10 && c.mode == 1 && c.cLoNum == 10485748 && c.cLoDen == 1048575 && c.cHiNum == 74448821 && c.cHiDen == 4194300

def recovery3 (c : T3Cert) : Bool :=
  c.d2 == 6 && c.dg == 6 && c.d1 == 8 && c.hasDStar && c.dStar == 9 && c.mode == 0 && c.cLoNum == 9437173 && c.cLoDen == 1048575 && c.cHiNum == 19 && c.cHiDen == 2

def recovery4 (c : T3Cert) : Bool :=
  c.d2 == 8 && c.dg == 4 && c.d1 == 8 && c.hasDStar && c.dStar == 10 && c.mode == 0 && c.cLoNum == 10485748 && c.cLoDen == 1048575 && c.cHiNum == 21 && c.cHiDen == 2

def recovery5 (c : T3Cert) : Bool :=
  c.d2 == 8 && c.dg == 4 && c.d1 == 9 && c.hasDStar && c.dStar == 10 && c.mode == 0 && c.cLoNum == 10485748 && c.cLoDen == 1048575 && c.cHiNum == 21 && c.cHiDen == 2

def recovery6 (c : T3Cert) : Bool :=
  c.d2 == 6 && c.dg == 4 && c.d1 == 8 && c.hasDStar && c.dStar == 9 && c.mode == 0 && c.cLoNum == 9437173 && c.cLoDen == 1048575 && c.cHiNum == 19 && c.cHiDen == 2

def recovery7 (c : T3Cert) : Bool :=
  c.d2 == 6 && c.dg == 4 && c.d1 == 6 && c.hasDStar && c.dStar == 8 && c.mode == 0 && c.cLoNum == 8388598 && c.cLoDen == 1048575 && c.cHiNum == 17 && c.cHiDen == 2

def recovery8 (c : T3Cert) : Bool :=
  c.d2 == 6 && c.dg == 4 && c.d1 == 7 && c.hasDStar && c.dStar == 8 && c.mode == 0 && c.cLoNum == 8388598 && c.cLoDen == 1048575 && c.cHiNum == 17 && c.cHiDen == 2

def recovery9 (c : T3Cert) : Bool :=
  c.d2 == 10 && c.dg == 6 && c.d1 == 10 && c.hasDStar && c.dStar == 12 && c.mode == 0 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 25 && c.cHiDen == 2

def recovery10 (c : T3Cert) : Bool :=
  c.d2 == 10 && c.dg == 6 && c.d1 == 11 && c.hasDStar && c.dStar == 12 && c.mode == 0 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 25 && c.cHiDen == 2

def recovery11 (c : T3Cert) : Bool :=
  c.d2 == 10 && c.dg == 8 && c.d1 == 10 && c.hasDStar && c.dStar == 12 && c.mode == 1 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 25 && c.cHiDen == 2

def recovery12 (c : T3Cert) : Bool :=
  c.d2 == 10 && c.dg == 8 && c.d1 == 11 && c.hasDStar && c.dStar == 12 && c.mode == 1 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 25 && c.cHiDen == 2

def recovery13 (c : T3Cert) : Bool :=
  c.d2 == 10 && c.dg == 10 && c.d1 == 11 && c.hasDStar && c.dStar == 12 && c.mode == 1 && c.cLoNum == 12582898 && c.cLoDen == 1048575 && c.cHiNum == 25 && c.cHiDen == 2

def recovery14 (c : T3Cert) : Bool :=
  c.d2 == 8 && c.dg == 6 && c.d1 == 8 && c.hasDStar && c.dStar == 10 && c.mode == 1 && c.cLoNum == 10485748 && c.cLoDen == 1048575 && c.cHiNum == 21 && c.cHiDen == 2

def recovery15 (c : T3Cert) : Bool :=
  c.d2 == 8 && c.dg == 6 && c.d1 == 9 && c.hasDStar && c.dStar == 10 && c.mode == 1 && c.cLoNum == 10485748 && c.cLoDen == 1048575 && c.cHiNum == 21 && c.cHiDen == 2

def recoveryRow (c : T3Cert) : Bool :=
  recovery0 c || (recovery1 c || (recovery2 c || (recovery3 c || (recovery4 c || (recovery5 c || (recovery6 c || (recovery7 c || (recovery8 c || (recovery9 c || (recovery10 c || (recovery11 c || (recovery12 c || (recovery13 c || (recovery14 c || (recovery15 c)))))))))))))))

def t2RecoveryRow (c : T2Cert) : Bool :=
  c.d1 == 1 && c.d2 == 0 &&
    c.cLoNum == 23 && c.cLoDen == 10 && c.cHiNum == 27 && c.cHiDen == 10

structure T2Profile {E : Type*} [Fintype E] (k : E → ℕ) (S : Finset E) (c : ℚ) : Prop where
  many : A ≤ S.card
  f1Fit : (∑ i ∈ S, ((2 * k i - 1 : ℕ) : ℚ)) ≤ (c - 1) * wY + 1
  lc1Lead : (∑ i, ((2 * k i - 1 - 1 : ℕ) : ℚ)) ≤ (c - 2) * wY + 1

def Recovery {E : Type*} [Fintype E] (WF : ℕ) (k : E → ℕ) (fits : Finset E) : Prop :=
  (∃ (d2 dg d1 ds mode : ℕ) (l u : ℚ), Covers d2 dg d1 ds mode l u ∧
    ∃ r : E → ℕ, ∃ g : ℚ, l ≤ (WF:ℚ)/wY ∧ (WF:ℚ)/wY ≤ u ∧
    (dg : ℚ) ≤ g ∧ g ≤ top d2 dg d1 ((WF:ℚ)/wY) ∧ Profile d2 dg d1 ds mode k r fits ((WF:ℚ)/wY) g) ∨
  ((23:ℚ)/10 ≤ (WF:ℚ)/wY ∧ (WF:ℚ)/wY ≤ 27/10 ∧ T2Profile k fits ((WF:ℚ)/wY))

theorem t2_recovery_of_row {E : Type*} [Fintype E] (c : T2Cert) (W_F d1 d2 : ℕ)
    (k : E → ℕ) (Az : Finset E)
    (recover : t2RecoveryRow c = true)
    (hcd1 : c.d1 = d1)
    (hc_lo : (c.cLoNum : ℚ) / c.cLoDen ≤ (W_F : ℚ) / wY)
    (hc_hi : (W_F : ℚ) / wY ≤ (c.cHiNum : ℚ) / c.cHiDen)
    (hAz : A ≤ Az.card)
    (hf1_sum : (∑ i ∈ Az, ((2 * k i - 1 : ℕ) : ℚ)) ≤ ((W_F : ℚ) / (wY : ℚ) - 1) * (wY : ℚ) + 1)
    (hlc1_sum : (∑ i : E, ((2 * k i - 1 - c.d1 : ℕ) : ℚ)) ≤
        ((W_F : ℚ) / (wY : ℚ) - 1 - (c.d1 : ℚ)) * (wY : ℚ) + 1) :
    Recovery W_F k Az := by
  simp only [t2RecoveryRow, Bool.and_eq_true, beq_iff_eq] at recover
  have e1 : c.d1 = 1 := by clear * - recover; tauto
  have loN : c.cLoNum = 23 := by clear * - recover; tauto
  have loD : c.cLoDen = 10 := by clear * - recover; tauto
  have hiN : c.cHiNum = 27 := by clear * - recover; tauto
  have hiD : c.cHiDen = 10 := by clear * - recover; tauto
  refine Or.inr ⟨?_, ?_, ⟨hAz, hf1_sum, ?_⟩⟩
  · simpa only [loN, loD, Nat.cast_ofNat] using hc_lo
  · simpa only [hiN, hiD, Nat.cast_ofNat] using hc_hi
  · rw [e1] at hlc1_sum
    have hsub : ((W_F : ℚ) / (wY : ℚ) - 1 - ((1 : ℕ) : ℚ)) = (W_F : ℚ) / (wY : ℚ) - 2 := by norm_num; ring
    simpa only [hsub] using hlc1_sum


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
  simp only [recoveryRow, Bool.or_eq_true_iff] at recover
  rcases recover with tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag
  · simp only [recovery0, Bool.and_eq_true, beq_iff_eq] at tag
    have e2 : c.d2 = 6 := by clear * - tag; tauto
    have eg : c.dg = 6 := by clear * - tag; tauto
    have e1 : c.d1 = 7 := by clear * - tag; tauto
    have hasStar : c.hasDStar = true := by clear * - tag; tauto
    have star : c.dStar = 8 := by clear * - tag; tauto
    have mode : c.mode = 0 := by clear * - tag; tauto
    have loN : c.cLoNum = 8388598 := by clear * - tag; tauto
    have loD : c.cLoDen = 1048575 := by clear * - tag; tauto
    have hiN : c.cHiNum = 89 := by clear * - tag; tauto
    have hiD : c.cHiDen = 10 := by clear * - tag; tauto
    refine Or.inl ⟨_,_,_,_,_,_,_,cover0,rr,cgVal,?_,?_,?_,?_,?_⟩
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
  · simp only [recovery1, Bool.and_eq_true, beq_iff_eq] at tag
    have e2 : c.d2 = 8 := by clear * - tag; tauto
    have eg : c.dg = 4 := by clear * - tag; tauto
    have e1 : c.d1 = 10 := by clear * - tag; tauto
    have hasStar : c.hasDStar = true := by clear * - tag; tauto
    have star : c.dStar = 11 := by clear * - tag; tauto
    have mode : c.mode = 0 := by clear * - tag; tauto
    have loN : c.cLoNum = 11534323 := by clear * - tag; tauto
    have loD : c.cLoDen = 1048575 := by clear * - tag; tauto
    have hiN : c.cHiNum = 23 := by clear * - tag; tauto
    have hiD : c.cHiDen = 2 := by clear * - tag; tauto
    refine Or.inl ⟨_,_,_,_,_,_,_,cover1,rr,cgVal,?_,?_,?_,?_,?_⟩
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
  · simp only [recovery2, Bool.and_eq_true, beq_iff_eq] at tag
    have e2 : c.d2 = 8 := by clear * - tag; tauto
    have eg : c.dg = 8 := by clear * - tag; tauto
    have e1 : c.d1 = 9 := by clear * - tag; tauto
    have hasStar : c.hasDStar = true := by clear * - tag; tauto
    have star : c.dStar = 10 := by clear * - tag; tauto
    have mode : c.mode = 1 := by clear * - tag; tauto
    have loN : c.cLoNum = 10485748 := by clear * - tag; tauto
    have loD : c.cLoDen = 1048575 := by clear * - tag; tauto
    have hiN : c.cHiNum = 74448821 := by clear * - tag; tauto
    have hiD : c.cHiDen = 4194300 := by clear * - tag; tauto
    refine Or.inl ⟨_,_,_,_,_,_,_,cover2,rr,cgVal,?_,?_,?_,?_,?_⟩
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
  · simp only [recovery3, Bool.and_eq_true, beq_iff_eq] at tag
    have e2 : c.d2 = 6 := by clear * - tag; tauto
    have eg : c.dg = 6 := by clear * - tag; tauto
    have e1 : c.d1 = 8 := by clear * - tag; tauto
    have hasStar : c.hasDStar = true := by clear * - tag; tauto
    have star : c.dStar = 9 := by clear * - tag; tauto
    have mode : c.mode = 0 := by clear * - tag; tauto
    have loN : c.cLoNum = 9437173 := by clear * - tag; tauto
    have loD : c.cLoDen = 1048575 := by clear * - tag; tauto
    have hiN : c.cHiNum = 19 := by clear * - tag; tauto
    have hiD : c.cHiDen = 2 := by clear * - tag; tauto
    refine Or.inl ⟨_,_,_,_,_,_,_,cover3,rr,cgVal,?_,?_,?_,?_,?_⟩
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
  · simp only [recovery4, Bool.and_eq_true, beq_iff_eq] at tag
    have e2 : c.d2 = 8 := by clear * - tag; tauto
    have eg : c.dg = 4 := by clear * - tag; tauto
    have e1 : c.d1 = 8 := by clear * - tag; tauto
    have hasStar : c.hasDStar = true := by clear * - tag; tauto
    have star : c.dStar = 10 := by clear * - tag; tauto
    have mode : c.mode = 0 := by clear * - tag; tauto
    have loN : c.cLoNum = 10485748 := by clear * - tag; tauto
    have loD : c.cLoDen = 1048575 := by clear * - tag; tauto
    have hiN : c.cHiNum = 21 := by clear * - tag; tauto
    have hiD : c.cHiDen = 2 := by clear * - tag; tauto
    refine Or.inl ⟨_,_,_,_,_,_,_,cover4,rr,cgVal,?_,?_,?_,?_,?_⟩
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
  · simp only [recovery5, Bool.and_eq_true, beq_iff_eq] at tag
    have e2 : c.d2 = 8 := by clear * - tag; tauto
    have eg : c.dg = 4 := by clear * - tag; tauto
    have e1 : c.d1 = 9 := by clear * - tag; tauto
    have hasStar : c.hasDStar = true := by clear * - tag; tauto
    have star : c.dStar = 10 := by clear * - tag; tauto
    have mode : c.mode = 0 := by clear * - tag; tauto
    have loN : c.cLoNum = 10485748 := by clear * - tag; tauto
    have loD : c.cLoDen = 1048575 := by clear * - tag; tauto
    have hiN : c.cHiNum = 21 := by clear * - tag; tauto
    have hiD : c.cHiDen = 2 := by clear * - tag; tauto
    refine Or.inl ⟨_,_,_,_,_,_,_,cover5,rr,cgVal,?_,?_,?_,?_,?_⟩
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
  · simp only [recovery6, Bool.and_eq_true, beq_iff_eq] at tag
    have e2 : c.d2 = 6 := by clear * - tag; tauto
    have eg : c.dg = 4 := by clear * - tag; tauto
    have e1 : c.d1 = 8 := by clear * - tag; tauto
    have hasStar : c.hasDStar = true := by clear * - tag; tauto
    have star : c.dStar = 9 := by clear * - tag; tauto
    have mode : c.mode = 0 := by clear * - tag; tauto
    have loN : c.cLoNum = 9437173 := by clear * - tag; tauto
    have loD : c.cLoDen = 1048575 := by clear * - tag; tauto
    have hiN : c.cHiNum = 19 := by clear * - tag; tauto
    have hiD : c.cHiDen = 2 := by clear * - tag; tauto
    refine Or.inl ⟨_,_,_,_,_,_,_,cover6,rr,cgVal,?_,?_,?_,?_,?_⟩
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
  · simp only [recovery7, Bool.and_eq_true, beq_iff_eq] at tag
    have e2 : c.d2 = 6 := by clear * - tag; tauto
    have eg : c.dg = 4 := by clear * - tag; tauto
    have e1 : c.d1 = 6 := by clear * - tag; tauto
    have hasStar : c.hasDStar = true := by clear * - tag; tauto
    have star : c.dStar = 8 := by clear * - tag; tauto
    have mode : c.mode = 0 := by clear * - tag; tauto
    have loN : c.cLoNum = 8388598 := by clear * - tag; tauto
    have loD : c.cLoDen = 1048575 := by clear * - tag; tauto
    have hiN : c.cHiNum = 17 := by clear * - tag; tauto
    have hiD : c.cHiDen = 2 := by clear * - tag; tauto
    refine Or.inl ⟨_,_,_,_,_,_,_,cover7,rr,cgVal,?_,?_,?_,?_,?_⟩
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
  · simp only [recovery8, Bool.and_eq_true, beq_iff_eq] at tag
    have e2 : c.d2 = 6 := by clear * - tag; tauto
    have eg : c.dg = 4 := by clear * - tag; tauto
    have e1 : c.d1 = 7 := by clear * - tag; tauto
    have hasStar : c.hasDStar = true := by clear * - tag; tauto
    have star : c.dStar = 8 := by clear * - tag; tauto
    have mode : c.mode = 0 := by clear * - tag; tauto
    have loN : c.cLoNum = 8388598 := by clear * - tag; tauto
    have loD : c.cLoDen = 1048575 := by clear * - tag; tauto
    have hiN : c.cHiNum = 17 := by clear * - tag; tauto
    have hiD : c.cHiDen = 2 := by clear * - tag; tauto
    refine Or.inl ⟨_,_,_,_,_,_,_,cover8,rr,cgVal,?_,?_,?_,?_,?_⟩
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
  · simp only [recovery9, Bool.and_eq_true, beq_iff_eq] at tag
    have e2 : c.d2 = 10 := by clear * - tag; tauto
    have eg : c.dg = 6 := by clear * - tag; tauto
    have e1 : c.d1 = 10 := by clear * - tag; tauto
    have hasStar : c.hasDStar = true := by clear * - tag; tauto
    have star : c.dStar = 12 := by clear * - tag; tauto
    have mode : c.mode = 0 := by clear * - tag; tauto
    have loN : c.cLoNum = 12582898 := by clear * - tag; tauto
    have loD : c.cLoDen = 1048575 := by clear * - tag; tauto
    have hiN : c.cHiNum = 25 := by clear * - tag; tauto
    have hiD : c.cHiDen = 2 := by clear * - tag; tauto
    refine Or.inl ⟨_,_,_,_,_,_,_,cover9,rr,cgVal,?_,?_,?_,?_,?_⟩
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
  · simp only [recovery10, Bool.and_eq_true, beq_iff_eq] at tag
    have e2 : c.d2 = 10 := by clear * - tag; tauto
    have eg : c.dg = 6 := by clear * - tag; tauto
    have e1 : c.d1 = 11 := by clear * - tag; tauto
    have hasStar : c.hasDStar = true := by clear * - tag; tauto
    have star : c.dStar = 12 := by clear * - tag; tauto
    have mode : c.mode = 0 := by clear * - tag; tauto
    have loN : c.cLoNum = 12582898 := by clear * - tag; tauto
    have loD : c.cLoDen = 1048575 := by clear * - tag; tauto
    have hiN : c.cHiNum = 25 := by clear * - tag; tauto
    have hiD : c.cHiDen = 2 := by clear * - tag; tauto
    refine Or.inl ⟨_,_,_,_,_,_,_,cover10,rr,cgVal,?_,?_,?_,?_,?_⟩
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
  · simp only [recovery11, Bool.and_eq_true, beq_iff_eq] at tag
    have e2 : c.d2 = 10 := by clear * - tag; tauto
    have eg : c.dg = 8 := by clear * - tag; tauto
    have e1 : c.d1 = 10 := by clear * - tag; tauto
    have hasStar : c.hasDStar = true := by clear * - tag; tauto
    have star : c.dStar = 12 := by clear * - tag; tauto
    have mode : c.mode = 1 := by clear * - tag; tauto
    have loN : c.cLoNum = 12582898 := by clear * - tag; tauto
    have loD : c.cLoDen = 1048575 := by clear * - tag; tauto
    have hiN : c.cHiNum = 25 := by clear * - tag; tauto
    have hiD : c.cHiDen = 2 := by clear * - tag; tauto
    refine Or.inl ⟨_,_,_,_,_,_,_,cover11,rr,cgVal,?_,?_,?_,?_,?_⟩
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
  · simp only [recovery12, Bool.and_eq_true, beq_iff_eq] at tag
    have e2 : c.d2 = 10 := by clear * - tag; tauto
    have eg : c.dg = 8 := by clear * - tag; tauto
    have e1 : c.d1 = 11 := by clear * - tag; tauto
    have hasStar : c.hasDStar = true := by clear * - tag; tauto
    have star : c.dStar = 12 := by clear * - tag; tauto
    have mode : c.mode = 1 := by clear * - tag; tauto
    have loN : c.cLoNum = 12582898 := by clear * - tag; tauto
    have loD : c.cLoDen = 1048575 := by clear * - tag; tauto
    have hiN : c.cHiNum = 25 := by clear * - tag; tauto
    have hiD : c.cHiDen = 2 := by clear * - tag; tauto
    refine Or.inl ⟨_,_,_,_,_,_,_,cover12,rr,cgVal,?_,?_,?_,?_,?_⟩
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
  · simp only [recovery13, Bool.and_eq_true, beq_iff_eq] at tag
    have e2 : c.d2 = 10 := by clear * - tag; tauto
    have eg : c.dg = 10 := by clear * - tag; tauto
    have e1 : c.d1 = 11 := by clear * - tag; tauto
    have hasStar : c.hasDStar = true := by clear * - tag; tauto
    have star : c.dStar = 12 := by clear * - tag; tauto
    have mode : c.mode = 1 := by clear * - tag; tauto
    have loN : c.cLoNum = 12582898 := by clear * - tag; tauto
    have loD : c.cLoDen = 1048575 := by clear * - tag; tauto
    have hiN : c.cHiNum = 25 := by clear * - tag; tauto
    have hiD : c.cHiDen = 2 := by clear * - tag; tauto
    refine Or.inl ⟨_,_,_,_,_,_,_,cover13,rr,cgVal,?_,?_,?_,?_,?_⟩
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
  · simp only [recovery14, Bool.and_eq_true, beq_iff_eq] at tag
    have e2 : c.d2 = 8 := by clear * - tag; tauto
    have eg : c.dg = 6 := by clear * - tag; tauto
    have e1 : c.d1 = 8 := by clear * - tag; tauto
    have hasStar : c.hasDStar = true := by clear * - tag; tauto
    have star : c.dStar = 10 := by clear * - tag; tauto
    have mode : c.mode = 1 := by clear * - tag; tauto
    have loN : c.cLoNum = 10485748 := by clear * - tag; tauto
    have loD : c.cLoDen = 1048575 := by clear * - tag; tauto
    have hiN : c.cHiNum = 21 := by clear * - tag; tauto
    have hiD : c.cHiDen = 2 := by clear * - tag; tauto
    refine Or.inl ⟨_,_,_,_,_,_,_,cover14,rr,cgVal,?_,?_,?_,?_,?_⟩
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
  · simp only [recovery15, Bool.and_eq_true, beq_iff_eq] at tag
    have e2 : c.d2 = 8 := by clear * - tag; tauto
    have eg : c.dg = 6 := by clear * - tag; tauto
    have e1 : c.d1 = 9 := by clear * - tag; tauto
    have hasStar : c.hasDStar = true := by clear * - tag; tauto
    have star : c.dStar = 10 := by clear * - tag; tauto
    have mode : c.mode = 1 := by clear * - tag; tauto
    have loN : c.cLoNum = 10485748 := by clear * - tag; tauto
    have loD : c.cLoDen = 1048575 := by clear * - tag; tauto
    have hiN : c.cHiNum = 21 := by clear * - tag; tauto
    have hiD : c.cHiDen = 2 := by clear * - tag; tauto
    refine Or.inl ⟨_,_,_,_,_,_,_,cover15,rr,cgVal,?_,?_,?_,?_,?_⟩
    · simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
    · simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
    · simpa only [←hcdg,eg,Nat.cast_ofNat] using hcg_lo
    · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
    · refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
      · simpa only [←hcd2,←hcdg,←hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
      · simpa only [←hcd1,←hcdg,e1,eg] using hlch1_sum
      · simpa only [←hcd2,←hcdg,e2,eg] using hlch2_sum
      · have b := hrf0 hasStar
        rw [eg,star,mode] at b
        simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b

namespace LowerTilt
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[23/10, 249/100]` (`m = 50, s = 9, d = 2, knee = 6`) -/

def t2RankFee (k : ℕ) : ℕ :=
  rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7

theorem t2RankFee_eq (k : ℕ) :
    t2RankFee k = rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7 := by
  simp only [t2RankFee, rankKerDFast_eq]

private theorem t2_fee_constant (k : ℕ) (h : 50 ≤ k) : t2RankFee k = rankKerD 48 9 := by
  rw [t2RankFee_eq]
  unfold mult
  rw [if_neg (by omega), Nat.min_eq_right (by omega), Nat.sub_self, zero_mul, add_zero,
    Nat.sub_eq_zero_of_le (by omega : 50 - 2 ≤ k)]
  have h0 : rankKerD 0 7 = 0 := by decide
  rw [h0, Nat.sub_zero]

def t2Rhs (k : ℕ) (hit : Bool) : ℕ :=
  1511666455 * fit hit (2 * k - 1) + 864588235 * (2 * k - 1 - 1)

def t2Point (k : ℕ) (hit : Bool) : Prop :=
  10000000000 * t2RankFee k + 2500 * fit hit 1511666455 ≤ 67640000025000 + 2500 * t2Rhs k hit

instance (k : ℕ) (hit : Bool) : Decidable (t2Point k hit) :=
  inferInstanceAs (Decidable (_ ≤ _))

def checkT2Points : Bool :=
  (List.range 51).all fun k => decide (t2Point k false) && decide (t2Point k true)

private theorem t2Points_ok : checkT2Points = true := by decide +kernel

private theorem t2_point_sound (k : ℕ) (hit : Bool) : t2Point k hit := by
  have bounded (a : ℕ) (ha : a ≤ 50) : t2Point a hit := by
    have h := (List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
    have e := (Bool.and_eq_true _ _).mp h
    cases hit
    · exact of_decide_eq_true e.1
    · exact of_decide_eq_true e.2
  by_cases hk : k ≤ 50
  · exact bounded k hk
  · have a1 : 2 * 50 - 1 ≤ 2 * k - 1 := by omega
    have a2 : 2 * 50 - 1 - 1 ≤ 2 * k - 1 - 1 := by omega
    have fit_mono {a b : ℕ} (h : a ≤ b) : fit hit a ≤ fit hit b := by cases hit <;> simp [fit, h]
    have growth : t2Rhs 50 hit ≤ t2Rhs k hit := by
      unfold t2Rhs
      gcongr
      exact fit_mono a1
    have h := bounded 50 le_rfl
    unfold t2Point at h ⊢
    rw [t2_fee_constant k (by omega), ← t2_fee_constant 50 le_rfl]
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)

def t2RawLinear (c : ℚ) : ℚ :=
  -(1511666455 : ℚ) * A + 1511666455 * ((c - 1) * wY + 1) + 864588235 * ((c - 2) * wY + 1)

def t2Objective (c : ℚ) : ℚ :=
  (131074103494437 : ℚ) / 760217600000000000 + (67640000025000 : ℚ) / (2500 * 10000000000) +
    t2RawLinear c / ((N : ℚ) * 10000000000)

def t2Quotient (c : ℚ) : ℚ := B6402ProfileSecant.vquotLbQ 171489521 2 50 9 c

private theorem t2Endpoints_ok :
    t2Objective (23 / 10) < t2Quotient (23 / 10) ∧ t2Objective (249 / 100) < t2Quotient (249 / 100) := by
  decide +kernel

private theorem t2_spatial {E : Type*} [Fintype E] [DecidableEq E] (n : Fintype.card E = N)
    (k : E → ℕ) (S : Finset E) (c : ℚ) (lo : (23 : ℚ) / 10 ≤ c) (hi : c ≤ 249 / 100)
    (h : T2Profile k S c) :
    (131074103494437 : ℚ) / 760217600000000000 + (∑ i, (t2RankFee (k i) : ℚ)) / ((N : ℚ) * 2500) < t2Quotient c := by
  classical
  let u (i : E) := t2Rhs (k i) (decide (i ∈ S))
  have pt := Finset.sum_le_sum (s := Finset.univ) (fun (i : E) _ => t2_point_sound (k i) (decide (i ∈ S)))
  change (∑ i, (10000000000 * t2RankFee (k i) + 2500 * fit (decide (i ∈ S)) 1511666455)) ≤
    (∑ i, (67640000025000 + 2500 * u i)) at pt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fit_eq, Finset.sum_const, Finset.card_univ, n,
    nsmul_eq_mul, Nat.cast_id] at pt
  have pq : (10000000000 : ℚ) * (∑ i, (t2RankFee (k i) : ℚ)) + 2500 * (S.card : ℚ) * 1511666455 ≤
      (N : ℚ) * 67640000025000 + 2500 * (∑ i, (u i : ℚ)) := by
    exact_mod_cast (show 10000000000 * (∑ i, t2RankFee (k i)) + 2500 * S.card * 1511666455 ≤
      N * 67640000025000 + 2500 * (∑ i, u i) by simpa only [mul_assoc] using pt)
  have expr : (∑ i, u i) =
      1511666455 * (∑ i ∈ S, (2 * k i - 1)) + 864588235 * (∑ i, (2 * k i - 1 - 1)) := by
    dsimp only [u, t2Rhs]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fit_eq]
  have eq := congrArg (fun m : ℕ => (m : ℚ)) expr
  push_cast at eq
  have lin : (∑ i, (u i : ℚ)) - (S.card : ℚ) * 1511666455 ≤ t2RawLinear c := by
    rw [eq]; unfold t2RawLinear
    have count : (A : ℚ) ≤ S.card := by exact_mod_cast h.many
    have h0 := mul_le_mul_of_nonneg_right count (by positivity : (0 : ℚ) ≤ 1511666455)
    have h1 := mul_le_mul_of_nonneg_left h.f1Fit (by positivity : (0 : ℚ) ≤ 1511666455)
    have h2 := mul_le_mul_of_nonneg_left h.lc1Lead (by positivity : (0 : ℚ) ≤ 864588235)
    linarith only [h0, h1, h2]
  have un : (∑ i, (t2RankFee (k i) : ℚ)) / ((N : ℚ) * 2500) ≤
      (67640000025000 : ℚ) / (2500 * 10000000000) + t2RawLinear c / ((N : ℚ) * 10000000000) := by
    have raw : (10000000000 : ℚ) * (∑ i, (t2RankFee (k i) : ℚ)) ≤
        (N : ℚ) * 67640000025000 + 2500 * t2RawLinear c := by linarith only [pq, lin]
    have nn : (0 : ℚ) < N := by decide
    apply (div_le_iff₀ (by positivity)).mpr
    have clean := (le_div_iff₀ (by positivity : (0 : ℚ) < 10000000000)).mpr (by linarith only [raw] :
      (∑ i, (t2RankFee (k i) : ℚ)) * 10000000000 ≤ (N : ℚ) * 67640000025000 + 2500 * t2RawLinear c)
    exact clean.trans (by field_simp [nn.ne']; ring_nf; exact le_rfl)
  let t := (c - 23 / 10) / (249 / 100 - 23 / 10)
  have den : (0 : ℚ) < 249 / 100 - 23 / 10 := by norm_num
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) den.le
  have t1 : t ≤ 1 := (div_le_one den).mpr (sub_le_sub_right hi _)
  have cl : c = (1 - t) * (23 / 10) + t * (249 / 100) := by dsimp [t]; field_simp [den.ne']; ring
  have aff : t2Objective c = (1 - t) * t2Objective (23 / 10) + t * t2Objective (249 / 100) := by
    rw [cl]; unfold t2Objective t2RawLinear; ring
  have sec : (1 - t) * t2Quotient (23 / 10) + t * t2Quotient (249 / 100) ≤ t2Quotient c :=
    B6402ProfileSecant.vquotLbQ_ge_secant 171489521 2 50 9 (by decide) lo hi (by norm_num)
  have objLt : t2Objective c < t2Quotient c := by
    rw [aff]
    exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
  unfold t2Objective at objLt
  linarith only [objLt, un]

private def t2Loss : ℕ :=
  varsKerDExact wY 171489521 9 * (171489521 / (wY - 1)) + N * rankKerD 60 9 * (291 + 9 + 2 * 60)

private theorem t2Loss_ok :
    (t2Loss : ℚ) ≤ ((131074103494437 : ℚ) / 760217600000000000) * N * 2500 * 43000000 := by
  decide +kernel

private theorem t2_fee (k T H : ℕ) (ht : H ≤ T) (hh : H ≤ 291) :
    localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
      (t2RankFee k : ℤ) * (T + 1) + (rankKerD 60 9 : ℤ) * ((291 + 9 + 2 * 60 : ℕ) : ℤ) := by
  let μ := mult 50 2 6 k
  let a := rankKerD (μ - k) 7
  have μmax : μ ≤ 60 := mult_le 50 2 6 k (by decide)
  have hA : a ≤ rankKerD 60 9 :=
    ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
      (rankKerD_mono_left _ μmax)
  have L := local_cost (μ - k) 7
  have LL : localMoment (μ - k) 7 + a * H ≤ rankKerD 60 9 * (291 + 9 + 2 * 60) := by
    have h₁ : 7 + 2 * (μ - k) + H ≤ 291 + 9 + 2 * 60 := by omega
    have h₂ := Nat.mul_le_mul hA h₁
    rw [Nat.mul_add] at h₂
    exact (Nat.add_le_add_right L _).trans h₂
  have rf : (t2RankFee k : ℤ) = (rankKerD μ 9 : ℤ) - a := by
    rw [t2RankFee_eq]
    exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
  have LC : (localMoment (μ - k) 7 : ℤ) + a * H ≤ (rankKerD 60 9 : ℤ) * ((291 + 9 + 2 * 60 : ℕ) : ℤ) := by
    exact_mod_cast LL
  have nn : (0 : ℤ) ≤ localMoment μ 9 := Int.natCast_nonneg _
  change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H) ≤ _
  unfold localSize
  rw [rf, Nat.cast_sub ht]
  dsimp only [a] at LC ⊢
  simp only [Nat.cast_one, one_mul]
  nlinarith only [LC, nn]

def t2Degree : ℕ := (2 * 171489521 + 9 * (2610952 - 2 * (wY - 1))) / wY
def t2Height : ℕ := 2 * 43000000 + 9 * 291

theorem t2Priced :
    max (t2Height : ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height) ≤ 1000000000000000000 ∧
    t2Degree ≤ 99950 ∧ t2Height < 2 ^ 192 := by
  decide +kernel

theorem from_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 291)
    (S : Finset I) (lo : (23 : ℚ) / 10 ≤ (f.WF : ℚ) / wY) (hi : (f.WF : ℚ) / wY ≤ 249 / 100)
    (geom : T2Profile f.k S ((f.WF : ℚ) / wY)) :
    ∃ R : BiPoly (Polynomial K), R ≠ 0 ∧ R.natDegree ≤ t2Degree ∧
      (∀ j a, ((R.coeff j).coeff a).natDegree ≤ t2Height) ∧
      ∀ (z : K) (P : K[X]) (U : Finset I), P.natDegree ≤ wY → A ≤ U.card →
        (∀ i ∈ U, P.eval (BinaryIRSProfile.domain i) = u₀ i + z * u₁ i) →
        evalContact (evalZContact f.F z) P = 0 → triEval (f.F.coeff 1) z P ≠ 0 →
        triEval R z P = 0 := by
  have pos : (0 : ℚ) < wY := by decide
  have wfQ : (f.WF : ℚ) ≤ 2610952 := by
    have h := mul_le_mul_of_nonneg_right hi pos.le
    rw [div_mul_cancel₀ _ pos.ne'] at h
    exact h.trans (by norm_num [wY])
  have wf : f.WF ≤ 2610952 := by exact_mod_cast wfQ
  have ww : f.WF ≤ 171489521 := wf.trans (by decide)
  have n : Fintype.card I = N := by rw [BinaryIRSProfile.card_index]; rfl
  have span := t2_spatial n f.k S ((f.WF : ℚ) / wY) lo hi geom
  have hQ := B6402ProfileSecant.vquotLbQ_le_exact 171489521 2 50 9 f.WF (by decide) ww
    (show (f.WF : ℚ) / wY * wY ≤ f.WF by rw [div_mul_cancel₀ _ pos.ne'])
  have hs : (131074103494437 : ℚ) / 760217600000000000 + (∑ i, (t2RankFee (f.k i) : ℚ)) / ((N : ℚ) * 2500) <
      ((varsKerDExact wY 171489521 9 : ℚ) - varsKerDExact wY (171489521 - f.WF) 7) / ((N : ℚ) * 2500) := by
    change _ ≤ ((varsKerDExact wY 171489521 9 : ℚ) - varsKerDExact wY (171489521 - f.WF) 7) / ((N : ℚ) * 50 * 50) at hQ
    rw [show (N : ℚ) * 50 * 50 = (N : ℚ) * 2500 by ring] at hQ
    exact span.trans_le hQ
  have ht : mixed 1 f.F ≤ 43000000 := seed.trans (by decide)
  have budget :
      (∑ i, (localSize (mult 50 2 6 (f.k i)) 9 1 43000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (43000000 - mixed 1 f.F))) <
      sourceSize wY 171489521 9 1 43000000 - sourceSize wY (171489521 - f.WF) 7 1 (43000000 - mixed 1 f.F) := by
    let H := mixed 1 f.F
    let V : ℤ := (varsKerDExact wY 171489521 9 : ℤ) - varsKerDExact wY (171489521 - f.WF) 7
    have lc : (∑ i, (localSize (mult 50 2 6 (f.k i)) 9 1 43000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (43000000 - H))) ≤
        (∑ i, (t2RankFee (f.k i) : ℤ)) * (43000000 + 1) + (N : ℤ) * (rankKerD 60 9 : ℤ) * ((291 + 9 + 2 * 60 : ℕ) : ℤ) := by
      have each := Finset.sum_le_sum (s := Finset.univ) (fun i _ => t2_fee (f.k i) 43000000 H ht seed)
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, n, nsmul_eq_mul] at each
      exact each
    have localQ : (∑ i, ((localSize (mult 50 2 6 (f.k i)) 9 1 43000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (43000000 - H) : ℤ) : ℚ)) ≤
        (∑ i, (t2RankFee (f.k i) : ℚ)) * (43000000 + 1) +
        (N : ℚ) * (rankKerD 60 9 : ℚ) * ((291 + 9 + 2 * 60 : ℕ) : ℚ) := by
      have hq := (Int.cast_le (R := ℚ)).mpr lc
      push_cast at hq ⊢; nlinarith only [hq]
    have gc : (gMoment wY 171489521 9 : ℚ) ≤ (varsKerDExact wY 171489521 9 : ℚ) * (171489521 / (wY - 1) : ℕ) := by
      exact_mod_cast global_cost 171489521 9
    have cof : (varsKerDExact wY (171489521 - f.WF) 7 : ℚ) * ((43000000 : ℚ) - H + 1) ≤
        (varsKerDExact wY (171489521 - f.WF) 7 : ℚ) * (43000000 + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hH : (0 : ℚ) ≤ H := by positivity
      linarith
    have cm : (0 : ℚ) ≤ (gMoment wY (171489521 - f.WF) 7 : ℚ) := by positivity
    have slack : (t2Loss : ℚ) < ((131074103494437 : ℚ) / 760217600000000000) * N * 2500 * (43000000 + 1) := by
      have hpos : (0 : ℚ) < ((131074103494437 : ℚ) / 760217600000000000) * N * 2500 := by norm_num [N]
      linarith only [t2Loss_ok, hpos]
    have lossOK : (varsKerDExact wY 171489521 9 : ℚ) * (171489521 / (wY - 1) : ℕ) +
        (N : ℚ) * (rankKerD 60 9 : ℚ) * ((291 + 9 + 2 * 60 : ℕ) : ℚ) = (t2Loss : ℚ) := by
      unfold t2Loss; push_cast; rfl
    have strict : ((131074103494437 : ℚ) / 760217600000000000) * N * 2500 * (43000000 + 1) +
        (∑ i, (t2RankFee (f.k i) : ℚ)) * (43000000 + 1) < (V : ℚ) * (43000000 + 1) := by
      have nm : (0 : ℚ) < (N : ℚ) * 2500 := by norm_num [N]
      have step := mul_lt_mul_of_pos_left hs nm
      rw [mul_add, mul_div_cancel₀ _ nm.ne', mul_div_cancel₀ _ nm.ne'] at step
      have tp : (0 : ℚ) < 43000000 + 1 := by positivity
      have fin := mul_lt_mul_of_pos_right step tp
      dsimp only [V]; push_cast at fin ⊢; nlinarith only [fin]
    have sc : ((sourceSize wY 171489521 9 1 43000000 -
        sourceSize wY (171489521 - f.WF) 7 1 (43000000 - H) : ℤ) : ℚ) =
        (varsKerDExact wY 171489521 9 : ℚ) * (43000000 + 1) - gMoment wY 171489521 9 -
        ((varsKerDExact wY (171489521 - f.WF) 7 : ℚ) * ((43000000 : ℚ) - H + 1) -
          gMoment wY (171489521 - f.WF) 7) := by
      unfold sourceSize
      have ht' : H ≤ 43000000 := ht
      push_cast [Nat.cast_sub ht']
      ring
    apply (Int.cast_lt (R := ℚ)).mp
    rw [sc]
    push_cast at localQ ⊢
    dsimp only [V] at strict; push_cast at strict
    nlinarith only [strict, slack, lossOK, localQ, gc, cof, cm]
  have cg : 171489521 / (wY - 1) ≤ 43000000 - mixed 1 f.F + 1 := by
    have hcap : 291 + 171489521 / (wY - 1) ≤ 43000000 := by decide
    omega
  have cl : 9 + 2 * (50 + (6 - 1) * 2) ≤ 43000000 - mixed 1 f.F + 1 := by omega
  exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 171489521 43000000 2610952 (by decide) (by decide)
    wf (by decide) seed ht cg cl budget (by decide)

theorem labels_of_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 291)
    (fits : Finset I) (lo : (23 : ℚ) / 10 ≤ (f.WF : ℚ) / wY) (hi : (f.WF : ℚ) / wY ≤ 249 / 100)
    (geom : T2Profile f.k fits ((f.WF : ℚ) / wY))
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY) (many : ∀ z ∈ S, A ≤ (Az z).card)
    (matchP : ∀ z ∈ S, ∀ i ∈ Az z, (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z * u₁ i)
    (onF : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (nonzero : ∀ z ∈ S, triEval (f.F.coeff 1) z (P z) ≠ 0) (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z)) :
    (S.card : ℚ) ≤ 1000000000000000000 := by
  obtain ⟨R, ne, rb, cap, zero⟩ := from_t2_recovery f seed fits lo hi geom
  apply le_trans _ t2Priced.1
  exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
    (fun z hz => zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
    many (fun z hz i hi => by simpa only [pow_one] using matchP z hz i hi) bad

end LowerTilt

namespace MiddleTilt
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[249/100, 64/25]` (`m = 50, s = 9, d = 2, knee = 6`) -/

def t2RankFee (k : ℕ) : ℕ :=
  rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7

theorem t2RankFee_eq (k : ℕ) :
    t2RankFee k = rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7 := by
  simp only [t2RankFee, rankKerDFast_eq]

private theorem t2_fee_constant (k : ℕ) (h : 50 ≤ k) : t2RankFee k = rankKerD 48 9 := by
  rw [t2RankFee_eq]
  unfold mult
  rw [if_neg (by omega), Nat.min_eq_right (by omega), Nat.sub_self, zero_mul, add_zero,
    Nat.sub_eq_zero_of_le (by omega : 50 - 2 ≤ k)]
  have h0 : rankKerD 0 7 = 0 := by decide
  rw [h0, Nat.sub_zero]

def t2Rhs (k : ℕ) (hit : Bool) : ℕ :=
  2 * fit hit (2 * k - 1) + 864588235 * (2 * k - 1 - 1)

def t2Point (k : ℕ) (hit : Bool) : Prop :=
  10000000000 * t2RankFee k + 2500 * fit hit 2 ≤ 67640000025000 + 2500 * t2Rhs k hit

instance (k : ℕ) (hit : Bool) : Decidable (t2Point k hit) :=
  inferInstanceAs (Decidable (_ ≤ _))

def checkT2Points : Bool :=
  (List.range 51).all fun k => decide (t2Point k false) && decide (t2Point k true)

private theorem t2Points_ok : checkT2Points = true := by decide +kernel

private theorem t2_point_sound (k : ℕ) (hit : Bool) : t2Point k hit := by
  have bounded (a : ℕ) (ha : a ≤ 50) : t2Point a hit := by
    have h := (List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
    have e := (Bool.and_eq_true _ _).mp h
    cases hit
    · exact of_decide_eq_true e.1
    · exact of_decide_eq_true e.2
  by_cases hk : k ≤ 50
  · exact bounded k hk
  · have a1 : 2 * 50 - 1 ≤ 2 * k - 1 := by omega
    have a2 : 2 * 50 - 1 - 1 ≤ 2 * k - 1 - 1 := by omega
    have fit_mono {a b : ℕ} (h : a ≤ b) : fit hit a ≤ fit hit b := by cases hit <;> simp [fit, h]
    have growth : t2Rhs 50 hit ≤ t2Rhs k hit := by
      unfold t2Rhs
      gcongr
      exact fit_mono a1
    have h := bounded 50 le_rfl
    unfold t2Point at h ⊢
    rw [t2_fee_constant k (by omega), ← t2_fee_constant 50 le_rfl]
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)

def t2RawLinear (c : ℚ) : ℚ :=
  -(2 : ℚ) * A + 2 * ((c - 1) * wY + 1) + 864588235 * ((c - 2) * wY + 1)

def t2Objective (c : ℚ) : ℚ :=
  (38400000000000 : ℚ) / 760217600000000000 + (67640000025000 : ℚ) / (2500 * 10000000000) +
    t2RawLinear c / ((N : ℚ) * 10000000000)

def t2Quotient (c : ℚ) : ℚ := B6402ProfileSecant.vquotLbQ 171342719 2 50 9 c

private theorem t2Endpoints_ok :
    t2Objective (249 / 100) < t2Quotient (249 / 100) ∧ t2Objective (64 / 25) < t2Quotient (64 / 25) := by
  decide +kernel

private theorem t2_spatial {E : Type*} [Fintype E] [DecidableEq E] (n : Fintype.card E = N)
    (k : E → ℕ) (S : Finset E) (c : ℚ) (lo : (249 : ℚ) / 100 ≤ c) (hi : c ≤ 64 / 25)
    (h : T2Profile k S c) :
    (38400000000000 : ℚ) / 760217600000000000 + (∑ i, (t2RankFee (k i) : ℚ)) / ((N : ℚ) * 2500) < t2Quotient c := by
  classical
  let u (i : E) := t2Rhs (k i) (decide (i ∈ S))
  have pt := Finset.sum_le_sum (s := Finset.univ) (fun (i : E) _ => t2_point_sound (k i) (decide (i ∈ S)))
  change (∑ i, (10000000000 * t2RankFee (k i) + 2500 * fit (decide (i ∈ S)) 2)) ≤
    (∑ i, (67640000025000 + 2500 * u i)) at pt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fit_eq, Finset.sum_const, Finset.card_univ, n,
    nsmul_eq_mul, Nat.cast_id] at pt
  have pq : (10000000000 : ℚ) * (∑ i, (t2RankFee (k i) : ℚ)) + 2500 * (S.card : ℚ) * 2 ≤
      (N : ℚ) * 67640000025000 + 2500 * (∑ i, (u i : ℚ)) := by
    exact_mod_cast (show 10000000000 * (∑ i, t2RankFee (k i)) + 2500 * S.card * 2 ≤
      N * 67640000025000 + 2500 * (∑ i, u i) by simpa only [mul_assoc] using pt)
  have expr : (∑ i, u i) =
      2 * (∑ i ∈ S, (2 * k i - 1)) + 864588235 * (∑ i, (2 * k i - 1 - 1)) := by
    dsimp only [u, t2Rhs]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fit_eq]
  have eq := congrArg (fun m : ℕ => (m : ℚ)) expr
  push_cast at eq
  have lin : (∑ i, (u i : ℚ)) - (S.card : ℚ) * 2 ≤ t2RawLinear c := by
    rw [eq]; unfold t2RawLinear
    have count : (A : ℚ) ≤ S.card := by exact_mod_cast h.many
    have h0 := mul_le_mul_of_nonneg_right count (by positivity : (0 : ℚ) ≤ 2)
    have h1 := mul_le_mul_of_nonneg_left h.f1Fit (by positivity : (0 : ℚ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_left h.lc1Lead (by positivity : (0 : ℚ) ≤ 864588235)
    linarith only [h0, h1, h2]
  have un : (∑ i, (t2RankFee (k i) : ℚ)) / ((N : ℚ) * 2500) ≤
      (67640000025000 : ℚ) / (2500 * 10000000000) + t2RawLinear c / ((N : ℚ) * 10000000000) := by
    have raw : (10000000000 : ℚ) * (∑ i, (t2RankFee (k i) : ℚ)) ≤
        (N : ℚ) * 67640000025000 + 2500 * t2RawLinear c := by linarith only [pq, lin]
    have nn : (0 : ℚ) < N := by decide
    apply (div_le_iff₀ (by positivity)).mpr
    have clean := (le_div_iff₀ (by positivity : (0 : ℚ) < 10000000000)).mpr (by linarith only [raw] :
      (∑ i, (t2RankFee (k i) : ℚ)) * 10000000000 ≤ (N : ℚ) * 67640000025000 + 2500 * t2RawLinear c)
    exact clean.trans (by field_simp [nn.ne']; ring_nf; exact le_rfl)
  let t := (c - 249 / 100) / (64 / 25 - 249 / 100)
  have den : (0 : ℚ) < 64 / 25 - 249 / 100 := by norm_num
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) den.le
  have t1 : t ≤ 1 := (div_le_one den).mpr (sub_le_sub_right hi _)
  have cl : c = (1 - t) * (249 / 100) + t * (64 / 25) := by dsimp [t]; field_simp [den.ne']; ring
  have aff : t2Objective c = (1 - t) * t2Objective (249 / 100) + t * t2Objective (64 / 25) := by
    rw [cl]; unfold t2Objective t2RawLinear; ring
  have sec : (1 - t) * t2Quotient (249 / 100) + t * t2Quotient (64 / 25) ≤ t2Quotient c :=
    B6402ProfileSecant.vquotLbQ_ge_secant 171342719 2 50 9 (by decide) lo hi (by norm_num)
  have objLt : t2Objective c < t2Quotient c := by
    rw [aff]
    exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
  unfold t2Objective at objLt
  linarith only [objLt, un]

private def t2Loss : ℕ :=
  varsKerDExact wY 171342719 9 * (171342719 / (wY - 1)) + N * rankKerD 60 9 * (291 + 9 + 2 * 60)

private theorem t2Loss_ok :
    (t2Loss : ℚ) ≤ ((38400000000000 : ℚ) / 760217600000000000) * N * 2500 * 145000000 := by
  decide +kernel

private theorem t2_fee (k T H : ℕ) (ht : H ≤ T) (hh : H ≤ 291) :
    localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
      (t2RankFee k : ℤ) * (T + 1) + (rankKerD 60 9 : ℤ) * ((291 + 9 + 2 * 60 : ℕ) : ℤ) := by
  let μ := mult 50 2 6 k
  let a := rankKerD (μ - k) 7
  have μmax : μ ≤ 60 := mult_le 50 2 6 k (by decide)
  have hA : a ≤ rankKerD 60 9 :=
    ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
      (rankKerD_mono_left _ μmax)
  have L := local_cost (μ - k) 7
  have LL : localMoment (μ - k) 7 + a * H ≤ rankKerD 60 9 * (291 + 9 + 2 * 60) := by
    have h₁ : 7 + 2 * (μ - k) + H ≤ 291 + 9 + 2 * 60 := by omega
    have h₂ := Nat.mul_le_mul hA h₁
    rw [Nat.mul_add] at h₂
    exact (Nat.add_le_add_right L _).trans h₂
  have rf : (t2RankFee k : ℤ) = (rankKerD μ 9 : ℤ) - a := by
    rw [t2RankFee_eq]
    exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
  have LC : (localMoment (μ - k) 7 : ℤ) + a * H ≤ (rankKerD 60 9 : ℤ) * ((291 + 9 + 2 * 60 : ℕ) : ℤ) := by
    exact_mod_cast LL
  have nn : (0 : ℤ) ≤ localMoment μ 9 := Int.natCast_nonneg _
  change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H) ≤ _
  unfold localSize
  rw [rf, Nat.cast_sub ht]
  dsimp only [a] at LC ⊢
  simp only [Nat.cast_one, one_mul]
  nlinarith only [LC, nn]

def t2Degree : ℕ := (2 * 171342719 + 9 * (2684352 - 2 * (wY - 1))) / wY
def t2Height : ℕ := 2 * 145000000 + 9 * 291

theorem t2Priced :
    max (t2Height : ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height) ≤ 1000000000000000000 ∧
    t2Degree ≤ 99950 ∧ t2Height < 2 ^ 192 := by
  decide +kernel

theorem from_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 291)
    (S : Finset I) (lo : (249 : ℚ) / 100 ≤ (f.WF : ℚ) / wY) (hi : (f.WF : ℚ) / wY ≤ 64 / 25)
    (geom : T2Profile f.k S ((f.WF : ℚ) / wY)) :
    ∃ R : BiPoly (Polynomial K), R ≠ 0 ∧ R.natDegree ≤ t2Degree ∧
      (∀ j a, ((R.coeff j).coeff a).natDegree ≤ t2Height) ∧
      ∀ (z : K) (P : K[X]) (U : Finset I), P.natDegree ≤ wY → A ≤ U.card →
        (∀ i ∈ U, P.eval (BinaryIRSProfile.domain i) = u₀ i + z * u₁ i) →
        evalContact (evalZContact f.F z) P = 0 → triEval (f.F.coeff 1) z P ≠ 0 →
        triEval R z P = 0 := by
  have pos : (0 : ℚ) < wY := by decide
  have wfQ : (f.WF : ℚ) ≤ 2684352 := by
    have h := mul_le_mul_of_nonneg_right hi pos.le
    rw [div_mul_cancel₀ _ pos.ne'] at h
    exact h.trans (by norm_num [wY])
  have wf : f.WF ≤ 2684352 := by exact_mod_cast wfQ
  have ww : f.WF ≤ 171342719 := wf.trans (by decide)
  have n : Fintype.card I = N := by rw [BinaryIRSProfile.card_index]; rfl
  have span := t2_spatial n f.k S ((f.WF : ℚ) / wY) lo hi geom
  have hQ := B6402ProfileSecant.vquotLbQ_le_exact 171342719 2 50 9 f.WF (by decide) ww
    (show (f.WF : ℚ) / wY * wY ≤ f.WF by rw [div_mul_cancel₀ _ pos.ne'])
  have hs : (38400000000000 : ℚ) / 760217600000000000 + (∑ i, (t2RankFee (f.k i) : ℚ)) / ((N : ℚ) * 2500) <
      ((varsKerDExact wY 171342719 9 : ℚ) - varsKerDExact wY (171342719 - f.WF) 7) / ((N : ℚ) * 2500) := by
    change _ ≤ ((varsKerDExact wY 171342719 9 : ℚ) - varsKerDExact wY (171342719 - f.WF) 7) / ((N : ℚ) * 50 * 50) at hQ
    rw [show (N : ℚ) * 50 * 50 = (N : ℚ) * 2500 by ring] at hQ
    exact span.trans_le hQ
  have ht : mixed 1 f.F ≤ 145000000 := seed.trans (by decide)
  have budget :
      (∑ i, (localSize (mult 50 2 6 (f.k i)) 9 1 145000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (145000000 - mixed 1 f.F))) <
      sourceSize wY 171342719 9 1 145000000 - sourceSize wY (171342719 - f.WF) 7 1 (145000000 - mixed 1 f.F) := by
    let H := mixed 1 f.F
    let V : ℤ := (varsKerDExact wY 171342719 9 : ℤ) - varsKerDExact wY (171342719 - f.WF) 7
    have lc : (∑ i, (localSize (mult 50 2 6 (f.k i)) 9 1 145000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (145000000 - H))) ≤
        (∑ i, (t2RankFee (f.k i) : ℤ)) * (145000000 + 1) + (N : ℤ) * (rankKerD 60 9 : ℤ) * ((291 + 9 + 2 * 60 : ℕ) : ℤ) := by
      have each := Finset.sum_le_sum (s := Finset.univ) (fun i _ => t2_fee (f.k i) 145000000 H ht seed)
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, n, nsmul_eq_mul] at each
      exact each
    have localQ : (∑ i, ((localSize (mult 50 2 6 (f.k i)) 9 1 145000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (145000000 - H) : ℤ) : ℚ)) ≤
        (∑ i, (t2RankFee (f.k i) : ℚ)) * (145000000 + 1) +
        (N : ℚ) * (rankKerD 60 9 : ℚ) * ((291 + 9 + 2 * 60 : ℕ) : ℚ) := by
      have hq := (Int.cast_le (R := ℚ)).mpr lc
      push_cast at hq ⊢; nlinarith only [hq]
    have gc : (gMoment wY 171342719 9 : ℚ) ≤ (varsKerDExact wY 171342719 9 : ℚ) * (171342719 / (wY - 1) : ℕ) := by
      exact_mod_cast global_cost 171342719 9
    have cof : (varsKerDExact wY (171342719 - f.WF) 7 : ℚ) * ((145000000 : ℚ) - H + 1) ≤
        (varsKerDExact wY (171342719 - f.WF) 7 : ℚ) * (145000000 + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hH : (0 : ℚ) ≤ H := by positivity
      linarith
    have cm : (0 : ℚ) ≤ (gMoment wY (171342719 - f.WF) 7 : ℚ) := by positivity
    have slack : (t2Loss : ℚ) < ((38400000000000 : ℚ) / 760217600000000000) * N * 2500 * (145000000 + 1) := by
      have hpos : (0 : ℚ) < ((38400000000000 : ℚ) / 760217600000000000) * N * 2500 := by norm_num [N]
      linarith only [t2Loss_ok, hpos]
    have lossOK : (varsKerDExact wY 171342719 9 : ℚ) * (171342719 / (wY - 1) : ℕ) +
        (N : ℚ) * (rankKerD 60 9 : ℚ) * ((291 + 9 + 2 * 60 : ℕ) : ℚ) = (t2Loss : ℚ) := by
      unfold t2Loss; push_cast; rfl
    have strict : ((38400000000000 : ℚ) / 760217600000000000) * N * 2500 * (145000000 + 1) +
        (∑ i, (t2RankFee (f.k i) : ℚ)) * (145000000 + 1) < (V : ℚ) * (145000000 + 1) := by
      have nm : (0 : ℚ) < (N : ℚ) * 2500 := by norm_num [N]
      have step := mul_lt_mul_of_pos_left hs nm
      rw [mul_add, mul_div_cancel₀ _ nm.ne', mul_div_cancel₀ _ nm.ne'] at step
      have tp : (0 : ℚ) < 145000000 + 1 := by positivity
      have fin := mul_lt_mul_of_pos_right step tp
      dsimp only [V]; push_cast at fin ⊢; nlinarith only [fin]
    have sc : ((sourceSize wY 171342719 9 1 145000000 -
        sourceSize wY (171342719 - f.WF) 7 1 (145000000 - H) : ℤ) : ℚ) =
        (varsKerDExact wY 171342719 9 : ℚ) * (145000000 + 1) - gMoment wY 171342719 9 -
        ((varsKerDExact wY (171342719 - f.WF) 7 : ℚ) * ((145000000 : ℚ) - H + 1) -
          gMoment wY (171342719 - f.WF) 7) := by
      unfold sourceSize
      have ht' : H ≤ 145000000 := ht
      push_cast [Nat.cast_sub ht']
      ring
    apply (Int.cast_lt (R := ℚ)).mp
    rw [sc]
    push_cast at localQ ⊢
    dsimp only [V] at strict; push_cast at strict
    nlinarith only [strict, slack, lossOK, localQ, gc, cof, cm]
  have cg : 171342719 / (wY - 1) ≤ 145000000 - mixed 1 f.F + 1 := by
    have hcap : 291 + 171342719 / (wY - 1) ≤ 145000000 := by decide
    omega
  have cl : 9 + 2 * (50 + (6 - 1) * 2) ≤ 145000000 - mixed 1 f.F + 1 := by omega
  exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 171342719 145000000 2684352 (by decide) (by decide)
    wf (by decide) seed ht cg cl budget (by decide)

theorem labels_of_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 291)
    (fits : Finset I) (lo : (249 : ℚ) / 100 ≤ (f.WF : ℚ) / wY) (hi : (f.WF : ℚ) / wY ≤ 64 / 25)
    (geom : T2Profile f.k fits ((f.WF : ℚ) / wY))
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY) (many : ∀ z ∈ S, A ≤ (Az z).card)
    (matchP : ∀ z ∈ S, ∀ i ∈ Az z, (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z * u₁ i)
    (onF : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (nonzero : ∀ z ∈ S, triEval (f.F.coeff 1) z (P z) ≠ 0) (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z)) :
    (S.card : ℚ) ≤ 1000000000000000000 := by
  obtain ⟨R, ne, rb, cap, zero⟩ := from_t2_recovery f seed fits lo hi geom
  apply le_trans _ t2Priced.1
  exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
    (fun z hz => zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
    many (fun z hz i hi => by simpa only [pow_one] using matchP z hz i hi) bad

end MiddleTilt

namespace UpperMidTilt
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[64/25, 131/50]` (`m = 50, s = 9, d = 2, knee = 6`) -/

def t2RankFee (k : ℕ) : ℕ :=
  rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7

theorem t2RankFee_eq (k : ℕ) :
    t2RankFee k = rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7 := by
  simp only [t2RankFee, rankKerDFast_eq]

private theorem t2_fee_constant (k : ℕ) (h : 50 ≤ k) : t2RankFee k = rankKerD 48 9 := by
  rw [t2RankFee_eq]
  unfold mult
  rw [if_neg (by omega), Nat.min_eq_right (by omega), Nat.sub_self, zero_mul, add_zero,
    Nat.sub_eq_zero_of_le (by omega : 50 - 2 ≤ k)]
  have h0 : rankKerD 0 7 = 0 := by decide
  rw [h0, Nat.sub_zero]

def t2Rhs (k : ℕ) (hit : Bool) : ℕ :=
  2 * fit hit (2 * k - 1) + 864588235 * (2 * k - 1 - 1)

def t2Point (k : ℕ) (hit : Bool) : Prop :=
  10000000000 * t2RankFee k + 2500 * fit hit 2 ≤ 67640000025000 + 2500 * t2Rhs k hit

instance (k : ℕ) (hit : Bool) : Decidable (t2Point k hit) :=
  inferInstanceAs (Decidable (_ ≤ _))

def checkT2Points : Bool :=
  (List.range 51).all fun k => decide (t2Point k false) && decide (t2Point k true)

private theorem t2Points_ok : checkT2Points = true := by decide +kernel

private theorem t2_point_sound (k : ℕ) (hit : Bool) : t2Point k hit := by
  have bounded (a : ℕ) (ha : a ≤ 50) : t2Point a hit := by
    have h := (List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
    have e := (Bool.and_eq_true _ _).mp h
    cases hit
    · exact of_decide_eq_true e.1
    · exact of_decide_eq_true e.2
  by_cases hk : k ≤ 50
  · exact bounded k hk
  · have a1 : 2 * 50 - 1 ≤ 2 * k - 1 := by omega
    have a2 : 2 * 50 - 1 - 1 ≤ 2 * k - 1 - 1 := by omega
    have fit_mono {a b : ℕ} (h : a ≤ b) : fit hit a ≤ fit hit b := by cases hit <;> simp [fit, h]
    have growth : t2Rhs 50 hit ≤ t2Rhs k hit := by
      unfold t2Rhs
      gcongr
      exact fit_mono a1
    have h := bounded 50 le_rfl
    unfold t2Point at h ⊢
    rw [t2_fee_constant k (by omega), ← t2_fee_constant 50 le_rfl]
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)

def t2RawLinear (c : ℚ) : ℚ :=
  -(2 : ℚ) * A + 2 * ((c - 1) * wY + 1) + 864588235 * ((c - 2) * wY + 1)

def t2Objective (c : ℚ) : ℚ :=
  (38400000000000 : ℚ) / 760217600000000000 + (67640000025000 : ℚ) / (2500 * 10000000000) +
    t2RawLinear c / ((N : ℚ) * 10000000000)

def t2Quotient (c : ℚ) : ℚ := B6402ProfileSecant.vquotLbQ 171216889 2 50 9 c

private theorem t2Endpoints_ok :
    t2Objective (64 / 25) < t2Quotient (64 / 25) ∧ t2Objective (131 / 50) < t2Quotient (131 / 50) := by
  decide +kernel

private theorem t2_spatial {E : Type*} [Fintype E] [DecidableEq E] (n : Fintype.card E = N)
    (k : E → ℕ) (S : Finset E) (c : ℚ) (lo : (64 : ℚ) / 25 ≤ c) (hi : c ≤ 131 / 50)
    (h : T2Profile k S c) :
    (38400000000000 : ℚ) / 760217600000000000 + (∑ i, (t2RankFee (k i) : ℚ)) / ((N : ℚ) * 2500) < t2Quotient c := by
  classical
  let u (i : E) := t2Rhs (k i) (decide (i ∈ S))
  have pt := Finset.sum_le_sum (s := Finset.univ) (fun (i : E) _ => t2_point_sound (k i) (decide (i ∈ S)))
  change (∑ i, (10000000000 * t2RankFee (k i) + 2500 * fit (decide (i ∈ S)) 2)) ≤
    (∑ i, (67640000025000 + 2500 * u i)) at pt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fit_eq, Finset.sum_const, Finset.card_univ, n,
    nsmul_eq_mul, Nat.cast_id] at pt
  have pq : (10000000000 : ℚ) * (∑ i, (t2RankFee (k i) : ℚ)) + 2500 * (S.card : ℚ) * 2 ≤
      (N : ℚ) * 67640000025000 + 2500 * (∑ i, (u i : ℚ)) := by
    exact_mod_cast (show 10000000000 * (∑ i, t2RankFee (k i)) + 2500 * S.card * 2 ≤
      N * 67640000025000 + 2500 * (∑ i, u i) by simpa only [mul_assoc] using pt)
  have expr : (∑ i, u i) =
      2 * (∑ i ∈ S, (2 * k i - 1)) + 864588235 * (∑ i, (2 * k i - 1 - 1)) := by
    dsimp only [u, t2Rhs]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fit_eq]
  have eq := congrArg (fun m : ℕ => (m : ℚ)) expr
  push_cast at eq
  have lin : (∑ i, (u i : ℚ)) - (S.card : ℚ) * 2 ≤ t2RawLinear c := by
    rw [eq]; unfold t2RawLinear
    have count : (A : ℚ) ≤ S.card := by exact_mod_cast h.many
    have h0 := mul_le_mul_of_nonneg_right count (by positivity : (0 : ℚ) ≤ 2)
    have h1 := mul_le_mul_of_nonneg_left h.f1Fit (by positivity : (0 : ℚ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_left h.lc1Lead (by positivity : (0 : ℚ) ≤ 864588235)
    linarith only [h0, h1, h2]
  have un : (∑ i, (t2RankFee (k i) : ℚ)) / ((N : ℚ) * 2500) ≤
      (67640000025000 : ℚ) / (2500 * 10000000000) + t2RawLinear c / ((N : ℚ) * 10000000000) := by
    have raw : (10000000000 : ℚ) * (∑ i, (t2RankFee (k i) : ℚ)) ≤
        (N : ℚ) * 67640000025000 + 2500 * t2RawLinear c := by linarith only [pq, lin]
    have nn : (0 : ℚ) < N := by decide
    apply (div_le_iff₀ (by positivity)).mpr
    have clean := (le_div_iff₀ (by positivity : (0 : ℚ) < 10000000000)).mpr (by linarith only [raw] :
      (∑ i, (t2RankFee (k i) : ℚ)) * 10000000000 ≤ (N : ℚ) * 67640000025000 + 2500 * t2RawLinear c)
    exact clean.trans (by field_simp [nn.ne']; ring_nf; exact le_rfl)
  let t := (c - 64 / 25) / (131 / 50 - 64 / 25)
  have den : (0 : ℚ) < 131 / 50 - 64 / 25 := by norm_num
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) den.le
  have t1 : t ≤ 1 := (div_le_one den).mpr (sub_le_sub_right hi _)
  have cl : c = (1 - t) * (64 / 25) + t * (131 / 50) := by dsimp [t]; field_simp [den.ne']; ring
  have aff : t2Objective c = (1 - t) * t2Objective (64 / 25) + t * t2Objective (131 / 50) := by
    rw [cl]; unfold t2Objective t2RawLinear; ring
  have sec : (1 - t) * t2Quotient (64 / 25) + t * t2Quotient (131 / 50) ≤ t2Quotient c :=
    B6402ProfileSecant.vquotLbQ_ge_secant 171216889 2 50 9 (by decide) lo hi (by norm_num)
  have objLt : t2Objective c < t2Quotient c := by
    rw [aff]
    exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
  unfold t2Objective at objLt
  linarith only [objLt, un]

private def t2Loss : ℕ :=
  varsKerDExact wY 171216889 9 * (171216889 / (wY - 1)) + N * rankKerD 60 9 * (291 + 9 + 2 * 60)

private theorem t2Loss_ok :
    (t2Loss : ℚ) ≤ ((38400000000000 : ℚ) / 760217600000000000) * N * 2500 * 145000000 := by
  decide +kernel

private theorem t2_fee (k T H : ℕ) (ht : H ≤ T) (hh : H ≤ 291) :
    localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
      (t2RankFee k : ℤ) * (T + 1) + (rankKerD 60 9 : ℤ) * ((291 + 9 + 2 * 60 : ℕ) : ℤ) := by
  let μ := mult 50 2 6 k
  let a := rankKerD (μ - k) 7
  have μmax : μ ≤ 60 := mult_le 50 2 6 k (by decide)
  have hA : a ≤ rankKerD 60 9 :=
    ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
      (rankKerD_mono_left _ μmax)
  have L := local_cost (μ - k) 7
  have LL : localMoment (μ - k) 7 + a * H ≤ rankKerD 60 9 * (291 + 9 + 2 * 60) := by
    have h₁ : 7 + 2 * (μ - k) + H ≤ 291 + 9 + 2 * 60 := by omega
    have h₂ := Nat.mul_le_mul hA h₁
    rw [Nat.mul_add] at h₂
    exact (Nat.add_le_add_right L _).trans h₂
  have rf : (t2RankFee k : ℤ) = (rankKerD μ 9 : ℤ) - a := by
    rw [t2RankFee_eq]
    exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
  have LC : (localMoment (μ - k) 7 : ℤ) + a * H ≤ (rankKerD 60 9 : ℤ) * ((291 + 9 + 2 * 60 : ℕ) : ℤ) := by
    exact_mod_cast LL
  have nn : (0 : ℤ) ≤ localMoment μ 9 := Int.natCast_nonneg _
  change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H) ≤ _
  unfold localSize
  rw [rf, Nat.cast_sub ht]
  dsimp only [a] at LC ⊢
  simp only [Nat.cast_one, one_mul]
  nlinarith only [LC, nn]

def t2Degree : ℕ := (2 * 171216889 + 9 * (2747267 - 2 * (wY - 1))) / wY
def t2Height : ℕ := 2 * 145000000 + 9 * 291

theorem t2Priced :
    max (t2Height : ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height) ≤ 1000000000000000000 ∧
    t2Degree ≤ 99950 ∧ t2Height < 2 ^ 192 := by
  decide +kernel

theorem from_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 291)
    (S : Finset I) (lo : (64 : ℚ) / 25 ≤ (f.WF : ℚ) / wY) (hi : (f.WF : ℚ) / wY ≤ 131 / 50)
    (geom : T2Profile f.k S ((f.WF : ℚ) / wY)) :
    ∃ R : BiPoly (Polynomial K), R ≠ 0 ∧ R.natDegree ≤ t2Degree ∧
      (∀ j a, ((R.coeff j).coeff a).natDegree ≤ t2Height) ∧
      ∀ (z : K) (P : K[X]) (U : Finset I), P.natDegree ≤ wY → A ≤ U.card →
        (∀ i ∈ U, P.eval (BinaryIRSProfile.domain i) = u₀ i + z * u₁ i) →
        evalContact (evalZContact f.F z) P = 0 → triEval (f.F.coeff 1) z P ≠ 0 →
        triEval R z P = 0 := by
  have pos : (0 : ℚ) < wY := by decide
  have wfQ : (f.WF : ℚ) ≤ 2747267 := by
    have h := mul_le_mul_of_nonneg_right hi pos.le
    rw [div_mul_cancel₀ _ pos.ne'] at h
    exact h.trans (by norm_num [wY])
  have wf : f.WF ≤ 2747267 := by exact_mod_cast wfQ
  have ww : f.WF ≤ 171216889 := wf.trans (by decide)
  have n : Fintype.card I = N := by rw [BinaryIRSProfile.card_index]; rfl
  have span := t2_spatial n f.k S ((f.WF : ℚ) / wY) lo hi geom
  have hQ := B6402ProfileSecant.vquotLbQ_le_exact 171216889 2 50 9 f.WF (by decide) ww
    (show (f.WF : ℚ) / wY * wY ≤ f.WF by rw [div_mul_cancel₀ _ pos.ne'])
  have hs : (38400000000000 : ℚ) / 760217600000000000 + (∑ i, (t2RankFee (f.k i) : ℚ)) / ((N : ℚ) * 2500) <
      ((varsKerDExact wY 171216889 9 : ℚ) - varsKerDExact wY (171216889 - f.WF) 7) / ((N : ℚ) * 2500) := by
    change _ ≤ ((varsKerDExact wY 171216889 9 : ℚ) - varsKerDExact wY (171216889 - f.WF) 7) / ((N : ℚ) * 50 * 50) at hQ
    rw [show (N : ℚ) * 50 * 50 = (N : ℚ) * 2500 by ring] at hQ
    exact span.trans_le hQ
  have ht : mixed 1 f.F ≤ 145000000 := seed.trans (by decide)
  have budget :
      (∑ i, (localSize (mult 50 2 6 (f.k i)) 9 1 145000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (145000000 - mixed 1 f.F))) <
      sourceSize wY 171216889 9 1 145000000 - sourceSize wY (171216889 - f.WF) 7 1 (145000000 - mixed 1 f.F) := by
    let H := mixed 1 f.F
    let V : ℤ := (varsKerDExact wY 171216889 9 : ℤ) - varsKerDExact wY (171216889 - f.WF) 7
    have lc : (∑ i, (localSize (mult 50 2 6 (f.k i)) 9 1 145000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (145000000 - H))) ≤
        (∑ i, (t2RankFee (f.k i) : ℤ)) * (145000000 + 1) + (N : ℤ) * (rankKerD 60 9 : ℤ) * ((291 + 9 + 2 * 60 : ℕ) : ℤ) := by
      have each := Finset.sum_le_sum (s := Finset.univ) (fun i _ => t2_fee (f.k i) 145000000 H ht seed)
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, n, nsmul_eq_mul] at each
      exact each
    have localQ : (∑ i, ((localSize (mult 50 2 6 (f.k i)) 9 1 145000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (145000000 - H) : ℤ) : ℚ)) ≤
        (∑ i, (t2RankFee (f.k i) : ℚ)) * (145000000 + 1) +
        (N : ℚ) * (rankKerD 60 9 : ℚ) * ((291 + 9 + 2 * 60 : ℕ) : ℚ) := by
      have hq := (Int.cast_le (R := ℚ)).mpr lc
      push_cast at hq ⊢; nlinarith only [hq]
    have gc : (gMoment wY 171216889 9 : ℚ) ≤ (varsKerDExact wY 171216889 9 : ℚ) * (171216889 / (wY - 1) : ℕ) := by
      exact_mod_cast global_cost 171216889 9
    have cof : (varsKerDExact wY (171216889 - f.WF) 7 : ℚ) * ((145000000 : ℚ) - H + 1) ≤
        (varsKerDExact wY (171216889 - f.WF) 7 : ℚ) * (145000000 + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hH : (0 : ℚ) ≤ H := by positivity
      linarith
    have cm : (0 : ℚ) ≤ (gMoment wY (171216889 - f.WF) 7 : ℚ) := by positivity
    have slack : (t2Loss : ℚ) < ((38400000000000 : ℚ) / 760217600000000000) * N * 2500 * (145000000 + 1) := by
      have hpos : (0 : ℚ) < ((38400000000000 : ℚ) / 760217600000000000) * N * 2500 := by norm_num [N]
      linarith only [t2Loss_ok, hpos]
    have lossOK : (varsKerDExact wY 171216889 9 : ℚ) * (171216889 / (wY - 1) : ℕ) +
        (N : ℚ) * (rankKerD 60 9 : ℚ) * ((291 + 9 + 2 * 60 : ℕ) : ℚ) = (t2Loss : ℚ) := by
      unfold t2Loss; push_cast; rfl
    have strict : ((38400000000000 : ℚ) / 760217600000000000) * N * 2500 * (145000000 + 1) +
        (∑ i, (t2RankFee (f.k i) : ℚ)) * (145000000 + 1) < (V : ℚ) * (145000000 + 1) := by
      have nm : (0 : ℚ) < (N : ℚ) * 2500 := by norm_num [N]
      have step := mul_lt_mul_of_pos_left hs nm
      rw [mul_add, mul_div_cancel₀ _ nm.ne', mul_div_cancel₀ _ nm.ne'] at step
      have tp : (0 : ℚ) < 145000000 + 1 := by positivity
      have fin := mul_lt_mul_of_pos_right step tp
      dsimp only [V]; push_cast at fin ⊢; nlinarith only [fin]
    have sc : ((sourceSize wY 171216889 9 1 145000000 -
        sourceSize wY (171216889 - f.WF) 7 1 (145000000 - H) : ℤ) : ℚ) =
        (varsKerDExact wY 171216889 9 : ℚ) * (145000000 + 1) - gMoment wY 171216889 9 -
        ((varsKerDExact wY (171216889 - f.WF) 7 : ℚ) * ((145000000 : ℚ) - H + 1) -
          gMoment wY (171216889 - f.WF) 7) := by
      unfold sourceSize
      have ht' : H ≤ 145000000 := ht
      push_cast [Nat.cast_sub ht']
      ring
    apply (Int.cast_lt (R := ℚ)).mp
    rw [sc]
    push_cast at localQ ⊢
    dsimp only [V] at strict; push_cast at strict
    nlinarith only [strict, slack, lossOK, localQ, gc, cof, cm]
  have cg : 171216889 / (wY - 1) ≤ 145000000 - mixed 1 f.F + 1 := by
    have hcap : 291 + 171216889 / (wY - 1) ≤ 145000000 := by decide
    omega
  have cl : 9 + 2 * (50 + (6 - 1) * 2) ≤ 145000000 - mixed 1 f.F + 1 := by omega
  exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 171216889 145000000 2747267 (by decide) (by decide)
    wf (by decide) seed ht cg cl budget (by decide)

theorem labels_of_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 291)
    (fits : Finset I) (lo : (64 : ℚ) / 25 ≤ (f.WF : ℚ) / wY) (hi : (f.WF : ℚ) / wY ≤ 131 / 50)
    (geom : T2Profile f.k fits ((f.WF : ℚ) / wY))
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY) (many : ∀ z ∈ S, A ≤ (Az z).card)
    (matchP : ∀ z ∈ S, ∀ i ∈ Az z, (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z * u₁ i)
    (onF : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (nonzero : ∀ z ∈ S, triEval (f.F.coeff 1) z (P z) ≠ 0) (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z)) :
    (S.card : ℚ) ≤ 1000000000000000000 := by
  obtain ⟨R, ne, rb, cap, zero⟩ := from_t2_recovery f seed fits lo hi geom
  apply le_trans _ t2Priced.1
  exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
    (fun z hz => zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
    many (fun z hz i hi => by simpa only [pow_one] using matchP z hz i hi) bad

end UpperMidTilt

namespace UpperTilt
/-! ### Tilted Table 2 recovery for `(d1, d2) = (1, 0)` on `[131/50, 27/10]` (`m = 50, s = 9, d = 2, knee = 6`) -/

def t2RankFee (k : ℕ) : ℕ :=
  rankKerDFast (mult 50 2 6 k) 9 - rankKerDFast (mult 50 2 6 k - k) 7

theorem t2RankFee_eq (k : ℕ) :
    t2RankFee k = rankKerD (mult 50 2 6 k) 9 - rankKerD (mult 50 2 6 k - k) 7 := by
  simp only [t2RankFee, rankKerDFast_eq]

private theorem t2_fee_constant (k : ℕ) (h : 50 ≤ k) : t2RankFee k = rankKerD 48 9 := by
  rw [t2RankFee_eq]
  unfold mult
  rw [if_neg (by omega), Nat.min_eq_right (by omega), Nat.sub_self, zero_mul, add_zero,
    Nat.sub_eq_zero_of_le (by omega : 50 - 2 ≤ k)]
  have h0 : rankKerD 0 7 = 0 := by decide
  rw [h0, Nat.sub_zero]

def t2Rhs (k : ℕ) (hit : Bool) : ℕ :=
  2 * fit hit (2 * k - 1) + 864588235 * (2 * k - 1 - 1)

def t2Point (k : ℕ) (hit : Bool) : Prop :=
  10000000000 * t2RankFee k + 2500 * fit hit 2 ≤ 67640000025000 + 2500 * t2Rhs k hit

instance (k : ℕ) (hit : Bool) : Decidable (t2Point k hit) :=
  inferInstanceAs (Decidable (_ ≤ _))

def checkT2Points : Bool :=
  (List.range 51).all fun k => decide (t2Point k false) && decide (t2Point k true)

private theorem t2Points_ok : checkT2Points = true := by decide +kernel

private theorem t2_point_sound (k : ℕ) (hit : Bool) : t2Point k hit := by
  have bounded (a : ℕ) (ha : a ≤ 50) : t2Point a hit := by
    have h := (List.all_eq_true.mp t2Points_ok) a (List.mem_range.mpr (by omega))
    have e := (Bool.and_eq_true _ _).mp h
    cases hit
    · exact of_decide_eq_true e.1
    · exact of_decide_eq_true e.2
  by_cases hk : k ≤ 50
  · exact bounded k hk
  · have a1 : 2 * 50 - 1 ≤ 2 * k - 1 := by omega
    have a2 : 2 * 50 - 1 - 1 ≤ 2 * k - 1 - 1 := by omega
    have fit_mono {a b : ℕ} (h : a ≤ b) : fit hit a ≤ fit hit b := by cases hit <;> simp [fit, h]
    have growth : t2Rhs 50 hit ≤ t2Rhs k hit := by
      unfold t2Rhs
      gcongr
      exact fit_mono a1
    have h := bounded 50 le_rfl
    unfold t2Point at h ⊢
    rw [t2_fee_constant k (by omega), ← t2_fee_constant 50 le_rfl]
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)

def t2RawLinear (c : ℚ) : ℚ :=
  -(2 : ℚ) * A + 2 * ((c - 1) * wY + 1) + 864588235 * ((c - 2) * wY + 1)

def t2Objective (c : ℚ) : ℚ :=
  (38332137883397 : ℚ) / 760217600000000000 + (67640000025000 : ℚ) / (2500 * 10000000000) +
    t2RawLinear c / ((N : ℚ) * 10000000000)

def t2Quotient (c : ℚ) : ℚ := B6402ProfileSecant.vquotLbQ 171049117 2 50 9 c

private theorem t2Endpoints_ok :
    t2Objective (131 / 50) < t2Quotient (131 / 50) ∧ t2Objective (27 / 10) < t2Quotient (27 / 10) := by
  decide +kernel

private theorem t2_spatial {E : Type*} [Fintype E] [DecidableEq E] (n : Fintype.card E = N)
    (k : E → ℕ) (S : Finset E) (c : ℚ) (lo : (131 : ℚ) / 50 ≤ c) (hi : c ≤ 27 / 10)
    (h : T2Profile k S c) :
    (38332137883397 : ℚ) / 760217600000000000 + (∑ i, (t2RankFee (k i) : ℚ)) / ((N : ℚ) * 2500) < t2Quotient c := by
  classical
  let u (i : E) := t2Rhs (k i) (decide (i ∈ S))
  have pt := Finset.sum_le_sum (s := Finset.univ) (fun (i : E) _ => t2_point_sound (k i) (decide (i ∈ S)))
  change (∑ i, (10000000000 * t2RankFee (k i) + 2500 * fit (decide (i ∈ S)) 2)) ≤
    (∑ i, (67640000025000 + 2500 * u i)) at pt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fit_eq, Finset.sum_const, Finset.card_univ, n,
    nsmul_eq_mul, Nat.cast_id] at pt
  have pq : (10000000000 : ℚ) * (∑ i, (t2RankFee (k i) : ℚ)) + 2500 * (S.card : ℚ) * 2 ≤
      (N : ℚ) * 67640000025000 + 2500 * (∑ i, (u i : ℚ)) := by
    exact_mod_cast (show 10000000000 * (∑ i, t2RankFee (k i)) + 2500 * S.card * 2 ≤
      N * 67640000025000 + 2500 * (∑ i, u i) by simpa only [mul_assoc] using pt)
  have expr : (∑ i, u i) =
      2 * (∑ i ∈ S, (2 * k i - 1)) + 864588235 * (∑ i, (2 * k i - 1 - 1)) := by
    dsimp only [u, t2Rhs]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fit_eq]
  have eq := congrArg (fun m : ℕ => (m : ℚ)) expr
  push_cast at eq
  have lin : (∑ i, (u i : ℚ)) - (S.card : ℚ) * 2 ≤ t2RawLinear c := by
    rw [eq]; unfold t2RawLinear
    have count : (A : ℚ) ≤ S.card := by exact_mod_cast h.many
    have h0 := mul_le_mul_of_nonneg_right count (by positivity : (0 : ℚ) ≤ 2)
    have h1 := mul_le_mul_of_nonneg_left h.f1Fit (by positivity : (0 : ℚ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_left h.lc1Lead (by positivity : (0 : ℚ) ≤ 864588235)
    linarith only [h0, h1, h2]
  have un : (∑ i, (t2RankFee (k i) : ℚ)) / ((N : ℚ) * 2500) ≤
      (67640000025000 : ℚ) / (2500 * 10000000000) + t2RawLinear c / ((N : ℚ) * 10000000000) := by
    have raw : (10000000000 : ℚ) * (∑ i, (t2RankFee (k i) : ℚ)) ≤
        (N : ℚ) * 67640000025000 + 2500 * t2RawLinear c := by linarith only [pq, lin]
    have nn : (0 : ℚ) < N := by decide
    apply (div_le_iff₀ (by positivity)).mpr
    have clean := (le_div_iff₀ (by positivity : (0 : ℚ) < 10000000000)).mpr (by linarith only [raw] :
      (∑ i, (t2RankFee (k i) : ℚ)) * 10000000000 ≤ (N : ℚ) * 67640000025000 + 2500 * t2RawLinear c)
    exact clean.trans (by field_simp [nn.ne']; ring_nf; exact le_rfl)
  let t := (c - 131 / 50) / (27 / 10 - 131 / 50)
  have den : (0 : ℚ) < 27 / 10 - 131 / 50 := by norm_num
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) den.le
  have t1 : t ≤ 1 := (div_le_one den).mpr (sub_le_sub_right hi _)
  have cl : c = (1 - t) * (131 / 50) + t * (27 / 10) := by dsimp [t]; field_simp [den.ne']; ring
  have aff : t2Objective c = (1 - t) * t2Objective (131 / 50) + t * t2Objective (27 / 10) := by
    rw [cl]; unfold t2Objective t2RawLinear; ring
  have sec : (1 - t) * t2Quotient (131 / 50) + t * t2Quotient (27 / 10) ≤ t2Quotient c :=
    B6402ProfileSecant.vquotLbQ_ge_secant 171049117 2 50 9 (by decide) lo hi (by norm_num)
  have objLt : t2Objective c < t2Quotient c := by
    rw [aff]
    exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
  unfold t2Objective at objLt
  linarith only [objLt, un]

private def t2Loss : ℕ :=
  varsKerDExact wY 171049117 9 * (171049117 / (wY - 1)) + N * rankKerD 60 9 * (291 + 9 + 2 * 60)

private theorem t2Loss_ok :
    (t2Loss : ℚ) ≤ ((38332137883397 : ℚ) / 760217600000000000) * N * 2500 * 145000000 := by
  decide +kernel

private theorem t2_fee (k T H : ℕ) (ht : H ≤ T) (hh : H ≤ 291) :
    localSize (mult 50 2 6 k) 9 1 T - localSize (mult 50 2 6 k - k) 7 1 (T - H) ≤
      (t2RankFee k : ℤ) * (T + 1) + (rankKerD 60 9 : ℤ) * ((291 + 9 + 2 * 60 : ℕ) : ℤ) := by
  let μ := mult 50 2 6 k
  let a := rankKerD (μ - k) 7
  have μmax : μ ≤ 60 := mult_le 50 2 6 k (by decide)
  have hA : a ≤ rankKerD 60 9 :=
    ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
      (rankKerD_mono_left _ μmax)
  have L := local_cost (μ - k) 7
  have LL : localMoment (μ - k) 7 + a * H ≤ rankKerD 60 9 * (291 + 9 + 2 * 60) := by
    have h₁ : 7 + 2 * (μ - k) + H ≤ 291 + 9 + 2 * 60 := by omega
    have h₂ := Nat.mul_le_mul hA h₁
    rw [Nat.mul_add] at h₂
    exact (Nat.add_le_add_right L _).trans h₂
  have rf : (t2RankFee k : ℤ) = (rankKerD μ 9 : ℤ) - a := by
    rw [t2RankFee_eq]
    exact Nat.cast_sub ((rankKerD_mono_left 7 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
  have LC : (localMoment (μ - k) 7 : ℤ) + a * H ≤ (rankKerD 60 9 : ℤ) * ((291 + 9 + 2 * 60 : ℕ) : ℤ) := by
    exact_mod_cast LL
  have nn : (0 : ℤ) ≤ localMoment μ 9 := Int.natCast_nonneg _
  change localSize μ 9 1 T - localSize (μ - k) 7 1 (T - H) ≤ _
  unfold localSize
  rw [rf, Nat.cast_sub ht]
  dsimp only [a] at LC ⊢
  simp only [Nat.cast_one, one_mul]
  nlinarith only [LC, nn]

def t2Degree : ℕ := (2 * 171049117 + 9 * (2831153 - 2 * (wY - 1))) / wY
def t2Height : ℕ := 2 * 145000000 + 9 * 291

theorem t2Priced :
    max (t2Height : ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height) ≤ 1000000000000000000 ∧
    t2Degree ≤ 99950 ∧ t2Height < 2 ^ 192 := by
  decide +kernel

theorem from_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 291)
    (S : Finset I) (lo : (131 : ℚ) / 50 ≤ (f.WF : ℚ) / wY) (hi : (f.WF : ℚ) / wY ≤ 27 / 10)
    (geom : T2Profile f.k S ((f.WF : ℚ) / wY)) :
    ∃ R : BiPoly (Polynomial K), R ≠ 0 ∧ R.natDegree ≤ t2Degree ∧
      (∀ j a, ((R.coeff j).coeff a).natDegree ≤ t2Height) ∧
      ∀ (z : K) (P : K[X]) (U : Finset I), P.natDegree ≤ wY → A ≤ U.card →
        (∀ i ∈ U, P.eval (BinaryIRSProfile.domain i) = u₀ i + z * u₁ i) →
        evalContact (evalZContact f.F z) P = 0 → triEval (f.F.coeff 1) z P ≠ 0 →
        triEval R z P = 0 := by
  have pos : (0 : ℚ) < wY := by decide
  have wfQ : (f.WF : ℚ) ≤ 2831153 := by
    have h := mul_le_mul_of_nonneg_right hi pos.le
    rw [div_mul_cancel₀ _ pos.ne'] at h
    exact h.trans (by norm_num [wY])
  have wf : f.WF ≤ 2831153 := by exact_mod_cast wfQ
  have ww : f.WF ≤ 171049117 := wf.trans (by decide)
  have n : Fintype.card I = N := by rw [BinaryIRSProfile.card_index]; rfl
  have span := t2_spatial n f.k S ((f.WF : ℚ) / wY) lo hi geom
  have hQ := B6402ProfileSecant.vquotLbQ_le_exact 171049117 2 50 9 f.WF (by decide) ww
    (show (f.WF : ℚ) / wY * wY ≤ f.WF by rw [div_mul_cancel₀ _ pos.ne'])
  have hs : (38332137883397 : ℚ) / 760217600000000000 + (∑ i, (t2RankFee (f.k i) : ℚ)) / ((N : ℚ) * 2500) <
      ((varsKerDExact wY 171049117 9 : ℚ) - varsKerDExact wY (171049117 - f.WF) 7) / ((N : ℚ) * 2500) := by
    change _ ≤ ((varsKerDExact wY 171049117 9 : ℚ) - varsKerDExact wY (171049117 - f.WF) 7) / ((N : ℚ) * 50 * 50) at hQ
    rw [show (N : ℚ) * 50 * 50 = (N : ℚ) * 2500 by ring] at hQ
    exact span.trans_le hQ
  have ht : mixed 1 f.F ≤ 145000000 := seed.trans (by decide)
  have budget :
      (∑ i, (localSize (mult 50 2 6 (f.k i)) 9 1 145000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (145000000 - mixed 1 f.F))) <
      sourceSize wY 171049117 9 1 145000000 - sourceSize wY (171049117 - f.WF) 7 1 (145000000 - mixed 1 f.F) := by
    let H := mixed 1 f.F
    let V : ℤ := (varsKerDExact wY 171049117 9 : ℤ) - varsKerDExact wY (171049117 - f.WF) 7
    have lc : (∑ i, (localSize (mult 50 2 6 (f.k i)) 9 1 145000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (145000000 - H))) ≤
        (∑ i, (t2RankFee (f.k i) : ℤ)) * (145000000 + 1) + (N : ℤ) * (rankKerD 60 9 : ℤ) * ((291 + 9 + 2 * 60 : ℕ) : ℤ) := by
      have each := Finset.sum_le_sum (s := Finset.univ) (fun i _ => t2_fee (f.k i) 145000000 H ht seed)
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, n, nsmul_eq_mul] at each
      exact each
    have localQ : (∑ i, ((localSize (mult 50 2 6 (f.k i)) 9 1 145000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 7 1 (145000000 - H) : ℤ) : ℚ)) ≤
        (∑ i, (t2RankFee (f.k i) : ℚ)) * (145000000 + 1) +
        (N : ℚ) * (rankKerD 60 9 : ℚ) * ((291 + 9 + 2 * 60 : ℕ) : ℚ) := by
      have hq := (Int.cast_le (R := ℚ)).mpr lc
      push_cast at hq ⊢; nlinarith only [hq]
    have gc : (gMoment wY 171049117 9 : ℚ) ≤ (varsKerDExact wY 171049117 9 : ℚ) * (171049117 / (wY - 1) : ℕ) := by
      exact_mod_cast global_cost 171049117 9
    have cof : (varsKerDExact wY (171049117 - f.WF) 7 : ℚ) * ((145000000 : ℚ) - H + 1) ≤
        (varsKerDExact wY (171049117 - f.WF) 7 : ℚ) * (145000000 + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hH : (0 : ℚ) ≤ H := by positivity
      linarith
    have cm : (0 : ℚ) ≤ (gMoment wY (171049117 - f.WF) 7 : ℚ) := by positivity
    have slack : (t2Loss : ℚ) < ((38332137883397 : ℚ) / 760217600000000000) * N * 2500 * (145000000 + 1) := by
      have hpos : (0 : ℚ) < ((38332137883397 : ℚ) / 760217600000000000) * N * 2500 := by norm_num [N]
      linarith only [t2Loss_ok, hpos]
    have lossOK : (varsKerDExact wY 171049117 9 : ℚ) * (171049117 / (wY - 1) : ℕ) +
        (N : ℚ) * (rankKerD 60 9 : ℚ) * ((291 + 9 + 2 * 60 : ℕ) : ℚ) = (t2Loss : ℚ) := by
      unfold t2Loss; push_cast; rfl
    have strict : ((38332137883397 : ℚ) / 760217600000000000) * N * 2500 * (145000000 + 1) +
        (∑ i, (t2RankFee (f.k i) : ℚ)) * (145000000 + 1) < (V : ℚ) * (145000000 + 1) := by
      have nm : (0 : ℚ) < (N : ℚ) * 2500 := by norm_num [N]
      have step := mul_lt_mul_of_pos_left hs nm
      rw [mul_add, mul_div_cancel₀ _ nm.ne', mul_div_cancel₀ _ nm.ne'] at step
      have tp : (0 : ℚ) < 145000000 + 1 := by positivity
      have fin := mul_lt_mul_of_pos_right step tp
      dsimp only [V]; push_cast at fin ⊢; nlinarith only [fin]
    have sc : ((sourceSize wY 171049117 9 1 145000000 -
        sourceSize wY (171049117 - f.WF) 7 1 (145000000 - H) : ℤ) : ℚ) =
        (varsKerDExact wY 171049117 9 : ℚ) * (145000000 + 1) - gMoment wY 171049117 9 -
        ((varsKerDExact wY (171049117 - f.WF) 7 : ℚ) * ((145000000 : ℚ) - H + 1) -
          gMoment wY (171049117 - f.WF) 7) := by
      unfold sourceSize
      have ht' : H ≤ 145000000 := ht
      push_cast [Nat.cast_sub ht']
      ring
    apply (Int.cast_lt (R := ℚ)).mp
    rw [sc]
    push_cast at localQ ⊢
    dsimp only [V] at strict; push_cast at strict
    nlinarith only [strict, slack, lossOK, localQ, gc, cof, cm]
  have cg : 171049117 / (wY - 1) ≤ 145000000 - mixed 1 f.F + 1 := by
    have hcap : 291 + 171049117 / (wY - 1) ≤ 145000000 := by decide
    omega
  have cl : 9 + 2 * (50 + (6 - 1) * 2) ≤ 145000000 - mixed 1 f.F + 1 := by omega
  exact B6410WeightedQuadratic.resultant_bound f 50 9 2 6 171049117 145000000 2831153 (by decide) (by decide)
    wf (by decide) seed ht cg cl budget (by decide)

theorem labels_of_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 291)
    (fits : Finset I) (lo : (131 : ℚ) / 50 ≤ (f.WF : ℚ) / wY) (hi : (f.WF : ℚ) / wY ≤ 27 / 10)
    (geom : T2Profile f.k fits ((f.WF : ℚ) / wY))
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY) (many : ∀ z ∈ S, A ≤ (Az z).card)
    (matchP : ∀ z ∈ S, ∀ i ∈ Az z, (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z * u₁ i)
    (onF : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (nonzero : ∀ z ∈ S, triEval (f.F.coeff 1) z (P z) ≠ 0) (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z)) :
    (S.card : ℚ) ≤ 1000000000000000000 := by
  obtain ⟨R, ne, rb, cap, zero⟩ := from_t2_recovery f seed fits lo hi geom
  apply le_trans _ t2Priced.1
  exact B6410ArkLib.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
    (fun z hz => zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
    many (fun z hz i hi => by simpa only [pow_one] using matchP z hz i hi) bad

end UpperTilt

theorem labels_of_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 291)
    (fits : Finset I) (lo : (23 : ℚ) / 10 ≤ (f.WF : ℚ) / wY) (hi : (f.WF : ℚ) / wY ≤ 27 / 10)
    (geom : T2Profile f.k fits ((f.WF : ℚ) / wY))
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY) (many : ∀ z ∈ S, A ≤ (Az z).card)
    (matchP : ∀ z ∈ S, ∀ i ∈ Az z, (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z * u₁ i)
    (onF : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (nonzero : ∀ z ∈ S, triEval (f.F.coeff 1) z (P z) ≠ 0) (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z)) :
    (S.card : ℚ) ≤ 1000000000000000000 := by
  rcases le_total ((f.WF : ℚ) / wY) (249 / 100) with h | h
  · exact LowerTilt.labels_of_t2_recovery f seed fits lo h geom S P Az deg many matchP onF nonzero bad
  · rcases le_total ((f.WF : ℚ) / wY) (64 / 25) with h2 | h2
    · exact MiddleTilt.labels_of_t2_recovery f seed fits h h2 geom S P Az deg many matchP onF nonzero bad
    · rcases le_total ((f.WF : ℚ) / wY) (131 / 50) with h3 | h3
      · exact UpperMidTilt.labels_of_t2_recovery f seed fits h2 h3 geom S P Az deg many matchP onF nonzero bad
      · exact UpperTilt.labels_of_t2_recovery f seed fits h3 hi geom S P Az deg many matchP onF nonzero bad

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
