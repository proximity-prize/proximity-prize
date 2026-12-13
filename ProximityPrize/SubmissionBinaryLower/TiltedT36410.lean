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

/-- Allowed degree profiles for the tilted recovery rows. -/
def Shape (d2 dg d1 ds mode : ℕ) : Prop :=
  (0 < dg ∧ dg ≤ 10 ∧ 2 * (dg / 2) = dg) ∧
  (0 < ds ∧ ds ≤ 12) ∧ (mode = 0 ∨ mode = 1) ∧ dg ≤ d2 ∧ dg ≤ d1

def rfOrder (p : Plan) (k r : ℕ) : ℕ :=
  if p.ds + 3 ≤ k then 2 * p.dg * k + p.ds * r - p.ds * p.dg
  else t3Vrf0Ord p.mode p.dg p.ds k r

private theorem shape_bounds (p : Plan) (shape : Shape p.d2 p.dg p.d1 p.ds p.mode) :
    (0 < p.dg ∧ p.dg ≤ 10 ∧ 2 * (p.dg / 2) = p.dg) ∧
    (0 < p.ds ∧ p.ds ≤ 12) ∧ p.mode ≠ 3 ∧ p.dg ≤ p.d2 ∧ p.dg ≤ p.d1 := by
  obtain ⟨hg, hs, hm, h2, h1⟩ := shape
  exact ⟨hg, hs, by omega, h2, h1⟩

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
  varsKerDExact wY p.W 8*(p.W/(wY-1)) + N*rankKerD (40+(p.knee-1)*p.d) 8*(277+8+2*(40+(p.knee-1)*p.d))

def degree (p : Plan) : ℕ := (2*p.W+8*(p.WFhi-2*(wY-1)))/wY

def height (p : Plan) : ℕ := 2*p.T+8*277

structure Valid (p : Plan) : Prop where
  span : p.lo<p.hi
  dcap : p.d≤40
  knee : 2 ≤ p.knee ∧ p.knee ≤ 40
  shape : Shape p.d2 p.dg p.d1 p.ds p.mode
  scale : 0<p.scale
  positive : 0<p.delta
  upper : p.hi*wY≤p.WFhi
  space : p.WFhi≤p.W
  globalCap : p.W/(wY-1)+277≤p.T
  localCap : 8+2*(40+(p.knee-1)*p.d)+277≤p.T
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

private theorem fee (d knee k T H : ℕ) (hd : d≤40) (ht : H≤T) (hh : H≤277) :
    localSize (mult 40 d knee k) 8 1 T-localSize (mult 40 d knee k-k) 6 1 (T-H) ≤
      (rankFee d knee k:ℤ)*(T+1)+(rankKerD (40+(knee-1)*d) 8:ℤ)*((277+8+2*(40+(knee-1)*d):ℕ):ℤ) := by
  let μ := mult 40 d knee k
  let a := rankKerD (μ-k) 6
  have μmax : μ≤40+(knee-1)*d := mult_le 40 d knee k hd
  have A : a≤rankKerD (40+(knee-1)*d) 8 :=
    (rank_aux μ k).trans (rankKerD_mono_left _ μmax)
  have L := local_cost (μ-k) 6
  have LL : localMoment (μ-k) 6+a*H≤rankKerD (40+(knee-1)*d) 8*(277+8+2*(40+(knee-1)*d)) := by
    have h₁ : 6+2*(μ-k)+H≤277+8+2*(40+(knee-1)*d) := by omega
    have h₂ := Nat.mul_le_mul A h₁
    rw [Nat.mul_add] at h₂
    exact (Nat.add_le_add_right L _).trans h₂
  have e : (rankFee d knee k:ℤ)=(rankKerD μ 8:ℤ)-a := by
    rw [rankFee_eq]
    exact Nat.cast_sub (rank_aux μ k)
  have LC : (localMoment (μ-k) 6:ℤ)+a*H≤
      (rankKerD (40+(knee-1)*d) 8:ℤ)*((277+8+2*(40+(knee-1)*d):ℕ):ℤ) := by exact_mod_cast LL
  have nn : (0:ℤ)≤localMoment μ 8 := Int.natCast_nonneg _
  change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
  unfold localSize
  rw [e,Nat.cast_sub ht]
  dsimp only [a] at LC ⊢
  simp only [Nat.cast_one,one_mul]
  nlinarith only [LC,nn]

theorem graded {E : Type*} [Fintype E] (n : Fintype.card E=N) (p : Plan) (ok : Valid p)
    (WF H : ℕ) (ht : H≤p.T) (hh : H≤277) (k : E → ℕ)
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
      (∑ i,(rankFee p.d p.knee (k i):ℚ))*(p.T+1)+(N:ℚ)*(rankKerD (40+(p.knee-1)*p.d) 8:ℚ)*((277+8+2*(40+(p.knee-1)*p.d):ℕ):ℚ) := by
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

theorem from_plan {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F≤277)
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
    {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F≤277)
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

def plan0_0 : Plan := ⟨8388598/1048575, 22998741/2796200, 2, 5, 6, 6, 7, 8, 0, 123970253, 8624528, 171802648, 10000000000, 45098571428800, (4534650541639/144118506743398400), ⟨908482143, 153125000, 295982143, 0, 1790752619, 1790752619, 0, 17857143⟩⟩
theorem plan0_0_valid : Valid plan0_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan0_0_cover : Covers 6 6 7 8 0 (8388598/1048575) (22998741/2796200) :=
  cover_leaf plan0_0 plan0_0_valid (by unfold Priced; decide +kernel)

def plan0_1 : Plan := ⟨22998741/2796200, 35441831/4194300, 2, 11, 6, 6, 7, 8, 0, 159018945, 8860458, 138754118, 10000000000, 70830000025600, (16036664040481/232790780857548800), ⟨250000000, 0, 250000000, 0, 266051136, 266051136, 0, 31250000⟩⟩
theorem plan0_1_valid : Valid plan0_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan0_1_cover : Covers 6 6 7 8 0 (22998741/2796200) (35441831/4194300) :=
  cover_leaf plan0_1 plan0_1_valid (by unfold Priced; decide +kernel)

def plan0_2 : Plan := ⟨35441831/4194300, 72771101/8388600, 2, 11, 6, 6, 7, 8, 0, 158547085, 9096388, 138362707, 10000000000, 70830000025600, (2287745717083/33162014595481600), ⟨0, 0, 0, 0, 16051136, 266051136, 0, 31250000⟩⟩
theorem plan0_2_valid : Valid plan0_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan0_2_cover : Covers 6 6 7 8 0 (35441831/4194300) (72771101/8388600) :=
  cover_leaf plan0_2 plan0_2_valid (by unfold Priced; decide +kernel)

def plan0_3L : Plan := ⟨72771101/8388600, 147429641/16777200, 2, 9, 6, 6, 7, 8, 0, 146470971, 9214353, 147517606, 10000000000, 61612857369600, (26749177849121/494986947932979200), ⟨0, 0, 0, 0, 228993056, 443278770, 0, 26785714⟩⟩
theorem plan0_3L_valid : Valid plan0_3L := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan0_3L_cover : Covers 6 6 7 8 0 (72771101/8388600) (147429641/16777200) :=
  cover_leaf plan0_3L plan0_3L_valid (by unfold Priced; decide +kernel)

def plan0_3R : Plan := ⟨147429641/16777200, 89/10, 2, 9, 6, 6, 7, 8, 0, 146235041, 9332318, 147075271, 10000000000, 61612857369600, (26730189966791/493502717965107200), ⟨0, 0, 0, 0, 228993056, 443278770, 0, 26785714⟩⟩
theorem plan0_3R_valid : Valid plan0_3R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan0_3R_cover : Covers 6 6 7 8 0 (147429641/16777200) (89/10) :=
  cover_leaf plan0_3R plan0_3R_valid (by unfold Priced; decide +kernel)

def plan1_0 : Plan := ⟨11534323/1048575, 279/25, 2, 5, 8, 4, 10, 11, 0, 117815115, 11702097, 165428816, 10000000000, 46480333364800, (551045190877/17346468616601600), ⟨426250000, 0, 71041667, 0, 2356250000, 2427291667, 0, 6458333⟩⟩
theorem plan1_0_valid : Valid plan1_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan1_0_cover : Covers 8 4 10 11 0 (11534323/1048575) (279/25) :=
  cover_leaf plan1_0 plan1_0_valid (by unfold Priced; decide +kernel)

def plan2_0 : Plan := ⟨10485748/1048575, 209/20, 1, 6, 8, 8, 9, 10, 1, 121813011, 10957609, 164320407, 10000000000, 45215428040000, (3981855501293/137841948072345600), ⟨2387823934, 228920351, 1014301829, 0, 1044387005, 722723133, 0, 46371761⟩⟩
theorem plan2_0_valid : Valid plan2_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan2_0_cover : Covers 8 8 9 10 1 (10485748/1048575) (209/20) :=
  cover_leaf plan2_0 plan2_0_valid (by unfold Priced; decide +kernel)

def plan2_1L : Plan := ⟨209/20, 23145371/2182400, 2, 9, 8, 8, 9, 10, 1, 142658421, 11120628, 144475983, 10000000000, 61784286038400, (3290992535629/60597619340083200), ⟨0, 0, 0, 0, 129017857, 396875000, 0, 26785714⟩⟩
theorem plan2_1L_valid : Valid plan2_1L := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan2_1L_cover : Covers 8 8 9 10 1 (209/20) (23145371/2182400) :=
  cover_leaf plan2_1L plan2_1L_valid (by unfold Priced; decide +kernel)

def plan2_1R : Plan := ⟨23145371/2182400, 1439693231/134217600, 2, 9, 8, 8, 9, 10, 1, 142404469, 11247604, 144051674, 10000000000, 61784286038400, (2626932362499/48335720997191680), ⟨0, 0, 0, 0, 129017857, 396875000, 0, 26785714⟩⟩
theorem plan2_1R_valid : Valid plan2_1R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan2_1R_cover : Covers 8 8 9 10 1 (23145371/2182400) (1439693231/134217600) :=
  cover_leaf plan2_1R plan2_1R_valid (by unfold Priced; decide +kernel)

def plan2_2L : Plan := ⟨1439693231/134217600, 264717481/24403200, 2, 9, 8, 8, 9, 10, 1, 142150517, 11374580, 144051674, 10000000000, 61784286038400, (525001125735/9667144199438336), ⟨0, 0, 0, 0, 129017857, 396875000, 0, 26785714⟩⟩
theorem plan2_2L_valid : Valid plan2_2L := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan2_2L_cover : Covers 8 8 9 10 1 (1439693231/134217600) (264717481/24403200) :=
  cover_leaf plan2_2L plan2_2L_valid (by unfold Priced; decide +kernel)

def plan2_2R : Plan := ⟨264717481/24403200, 24536651/2236960, 2, 9, 8, 8, 9, 10, 1, 141896565, 11501556, 143629850, 10000000000, 61784286038400, (2623078894851/48194180349952000), ⟨0, 0, 0, 0, 129017857, 396875000, 0, 26785714⟩⟩
theorem plan2_2R_valid : Valid plan2_2R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan2_2R_cover : Covers 8 8 9 10 1 (264717481/24403200) (24536651/2236960) :=
  cover_leaf plan2_2R plan2_2R_valid (by unfold Priced; decide +kernel)

def plan2_3 : Plan := ⟨24536651/2236960, 200277797/16777200, 0, 5, 8, 8, 9, 10, 1, 118401839, 12517363, 161082545, 10000000000, 41006666662400, (98720304003/4222682267648000), ⟨0, 0, 0, 0, 0, 776041667, 0, 77604167⟩⟩
theorem plan2_3_valid : Valid plan2_3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan2_3_cover : Covers 8 8 9 10 1 (24536651/2236960) (200277797/16777200) :=
  cover_leaf plan2_3 plan2_3_valid (by unfold Priced; decide +kernel)

def plan2_4 : Plan := ⟨200277797/16777200, 38797271/2796200, 0, 5, 8, 8, 9, 10, 1, 118401839, 14548977, 153519932, 10000000000, 41006666662400, (98720304003/4024432905420800), ⟨0, 0, 0, 0, 0, 776041667, 0, 77604167⟩⟩
theorem plan2_4_valid : Valid plan2_4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan2_4_cover : Covers 8 8 9 10 1 (200277797/16777200) (38797271/2796200) :=
  cover_leaf plan2_4 plan2_4_valid (by unfold Priced; decide +kernel)

def plan2_5 : Plan := ⟨38797271/2796200, 74448821/4194300, 0, 5, 8, 8, 9, 10, 1, 118401839, 18612206, 139941752, 10000000000, 41006666662400, (98720304003/3668489063628800), ⟨0, 0, 0, 0, 0, 776041667, 0, 77604167⟩⟩
theorem plan2_5_valid : Valid plan2_5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan2_5_cover : Covers 8 8 9 10 1 (38797271/2796200) (74448821/4194300) :=
  cover_leaf plan2_5 plan2_5_valid (by unfold Priced; decide +kernel)

def plan3_0 : Plan := ⟨9437173/1048575, 46/5, 1, 6, 6, 6, 8, 9, 0, 123123730, 9646890, 168266379, 10000000000, 43983999995200, (1068660009423/37640551813611520), ⟨0, 0, 0, 0, 192500000, 1279163550, 526875000, 58541667⟩⟩
theorem plan3_0_valid : Valid plan3_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan3_0_cover : Covers 6 6 8 9 0 (9437173/1048575) (46/5) :=
  cover_leaf plan3_0 plan3_0_valid (by unfold Priced; decide +kernel)

def plan4_0 : Plan := ⟨10485748/1048575, 101/10, 2, 5, 8, 4, 8, 10, 0, 120038093, 10590608, 167691105, 10000000000, 46337142854400, (2967535680181/93779662995456000), ⟨1417857143, 153125000, 222321429, 0, 1828350188, 0, 1828350188, 6919643⟩⟩
theorem plan4_0_valid : Valid plan4_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan4_0_cover : Covers 8 4 8 10 0 (10485748/1048575) (101/10) :=
  cover_leaf plan4_0 plan4_0_valid (by unfold Priced; decide +kernel)

def plan5_0 : Plan := ⟨10485748/1048575, 101/10, 2, 5, 8, 4, 9, 10, 0, 120038093, 10590608, 167691105, 10000000000, 46337142854400, (2967535680181/93779662995456000), ⟨1417857143, 153125000, 222321429, 0, 1828350188, 1828350188, 0, 6919643⟩⟩
theorem plan5_0_valid : Valid plan5_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan5_0_cover : Covers 8 4 9 10 0 (10485748/1048575) (101/10) :=
  cover_leaf plan5_0 plan5_0_valid (by unfold Priced; decide +kernel)

def plan6_0 : Plan := ⟨9437173/1048575, 91/10, 2, 5, 6, 4, 8, 9, 0, 122135243, 9542033, 170016127, 10000000000, 45762307704000, (4494108517169/142619864308121600), ⟨692307692, 0, 173076923, 0, 1889287688, 1889287688, 0, 19230769⟩⟩
theorem plan6_0_valid : Valid plan6_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem plan6_0_cover : Covers 6 4 8 9 0 (9437173/1048575) (91/10) :=
  cover_leaf plan6_0 plan6_0_valid (by unfold Priced; decide +kernel)

def new336_0 : Plan := ⟨8388598/1048575, 41/5, 2, 9, 6, 4, 6, 8, 0, 147703047, 8598315, 148410306, 10000000000, 62070000000000, (122232354713/2263556145807360), ⟨1515625000, 153125000, 403125000, 0, 228993056, 1, 478993056, 31250001⟩⟩
theorem new336_0_valid : Valid new336_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new336_0_cover : Covers 6 4 6 8 0 (8388598/1048575) (41/5) :=
  cover_leaf new336_0 new336_0_valid (by unfold Priced; decide +kernel)

def new342_0 : Plan := ⟨8388598/1048575, 41/5, 2, 9, 6, 4, 7, 8, 0, 147703047, 8598315, 148410306, 10000000000, 62070000000000, (122232354713/2263556145807360), ⟨1515625000, 153125000, 403125001, 0, 228993056, 2124290024, 0, 31250000⟩⟩
theorem new342_0_valid : Valid new342_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new342_0_cover : Covers 6 4 7 8 0 (8388598/1048575) (41/5) :=
  cover_leaf new342_0 new342_0_valid (by unfold Priced; decide +kernel)

def new349_0L : Plan := ⟨91/10, 46/5, 2, 9, 6, 4, 8, 9, 0, 145605897, 9646890, 146635581, 10000000000, 62608461534400, (887954593731/16400912104816640), ⟨1038461538, 0, 259615385, 0, 495151099, 495151099, 0, 28846154⟩⟩
theorem new349_0L_valid : Valid new349_0L := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new349_0L_cover : Covers 6 4 8 9 0 (91/10) (46/5) :=
  cover_leaf new349_0L new349_0L_valid (by unfold Priced; decide +kernel)

def new349_0R : Plan := ⟨46/5, 93/10, 2, 9, 6, 4, 8, 9, 0, 145396181, 9751748, 146635581, 10000000000, 62608461534400, (887399894911/16400912104816640), ⟨1038461538, 0, 259615385, 0, 495151099, 495151099, 0, 28846154⟩⟩
theorem new349_0R_valid : Valid new349_0R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new349_0R_cover : Covers 6 4 8 9 0 (46/5) (93/10) :=
  cover_leaf new349_0R new349_0R_valid (by unfold Priced; decide +kernel)

theorem new349_0_cover : Covers 6 4 8 9 0 (91/10) (93/10) := join new349_0L_cover new349_0R_cover

def new453_0 : Plan := ⟨101/10, 103/10, 2, 9, 8, 4, 8, 10, 0, 143299031, 10800323, 144902798, 10000000000, 63370419929600, (1648580965117/30388319263129600), ⟨1864285715, 153125001, 311607143, 0, 404595589, 0, 563077732, 15848215⟩⟩
theorem new453_0_valid : Valid new453_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new453_0_cover : Covers 8 4 8 10 0 (101/10) (103/10) :=
  cover_leaf new453_0 new453_0_valid (by unfold Priced; decide +kernel)

def new459_0 : Plan := ⟨101/10, 103/10, 2, 9, 8, 4, 9, 10, 0, 143299031, 10800323, 144902798, 10000000000, 63370419929600, (1648580965117/30388319263129600), ⟨1864285715, 153125000, 311607143, 0, 404595589, 563077732, 0, 15848215⟩⟩
theorem new459_0_valid : Valid new459_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new459_0_cover : Covers 8 4 9 10 0 (101/10) (103/10) :=
  cover_leaf new459_0 new459_0_valid (by unfold Priced; decide +kernel)

def new459_1_0 : Plan := ⟨103/10, 207/20, 2, 9, 8, 4, 9, 10, 0, 143194173, 10852752, 144902798, 10000000000, 63492935888000, (659230419053/12155327705251840), ⟨1864285715, 153125000, 311607143, 0, 402256945, 563077732, 0, 15848215⟩⟩
theorem new459_1_0_valid : Valid new459_1_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new459_1_0_cover : Covers 8 4 9 10 0 (103/10) (207/20) :=
  cover_leaf new459_1_0 new459_1_0_valid (by unfold Priced; decide +kernel)

def new459_1_1 : Plan := ⟨207/20, 52/5, 2, 9, 8, 4, 9, 10, 0, 143089317, 10905180, 144475983, 10000000000, 63492935888000, (3295142279557/60597619340083200), ⟨1864285715, 153125000, 311607143, 0, 402256945, 563077732, 0, 15848215⟩⟩
theorem new459_1_1_valid : Valid new459_1_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new459_1_1_cover : Covers 8 4 9 10 0 (207/20) (52/5) :=
  cover_leaf new459_1_1 new459_1_1_valid (by unfold Priced; decide +kernel)

theorem new459_1_cover : Covers 8 4 9 10 0 (103/10) (52/5) := join new459_1_0_cover new459_1_1_cover

def new459_2 : Plan := ⟨52/5, 21/2, 2, 9, 8, 4, 9, 10, 0, 142879601, 11010038, 144475983, 10000000000, 63370419929600, (3293122609619/60597619340083200), ⟨1864285715, 153125000, 311607143, 0, 404595589, 563077732, 0, 15848215⟩⟩
theorem new459_2_valid : Valid new459_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new459_2_cover : Covers 8 4 9 10 0 (52/5) (21/2) :=
  cover_leaf new459_2 new459_2_valid (by unfold Priced; decide +kernel)

def new465_0 : Plan := ⟨279/25, 113/10, 2, 9, 8, 4, 10, 11, 0, 141201881, 11848898, 143210490, 10000000000, 63693666656000, (6534943791449/120133666209792000), ⟨976250000, 0, 162708334, 0, 417741936, 580450269, 0, 14791667⟩⟩
theorem new465_0_valid : Valid new465_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new465_0_cover : Covers 8 4 10 11 0 (279/25) (113/10) :=
  cover_leaf new465_0 new465_0_valid (by unfold Priced; decide +kernel)

def new623_0_0 : Plan := ⟨12582898/1048575, 25375513/2097150, 2, 9, 10, 6, 10, 12, 0, 139524163, 12687757, 141966974, 10000000000, 63898749974400, (25977354247061/476362117532876800), ⟨433593750, 0, 86718750, 0, 516015625, 40625001, 572265625, 8072917⟩⟩
theorem new623_0_0_valid : Valid new623_0_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new623_0_0_cover : Covers 10 6 10 12 0 (12582898/1048575) (25375513/2097150) :=
  cover_leaf new623_0_0 new623_0_0_valid (by unfold Priced; decide +kernel)

def new623_0_1 : Plan := ⟨25375513/2097150, 61/5, 2, 9, 10, 6, 10, 12, 0, 139314447, 12792615, 141557254, 10000000000, 63898749974400, (6481135151199/118746831336243200), ⟨433593750, 0, 86718750, 0, 516015625, 40625001, 572265625, 8072917⟩⟩
theorem new623_0_1_valid : Valid new623_0_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new623_0_1_cover : Covers 10 6 10 12 0 (25375513/2097150) (61/5) :=
  cover_leaf new623_0_1 new623_0_1_valid (by unfold Priced; decide +kernel)

theorem new623_0_cover : Covers 10 6 10 12 0 (12582898/1048575) (61/5) := join new623_0_0_cover new623_0_1_cover

def new629_0 : Plan := ⟨12582898/1048575, 61/5, 2, 9, 10, 6, 11, 12, 0, 139314447, 12792615, 141557254, 10000000000, 64159999993600, (6481135151199/118746831336243200), ⟨1607291666, 153125000, 198958334, 0, 2185765077, 2185765077, 0, 3819445⟩⟩
theorem new629_0_valid : Valid new629_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new629_0_cover : Covers 10 6 11 12 0 (12582898/1048575) (61/5) :=
  cover_leaf new629_0 new629_0_valid (by unfold Priced; decide +kernel)

def new653_0 : Plan := ⟨12582898/1048575, 61/5, 2, 9, 10, 8, 10, 12, 1, 139314447, 12792615, 141557254, 10000000000, 63476363571200, (6481135151199/118746831336243200), ⟨611837122, 47064394, 141193182, 0, 457215910, 0, 578238637, 10085228⟩⟩
theorem new653_0_valid : Valid new653_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new653_0_cover : Covers 10 8 10 12 1 (12582898/1048575) (61/5) :=
  cover_leaf new653_0 new653_0_valid (by unfold Priced; decide +kernel)

def new658_0 : Plan := ⟨12582898/1048575, 61/5, 2, 9, 10, 8, 11, 12, 1, 139314447, 12792615, 141557254, 10000000000, 63656666636800, (6481135151199/118746831336243200), ⟨226041667, 0, 75347223, 0, 502291667, 2268734469, 0, 8072917⟩⟩
theorem new658_0_valid : Valid new658_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new658_0_cover : Covers 10 8 11 12 1 (12582898/1048575) (61/5) :=
  cover_leaf new658_0 new658_0_valid (by unfold Priced; decide +kernel)

def new677_0_0 : Plan := ⟨12582898/1048575, 101711767/8388600, 2, 9, 10, 10, 11, 12, 1, 139471735, 12713971, 141557254, 10000000000, 63538571411200, (25973494733627/474987325344972800), ⟨167857143, 27976191, 0, 0, 511517858, 594553572, 0, 6919643⟩⟩
theorem new677_0_0_valid : Valid new677_0_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new677_0_0_cover : Covers 10 10 11 12 1 (12582898/1048575) (101711767/8388600) :=
  cover_leaf new677_0_0 new677_0_0_valid (by unfold Priced; decide +kernel)

def new677_0_1 : Plan := ⟨101711767/8388600, 123/10, 2, 9, 10, 10, 11, 12, 1, 139104731, 12897473, 141557254, 10000000000, 63031000000000, (6477332266113/118746831336243200), ⟨88749999, 0, 88750000, 0, 496750000, 541125001, 0, 11093750⟩⟩
theorem new677_0_1_valid : Valid new677_0_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new677_0_1_cover : Covers 10 10 11 12 1 (101711767/8388600) (123/10) :=
  cover_leaf new677_0_1 new677_0_1_valid (by unfold Priced; decide +kernel)

theorem new677_0_cover : Covers 10 10 11 12 1 (12582898/1048575) (123/10) := join new677_0_0_cover new677_0_1_cover

def new501_0 : Plan := ⟨11534323/1048575, 56/5, 2, 9, 8, 6, 10, 11, 0, 141411597, 11744040, 143210490, 10000000000, 63400703688000, (6538864012637/120133666209792000), ⟨574264706, 1, 143566177, 0, 416856061, 2247727524, 1, 13051471⟩⟩
theorem new501_0_valid : Valid new501_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new501_0_cover : Covers 8 6 10 11 0 (11534323/1048575) (56/5) :=
  cover_leaf new501_0 new501_0_valid (by unfold Priced; decide +kernel)

def new501_1L : Plan := ⟨56/5, 113/10, 2, 9, 8, 6, 10, 11, 0, 141201881, 11848898, 143210490, 10000000000, 63356764696000, (6534943791449/120133666209792000), ⟨574264705, 0, 143566177, 0, 561308112, 561308112, 0, 13051471⟩⟩
theorem new501_1L_valid : Valid new501_1L := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new501_1L_cover : Covers 8 6 10 11 0 (56/5) (113/10) :=
  cover_leaf new501_1L new501_1L_valid (by unfold Priced; decide +kernel)

def new501_1R : Plan := ⟨113/10, 57/5, 2, 9, 8, 6, 10, 11, 0, 140992167, 11953755, 142793571, 10000000000, 63356764696000, (6531023607647/119783929203916800), ⟨574264705, 0, 143566177, 0, 561308112, 561308112, 0, 13051471⟩⟩
theorem new501_1R_valid : Valid new501_1R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new501_1R_cover : Covers 8 6 10 11 0 (113/10) (57/5) :=
  cover_leaf new501_1R new501_1R_valid (by unfold Priced; decide +kernel)

theorem new501_1_cover : Covers 8 6 10 11 0 (56/5) (57/5) := join new501_1L_cover new501_1R_cover

def new501_2_0 : Plan := ⟨57/5, 49472441/4329600, 2, 9, 8, 6, 10, 11, 0, 140936463, 11981607, 142793571, 10000000000, 63570168504000, (261199293311/4791357168156672), ⟨1497665029, 151492276, 233128512, 0, 473870021, 363195864, 218433989, 9796349⟩⟩
theorem new501_2_0_valid : Valid new501_2_0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new501_2_0_cover : Covers 8 6 10 11 0 (57/5) (49472441/4329600) :=
  cover_leaf new501_2_0 new501_2_0_valid (by unfold Priced; decide +kernel)

def new501_2_1 : Plan := ⟨49472441/4329600, 24793721/2164800, 2, 9, 8, 6, 10, 11, 0, 140880759, 12009459, 142793571, 10000000000, 63356764696000, (6528941057903/119783929203916800), ⟨574264705, 0, 143566177, 0, 561308112, 561308112, 0, 13051471⟩⟩
theorem new501_2_1_valid : Valid new501_2_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem new501_2_1_cover : Covers 8 6 10 11 0 (49472441/4329600) (24793721/2164800) :=
  cover_leaf new501_2_1 new501_2_1_valid (by unfold Priced; decide +kernel)

theorem new501_2_cover : Covers 8 6 10 11 0 (57/5) (24793721/2164800) := join new501_2_0_cover new501_2_1_cover

theorem recoveryCover336 : Covers 6 4 6 8 0 (8388598/1048575) (41/5) := new336_0_cover
theorem recoveryCover342 : Covers 6 4 7 8 0 (8388598/1048575) (41/5) := new342_0_cover
theorem recoveryCover348 : Covers 6 4 8 9 0 (9437173/1048575) (91/10) := plan6_0_cover
theorem recoveryCover349 : Covers 6 4 8 9 0 (91/10) (93/10) := new349_0_cover
theorem recoveryCover374 : Covers 6 6 7 8 0 (8388598/1048575) (89/10) := (join (join (join (join plan0_0_cover plan0_1_cover) plan0_2_cover) plan0_3L_cover) plan0_3R_cover)
theorem recoveryCover381 : Covers 6 6 8 9 0 (9437173/1048575) (46/5) := plan3_0_cover
theorem recoveryCover452 : Covers 8 4 8 10 0 (10485748/1048575) (101/10) := plan4_0_cover
theorem recoveryCover453 : Covers 8 4 8 10 0 (101/10) (103/10) := new453_0_cover
theorem recoveryCover458 : Covers 8 4 9 10 0 (10485748/1048575) (101/10) := plan5_0_cover
theorem recoveryCover459 : Covers 8 4 9 10 0 (101/10) (21/2) := (join (join new459_0_cover new459_1_cover) new459_2_cover)
theorem recoveryCover464 : Covers 8 4 10 11 0 (11534323/1048575) (279/25) := plan1_0_cover
theorem recoveryCover465 : Covers 8 4 10 11 0 (279/25) (113/10) := new465_0_cover
theorem recoveryCover501 : Covers 8 6 10 11 0 (11534323/1048575) (24793721/2164800) := (join (join new501_0_cover new501_1_cover) new501_2_cover)
theorem recoveryCover526 : Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300) := (join (join (join (join (join (join (join plan2_0_cover plan2_1L_cover) plan2_1R_cover) plan2_2L_cover) plan2_2R_cover) plan2_3_cover) plan2_4_cover) plan2_5_cover)
theorem recoveryCover623 : Covers 10 6 10 12 0 (12582898/1048575) (61/5) := new623_0_cover
theorem recoveryCover629 : Covers 10 6 11 12 0 (12582898/1048575) (61/5) := new629_0_cover
theorem recoveryCover653 : Covers 10 8 10 12 1 (12582898/1048575) (61/5) := new653_0_cover
theorem recoveryCover658 : Covers 10 8 11 12 1 (12582898/1048575) (61/5) := new658_0_cover
theorem recoveryCover677 : Covers 10 10 11 12 1 (12582898/1048575) (123/10) := new677_0_cover

def tilt6436_3 : Plan := ⟨10485748/1048575, 101/10, 2, 9, 8, 6, 8, 10, 1, 143718461, 10590608, 145332143, 10000000000, 62915624985600, (26449563016357/487653750970777600), ⟨1529492187, 194726563, 250195313, 0, 2117991620, 83203126, 460156250, 13867188⟩⟩
theorem tilt6436_3_valid : Valid tilt6436_3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem tilt6436_3_cover : Covers 8 6 8 10 1 (10485748/1048575) (101/10) :=
  cover_leaf tilt6436_3 tilt6436_3_valid (by unfold Priced; decide +kernel)

def tilt6436_9 : Plan := ⟨10485748/1048575, 101/10, 2, 9, 8, 6, 9, 10, 1, 143718461, 10590608, 145332143, 10000000000, 63048749979200, (26449563016357/487653750970777600), ⟨1487890625, 153125001, 291796876, 0, 2159593182, 2159593182, 0, 13867188⟩⟩
theorem tilt6436_9_valid : Valid tilt6436_9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape; decide +kernel) | (unfold Corners; decide +kernel)
theorem tilt6436_9_cover : Covers 8 6 9 10 1 (10485748/1048575) (101/10) :=
  cover_leaf tilt6436_9 tilt6436_9_valid (by unfold Priced; decide +kernel)

def recoveryRow (c : T3Cert) : Bool :=
  c.hasDStar && (decide (c.mode ≠ 3) && (
    ((c.d2 == 8) && ((c.dg == 6) && ((c.d1 == 9) && ((c.dStar == 10) && ((c.mode == 1) && ((c.cLoNum == 10485748) && ((c.cLoDen == 1048575) && ((c.cHiNum == 101) && (c.cHiDen == 10))))))))) ||
    (((c.d2 == 8) && ((c.dg == 6) && ((c.d1 == 8) && ((c.dStar == 10) && ((c.mode == 1) && ((c.cLoNum == 10485748) && ((c.cLoDen == 1048575) && ((c.cHiNum == 101) && (c.cHiDen == 10))))))))) ||
    (((c.d2 == 6) && ((c.dg == 4) && ((c.d1 == 6) && ((c.dStar == 8) && ((c.mode == 0) && ((c.cLoNum == 8388598) && ((c.cLoDen == 1048575) && ((c.cHiNum == 41) && (c.cHiDen == 5))))))))) ||
    (((c.d2 == 6) && ((c.dg == 4) && ((c.d1 == 7) && ((c.dStar == 8) && ((c.mode == 0) && ((c.cLoNum == 8388598) && ((c.cLoDen == 1048575) && ((c.cHiNum == 41) && (c.cHiDen == 5))))))))) ||
    (((c.d2 == 6) && ((c.dg == 4) && ((c.d1 == 8) && ((c.dStar == 9) && ((c.mode == 0) && ((c.cLoNum == 9437173) && ((c.cLoDen == 1048575) && ((c.cHiNum == 91) && (c.cHiDen == 10))))))))) ||
    (((c.d2 == 6) && ((c.dg == 4) && ((c.d1 == 8) && ((c.dStar == 9) && ((c.mode == 0) && ((c.cLoNum == 91) && ((c.cLoDen == 10) && ((c.cHiNum == 93) && (c.cHiDen == 10))))))))) ||
    (((c.d2 == 6) && ((c.dg == 6) && ((c.d1 == 7) && ((c.dStar == 8) && ((c.mode == 0) && ((c.cLoNum == 8388598) && ((c.cLoDen == 1048575) && ((c.cHiNum == 89) && (c.cHiDen == 10))))))))) ||
    (((c.d2 == 6) && ((c.dg == 6) && ((c.d1 == 8) && ((c.dStar == 9) && ((c.mode == 0) && ((c.cLoNum == 9437173) && ((c.cLoDen == 1048575) && ((c.cHiNum == 46) && (c.cHiDen == 5))))))))) ||
    (((c.d2 == 8) && ((c.dg == 4) && ((c.d1 == 8) && ((c.dStar == 10) && ((c.mode == 0) && ((c.cLoNum == 10485748) && ((c.cLoDen == 1048575) && ((c.cHiNum == 101) && (c.cHiDen == 10))))))))) ||
    (((c.d2 == 8) && ((c.dg == 4) && ((c.d1 == 8) && ((c.dStar == 10) && ((c.mode == 0) && ((c.cLoNum == 101) && ((c.cLoDen == 10) && ((c.cHiNum == 103) && (c.cHiDen == 10))))))))) ||
    (((c.d2 == 8) && ((c.dg == 4) && ((c.d1 == 9) && ((c.dStar == 10) && ((c.mode == 0) && ((c.cLoNum == 10485748) && ((c.cLoDen == 1048575) && ((c.cHiNum == 101) && (c.cHiDen == 10))))))))) ||
    (((c.d2 == 8) && ((c.dg == 4) && ((c.d1 == 9) && ((c.dStar == 10) && ((c.mode == 0) && ((c.cLoNum == 101) && ((c.cLoDen == 10) && ((c.cHiNum == 21) && (c.cHiDen == 2))))))))) ||
    (((c.d2 == 8) && ((c.dg == 4) && ((c.d1 == 10) && ((c.dStar == 11) && ((c.mode == 0) && ((c.cLoNum == 11534323) && ((c.cLoDen == 1048575) && ((c.cHiNum == 279) && (c.cHiDen == 25))))))))) ||
    (((c.d2 == 8) && ((c.dg == 4) && ((c.d1 == 10) && ((c.dStar == 11) && ((c.mode == 0) && ((c.cLoNum == 279) && ((c.cLoDen == 25) && ((c.cHiNum == 113) && (c.cHiDen == 10))))))))) ||
    (((c.d2 == 8) && ((c.dg == 6) && ((c.d1 == 10) && ((c.dStar == 11) && ((c.mode == 0) && ((c.cLoNum == 11534323) && ((c.cLoDen == 1048575) && ((c.cHiNum == 24793721) && (c.cHiDen == 2164800))))))))) ||
    (((c.d2 == 8) && ((c.dg == 8) && ((c.d1 == 9) && ((c.dStar == 10) && ((c.mode == 1) && ((c.cLoNum == 10485748) && ((c.cLoDen == 1048575) && ((c.cHiNum == 74448821) && (c.cHiDen == 4194300))))))))) ||
    (((c.d2 == 10) && ((c.dg == 6) && ((c.d1 == 10) && ((c.dStar == 12) && ((c.mode == 0) && ((c.cLoNum == 12582898) && ((c.cLoDen == 1048575) && ((c.cHiNum == 61) && (c.cHiDen == 5))))))))) ||
    (((c.d2 == 10) && ((c.dg == 6) && ((c.d1 == 11) && ((c.dStar == 12) && ((c.mode == 0) && ((c.cLoNum == 12582898) && ((c.cLoDen == 1048575) && ((c.cHiNum == 61) && (c.cHiDen == 5))))))))) ||
    (((c.d2 == 10) && ((c.dg == 8) && ((c.d1 == 10) && ((c.dStar == 12) && ((c.mode == 1) && ((c.cLoNum == 12582898) && ((c.cLoDen == 1048575) && ((c.cHiNum == 61) && (c.cHiDen == 5))))))))) ||
    (((c.d2 == 10) && ((c.dg == 8) && ((c.d1 == 11) && ((c.dStar == 12) && ((c.mode == 1) && ((c.cLoNum == 12582898) && ((c.cLoDen == 1048575) && ((c.cHiNum == 61) && (c.cHiDen == 5))))))))) ||
    ((c.d2 == 10) && ((c.dg == 10) && ((c.d1 == 11) && ((c.dStar == 12) && ((c.mode == 1) && ((c.cLoNum == 12582898) && ((c.cLoDen == 1048575) && ((c.cHiNum == 123) && (c.cHiDen == 10))))))))))))))))))))))))))))))

private theorem recovered (c : T3Cert) (h : recoveryRow c = true) :
    c.hasDStar = true ∧ c.mode ≠ 3 ∧ Covers c.d2 c.dg c.d1 c.dStar c.mode
      ((c.cLoNum : ℚ) / c.cLoDen) ((c.cHiNum : ℚ) / c.cHiDen) := by
  simp only [recoveryRow, Bool.and_eq_true, Bool.or_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨star, mode, hs⟩ := h
  refine ⟨star, mode, ?_⟩
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using tilt6436_9_cover
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using tilt6436_3_cover
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover336
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover342
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover348
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover349
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover374
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover381
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover452
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover453
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover458
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover459
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover464
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover465
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover501
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover526
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover623
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover629
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover653
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover658
  · obtain ⟨h2,hg,h1,hd,hm,ln,ld,un,ud⟩ := h
    rw [h2,hg,h1,hd,hm,ln,ld,un,ud]
    simpa only [Nat.cast_ofNat] using recoveryCover677

def t2RecoveryRow (c : T2Cert) : Bool :=
  c.d1 == 1 && c.d2 == 0 &&
    c.cLoNum == 117 && c.cLoDen == 50 && c.cHiNum == 27 && c.cHiDen == 10

structure T2Profile {E : Type*} [Fintype E] (k : E → ℕ) (S : Finset E) (c : ℚ) : Prop where
  many : A ≤ S.card
  f1Fit : (∑ i ∈ S, ((2 * k i - 1 : ℕ) : ℚ)) ≤ (c - 1) * wY + 1
  lc1Lead : (∑ i, ((2 * k i - 1 - 1 : ℕ) : ℚ)) ≤ (c - 2) * wY + 1

def Recovery {E : Type*} [Fintype E] (WF : ℕ) (k : E → ℕ) (fits : Finset E) : Prop :=
  (∃ (d2 dg d1 ds mode : ℕ) (l u : ℚ) (r : E → ℕ) (g : ℚ),
    Covers d2 dg d1 ds mode l u ∧ l ≤ (WF:ℚ)/wY ∧ (WF:ℚ)/wY ≤ u ∧
    (dg:ℚ) ≤ g ∧ g ≤ top d2 dg d1 ((WF:ℚ)/wY) ∧ Profile d2 dg d1 ds mode k r fits ((WF:ℚ)/wY) g) ∨
  ((117:ℚ)/50 ≤ (WF:ℚ)/wY ∧ (WF:ℚ)/wY ≤ 27/10 ∧ T2Profile k fits ((WF:ℚ)/wY))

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
  have loN : c.cLoNum = 117 := by clear * - recover; tauto
  have loD : c.cLoDen = 50 := by clear * - recover; tauto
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
  obtain ⟨star, mode, cover⟩ := recovered c recover
  subst d2; subst dg; subst d1
  refine Or.inl ⟨_,_,_,_,_,_,_,rr,cgVal,cover,hc_lo,hc_hi,hcg_lo,hcg_hi,
    hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,hlcg_sum,hlch1_sum,hlch2_sum,?_⟩
  have h := hrf0 star
  have ne : (c.mode == 3) = false := by simp [mode]
  simpa only [ne, Bool.false_eq_true, ↓reduceIte] using h

namespace T2a

def t2RankFee (k : ℕ) : ℕ :=
  rankKerDFast (mult 50 2 6 k) 8 - rankKerDFast (mult 50 2 6 k - k) 6

theorem t2RankFee_eq (k : ℕ) :
    t2RankFee k = rankKerD (mult 50 2 6 k) 8 - rankKerD (mult 50 2 6 k - k) 6 := by
  simp only [t2RankFee, rankKerDFast_eq]

private theorem t2_fee_constant (k : ℕ) (h : 50 ≤ k) : t2RankFee k = rankKerD 48 8 := by
  rw [t2RankFee_eq]
  unfold mult
  rw [if_neg (by omega), Nat.min_eq_right (by omega), Nat.sub_self, zero_mul, add_zero,
    Nat.sub_eq_zero_of_le (by omega : 50 - 2 ≤ k)]
  have h0 : rankKerD 0 6 = 0 := by decide
  rw [h0, Nat.sub_zero]

def t2Rhs (k : ℕ) (hit : Bool) : ℕ :=
  11480000 * fit hit (2 * k - 1) + 7234444 * (2 * k - 1 - 1)

def t2Point (k : ℕ) (hit : Bool) : Prop :=
  100000000 * t2RankFee k + 2500 * fit hit 11480000 ≤ 675600040000 + 2500 * t2Rhs k hit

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
  -(11480000 : ℚ) * A + 11480000 * ((c - 1) * wY + 1) + 7234444 * ((c - 2) * wY + 1)

def t2Objective (c : ℚ) : ℚ :=
  (1 : ℚ) / 10000 + (675600040000 : ℚ) / (2500 * 100000000) +
    t2RawLinear c / ((N : ℚ) * 100000000)

def t2Quotient (c : ℚ) : ℚ := B6402ProfileSecant.vquotLbQ 171601843 2 50 8 c

private theorem t2Endpoints_ok :
    t2Objective (117 / 50) < t2Quotient (117 / 50) ∧ t2Objective (49 / 20) < t2Quotient (49 / 20) := by
  decide +kernel

private theorem t2_spatial {E : Type*} [Fintype E] [DecidableEq E] (n : Fintype.card E = N)
    (k : E → ℕ) (S : Finset E) (c : ℚ) (lo : (117 : ℚ) / 50 ≤ c) (hi : c ≤ 49 / 20)
    (h : T2Profile k S c) :
    (1 : ℚ) / 10000 + (∑ i, (t2RankFee (k i) : ℚ)) / ((N : ℚ) * 2500) < t2Quotient c := by
  classical
  let u (i : E) := t2Rhs (k i) (decide (i ∈ S))
  have pt := Finset.sum_le_sum (s := Finset.univ) (fun (i : E) _ => t2_point_sound (k i) (decide (i ∈ S)))
  change (∑ i, (100000000 * t2RankFee (k i) + 2500 * fit (decide (i ∈ S)) 11480000)) ≤
    (∑ i, (675600040000 + 2500 * u i)) at pt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fit_eq, Finset.sum_const, Finset.card_univ, n,
    nsmul_eq_mul, Nat.cast_id] at pt
  have pq : (100000000 : ℚ) * (∑ i, (t2RankFee (k i) : ℚ)) + 2500 * (S.card : ℚ) * 11480000 ≤
      (N : ℚ) * 675600040000 + 2500 * (∑ i, (u i : ℚ)) := by
    exact_mod_cast (show 100000000 * (∑ i, t2RankFee (k i)) + 2500 * S.card * 11480000 ≤
      N * 675600040000 + 2500 * (∑ i, u i) by simpa only [mul_assoc] using pt)
  have expr : (∑ i, u i) =
      11480000 * (∑ i ∈ S, (2 * k i - 1)) + 7234444 * (∑ i, (2 * k i - 1 - 1)) := by
    dsimp only [u, t2Rhs]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fit_eq]
  have eq := congrArg (fun m : ℕ => (m : ℚ)) expr
  push_cast at eq
  have lin : (∑ i, (u i : ℚ)) - (S.card : ℚ) * 11480000 ≤ t2RawLinear c := by
    rw [eq]; unfold t2RawLinear
    have count : (A : ℚ) ≤ S.card := by exact_mod_cast h.many
    have h0 := mul_le_mul_of_nonneg_right count (by positivity : (0 : ℚ) ≤ 11480000)
    have h1 := mul_le_mul_of_nonneg_left h.f1Fit (by positivity : (0 : ℚ) ≤ 11480000)
    have h2 := mul_le_mul_of_nonneg_left h.lc1Lead (by positivity : (0 : ℚ) ≤ 7234444)
    linarith only [h0, h1, h2]
  have un : (∑ i, (t2RankFee (k i) : ℚ)) / ((N : ℚ) * 2500) ≤
      (675600040000 : ℚ) / (2500 * 100000000) + t2RawLinear c / ((N : ℚ) * 100000000) := by
    have raw : (100000000 : ℚ) * (∑ i, (t2RankFee (k i) : ℚ)) ≤
        (N : ℚ) * 675600040000 + 2500 * t2RawLinear c := by linarith only [pq, lin]
    have nn : (0 : ℚ) < N := by decide
    apply (div_le_iff₀ (by positivity)).mpr
    have clean := (le_div_iff₀ (by positivity : (0 : ℚ) < 100000000)).mpr (by linarith only [raw] :
      (∑ i, (t2RankFee (k i) : ℚ)) * 100000000 ≤ (N : ℚ) * 675600040000 + 2500 * t2RawLinear c)
    exact clean.trans (by field_simp [nn.ne']; ring_nf; exact le_rfl)
  let t := (c - 117 / 50) / (49 / 20 - 117 / 50)
  have den : (0 : ℚ) < 49 / 20 - 117 / 50 := by norm_num
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) den.le
  have t1 : t ≤ 1 := (div_le_one den).mpr (sub_le_sub_right hi _)
  have cl : c = (1 - t) * (117 / 50) + t * (49 / 20) := by dsimp [t]; field_simp [den.ne']; ring
  have aff : t2Objective c = (1 - t) * t2Objective (117 / 50) + t * t2Objective (49 / 20) := by
    rw [cl]; unfold t2Objective t2RawLinear; ring
  have sec : (1 - t) * t2Quotient (117 / 50) + t * t2Quotient (49 / 20) ≤ t2Quotient c :=
    B6402ProfileSecant.vquotLbQ_ge_secant 171601843 2 50 8 (by decide) lo hi (by norm_num)
  have objLt : t2Objective c < t2Quotient c := by
    rw [aff]
    exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
  unfold t2Objective at objLt
  linarith only [objLt, un]

private def t2Loss : ℕ :=
  varsKerDExact wY 171601843 8 * (171601843 / (wY - 1)) + N * rankKerD 60 8 * (277 + 8 + 2 * 60)

private theorem t2Loss_ok :
    (t2Loss : ℚ) ≤ ((1 : ℚ) / 10000) * N * 2500 * 100000000 := by
  decide +kernel

private theorem t2_fee (k T H : ℕ) (ht : H ≤ T) (hh : H ≤ 277) :
    localSize (mult 50 2 6 k) 8 1 T - localSize (mult 50 2 6 k - k) 6 1 (T - H) ≤
      (t2RankFee k : ℤ) * (T + 1) + (rankKerD 60 8 : ℤ) * ((277 + 8 + 2 * 60 : ℕ) : ℤ) := by
  let μ := mult 50 2 6 k
  let a := rankKerD (μ - k) 6
  have μmax : μ ≤ 60 := mult_le 50 2 6 k (by decide)
  have hA : a ≤ rankKerD 60 8 :=
    ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
      (rankKerD_mono_left _ μmax)
  have L := local_cost (μ - k) 6
  have LL : localMoment (μ - k) 6 + a * H ≤ rankKerD 60 8 * (277 + 8 + 2 * 60) := by
    have h₁ : 6 + 2 * (μ - k) + H ≤ 277 + 8 + 2 * 60 := by omega
    have h₂ := Nat.mul_le_mul hA h₁
    rw [Nat.mul_add] at h₂
    exact (Nat.add_le_add_right L _).trans h₂
  have rf : (t2RankFee k : ℤ) = (rankKerD μ 8 : ℤ) - a := by
    rw [t2RankFee_eq]
    exact Nat.cast_sub ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
  have LC : (localMoment (μ - k) 6 : ℤ) + a * H ≤ (rankKerD 60 8 : ℤ) * ((277 + 8 + 2 * 60 : ℕ) : ℤ) := by
    exact_mod_cast LL
  have nn : (0 : ℤ) ≤ localMoment μ 8 := Int.natCast_nonneg _
  change localSize μ 8 1 T - localSize (μ - k) 6 1 (T - H) ≤ _
  unfold localSize
  rw [rf, Nat.cast_sub ht]
  dsimp only [a] at LC ⊢
  simp only [Nat.cast_one, one_mul]
  nlinarith only [LC, nn]

def t2Degree : ℕ := (2 * 171601843 + 8 * (2569009 - 2 * (wY - 1))) / wY
def t2Height : ℕ := 2 * 100000000 + 8 * 277

theorem t2Priced :
    max (t2Height : ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height) ≤ 1000000000000000000 ∧
    t2Degree ≤ 99950 ∧ t2Height < 2 ^ 192 := by
  decide +kernel

theorem from_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 277)
    (S : Finset I) (lo : (117 : ℚ) / 50 ≤ (f.WF : ℚ) / wY) (hi : (f.WF : ℚ) / wY ≤ 49 / 20)
    (geom : T2Profile f.k S ((f.WF : ℚ) / wY)) :
    ∃ R : BiPoly (Polynomial K), R ≠ 0 ∧ R.natDegree ≤ t2Degree ∧
      (∀ j a, ((R.coeff j).coeff a).natDegree ≤ t2Height) ∧
      ∀ (z : K) (P : K[X]) (U : Finset I), P.natDegree ≤ wY → A ≤ U.card →
        (∀ i ∈ U, P.eval (BinaryIRSProfile.domain i) = u₀ i + z * u₁ i) →
        evalContact (evalZContact f.F z) P = 0 → triEval (f.F.coeff 1) z P ≠ 0 →
        triEval R z P = 0 := by
  have pos : (0 : ℚ) < wY := by decide
  have wfQ : (f.WF : ℚ) ≤ 2569009 := by
    have h := mul_le_mul_of_nonneg_right hi pos.le
    rw [div_mul_cancel₀ _ pos.ne'] at h
    exact h.trans (by norm_num [wY])
  have wf : f.WF ≤ 2569009 := by exact_mod_cast wfQ
  have ww : f.WF ≤ 171601843 := wf.trans (by decide)
  have n : Fintype.card I = N := by rw [BinaryIRSProfile.card_index]; rfl
  have span := t2_spatial n f.k S ((f.WF : ℚ) / wY) lo hi geom
  have hQ := B6402ProfileSecant.vquotLbQ_le_exact 171601843 2 50 8 f.WF (by decide) ww
    (show (f.WF : ℚ) / wY * wY ≤ f.WF by rw [div_mul_cancel₀ _ pos.ne'])
  have hs : (1 : ℚ) / 10000 + (∑ i, (t2RankFee (f.k i) : ℚ)) / ((N : ℚ) * 2500) <
      ((varsKerDExact wY 171601843 8 : ℚ) - varsKerDExact wY (171601843 - f.WF) 6) / ((N : ℚ) * 2500) := by
    change _ ≤ ((varsKerDExact wY 171601843 8 : ℚ) - varsKerDExact wY (171601843 - f.WF) 6) / ((N : ℚ) * 50 * 50) at hQ
    rw [show (N : ℚ) * 50 * 50 = (N : ℚ) * 2500 by ring] at hQ
    exact span.trans_le hQ
  have ht : mixed 1 f.F ≤ 100000000 := seed.trans (by decide)
  have budget :
      (∑ i, (localSize (mult 50 2 6 (f.k i)) 8 1 100000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 6 1 (100000000 - mixed 1 f.F))) <
      sourceSize wY 171601843 8 1 100000000 - sourceSize wY (171601843 - f.WF) 6 1 (100000000 - mixed 1 f.F) := by
    let H := mixed 1 f.F
    let V : ℤ := (varsKerDExact wY 171601843 8 : ℤ) - varsKerDExact wY (171601843 - f.WF) 6
    have lc : (∑ i, (localSize (mult 50 2 6 (f.k i)) 8 1 100000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 6 1 (100000000 - H))) ≤
        (∑ i, (t2RankFee (f.k i) : ℤ)) * (100000000 + 1) + (N : ℤ) * (rankKerD 60 8 : ℤ) * ((277 + 8 + 2 * 60 : ℕ) : ℤ) := by
      have each := Finset.sum_le_sum (s := Finset.univ) (fun i _ => t2_fee (f.k i) 100000000 H ht seed)
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, n, nsmul_eq_mul] at each
      exact each
    have localQ : (∑ i, ((localSize (mult 50 2 6 (f.k i)) 8 1 100000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 6 1 (100000000 - H) : ℤ) : ℚ)) ≤
        (∑ i, (t2RankFee (f.k i) : ℚ)) * (100000000 + 1) +
        (N : ℚ) * (rankKerD 60 8 : ℚ) * ((277 + 8 + 2 * 60 : ℕ) : ℚ) := by
      have hq := (Int.cast_le (R := ℚ)).mpr lc
      push_cast at hq ⊢; nlinarith only [hq]
    have gc : (gMoment wY 171601843 8 : ℚ) ≤ (varsKerDExact wY 171601843 8 : ℚ) * (171601843 / (wY - 1) : ℕ) := by
      exact_mod_cast global_cost 171601843 8
    have cof : (varsKerDExact wY (171601843 - f.WF) 6 : ℚ) * ((100000000 : ℚ) - H + 1) ≤
        (varsKerDExact wY (171601843 - f.WF) 6 : ℚ) * (100000000 + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hH : (0 : ℚ) ≤ H := by positivity
      linarith
    have cm : (0 : ℚ) ≤ (gMoment wY (171601843 - f.WF) 6 : ℚ) := by positivity
    have slack : (t2Loss : ℚ) < ((1 : ℚ) / 10000) * N * 2500 * (100000000 + 1) := by
      have hpos : (0 : ℚ) < ((1 : ℚ) / 10000) * N * 2500 := by norm_num [N]
      linarith only [t2Loss_ok, hpos]
    have lossOK : (varsKerDExact wY 171601843 8 : ℚ) * (171601843 / (wY - 1) : ℕ) +
        (N : ℚ) * (rankKerD 60 8 : ℚ) * ((277 + 8 + 2 * 60 : ℕ) : ℚ) = (t2Loss : ℚ) := by
      unfold t2Loss; push_cast; rfl
    have strict : ((1 : ℚ) / 10000) * N * 2500 * (100000000 + 1) +
        (∑ i, (t2RankFee (f.k i) : ℚ)) * (100000000 + 1) < (V : ℚ) * (100000000 + 1) := by
      have nm : (0 : ℚ) < (N : ℚ) * 2500 := by norm_num [N]
      have step := mul_lt_mul_of_pos_left hs nm
      rw [mul_add, mul_div_cancel₀ _ nm.ne', mul_div_cancel₀ _ nm.ne'] at step
      have tp : (0 : ℚ) < 100000000 + 1 := by positivity
      have fin := mul_lt_mul_of_pos_right step tp
      dsimp only [V]; push_cast at fin ⊢; nlinarith only [fin]
    have sc : ((sourceSize wY 171601843 8 1 100000000 -
        sourceSize wY (171601843 - f.WF) 6 1 (100000000 - H) : ℤ) : ℚ) =
        (varsKerDExact wY 171601843 8 : ℚ) * (100000000 + 1) - gMoment wY 171601843 8 -
        ((varsKerDExact wY (171601843 - f.WF) 6 : ℚ) * ((100000000 : ℚ) - H + 1) -
          gMoment wY (171601843 - f.WF) 6) := by
      unfold sourceSize
      have ht' : H ≤ 100000000 := ht
      push_cast [Nat.cast_sub ht']
      ring
    apply (Int.cast_lt (R := ℚ)).mp
    rw [sc]
    push_cast at localQ ⊢
    dsimp only [V] at strict; push_cast at strict
    nlinarith only [strict, slack, lossOK, localQ, gc, cof, cm]
  have cg : 171601843 / (wY - 1) ≤ 100000000 - mixed 1 f.F + 1 := by
    have hcap : 277 + 171601843 / (wY - 1) ≤ 100000000 := by decide
    omega
  have cl : 8 + 2 * (50 + (6 - 1) * 2) ≤ 100000000 - mixed 1 f.F + 1 := by omega
  exact B6410WeightedQuadratic.resultant_bound f 50 8 2 6 171601843 100000000 2569009 (by decide) (by decide)
    wf (by decide) seed ht cg cl budget (by decide)

theorem labels_of_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 277)
    (fits : Finset I) (lo : (117 : ℚ) / 50 ≤ (f.WF : ℚ) / wY) (hi : (f.WF : ℚ) / wY ≤ 49 / 20)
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

end T2a

namespace T2b

def t2RankFee (k : ℕ) : ℕ :=
  rankKerDFast (mult 50 2 6 k) 8 - rankKerDFast (mult 50 2 6 k - k) 6

theorem t2RankFee_eq (k : ℕ) :
    t2RankFee k = rankKerD (mult 50 2 6 k) 8 - rankKerD (mult 50 2 6 k - k) 6 := by
  simp only [t2RankFee, rankKerDFast_eq]

private theorem t2_fee_constant (k : ℕ) (h : 50 ≤ k) : t2RankFee k = rankKerD 48 8 := by
  rw [t2RankFee_eq]
  unfold mult
  rw [if_neg (by omega), Nat.min_eq_right (by omega), Nat.sub_self, zero_mul, add_zero,
    Nat.sub_eq_zero_of_le (by omega : 50 - 2 ≤ k)]
  have h0 : rankKerD 0 6 = 0 := by decide
  rw [h0, Nat.sub_zero]

def t2Rhs (k : ℕ) (hit : Bool) : ℕ :=
  0 * fit hit (2 * k - 1) + 7234444 * (2 * k - 1 - 1)

def t2Point (k : ℕ) (hit : Bool) : Prop :=
  100000000 * t2RankFee k + 2500 * fit hit 0 ≤ 675600040000 + 2500 * t2Rhs k hit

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
  -(0 : ℚ) * A + 0 * ((c - 1) * wY + 1) + 7234444 * ((c - 2) * wY + 1)

def t2Objective (c : ℚ) : ℚ :=
  (1 : ℚ) / 10000 + (675600040000 : ℚ) / (2500 * 100000000) +
    t2RawLinear c / ((N : ℚ) * 100000000)

def t2Quotient (c : ℚ) : ℚ := B6402ProfileSecant.vquotLbQ 171423585 2 50 8 c

private theorem t2Endpoints_ok :
    t2Objective (49 / 20) < t2Quotient (49 / 20) ∧ t2Objective (507 / 200) < t2Quotient (507 / 200) := by
  decide +kernel

private theorem t2_spatial {E : Type*} [Fintype E] [DecidableEq E] (n : Fintype.card E = N)
    (k : E → ℕ) (S : Finset E) (c : ℚ) (lo : (49 : ℚ) / 20 ≤ c) (hi : c ≤ 507 / 200)
    (h : T2Profile k S c) :
    (1 : ℚ) / 10000 + (∑ i, (t2RankFee (k i) : ℚ)) / ((N : ℚ) * 2500) < t2Quotient c := by
  classical
  let u (i : E) := t2Rhs (k i) (decide (i ∈ S))
  have pt := Finset.sum_le_sum (s := Finset.univ) (fun (i : E) _ => t2_point_sound (k i) (decide (i ∈ S)))
  change (∑ i, (100000000 * t2RankFee (k i) + 2500 * fit (decide (i ∈ S)) 0)) ≤
    (∑ i, (675600040000 + 2500 * u i)) at pt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fit_eq, Finset.sum_const, Finset.card_univ, n,
    nsmul_eq_mul, Nat.cast_id] at pt
  have pq : (100000000 : ℚ) * (∑ i, (t2RankFee (k i) : ℚ)) + 2500 * (S.card : ℚ) * 0 ≤
      (N : ℚ) * 675600040000 + 2500 * (∑ i, (u i : ℚ)) := by
    exact_mod_cast (show 100000000 * (∑ i, t2RankFee (k i)) + 2500 * S.card * 0 ≤
      N * 675600040000 + 2500 * (∑ i, u i) by simpa only [mul_assoc] using pt)
  have expr : (∑ i, u i) =
      0 * (∑ i ∈ S, (2 * k i - 1)) + 7234444 * (∑ i, (2 * k i - 1 - 1)) := by
    dsimp only [u, t2Rhs]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fit_eq]
  have eq := congrArg (fun m : ℕ => (m : ℚ)) expr
  push_cast at eq
  have lin : (∑ i, (u i : ℚ)) - (S.card : ℚ) * 0 ≤ t2RawLinear c := by
    rw [eq]; unfold t2RawLinear
    have count : (A : ℚ) ≤ S.card := by exact_mod_cast h.many
    have h0 := mul_le_mul_of_nonneg_right count (by norm_num : (0 : ℚ) ≤ 0)
    have h1 := mul_le_mul_of_nonneg_left h.f1Fit (by norm_num : (0 : ℚ) ≤ 0)
    have h2 := mul_le_mul_of_nonneg_left h.lc1Lead (by positivity : (0 : ℚ) ≤ 7234444)
    linarith only [h0, h1, h2]
  have un : (∑ i, (t2RankFee (k i) : ℚ)) / ((N : ℚ) * 2500) ≤
      (675600040000 : ℚ) / (2500 * 100000000) + t2RawLinear c / ((N : ℚ) * 100000000) := by
    have raw : (100000000 : ℚ) * (∑ i, (t2RankFee (k i) : ℚ)) ≤
        (N : ℚ) * 675600040000 + 2500 * t2RawLinear c := by linarith only [pq, lin]
    have nn : (0 : ℚ) < N := by decide
    apply (div_le_iff₀ (by positivity)).mpr
    have clean := (le_div_iff₀ (by positivity : (0 : ℚ) < 100000000)).mpr (by linarith only [raw] :
      (∑ i, (t2RankFee (k i) : ℚ)) * 100000000 ≤ (N : ℚ) * 675600040000 + 2500 * t2RawLinear c)
    exact clean.trans (by field_simp [nn.ne']; ring_nf; exact le_rfl)
  let t := (c - 49 / 20) / (507 / 200 - 49 / 20)
  have den : (0 : ℚ) < 507 / 200 - 49 / 20 := by norm_num
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) den.le
  have t1 : t ≤ 1 := (div_le_one den).mpr (sub_le_sub_right hi _)
  have cl : c = (1 - t) * (49 / 20) + t * (507 / 200) := by dsimp [t]; field_simp [den.ne']; ring
  have aff : t2Objective c = (1 - t) * t2Objective (49 / 20) + t * t2Objective (507 / 200) := by
    rw [cl]; unfold t2Objective t2RawLinear; ring
  have sec : (1 - t) * t2Quotient (49 / 20) + t * t2Quotient (507 / 200) ≤ t2Quotient c :=
    B6402ProfileSecant.vquotLbQ_ge_secant 171423585 2 50 8 (by decide) lo hi (by norm_num)
  have objLt : t2Objective c < t2Quotient c := by
    rw [aff]
    exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
  unfold t2Objective at objLt
  linarith only [objLt, un]

private def t2Loss : ℕ :=
  varsKerDExact wY 171423585 8 * (171423585 / (wY - 1)) + N * rankKerD 60 8 * (277 + 8 + 2 * 60)

private theorem t2Loss_ok :
    (t2Loss : ℚ) ≤ ((1 : ℚ) / 10000) * N * 2500 * 100000000 := by
  decide +kernel

private theorem t2_fee (k T H : ℕ) (ht : H ≤ T) (hh : H ≤ 277) :
    localSize (mult 50 2 6 k) 8 1 T - localSize (mult 50 2 6 k - k) 6 1 (T - H) ≤
      (t2RankFee k : ℤ) * (T + 1) + (rankKerD 60 8 : ℤ) * ((277 + 8 + 2 * 60 : ℕ) : ℤ) := by
  let μ := mult 50 2 6 k
  let a := rankKerD (μ - k) 6
  have μmax : μ ≤ 60 := mult_le 50 2 6 k (by decide)
  have hA : a ≤ rankKerD 60 8 :=
    ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
      (rankKerD_mono_left _ μmax)
  have L := local_cost (μ - k) 6
  have LL : localMoment (μ - k) 6 + a * H ≤ rankKerD 60 8 * (277 + 8 + 2 * 60) := by
    have h₁ : 6 + 2 * (μ - k) + H ≤ 277 + 8 + 2 * 60 := by omega
    have h₂ := Nat.mul_le_mul hA h₁
    rw [Nat.mul_add] at h₂
    exact (Nat.add_le_add_right L _).trans h₂
  have rf : (t2RankFee k : ℤ) = (rankKerD μ 8 : ℤ) - a := by
    rw [t2RankFee_eq]
    exact Nat.cast_sub ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
  have LC : (localMoment (μ - k) 6 : ℤ) + a * H ≤ (rankKerD 60 8 : ℤ) * ((277 + 8 + 2 * 60 : ℕ) : ℤ) := by
    exact_mod_cast LL
  have nn : (0 : ℤ) ≤ localMoment μ 8 := Int.natCast_nonneg _
  change localSize μ 8 1 T - localSize (μ - k) 6 1 (T - H) ≤ _
  unfold localSize
  rw [rf, Nat.cast_sub ht]
  dsimp only [a] at LC ⊢
  simp only [Nat.cast_one, one_mul]
  nlinarith only [LC, nn]

def t2Degree : ℕ := (2 * 171423585 + 8 * (2658138 - 2 * (wY - 1))) / wY
def t2Height : ℕ := 2 * 100000000 + 8 * 277

theorem t2Priced :
    max (t2Height : ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height) ≤ 1000000000000000000 ∧
    t2Degree ≤ 99950 ∧ t2Height < 2 ^ 192 := by
  decide +kernel

theorem from_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 277)
    (S : Finset I) (lo : (49 : ℚ) / 20 ≤ (f.WF : ℚ) / wY) (hi : (f.WF : ℚ) / wY ≤ 507 / 200)
    (geom : T2Profile f.k S ((f.WF : ℚ) / wY)) :
    ∃ R : BiPoly (Polynomial K), R ≠ 0 ∧ R.natDegree ≤ t2Degree ∧
      (∀ j a, ((R.coeff j).coeff a).natDegree ≤ t2Height) ∧
      ∀ (z : K) (P : K[X]) (U : Finset I), P.natDegree ≤ wY → A ≤ U.card →
        (∀ i ∈ U, P.eval (BinaryIRSProfile.domain i) = u₀ i + z * u₁ i) →
        evalContact (evalZContact f.F z) P = 0 → triEval (f.F.coeff 1) z P ≠ 0 →
        triEval R z P = 0 := by
  have pos : (0 : ℚ) < wY := by decide
  have wfQ : (f.WF : ℚ) ≤ 2658138 := by
    have h := mul_le_mul_of_nonneg_right hi pos.le
    rw [div_mul_cancel₀ _ pos.ne'] at h
    exact h.trans (by norm_num [wY])
  have wf : f.WF ≤ 2658138 := by exact_mod_cast wfQ
  have ww : f.WF ≤ 171423585 := wf.trans (by decide)
  have n : Fintype.card I = N := by rw [BinaryIRSProfile.card_index]; rfl
  have span := t2_spatial n f.k S ((f.WF : ℚ) / wY) lo hi geom
  have hQ := B6402ProfileSecant.vquotLbQ_le_exact 171423585 2 50 8 f.WF (by decide) ww
    (show (f.WF : ℚ) / wY * wY ≤ f.WF by rw [div_mul_cancel₀ _ pos.ne'])
  have hs : (1 : ℚ) / 10000 + (∑ i, (t2RankFee (f.k i) : ℚ)) / ((N : ℚ) * 2500) <
      ((varsKerDExact wY 171423585 8 : ℚ) - varsKerDExact wY (171423585 - f.WF) 6) / ((N : ℚ) * 2500) := by
    change _ ≤ ((varsKerDExact wY 171423585 8 : ℚ) - varsKerDExact wY (171423585 - f.WF) 6) / ((N : ℚ) * 50 * 50) at hQ
    rw [show (N : ℚ) * 50 * 50 = (N : ℚ) * 2500 by ring] at hQ
    exact span.trans_le hQ
  have ht : mixed 1 f.F ≤ 100000000 := seed.trans (by decide)
  have budget :
      (∑ i, (localSize (mult 50 2 6 (f.k i)) 8 1 100000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 6 1 (100000000 - mixed 1 f.F))) <
      sourceSize wY 171423585 8 1 100000000 - sourceSize wY (171423585 - f.WF) 6 1 (100000000 - mixed 1 f.F) := by
    let H := mixed 1 f.F
    let V : ℤ := (varsKerDExact wY 171423585 8 : ℤ) - varsKerDExact wY (171423585 - f.WF) 6
    have lc : (∑ i, (localSize (mult 50 2 6 (f.k i)) 8 1 100000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 6 1 (100000000 - H))) ≤
        (∑ i, (t2RankFee (f.k i) : ℤ)) * (100000000 + 1) + (N : ℤ) * (rankKerD 60 8 : ℤ) * ((277 + 8 + 2 * 60 : ℕ) : ℤ) := by
      have each := Finset.sum_le_sum (s := Finset.univ) (fun i _ => t2_fee (f.k i) 100000000 H ht seed)
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, n, nsmul_eq_mul] at each
      exact each
    have localQ : (∑ i, ((localSize (mult 50 2 6 (f.k i)) 8 1 100000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 6 1 (100000000 - H) : ℤ) : ℚ)) ≤
        (∑ i, (t2RankFee (f.k i) : ℚ)) * (100000000 + 1) +
        (N : ℚ) * (rankKerD 60 8 : ℚ) * ((277 + 8 + 2 * 60 : ℕ) : ℚ) := by
      have hq := (Int.cast_le (R := ℚ)).mpr lc
      push_cast at hq ⊢; nlinarith only [hq]
    have gc : (gMoment wY 171423585 8 : ℚ) ≤ (varsKerDExact wY 171423585 8 : ℚ) * (171423585 / (wY - 1) : ℕ) := by
      exact_mod_cast global_cost 171423585 8
    have cof : (varsKerDExact wY (171423585 - f.WF) 6 : ℚ) * ((100000000 : ℚ) - H + 1) ≤
        (varsKerDExact wY (171423585 - f.WF) 6 : ℚ) * (100000000 + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hH : (0 : ℚ) ≤ H := by positivity
      linarith
    have cm : (0 : ℚ) ≤ (gMoment wY (171423585 - f.WF) 6 : ℚ) := by positivity
    have slack : (t2Loss : ℚ) < ((1 : ℚ) / 10000) * N * 2500 * (100000000 + 1) := by
      have hpos : (0 : ℚ) < ((1 : ℚ) / 10000) * N * 2500 := by norm_num [N]
      linarith only [t2Loss_ok, hpos]
    have lossOK : (varsKerDExact wY 171423585 8 : ℚ) * (171423585 / (wY - 1) : ℕ) +
        (N : ℚ) * (rankKerD 60 8 : ℚ) * ((277 + 8 + 2 * 60 : ℕ) : ℚ) = (t2Loss : ℚ) := by
      unfold t2Loss; push_cast; rfl
    have strict : ((1 : ℚ) / 10000) * N * 2500 * (100000000 + 1) +
        (∑ i, (t2RankFee (f.k i) : ℚ)) * (100000000 + 1) < (V : ℚ) * (100000000 + 1) := by
      have nm : (0 : ℚ) < (N : ℚ) * 2500 := by norm_num [N]
      have step := mul_lt_mul_of_pos_left hs nm
      rw [mul_add, mul_div_cancel₀ _ nm.ne', mul_div_cancel₀ _ nm.ne'] at step
      have tp : (0 : ℚ) < 100000000 + 1 := by positivity
      have fin := mul_lt_mul_of_pos_right step tp
      dsimp only [V]; push_cast at fin ⊢; nlinarith only [fin]
    have sc : ((sourceSize wY 171423585 8 1 100000000 -
        sourceSize wY (171423585 - f.WF) 6 1 (100000000 - H) : ℤ) : ℚ) =
        (varsKerDExact wY 171423585 8 : ℚ) * (100000000 + 1) - gMoment wY 171423585 8 -
        ((varsKerDExact wY (171423585 - f.WF) 6 : ℚ) * ((100000000 : ℚ) - H + 1) -
          gMoment wY (171423585 - f.WF) 6) := by
      unfold sourceSize
      have ht' : H ≤ 100000000 := ht
      push_cast [Nat.cast_sub ht']
      ring
    apply (Int.cast_lt (R := ℚ)).mp
    rw [sc]
    push_cast at localQ ⊢
    dsimp only [V] at strict; push_cast at strict
    nlinarith only [strict, slack, lossOK, localQ, gc, cof, cm]
  have cg : 171423585 / (wY - 1) ≤ 100000000 - mixed 1 f.F + 1 := by
    have hcap : 277 + 171423585 / (wY - 1) ≤ 100000000 := by decide
    omega
  have cl : 8 + 2 * (50 + (6 - 1) * 2) ≤ 100000000 - mixed 1 f.F + 1 := by omega
  exact B6410WeightedQuadratic.resultant_bound f 50 8 2 6 171423585 100000000 2658138 (by decide) (by decide)
    wf (by decide) seed ht cg cl budget (by decide)

theorem labels_of_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 277)
    (fits : Finset I) (lo : (49 : ℚ) / 20 ≤ (f.WF : ℚ) / wY) (hi : (f.WF : ℚ) / wY ≤ 507 / 200)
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

end T2b

namespace T2c

def t2RankFee (k : ℕ) : ℕ :=
  rankKerDFast (mult 50 2 6 k) 8 - rankKerDFast (mult 50 2 6 k - k) 6

theorem t2RankFee_eq (k : ℕ) :
    t2RankFee k = rankKerD (mult 50 2 6 k) 8 - rankKerD (mult 50 2 6 k - k) 6 := by
  simp only [t2RankFee, rankKerDFast_eq]

private theorem t2_fee_constant (k : ℕ) (h : 50 ≤ k) : t2RankFee k = rankKerD 48 8 := by
  rw [t2RankFee_eq]
  unfold mult
  rw [if_neg (by omega), Nat.min_eq_right (by omega), Nat.sub_self, zero_mul, add_zero,
    Nat.sub_eq_zero_of_le (by omega : 50 - 2 ≤ k)]
  have h0 : rankKerD 0 6 = 0 := by decide
  rw [h0, Nat.sub_zero]

def t2Rhs (k : ℕ) (hit : Bool) : ℕ :=
  0 * fit hit (2 * k - 1) + 7234444 * (2 * k - 1 - 1)

def t2Point (k : ℕ) (hit : Bool) : Prop :=
  100000000 * t2RankFee k + 2500 * fit hit 0 ≤ 675600040000 + 2500 * t2Rhs k hit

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
  -(0 : ℚ) * A + 0 * ((c - 1) * wY + 1) + 7234444 * ((c - 2) * wY + 1)

def t2Objective (c : ℚ) : ℚ :=
  (1 : ℚ) / 10000 + (675600040000 : ℚ) / (2500 * 100000000) +
    t2RawLinear c / ((N : ℚ) * 100000000)

def t2Quotient (c : ℚ) : ℚ := B6402ProfileSecant.vquotLbQ 171245327 2 50 8 c

private theorem t2Endpoints_ok :
    t2Objective (507 / 200) < t2Quotient (507 / 200) ∧ t2Objective (131 / 50) < t2Quotient (131 / 50) := by
  decide +kernel

private theorem t2_spatial {E : Type*} [Fintype E] [DecidableEq E] (n : Fintype.card E = N)
    (k : E → ℕ) (S : Finset E) (c : ℚ) (lo : (507 : ℚ) / 200 ≤ c) (hi : c ≤ 131 / 50)
    (h : T2Profile k S c) :
    (1 : ℚ) / 10000 + (∑ i, (t2RankFee (k i) : ℚ)) / ((N : ℚ) * 2500) < t2Quotient c := by
  classical
  let u (i : E) := t2Rhs (k i) (decide (i ∈ S))
  have pt := Finset.sum_le_sum (s := Finset.univ) (fun (i : E) _ => t2_point_sound (k i) (decide (i ∈ S)))
  change (∑ i, (100000000 * t2RankFee (k i) + 2500 * fit (decide (i ∈ S)) 0)) ≤
    (∑ i, (675600040000 + 2500 * u i)) at pt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fit_eq, Finset.sum_const, Finset.card_univ, n,
    nsmul_eq_mul, Nat.cast_id] at pt
  have pq : (100000000 : ℚ) * (∑ i, (t2RankFee (k i) : ℚ)) + 2500 * (S.card : ℚ) * 0 ≤
      (N : ℚ) * 675600040000 + 2500 * (∑ i, (u i : ℚ)) := by
    exact_mod_cast (show 100000000 * (∑ i, t2RankFee (k i)) + 2500 * S.card * 0 ≤
      N * 675600040000 + 2500 * (∑ i, u i) by simpa only [mul_assoc] using pt)
  have expr : (∑ i, u i) =
      0 * (∑ i ∈ S, (2 * k i - 1)) + 7234444 * (∑ i, (2 * k i - 1 - 1)) := by
    dsimp only [u, t2Rhs]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fit_eq]
  have eq := congrArg (fun m : ℕ => (m : ℚ)) expr
  push_cast at eq
  have lin : (∑ i, (u i : ℚ)) - (S.card : ℚ) * 0 ≤ t2RawLinear c := by
    rw [eq]; unfold t2RawLinear
    have count : (A : ℚ) ≤ S.card := by exact_mod_cast h.many
    have h0 := mul_le_mul_of_nonneg_right count (by norm_num : (0 : ℚ) ≤ 0)
    have h1 := mul_le_mul_of_nonneg_left h.f1Fit (by norm_num : (0 : ℚ) ≤ 0)
    have h2 := mul_le_mul_of_nonneg_left h.lc1Lead (by positivity : (0 : ℚ) ≤ 7234444)
    linarith only [h0, h1, h2]
  have un : (∑ i, (t2RankFee (k i) : ℚ)) / ((N : ℚ) * 2500) ≤
      (675600040000 : ℚ) / (2500 * 100000000) + t2RawLinear c / ((N : ℚ) * 100000000) := by
    have raw : (100000000 : ℚ) * (∑ i, (t2RankFee (k i) : ℚ)) ≤
        (N : ℚ) * 675600040000 + 2500 * t2RawLinear c := by linarith only [pq, lin]
    have nn : (0 : ℚ) < N := by decide
    apply (div_le_iff₀ (by positivity)).mpr
    have clean := (le_div_iff₀ (by positivity : (0 : ℚ) < 100000000)).mpr (by linarith only [raw] :
      (∑ i, (t2RankFee (k i) : ℚ)) * 100000000 ≤ (N : ℚ) * 675600040000 + 2500 * t2RawLinear c)
    exact clean.trans (by field_simp [nn.ne']; ring_nf; exact le_rfl)
  let t := (c - 507 / 200) / (131 / 50 - 507 / 200)
  have den : (0 : ℚ) < 131 / 50 - 507 / 200 := by norm_num
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) den.le
  have t1 : t ≤ 1 := (div_le_one den).mpr (sub_le_sub_right hi _)
  have cl : c = (1 - t) * (507 / 200) + t * (131 / 50) := by dsimp [t]; field_simp [den.ne']; ring
  have aff : t2Objective c = (1 - t) * t2Objective (507 / 200) + t * t2Objective (131 / 50) := by
    rw [cl]; unfold t2Objective t2RawLinear; ring
  have sec : (1 - t) * t2Quotient (507 / 200) + t * t2Quotient (131 / 50) ≤ t2Quotient c :=
    B6402ProfileSecant.vquotLbQ_ge_secant 171245327 2 50 8 (by decide) lo hi (by norm_num)
  have objLt : t2Objective c < t2Quotient c := by
    rw [aff]
    exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
  unfold t2Objective at objLt
  linarith only [objLt, un]

private def t2Loss : ℕ :=
  varsKerDExact wY 171245327 8 * (171245327 / (wY - 1)) + N * rankKerD 60 8 * (277 + 8 + 2 * 60)

private theorem t2Loss_ok :
    (t2Loss : ℚ) ≤ ((1 : ℚ) / 10000) * N * 2500 * 100000000 := by
  decide +kernel

private theorem t2_fee (k T H : ℕ) (ht : H ≤ T) (hh : H ≤ 277) :
    localSize (mult 50 2 6 k) 8 1 T - localSize (mult 50 2 6 k - k) 6 1 (T - H) ≤
      (t2RankFee k : ℤ) * (T + 1) + (rankKerD 60 8 : ℤ) * ((277 + 8 + 2 * 60 : ℕ) : ℤ) := by
  let μ := mult 50 2 6 k
  let a := rankKerD (μ - k) 6
  have μmax : μ ≤ 60 := mult_le 50 2 6 k (by decide)
  have hA : a ≤ rankKerD 60 8 :=
    ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
      (rankKerD_mono_left _ μmax)
  have L := local_cost (μ - k) 6
  have LL : localMoment (μ - k) 6 + a * H ≤ rankKerD 60 8 * (277 + 8 + 2 * 60) := by
    have h₁ : 6 + 2 * (μ - k) + H ≤ 277 + 8 + 2 * 60 := by omega
    have h₂ := Nat.mul_le_mul hA h₁
    rw [Nat.mul_add] at h₂
    exact (Nat.add_le_add_right L _).trans h₂
  have rf : (t2RankFee k : ℤ) = (rankKerD μ 8 : ℤ) - a := by
    rw [t2RankFee_eq]
    exact Nat.cast_sub ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
  have LC : (localMoment (μ - k) 6 : ℤ) + a * H ≤ (rankKerD 60 8 : ℤ) * ((277 + 8 + 2 * 60 : ℕ) : ℤ) := by
    exact_mod_cast LL
  have nn : (0 : ℤ) ≤ localMoment μ 8 := Int.natCast_nonneg _
  change localSize μ 8 1 T - localSize (μ - k) 6 1 (T - H) ≤ _
  unfold localSize
  rw [rf, Nat.cast_sub ht]
  dsimp only [a] at LC ⊢
  simp only [Nat.cast_one, one_mul]
  nlinarith only [LC, nn]

def t2Degree : ℕ := (2 * 171245327 + 8 * (2747267 - 2 * (wY - 1))) / wY
def t2Height : ℕ := 2 * 100000000 + 8 * 277

theorem t2Priced :
    max (t2Height : ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height) ≤ 1000000000000000000 ∧
    t2Degree ≤ 99950 ∧ t2Height < 2 ^ 192 := by
  decide +kernel

theorem from_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 277)
    (S : Finset I) (lo : (507 : ℚ) / 200 ≤ (f.WF : ℚ) / wY) (hi : (f.WF : ℚ) / wY ≤ 131 / 50)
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
  have ww : f.WF ≤ 171245327 := wf.trans (by decide)
  have n : Fintype.card I = N := by rw [BinaryIRSProfile.card_index]; rfl
  have span := t2_spatial n f.k S ((f.WF : ℚ) / wY) lo hi geom
  have hQ := B6402ProfileSecant.vquotLbQ_le_exact 171245327 2 50 8 f.WF (by decide) ww
    (show (f.WF : ℚ) / wY * wY ≤ f.WF by rw [div_mul_cancel₀ _ pos.ne'])
  have hs : (1 : ℚ) / 10000 + (∑ i, (t2RankFee (f.k i) : ℚ)) / ((N : ℚ) * 2500) <
      ((varsKerDExact wY 171245327 8 : ℚ) - varsKerDExact wY (171245327 - f.WF) 6) / ((N : ℚ) * 2500) := by
    change _ ≤ ((varsKerDExact wY 171245327 8 : ℚ) - varsKerDExact wY (171245327 - f.WF) 6) / ((N : ℚ) * 50 * 50) at hQ
    rw [show (N : ℚ) * 50 * 50 = (N : ℚ) * 2500 by ring] at hQ
    exact span.trans_le hQ
  have ht : mixed 1 f.F ≤ 100000000 := seed.trans (by decide)
  have budget :
      (∑ i, (localSize (mult 50 2 6 (f.k i)) 8 1 100000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 6 1 (100000000 - mixed 1 f.F))) <
      sourceSize wY 171245327 8 1 100000000 - sourceSize wY (171245327 - f.WF) 6 1 (100000000 - mixed 1 f.F) := by
    let H := mixed 1 f.F
    let V : ℤ := (varsKerDExact wY 171245327 8 : ℤ) - varsKerDExact wY (171245327 - f.WF) 6
    have lc : (∑ i, (localSize (mult 50 2 6 (f.k i)) 8 1 100000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 6 1 (100000000 - H))) ≤
        (∑ i, (t2RankFee (f.k i) : ℤ)) * (100000000 + 1) + (N : ℤ) * (rankKerD 60 8 : ℤ) * ((277 + 8 + 2 * 60 : ℕ) : ℤ) := by
      have each := Finset.sum_le_sum (s := Finset.univ) (fun i _ => t2_fee (f.k i) 100000000 H ht seed)
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, n, nsmul_eq_mul] at each
      exact each
    have localQ : (∑ i, ((localSize (mult 50 2 6 (f.k i)) 8 1 100000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 6 1 (100000000 - H) : ℤ) : ℚ)) ≤
        (∑ i, (t2RankFee (f.k i) : ℚ)) * (100000000 + 1) +
        (N : ℚ) * (rankKerD 60 8 : ℚ) * ((277 + 8 + 2 * 60 : ℕ) : ℚ) := by
      have hq := (Int.cast_le (R := ℚ)).mpr lc
      push_cast at hq ⊢; nlinarith only [hq]
    have gc : (gMoment wY 171245327 8 : ℚ) ≤ (varsKerDExact wY 171245327 8 : ℚ) * (171245327 / (wY - 1) : ℕ) := by
      exact_mod_cast global_cost 171245327 8
    have cof : (varsKerDExact wY (171245327 - f.WF) 6 : ℚ) * ((100000000 : ℚ) - H + 1) ≤
        (varsKerDExact wY (171245327 - f.WF) 6 : ℚ) * (100000000 + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hH : (0 : ℚ) ≤ H := by positivity
      linarith
    have cm : (0 : ℚ) ≤ (gMoment wY (171245327 - f.WF) 6 : ℚ) := by positivity
    have slack : (t2Loss : ℚ) < ((1 : ℚ) / 10000) * N * 2500 * (100000000 + 1) := by
      have hpos : (0 : ℚ) < ((1 : ℚ) / 10000) * N * 2500 := by norm_num [N]
      linarith only [t2Loss_ok, hpos]
    have lossOK : (varsKerDExact wY 171245327 8 : ℚ) * (171245327 / (wY - 1) : ℕ) +
        (N : ℚ) * (rankKerD 60 8 : ℚ) * ((277 + 8 + 2 * 60 : ℕ) : ℚ) = (t2Loss : ℚ) := by
      unfold t2Loss; push_cast; rfl
    have strict : ((1 : ℚ) / 10000) * N * 2500 * (100000000 + 1) +
        (∑ i, (t2RankFee (f.k i) : ℚ)) * (100000000 + 1) < (V : ℚ) * (100000000 + 1) := by
      have nm : (0 : ℚ) < (N : ℚ) * 2500 := by norm_num [N]
      have step := mul_lt_mul_of_pos_left hs nm
      rw [mul_add, mul_div_cancel₀ _ nm.ne', mul_div_cancel₀ _ nm.ne'] at step
      have tp : (0 : ℚ) < 100000000 + 1 := by positivity
      have fin := mul_lt_mul_of_pos_right step tp
      dsimp only [V]; push_cast at fin ⊢; nlinarith only [fin]
    have sc : ((sourceSize wY 171245327 8 1 100000000 -
        sourceSize wY (171245327 - f.WF) 6 1 (100000000 - H) : ℤ) : ℚ) =
        (varsKerDExact wY 171245327 8 : ℚ) * (100000000 + 1) - gMoment wY 171245327 8 -
        ((varsKerDExact wY (171245327 - f.WF) 6 : ℚ) * ((100000000 : ℚ) - H + 1) -
          gMoment wY (171245327 - f.WF) 6) := by
      unfold sourceSize
      have ht' : H ≤ 100000000 := ht
      push_cast [Nat.cast_sub ht']
      ring
    apply (Int.cast_lt (R := ℚ)).mp
    rw [sc]
    push_cast at localQ ⊢
    dsimp only [V] at strict; push_cast at strict
    nlinarith only [strict, slack, lossOK, localQ, gc, cof, cm]
  have cg : 171245327 / (wY - 1) ≤ 100000000 - mixed 1 f.F + 1 := by
    have hcap : 277 + 171245327 / (wY - 1) ≤ 100000000 := by decide
    omega
  have cl : 8 + 2 * (50 + (6 - 1) * 2) ≤ 100000000 - mixed 1 f.F + 1 := by omega
  exact B6410WeightedQuadratic.resultant_bound f 50 8 2 6 171245327 100000000 2747267 (by decide) (by decide)
    wf (by decide) seed ht cg cl budget (by decide)

theorem labels_of_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 277)
    (fits : Finset I) (lo : (507 : ℚ) / 200 ≤ (f.WF : ℚ) / wY) (hi : (f.WF : ℚ) / wY ≤ 131 / 50)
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

end T2c

namespace T2d

def t2RankFee (k : ℕ) : ℕ :=
  rankKerDFast (mult 50 2 6 k) 8 - rankKerDFast (mult 50 2 6 k - k) 6

theorem t2RankFee_eq (k : ℕ) :
    t2RankFee k = rankKerD (mult 50 2 6 k) 8 - rankKerD (mult 50 2 6 k - k) 6 := by
  simp only [t2RankFee, rankKerDFast_eq]

private theorem t2_fee_constant (k : ℕ) (h : 50 ≤ k) : t2RankFee k = rankKerD 48 8 := by
  rw [t2RankFee_eq]
  unfold mult
  rw [if_neg (by omega), Nat.min_eq_right (by omega), Nat.sub_self, zero_mul, add_zero,
    Nat.sub_eq_zero_of_le (by omega : 50 - 2 ≤ k)]
  have h0 : rankKerD 0 6 = 0 := by decide
  rw [h0, Nat.sub_zero]

def t2Rhs (k : ℕ) (hit : Bool) : ℕ :=
  0 * fit hit (2 * k - 1) + 7234444 * (2 * k - 1 - 1)

def t2Point (k : ℕ) (hit : Bool) : Prop :=
  100000000 * t2RankFee k + 2500 * fit hit 0 ≤ 675600040000 + 2500 * t2Rhs k hit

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
  -(0 : ℚ) * A + 0 * ((c - 1) * wY + 1) + 7234444 * ((c - 2) * wY + 1)

def t2Objective (c : ℚ) : ℚ :=
  (1 : ℚ) / 10000 + (675600040000 : ℚ) / (2500 * 100000000) +
    t2RawLinear c / ((N : ℚ) * 100000000)

def t2Quotient (c : ℚ) : ℚ := B6402ProfileSecant.vquotLbQ 171077555 2 50 8 c

private theorem t2Endpoints_ok :
    t2Objective (131 / 50) < t2Quotient (131 / 50) ∧ t2Objective (27 / 10) < t2Quotient (27 / 10) := by
  decide +kernel

private theorem t2_spatial {E : Type*} [Fintype E] [DecidableEq E] (n : Fintype.card E = N)
    (k : E → ℕ) (S : Finset E) (c : ℚ) (lo : (131 : ℚ) / 50 ≤ c) (hi : c ≤ 27 / 10)
    (h : T2Profile k S c) :
    (1 : ℚ) / 10000 + (∑ i, (t2RankFee (k i) : ℚ)) / ((N : ℚ) * 2500) < t2Quotient c := by
  classical
  let u (i : E) := t2Rhs (k i) (decide (i ∈ S))
  have pt := Finset.sum_le_sum (s := Finset.univ) (fun (i : E) _ => t2_point_sound (k i) (decide (i ∈ S)))
  change (∑ i, (100000000 * t2RankFee (k i) + 2500 * fit (decide (i ∈ S)) 0)) ≤
    (∑ i, (675600040000 + 2500 * u i)) at pt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fit_eq, Finset.sum_const, Finset.card_univ, n,
    nsmul_eq_mul, Nat.cast_id] at pt
  have pq : (100000000 : ℚ) * (∑ i, (t2RankFee (k i) : ℚ)) + 2500 * (S.card : ℚ) * 0 ≤
      (N : ℚ) * 675600040000 + 2500 * (∑ i, (u i : ℚ)) := by
    exact_mod_cast (show 100000000 * (∑ i, t2RankFee (k i)) + 2500 * S.card * 0 ≤
      N * 675600040000 + 2500 * (∑ i, u i) by simpa only [mul_assoc] using pt)
  have expr : (∑ i, u i) =
      0 * (∑ i ∈ S, (2 * k i - 1)) + 7234444 * (∑ i, (2 * k i - 1 - 1)) := by
    dsimp only [u, t2Rhs]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fit_eq]
  have eq := congrArg (fun m : ℕ => (m : ℚ)) expr
  push_cast at eq
  have lin : (∑ i, (u i : ℚ)) - (S.card : ℚ) * 0 ≤ t2RawLinear c := by
    rw [eq]; unfold t2RawLinear
    have count : (A : ℚ) ≤ S.card := by exact_mod_cast h.many
    have h0 := mul_le_mul_of_nonneg_right count (by norm_num : (0 : ℚ) ≤ 0)
    have h1 := mul_le_mul_of_nonneg_left h.f1Fit (by norm_num : (0 : ℚ) ≤ 0)
    have h2 := mul_le_mul_of_nonneg_left h.lc1Lead (by positivity : (0 : ℚ) ≤ 7234444)
    linarith only [h0, h1, h2]
  have un : (∑ i, (t2RankFee (k i) : ℚ)) / ((N : ℚ) * 2500) ≤
      (675600040000 : ℚ) / (2500 * 100000000) + t2RawLinear c / ((N : ℚ) * 100000000) := by
    have raw : (100000000 : ℚ) * (∑ i, (t2RankFee (k i) : ℚ)) ≤
        (N : ℚ) * 675600040000 + 2500 * t2RawLinear c := by linarith only [pq, lin]
    have nn : (0 : ℚ) < N := by decide
    apply (div_le_iff₀ (by positivity)).mpr
    have clean := (le_div_iff₀ (by positivity : (0 : ℚ) < 100000000)).mpr (by linarith only [raw] :
      (∑ i, (t2RankFee (k i) : ℚ)) * 100000000 ≤ (N : ℚ) * 675600040000 + 2500 * t2RawLinear c)
    exact clean.trans (by field_simp [nn.ne']; ring_nf; exact le_rfl)
  let t := (c - 131 / 50) / (27 / 10 - 131 / 50)
  have den : (0 : ℚ) < 27 / 10 - 131 / 50 := by norm_num
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) den.le
  have t1 : t ≤ 1 := (div_le_one den).mpr (sub_le_sub_right hi _)
  have cl : c = (1 - t) * (131 / 50) + t * (27 / 10) := by dsimp [t]; field_simp [den.ne']; ring
  have aff : t2Objective c = (1 - t) * t2Objective (131 / 50) + t * t2Objective (27 / 10) := by
    rw [cl]; unfold t2Objective t2RawLinear; ring
  have sec : (1 - t) * t2Quotient (131 / 50) + t * t2Quotient (27 / 10) ≤ t2Quotient c :=
    B6402ProfileSecant.vquotLbQ_ge_secant 171077555 2 50 8 (by decide) lo hi (by norm_num)
  have objLt : t2Objective c < t2Quotient c := by
    rw [aff]
    exact (between t0 t1 t2Endpoints_ok.1 t2Endpoints_ok.2).trans_le sec
  unfold t2Objective at objLt
  linarith only [objLt, un]

private def t2Loss : ℕ :=
  varsKerDExact wY 171077555 8 * (171077555 / (wY - 1)) + N * rankKerD 60 8 * (277 + 8 + 2 * 60)

private theorem t2Loss_ok :
    (t2Loss : ℚ) ≤ ((1 : ℚ) / 10000) * N * 2500 * 100000000 := by
  decide +kernel

private theorem t2_fee (k T H : ℕ) (ht : H ≤ T) (hh : H ≤ 277) :
    localSize (mult 50 2 6 k) 8 1 T - localSize (mult 50 2 6 k - k) 6 1 (T - H) ≤
      (t2RankFee k : ℤ) * (T + 1) + (rankKerD 60 8 : ℤ) * ((277 + 8 + 2 * 60 : ℕ) : ℤ) := by
  let μ := mult 50 2 6 k
  let a := rankKerD (μ - k) 6
  have μmax : μ ≤ 60 := mult_le 50 2 6 k (by decide)
  have hA : a ≤ rankKerD 60 8 :=
    ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))).trans
      (rankKerD_mono_left _ μmax)
  have L := local_cost (μ - k) 6
  have LL : localMoment (μ - k) 6 + a * H ≤ rankKerD 60 8 * (277 + 8 + 2 * 60) := by
    have h₁ : 6 + 2 * (μ - k) + H ≤ 277 + 8 + 2 * 60 := by omega
    have h₂ := Nat.mul_le_mul hA h₁
    rw [Nat.mul_add] at h₂
    exact (Nat.add_le_add_right L _).trans h₂
  have rf : (t2RankFee k : ℤ) = (rankKerD μ 8 : ℤ) - a := by
    rw [t2RankFee_eq]
    exact Nat.cast_sub ((rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide)))
  have LC : (localMoment (μ - k) 6 : ℤ) + a * H ≤ (rankKerD 60 8 : ℤ) * ((277 + 8 + 2 * 60 : ℕ) : ℤ) := by
    exact_mod_cast LL
  have nn : (0 : ℤ) ≤ localMoment μ 8 := Int.natCast_nonneg _
  change localSize μ 8 1 T - localSize (μ - k) 6 1 (T - H) ≤ _
  unfold localSize
  rw [rf, Nat.cast_sub ht]
  dsimp only [a] at LC ⊢
  simp only [Nat.cast_one, one_mul]
  nlinarith only [LC, nn]

def t2Degree : ℕ := (2 * 171077555 + 8 * (2831153 - 2 * (wY - 1))) / wY
def t2Height : ℕ := 2 * 100000000 + 8 * 277

theorem t2Priced :
    max (t2Height : ℚ) (B6410ArkLib.arklibBoundPowQ 1 t2Degree t2Height) ≤ 1000000000000000000 ∧
    t2Degree ≤ 99950 ∧ t2Height < 2 ^ 192 := by
  decide +kernel

theorem from_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 277)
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
  have ww : f.WF ≤ 171077555 := wf.trans (by decide)
  have n : Fintype.card I = N := by rw [BinaryIRSProfile.card_index]; rfl
  have span := t2_spatial n f.k S ((f.WF : ℚ) / wY) lo hi geom
  have hQ := B6402ProfileSecant.vquotLbQ_le_exact 171077555 2 50 8 f.WF (by decide) ww
    (show (f.WF : ℚ) / wY * wY ≤ f.WF by rw [div_mul_cancel₀ _ pos.ne'])
  have hs : (1 : ℚ) / 10000 + (∑ i, (t2RankFee (f.k i) : ℚ)) / ((N : ℚ) * 2500) <
      ((varsKerDExact wY 171077555 8 : ℚ) - varsKerDExact wY (171077555 - f.WF) 6) / ((N : ℚ) * 2500) := by
    change _ ≤ ((varsKerDExact wY 171077555 8 : ℚ) - varsKerDExact wY (171077555 - f.WF) 6) / ((N : ℚ) * 50 * 50) at hQ
    rw [show (N : ℚ) * 50 * 50 = (N : ℚ) * 2500 by ring] at hQ
    exact span.trans_le hQ
  have ht : mixed 1 f.F ≤ 100000000 := seed.trans (by decide)
  have budget :
      (∑ i, (localSize (mult 50 2 6 (f.k i)) 8 1 100000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 6 1 (100000000 - mixed 1 f.F))) <
      sourceSize wY 171077555 8 1 100000000 - sourceSize wY (171077555 - f.WF) 6 1 (100000000 - mixed 1 f.F) := by
    let H := mixed 1 f.F
    let V : ℤ := (varsKerDExact wY 171077555 8 : ℤ) - varsKerDExact wY (171077555 - f.WF) 6
    have lc : (∑ i, (localSize (mult 50 2 6 (f.k i)) 8 1 100000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 6 1 (100000000 - H))) ≤
        (∑ i, (t2RankFee (f.k i) : ℤ)) * (100000000 + 1) + (N : ℤ) * (rankKerD 60 8 : ℤ) * ((277 + 8 + 2 * 60 : ℕ) : ℤ) := by
      have each := Finset.sum_le_sum (s := Finset.univ) (fun i _ => t2_fee (f.k i) 100000000 H ht seed)
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, n, nsmul_eq_mul] at each
      exact each
    have localQ : (∑ i, ((localSize (mult 50 2 6 (f.k i)) 8 1 100000000 -
        localSize (mult 50 2 6 (f.k i) - f.k i) 6 1 (100000000 - H) : ℤ) : ℚ)) ≤
        (∑ i, (t2RankFee (f.k i) : ℚ)) * (100000000 + 1) +
        (N : ℚ) * (rankKerD 60 8 : ℚ) * ((277 + 8 + 2 * 60 : ℕ) : ℚ) := by
      have hq := (Int.cast_le (R := ℚ)).mpr lc
      push_cast at hq ⊢; nlinarith only [hq]
    have gc : (gMoment wY 171077555 8 : ℚ) ≤ (varsKerDExact wY 171077555 8 : ℚ) * (171077555 / (wY - 1) : ℕ) := by
      exact_mod_cast global_cost 171077555 8
    have cof : (varsKerDExact wY (171077555 - f.WF) 6 : ℚ) * ((100000000 : ℚ) - H + 1) ≤
        (varsKerDExact wY (171077555 - f.WF) 6 : ℚ) * (100000000 + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hH : (0 : ℚ) ≤ H := by positivity
      linarith
    have cm : (0 : ℚ) ≤ (gMoment wY (171077555 - f.WF) 6 : ℚ) := by positivity
    have slack : (t2Loss : ℚ) < ((1 : ℚ) / 10000) * N * 2500 * (100000000 + 1) := by
      have hpos : (0 : ℚ) < ((1 : ℚ) / 10000) * N * 2500 := by norm_num [N]
      linarith only [t2Loss_ok, hpos]
    have lossOK : (varsKerDExact wY 171077555 8 : ℚ) * (171077555 / (wY - 1) : ℕ) +
        (N : ℚ) * (rankKerD 60 8 : ℚ) * ((277 + 8 + 2 * 60 : ℕ) : ℚ) = (t2Loss : ℚ) := by
      unfold t2Loss; push_cast; rfl
    have strict : ((1 : ℚ) / 10000) * N * 2500 * (100000000 + 1) +
        (∑ i, (t2RankFee (f.k i) : ℚ)) * (100000000 + 1) < (V : ℚ) * (100000000 + 1) := by
      have nm : (0 : ℚ) < (N : ℚ) * 2500 := by norm_num [N]
      have step := mul_lt_mul_of_pos_left hs nm
      rw [mul_add, mul_div_cancel₀ _ nm.ne', mul_div_cancel₀ _ nm.ne'] at step
      have tp : (0 : ℚ) < 100000000 + 1 := by positivity
      have fin := mul_lt_mul_of_pos_right step tp
      dsimp only [V]; push_cast at fin ⊢; nlinarith only [fin]
    have sc : ((sourceSize wY 171077555 8 1 100000000 -
        sourceSize wY (171077555 - f.WF) 6 1 (100000000 - H) : ℤ) : ℚ) =
        (varsKerDExact wY 171077555 8 : ℚ) * (100000000 + 1) - gMoment wY 171077555 8 -
        ((varsKerDExact wY (171077555 - f.WF) 6 : ℚ) * ((100000000 : ℚ) - H + 1) -
          gMoment wY (171077555 - f.WF) 6) := by
      unfold sourceSize
      have ht' : H ≤ 100000000 := ht
      push_cast [Nat.cast_sub ht']
      ring
    apply (Int.cast_lt (R := ℚ)).mp
    rw [sc]
    push_cast at localQ ⊢
    dsimp only [V] at strict; push_cast at strict
    nlinarith only [strict, slack, lossOK, localQ, gc, cof, cm]
  have cg : 171077555 / (wY - 1) ≤ 100000000 - mixed 1 f.F + 1 := by
    have hcap : 277 + 171077555 / (wY - 1) ≤ 100000000 := by decide
    omega
  have cl : 8 + 2 * (50 + (6 - 1) * 2) ≤ 100000000 - mixed 1 f.F + 1 := by omega
  exact B6410WeightedQuadratic.resultant_bound f 50 8 2 6 171077555 100000000 2831153 (by decide) (by decide)
    wf (by decide) seed ht cg cl budget (by decide)

theorem labels_of_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 277)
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

end T2d

theorem labels_of_t2_recovery {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F ≤ 277)
    (fits : Finset I) (lo : (117 : ℚ) / 50 ≤ (f.WF : ℚ) / wY) (hi : (f.WF : ℚ) / wY ≤ 27 / 10)
    (geom : T2Profile f.k fits ((f.WF : ℚ) / wY))
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY) (many : ∀ z ∈ S, A ≤ (Az z).card)
    (matchP : ∀ z ∈ S, ∀ i ∈ Az z, (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z * u₁ i)
    (onF : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (nonzero : ∀ z ∈ S, triEval (f.F.coeff 1) z (P z) ≠ 0) (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z)) :
    (S.card : ℚ) ≤ 1000000000000000000 := by
  rcases le_total ((f.WF : ℚ) / wY) (49 / 20) with h | h
  · exact T2a.labels_of_t2_recovery f seed fits lo h geom S P Az deg many matchP onF nonzero bad
  rcases le_total ((f.WF : ℚ) / wY) (507 / 200) with j | j
  · exact T2b.labels_of_t2_recovery f seed fits h j geom S P Az deg many matchP onF nonzero bad
  rcases le_total ((f.WF : ℚ) / wY) (131 / 50) with jj | jj
  · exact T2c.labels_of_t2_recovery f seed fits j jj geom S P Az deg many matchP onF nonzero bad
  · exact T2d.labels_of_t2_recovery f seed fits jj hi geom S P Az deg many matchP onF nonzero bad

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
