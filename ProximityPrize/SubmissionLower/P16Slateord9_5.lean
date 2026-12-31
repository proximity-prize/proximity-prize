import ProximityPrize.SubmissionLower.P16BevelTangent

set_option linter.all false
set_option Elab.async false

section UnitSlateord9_5
-- TwinProof

set_option autoImplicit false

section TwinProof
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Biv
open Finset Contact
variable {a b c d e f g h i j l m n p q r s t u v w A U M L δ r₁ : ℕ}

theorem BelowLine.mul (h : BelowLine p q a b c) (v : ℕ) :
    BelowLine p q (v*a) (v*b) (v*c) := by
  unfold BelowLine at *
  rw [mul_left_comm,mul_left_comm p,mul_left_comm q,←mul_add]
  exact Nat.mul_le_mul_left v h

def twinLeft (d L b u a w m e A U M r₁ p q δ : ℕ) :=
  let n := limitAt d L m e
  262144*δ+p*columns (a-b) (w-u) (w-u) d (n-L)
    +p*(d*degBox a w)+q*(d*degBox A U)
    < p*(n*sizeBox a w)+q*((M*178305-r₁*L)*sizeBox A U)

theorem twinLeft.sound (hx : twinLeft d L b u a w m e A U M r₁ p q δ) :
    TwinGain d L b u a w m e A U M r₁ p q δ := by
  have hx' := hx.trans_le (Nat.add_le_add
    (Nat.mul_le_mul_left p (linear_lower a w d (limitAt d L m e)))
    (Nat.mul_le_mul_left q (linear_lower A U d (M*178305-r₁*L))))
  rw [mul_add,mul_add q] at hx'
  unfold TwinGain
  dsimp only
  omega

theorem twinInterpolation (h₁ : twinLeft d i b u a w m e A U M r₁ p q δ)
    (h₂ : twinLeft d l b u a w m e A U M r₁ p q δ) (h₃ : Biv.allowed d l m e)
    (hf : r₁*l≤M*178305) (hi : i≤j) (hl : j≤l) :
    TwinGain d j b u a w m e A U M r₁ p q δ := by
  obtain ⟨r,s,hr,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hb := h₃.mono hl
  have hx := hg.limits (OnLine.fixed r s d) ha hb h₃
  have he := hx.sub hg ha.limit hb.limit h₃.limit
  have hy := (OnLine.fixed r s _).sub (hg.scale r₁)
    ((Nat.mul_le_mul_left r₁ (hi.trans hl)).trans hf) ((Nat.mul_le_mul_left r₁ hl).trans hf) hf
  have hc := ((((OnLine.fixed r s (262144*δ)).below.add
    ((he.columns (a-b) (w-u) d).mul p)).add
    (OnLine.fixed r s (p*(d*degBox a w))).below).add
    (OnLine.fixed r s (q*(d*degBox A U))).below)
  have hd := ((hx.right (sizeBox a w)).scale p).add ((hy.right (sizeBox A U)).scale q)
  exact twinLeft.sound (hc.strict hd hr h₁ h₂)

def twinEnd (d L b u a w m e A U M r₁ p q δ : ℕ) :=
  let n := limitAt d L m e
  decide (0<d ∧ w≤a ∧ w-u≤a-b ∧ U≤A ∧ d*(w-u)≤n-L ∧
    262144*δ+p*columnsFast (a-b) (w-u) d (n-L)
      +p*(d*degFast a w)+q*(d*degFast A U)
      < p*(n*massFast a w)+q*((M*178305-r₁*L)*massFast A U))

theorem twinEnd.sound (h₀ : twinEnd d L b u a w m e A U M r₁ p q δ=true) :
    twinLeft d L b u a w m e A U M r₁ p q δ := by
  simp only [twinEnd,decide_eq_true_eq] at h₀
  obtain ⟨hd,ha,ht,hU,hw,he⟩ := h₀
  unfold twinLeft
  dsimp only
  rw [columns_fast hd ht hw,deg_fast ha,mass_fast ha,deg_fast hU,mass_fast hU]
  exact he

def twinMeterTest (b u a w m e A U M r₁ p q δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ w≤a ∧ w-u≤a-b ∧ U≤A) &&
    hot (a-b) (w-u) m &&
    Tests.check (fun j => decide (p*costFast a w (m-e*j)+q*costFast A U (M-r₁*j) ≤
      δ+p*costFast (a-b) (w-u) (m-(e+1)*j))) (b+u+1)

theorem twinMeterTest.sound (h : twinMeterTest b u a w m e A U M r₁ p q δ=true) :
    TwinMeter b u a w m e A U M r₁ p q δ := by
  simp only [twinMeterTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hu,hw,ht,hU⟩,hg⟩,hj⟩ := h
  refine ⟨hb,hu,hot_sound ht hg,fun j h => ?_⟩
  unfold shortCost
  rw [cost_fast hw,cost_fast ht,cost_fast hU]
  exact of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))

structure TwinStep where
  high : ℕ
  degree : ℕ
  width : ℕ
  depth : ℕ
  charge : ℕ
  cover : ℕ
  copies : ℕ
  first : ℕ
  second : ℕ
  bill : ℕ

def TwinStep.test (b u n A U i : ℕ) (x : TwinStep) :=
  let d := 132102
  let a := x.degree
  let w := x.width
  let m := x.depth
  let e := x.charge
  let j := x.high
  let M := x.cover
  let r₁ := x.copies
  let p := x.first
  let q := x.second
  let δ := x.bill
  decide (e*(j+178305-d)+j ≤ m*178305 ∧ 0<r₁ ∧ r₁*j≤M*178305 ∧ M≤204 ∧
    Tests.Below b u (a+b) (w+u) n) &&
    twinEnd d i b u a w m e A U M r₁ p q δ &&
    twinEnd d j b u a w m e A U M r₁ p q δ && twinMeterTest b u a w m e A U M r₁ p q δ

theorem TwinStep.sound {x : TwinStep} (h : x.test b u n A U i=true)
    (hi : i≤L) (hl : L≤x.high) : TwinUsable L b u n A U := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨he,hr,hf,hm,hb⟩,h₁⟩,h₂⟩,hc⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,_,hr,Or.inl ⟨twinMeterTest.sound hc,
    twinInterpolation (twinEnd.sound h₁) (twinEnd.sound h₂) ⟨by decide,he⟩ hf hi hl⟩,hb,hm⟩

def twinSchedule (b u n A U : ℕ) : ℕ → List TwinStep → Bool
  | i,[] => decide ((b+u)*178305 < i)
  | i,x::xs => x.test b u n A U i && twinSchedule b u n A U (x.high+1) xs

theorem twinSchedule.sound {xs : List TwinStep} (h : twinSchedule b u n A U i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178305) : TwinUsable L b u n A U := by
  induction xs generalizing i with
  | nil =>
    rw [twinSchedule,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    rw [twinSchedule,Bool.and_eq_true] at h
    by_cases hx : L≤x.high
    · exact x.sound h.1 hi hx
    exact ih h.2 (by omega)

def twinTest (b u n A U : ℕ) (xs : List TwinStep) :=
  decide ((A+b≤275 ∧ U+u≤120) ∧ Tests.Below b u (275+b) (120+u) n) &&
    twinSchedule b u n A U (132102*b) xs

theorem twinTest.sound {xs : List TwinStep} (h : twinTest b u n A U xs=true) :
    TwinPlan b u n A U := by
  rw [twinTest,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,fun _ hi hl => twinSchedule.sound h.2 hi hl⟩

-- Clipped tests
open Pine71.Bevel Pine71.Bevel.Flat
variable {Y₀ : ℕ}

theorem volume_lower (h : easy A U Y₀ M) (d n : ℕ) :
    n*valueCount A U U U (A+U-Y₀) ≤
    volume A U U U (A+U-Y₀) d n + d*valueDegree A U U U (A+U-Y₀) := by
  have hf := (plain_of h).toFit
  have hm : Model A U U U := .plain (by have := hf.tall; omega) (by omega) le_rfl
  have hY : A+U-(A+U-Y₀)=Y₀ := by unfold easy at h;omega
  rw [valueDegree_eq (by rw [hY];exact hf) hm,valueCount_eq (by rw [hY];exact hf) hm,
    degree,count,volume,mul_sum,←sum_add_distrib]
  have he := sum_le_sum (s:=tiles A U U U (A+U-Y₀))
    (f:=fun _ => n) (g:=fun x => n-d*x.degree+d*x.degree) (fun x _ => by omega)
  rw [sum_const,smul_eq_mul,mul_comm] at he
  exact he
def clipLeft (d L b u a w m e A U Y₀ M r₁ p q δ : ℕ) :=
  let n := limitAt d L m e
  262144*δ+p*columns (a-b) (w-u) (w-u) d (n-L)
    +p*(d*degBox a w)+q*(d*valueDegree A U U U (A+U-Y₀))
    < p*(n*sizeBox a w)+q*((M*178305-r₁*L)*valueCount A U U U (A+U-Y₀))

theorem clipLeft.sound (hY : easy A U Y₀ M) (hx : clipLeft d L b u a w m e A U Y₀ M r₁ p q δ) :
    ClipGain d L b u a w m e A U Y₀ M r₁ p q δ := by
  have hx' := hx.trans_le (Nat.add_le_add
    (Nat.mul_le_mul_left p (linear_lower a w d (limitAt d L m e)))
    (Nat.mul_le_mul_left q (volume_lower hY d (M*178305-r₁*L))))
  rw [mul_add,mul_add q] at hx'
  unfold ClipGain
  dsimp only
  omega

theorem clipInterpolation (hY : easy A U Y₀ M) (h₁ : clipLeft d i b u a w m e A U Y₀ M r₁ p q δ)
    (h₂ : clipLeft d l b u a w m e A U Y₀ M r₁ p q δ) (h₃ : Biv.allowed d l m e)
    (hf : r₁*l≤M*178305) (hi : i≤j) (hl : j≤l) :
    ClipGain d j b u a w m e A U Y₀ M r₁ p q δ := by
  obtain ⟨r,s,hr,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hb := h₃.mono hl
  have hx := hg.limits (OnLine.fixed r s d) ha hb h₃
  have he := hx.sub hg ha.limit hb.limit h₃.limit
  have hy := (OnLine.fixed r s _).sub (hg.scale r₁)
    ((Nat.mul_le_mul_left r₁ (hi.trans hl)).trans hf) ((Nat.mul_le_mul_left r₁ hl).trans hf) hf
  have hc := ((((OnLine.fixed r s (262144*δ)).below.add
    ((he.columns (a-b) (w-u) d).mul p)).add
    (OnLine.fixed r s (p*(d*degBox a w))).below).add
    (OnLine.fixed r s (q*(d*valueDegree A U U U (A+U-Y₀)))).below)
  have hd := ((hx.right (sizeBox a w)).scale p).add ((hy.right (valueCount A U U U (A+U-Y₀))).scale q)
  exact clipLeft.sound hY (hc.strict hd hr h₁ h₂)

def clipEnd (d L b u a w m e A U Y₀ M r₁ p q δ : ℕ) :=
  let n := limitAt d L m e
  decide (0<d ∧ w≤a ∧ w-u≤a-b ∧ U≤A ∧ d*(w-u)≤n-L ∧
    262144*δ+p*columnsFast (a-b) (w-u) d (n-L)
      +p*(d*degFast a w)+q*(d*valueDegree A U U U (A+U-Y₀))
      < p*(n*massFast a w)+q*((M*178305-r₁*L)*valueCount A U U U (A+U-Y₀)))

theorem clipEnd.sound (h₀ : clipEnd d L b u a w m e A U Y₀ M r₁ p q δ=true) :
    clipLeft d L b u a w m e A U Y₀ M r₁ p q δ := by
  simp only [clipEnd,decide_eq_true_eq] at h₀
  obtain ⟨hd,ha,ht,hU,hw,he⟩ := h₀
  unfold clipLeft
  dsimp only
  rw [columns_fast hd ht hw,deg_fast ha,mass_fast ha]
  exact he

def clipMeterTest (b u a w m e A U Y₀ M r₁ p q δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ w≤a ∧ w-u≤a-b ∧ U≤A ∧ easy A U Y₀ M) &&
    hot (a-b) (w-u) m && hotTest A U M &&
    Tests.check (fun j => decide (p*costFast a w (m-e*j)+q*costFast A U (M-r₁*j) ≤
      δ+p*costFast (a-b) (w-u) (m-(e+1)*j)+q*fastLine A U Y₀ (M-r₁*j))) (b+u+1)

theorem clipMeterTest.sound (h : clipMeterTest b u a w m e A U Y₀ M r₁ p q δ=true) :
    ClipMeter b u a w m e A U Y₀ M r₁ p q δ := by
  simp only [clipMeterTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hb,hu,hw,ht,hU,hY⟩,hg⟩,hbal⟩,hj⟩ := h
  refine ⟨hb,hu,hot_sound ht hg,hotTest_sound hbal,fun j h => ?_⟩
  have hl := ((plain_of hY).lower (Nat.sub_le M (r₁*j))).exact
  rw [full_bulk (by omega) le_rfl,cost_fast hU] at hl
  have he := of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))
  rw [hl,mul_add,←add_assoc] at he
  unfold shortCost
  rw [cost_fast hw,cost_fast ht]
  exact Nat.le_of_add_le_add_right he

structure ClipStep where
  high : ℕ
  degree : ℕ
  width : ℕ
  depth : ℕ
  charge : ℕ
  cover : ℕ
  copies : ℕ
  first : ℕ
  second : ℕ
  bill : ℕ
  trim : ℕ

def ClipStep.test (b u n A U i : ℕ) (x : ClipStep) :=
  let d := 132102
  let a := x.degree
  let w := x.width
  let m := x.depth
  let e := x.charge
  let j := x.high
  let M := x.cover
  let r₁ := x.copies
  let p := x.first
  let q := x.second
  let δ := x.bill
  let Y₀ := x.trim
  decide (e*(j+178305-d)+j ≤ m*178305 ∧ 0<r₁ ∧ r₁*j≤M*178305 ∧ M≤204 ∧ easy A U Y₀ M ∧
    Tests.Below b u (a+b) (w+u) n) &&
    clipEnd d i b u a w m e A U Y₀ M r₁ p q δ &&
    clipEnd d j b u a w m e A U Y₀ M r₁ p q δ && clipMeterTest b u a w m e A U Y₀ M r₁ p q δ

theorem ClipStep.sound {x : ClipStep} (h : x.test b u n A U i=true)
    (hi : i≤L) (hl : L≤x.high) : TwinUsable L b u n A U := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨he,hr,hf,hm,hY,hb⟩,h₁⟩,h₂⟩,hc⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,_,hr,Or.inr ⟨_,clipMeterTest.sound hc,
    clipInterpolation hY (clipEnd.sound h₁) (clipEnd.sound h₂) ⟨by decide,he⟩ hf hi hl⟩,hb,hm⟩

def clipSchedule (b u n A U : ℕ) : ℕ → List ClipStep → Bool
  | i,[] => decide ((b+u)*178305 < i)
  | i,x::xs => x.test b u n A U i && clipSchedule b u n A U (x.high+1) xs

theorem clipSchedule.sound {xs : List ClipStep} (h : clipSchedule b u n A U i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178305) : TwinUsable L b u n A U := by
  induction xs generalizing i with
  | nil =>
    rw [clipSchedule,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    rw [clipSchedule,Bool.and_eq_true] at h
    by_cases hx : L≤x.high
    · exact x.sound h.1 hi hx
    exact ih h.2 (by omega)

def clipTest (b u n A U : ℕ) (xs : List ClipStep) :=
  decide ((A+b≤275 ∧ U+u≤120) ∧ Tests.Below b u (275+b) (120+u) n) &&
    clipSchedule b u n A U (132102*b) xs

theorem clipTest.sound {xs : List ClipStep} (h : clipTest b u n A U xs=true) :
    TwinPlan b u n A U := by
  rw [clipTest,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,fun _ hi hl => clipSchedule.sound h.2 hi hl⟩

end Pine71.Biv
end
end TwinProof
end UnitSlateord9_5

section UnitSwellTwin
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


variable {ι : Type} [Fintype ι] {pin msg : ι → k} {r₀ : ι → ℕ}
variable {A U M L : ℕ}

open Banner Biv Swell
variable {μ : ι → ℕ} {D : Polynomial k} {S : Axis k} {δ₀ : ℕ}

theorem reserve_total (d n : ℕ) :
    columns a w w d n ≤ (∑ i,leftRank H a w d n (m-e*μ i) (pin i) (msg i)) +
      finrank k (reserve pin msg (fun i => m-e*μ i) H a w d n) := by
  let f (i : ι) := modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
  let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadow H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=physical k a w w d n)
    (W:=reserve pin msg (fun i => m-e*μ i) H a w d n) (P:=T) f (by
      intro F hF hh
      refine in_reserve.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zero.mp (hh i)
      exact ⟨G,hg⟩)
  rw [physical_dim] at ht
  exact ht

theorem hybrid_rank (hm : TwinMeter H.totalDegree (Raw.index H) a w m e A U M r p q δ)
    (hh : Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    p*(∑ i,leftRank H a w d n (m-e*μ i) (pin i) (msg i)) +
    q*(∑ i,shortCost A U (M-r*μ i)) ≤ 262144*δ := by
  let rankCost (i : ι) := leftRank H a w d n (m-e*μ i) (pin i) (msg i)
  let rightCost (i : ι) := shortCost A U (M-r*μ i)
  have hb : p*(∑ i,rankCost i)+q*(∑ i,rightCost i) ≤ 262144*δ := by
    rw [mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨t,ht,hbal⟩ := hm.enough
    have hr := modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
      hm.degree hm.width (hp i) hbal (show m-e*μ i-μ i ≤ t by omega)
      (physical k a w w d n) phys_le
    have hl := hm.tariff _ (contact_bound hh (hp i).divides)
    rw [Nat.succ_mul,←Nat.sub_sub] at hl
    have hx := (Nat.add_le_add_right (Nat.mul_le_mul_left p hr) (q*rightCost i)).trans hl
    rw [mul_add,add_right_comm] at hx
    exact Nat.le_of_add_le_add_right hx
  exact hb

theorem hybrid_surplus (hh : Atom R H) (hD : 0<D.natDegree)
    (ha : w≤a) (hw : w-Raw.index H≤a-H.totalDegree) (hl : a≤l)
    (hb : H.totalDegree≤a) (hu : Raw.index H≤w)
    (hr : ∑ i,leftRank H a w (131071+D.natDegree) (n+D.natDegree*a) (m-e*μ i)
      (pin i) (msg i) ≤ 262144*δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debit l a w H.totalDegree (Raw.index H) n D.natDegree δ c <
      credit l a w H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (archive pin msg (fun i => m-e*μ i) H D (S.swap l) l a w (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lower a w (131071+h) (n+h*a)
  have h₂ := residual_columns hn (w-u) h
  have h₃ := full_rank hD ha le_rfl hl
  have h₄ := full_rank hD hw (Nat.sub_le _ _) hl
  have h₅ := (reserve_total (H:=H) (131071+h) (n+h*a)).trans (Nat.add_le_add_right hr _)
  have h₆ := archive_rank (l:=l) hh hD hb hu S.stable pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact Pine71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (sizeBox a w) (sizeBox (a-b) (w-u))
    (degBox a w) (degBox (a-b) (w-u)) (derBox a w) (derBox (a-b) (w-u))
    (poleBox a w) (poleBox (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg

theorem unit_precision (α β : k) : Precision α β 1 0 := by
  constructor
  · rw [pow_zero]; exact one_dvd _
  rw [map_one,pow_one,lineX,C_dvd_iff_dvd_coeff]
  intro h
  have hh := h 0
  simp only [coeff_one,if_pos rfl] at hh
  have := Polynomial.natDegree_le_of_dvd hh (by simp)
  simp [localX] at this

theorem rise (hh : h≤1031) (H : Form k) :
    altitude 132102 H ≤ altitude (131071+h) H + 1031*H.totalDegree := by
  apply altitude_iff.mpr
  intro x hx
  have hb := Raw.ceiling (131071+h) H x hx
  have ht : x.sum (fun _ v => v) ≤ H.totalDegree := Finset.le_sup (f:=fun y : Shape => y.sum fun _ v => v) hx
  change Finsupp.degree x ≤ H.totalDegree at ht
  nlinarith only [hb,Nat.mul_le_mul_left 1031 ht,Nat.zero_le (h*Finsupp.degree x)]

variable {o : Tiers} {μ₀ : I → ℕ}
theorem hybrid_reject (τ : Swell.Trace ρ fam D S) (hh : Rich fam jets R H n)
    (g : Concrete k fam jets) (hdeg : H.totalDegree≤a)
    (hc : Allows H.totalDegree (Raw.index H) 0 0 n p)
    (ht : o.test H.totalDegree (Raw.index H) a w l e p (w/3) (2*w/3)=true)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ₀ i))
    (ha : Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
    (hb : b=limitAt (131071+D.natDegree)
      (altitude (131071+D.natDegree) H) m e+D.natDegree*a) :
    finrank k (archive (grid ρ) (word ρ fam) (fun i => m-e*μ₀ i) H D
      (S.swap l) l a w (131071+D.natDegree) b) ≤
    (l+1)*(o.cost a w H.totalDegree (Raw.index H) (w/3) (2*w/3)) + (l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      (131071+D.natDegree) (b-altitude (131071+D.natDegree) H) := by
  let V := archive (grid ρ) (word ρ fam) (fun i => m-e*μ₀ i) H D
      (S.swap l) l a w (131071+D.natDegree) b
  have ht' := ht
  simp only [Tiers.test,Bool.and_eq_true,decide_eq_true_eq] at ht'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_,_,_,hu,hA,hw,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ht'
  have hn : ¬ toE H ∣ toE (1 : Form k) := by
    rw [map_one]
    exact fun hd => hh.full.prime.irreducible.not_isUnit (isUnit_of_dvd_one hd)
  have ho : Raw.index (1 : Form k)=0 := by simp [Raw.index,weightedTotalDegree]
  have hx : altitude (131071+D.natDegree) (1 : Form k)=0 := by simp [altitude,weightedTotalDegree]
  obtain ⟨U,hU,hi,hj⟩ := τ.step (V:=V) (b:=b) hh g hn
    (by omega : H.totalDegree ≤ a) (by omega : Raw.index H ≤ w)
    (by rw [totalDegree_one,ho];exact hc) ht hμ
    (fun i => unit_precision _ _) (by rw [hx,add_zero];exact ha)
    (by rw [hx,add_zero];exact hb) (by simp only [add_zero]; exact le_rfl)
  have he := hU.trans (show V≤physically k l a w (131071+D.natDegree) b from archive_le)
  have hz := layer_stop (H:=H) (r:=0) he (fun P hP => hj P hP.1)
  rw [layer_start he] at hz
  exact hi.trans (Nat.add_le_add_left hz _)

structure Joined (b u n A U L h : ℕ) : Prop where
  witness : ∃ (a w l m e M r p q δ x : ℕ) (o : Tiers),
    0<r ∧ M≤198 ∧ w≤a ∧ w-u≤a-b ∧ a≤l ∧
    TwinMeter b u a w m e A U M r p q δ ∧
    Allows b u 0 0 n x ∧ o.test b u a w l e x (w/3) (2*w/3)=true ∧
    Biv.allowed (131071+h) L m e ∧ L+131071*(a-b)≤limitAt (131071+h) L m e ∧
    0<p ∧ Cross b u a w l m e (o.cost a w b u (w/3) (2*w/3)) p
      (262144*δ+q*(132102*degBox A U)+p*262144) (q*r*sizeBox A U)
      (q*(M*178305*sizeBox A U)) L h

structure JointSeed (b u n A U : ℕ) : Prop where
  reduced : A+b≤275 ∧ U+u≤120
  tall : Below b u (275+b) (120+u) n
  care : ∀ L h, h≤1031 → (131071+h)*b≤L → L≤(b+u)*178305 → Joined b u n A U L h

theorem JointSeed.seed (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (fit : Fits fam 132102) (τ : Swell.Trace ρ fam D S)
    (s : JointSeed H.totalDegree (Raw.index H) n A U) :
    ∃ F : Form k, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U := by
  by_cases ht : (H.totalDegree+Raw.index H)*178305 ≤ altitude 132102 H
  · exact False.elim (s.tall.sound.not_ge (tall_cost h src ht le_rfl fit).le)
  let d := 131071+D.natDegree
  let L₀ := altitude d H
  have hd : d≤132102 := by have := τ.short; unfold d; omega
  have hl := (altitude_mono hd H).trans (le_of_not_ge ht)
  obtain ⟨a,w,l,m,e,M,r,p,q,δ,x,o,hr,hM,ha,hw,hlabels,hm,hx,htest,had,hbound,hp,hgood⟩ :=
    (s.care L₀ _ τ.short (altitude_degree _ h.prime.ne_zero) hl).witness
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  let cap := limitAt d L₀ m e+D.natDegree*a
  have hrank := hybrid_rank hm h.toAtom hμ IRSProfile.card_index d cap
  let v := ∑ i,shortCost A U (M-r*μ i)
  have he : v < columns A U U 132102 (M*178305-r*L₀) := by
    by_contra! hle
    have hcol := (linear_lower A U 132102 (M*178305-r*L₀)).trans
      (Nat.add_le_add_right hle _)
    let t := ∑ i,leftRank H a w d cap (m-e*μ i) (grid ρ i) (word ρ fam i)
    have hb : t ≤ 262144*(t/262144+1) := by omega
    have h₀ := hgood.use hp hrank hcol
    obtain ⟨g⟩ := src.table
    have hz := hybrid_reject (b:=cap) τ h g hm.degree hx htest hμ had rfl
    exact hz.not_gt (hybrid_surplus (S:=S) h.toAtom τ.positive ha hw hlabels hm.degree hm.width
      hb hbound h₀)
  obtain ⟨F,hF,h0,hg⟩ := split_right (pin:=grid ρ) (msg:=word ρ fam) (r₀:=fun i => M-r*μ i) he
  obtain ⟨x,hx⟩ := support_nonempty.mpr h0
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨ha,hh⟩ := (physical_iff hp).mp hF
  obtain ⟨ht,hu⟩ := full_box.mp ha
  have hH := h.prime.ne_zero
  have hx (j : ℕ) : altitude d (H^j*F) = j*altitude d H + altitude d F := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,altitude_mul hH (mul_ne_zero (pow_ne_zero _ hH) h0),
        ih, Nat.succ_mul]
      omega
  have hf : altitude d (H^r*F) < M*178305 := by
    rw [hx]
    have := (altitude_mono hd F).trans_lt hh
    change altitude d F < M*178305-r*altitude d H at this
    omega
  have hk : altitude 132102 (H*F) < 204*178305 := by
    rw [altitude_mul hH h0]
    have h₁ := rise τ.short H
    have h₂ := Nat.mul_le_mul_right L₀ (show 1≤r from hr)
    have h₃ := s.reduced.1
    unfold L₀ d at *
    omega
  have had : accepts (grid ρ) (word ρ fam) M (H^r*F) := by
    intro i
    rw [map_mul,map_pow]
    refine (pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw [mul_comm (μ i)]; omega)).trans ?_
    rw [pow_add,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (hμ i).divides r) (hg i)
  refine ⟨F,⟨mul_ne_zero hH h0,?_,?_,hk,?_,src.seed.count⟩,ht,hu⟩
  · rw [totalDegree_mul_of_isDomain hH h0]
    have := s.reduced.1
    omega
  · rw [index_mul hH h0]
    have := s.reduced.2
    omega
  intro z hz
  have hv : eval (jets z) (toE (H^r*F)) = 0 := by
    rw [←aeval_eq_eval,←thick_one]
    exact sample_order (j:=0) (g:=178305-d) hz (τ.fits z hz) (by omega)
      (by rw [mul_zero,add_zero];exact hf) had
  rw [map_mul,map_pow,eval_mul,eval_pow] at hv
  rw [map_mul,eval_mul]
  rcases mul_eq_zero.mp hv with h|h
  · rw [eq_zero_of_pow_eq_zero h,zero_mul]
  · rw [h,mul_zero]

structure Bridge where
  top : ℕ
  a : ℕ
  w : ℕ
  l : ℕ
  m : ℕ
  e : ℕ
  M : ℕ
  r : ℕ
  p : ℕ
  q : ℕ
  bill : ℕ
  price : ℕ
  tiers : Tiers

def Bridge.test (b u n A U i : ℕ) (y : Bridge) :=
  let ⟨j,a,w,l,m,e,M,r,p,q,δ,x,o⟩ := y
  decide (0<r ∧ M≤198 ∧ w≤a ∧ w-u≤a-b ∧ a≤l ∧ U≤A ∧
    (i=131071*b ∨ 132102*b≤ i) ∧ max i (132102*b)≤j ∧
    e*(j+178305-131071)+j+131071*(a-b)≤m*178305 ∧
    Allows b u 0 0 n x ∧ 0<p) &&
    o.test b u a w l e x (w/3) (2*w/3) &&
    (let bound := crossTest b u a w l m e (o.cost a w b u (w/3) (2*w/3)) p
       (262144*δ+q*(132102*degFast A U)+p*262144) (q*r*massFast A U)
       (q*(M*178305*massFast A U))
     bound i 0 && bound (max i (132102*b)) 1031 && bound j 0 && bound j 1031) &&
    twinMeterTest b u a w m e A U M r p q δ

theorem Bridge.sound {y : Bridge} (hy : y.test b u n A U i=true) (hh : h≤1031)
    (hl : i≤L) (hr : L≤y.top) (hd : (131071+h)*b≤L) :
    Joined b u n A U L h := by
  rcases y with ⟨j,a,w,l,m,e,M,r,p,q,δ,x,o⟩
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hy
  obtain ⟨⟨⟨⟨ht,hM,hw,hu,ha,hU,hi,hj,hk,hx,hp⟩,ho⟩,⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩⟩,hm⟩ := hy
  change L≤j at hr
  have had : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hb : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
    unfold limitAt
    omega
  refine ⟨a,w,l,m,e,M,r,p,q,δ,x,o,ht,hM,hw,hu,ha,twinMeterTest.sound hm,hx,ho,
    allowed_down had hr hh,hb,hp,?_⟩
  rw [deg_fast hU,mass_fast hU]
  exact Cross.trapezoid had hi hj (crossTest_sound hw hu h₀)
    (crossTest_sound hw hu h₁) (crossTest_sound hw hu h₂) (crossTest_sound hw hu h₃) hh hl hr hd

def bridges (b u n A U j : ℕ) : ℕ → List Bridge → Bool
  | i,[] => decide (j≤ i)
  | i,y::ys => y.test b u n A U i && bridges b u n A U j (y.top+1) ys

theorem bridges.sound {ys : List Bridge} (hy : bridges b u n A U j i ys=true) (hh : h≤1031)
    (hi : i≤L) (hl : L<j) (hd : (131071+h)*b≤L) : Joined b u n A U L h := by
  induction ys generalizing i with
  | nil =>
    rw [bridges,decide_eq_true_eq] at hy
    omega
  | cons y ys ih =>
    rw [bridges,Bool.and_eq_true] at hy
    by_cases hx : L≤y.top
    · exact y.sound hy.1 hh hi hx hd
    exact ih hy.2 (by omega)

def Band (b u n A U i j : ℕ) :=
  ∀ L h, h≤1031 → i≤L → L<j → (131071+h)*b≤L → Joined b u n A U L h

theorem bandOf (ys : List Bridge) (hy : bridges b u n A U j i ys=true) :
    Band b u n A U i j :=
  fun _ _ hh hi hl hd => bridges.sound hy hh hi hl hd

theorem Band.append (s : Band b u n A U i j) (t : Band b u n A U j l) :
    Band b u n A U i l := by
  intro L h hh hi hl hd
  rcases lt_or_ge L j with hj | hj
  · exact s _ _ hh hi hj hd
  exact t _ _ hh hj hl hd

theorem bridged (hy : Band b u n A U (131071*b) j)
    (ht : (A+b≤275 ∧ U+u≤120) ∧ Tests.Below b u (275+b) (120+u) n ∧ (b+u)*178305<j) :
    JointSeed b u n A U :=
  ⟨ht.1,ht.2.1,fun L h hh hd hl => hy L h hh
    ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd) (hl.trans_lt ht.2.2) hd⟩

end Pine71.Contact
end
end UnitSwellTwin

section UnitSoloBound
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


variable {ι : Type} [Fintype ι] {pin msg : ι → k} {r₀ : ι → ℕ}
variable {A U M L : ℕ}

open Banner Biv Swell
variable {μ : ι → ℕ} {D : Polynomial k} {S : Axis k} {δ₀ : ℕ}


def appliesSolo (b u x : ℕ) (z : Coupon) :=
  let i := z.w/3
  let j := 2*z.w/3
  z.fst.test b u z.a z.w z.l z.block.scale x i j &&
    decide (z.fst.cost z.a z.w b u i j ≤ z.c)

def Solo (b u n : ℕ) :=
  Below b u (275+b) (120+u) n ∧
  ∀ L h : ℕ,h≤1031 → (131071+h)*b≤L → L<(b+u)*178305 →
   ∃ (a w l m e δ p : ℕ) (o : Tiers), Allows b u 0 0 n p ∧
     o.test b u a w l e p (w/3) (2*w/3)=true ∧ allowed (131071+h) L m e ∧
     Funding b u L h l a w m e δ (o.cost a w b u (w/3) (2*w/3))

theorem solo {x : ℕ} (zs : List Coupon) (hr : ready b u (131071*b) zs=true)
    (hf : zs.all (appliesSolo b u x)=true)
    (hc : Allows b u 0 0 n x ∧ Below b u (275+b) (120+u) n) :
    Solo b u n := by
  refine ⟨hc.2,?_⟩
  intro L h hh hd ht
  have hl := (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd
  generalize 131071*b=i at hr hl
  induction zs generalizing i with
  | nil => rw [ready,decide_eq_true_eq] at hr;omega
  | cons z zs ih =>
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at hr
    rw [List.all_cons,Bool.and_eq_true] at hf
    by_cases he : L≤z.block.top
    · have ⟨ha,hb⟩ := coupon hr.1.1 hr.1.2 hh hl he hd
      obtain ⟨hz,_⟩ := hf
      simp only [appliesSolo,Bool.and_eq_true,decide_eq_true_eq] at hz
      exact ⟨_,_,_,_,_,_,_,_,hc.1,hz.1,ha,cheaper hb hz.2⟩
    exact ih hf.2 z.block.top hr.2 (by omega)

theorem Solo.reject (s : Solo H.totalDegree (Raw.index H) n)
    (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (fit : Fits fam 132102) (τ : Swell.Trace ρ fam D S) : False := by
  by_cases ht : (H.totalDegree+Raw.index H)*178305 ≤ altitude 132102 H
  · exact s.1.sound.not_ge (tall_cost h src ht le_rfl fit).le
  let d := 131071+D.natDegree
  have hd : d≤132102 := by have := τ.short;unfold d;omega
  have hl := (altitude_mono hd H).trans_lt (lt_of_not_ge ht)
  obtain ⟨a,w,l,m,e,δ,p,o,hx,htest,ha,hM⟩ :=
    s.2 _ _ τ.short (altitude_degree _ h.prime.ne_zero) hl
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨g⟩ := src.table
  let cap := limitAt d (altitude d H) m e +D.natDegree*a
  have hz := hybrid_reject (b:=cap) τ h g hM.meter.size hx htest hμ ha rfl
  exact hz.not_gt (archive_surplus h.toAtom τ.positive hM.large hM.small hM.labels
    S.stable hμ IRSProfile.card_index hM.meter hM.whole hM.extra)

theorem degreeTwenty : Solo 20 5 145000000000000000 :=
  solo (x:=144969119633) [
    ⟨48000,26880,336000,273166267636185194653,⟨49697,881,2869362,282872418756213588⟩,⟨4800128,6709481,8884619,11203435,13603083,16050938,18528276,21026902,23540649⟩,⟨0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨48000,26880,336000,273166267636185194653,⟨50362,855,3096325,298540104284898618⟩,⟨4800128,6709481,8884619,11203435,13603083,16050938,18528276,21026902,23540649⟩,⟨0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨48000,26880,336000,273166267636185194653,⟨51016,832,3323287,314244034365590311⟩,⟨4800128,6709481,8884619,11203435,13603083,16050938,18528276,21026902,23540649⟩,⟨0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨48000,26880,336000,273166267636185194653,⟨50906,774,3550250,329315722061368124⟩,⟨4800128,6709481,8884619,11203435,13603083,16050938,18528276,21026902,23540649⟩,⟨0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨48000,26880,336000,273166267636185194653,⟨52834,772,4004175,361652198315656381⟩,⟨4800128,6709481,8884619,11203435,13603083,16050938,18528276,21026902,23540649⟩,⟨0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨48000,26880,336000,273166267636185194653,⟨53109,705,4458100,392123893537591291⟩,⟨4800128,6709481,8884619,11203435,13603083,16050938,18528276,21026902,23540649⟩,⟨0,0,0,0,0,0,0,0,0⟩⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Pine71.Contact
end
end UnitSoloBound

section UnitDebit
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
structure Third where
  plan : Trial
  degree : ℕ
  width : ℕ
  ready : Taxed plan degree width
  done : limits plan (fun e v => decide (graphI e v (plan.price v) true)) = true

def thirdOK (W : Trial) (C : Third) (A U : ℕ) (b u n floor e v : ℕ) :=
  let V := C.plan
  let burden := n+275+V.price (U-v)
  let m := target-burden-1
  decide (graphI e v (W.price v) true ∨
    (V.r≤b+e ∧ V.t≤u+v ∧ Ahead b u floor V.z ∧ Ahead e v (W.price v) V.z ∧
     0<C.degree ∧ 0<C.width ∧ A≤C.degree+e ∧ U≤C.width+v ∧ burden < target ∧
     (graphI e v m true ∨ (v≤4 ∧ e≤38 ∧ due v ≤ m) ∨
       (priority b u < priority e v ∧ primary.price v ≤ m) ∨
       (e=b ∧ v=u ∧ n≤m) ∨
       (v=6 ∧ 2≤e ∧ e≤5 ∧ income e v≤m))))

def paidOK (W : Trial) (A U : ℕ) (next : ℕ → ℕ → Third)
    (b u n floor : ℕ) (xs : List (Voucher b u floor)) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u floor W.z ∧
      n+275+W.price U < target) &&
    limits W (fun e v =>
      decide (v≤12 ∧ e≤broad.limit v ∧ (Below e v (275+e) (120+v) (W.price v))) &&
        (listed xs e v (W.price v) || thirdOK W (next e v) A U b u n floor e v))

def Compact (b u floor A U : ℕ) :=
  (0<A ∧ 0<U ∧ Contact.TwinPlan b u floor A U)

structure CompactBill (b u n floor : ℕ) : Prop where
  ready : ∃ (W : Trial) (A U : ℕ) (xs : List (Voucher b u floor)) (next : ℕ → ℕ → Third),
    (0<A ∧ 0<U ∧ (Contact.TwinPlan b u floor A U ∨ Contact.JointSeed b u floor A U)) ∧ Trimmed W A U ∧ 
      paidOK W A U next b u n floor xs=true

end Pine71.Tests
end
end

noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


variable {W : Trial} {A U floor : ℕ}

theorem recoverSecond (src : Source ρ fam R E) (fit : Fits fam 132102)
    (h : Rich fam jets R H floor) (hn : (hits fam jets H).card ≤ n)
    (hs : 0<A ∧ 0<U ∧ ∃ F, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U) (hw : Trimmed W A U)
    (h₁ : W.r≤H.totalDegree) (h₂ : W.t≤Raw.index H)
    (h₃ : Ahead H.totalDegree (Raw.index H) floor W.z)
    (h₄ : n+275+W.price U<target)
    (hb : ∀ e v, possible W e v → Below e v (275+e) (120+v) (W.price v)) :
    ∃ G, Excess fam jets R H G W ∧ Rich fam jets R G (W.price (Raw.index G)) ∧
      G.totalDegree ≤ W.limit (Raw.index G) ∧
      ∃ S, Seed fam jets S ∧ Excess fam jets S H G W ∧
        S.totalDegree ≤ A+H.totalDegree ∧ Raw.index S ≤ U+Raw.index H ∧ H ∣ S := by
  obtain ⟨q⟩ := src.table
  obtain ⟨hA,hU,plan⟩ := hs
  obtain ⟨F,hF,hbF,huF⟩ := plan
  have hnF := right_ne_zero_of_mul hF.ne
  have hx : (H*F).totalDegree ≤ A+H.totalDegree := by
    rw [totalDegree_mul_of_isDomain h.prime.ne_zero hnF,add_comm]
    exact Nat.add_le_add_right hbF _
  have hy : Raw.index (H*F) ≤ U+Raw.index H := by
    rw [index_mul h.prime.ne_zero hnF,add_comm]
    exact Nat.add_le_add_right huF _
  have h' : Rich fam jets (H*F) H floor :=
    ⟨⟨h.prime,dvd_mul_right ..,h.positive⟩,h.full,h.large⟩
  obtain ⟨G,hG⟩ := hF.retry_cap q.toSetup h'.divides hy
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 275) _) h₄)
  obtain ⟨hg,hk⟩ := hG.focus_trim q hF hw
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt hA)];exact hx)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt hU)];exact hy)
    (h'.reserve q.toSetup h₁ h₂ h₃.sound)
  have hl := (hb _ _ (hg.possible hF hk))
  have ret := hG.return_to src.seed h.divides q.toSetup hg hl
  exact ⟨G,ret,⟨ret.toAtom,hg.full,hg.large⟩,hk,H*F,hF,hG,hx,hy,h'.divides⟩

theorem compactSecond (src : Source ρ fam R E) (fit : Fits fam 132102)
    (h : Rich fam jets R H floor) (hn : (hits fam jets H).card ≤ n)
    (hs : Compact H.totalDegree (Raw.index H) floor A U) (hw : Trimmed W A U)
    (h₁ : W.r≤H.totalDegree) (h₂ : W.t≤Raw.index H)
    (h₃ : Ahead H.totalDegree (Raw.index H) floor W.z)
    (h₄ : n+275+W.price U<target)
    (hb : ∀ e v, possible W e v → Below e v (275+e) (120+v) (W.price v)) :
    ∃ G, Excess fam jets R H G W ∧ Rich fam jets R G (W.price (Raw.index G)) ∧
      G.totalDegree ≤ W.limit (Raw.index G) ∧
      ∃ S, Seed fam jets S ∧ Excess fam jets S H G W ∧
        S.totalDegree ≤ A+H.totalDegree ∧ Raw.index S ≤ U+Raw.index H ∧ H ∣ S := by
  exact recoverSecond src fit h hn ⟨hs.1,hs.2.1,hs.2.2.seed src h fit⟩ hw h₁ h₂ h₃ h₄ hb

variable {D : Polynomial k} {S : Banner.Axis k}

theorem advanceCompact {floor : ℕ} (src : Source ρ fam R E) (fit : Fits fam 132102)
    (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H floor) (pick : ShortPick fam jets R H)
    (early : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n → Raw.index G ≤ 4 →
      G.totalDegree ≤ 38 → (hits fam jets G).card ≤ due (Raw.index G))
    (six : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n → Raw.index G=6 →
      2 ≤ G.totalDegree → G.totalDegree ≤ 5 →
      (hits fam jets G).card ≤ income G.totalDegree (Raw.index G))
    (bill : CompactBill H.totalDegree (Raw.index H) n floor) :
    Rich fam jets R H n := by
  obtain ⟨q⟩ := src.table
  obtain ⟨W,A,U,xs,next,hs,hw,ok⟩ := bill.ready
  rw [paidOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := ok
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  obtain ⟨G,hG,h',hk,R₀,hr,hg,ha,hk',hd⟩ := recoverSecond src fit h hn
    ⟨hs.1,hs.2.1,hs.2.2.elim (fun t => t.seed src h fit) (fun t => t.seed src h fit τ)⟩ hw h₁ h₂ h₃ h₄
    (by
      intro e v ht
      have h₆ := limits_sound h₅ ht
      rw [Bool.and_eq_true,decide_eq_true_eq] at h₆
      exact h₆.1.2.2)
  have ht := limits_sound h₅ (h'.possible src.seed hk)
  rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ht
  obtain ⟨⟨hu,hb,_⟩,hx|ht⟩ := ht
  · exact Swell.voucher_reject τ src h h' hG.coprime hx
  unfold thirdOK at ht
  rcases of_decide_eq_true ht with he|⟨hd₁,hd₂,hf₁,hf₂,pa,pv,ca,cv,fee,choice⟩
  · exact h'.reject q src.seed (graph_sound he)
  let C := next G.totalDegree (Raw.index G)
  let V := C.plan
  have hm : (hits fam jets G).card ≤ target-(n+275+V.price (U-Raw.index G))-1 := by
    rcases choice with he|⟨hl,hu',he⟩|⟨ha,hb'⟩|⟨ha,hb',hc⟩|⟨hu',hl,hh,hc⟩
    · exact h'.graph q src.seed (graph_sound he) (fun _ => rfl)
    · exact (early h' hl (by omega)).trans he
    · exact (pick.1 G h'.toAtom ⟨hu,hb⟩ ha).trans hb'
    · exact (pick.2 G h'.toAtom ha hb').trans (hn.trans hc)
    · exact (six h' hu' hl hh).trans hc
  have hrH : Rich fam jets R₀ H floor :=
    ⟨⟨h.prime,hd,h.positive⟩,h.full,h.large⟩
  have hrG : Rich fam jets R₀ G (W.price (Raw.index G)) :=
    ⟨hg.toAtom,h'.full,h'.large⟩
  have hp : Reserve fam jets R₀ (H*G) V :=
    hg.reserve q.toSetup hrH hrG hd₁ hd₂ hf₁.sound hf₂.sound
  have hu' : Raw.index R₀ ≤ U-Raw.index G + Raw.index (H*G) := by
    rw [index_mul h.prime.ne_zero h'.prime.ne_zero];omega
  have hc : (hits fam jets (H*G)).card+275+V.price (U-Raw.index G)<target := by
    rw [hits,locus_mul]
    have hb := (card_union_le (hits fam jets H) (hits fam jets G)).trans (Nat.add_le_add hn hm)
    unfold hits at hb
    change n+275+V.price (U-Raw.index G)<target at fee
    omega
  obtain ⟨Q,hQ⟩ := hr.retry_cap (W:=V) q.toSetup hg.joint hu' hc
  change 0<C.degree at pa
  change 0<C.width at pv
  change A ≤ C.degree + G.totalDegree at ca
  change U ≤ C.width + Raw.index G at cv
  obtain ⟨hq,hq'⟩ := hQ.focus_tax q hr C.ready pa pv
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt pa),
         totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt pv), index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hp
  exact hq.reject q hr
    (graph_sound (of_decide_eq_true (limits_sound C.done (hq.possible hr hq'))))

end Pine71.Contact
end
end UnitDebit

section UnitEarlyDouble
set_option autoImplicit false
set_option maxHeartbeats 21000000
set_option maxRecDepth 24000
namespace Pine71.Biv
theorem reduced_3_9 : Contact.TwinPlan 9 3 (Raw.openingPrice 9 3) 253 108 :=
  twinTest.sound (xs:=[⟨1664403,16080,8156,12613,59,202,2,1000000,10567531043063,5792177162971954452172⟩,⟨2139888,16000,8176,12563,59,202,2,1000000,10515751696569,5769362845475726248616⟩]) (by decide +kernel)

theorem reduced_3_10 : Contact.TwinPlan 10 3 (Raw.openingPrice 10 3) 253 108 :=
  twinTest.sound (xs:=[⟨2318212,16000,8176,12601,58,204,2,1000000,10483397069369,5878295574923077082646⟩]) (by decide +kernel)

theorem reduced_3_11 : Contact.TwinPlan 11 3 (Raw.openingPrice 11 3) 253 108 :=
  twinTest.sound (xs:=[⟨2496536,15890,8119,12147,29,197,1,1000000,21161274786615,10293739257673546153020⟩]) (by decide +kernel)

theorem reduced_3_12 : Contact.TwinPlan 12 3 (Raw.openingPrice 12 3) 253 108 :=
  twinTest.sound (xs:=[⟨2674860,16000,8000,12255,29,198,1,1000000,20524914321608,10118632091508974850784⟩]) (by decide +kernel)

theorem reduced_3_13 : Contact.TwinPlan 13 3 (Raw.openingPrice 13 3) 253 108 :=
  twinTest.sound (xs:=[⟨2853184,16000,8000,12282,29,199,1,1000000,20440953385943,10201603996458780162892⟩]) (by decide +kernel)

theorem reduced_3_14 : Contact.TwinPlan 14 3 (Raw.openingPrice 14 3) 253 108 :=
  twinTest.sound (xs:=[⟨3031508,16000,8000,12317,29,199,1,1000000,20514212718869,10242382212752373153778⟩]) (by decide +kernel)

theorem reduced_4_5 : Contact.TwinPlan 5 4 (Raw.openingPrice 5 4) 253 108 :=
  twinTest.sound (xs:=[⟨896679,16104,6704,12262,58,198,2,1000000,6107782227424,3422890377221114681856⟩,⟨1014719,16000,6736,12187,57,199,2,1000000,6110169085161,3453608630852332557691⟩,⟨1132758,16000,6736,12214,56,201,2,1000000,6065325609604,3505547755152858625476⟩,⟨1368837,16000,7248,12279,56,202,2,1000000,7398623633361,4264324895985618907174⟩,⟨1604916,16000,8176,12316,53,204,2,1000000,10136855224385,5847899460766820550160⟩]) (by decide +kernel)

theorem reduced_4_6 : Contact.TwinPlan 6 4 (Raw.openingPrice 6 4) 253 108 :=
  twinTest.sound (xs:=[⟨916481,16196,6734,12347,58,199,2,1000000,6199391629533,3515439646976220489422⟩,⟨978416,16100,6736,12271,58,199,2,1000000,6149156291582,3482776876201164905336⟩,⟨1040350,16020,6733,12222,58,200,2,1000000,6064394024378,3471483418030040616220⟩,⟨1164165,16000,6736,12232,57,201,2,1000000,6055426607720,3503661142844543494560⟩,⟨1287980,16000,7248,12260,56,202,2,1000000,7378921582325,4252924828675307926750⟩,⟨1535610,16000,7840,12315,55,204,2,1000000,9039855950627,5255730262709504983730⟩,⟨1783240,16000,8176,12393,55,204,2,1000000,10164761582461,5876940179099869401030⟩]) (by decide +kernel)

theorem reduced_4_7 : Contact.TwinPlan 7 4 (Raw.openingPrice 7 4) 253 108 :=
  clipTest.sound (xs:=[⟨1054430,16000,6736,12231,57,200,2,1000000,6095046233193,3486962296513634016504,29⟩,⟨1184021,16000,6736,12241,57,201,2,1000000,6060079226823,3506309186471644888793,32⟩,⟨1443202,16000,7248,12302,56,203,2,1000000,7361156245522,4292629370202020522158,32⟩,⟨1961564,16000,8176,12451,56,204,2,1000000,10192020294079,5900071356639746785330,37⟩]) (by decide +kernel)

theorem reduced_4_8 : Contact.TwinPlan 8 4 (Raw.openingPrice 8 4) 253 108 :=
  clipTest.sound (xs:=[⟨1192326,16000,6736,12251,57,201,2,1000000,6064694457343,3510450660711458459530,30⟩,⟨1327692,16000,7248,12275,56,202,2,1000000,7385652452603,4258706515541266943736,31⟩,⟨1598424,16000,7840,12336,55,204,2,1000000,9051301547841,5265973701929920213481,33⟩,⟨2139888,16000,8000,12159,28,198,1,1000000,20195869397820,10120075271839523500160,39⟩]) (by decide +kernel)

theorem reduced_4_9 : Contact.TwinPlan 9 4 (Raw.openingPrice 9 4) 253 108 :=
  clipTest.sound (xs:=[⟨1471363,16000,7248,12357,57,202,2,1000000,7425883712252,4291223354339360993048,29⟩,⟨1753646,14952,7640,11579,52,204,2,1000000,7713381794276,4466194421040520722892,35⟩,⟨2318212,15229,7616,11602,27,199,1,1000000,16503721308526,8372471846611405405888,39⟩]) (by decide +kernel)

theorem reduced_4_10 : Contact.TwinPlan 10 4 (Raw.openingPrice 10 4) 253 108 :=
  twinTest.sound (xs:=[⟨1908868,13867,6604,10801,49,204,2,1000000,4778730600621,2803745166184123644170⟩,⟨2496536,13650,6826,10417,24,200,1,1000000,10608459601370,5451234348097745486280⟩]) (by decide +kernel)

theorem reduced_4_11 : Contact.TwinPlan 11 4 (Raw.openingPrice 11 4) 253 108 :=
  twinTest.sound (xs:=[⟨2064090,12539,6145,9819,45,204,2,1000000,3454397502824,2021395969360492949184⟩,⟨2674860,12320,6160,9411,21,201,1,1000000,7018477515072,3648857037438112013696⟩]) (by decide +kernel)

theorem reduced_4_12 : Contact.TwinPlan 12 4 (Raw.openingPrice 12 4) 253 108 :=
  twinTest.sound (xs:=[⟨2219312,11010,5626,8666,40,204,2,1000000,2292303250179,1336173542470184537656⟩,⟨2853184,11226,5613,8589,19,202,1,1000000,4818077233936,2534892350444727798976⟩]) (by decide +kernel)

theorem reduced_4_13 : Contact.TwinPlan 13 4 (Raw.openingPrice 13 4) 253 108 :=
  twinTest.sound (xs:=[⟨3031508,10309,5154,7934,19,199,1,1000000,3490676375802,1776261366784469554888⟩]) (by decide +kernel)

theorem reduced_4_14 : Contact.TwinPlan 14 4 (Raw.openingPrice 14 4) 253 108 :=
  twinTest.sound (xs:=[⟨3209832,9529,4766,7345,17,199,1,1000000,2563859655954,1304622909813564738654⟩]) (by decide +kernel)

theorem reduced_4_15 : Contact.TwinPlan 15 4 (Raw.openingPrice 15 4) 253 108 :=
  twinTest.sound (xs:=[⟨3388156,8862,4431,6848,16,200,1,1000000,1906261299141,982116822776499508468⟩]) (by decide +kernel)

theorem reduced_4_16 : Contact.TwinPlan 16 4 (Raw.openingPrice 16 4) 253 108 :=
  twinTest.sound (xs:=[⟨3566480,8281,4140,6412,15,201,1,1000000,1445810329010,754020624235205209480⟩]) (by decide +kernel)

theorem reduced_4_17 : Contact.TwinPlan 17 4 (Raw.openingPrice 17 4) 253 108 :=
  twinTest.sound (xs:=[⟨3744804,7769,3886,6025,14,202,1,1000000,1116144073427,589103109850335020396⟩]) (by decide +kernel)

end Pine71.Biv
end UnitEarlyDouble
