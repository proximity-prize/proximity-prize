import ProximityPrize.SubmissionLower.MotionJ
import ProximityPrize.SubmissionLower.JointCap
import ProximityPrize.SubmissionLower.Sky043
import ProximityPrize.SubmissionLower.GateMass7112
import ProximityPrize.SubmissionLower.JointSources
import ProximityPrize.SubmissionLower.Sky056
set_option linter.all false
set_option Elab.async false

section AgMerge_JointAlign
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

namespace Iris71.Certificate
variable {mode n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ}
variable {R Q w : ℚ} {P : Residual4 R} {U : Residual3 R}

def jointJTest (n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
  decide (z ≤ «X») && jointLimit n S t s b v r «X» p p₂ p₃ i &&
    motionJTest n S a T («X»-z) p u l f i

theorem jointJTest.sound {V : Residual4 R} (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s)
    (hb : 0 < b) (hr : 0 < r)
    (h : jointJTest n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
    (hP : rat S t < w → P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
    (hSlope : P.r₁ ≤ 1 - shadowRate (rat S s)*(w-shadowEdge (rat S s)))
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hlink : R ≤ min 1 (1+4*P.r₁-4*V.r₁)*V.r₄)
    (hcost : (max 0 (w-rat S z-rat S a*(1-V.r₁)))^2 ≤
      (rat S T)^2*(V.r₁^2-V.r₂)) :
    w ≤ rat S «X» := by
  by_contra! hw
  simp only [jointJTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hp⟩,hm⟩ := h
  have hS₀ : 0 < S := by omega
  have hR₀ := (strip_nonneg n i).trans_lt hR
  have hcap := jointLimit.sound hn hS hs hb hr hp hP hSlope hQ hR hw
  let y := min 1 (1+4*P.r₁-4*V.r₁)
  have hy : 0 < y := pos_of_mul_pos_left (hR₀.trans_le hlink) (hR₀.le.trans V.rank₄)
  have hy₁ : y ≤ 1 := min_le_left ..
  have ha : 4*V.r₁+y ≤ 1+4*rat S p := by
    have hd : y ≤ 1+4*P.r₁-4*V.r₁ := min_le_right ..
    linarith only [hd,hcap]
  have h₁ := V.toResidual3.pos₁ hR₀
  have h₂ := V.toResidual3.pos₂ hR₀
  have h₃ := V.toResidual3.pos₃ hR₀
  have hvol : V.r₁^2*R ≤ y*V.r₂^3 := by
    calc
      _ ≤ V.r₁^2*(y*V.r₄) := mul_le_mul_of_nonneg_left hlink (sq_nonneg _)
      _ = y*(V.r₁^2*V.r₄) := by ring
      _ ≤ y*V.r₂^3 := by
        apply mul_le_mul_of_nonneg_left _ hy.le
        apply le_of_mul_le_mul_left _ h₂
        calc
          _ = V.r₁^2*(V.r₂*V.r₄) := by ring
          _ ≤ V.r₁^2*V.r₃^2 := mul_le_mul_of_nonneg_left V.hodge₃ (sq_nonneg _)
          _ = (V.r₁*V.r₃)^2 := by ring
          _ ≤ (V.r₂^2)^2 := pow_le_pow_left₀ (mul_nonneg h₁.le h₃.le) V.hodge₂ _
          _ = _ := by ring
  have hlt := motionJTest.sound hS₀ hn hm hR h₁ hy h₂.le hy₁ ha hvol hcost
  rw [rat_sub hz] at hlt
  linarith only [hlt,hw]

def jointTest (mode n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
  if mode = 3 then jointGTest n S t s b v r z a T «X» p p₂ p₃ u l f i
  else if mode = 4 then jointHTest n S t s b v r z a T «X» p p₂ p₃ u l i
  else jointJTest n S t s b v r z a T «X» p p₂ p₃ u l f i

theorem jointTest.sound {a₀ z₀ : ℚ}
    (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s) (hb : 0 < b) (hr : 0 < r)
    (h : jointTest mode n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
    (hP : rat S t < w → P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
    (hSlope : P.r₁ ≤ 1 - shadowRate (rat S s)*(w-shadowEdge (rat S s)))
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hlink : Motion.Alignment P mode U)
    (ha : a₀ ≤ rat S a) (hz : z₀ ≤ rat S z)
    (hcost : (max 0 (w-z₀-a₀*(1-U.r₁)))^2 ≤ (rat S T)^2*(U.r₁^2-U.r₂)) :
    w ≤ rat S «X» := by
  have hc : (max 0 (w-rat S z-rat S a*(1-U.r₁)))^2 ≤ (rat S T)^2*(U.r₁^2-U.r₂) := by
    exact le_trans (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
      (sub_le_sub (sub_le_sub_left hz _) (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr U.bound)))) 2)
      hcost
  cases hlink with
  | base V hv => exact jointGTest.sound hn hS hs hb hr h hP hSlope hQ hR hv hc
  | left => exact jointHTest.sound hn hS hs hb hr h hP hSlope hQ hR hc
  | right V hv => exact jointJTest.sound hn hS hs hb hr h hP hSlope hQ hR hv hc

end Iris71.Certificate
end AgMerge_JointAlign

section PackedRowBits
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

namespace Iris71.Certificate.JointPlan

/-- Variable-width plans within a group of rows. -/
def deck (offsets data i : ℕ) :=
  let lo := entry 24 offsets i
  let hi := entry 24 offsets (i+1)
  (data >>> lo) % (1 <<< (hi-lo))

/-- The data for each batch of twelve successive strips use a common
start and bit width in each of the five fields. Strip ends are offsets
from the smallest possible end. The checker verifies the decoded data. -/
def blocks (p : ℕ) := p % 1024
def slab (p i : ℕ) := p >>> ((p >>> (10 + 16*(i/12))) % 65536)
def stride (s : ℕ) := (s >>> 106) % 128
def record (s i : ℕ) := s >>> (113 + stride s * (i%12))
def size0 (s : ℕ) := (s >>> 10) % 32
def size1 (s : ℕ) := (s >>> 18) % 32
def size2 (s : ℕ) := (s >>> 48) % 32
def size3 (s : ℕ) := (s >>> 80) % 32
def size4 (s : ℕ) := (s >>> 101) % 32
def stop (p i : ℕ) :=
  if i = 0 then 0 else
    let s := slab p (i-1)
    i + s % 1024 + record s (i-1) % (1 <<< size0 s)
def slotId (p i : ℕ) :=
  let s := slab p i
  (s >>> 15) % 8 + (record s i >>> size0 s) % (1 <<< size1 s)
def tag (p i : ℕ) := min 3 (slotId p i)
def arg (p i : ℕ) :=
  let s := slab p i
  let y := record s i >>> (size0 s + size1 s)
  let w := (s >>> 23) % (1 <<< 25) + y % (1 <<< size2 s)
  if slotId p i = 3 then 4*w + 1 else
    let z := y >>> size2 s
    let a := (s >>> 53) % (1 <<< 27) + z % (1 <<< size3 s)
    let k := (s >>> 85) % (1 <<< 16) + (z >>> size3 s) % (1 <<< size4 s)
    4*(w + (a <<< 25) + (k <<< 52)) + 2

def width (q : ℕ) := if q % 4 = 0 then (q >>> 2) % (1 <<< 32) else (q >>> 2) % (1 <<< 25)

structure Witness where
  p : ℕ
  p₂ : ℕ
  p₃ : ℕ
  u : ℕ
  v : ℕ
  f : ℕ
  extra : ℕ

def rounded (n d : ℕ) := (n + d / 2) / d

/-- One Newton step followed by a downward correction. Only the integer
inequalities in jointTest are used to certify the result. -/
def cubeStep (x y : ℕ) : ℕ :=
  let z := (2*y + x/(y*y))/3
  if z*z*z > x then z-1 else z

def center (mode a T z x p p₂ p₃ : ℕ) : Witness :=
  let S := 100000000
  let g := if mode = 3 then 3 else 1
  let d := if mode = 3 then 4*p-S else p
  let L := x-z
  let u := min S (rounded ((a*d+g*S*L-g*S*a)*S) (T*d))
  let pos := d*T*(S*S+u*u)
  let neg := d*2*a*u*S
  let base := 2*g*S*S*u
  let h := pos+base*a-(neg+base*L)
  if mode = 4 then
    let v := min 4294967295 (max 1 (rounded (S^3*d*T) (h+3*pos-3*neg)))
    ⟨p,p₂,p₃,u,v,0,0⟩
  else
    let n := if mode = 3 then 3 else 4
    let top := g*S^4*T
    let v := min 4294967295 (max 1 (rounded top h))
    let k := (n-1)*v
    let f := min S (rounded (top+k*pos-k*neg) (n*d*T*S*S))
    ⟨p,p₂,p₃,u,v,f,0⟩

def decode (s mode a T z i q : ℕ) : Witness :=
  let S := 100000000
  let w := width q
  if q % 4 = 1 then
    let p := min S ((100*S+shadowSlope*((if s = shadowHigh then shadowTop else shadowHigh)+250100)+99-shadowSlope*w)/100)
    center mode a T z w p 0 0
  else if q % 4 = 2 then
    let p := (q >>> 27) % (1 <<< 27)
    let k := q >>> 54
    let y := cubeStep (p*p*i*S/1024) (k*2048)
    let v := cubeStep (p*i*i*S*S/1048576) (y*y/p)
    center mode a T z w p y v
  else
    let v := q >>> 2
    ⟨entry 32 v 1,entry 32 v 2,entry 32 v 3,entry 32 v 4,entry 32 v 5,entry 32 v 6,entry 32 v 7⟩

end Iris71.Certificate.JointPlan
end PackedRowBits

section AgMerge_SkyPackedRows
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

namespace Iris71.Certificate
open Finset
namespace JointPlan

def runCheck (n m p : ℕ) (test : ℕ → ℕ → ℕ → ℕ → Bool)
    (cost : ℕ → ℕ → ℕ → ℕ → ℕ) : Bool :=
  decide (stop p (blocks p) = n) &&
  allN (blocks p) (fun i =>
    let l := stop p i
    let r := stop p (i+1)
    decide (l < r ∧ r ≤ n) && test l r (tag p i) (arg p i)) &&
  decide (sumN (blocks p)
    (fun i => cost (stop p i) (stop p (i+1)) (tag p i) (arg p i)) < n*m)
theorem segments_telescope (p n : ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ range n, segment (stop p i) (stop p (i+1)) f) =
      ∑ j ∈ range (stop p n), f j := by
  induction n with
  | zero => simp [stop]
  | succ n ih => rw [sum_range_succ,ih,segment]; ring
theorem runCheck.sound {n m p s : ℕ} {test : ℕ → ℕ → ℕ → ℕ → Bool}
    {cost : ℕ → ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℚ} (hs : 0 < s)
    (hblock : ∀ l r t q, l < r → r ≤ n → test l r t q = true →
      segment l r f ≤ rat s (cost l r t q))
    (h : runCheck n m p test cost = true) :
    ∑ j ∈ range n, f j < (n : ℚ) * rat s m := by
  simp only [runCheck,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at h
  obtain ⟨⟨hend,hblocks⟩,hsum⟩ := h
  let C := fun i => cost (stop p i) (stop p (i+1)) (tag p i) (arg p i)
  have hc : sumN (blocks p) C < n*m := hsum
  have hrat : rat s (sumN (blocks p) C) < (n : ℚ) * rat s m := by
    have hs' : 0 < (s : ℚ) := by exact_mod_cast hs
    rw [rat, rat, ← mul_div_assoc,div_lt_div_iff_of_pos_right hs']
    exact_mod_cast hc
  rw [rat_sum] at hrat
  have heq := segments_telescope p (blocks p) f
  rw [hend] at heq
  rw [← heq]
  apply lt_of_le_of_lt _ hrat
  refine sum_le_sum fun i hi => ?_
  obtain ⟨⟨hlr,hr⟩,h₀⟩ := hblocks i (mem_range.mp hi)
  exact hblock _ _ _ _ hlr hr h₀

def test (n S T₀ d mode s b v denom z a T u c D : ℕ) (P : ℕ → ℕ)
    (l r t q : ℕ) : Bool :=
  if t = 3 then
    let h := decode s mode a T z l q
    jointTest mode n S T₀ s b v denom z (a + h.extra) T (width q) h.p h.p₂ h.p₃ h.u h.v h.f l
  else moveTest d S a T u c D P l r t q

def cost (S z a T D : ℕ) (R P «X» : ℕ → ℕ) (l r t q : ℕ) : ℕ :=
  if t = 3 then min (diff «X» l r) ((r-l)*width q)
  else moveCost S z a T D R P «X» l r t q

def check (n S M T₀ d mode s b v denom z a T u c D plan : ℕ) (R P «X» : ℕ → ℕ) : Bool :=
  runCheck n M plan (test n S T₀ d mode s b v denom z a T u c D P) (cost S z a T D R P «X»)

variable {ι κ : Type*} {I : Finset ι} {weight t N : ι → ℚ}
variable {n S M T₀ mode s b v denom z a T u c D plan : ℕ} {R P «X» : ℕ → ℕ}
variable {F : Motion} {Q W : ℚ} {L : Layers (rat S M)}

theorem check.sound
    (H : F.Linked κ mode L I weight t N (rat S T₀) (rat S s) (rat S b) Q)
    (hX : PayTable L n S «X») (hR : Roots n S F.dim R P)
    (hS : S = 100000000) (hs : 0 < s) (hb : 0 < b) (hr : 0 < denom)
    (hQ : rat denom v ≤ Q) (hRate : MotionRate F W (rat S a) (rat S T))
    (h : check n S M T₀ F.dim mode s b v denom z a T u c D plan R P «X» = true) :
    AtMass I weight t W (rat S z) := by
  intro J hJ hp hw
  by_contra! hz
  have h₁ := fun i hi => H.nonneg i (hJ hi)
  have h₂ := fun i hi => H.price i (hJ hi)
  have hv : Moving L F.dim (mean J weight t) (rat S a) (rat S T) :=
    fun i hi hiR => (H.source.layer J hJ hp i hi hiR).moving hRate h₁ hw h₂
  have hm := moving_increase hv hz.le
  apply (L.integrate_density (rat_nonneg _ _) hR.count).not_gt
  apply runCheck.sound hR.scale _ h
  intro l r k q hlr hbound ht
  unfold test at ht
  unfold cost
  by_cases hk : k = 3
  · rw [ite_eq_left hk] at ht ⊢
    rw [rat_min_cap hR.scale]
    refine le_min (hX.segment hlr.le hbound) ?_
    calc
      _ ≤ segment l r (fun _ => rat S (width q)) := by
        apply segment_le hlr.le
        intro j hlj _
        apply L.density_le
        refine ⟨rat_nonneg _ _,?_⟩
        intro i hi hji
        have hli : strip n l < L.R i :=
          lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlj) (Nat.cast_nonneg n)) hji
        have hiR := (strip_nonneg n l).trans_lt hli
        obtain ⟨U,V,hP,hSlope,hal,hfixed⟩ := H.layer J hJ hp i hi hiR
        have hc := hfixed.moving hRate h₁ hw h₂
        exact jointTest.sound hR.count hS hs hb hr ht hP hSlope hQ hli hal
          ((rat_le hR.scale).mpr (Nat.le_add_right ..)) hz.le hc
      _ = _ := by rw [segment_const,rat,rat,Nat.cast_mul,Nat.cast_sub hlr.le,mul_div_assoc]
  rw [ite_eq_right hk] at ht ⊢
  unfold moveTest at ht
  unfold moveCost
  by_cases ht₀ : k = 0
  · rw [ite_eq_left ht₀]
    exact hX.segment hlr.le hbound
  rw [ite_eq_right ht₀] at ht ⊢
  by_cases ht₁ : k = 1
  · rw [ite_eq_left ht₁] at ht ⊢
    exact (end_segment hR hm F.good hRate.scale (rat_nonneg _ _) hlr hbound
      (endOK.sound F.good hR.scale ht)).trans (endCost.sound hR.scale hlr.le)
  rw [ite_eq_right ht₁] at ht ⊢
  exact (affine_segment hR hm F.good hRate.scale (rat_nonneg _ _) hlr hbound
    (affineOK.sound F.good hR.scale ht)).trans (affineCost.sound hR.scale hlr.le)

end JointPlan

def MoveRows.linkCheck (J : MoveRows) (n S M T₀ TE d mode s b v denom : ℕ) (C : Rates)
    (R P «X» : ℕ → ℕ) : Bool :=
  J.toRows.check T₀ TE fun i =>
    C.check S (J.w i) (J.a i) (J.T i) &&
    JointPlan.check n S M T₀ d mode s b v denom (J.z (i+1)) (J.a i) (J.T i)
      (J.u i) (J.c i) (J.D i) (J.plan i) R P «X»

theorem MoveRows.linkReady {ι κ : Type*} {I : Finset ι} {weight t N : ι → ℚ}
    {J : MoveRows} {n S M T₀ TE mode s b v denom : ℕ} {L : Layers (rat S M)}
    {F : Motion} {Q : ℚ} {C : Rates} {R P «X» : ℕ → ℕ}
    (H : F.Linked κ mode L I weight t N (rat S T₀) (rat S s) (rat S b) Q)
    (hX : PayTable L n S «X») (hR : Roots n S F.dim R P) (hC : C.Valid F)
    (hS : S = 100000000) (hs : 0 < s) (hb : 0 < b) (hr : 0 < denom) (hQ : rat denom v ≤ Q)
    (h : J.linkCheck n S M T₀ TE F.dim mode s b v denom C R P «X» = true) :
    J.toRows.Ready S T₀ TE I weight t := by
  apply Rows.ready hR.scale h
  intro j _ hj
  rw [Bool.and_eq_true] at hj
  exact JointPlan.check.sound H hX hR hS hs hb hr hQ (Rates.check.sound hR.scale hC hj.1) hj.2

end Iris71.Certificate
end AgMerge_SkyPackedRows

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Physical.Revised
def limits : Fin 2 → ℕ := ![3119999,276799]
end Atlas71.Physical.Revised
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
abbrev tunedBase := paddedBox threeSlots (Generic 2) (rest orderBoth Atlas71.Physical.Revised.limits)
abbrev tunedLeft := paddedBox fourSlots (Generic 1) (rest orderS Atlas71.Physical.Revised.limits)
abbrev tunedRight := paddedBox fourSlots (Generic 1) (rest orderT Atlas71.Physical.Revised.limits)
theorem tuned_left : tunedLeft = liftSystem (Generic 1) (generic slotsS Ω) («Y» * T^276800) := by
  have he : «Y» * T^276800 = boxSpace slots Ω 88024 28896 ![0,276800] := by
    rw [seedBox,pow_zero,mul_one]
  rw [he,alignS.box_eq]
  change boxSpace fourSlots (Generic 1) 88024 28896 _ = _
  congr 1;funext i;fin_cases i;rfl
theorem tuned_right : tunedRight = liftSystem (Generic 1) (generic slotsT Ω) («Y» * S^3120000) := by
  have he : «Y» * S^3120000 = boxSpace slots Ω 88024 28896 ![3120000,0] := by
    rw [seedBox,pow_zero,mul_one]
  rw [he,alignT.box_eq]
  change boxSpace fourSlots (Generic 1) 88024 28896 _ = _
  congr 1;funext i;fin_cases i;rfl
theorem tuned_base : tunedBase = liftSystem (Generic 2) (generic slots Ω) «Y» := by
  rw [«Y»,alignBoth.box_eq]
  change boxSpace threeSlots (Generic 2) 88024 28896 _ = _
  congr 1;funext i;exact Fin.elim0 i
theorem tuned_degree (hp : Parent P axis) :
    deg (P.map (generic slots Ω)) tunedBase = 88024*degreeG P := by
  have hd := generic_dimension slots hp.prime (independent_slots hp.seeds)
  rw [hp.size,Fintype.card_fin] at hd
  have he : dim (P.map (generic slots Ω)) = 1 := by omega
  rw [deg,he,tuned_base,degreeG,mixed_seed hp.prime hp.size hp.seeds jet_good,
    List.replicate_succ,List.replicate_zero]
  ring
structure Projection where
  e : (Fin 4 ⊕ Fin 1) ≃ Fin 5
  o : (Fin 1 ⊕ Fin 1) ≃ Fin 2
  h : Aligned slots fourSlots e o
  u : System
  v : System
  m : ℕ
  pos : 0 < m
  lim : rest o Atlas71.Physical.Revised.limits 0 + 1 = m
  gu : Good u
  gv : Good v
  frame : paddedBox fourSlots (Generic 1) (rest o Atlas71.Physical.Revised.limits) =
    liftSystem (Generic 1) (generic e Ω) («Y» * v^m)
  ind : ∀ {J}, J.IsPrime → seedIdeal J = ⊥ → independent e J
  line : ∀ {J}, Line J → independent e J
  proj : ∀ {J L}, J.IsPrime → independent e J → ProperList L → dim J ≤ 1+L.length →
    mixed J (u::L) = mixed (J.map (generic e Ω)) (L.map (liftSystem (Generic 1) (generic e Ω)))
  drop : ∀ {J}, J.IsPrime → dim J = 3 → seedIdeal J = ⊥ → mixed J [v,u,v] = 0
  both : ∀ {J}, dim J = 3 → mixed J [«Y»,u,v] = mixed J [«Y»,S,T]
  pair : ∀ {J}, dim J = 2 → mixed J [u,v] = mixed J [S,T]
def firstProjection : Projection where
  e := slotsS
  o := orderS
  h := alignS
  u := S
  v := T
  m := 276800
  pos := by decide
  lim := rfl
  gu := S_good
  gv := T_good
  frame := tuned_left
  ind := fun hp hi => independent_slotsS hp (seed_first hi)
  line := fun hp => independent_slotsS hp.prime hp.seed
  proj := pane_proj directions_slotsS
  drop := seeds_right
  both := fun _ => rfl
  pair := fun _ => rfl
def secondProjection : Projection where
  e := slotsT
  o := orderT
  h := alignT
  u := T
  v := S
  m := 3120000
  pos := by decide
  lim := rfl
  gu := T_good
  gv := S_good
  frame := tuned_right
  ind := fun hp hi => independent_slotsT hp (seed_other hi)
  line := fun hp => independent_slotsT hp.prime hp.other
  proj := pane_proj directions_slotsT
  drop := by
    intro J hp hd hi
    rw [mixed_perm (I:=J) ((repeat_pair T_good S_good).cons S_good) hd.le
      ((List.Perm.swap S T []).cons S),seeds_left hp hd hi]
  both := fun hd => mixed_perm ((repeat_pair T_good S_good).cons jet_good) hd.le
    ((List.Perm.swap S T []).cons «Y»)
  pair := fun hd => mixed_perm (repeat_pair T_good S_good) hd.le (List.Perm.swap S T [])

end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Projection
variable (p : Projection)
abbrev π := generic p.e Ω
abbrev image (P : Ideal R) := P.map p.π
abbrev D := paddedBox fourSlots (Generic 1) (rest p.o Atlas71.Physical.Revised.limits)
abbrev jet := liftSystem (Generic 1) p.π «Y»
def β : ℚ := p.m / 88024
def I (P : Ideal R) := mixed P [«Y»,«Y»,p.u] / 88024^2
def H (P : Ideal R) := degreeG P / 2 + p.I P / (4*p.β)
def surf (P : Ideal R) := mixed P [«Y»,p.u] / 88024
def count (P : Ideal R) := mixed P [p.u]
def W : ℕ := spaceMass 4 (rest p.o Atlas71.Physical.Revised.limits)
theorem β_pos : 0 < p.β := div_pos (Nat.cast_pos.mpr p.pos) (by norm_num)
theorem W_expr : (p.W:ℚ) = 4*p.β*Dual.V*88024^4 := by
  rw [W,spaceMass,Fin.prod_univ_one,p.lim,β,Dual.V]
  norm_num [Nat.factorial]
  ring
theorem dimension (hp : P.IsPrime) (hi : independent p.e P) :
    dim (p.image P) + 1 = dim P := by
  rw [generic_dimension p.e hp hi,Fintype.card_fin,Nat.add_comm]
theorem center (hp : P.IsPrime) (hi : independent p.e P) :
    (p.image P).comap p.π = P := (generic_prime p.e hp hi).2
theorem prime (hp : P.IsPrime) (hi : independent p.e P) :
    (p.image P).IsPrime := (generic_prime p.e hp hi).1
theorem degree_parent (hp : Parent P axis) :
    deg (p.image P) p.D = 88024^2 * (p.I P + 2*p.β*degreeG P) := by
  have hi := p.ind hp.prime hp.seeds
  have hd := p.dimension hp.prime hi
  rw [hp.size] at hd
  have he : dim (p.image P) = 2 := by omega
  have hf := jet_good.mul (p.gv.pow p.m)
  have hh := p.proj hp.prime hi (repeat_pair hf hf) hp.size.le
  rw [deg,he]
  simp only [D,p.frame,List.replicate_succ,List.replicate_zero]
  simp only [List.map_cons,List.map_nil] at hh
  rw [show p.image P = P.map (generic p.e Ω) from rfl,←hh,full_seed p.gu jet_good p.gv hp.size,
    p.drop hp.prime hp.size hp.seeds,p.both hp.size,degreeG,I,β]
  ring
theorem degree_H (hp : Parent P axis) :
    deg (p.image P) p.D = 88024^2 * (4*p.β*p.H P) := by
  rw [p.degree_parent hp,H]
  have := p.β_pos
  field_simp
  ring
theorem cross_parent (hp : Parent P axis) :
    mixed (p.image P) [p.D,p.jet] = 88024^2 * (p.I P + p.β*degreeG P) := by
  have hi := p.ind hp.prime hp.seeds
  have hf := jet_good.mul (p.gv.pow p.m)
  have hh := p.proj hp.prime hi (repeat_pair hf jet_good) hp.size.le
  simp only [List.map_cons,List.map_nil] at hh
  rw [D,p.frame]
  exact hh.symm.trans (by rw [cross_seed p.gu jet_good p.gv hp.size,p.both hp.size,degreeG,I,β];ring)
theorem degree_surf (hp : Surface P) :
    deg (p.image P) p.D = 88024 * (p.surf P + p.β*surfaceN P) := by
  have hi := p.ind hp.prime hp.seeds
  have hd := p.dimension hp.prime hi
  rw [hp.size] at hd
  have he : dim (p.image P) = 1 := by omega
  have hf := jet_good.mul (p.gv.pow p.m)
  have hh := p.proj hp.prime hi (L:=[«Y» * p.v^p.m]) (by simpa [ProperList] using hf) hp.size.le
  rw [deg,he,D,p.frame,List.replicate_succ,List.replicate_zero]
  exact hh.symm.trans (by rw [single_seed p.gu jet_good p.gv hp.size,p.pair hp.size,surf,surfaceN,β];ring)
theorem surf_jet (hp : Surface P) : deg (p.image P) p.jet = 88024*p.surf P := by
  have hi := p.ind hp.prime hp.seeds
  have hd := p.dimension hp.prime hi
  rw [hp.size] at hd
  have he : dim (p.image P) = 1 := by omega
  have hh := p.proj hp.prime hi (L:=[«Y»]) (by simpa [ProperList] using jet_good) hp.size.le
  rw [deg,he,List.replicate_succ,List.replicate_zero]
  exact hh.symm.trans (by rw [mixed_perm (I:=P) (repeat_pair p.gu jet_good) hp.size.le
    (List.Perm.swap «Y» p.u []),surf];ring)
theorem degree_line (hp : Line P) : deg (p.image P) p.D = p.count P := by
  have hd := p.dimension hp.prime (p.line hp)
  rw [hp.size] at hd
  rw [deg,show dim (p.image P) = 0 by omega,List.replicate_zero]
  exact (p.proj hp.prime (p.line hp) (L:=[]) (by simp [ProperList]) hp.size.le).symm
end Projection

end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
theorem tuned_mass : (spaceMass 3 (rest orderBoth Atlas71.Physical.Revised.limits):ℚ) = Dual.V * 88024^3 := by
  norm_num [spaceMass,Dual.V,Nat.factorial]
theorem tuned_jet (hs : ScaleEq G C E) (hp : Parent P axis) :
    multiplier axis E*degreeG P / (E*Dual.V) * (spaceMass 3 (rest orderBoth Atlas71.Physical.Revised.limits):ℚ) /
      (Atlas71.Physical.factor C)^2 * normal2 axis G C = deg (P.map (generic slots Ω)) tunedBase := by
  rw [hs.norm,tuned_mass,tuned_degree hp,Dual.V]
  ring
namespace Projection
variable (p : Projection)
def surfQ (E : ℚ) (P : Ideal R) := (p.surf P + p.β*surfaceN P) / (4*p.β*Dual.V*E)
def lineQ (E : ℚ) (P : Ideal R) := p.count P / (4*p.β*Dual.V*E^2)
def actual (E : ℚ) (axis : Bool) (P : Ideal R) := multiplier axis E * p.H P
theorem actual_nn (he : 0 < E) (hp : Parent P axis) : 0 ≤ p.actual E axis P := by
  have hI : 0 ≤ p.I P := div_nonneg
    (mixed_nonneg ((repeat_pair jet_good p.gu).cons jet_good) hp.size.le) (by norm_num)
  exact mul_nonneg (mult_pos he axis).le (add_nonneg (div_nonneg (degreeG_nn hp) (by norm_num))
    (div_nonneg hI (mul_pos (by norm_num) p.β_pos).le))
theorem surf_nn (hp : Surface P) : 0 ≤ p.surf P :=
  div_nonneg (mixed_nonneg (repeat_pair jet_good p.gu) hp.size.le) (by norm_num)
theorem surfQ_nn (he : 0 < E) (hp : Surface P) : 0 ≤ p.surfQ E P := by
  have hn : 0 ≤ surfaceN P := mixed_nonneg seeds_proper hp.size.le
  have := p.β_pos
  have := Dual.V_pos
  exact div_nonneg (add_nonneg (p.surf_nn hp) (mul_nonneg p.β_pos.le hn)) (by positivity)
theorem lineQ_nn (he : 0 < E) (hp : Line P) : 0 ≤ p.lineQ E P := by
  have := p.β_pos
  have := Dual.V_pos
  exact div_nonneg (mixed_nonneg (l:=[p.u]) (by simpa [ProperList] using p.gu) hp.size.le) (by positivity)
theorem weight_parent (hs : ScaleEq G C E) (hp : Parent P axis) :
    p.actual E axis P / (E*Dual.V) * p.W / (Atlas71.Physical.factor C)^2 * normal2 axis G C =
      deg (p.image P) p.D := by
  rw [actual,hs.norm,p.W_expr,p.degree_H hp,Dual.V]
  ring
theorem weight_surf (hs : ScaleEq G C E) (hp : Surface P) :
    p.surfQ E P * p.W / (Atlas71.Physical.factor C)^3 * (C*C*G:ℕ) = deg (p.image P) p.D := by
  rw [surfQ,p.W_expr,p.degree_surf hp,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio]
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have := hs.large
  have := p.β_pos
  have := Dual.V_pos
  field_simp
theorem weight_line (hs : ScaleEq G C E) (hp : Line P) :
    p.lineQ E P * p.W / (Atlas71.Physical.factor C)^4 * (C*C*G^2:ℕ) = deg (p.image P) p.D := by
  rw [lineQ,p.W_expr,p.degree_line hp,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio]
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have := hs.large
  have := p.β_pos
  have := Dual.V_pos
  field_simp
end Projection

end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Projection
variable (p : Projection) {M : Ideal (MvPolynomial (Fin 4) (Generic 1))}
theorem direct : Restriction p.π := restricted p.e Ω
theorem child_ind (h : Child P k) : independent p.e P :=
  h.elim (fun hl => p.line hl.2) (fun hs => p.ind hs.2.prime hs.2.seeds)
theorem shift (hm : M.IsPrime) : dim (M.comap p.π) = dim M + 1 := by
  have h := project_dimension (fraction_model Ω (Fin 1)) (generic_right p.e Ω)
    (fun i => ⟨p.e (.inl i),generic_left p.e Ω i⟩) hm (parameter_trdeg Ω (Fin 1))
  rw [Fintype.card_fin,Nat.add_comm] at h
  exact h
theorem compare (hp : P.IsPrime) (hi : independent p.e P) (hj : J.IsPrime)
    (hj' : independent p.e J) (h : p.image P ≤ p.image J) : P ≤ J := by
  have he := Ideal.comap_mono (f:=p.π) h
  rwa [p.center hp hi,p.center hj hj'] at he
theorem lift_strict (hp : P.IsPrime) (hi : independent p.e P) (h : M < p.image P) :
    M.comap p.π < P := by
  conv_rhs => rw [← p.center hp hi]
  exact lt_of_le_not_ge (Ideal.comap_mono h.le) (fun he => h.not_ge (p.direct.eq_le he))
theorem height_eq (hp : P.IsPrime) (hi : independent p.e P) :
    height N p.π (unitC C) (p.image P) = age N C P := by
  rw [height,p.center hp hi]; rfl
theorem depth_parent (hp : Parent P axis) (ht : Early N C P z s x)
    (a : ℚ) (hm : M.IsPrime) (h : M < p.image P) (hd : dim M < 4) :
    parentFloor a z s (dim M) ≤ height N p.π (unitC C) M := by
  have hl := p.lift_strict hp.prime (p.ind hp.prime hp.seeds) h
  have hh := dim_strict (hm.comap p.π) hl hp.prime.ne_top
  rw [hp.size,p.shift hm] at hh
  have he : dim M = 3 := by omega
  rw [he]
  exact ht.2 _ (hm.comap _) hl (by rw [p.shift hm,he])
theorem depth_child (hp : Child P k) (ht : Later N C P k z s b r)
    (a : ℚ) (hm : M.IsPrime) (h : M < p.image P) (hd : dim M < 4) :
    childFloor a z s r (dim M) ≤ height N p.π (unitC C) M := by
  have hl := p.lift_strict hp.prime (p.child_ind hp) h
  have hh := dim_strict (hm.comap p.π) hl hp.prime.ne_top
  rw [hp.size,p.shift hm] at hh
  have h₀ : 1 ≤ dim M := by omega
  interval_cases he : dim M
  · exact ht.2.2.2 _ (hm.comap _) hl (by rw [p.shift hm,he])
  · exact ht.2.2.1 _ (hm.comap _) hl (by rw [p.shift hm,he])
  · exact ht.2.1 _ (hm.comap _) hl (by rw [p.shift hm,he])
end Projection

end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Projection
variable (p : Projection)
def cost (E : ℚ) (P : Ideal R) (k : ℕ) := if k = 0 then p.lineQ E P else p.surfQ E P
def scaleChild (G C k : ℕ) := C*C*G^(2-k)
theorem parent_probe (q : Weigh N G C) (hp : Parent P axis) :
    ∃ Q : Probe N p.π (p.image P) 4 (normal2 axis G C), Accounts Q 1 := by
  have hi := p.ind hp.prime hp.seeds
  apply q.parent p.direct (p.prime hp.prime hi) _ _ rfl
  · rw [p.center hp.prime hi]; exact hp
  · rw [p.center hp.prime hi]; exact p.dimension hp.prime hi
theorem child_probe (q : Weigh N G C) (hp : Child P k) :
    ∃ Q : Probe N p.π (p.image P) 4 (scaleChild G C k), Accounts Q 1 := by
  have hi := p.child_ind hp
  have hc := p.center hp.prime hi
  have h := q.two p.direct (p.prime hp.prime hi) (by rw [hc];exact hp.light)
    (by rw [hc,hp.size];have := hp.small;omega)
    (r:=1) (by rw [hc];exact p.dimension hp.prime hi) (n:=4) rfl
  rw [hc,hp.size,show 3-(k+1) = 2-k by omega] at h
  exact h
theorem child_nonneg (hs : 0 < E) (hp : Child P k) : 0 ≤ p.cost E P k := by
  rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact p.lineQ_nn hs h
  · exact p.surfQ_nn hs h
theorem weight_child (hs : ScaleEq G C E) (hp : Child P k) :
    p.cost E P k * p.W / (unitC C)^(4-k) * scaleChild G C k = deg (p.image P) p.D := by
  rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact p.weight_line hs h
  · rw [scaleChild,show 2-1=1 by decide,pow_one]
    exact p.weight_surf hs h
theorem site_parent (q : Weigh N G C) (hs : ScaleEq G C E) (hp : Parent P axis)
    (ht : Early N C P z s x) (a : ℚ) :
    Site N p.π p.D (unitC C) p.W 4 (p.image P) x (p.actual E axis P/(E*Dual.V)) 2
      (parentFloor a z s) := by
  have hi := p.ind hp.prime hp.seeds
  obtain ⟨Q,hQ⟩ := p.parent_probe q hp
  exact ⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),
    div_nonneg (p.actual_nn hs.large hp) (mul_pos hs.large Dual.V_pos).le,
    ⟨_,⟨Q⟩,(p.weight_parent hs hp).le⟩,
    (p.height_eq hp.prime hi).le.trans ht.1,fun _ => p.depth_parent hp ht a⟩
theorem site_child (q : Weigh N G C) (hs : ScaleEq G C E) (hp : Child P k)
    (ht : Later N C P k z s b r) (a : ℚ) :
    Site N p.π p.D (unitC C) p.W 4 (p.image P) (baseTime z b k) (p.cost E P k) k
      (childFloor a z s r) := by
  have hi := p.child_ind hp
  obtain ⟨Q,hQ⟩ := p.child_probe q hp
  exact ⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),p.child_nonneg hs.large hp,
    ⟨_,⟨Q⟩,(p.weight_child hs hp).le⟩,
    (p.height_eq hp.prime hi).le.trans ht.1,fun _ => p.depth_child hp ht a⟩
theorem parent_mass (q : Weigh N G C) (hp : Parent P axis) (hj : Child J k) (h : P ≤ J)
    {Q : Probe N p.π (p.image J) 4 l} (hq : Accounts Q 1) :
    (normal2 axis G C:ℚ) ≤ Q.T.mass 2 (p.image P) := by
  have hi := p.ind hp.prime hp.seeds
  have hc := p.center hp.prime hi
  have hd := Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size)
  change dim (p.image P) = 2 at hd
  have hr := hq (p.image P) (p.prime hp.prime hi) (Ideal.map_mono h)
    (by rw [hc,hd,hp.size]) (by omega)
  rw [hc,hd] at hr
  exact hr _ (q.floor hp)
end Projection

end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
def baseProjection : Lens (Fin 3) (Fin 0) (Fin 2) where
  e := slots
  u := threeSlots
  lim := rest orderBoth Atlas71.Physical.Revised.limits
  n := 1
  card := Fintype.card_fin _
  add := by simp
  coeff := 1
  positive := zero_lt_one
  magnitude := intrinsic
  price := alignBoth.first_rate _
  rel := by intro F;rw [one_mul]
  dvd := intrinsic_dvd
  primary := fun hp => independent_slots hp.seeds
  bill := fun E axis P => multiplier axis E*degreeG P
  nn := fun he hp => mul_nonneg (mult_pos he _).le (degreeG_nn hp)
  degree := tuned_jet
def Projection.rate (p : Projection) (F : R) := 3/4 * intrinsic F +
  (wt (seedF slots (p.o (.inl 0))) F:ℚ)*88024 / (4*((rest p.o Atlas71.Physical.Revised.limits 0:ℚ)+1))
def Projection.lens (p : Projection) : Lens (Fin 4) (Fin 1) (Fin 1) where
  e := p.e
  u := fourSlots
  lim := rest p.o Atlas71.Physical.Revised.limits
  n := 2
  card := Fintype.card_fin _
  add := by simp
  coeff := 3/4
  positive := by norm_num
  magnitude := p.rate
  price := p.h.other_rate _
  rel := by intro F;unfold rate;exact le_add_of_nonneg_right (by positivity)
  dvd := by
    intro F H hd hn
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (intrinsic_dvd hd hn) (by norm_num)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (wt_divisor (seedF_add slots _) hd hn)) (by norm_num)
  primary := fun hp => p.ind hp.prime hp.seeds
  bill := p.actual
  nn := p.actual_nn
  degree := p.weight_parent

end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Projection
variable (p : Projection)
variable {ι : Type} {U₀ : Finset ι} {M : ι → Ideal R}
variable {f : ι → Bool} {t : ι → ℚ} {d₀ : ι → ℕ}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
def payment (E b r : ℚ) (P : Ideal R) (k : ℕ) := share b k r (p.cost E P k)
theorem pay_nn (hs : 0 < E) (hb : 0 ≤ b) (hr : 0 ≤ r) (hp : Child P k) :
    0 ≤ p.payment E b r P k := by
  have := p.child_nonneg hs hp
  unfold payment share
  split <;> positivity
theorem coarse (q : Weigh N G C) (hs : ScaleEq G C E) (hz : 0 ≤ z) (hs' : 0 < s)
    (hF : Focus N p.π fourSlots (rest p.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Parent (M i) (f i))
    (ht : ∀ i ∈ U₀, Early N C (M i) z s (t i)) (hl : ∀ i ∈ U₀, z ≤ t i) :
    CoarseSource rows z s (E*Dual.V) U₀ (fun i => p.actual E (f i) (M i)) t := by
  refine hF.coarse (L:=fun i => p.image (M i)) hs' hz (mul_pos hs.large Dual.V_pos) ?_
    (fun i hi => p.site_parent q hs (hp i hi) (ht i hi)) hl
  intro i hi j hj h
  have h₁ := hp i hi
  have h₂ := hp j hj
  have h₃ := p.compare h₁.prime (p.ind h₁.prime h₁.seeds) h₂.prime (p.ind h₂.prime h₂.seeds) h
  exact hn hi hj (prime_eq_of_dim h₁.prime h₂.prime.ne_top h₃ (by rw [h₁.size,h₂.size]))
theorem child_compare (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i)) :
    ∀ i ∈ U₀, ∀ j ∈ U₀, p.image (M i) ≤ p.image (M j) → i = j := by
  intro i hi j hj h
  exact hn i hi j hj (p.compare (hp i hi).prime (p.child_ind (hp i hi)) (hp j hj).prime
    (p.child_ind (hp j hj)) h)
end Projection

end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual (val)
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor
structure WindowSurvey (N : Net Ω (Fin 5)) (G C : ℕ) (E : ℚ) {M : ℕ}
    (tab : Layers (val M)) : Prop where
  weights : Weigh N G C
  scale : ScaleEq G C E
  box : ∀ j, N.V j ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits
  five : Focus N (AlgHom.id Ω R) slots Atlas71.Physical.Revised.limits (unitC C) 5 tab
  base : Focus N (generic slots Ω) threeSlots (rest orderBoth Atlas71.Physical.Revised.limits) (unitC C) 3 tab
  left : Focus N (generic slotsS Ω) fourSlots (rest orderS Atlas71.Physical.Revised.limits) (unitC C) 4 tab
  right : Focus N (generic slotsT Ω) fourSlots (rest orderT Atlas71.Physical.Revised.limits) (unitC C) 4 tab
  raw : ∀ i < tab.n, ∃ j : ℕ, (j:ℚ)/unitC C = tab.level i ∧
    tab.R i ≤ 6 * (finrank Ω (N.V j):ℚ) / (92151602049024 * ∏ u, ((Atlas71.Physical.Revised.limits u:ℚ)+1))
end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance tunedCrossInf1 : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance tunedCrossInf2 : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem tuned_transverse_width (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (q : LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) 3 r d)
    (p : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r e) :
    4*ratio e 1 - 3*ratio d 1 = ((wt (seedF slots 1) f : ℚ)+1)/276800 := by
  obtain ⟨a,ha,ha',haj,hai,_⟩ := LayerData.first_width (n:=1) alignBoth hc hpr hf ht q
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignS hc hpr hf ht p
  have ht₃ := unit3 (E:=threeSlots) (rest orderBoth Atlas71.Physical.Revised.limits) ha
  have ht₄ := unit4 (E:=fourSlots) (rest orderS Atlas71.Physical.Revised.limits) hb
  have hd : d 0 = spaceMass 3 (rest orderBoth Atlas71.Physical.Revised.limits) := q.volume
  have he : e 0 = spaceMass 4 (rest orderS Atlas71.Physical.Revised.limits) := p.volume
  have hi : orderS (.inl 0) = 1 := rfl
  have hl : rest orderS Atlas71.Physical.Revised.limits 0 = 276799 := rfl
  rw [ha',haj,hai,← hd] at ht₃
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₃ ht₄
  unfold ratio
  push_cast at ht₄
  rw [mul_div_right_comm] at ht₃ ht₄
  linarith only [ht₃,ht₄]
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance tunedCrossInf3 : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem tuned_transverse_count (hc : c ≠ 0) [Module.Finite Ω V]
    (hf : f ∈ V) (ht : Attains slots V f)
    (hv : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits) :
    finrank Ω (multiple c V) ≤ 3120000*(wt (seedF slots 1) f+1) *
      finrank (Generic 2) (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) := by
  have h := alignBoth.rank MonomialOrder.lex ht.2
  rw [rank_multiple_eq hc,lift_multiple,
    rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slots Ω)).mpr hc)]
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [Fin.prod_univ_two]
  change (wt (seedF slots 0) f+1)*(wt (seedF slots 1) f+1) ≤ _
  have hs : wt (seedF slots 0) f ≤ 3119999 := ((box_mem slots).mp (hv hf)).2.2 0
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)

theorem tuned_transverse_rank
    (hv : U ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
    (hr : r ≤ 6 * (finrank Ω U:ℚ) / (92151602049024 * ∏ u, ((Atlas71.Physical.Revised.limits u:ℚ)+1)))
    (q : LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 2) (generic slots Ω) U) 3 r d)
    (p : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r e) :
    r ≤ min 1 (4*p.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 2) (generic slots Ω) U = ⊥ := by simp [liftSystem,hz]
    apply q.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hn
  let V := discount U c
  have hV : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits :=
    fun _ h => divide_box slots hc (hv h)
  have := (box_good slots Ω 88021 28892 Atlas71.Physical.Revised.limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hV
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hn hdiv)).choose
  have he : multiple c V = U := multiple_discount U hdiv
  have hw := tuned_transverse_width (d:=d) (e:=e) (r:=r) hc hpr hf ht
    (by rw [he];exact q) (by rw [he];exact p)
  have hc' := tuned_transverse_count hc hf ht hV
  rw [he] at hc'
  have hm := q.full_rank MonomialOrder.lex (alignBoth.box_le hv)
  have ht' : wt (seedF slots 1) f ≤ 276799 := ((box_mem slots).mp (hV hf)).2.2 1
  have hl : ((wt (seedF slots 1) f:ℚ)+1)/276800 ≤ 1 := by
    have : (wt (seedF slots 1) f:ℚ) ≤ 276799 := by exact_mod_cast ht'
    linarith
  change r ≤ min 1 (4*ratio e 1 - 3*ratio d 1)*ratio d 3
  rw [hw,min_eq_right hl]
  refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
  have hh := Nat.cast_le (α:=ℚ) |>.mpr hc'
  norm_num [Fin.prod_univ_two,Atlas71.Physical.Revised.limits] at hh ⊢
  linarith only [hh]
end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {M : ℕ} {tab : Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor

theorem WindowSurvey.cross (ss : WindowSurvey N G C E tab) {i t j : ℕ} {d f : ℕ → ℕ}
    (hi : i < tab.n) (ht : (t:ℚ)/unitC C = tab.level i)
    (hj : (j:ℚ)/unitC C = tab.level i)
    (q : LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
    (u : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (N.V j)) 4 (tab.R i) f) :
    tab.R i ≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  obtain ⟨k,hk,hr⟩ := ss.raw i hi
  have hu (a b : ℕ) (he : (a:ℚ)/unitC C = b/unitC C) : a = b := by
    have h := congrArg (fun x : ℚ => x*unitC C) he
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  have h₁ := hu j t (hj.trans ht.symm)
  have h₂ := hu k t (hk.trans ht.symm)
  subst j k
  exact tuned_transverse_rank (ss.box t) hr q u

theorem WindowSurvey.synchronized (ss : WindowSurvey N G C E tab) {i : ℕ}
    (hi : i < tab.n) (hr : 0 < tab.R i) :
    ∃ (t : ℕ) (d f : ℕ → ℕ), t ≤ N.T ∧ (t:ℚ)/unitC C = tab.level i ∧
      ∃ (q : LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
        (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
        (u : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
        (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) f),
        tab.R i ≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  obtain ⟨t,d,ht,he,q⟩ := ss.base.layer i hi hr
  obtain ⟨j,f,_,hj,u⟩ := ss.left.layer i hi hr
  have hh : j = t := by
    have h := congrArg (fun x : ℚ => x*unitC C) (hj.trans he.symm)
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  subst j
  exact ⟨t,d,f,ht,he,q,u,ss.cross hi he he q u⟩
end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance tunedRevInf1 : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem tuned_reverse_width (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (hv : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
    (q : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r d)
    (p : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r e) :
    ((wt (seedF slots 1) f : ℚ)+1)/276800 ≤ min 1 (1+4*ratio e 1-4*ratio d 1) := by
  obtain ⟨a,ha,ha',haj,hai,has⟩ := LayerData.first_width (n:=2) alignT hc hpr hf ht q
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignS hc hpr hf ht p
  have ht₃ := unit4 (E:=fourSlots) (rest orderT Atlas71.Physical.Revised.limits) ha
  have ht₄ := unit4 (E:=fourSlots) (rest orderS Atlas71.Physical.Revised.limits) hb
  have hd : d 0 = spaceMass 4 (rest orderT Atlas71.Physical.Revised.limits) := q.volume
  have he : e 0 = spaceMass 4 (rest orderS Atlas71.Physical.Revised.limits) := p.volume
  have hi : orderS (.inl 0) = 1 := rfl
  have hl : rest orderS Atlas71.Physical.Revised.limits 0 = 276799 := rfl
  have hi' : orderT (.inl 0) = 0 := rfl
  have hl' : rest orderT Atlas71.Physical.Revised.limits 0 = 3119999 := rfl
  rw [ha',haj,hai,has 0,hi',hl',← hd] at ht₃
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₃ ht₄
  unfold ratio
  push_cast at ht₃ ht₄
  rw [mul_div_right_comm] at ht₃ ht₄
  have h₀ : (wt (seedF slots 0) f:ℚ) ≤ 3119999 := by
    exact_mod_cast (show wt (seedF slots 0) f ≤ 3119999 from ((box_mem slots).mp (hv hf)).2.2 0)
  have h₁ : (wt (seedF slots 1) f:ℚ) ≤ 276799 := by
    exact_mod_cast (show wt (seedF slots 1) f ≤ 276799 from ((box_mem slots).mp (hv hf)).2.2 1)
  exact le_min (by linarith only [h₁]) (by linarith only [ht₃,ht₄,h₀])

theorem tuned_reverse_rank
    (hv : U ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
    (hr : r ≤ 6 * (finrank Ω U:ℚ) / (92151602049024 * ∏ u, ((Atlas71.Physical.Revised.limits u:ℚ)+1)))
    (q : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r d)
    (p : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r e) :
    r ≤ min 1 (1+4*p.four.r₁-4*q.four.r₁)*q.four.r₄ := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 1) (generic slotsT Ω) U = ⊥ := by simp [liftSystem,hz]
    apply q.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hn
  let V := discount U c
  have hV : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits :=
    fun _ h => divide_box slots hc (hv h)
  have := (box_good slots Ω 88021 28892 Atlas71.Physical.Revised.limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hV
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hn hdiv)).choose
  have he : multiple c V = U := multiple_discount U hdiv
  have hw := tuned_reverse_width (d:=d) (e:=e) (r:=r) hc hpr hf ht hV
    (by rw [he];exact q) (by rw [he];exact p)
  have hc' : finrank Ω (multiple c V) ≤ (wt (seedF slots 1) f+1) *
      finrank (Generic 1) (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) := by
    rw [rank_multiple_eq hc,lift_multiple,
      rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slotsT Ω)).mpr hc)]
    have hh := alignT.rank MonomialOrder.lex ht.2
    rw [Fin.prod_univ_one] at hh
    exact hh
  rw [he] at hc'
  have hm := q.full_rank MonomialOrder.lex (alignT.box_le hv)
  change r ≤ min 1 (1+4*ratio e 1 - 4*ratio d 1)*ratio d 4
  refine hr.trans (le_trans ?_ (mul_le_mul hw hm (by positivity) (le_trans (by positivity) hw)))
  have hh := Nat.cast_le (α:=ℚ) |>.mpr hc'
  have hl' : rest orderT Atlas71.Physical.Revised.limits 0 = 3119999 := rfl
  rw [Fin.prod_univ_one,hl']
  norm_num [Fin.prod_univ_two,Atlas71.Physical.Revised.limits] at hh ⊢
  linarith only [hh]
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {M : ℕ} {tab : Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor

theorem WindowSurvey.reverseSynchronized (ss : WindowSurvey N G C E tab) {i : ℕ}
    (hi : i < tab.n) (hr : 0 < tab.R i) :
    ∃ (t : ℕ) (d f : ℕ → ℕ), t ≤ N.T ∧ (t:ℚ)/unitC C = tab.level i ∧
      ∃ (q : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
        (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) d)
        (u : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
        (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) f),
        tab.R i ≤ min 1 (1+4*u.four.r₁-4*q.four.r₁)*q.four.r₄ := by
  obtain ⟨t,d,ht,he,q⟩ := ss.right.layer i hi hr
  obtain ⟨j,f,_,hj,u⟩ := ss.left.layer i hi hr
  obtain ⟨k,hk,hm⟩ := ss.raw i hi
  have hu (a : ℕ) (he' : (a:ℚ)/unitC C = tab.level i) : a = t := by
    have h := congrArg (fun x : ℚ => x*unitC C) (he'.trans he.symm)
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  have h₁ := hu j hj
  have h₂ := hu k hk
  subst j k
  exact ⟨t,d,f,ht,he,q,u,tuned_reverse_rank (ss.box t) hm q u⟩
end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance otherInf1 : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance otherInf2 : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem other_width (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (q : LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) 3 r d)
    (p : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r e) :
    4*ratio e 1 - 3*ratio d 1 = ((wt (seedF slots 0) f : ℚ)+1)/3120000 := by
  obtain ⟨a,ha,ha',haj,hai,_⟩ := LayerData.first_width (n:=1) alignBoth hc hpr hf ht q
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignT hc hpr hf ht p
  have ht₃ := unit3 (E:=threeSlots) (rest orderBoth Atlas71.Physical.Revised.limits) ha
  have ht₄ := unit4 (E:=fourSlots) (rest orderT Atlas71.Physical.Revised.limits) hb
  have hd : d 0 = spaceMass 3 (rest orderBoth Atlas71.Physical.Revised.limits) := q.volume
  have he : e 0 = spaceMass 4 (rest orderT Atlas71.Physical.Revised.limits) := p.volume
  have hi : orderT (.inl 0) = 0 := rfl
  have hl : rest orderT Atlas71.Physical.Revised.limits 0 = 3119999 := rfl
  rw [ha',haj,hai,← hd] at ht₃
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₃ ht₄
  unfold ratio
  push_cast at ht₄
  rw [mul_div_right_comm] at ht₃ ht₄
  linarith only [ht₃,ht₄]
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance otherInf3 : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem other_count (hc : c ≠ 0) [Module.Finite Ω V]
    (hf : f ∈ V) (ht : Attains slots V f)
    (hv : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits) :
    finrank Ω (multiple c V) ≤ 276800*(wt (seedF slots 0) f+1) *
      finrank (Generic 2) (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) := by
  have h := alignBoth.rank MonomialOrder.lex ht.2
  rw [rank_multiple_eq hc,lift_multiple,
    rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slots Ω)).mpr hc)]
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [Fin.prod_univ_two]
  change (wt (seedF slots 0) f+1)*(wt (seedF slots 1) f+1) ≤ _
  rw [Nat.mul_comm (wt (seedF slots 0) f+1)]
  have hs : wt (seedF slots 1) f ≤ 276799 := ((box_mem slots).mp (hv hf)).2.2 1
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)

theorem other_rank
    (hv : U ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
    (hr : r ≤ 6 * (finrank Ω U:ℚ) / (92151602049024 * ∏ u, ((Atlas71.Physical.Revised.limits u:ℚ)+1)))
    (q : LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 2) (generic slots Ω) U) 3 r d)
    (p : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r e) :
    r ≤ min 1 (4*p.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 2) (generic slots Ω) U = ⊥ := by simp [liftSystem,hz]
    apply q.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hn
  let V := discount U c
  have hV : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits :=
    fun _ h => divide_box slots hc (hv h)
  have := (box_good slots Ω 88021 28892 Atlas71.Physical.Revised.limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hV
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hn hdiv)).choose
  have he : multiple c V = U := multiple_discount U hdiv
  have hw := other_width (d:=d) (e:=e) (r:=r) hc hpr hf ht
    (by rw [he];exact q) (by rw [he];exact p)
  have hc' := other_count hc hf ht hV
  rw [he] at hc'
  have hm := q.full_rank MonomialOrder.lex (alignBoth.box_le hv)
  have ht' : wt (seedF slots 0) f ≤ 3119999 := ((box_mem slots).mp (hV hf)).2.2 0
  have hl : ((wt (seedF slots 0) f:ℚ)+1)/3120000 ≤ 1 := by
    have : (wt (seedF slots 0) f:ℚ) ≤ 3119999 := by exact_mod_cast ht'
    linarith
  change r ≤ min 1 (4*ratio e 1 - 3*ratio d 1)*ratio d 3
  rw [hw,min_eq_right hl]
  refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
  have hh := Nat.cast_le (α:=ℚ) |>.mpr hc'
  norm_num [Fin.prod_univ_two,Atlas71.Physical.Revised.limits] at hh ⊢
  linarith only [hh]
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {M : ℕ} {tab : Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor

theorem WindowSurvey.otherCross (ss : WindowSurvey N G C E tab) {i t j : ℕ} {d f : ℕ → ℕ}
    (hi : i < tab.n) (ht : (t:ℚ)/unitC C = tab.level i)
    (hj : (j:ℚ)/unitC C = tab.level i)
    (q : LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
    (u : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (N.V j)) 4 (tab.R i) f) :
    tab.R i ≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  obtain ⟨k,hk,hr⟩ := ss.raw i hi
  have hu (a b : ℕ) (he : (a:ℚ)/unitC C = b/unitC C) : a = b := by
    have h := congrArg (fun x : ℚ => x*unitC C) he
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  have h₁ := hu j t (hj.trans ht.symm)
  have h₂ := hu k t (hk.trans ht.symm)
  subst j k
  exact other_rank (ss.box t) hr q u

theorem WindowSurvey.otherSynchronized (ss : WindowSurvey N G C E tab) {i : ℕ}
    (hi : i < tab.n) (hr : 0 < tab.R i) :
    ∃ (t : ℕ) (d f : ℕ → ℕ), t ≤ N.T ∧ (t:ℚ)/unitC C = tab.level i ∧
      ∃ (q : LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
        (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
        (u : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
        (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) f),
        tab.R i ≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  obtain ⟨t,d,ht,he,q⟩ := ss.base.layer i hi hr
  obtain ⟨j,f,_,hj,u⟩ := ss.right.layer i hi hr
  have hh : j = t := by
    have h := congrArg (fun x : ℚ => x*unitC C) (hj.trans he.symm)
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  subst j
  exact ⟨t,d,f,ht,he,q,u,ss.otherCross hi he he q u⟩
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance oppositeInf1 : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem opposite_width (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (hv : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
    (q : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r d)
    (p : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r e) :
    ((wt (seedF slots 0) f : ℚ)+1)/3120000 ≤ min 1 (1+4*ratio e 1-4*ratio d 1) := by
  obtain ⟨a,ha,ha',haj,hai,has⟩ := LayerData.first_width (n:=2) alignS hc hpr hf ht q
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignT hc hpr hf ht p
  have ht₃ := unit4 (E:=fourSlots) (rest orderS Atlas71.Physical.Revised.limits) ha
  have ht₄ := unit4 (E:=fourSlots) (rest orderT Atlas71.Physical.Revised.limits) hb
  have hd : d 0 = spaceMass 4 (rest orderS Atlas71.Physical.Revised.limits) := q.volume
  have he : e 0 = spaceMass 4 (rest orderT Atlas71.Physical.Revised.limits) := p.volume
  have hi : orderT (.inl 0) = 0 := rfl
  have hl : rest orderT Atlas71.Physical.Revised.limits 0 = 3119999 := rfl
  have hi' : orderS (.inl 0) = 1 := rfl
  have hl' : rest orderS Atlas71.Physical.Revised.limits 0 = 276799 := rfl
  rw [ha',haj,hai,has 0,hi',hl',← hd] at ht₃
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₃ ht₄
  unfold ratio
  push_cast at ht₃ ht₄
  rw [mul_div_right_comm] at ht₃ ht₄
  have h₀ : (wt (seedF slots 1) f:ℚ) ≤ 276799 := by
    exact_mod_cast (show wt (seedF slots 1) f ≤ 276799 from ((box_mem slots).mp (hv hf)).2.2 1)
  have h₁ : (wt (seedF slots 0) f:ℚ) ≤ 3119999 := by
    exact_mod_cast (show wt (seedF slots 0) f ≤ 3119999 from ((box_mem slots).mp (hv hf)).2.2 0)
  exact le_min (by linarith only [h₁]) (by linarith only [ht₃,ht₄,h₀])

theorem opposite_rank
    (hv : U ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
    (hr : r ≤ 6 * (finrank Ω U:ℚ) / (92151602049024 * ∏ u, ((Atlas71.Physical.Revised.limits u:ℚ)+1)))
    (q : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r d)
    (p : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r e) :
    r ≤ min 1 (1+4*p.four.r₁-4*q.four.r₁)*q.four.r₄ := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 1) (generic slotsS Ω) U = ⊥ := by simp [liftSystem,hz]
    apply q.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hn
  let V := discount U c
  have hV : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits :=
    fun _ h => divide_box slots hc (hv h)
  have := (box_good slots Ω 88021 28892 Atlas71.Physical.Revised.limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hV
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hn hdiv)).choose
  have he : multiple c V = U := multiple_discount U hdiv
  have hw := opposite_width (d:=d) (e:=e) (r:=r) hc hpr hf ht hV
    (by rw [he];exact q) (by rw [he];exact p)
  have hc' : finrank Ω (multiple c V) ≤ (wt (seedF slots 0) f+1) *
      finrank (Generic 1) (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) := by
    rw [rank_multiple_eq hc,lift_multiple,
      rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slotsS Ω)).mpr hc)]
    have hh := alignS.rank MonomialOrder.lex ht.2
    rw [Fin.prod_univ_one] at hh
    exact hh
  rw [he] at hc'
  have hm := q.full_rank MonomialOrder.lex (alignS.box_le hv)
  change r ≤ min 1 (1+4*ratio e 1 - 4*ratio d 1)*ratio d 4
  refine hr.trans (le_trans ?_ (mul_le_mul hw hm (by positivity) (le_trans (by positivity) hw)))
  have hh := Nat.cast_le (α:=ℚ) |>.mpr hc'
  have hl' : rest orderS Atlas71.Physical.Revised.limits 0 = 276799 := rfl
  rw [Fin.prod_univ_one,hl']
  norm_num [Fin.prod_univ_two,Atlas71.Physical.Revised.limits] at hh ⊢
  linarith only [hh]
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {M : ℕ} {tab : Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor

theorem WindowSurvey.oppositeSynchronized (ss : WindowSurvey N G C E tab) {i : ℕ}
    (hi : i < tab.n) (hr : 0 < tab.R i) :
    ∃ (t : ℕ) (d f : ℕ → ℕ), t ≤ N.T ∧ (t:ℚ)/unitC C = tab.level i ∧
      ∃ (q : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
        (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) d)
        (u : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
        (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) f),
        tab.R i ≤ min 1 (1+4*u.four.r₁-4*q.four.r₁)*q.four.r₄ := by
  obtain ⟨t,d,ht,he,q⟩ := ss.left.layer i hi hr
  obtain ⟨j,f,_,hj,u⟩ := ss.right.layer i hi hr
  obtain ⟨k,hk,hm⟩ := ss.raw i hi
  have hu (a : ℕ) (he' : (a:ℚ)/unitC C = tab.level i) : a = t := by
    have h := congrArg (fun x : ℚ => x*unitC C) (he'.trans he.symm)
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  have h₁ := hu j hj
  have h₂ := hu k hk
  subst j k
  exact ⟨t,d,f,ht,he,q,u,opposite_rank (ss.box t) hm q u⟩
end Iris71.Geo
end

namespace Iris71
namespace Motion
open Finset
structure Together (F : Motion) (mode : ℕ) {m : ℚ}
    (L : Layers m) {ι : Type} (I : Finset ι) (w t n : ι → ℚ) (z s c b Q : ℚ) : Prop where
  nonneg : ∀ i ∈ I, 0 ≤ w i
  time : ∀ i ∈ I, 0 ≤ t i
  price : ∀ i ∈ I, F.f*w i ≤ n i
  layer : ∀ J ⊆ I, 0 < (∑ i ∈ J, w i) → ∀ i < L.n, 0 < L.R i →
    ∃ (P : Residual4 (L.R i)) (U : Residual3 (L.R i)),
      (z < L.level i → P.atClock (L.level i-z) s c b Q) ∧
      Alignment P mode U ∧
      F.FixedLayer ℕ J w t n (L.R i) (L.level i) U.r₁ U.r₂

theorem Together.source {F : Motion} {mode : ℕ} {m z s c b Q : ℚ} {L : Layers m}
    {ι : Type} {I : Finset ι} {w t n : ι → ℚ} (a : F.Together mode L I w t n z s c b Q) :
    F.Source ℕ L I w t n := by
  refine ⟨a.nonneg,a.time,a.price,?_⟩
  intro J hJ hp i hi hR
  obtain ⟨_,_,_,_,h⟩ := a.layer J hJ hp i hi hR
  exact h.layer

lemma Alignment.same {R : ℚ} (p : Residual4 R) : Alignment p 5 p.toResidual3 := by
  apply Alignment.right
  simp only [add_sub_cancel_right,min_self,one_mul]
  exact p.rank₄

end Motion
end Iris71

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {M : ℕ} {tab : Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor
local instance bothInf : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

def Projection.AtClock (p : Projection) (N : Net Ω (Fin 5)) (C : ℕ) {μ : ℚ} (rows : Layers μ)
    (z s c b Q : ℚ) : Prop :=
  ∀ i < rows.n, 0 < rows.R i → ∀ (j : ℕ) (d : ℕ → ℕ), j ≤ N.T →
    (j:ℚ)/unitC C = rows.level i →
    ∀ hd : LayerData fourSlots (rest p.o Atlas71.Physical.Revised.limits) (liftSystem (Generic 1) p.π (N.V j)) 4 (rows.R i) d,
      z < rows.level i → hd.four.atClock (rows.level i - z) s c b Q

def EitherPane (N : Net Ω (Fin 5)) (C : ℕ) {μ : ℚ} (rows : Layers μ) (z s c b Q : ℚ) : Prop :=
  firstProjection.AtClock N C rows z s c b Q ∨ secondProjection.AtClock N C rows z s c b Q

variable {z s c b Q : ℚ} {κ : Type} {I : Finset κ} {w t n : κ → ℚ} {F : Motion}

theorem WindowSurvey.alignBase (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : baseProjection.FixedSource N C F tab I w t n) :
    F.Together 3 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro J hJ hpos i hi hR
  rcases hp with hp | hp
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.synchronized hi hR
    exact ⟨u.four,q.three,hp i hi hR j f hj he u,.base q.three hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.otherSynchronized hi hR
    exact ⟨u.four,q.three,hp i hi hR j f hj he u,.base q.three hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩

theorem WindowSurvey.alignLeft (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : firstProjection.lens.FixedSource N C F tab I w t n) :
    F.Together 5 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro J hJ hpos i hi hR
  rcases hp with hp | hp
  · obtain ⟨j,d,hj,he,u⟩ := ss.left.layer i hi hR
    exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,.same u.four,
      h.layer J hJ hpos i hi hR j d hj he u⟩
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.oppositeSynchronized hi hR
    exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,.right q.four hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩

theorem WindowSurvey.alignRight (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : secondProjection.lens.FixedSource N C F tab I w t n) :
    F.Together 5 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro J hJ hpos i hi hR
  rcases hp with hp | hp
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.reverseSynchronized hi hR
    exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,.right q.four hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩
  · obtain ⟨j,d,hj,he,u⟩ := ss.right.layer i hi hR
    exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,.same u.four,
      h.layer J hJ hpos i hi hR j d hj he u⟩

end Iris71.Geo
end

/- The stopping time of a child is a separate input from the divisor age.
   This lets a pressure window keep its stopping time when its gate moves. -/
namespace Iris71
variable {u s r b q δ : ℚ}
lemma charge_surface_clock (hu : 0 ≤ u) (hs : 0 < s) (hδ : 0 < δ) (hr : 0 ≤ r) (hrs : r ≤ δ)
    (hq : 0 ≤ q) :
    (r*q) * u * min u s * min u (δ) / δ ≤ q*u*min u s*min u r := by
  apply (div_le_iff₀ (hδ)).mpr
  have hd := le_min hu hs.le
  have h := mul_le_mul_of_nonneg_left (threshold_min hu (hδ) hr hrs)
    (show 0 ≤ q*u*min u s by positivity)
  linarith only [h]
lemma shift_charge_clock (hu : 0 ≤ u) (hs : 0 < s) (hδ : 0 < δ) (hb : 0 ≤ b) :
    u * min u s * min u (δ) / δ ≤
      (u+b) * min (u+b) (s+b) * min (u+b) (δ+b) / (δ+b) := by
  have hc := hδ
  have hd := le_min hu hs.le
  have hds := min_le_right u (δ)
  have hm : min u (δ)*(δ+b) ≤ (min u (δ)+b)*δ := by
    linarith only [mul_le_mul_of_nonneg_right hds hb]
  apply (div_le_div_iff₀ hc (by positivity : 0 < δ+b)).mpr
  rw [min_add_add_right,min_add_add_right]
  have he := le_min hu hc.le
  rw [mul_assoc, mul_assoc (a:=(u+b)*(min u s+b))]
  gcongr <;> linarith
lemma charge_curve_clock (hu : 0 ≤ u) (hs : 0 < s) (hδ : 0 < δ) (hr : 0 ≤ r) (hrs : r ≤ δ)
    (hb : 0 ≤ b) (hq : 0 ≤ q) :
    ((r+b)*b*q) * u * min u s * min u (δ) / δ ≤
      q*(u+b)*min (u+b) (s+b)*b*min (u+b) (r+b) := by
  have hc := hδ
  have h := mul_le_mul_of_nonneg_left (shift_charge_clock hu hs hδ hb)
    (show 0 ≤ (r+b)*b*q by positivity)
  have hh := mul_le_mul_of_nonneg_left
    (threshold_min (add_nonneg hu hb) (add_pos_of_pos_of_nonneg hc hb)
      (add_nonneg hr hb) (add_le_add_left hrs b))
    (show 0 ≤ q*(u+b)*min (u+b) (s+b)*b by positivity)
  rw [← mul_div_assoc, ← mul_div_assoc] at h
  apply le_trans (le_of_eq (by ring : _ = (r+b)*b*q * (u * min u s * min u (δ)) / δ))
  apply h.trans
  apply (div_le_iff₀ (by positivity : 0 < δ+b)).mpr
  linarith only [hh]
end Iris71

noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {a b s r z x u y q m δ : ℚ} {j l : ℕ} {d : ℕ → ℕ}
def childBandClock (u s b δ : ℚ) :=
  band u (if u ≤ s then s else δ) b
def endRunClock (u s b δ : ℚ) := run4 (band u s b) (band u s b * childBandClock u s b δ) (band u s b * childBandClock u s b δ * (b/(u+b)))
def endFeeClock (u s b δ : ℚ) := fee4 (band u s b) (band u s b * childBandClock u s b δ) (band u s b * childBandClock u s b δ * (b/(u+b))) u s
theorem childBandClock_pos (hu : 0 < u) (hs : 0 < s) (hδ : 0 < δ) (hb : 0 ≤ b) : 0 < childBandClock u s b δ :=
  band_pos hu (by split; exact hs; exact hδ) hb
theorem end_factorsClock (hu : 0 < u) (hs : 0 < s) (hδ : 0 < δ) (hb : 0 ≤ b) :
    Factors 4 (endRunClock u s b δ) (endFeeClock u s b δ) := by
  have := band_pos hu hs hb
  have hd := childBandClock_pos hu hs hδ hb
  exact run4_pos this.le (mul_pos this hd).le (by positivity) _ _
theorem child_shiftClock (hu : 0 < u) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hx : z-b ≤ x) (hz : x ≤ z) (hl : l ≤ 1) (hr : r ≤ δ) :
    Balance 4 (z+u) x (childFloor (z+u) z s r) l (endRunClock u s b δ) (endFeeClock u s b δ) := by
  have hb : 0 ≤ b := by linarith
  have ha := band_pos hu hs hb
  have hd := childBandClock_pos hu hs hδ hb
  have hrc : r ≤ (if u ≤ s then s else δ) := by
    split
    · exact hr.trans (hδs)
    exact hr
  refine ⟨by linarith,?_,fun _ hj _ hh => run4_post (by omega : l ≤ 2) le_rfl hj hh⟩
  intro j hj _
  interval_cases j
  · simp only [endRunClock,run4,childFloor,min_eq_right (show z ≤ z+u by linarith)]
    rw [mul_assoc (band u s b * childBandClock u s b δ) (b/(u+b))]
    exact mul_le_mul_of_nonneg_left (end_bound hu hx hz) (mul_pos ha hd).le
  · simp only [endRunClock,run4,childFloor,mul_assoc]
    exact mul_le_mul_of_nonneg_left (band_bound hu hrc hx hz) ha.le
  · simp only [endRunClock,run4,childFloor,one_mul]
    exact band_bound hu le_rfl hx hz
  simp [endRunClock,run4,childFloor]
variable {σ κ K : Type} [Fintype σ] [Fintype κ] [Field K]
variable {E : (Fin 3 ⊕ κ) ≃ σ} {A : κ → ℕ} {V : Submodule K (MvPolynomial σ K)}
variable {R : ℚ}
theorem LayerData.stream_terminalClock (p : LayerData E A V 4 R d) (hu : 0 < u) (hb : 0 ≤ b) (s : ℚ) (hδs : δ ≤ s) :
    stream (endFeeClock u s b δ) 4 (ratio d) =
    if u ≤ s then p.four.pre (b/(u+b)) else p.four.post ((s+b)/(u+b)) ((δ+b)/(u+b)) (b/(u+b)) := by
  rw [endFeeClock,stream_four,p.unit]
  simp only [Iris71.Residual4.pre,Iris71.Residual4.post,LayerData.four,LayerData.three]
  split
  next hs =>
    rw [childBandClock, if_pos hs, band,clip_eq (show 0 < u+b by positivity) (by linarith only [hs])]
    ring
  next hs =>
    have hcs := hδs
    simp only [childBandClock, if_neg hs, band,clip,
      min_eq_right (by linarith only [hs] : s+b ≤ u+b),
      min_eq_right (by linarith only [hs,hcs] : δ+b ≤ u+b)]
    ring
end Atlas71.Multi
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {δ : ℚ}
theorem share_cost_clock (k : ℕ) (hk : k ≤ 1) («Z» : ℚ) (hu : 0 < u) (hs : 0 < s) (hδ : 0 < δ) (hb : 0 ≤ B₀)
    (hl : 0 ≤ x) (hr : x ≤ δ) (hq : 0 ≤ a) :
    share B₀ k x a * u * min u s * min u (δ) / δ ≤
      rise («Z»+u) (baseTime «Z» B₀ k) (childFloor («Z»+u) «Z» s x) a k 4 := by
  interval_cases k
  · simp only [share,baseTime,ite_true]
    rw [curve_rise hu]
    exact Iris71.charge_curve_clock hu.le hs hδ hl hr hb hq
  simp only [share,baseTime,one_ne_zero,ite_false,surface_rise]
  exact Iris71.charge_surface_clock hu.le hs hδ hl hr hq
theorem Clocked.child_bound_clock (hδs : δ ≤ s) (H : Clocked N π D Λ) (ht : t ≤ N.T)
    (p : Stage D (panel N π t) ⊥ 4 d) (he : (t:ℚ)/Λ = «Z»+u)
    (hu : 0 < u) (hs : 0 < s) (hδ : 0 < δ) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π D Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i)) (q i) (k i)
      (childFloor («Z»+u) «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ δ) :
    (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) * u * min u s * min u (δ) / δ ≤ stream (endFeeClock u s B₀ δ) 4 (ratio d) := by
  have hz (i : ι) : «Z»-B₀ ≤ baseTime «Z» B₀ (k i) ∧ baseTime «Z» B₀ (k i) ≤ «Z» := by
    unfold baseTime;split <;> constructor <;> linarith
  have hh' := H.sum ht p he hn hh
    (by
      intro i hi j hj _
      apply (hz i).2.trans
      have := hl i hi
      interval_cases j <;> simp [childFloor] <;> linarith)
    (by intro i _;exact le_rfl) (end_factorsClock hu hs hδ hb)
    (fun i hi => child_shiftClock hu hs hδ hδs (hz i).1 (hz i).2 (hk i hi) (hr i hi))
  apply le_trans _ hh'
  rw [div_eq_mul_inv,sum_mul,sum_mul,sum_mul,sum_mul]
  exact sum_le_sum fun i hi => by
    rw [← div_eq_mul_inv]
    exact share_cost_clock _ (hk _ hi) «Z» hu hs hδ hb (hl i hi) (hr i hi) (hh i hi).nonneg
theorem Clocked.child_layer_clock (H : Clocked N π (paddedBox e F lim) Λ) (ht : t ≤ N.T)
    (p : LayerData e lim (liftSystem F π (N.V t)) 4 R d)
    (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i))
      (q i) (k i) (childFloor a «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ δ) :
    p.four.atClock (a-«Z») s δ B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
  have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
  have hh' := H.child_bound_clock (ℓ:=ℓ) (k:=k) (q:=q) hδs ht p.stage ha (sub_pos.mpr hu) hs hδ hb hn
    (by simpa only [add_sub_cancel] using hh) hk hl hr
  rw [p.stream_terminalClock (sub_pos.mpr hu) hb s hδs] at hh'
  exact hh'
end Atlas71.Multi
end
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Projection
variable (p : Projection)
variable {ι : Type} {U₀ : Finset ι} {M : ι → Ideal R}
variable {f : ι → Bool} {t : ι → ℚ} {d₀ : ι → ℕ}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable {δ : ℚ}
theorem collect_clock (q : Weigh N G C) (hs : ScaleEq G C E) (hs' : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 ≤ b)
    (hF : Focus N p.π fourSlots (rest p.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i))
    (ht : ∀ i ∈ U₀, Later N C (M i) (d₀ i) z s b (t i))
    (hl : ∀ i ∈ U₀, 0 ≤ t i) (hr : ∀ i ∈ U₀, t i ≤ δ) :
    p.AtClock N C rows z s δ b (∑ i ∈ U₀, p.payment E b (t i) (M i) (d₀ i)) := by
  intro i hi hR j d hj he hd hu
  refine hF.clock.child_layer_clock (L:=fun i => p.image (M i))
    (q:=fun i => p.cost E (M i) (d₀ i)) (k:=d₀) (ℓ:=t) hj hd he hu hs' hδ hδs hb
    (p.child_compare hn hp) ?_ (fun i hi => (hp i hi).small) hl hr
  intro i hi
  rw [hd.volume]
  exact p.site_child q hs (hp i hi) (ht i hi) _
end Projection
end Iris71.Geo
end
end

namespace Iris71.Certificate.Window
section
variable {x y r ρ x₀ y₀ m z a T k L g A B D : ℚ}

private theorem agm_pair (x y : ℚ) : 4 * x * y ≤ (x+y)^2 := by
  linarith only [sq_nonneg (x-y)]

private theorem agm_four {x y z : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    256*x*y*z^2 ≤ (x+y+2*z)^4 := by
  have h₁ := mul_le_mul_of_nonneg_right (agm_pair x y) (sq_nonneg (8*z))
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 4*(x+y)*(2*z) by positivity) (agm_pair (x+y) (2*z)) 2
  linarith only [h₁,h₂]

private theorem agm_five {x y z : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3125*x*y*z^3 ≤ (x+y+3*z)^5 := by
  have h₁ := mul_nonneg (sq_nonneg (x-y)) (pow_nonneg hz 3)
  have h₂ := mul_nonneg (sq_nonneg (x+y-2*z))
    (show 0 ≤ 4*(x+y)^3+76*(x+y)^2*z+648*(x+y)*z^2+243*z^3 by positivity)
  linarith only [h₁,h₂]



lemma triangle (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : 3*x+y ≤ 4*g) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    A*x+B*y ≤ min (A+B) (min (4*g*B+max 0 (A-3*B)) ((4*g*A+max 0 (3*B-A))/3)) := by
  refine le_min ?_ (le_min ?_ ?_)
  · exact add_le_add (mul_le_of_le_one_right ha hx') (mul_le_of_le_one_right hb hy')
  · have hu := (mul_le_mul_of_nonneg_right (le_max_right 0 (A-3*B)) hx).trans
      (mul_le_of_le_one_right (le_max_left _ _) hx')
    linarith only [hu,mul_le_mul_of_nonneg_right h hb]
  · have hu := (mul_le_mul_of_nonneg_right (le_max_right 0 (3*B-A)) hy).trans
      (mul_le_of_le_one_right (le_max_left _ _) hy')
    linarith only [hu,mul_le_mul_of_nonneg_right h ha]

lemma square (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hg : g ≤ 1)
    (h : 4*x+y ≤ 1+4*g) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    A*x+B*y ≤ B + A*g + max 0 (A-4*B)*min (1-g) (1/4) := by
  rcases le_total x g with h₁|h₁
  · have hp : 0 ≤ min (1-g) (1/4) := le_min (by linarith) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left h₁ ha,mul_le_of_le_one_right hb hy',
      mul_nonneg (le_max_left 0 (A-4*B)) hp]
  · have hp : x-g ≤ min (1-g) (1/4) := le_min (by linarith) (by linarith)
    have hu := (mul_le_mul_of_nonneg_right (le_max_right 0 (A-4*B)) (sub_nonneg.mpr h₁)).trans
      (mul_le_mul_of_nonneg_left hp (le_max_left _ _))
    linarith only [hu,mul_le_mul_of_nonneg_right h hb]

lemma plane {d : ℕ} (hd : d=2 ∨ d=3) (hX : 0 < x₀) (hY : 0 < y₀)
    (hm : 0 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hh : m^d*x₀*y₀ ≤ x*y*z^d) :
    ((d:ℚ)+2)*m ≤ m*x/x₀ + m*y/y₀ + (d:ℚ)*z := by
  have hw : m^2*m^d ≤ (m*x/x₀)*(m*y/y₀)*z^d := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg m)]
  have ha : 0 ≤ m*x/x₀ := by positivity
  have hb : 0 ≤ m*y/y₀ := by positivity
  rcases hd with rfl|rfl
  · norm_num
    by_contra! h
    have ht := pow_lt_pow_left₀ h (by positivity) (by decide : (4:ℕ) ≠ 0)
    linarith only [ht,hw,agm_four ha hb hz]
  · norm_num
    by_contra! h
    have ht := pow_lt_pow_left₀ h (by positivity) (by decide : (5:ℕ) ≠ 0)
    linarith only [ht,hw,agm_five ha hb hz]

/-- A supporting plane for a motion layer, using either two or three copies
    of the second residual divided by the first. -/
lemma support {d : ℕ} (hd : d=2 ∨ d=3) (hX : 0 < x₀) (hY : 0 < y₀)
    (hm : 0 ≤ m) (hx : 0 < x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (ht : 0 < T) (hk : 0 < k)
    (hcost : (max 0 (L-a*(1-x)))^2 ≤ T^2*(x^2-r))
    (hρ : m^d*x₀*y₀ ≤ ρ) (hv : ρ ≤ x*y*(r/x)^d)
    (ha : (d:ℚ)*motionSlope a T k+T*m/x₀ ≤ 2*d*k*A)
    (hb : T*m/y₀ ≤ 2*d*k*B) :
    2*d*k*(L-a) + ((d:ℚ)+2)*T*m ≤ 2*d*k*(A*x+B*y) := by
  have hh := plane hd hX hY hm hx.le hy (div_nonneg hr hx.le) (hρ.trans hv)
  have hh' := mul_le_mul_of_nonneg_left hh ht.le
  rw [mul_add,mul_add,show T*(m*x/x₀)=T*m/x₀*x by ring,
      show T*(m*y/y₀)=T*m/y₀*y by ring] at hh'
  have h₀ := motion_tangent ht hk.le hx hcost
  linarith only [hh',mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) d),
    mul_le_mul_of_nonneg_right ha hx.le,mul_le_mul_of_nonneg_right hb hy]

end
end Iris71.Certificate.Window

namespace Iris71.Certificate.Window

/-- The old lower witness may stop working as the cutoff increases.
    The high-end charge must be tested at the cutoff used for selection. -/
structure Choice (n : ℕ) (W : ℕ → ℚ → Prop) (priced : ℕ → Prop)
    (q : ℕ → ℚ) (j g : ℕ) : Prop where
  inside : j < n
  adjacent : g = j ∨ g = j+1
  old : W j (q j)
  good : priced g
  ruled : ¬W g (q (j+1))

theorem choose {n : ℕ} {W : ℕ → ℚ → Prop} {priced : ℕ → Prop} {q : ℕ → ℚ}
    (hn : 0 < n) (hw : W 0 (q 0)) (h₀ : priced 0)
    (advance : ∀ i, i+1 < n → W i (q i) → priced i → W i (q (i+1)) → priced (i+1))
    (halt : ∀ i, i+1 = n → W i (q i) → priced i → ¬W i (q (i+1))) :
    ∃ j g, Choice n W priced q j g := by
  classical
  by_contra h
  have step (i : ℕ) (hi : i < n) (a : W i (q i)) (b : priced i) :
      W i (q (i+1)) := by
    by_contra hn
    exact h ⟨i,i,hi,Or.inl rfl,a,b,hn⟩
  have reach (i : ℕ) (hi : i < n) : W i (q i) ∧ priced i := by
    induction i with
    | zero => exact ⟨hw,h₀⟩
    | succ i ih =>
      have lt : i < n := by omega
      obtain ⟨a,b⟩ := ih lt
      have c := advance i hi a b (step i lt a b)
      refine ⟨?_,c⟩
      by_contra hn
      exact h ⟨i,i+1,lt,Or.inr rfl,a,c,hn⟩
  obtain ⟨a,b⟩ := reach (n-1) (by omega)
  exact halt (n-1) (by omega) a b (step _ (by omega) a b)

/-- When a cutoff moves, the pressure used for movement is the previous
    witness. Child charges use the actual selected cutoff. -/
theorem Choice.bound {n j g : ℕ} {W : ℕ → ℚ → Prop} {priced : ℕ → Prop} {q : ℕ → ℚ}
    (h : Choice n W priced q j g)
    (down : ∀ {x y : ℚ}, x ≤ y → W g y → W g x)
    {x : ℚ} (hx : W g x) : x < q (j+1) :=
  lt_of_not_ge (fun hu => h.ruled (down hu hx))

end Iris71.Certificate.Window

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Certificate
variable {N : Net Ω (Fin 5)} {C G : ℕ} {E m z s c b x y : ℚ} {rows : Layers m}
variable {p : Projection}
local notation "unitC" => Atlas71.Physical.factor
local instance clockInf : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

theorem Projection.AtClock.weaken (hw : p.AtClock N C rows z s c b y)
    (hs : 0 < s) (hc : 0 < c) (h : x ≤ y) : p.AtClock N C rows z s c b x :=
  fun i hi hr j d hj he hd hu =>
    (hw i hi hr j d hj he hd hu).weaken (sub_pos.mpr hu) hs hc h

theorem EitherPane.weaken (hw : EitherPane N C rows z s c b y)
    (hs : 0 < s) (hc : 0 < c) (h : x ≤ y) : EitherPane N C rows z s c b x :=
  hw.imp (fun a => a.weaken hs hc h) (fun a => a.weaken hs hc h)

theorem EitherPane.empty (hs : 0 < s) (hc : 0 < c) (hb : 0 ≤ b) :
    EitherPane N C rows z s c b 0 :=
  Or.inl fun _ _ _ _ _ _ _ hd hu => .empty hd.four (sub_pos.mpr hu) hs hc hb

theorem EitherPane.row (hw : EitherPane N C rows z s c b x)
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (i : ℕ) (hi : i < rows.n) (hr : 0 < rows.R i) (hu : z < rows.level i) :
    ∃ P : Residual4 (rows.R i), P.atClock (rows.level i-z) s c b x := by
  rcases hw with hw|hw
  · obtain ⟨j,d,hj,he,hd⟩ := hL.layer i hi hr
    exact ⟨hd.four,hw i hi hr j d hj he hd hu⟩
  obtain ⟨j,d,hj,he,hd⟩ := hR.layer i hi hr
  exact ⟨hd.four,hw i hi hr j d hj he hd hu⟩

def PaneWindow (N : Net Ω (Fin 5)) (C : ℕ) {m : ℚ} (rows : Layers m) (z b : ℚ)
    (s c : ℕ → ℚ) (i : ℕ) (x : ℚ) := EitherPane N C rows z (s i) (c i) b x

variable {qs gap cap : ℕ → ℚ} {n j g : ℕ} {priced : ℕ → Prop}

theorem selectWindow (hn : 0 < n) (h₀ : qs 0 = 0)
    (hg : 0 < gap 0) (hc : 0 < cap 0) (hb : 0 ≤ b) (hfirst : priced 0)
    (advance : ∀ i, i+1 < n → EitherPane N C rows z (gap i) (cap i) b (qs i) → priced i →
      EitherPane N C rows z (gap i) (cap i) b (qs (i+1)) → priced (i+1))
    (halt : ∀ i, i+1 = n → EitherPane N C rows z (gap i) (cap i) b (qs i) → priced i →
      ¬EitherPane N C rows z (gap i) (cap i) b (qs (i+1))) :
    ∃ i k, Window.Choice n (PaneWindow N C rows z b gap cap) priced qs i k :=
  Window.choose hn (by rw [h₀];exact EitherPane.empty hg hc hb) hfirst advance halt

/-- The actual payments need not give the movement witness. This inequality
    applies independently to both panes, even when the selected gate changes. -/
theorem window_payments {ι : Type} {U : Finset ι} {M : ι → Ideal R}
    {d : ι → ℕ} {t : ι → ℚ}
    (h : Window.Choice n (PaneWindow N C rows z b gap cap) priced qs j g)
    (hpane : p = firstProjection ∨ p = secondProjection)
    (hF : Focus N p.π fourSlots (rest p.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (q : Weigh N G C) (hs : ScaleEq G C E) (hsg : 0 < gap g)
    (hcg : 0 < cap g) (hcs : cap g ≤ gap g) (hb : 0 ≤ b)
    (hmon : cap j ≤ cap g)
    (hn : ∀ i ∈ U, ∀ k ∈ U, M i ≤ M k → i = k)
    (hp : ∀ i ∈ U, Child (M i) (d i))
    (ht : ∀ i ∈ U, Later N C (M i) (d i) z (gap g) b (t i))
    (hl : ∀ i ∈ U, 0 ≤ t i) (hr : ∀ i ∈ U, t i ≤ cap j) :
    (∑ i ∈ U, p.payment E b (t i) (M i) (d i)) < qs (j+1) := by
  have hw := p.collect_clock q hs hsg hcg hcs hb hF hn hp ht hl (fun i hi => (hr i hi).trans hmon)
  apply h.bound (fun {_ _} h₁ h₂ => EitherPane.weaken h₂ hsg hcg h₁)
  rcases hpane with rfl|rfl
  · exact Or.inl hw
  exact Or.inr hw

end Iris71.Geo
end

namespace Iris71.Residual4
variable {R u s b Q q ρ x p p₂ p₃ δ : ℚ} (P : Residual4 R)
theorem clock_cap (hP : P.atClock u s δ b Q) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hb : 0 < b) (hq : 0 < q) (hQ : q ≤ Q) (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hx : s ≤ x) (hu : x < u) (hp : 0 ≤ p)
    (h₂ : p₂^3 ≤ p^2*ρ) (h₃ : p₃^3 ≤ p*ρ^2)
    (ht : postBound ((s+b)/(x+b)) ((δ+b)/(x+b)) (b/(x+b)) p p₂ p₃ ρ ≤
      q*x*s) : P.r₁ < p := by
  by_contra! hle
  have hsu := hx.trans_lt hu
  have hx' := hs.trans_le hx
  have hu' := hx'.trans hu
  have hc := hδ
  have hd := (hδs).trans hx
  unfold atClock at hP
  rw [min_eq_right hsu.le,min_eq_right (hd.trans hu.le),ite_eq_right hsu.not_ge] at hP
  have hxb : 0 < x+b := by positivity
  have ha : (s+b)/(x+b) ≤ 1 := (div_le_one hxb).mpr (by gcongr)
  have hd' : (δ+b)/(x+b) ≤ 1 := (div_le_one hxb).mpr (by gcongr)
  have hy : b/(x+b) ≤ 1 := (div_le_one hxb).mpr (by linarith)
  have hra := P.post_bound (a:=(s+b)/(x+b)) (d:=(δ+b)/(x+b)) (y:=b/(x+b))
    hρ hR hp hle h₂ h₃ (by positivity) ha (by positivity) hd'
    (by positivity) hy
  have hm : P.post ((s+b)/(u+b)) ((δ+b)/(u+b)) (b/(u+b)) ≤
      P.post ((s+b)/(x+b)) ((δ+b)/(x+b)) (b/(x+b)) := by
    have h₁ := sub_nonneg.mpr P.step₂
    have h₂' := sub_nonneg.mpr P.step₃
    have h₃' := sub_nonneg.mpr P.step₄
    unfold post
    gcongr
  apply (hP.trans (hm.trans (hra.trans ht))).not_gt
  calc
    q * x * s < q * u * s := by gcongr
    _ ≤ Q * u * s := by gcongr
    _ = Q * u * s * δ / δ := by field_simp
end Iris71.Residual4

namespace Iris71.Certificate
open Residual4

variable {n S s δ b v r x p p₂ p₃ i : ℕ} {R u Q : ℚ}

/-- All quantities use denominator S except for the pressure lower bound v/r
and the rank floor i/n. The target time is the starting time plus x/S. -/
def clockTest (n S s δ b v r x p p₂ p₃ i : ℕ) : Prop :=
  let D := x+b
  let A := s+b
  let E := δ+b
  s ≤ x ∧ p₂^3*n ≤ p^2*i*S ∧ p₃^3*n^2 ≤ p*i^2*S^2 ∧
    r*S^2*n*D^3 ≤ v*x*s*n*D^3 + r*S*n*((x-s)*p*D^2 + A*(x-δ)*p₂*D +
      A*E*x*p₃) + r*S^2*A*E*b*i

instance : Decidable (clockTest n S s δ b v r x p p₂ p₃ i) := by
  unfold clockTest
  infer_instance

private theorem clock_algebra {n S s b v r x p p₂ p₃ i d : ℚ}
    (hn : 0 < n) (hS : 0 < S) (hr : 0 < r) (hD : 0 < x+b)
    (h : r*S^2*n*(x+b)^3 ≤ v*x*s*n*(x+b)^3 +
      r*S*n*((x-s)*p*(x+b)^2 + (s+b)*(x-d)*p₂*(x+b) + (s+b)*(d+b)*x*p₃) +
      r*S^2*(s+b)*(d+b)*b*i) :
    postBound ((s+b)/(x+b)) ((d+b)/(x+b)) (b/(x+b)) (p/S) (p₂/S) (p₃/S) (i/n) ≤
      v/r*(x/S)*(s/S) := by
  unfold postBound
  field_simp
  linarith only [h]

theorem clockTest.bound (hδs : δ ≤ s) (hn : 0 < n) (hS : S = 100000000) (hr : 0 < r) (hb : 0 < b)
    (h : clockTest n S s δ b v r x p p₂ p₃ i) :
    rat S s ≤ rat S x ∧
    rat S p₂ ^ 3 ≤ rat S p ^ 2 * strip n i ∧
    rat S p₃ ^ 3 ≤ rat S p * strip n i ^ 2 ∧
    postBound ((rat S s+rat S b)/(rat S x+rat S b))
      ((rat S δ+rat S b)/(rat S x+rat S b)) (rat S b/(rat S x+rat S b))
      (rat S p) (rat S p₂) (rat S p₃) (strip n i) ≤ rat r v*rat S x*rat S s := by
  obtain ⟨hx,h₂,h₃,ht⟩ := h
  have hS₀ : 0 < S := by omega
  have hS' : 0 < (S:ℚ) := by exact_mod_cast hS₀
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  have hr' : 0 < (r:ℚ) := by exact_mod_cast hr
  have hb' : 0 < (b:ℚ) := by exact_mod_cast hb
  refine ⟨(rat_le hS₀).mpr hx,?_,?_,?_⟩
  · have ht' : (p₂:ℚ)^3*n ≤ (p:ℚ)^2*i*S := by exact_mod_cast h₂
    unfold rat strip
    field_simp
    linarith only [ht']
  · have ht' : (p₃:ℚ)^3*n^2 ≤ (p:ℚ)*i^2*S^2 := by exact_mod_cast h₃
    unfold rat strip
    field_simp
    linarith only [ht']
  · have hd : δ ≤ x := hδs.trans hx
    unfold rat strip
    rw [←add_div,←add_div,←add_div,div_div_div_cancel_right₀ hS'.ne',
      div_div_div_cancel_right₀ hS'.ne',div_div_div_cancel_right₀ hS'.ne']
    apply clock_algebra hn' hS' hr' (by positivity)
    rw [←Nat.cast_sub hx,←Nat.cast_sub hd]
    exact_mod_cast ht

theorem clockTest.sound (hδ : 0 < δ) (hδs : δ ≤ s) (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hb : 0 < b) (hr : 0 < r) (hv : 0 < v)
    (h : clockTest n S s δ b v r x p p₂ p₃ i)
    {P : Residual4 R} (hP : P.atClock u (rat S s) (rat S δ) (rat S b) Q)
    (hQ : rat r v ≤ Q) (hR : strip n i < R) (hu : rat S x < u) :
    P.r₁ < rat S p := by
  have hS₀ : 0 < S := by omega
  obtain ⟨hx,h₂,h₃,ht⟩ := clockTest.bound hδs hn hS hr hb h
  exact P.clock_cap hP (rat_pos hS₀ hs) (rat_pos hS₀ hδ) ((rat_le hS₀).mpr hδs) (rat_pos hS₀ hb) (rat_pos hr hv)
    hQ (strip_nonneg n i) hR hx hu (rat_nonneg _ _) h₂ h₃ ht

end Iris71.Certificate

namespace Iris71.Certificate
variable {mode n S t s δ b v r z a T «X» p p₂ p₃ u l f i : ℕ}
variable {R Q w : ℚ} {P : Residual4 R} {U : Residual3 R}

def timedLimit (n S t s δ b v r «X» p p₂ p₃ i : ℕ) : Bool :=
  decide (S ≤ p ∨ t ≤ «X» ∧ 0 < v ∧ clockTest n S s δ b v r («X»-t) p p₂ p₃ i)

theorem timedLimit.sound (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hb : 0 < b) (hr : 0 < r)
    (h : timedLimit n S t s δ b v r «X» p p₂ p₃ i = true)
    (hP : rat S t < w → P.atClock (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
    (hQ : rat r v ≤ Q) (hR : strip n i < R) (hw : rat S «X» < w) :
    P.r₁ ≤ rat S p := by
  have hS₀ : 0 < S := by omega
  unfold timedLimit at h
  rcases of_decide_eq_true h with hp | ⟨ht,hv,hc⟩
  · exact P.bound.trans ((one_le_div (by exact_mod_cast hS₀ : 0 < (S:ℚ))).mpr
      (by exact_mod_cast hp))
  have htw : rat S t < w := ((rat_le hS₀).mpr ht).trans_lt hw
  exact (clockTest.sound hδ hδs hn hS hs hδ hδs hb hr hv hc (hP htw) hQ hR
    (by rw [rat_sub ht]; linarith only [hw])).le

def timedGTest (n S t s δ b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
  decide (z ≤ «X») && timedLimit n S t s δ b v r «X» p p₂ p₃ i &&
    motionGTest n S a T («X»-z) p u l f i

def timedHTest (n S t s δ b v r z a T «X» p p₂ p₃ u l i : ℕ) : Bool :=
  decide (z ≤ «X») && timedLimit n S t s δ b v r «X» p p₂ p₃ i &&
    motionHTest n S a T («X»-z) p u l i

theorem timedGTest.sound (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hb : 0 < b) (hr : 0 < r)
    (h : timedGTest n S t s δ b v r z a T «X» p p₂ p₃ u l f i = true)
    (hP : rat S t < w → P.atClock (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hlink : R ≤ min 1 (4*P.r₁-3*U.r₁)*U.r₃)
    (hcost : (max 0 (w-rat S z-rat S a*(1-U.r₁)))^2 ≤
      (rat S T)^2*(U.r₁^2-U.r₂)) :
    w ≤ rat S «X» := by
  by_contra! hw
  simp only [timedGTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hp⟩,hm⟩ := h
  have hS₀ : 0 < S := by omega
  have hR₀ := (strip_nonneg n i).trans_lt hR
  have hcap := timedLimit.sound hn hS hs hδ hδs hb hr hp hP hQ hR hw
  let y := min 1 (4*P.r₁-3*U.r₁)
  have hy : 0 < y := pos_of_mul_pos_left (hR₀.trans_le hlink) (U.pos₃ hR₀).le
  have hy₁ : y ≤ 1 := min_le_left ..
  have ha : 3*U.r₁+y ≤ 4*rat S p := by
    have hd : y ≤ 4*P.r₁-3*U.r₁ := min_le_right ..
    linarith only [hd,hcap]
  have hvol : U.r₁*R ≤ y*U.r₂^2 := by
    calc
      U.r₁*R ≤ U.r₁*(y*U.r₃) := mul_le_mul_of_nonneg_left hlink (U.pos₁ hR₀).le
      _ = y*(U.r₁*U.r₃) := by ring
      _ ≤ y*U.r₂^2 := mul_le_mul_of_nonneg_left U.hodge₂ hy.le
  have hlt := motionGTest.sound hS₀ hn hm hR (U.pos₁ hR₀) hy (U.pos₂ hR₀).le
    hy₁ ha hvol hcost
  rw [rat_sub hz] at hlt
  linarith only [hlt,hw]

theorem timedHTest.sound (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hb : 0 < b) (hr : 0 < r)
    (h : timedHTest n S t s δ b v r z a T «X» p p₂ p₃ u l i = true)
    (hP : rat S t < w → P.atClock (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hcost : (max 0 (w-rat S z-rat S a*(1-P.r₁)))^2 ≤
      (rat S T)^2*(P.r₁^2-P.r₂)) :
    w ≤ rat S «X» := by
  by_contra! hw
  simp only [timedHTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hp⟩,hm⟩ := h
  have hS₀ : 0 < S := by omega
  have hR₀ := (strip_nonneg n i).trans_lt hR
  have hcap := timedLimit.sound hn hS hs hδ hδs hb hr hp hP hQ hR hw
  have hlt := motionHTest.sound hS₀ hn hm hR (P.toResidual3.pos₁ hR₀)
    (P.toResidual3.pos₂ hR₀).le hcap (P.rank₂ hR₀) hcost
  rw [rat_sub hz] at hlt
  linarith only [hlt,hw]

def timedJTest (n S t s δ b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
  decide (z ≤ «X») && timedLimit n S t s δ b v r «X» p p₂ p₃ i &&
    motionJTest n S a T («X»-z) p u l f i

theorem timedJTest.sound {V : Residual4 R} (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hb : 0 < b) (hr : 0 < r)
    (h : timedJTest n S t s δ b v r z a T «X» p p₂ p₃ u l f i = true)
    (hP : rat S t < w → P.atClock (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hlink : R ≤ min 1 (1+4*P.r₁-4*V.r₁)*V.r₄)
    (hcost : (max 0 (w-rat S z-rat S a*(1-V.r₁)))^2 ≤
      (rat S T)^2*(V.r₁^2-V.r₂)) :
    w ≤ rat S «X» := by
  by_contra! hw
  simp only [timedJTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hp⟩,hm⟩ := h
  have hS₀ : 0 < S := by omega
  have hR₀ := (strip_nonneg n i).trans_lt hR
  have hcap := timedLimit.sound hn hS hs hδ hδs hb hr hp hP hQ hR hw
  let y := min 1 (1+4*P.r₁-4*V.r₁)
  have hy : 0 < y := pos_of_mul_pos_left (hR₀.trans_le hlink) (hR₀.le.trans V.rank₄)
  have hy₁ : y ≤ 1 := min_le_left ..
  have ha : 4*V.r₁+y ≤ 1+4*rat S p := by
    have hd : y ≤ 1+4*P.r₁-4*V.r₁ := min_le_right ..
    linarith only [hd,hcap]
  have h₁ := V.toResidual3.pos₁ hR₀
  have h₂ := V.toResidual3.pos₂ hR₀
  have h₃ := V.toResidual3.pos₃ hR₀
  have hvol : V.r₁^2*R ≤ y*V.r₂^3 := by
    calc
      _ ≤ V.r₁^2*(y*V.r₄) := mul_le_mul_of_nonneg_left hlink (sq_nonneg _)
      _ = y*(V.r₁^2*V.r₄) := by ring
      _ ≤ y*V.r₂^3 := by
        apply mul_le_mul_of_nonneg_left _ hy.le
        apply le_of_mul_le_mul_left _ h₂
        calc
          _ = V.r₁^2*(V.r₂*V.r₄) := by ring
          _ ≤ V.r₁^2*V.r₃^2 := mul_le_mul_of_nonneg_left V.hodge₃ (sq_nonneg _)
          _ = (V.r₁*V.r₃)^2 := by ring
          _ ≤ (V.r₂^2)^2 := pow_le_pow_left₀ (mul_nonneg h₁.le h₃.le) V.hodge₂ _
          _ = _ := by ring
  have hlt := motionJTest.sound hS₀ hn hm hR h₁ hy h₂.le hy₁ ha hvol hcost
  rw [rat_sub hz] at hlt
  linarith only [hlt,hw]

def timedTest (mode n S t s δ b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
  if mode = 3 then timedGTest n S t s δ b v r z a T «X» p p₂ p₃ u l f i
  else if mode = 4 then timedHTest n S t s δ b v r z a T «X» p p₂ p₃ u l i
  else timedJTest n S t s δ b v r z a T «X» p p₂ p₃ u l f i

theorem timedTest.sound {a₀ z₀ : ℚ}
    (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 < b) (hr : 0 < r)
    (h : timedTest mode n S t s δ b v r z a T «X» p p₂ p₃ u l f i = true)
    (hP : rat S t < w → P.atClock (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hlink : Motion.Alignment P mode U)
    (ha : a₀ ≤ rat S a) (hz : z₀ ≤ rat S z)
    (hcost : (max 0 (w-z₀-a₀*(1-U.r₁)))^2 ≤ (rat S T)^2*(U.r₁^2-U.r₂)) :
    w ≤ rat S «X» := by
  have hc : (max 0 (w-rat S z-rat S a*(1-U.r₁)))^2 ≤ (rat S T)^2*(U.r₁^2-U.r₂) := by
    exact le_trans (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
      (sub_le_sub (sub_le_sub_left hz _) (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr U.bound)))) 2)
      hcost
  cases hlink with
  | base V hv => exact timedGTest.sound hn hS hs hδ hδs hb hr h hP hQ hR hv hc
  | left => exact timedHTest.sound hn hS hs hδ hδs hb hr h hP hQ hR hc
  | right V hv => exact timedJTest.sound hn hS hs hδ hδs hb hr h hP hQ hR hv hc

end Iris71.Certificate

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Certificate (rat rat_nonneg)
open Iris71.Certificate.Corridor
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor
local instance selInf : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

variable {M C G : ℕ} {N : Net Ω (Fin 5)} {E : ℚ} {rows : Layers (value M)}
variable {r i j : Bin} {l : List Bin} {p : Projection}

def Active (N : Net Ω (Fin 5)) (C : ℕ) {M : ℕ} (rows : Layers (value M)) (r : Bin) (q : ℕ) :=
  EitherPane N C rows (value 215000) (value r.gap) (value (r.stop-215000))
    (value 170000) (rat 200 q)

def Prices (f : ℕ) (bins : List Bin) (k b : ℕ) : Prop :=
  (k=1024 ∧ b=f) ∨ ∃ r ∈ bins, 0 < r.k ∧ k=r.k ∧ b=r.fee

structure Located (N : Net Ω (Fin 5)) (C : ℕ) {M : ℕ} (rows : Layers (value M))
    (fees : ℕ → ℕ → Prop) (bins : List Bin) (i j : Bin) : Prop where
  row : i ∈ bins
  chosen : j ∈ bins
  valid : i.check = true
  valid' : j.check = true
  gap : i.gap ≤ j.gap
  stop : i.stop ≤ j.stop
  adjacent : i = j ∨ i.hi = j.lo
  lower : Active N C rows i i.lo
  good : Ticketed rows fees j.gap
  upper : ¬Active N C rows j i.hi

lemma clock_range (h : i.check = true) : 0 < value i.gap ∧
    0 < value (i.stop-215000) ∧ value (i.stop-215000) ≤ value 5196000 ∧
    value 5196000 ≤ value i.gap := by
  simp only [Bin.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,h₁,h₂,h₃⟩,_⟩ := h
  exact ⟨Dual.val_pos (by omega),Dual.val_pos (by omega),Dual.val_le.mpr (by omega),Dual.val_le.mpr h₃⟩

lemma Active.witness (ha : Active N C rows r r.hi) (hr : r.check = true)
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows) :
    Witness rows r := by
  obtain ⟨hs,hc,hle,_⟩ := clock_range hr
  intro a hb hu hz
  obtain ⟨P,hp⟩ := EitherPane.row ha hL hR a hb hu hz
  exact ⟨P,hp.widen (sub_pos.mpr hz) hs hc (Dual.val_nn _) (rat_nonneg _ _) hle⟩

theorem locate {f : ℕ} (first : r.first M f = true) (rt : Route M r l)
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows) :
    ∃ i j, Located N C rows (Prices f (r::l)) (r::l) i j := by
  have all (a : Bin) (ha : a ∈ r::l) : a.check = true := by
    clear first
    induction rt with
    | last u ht =>
      obtain rfl := List.mem_singleton.mp ha
      exact ((Bool.and_eq_true _ _).mp ht).1
    | step u v l ht _ ih =>
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ((Bool.and_eq_true _ _).mp ht).1
      exact ih ha
  have init : Active N C rows r r.lo := by
    obtain ⟨hs,hc,_⟩ := clock_range (all r (by simp))
    have hl : r.lo = 0 := by
      simp only [Bin.first,decide_eq_true_eq] at first
      exact first.1
    unfold Active
    rw [hl,show rat 200 0 = 0 by norm_num [rat]]
    exact EitherPane.empty hs hc (Dual.val_nn _)
  obtain ⟨i,hi,j,hj,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := rt.select (A:=Active N C rows)
    (fees:=Prices f (r::l)) (fun a ha q => q.witness (all a ha) hL hR)
    (fun a ha hk => Or.inr ⟨a,ha,hk,rfl,rfl⟩) init
    ⟨1024,f,Or.inl ⟨rfl,rfl⟩,Iris71.Certificate.Corridor.start rows first⟩
  exact ⟨i,j,hi,hj,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

theorem Located.payment {fees : ℕ → ℕ → Prop} (h : Located N C rows fees l i j)
    {ι : Type} {U : Finset ι} {F : ι → Ideal R} {d : ι → ℕ} {t : ι → ℚ}
    (hpane : p = firstProjection ∨ p = secondProjection)
    (hF : Focus N p.π fourSlots (rest p.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (q : Weigh N G C) (hs : ScaleEq G C E)
    (hn : ∀ a ∈ U, ∀ k ∈ U, F a ≤ F k → a = k)
    (hp : ∀ a ∈ U, Child (F a) (d a))
    (ht : ∀ a ∈ U, Later N C (F a) (d a) (value 215000) (value j.gap) (value 170000) (t a))
    (hl : ∀ a ∈ U, 0 ≤ t a) (hr : ∀ a ∈ U, t a ≤ value (i.stop-215000)) :
    (∑ a ∈ U, p.payment E (value 170000) (t a) (F a) (d a)) < rat 200 i.hi := by
  obtain ⟨hg,hc,h₁,h₂⟩ := clock_range h.valid'
  have hmon : value (i.stop-215000) ≤ value (j.stop-215000) :=
    Dual.val_le.mpr (Nat.sub_le_sub_right h.stop _)
  have hw := p.collect_clock q hs hg hc (h₁.trans h₂) (Dual.val_nn _) hF hn hp ht hl
    (fun a ha => (hr a ha).trans hmon)
  by_contra! hu
  apply h.upper
  have hu' := hw.weaken hg hc hu
  rcases hpane with rfl|rfl
  · exact Or.inl hu'
  exact Or.inr hu'
end Iris71.Geo
end

namespace Iris71.Certificate.Corridor
open Finset

/-- The length of a block and its exact untruncated charge. The same
    block can be clipped at several different cutoffs. -/
structure Block where
  len : ℕ
  cost : ℕ

private theorem nat_div_eq_tp (a b : ℕ) : Nat.div a b = a / b := rfl

private def nMin (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

private theorem nMin_eq (a b : ℕ) : nMin a b = min a b := by
  unfold nMin
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, cond_true, min_eq_left h]
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
    rw [hf, cond_false, min_eq_right (le_of_not_ge h)]

private def blockSumAcc (f : ℕ → ℕ) (z : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => blockSumAcc f z n (Nat.add acc (f (Nat.add z n)))

private theorem blockSumAcc_eq (f : ℕ → ℕ) (z n acc : ℕ) :
    blockSumAcc f z n acc = acc + sumN n (fun i => f (z + i)) := by
  induction n generalizing acc with
  | zero => simp [blockSumAcc, sumN]
  | succ n ih =>
    rw [blockSumAcc, ih]
    simp only [Nat.add_eq]
    change acc + f (z + n) + sumN n (fun i => f (z + i)) =
      acc + (sumN n (fun i => f (z + i)) + f (z + n))
    omega

def blockSum (f : ℕ → ℕ) (z n : ℕ) := blockSumAcc f z n 0

private theorem blockSum_eq (f : ℕ → ℕ) (z n : ℕ) :
    blockSum f z n = sumN n (fun i => f (z + i)) := by
  unfold blockSum; rw [blockSumAcc_eq, Nat.zero_add]

def covered (f : ℕ → ℕ) : ℕ → List Block → Bool
  | _, [] => true
  | z, b::t => Nat.beq (blockSum f z b.len) b.cost && covered f (Nat.add z b.len) t

def length : List Block → ℕ
  | [] => 0
  | b::t => Nat.add b.len (length t)

private def invoiceAcc (v : ℕ) : List Block → ℕ → ℕ
  | [], acc => acc
  | b::t, acc => invoiceAcc v t (Nat.add acc (nMin (Nat.mul v b.len) b.cost))

def invoice (v : ℕ) (t : List Block) : ℕ := invoiceAcc v t 0

private theorem invoiceAcc_eq (v : ℕ) (bs : List Block) (acc : ℕ) :
    invoiceAcc v bs acc = acc + invoice v bs := by
  unfold invoice
  induction bs generalizing acc with
  | nil => simp [invoiceAcc]
  | cons b t ih =>
    simp only [invoiceAcc]
    rw [ih (Nat.add acc (nMin (Nat.mul v b.len) b.cost)), ih (Nat.add 0 (nMin (Nat.mul v b.len) b.cost))]
    simp only [Nat.add_eq]; omega

private theorem invoice_cons (v : ℕ) (b : Block) (t : List Block) :
    invoice v (b :: t) = min (v * b.len) b.cost + invoice v t := by
  conv_lhs => unfold invoice
  rw [invoiceAcc, invoiceAcc_eq]
  simp only [Nat.add_eq, Nat.mul_eq, Nat.zero_add, nMin_eq]

theorem block_bound {f : ℕ → ℕ} {bs : List Block} {z : ℕ} (v : ℕ)
    (h : covered f z bs = true) :
    (∑ i ∈ range (length bs), min v (f (z+i))) ≤ invoice v bs := by
  induction bs generalizing z with
  | nil => simp [length, invoice, invoiceAcc]
  | cons b t ih =>
    simp only [covered, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq] at h
    rw [length, Nat.add_eq, invoice_cons, sum_range_add]
    refine Nat.add_le_add (le_min ?_ ?_) ?_
    · exact (sum_le_sum (s:=range b.len) (g:=fun _ => v)
        (fun i _ => min_le_left _ _)).trans (by simp [Nat.mul_comm])
    · rw [← h.1, blockSum_eq, sumN_eq]
      exact sum_le_sum fun i _ => min_le_right ..
    · simpa only [Nat.add_assoc] using ih h.2

def denominator : ℕ := 92151602049024 * 3120000 * 276800

private def denomVal : ℕ := 79583597955169910784000000
private def rhsCoeff : ℕ := 21520179076318851768885706752000000

private theorem denomVal_eq : denomVal = denominator := by decide
private theorem rhsCoeff_eq : rhsCoeff = 1024 * 3 * 88024 * denominator := by decide

structure Shape where
  u : ℕ
  v : ℕ
  a : ℕ
  b : ℕ

def Shape.fits (p : Shape) (n : ℕ) : Bool :=
  Nat.ble (Nat.mul n p.u) 88021 && Nat.ble (Nat.mul n p.v) 28892 &&
    Nat.ble (Nat.mul n p.a) 3119999 && Nat.ble (Nat.mul n p.b) 276799

def boxes (d w : ℕ) : ℕ :=
  let j := (w+1)/2
  let k := (d+1)/2
  if 2*j ≤ d then (j+1)^2*(d-j+1) else 2*(k+1)^2*(d+1-k+1)

private def boxesF (d w : ℕ) : ℕ :=
  let j := Nat.div (Nat.add w 1) 2
  cond (Nat.ble (Nat.mul 2 j) d)
    (let j1 := Nat.add j 1; Nat.mul (Nat.mul j1 j1) (Nat.add (Nat.sub d j) 1))
    (let k := Nat.div (Nat.add d 1) 2
     let k1 := Nat.add k 1
     Nat.mul (Nat.mul 2 (Nat.mul k1 k1)) (Nat.add (Nat.sub (Nat.add d 1) k) 1))

private theorem boxesF_eq (d w : ℕ) : boxesF d w = boxes d w := by
  unfold boxesF boxes
  dsimp only
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq_tp]
  by_cases h : 2 * ((w + 1) / 2) ≤ d
  · rw [Nat.ble_eq.mpr h, cond_true, if_pos h, sq]
  · have hf : Nat.ble (2 * ((w + 1) / 2)) d = false := by
      cases hb : Nat.ble (2 * ((w + 1) / 2)) d
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
    rw [hf, cond_false, if_neg h, sq, mul_assoc]

def Shape.room (p : Shape) (n : ℕ) : ℕ :=
  boxes (88021-n*p.u) (28892-n*p.v) * ((3119999-n*p.a+1)*(276799-n*p.b+1))

def Shape.cell (p : Shape) (i : ℕ) := 6144*p.room (i+1)

private def roomSumAcc (u v a b z : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc =>
    let idx := Nat.add (Nat.add z n) 1
    roomSumAcc u v a b z n
      (Nat.add acc (Nat.mul (boxesF (Nat.sub 88021 (Nat.mul idx u)) (Nat.sub 28892 (Nat.mul idx v)))
        (Nat.mul (Nat.sub 3120000 (Nat.mul idx a)) (Nat.sub 276800 (Nat.mul idx b)))))

private theorem roomSumAcc_eq (p : Shape) (z n acc : ℕ)
    (ha : ∀ i < n, (z + i + 1) * p.a ≤ 3119999)
    (hb : ∀ i < n, (z + i + 1) * p.b ≤ 276799) :
    6144 * roomSumAcc p.u p.v p.a p.b z n acc =
      6144 * acc + blockSumAcc p.cell z n 0 := by
  induction n generalizing acc with
  | zero => simp [roomSumAcc, blockSumAcc]
  | succ n ih =>
    rw [roomSumAcc, ih _ (fun i hi => ha i (Nat.lt_succ_of_lt hi)) (fun i hi => hb i (Nat.lt_succ_of_lt hi))]
    rw [blockSumAcc, blockSumAcc_eq, blockSumAcc_eq]
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
    have ha1 := ha n (Nat.lt_succ_self n)
    have hb1 := hb n (Nat.lt_succ_self n)
    have hcell : 6144 * (boxesF (88021 - (z + n + 1) * p.u) (28892 - (z + n + 1) * p.v) *
        ((3120000 - (z + n + 1) * p.a) * (276800 - (z + n + 1) * p.b))) = p.cell (z + n) := by
      unfold Shape.cell Shape.room
      rw [boxesF_eq]
      have h1 : 3120000 - (z + n + 1) * p.a = 3119999 - (z + n + 1) * p.a + 1 := by omega
      have h2 : 276800 - (z + n + 1) * p.b = 276799 - (z + n + 1) * p.b + 1 := by omega
      rw [h1, h2]
    rw [Nat.mul_add, hcell]
    omega

private def coveredRoom (p : Shape) : ℕ → List Block → Bool
  | _, [] => true
  | z, b::t =>
    let last := Nat.add z b.len
    Nat.ble (Nat.mul last p.a) 3119999 && Nat.ble (Nat.mul last p.b) 276799 &&
      Nat.beq (Nat.mul 6144 (roomSumAcc p.u p.v p.a p.b z b.len 0)) b.cost &&
      coveredRoom p last t

private theorem coveredRoom_sound (p : Shape) (z : ℕ) (t : List Block)
    (h : coveredRoom p z t = true) : covered p.cell z t = true := by
  induction t generalizing z with
  | nil => rfl
  | cons b t ih =>
    simp only [coveredRoom, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at h
    obtain ⟨⟨⟨ha, hb⟩, hsum⟩, hrest⟩ := h
    simp only [covered, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq]
    refine ⟨?_, ih (z + b.len) hrest⟩
    have ha' : ∀ i < b.len, (z + i + 1) * p.a ≤ 3119999 := by
      intro i hi
      exact (Nat.mul_le_mul_right p.a (by omega : z + i + 1 ≤ z + b.len)).trans ha
    have hb' : ∀ i < b.len, (z + i + 1) * p.b ≤ 276799 := by
      intro i hi
      exact (Nat.mul_le_mul_right p.b (by omega : z + i + 1 ≤ z + b.len)).trans hb
    have heq := roomSumAcc_eq p z b.len 0 ha' hb'
    rw [Nat.mul_zero, Nat.zero_add] at heq
    unfold blockSum
    rw [← heq, hsum]

def Shape.sound (p : Shape) (t : List Block) : Bool :=
  (!p.fits (Nat.add (length t) 1)) && coveredRoom p 0 t

private def billedLoop (t : List Block) (lhsW : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | q::qs =>
    Nat.blt (Nat.mul lhsW (invoiceAcc (Nat.mul q.1 denomVal) t 0)) (Nat.mul q.2 rhsCoeff) &&
      billedLoop t lhsW qs

def billed (t : List Block) (w : ℕ) (fees : List (ℕ × ℕ)) : Bool :=
  billedLoop t (Nat.mul 100000000 w) fees

private theorem billedLoop_sound {t : List Block} {w : ℕ} {fees : List (ℕ × ℕ)}
    (h : billedLoop t (Nat.mul 100000000 w) fees = true) :
    ∀ k f, (k, f) ∈ fees →
      100000000 * w * invoice (k * denominator) t < 1024 * f * 3 * 88024 * denominator := by
  induction fees with
  | nil => intro k f hm; cases hm
  | cons q qs ih =>
    simp only [billedLoop, Bool.and_eq_true, Nat.blt_eq, Nat.mul_eq] at h
    intro k f hm
    rcases List.mem_cons.mp hm with rfl | htail
    · have h1 := h.1
      rw [denomVal_eq, rhsCoeff_eq] at h1
      change 100000000 * w * invoice (k * denominator) t < f * (1024 * 3 * 88024 * denominator) at h1
      rwa [show f * (1024 * 3 * 88024 * denominator) = 1024 * f * 3 * 88024 * denominator by ring] at h1
    · exact ih h.2 k f htail

def Licensed (p : Shape) (w : ℕ) (fees : List (ℕ × ℕ)) : Prop :=
  ∃ n, p.fits (n+1) = false ∧ ∀ k f, (k,f) ∈ fees →
    100000000*w*sumN n (fun i => min (k*denominator) (6144*p.room (i+1))) <
      1024*f*3*88024*denominator

theorem license {p : Shape} {t : List Block} {w : ℕ} {fees : List (ℕ × ℕ)}
    (hs : p.sound t = true) (h : billed t w fees = true) : Licensed p w fees := by
  simp only [Shape.sound,Bool.and_eq_true,Bool.not_eq_true',Nat.add_eq] at hs
  refine ⟨length t, hs.1, ?_⟩
  intro k f hk
  have h₀ := billedLoop_sound h k f hk
  have hv := block_bound (k*denominator) (coveredRoom_sound p 0 t hs.2)
  simp only [Nat.zero_add,Shape.cell] at hv
  rw [sumN_eq]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hv) h₀

end Iris71.Certificate.Corridor

namespace Iris71.Certificate.Corridor
open Finset
variable {μ : ℚ}
theorem icount (rows : Layers μ) (a : ℕ) (m L₀ W : ℕ) (cap : ℕ → ℚ)
    (hc : ∀ i, 0 ≤ cap i)
    (ha : ∀ i < rows.n, L₀+m*W ≤ i → rows.R i ≤ 0)
    (hb : ∀ j < m, ∀ i < rows.n, L₀+j*W ≤ i → min (a:ℚ) (1024*rows.R i) ≤ cap j) :
    (∑ i ∈ range rows.n, min (a:ℚ) (1024*rows.R i)) ≤ a*(L₀:ℚ) + (W:ℚ)*∑ j ∈ range m, cap j := by
  let f := fun i => if i < rows.n then min (a:ℚ) (1024*rows.R i) else 0
  have first : ∑ i ∈ range rows.n, min (a:ℚ) (1024*rows.R i) ≤ ∑ i ∈ range (L₀+m*W), f i := by
    rw [show (∑ i ∈ range rows.n, min (a:ℚ) (1024*rows.R i)) = ∑ i ∈ range rows.n, f i from
      sum_congr rfl (fun i hi => (if_pos (mem_range.mp hi)).symm)]
    rcases le_total rows.n (L₀+m*W) with h|h
    · apply sum_le_sum_of_subset_of_nonneg (range_mono h)
      intro i _ hi
      simp [f,mt mem_range.mpr hi]
    have hs := sum_le_sum_of_subset_of_nonneg (f:=fun i => -f i) (range_mono h) (by
      intro i hi hi'
      rw [neg_nonneg,show f i = min (a:ℚ) (1024*rows.R i) from if_pos (mem_range.mp hi)]
      exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (ha _ (mem_range.mp hi) (le_of_not_gt (mt mem_range.mpr hi')))))
    simpa only [sum_neg_distrib,neg_le_neg_iff] using hs
  have aux (k : ℕ) (hk : k ≤ m) :
      ∑ i ∈ range (L₀+k*W), f i ≤ a*(L₀:ℚ)+(W:ℚ)*∑ j ∈ range k, cap j := by
    induction k with
    | zero =>
      simp only [zero_mul,add_zero,sum_range_zero,mul_zero]
      calc
        _ ≤ ∑ _ ∈ range L₀, (a:ℚ) := by
          apply sum_le_sum
          intro i _
          unfold f
          split
          · exact min_le_left _ _
          exact Nat.cast_nonneg _
        _ = _ := by simp [mul_comm]
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,sum_range_add,sum_range_succ,mul_add,← add_assoc]
      refine add_le_add (ih (by omega)) ?_
      calc
        _ ≤ ∑ _ ∈ range W, cap k := by
          apply sum_le_sum
          intro i _
          unfold f
          split
          · exact hb k hk _ ‹_› (Nat.le_add_right _ _)
          exact hc _
        _ = _ := by simp
  exact first.trans (aux m le_rfl)

def clipped (a x : ℕ) := min (a*denominator) (6144*x)
def allowed (x : ℕ) : ℚ := 6*(x:ℚ)/denominator
variable {M s w h : ℕ} {rows : Layers (value M)} {p : Shape} {fees : List (ℕ × ℕ)}
def available (fees : List (ℕ × ℕ)) (k f : ℕ) := (k,f) ∈ fees
def Forces (rows : Layers (value M)) (s h w : ℕ) (p : Shape) :=
  ∀ i < rows.n, 0 < rows.R i → ∀ j : ℕ,
    value (s+215100)*rows.scale+(j:ℚ)*(w*h:ℕ) < (i:ℚ)+1 →
    p.fits (j+1) = true ∧ rows.R i ≤ allowed (p.room (j+1))
theorem Licensed.excludes (ht : Licensed p w fees) (hh : 0 < h)
    (hs : rows.scale = (3*h*88024:ℕ)) (hm : Ticketed rows (available fees) s)
    (hb : Forces rows s h w p) : False := by
  let z := value (s+215100)
  have hz : 0 ≤ z := rat_nonneg _ _
  obtain ⟨m,hf,hc⟩ := ht
  let L₀ := ⌊z*rows.scale⌋₊
  have hl : (L₀:ℚ) ≤ z*rows.scale := Nat.floor_le (mul_nonneg hz rows.pos.le)
  have hu : z*rows.scale < (L₀:ℚ)+1 := Nat.lt_floor_add_one _
  have step (j i : ℕ) (hi : i < rows.n) (hr : 0 < rows.R i) (hx : L₀+j*(w*h) ≤ i) :=
    hb i hi hr j (by
      have hy : (L₀:ℚ)+j*(w*h:ℕ) ≤ i := by exact_mod_cast hx
      linarith only [hy,hu])
  have hd : 0 < (denominator:ℚ) := by exact_mod_cast (show 0 < denominator by decide)
  obtain ⟨a,b,hab,ht⟩ := hm
  change ((a:ℚ)*z+1024*((b:ℚ)/100000000))*rows.scale ≤ _ at ht
  let cost := fun j => clipped a (p.room (j+1))
  have nn (j : ℕ) : 0 ≤ (cost j:ℚ)/denominator := by positivity
  have bound := icount rows a m L₀ (w*h) _ nn (by
    intro i hi hx
    exact le_of_not_gt fun hr => Bool.false_ne_true (hf.symm.trans (step m i hi hr hx).1)) (by
    intro j _ i hi hx
    rcases le_or_gt (rows.R i) 0 with hr|hr
    · exact (min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) hr).trans (nn j))
    have h := (step j i hi hr hx).2
    unfold allowed at h
    apply (le_div_iff₀ hd).mpr
    unfold cost clipped
    rw [Nat.cast_min,Nat.cast_mul,Nat.cast_mul,min_mul_of_nonneg _ _ hd.le]
    apply min_le_min le_rfl
    push_cast
    linarith only [(le_div_iff₀ hd).mp h])
  have he := ht.trans bound
  rw [add_mul,mul_assoc] at he
  have hh₁ := le_of_add_le_add_left (he.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)) _))
  rw [← sum_div,hs] at hh₁
  let S := sumN m cost
  have hS : ∑ j ∈ range m, (cost j:ℚ) = (S:ℚ) := by unfold S;rw [sumN_eq,Nat.cast_sum]
  rw [hS,← mul_div_assoc _ (S:ℚ),le_div_iff₀ hd] at hh₁
  have good : 100000000*(w:ℚ)*S < 1024*(b:ℚ)*3*88024*denominator := by
    exact_mod_cast (show 100000000*w*S < 1024*b*3*88024*denominator from hc a b hab)
  push_cast at hh₁
  linarith only [hh₁,mul_lt_mul_of_pos_right good (show 0 < (h:ℚ) by positivity)]
end Iris71.Certificate.Corridor

namespace Iris71.Certificate.Corridor
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
def fees0 : List (ℕ × ℕ) := [(358,4125714),(523,5081485),(597,5396420),(632,5523864),(664,5628975),(673,5656634),(679,5675843),(688,5703943),(694,5722205),(704,5751808),(710,5769073),(719,5794279),(724,5807926),(732,5829233),(738,5844791),(742,5854962),(749,5872377),(755,5886918),(761,5901104),(766,5912655),(770,5921720),(776,5935025),(780,5943701),(784,5952223),(788,5960591),(794,5972854),(800,5984774),(807,5998248),(815,6013080),(832,6042608),(844,6061837),(879,6110417),(908,6142362),(944,6171796),(979,6189812),(1024,6199157)]
def fees1 : List (ℕ × ℕ) := [(122,1918148),(429,4622383),(559,5312092),(636,5622715),(692,5807336),(728,5910461),(764,6000688),(795,6068081),(829,6131332),(863,6183711),(907,6235818),(956,6273645),(1024,6292167)]
def fees2 : List (ℕ × ℕ) := [(164,2432840),(455,4870154),(575,5485785),(651,5784613),(698,5937193),(743,6064057),(789,6172226),(834,6257779),(888,6334984),(947,6388805),(1024,6413170)]
def fees3 : List (ℕ × ℕ) := [(302,3707416),(505,4995010),(600,5407867),(663,5625851),(687,5700863),(731,5826605),(766,5912655),(796,5976866),(829,6037593),(863,6089585),(906,6140397),(955,6178572),(1024,6199157)]
def fees4 : List (ℕ × ℕ) := [(425,4559917),(614,5459982),(770,5921720),(916,6149873),(1024,6199157)]
def shape0 : Shape := ⟨120,0,0,0⟩
def parts0 : List Block := [⟨26,2071894289843131112226816000000⟩,⟨14,1078424800808081213620224000000⟩,⟨1,76033630789045233647616000000⟩,⟨5,378174729693590747873280000000⟩,⟨1,75236261088391065501696000000⟩,⟨17,1258683511135966825807872000000⟩,⟨5,362891810431052525076480000000⟩,⟨1,72179677235883420942336000000⟩,⟨11,785205382887521780760576000000⟩,⟨5,351595739671785143009280000000⟩,⟨10,693224358085393184194560000000⟩,⟨11,747197427156339765805056000000⟩,⟨6,400784590538806715744256000000⟩,⟨1,66332299431086187872256000000⟩,⟨2,132265914011845291671552000000⟩,⟨9,588618313022906925318144000000⟩,⟨4,258152870418457238175744000000⟩,⟨5,319700951645618417172480000000⟩,⟨2,126950116007484170698752000000⟩,⟨1,63275715578578543312896000000⟩,⟨3,189029777035081461792768000000⟩,⟨1,62744135778142431215616000000⟩,⟨2,125089586705957778358272000000⟩,⟨3,186637667933118957355008000000⟩,⟨2,123760637204867498115072000000⟩,⟨4,245926535008426659938304000000⟩,⟨2,122165897803559161823232000000⟩,⟨1,60883606476616038875136000000⟩,⟨2,121368528102904993677312000000⟩,⟨4,241142316804501651062784000000⟩,⟨3,179461340627231444041728000000⟩,⟨4,237421258201448866381824000000⟩,⟨3,176670546674941855531008000000⟩,⟨3,175474492123960603312128000000⟩,⟨1,58225707474435478388736000000⟩,⟨2,116052730098543872704512000000⟩,⟨2,115521150298107760607232000000⟩,⟨3,172285013321343930728448000000⟩,⟨5,284483789866725990727680000000⟩,⟨4,225194922791418288144384000000⟩,⟨1,55966493322582001975296000000⟩,⟨3,167102110267091837779968000000⟩,⟨2,110736932094182751731712000000⟩,⟨1,55169123621927833829376000000⟩,⟨3,164710001165129333342208000000⟩,⟨5,271858769606368328417280000000⟩,⟨4,215094906583132158296064000000⟩,⟨5,265878496851462067322880000000⟩,⟨1,52777014519965329391616000000⟩,⟨7,365718043036704521060352000000⟩,⟨9,460640476067912937897984000000⟩,⟨2,100902705786114677932032000000⟩,⟨11,545462892890835224887296000000⟩,⟨8,386600269530503124615168000000⟩,⟨2,95321117881535500910592000000⟩,⟨13,606630008594350523547648000000⟩,⟨10,451355548886962179932160000000⟩,⟨21,904589346402131955941376000000⟩,⟨11,450443003562880187498496000000⟩,⟨30,1146750524490802821857280000000⟩,⟨16,562694938088305858707456000000⟩,⟨2,67944758159075727900672000000⟩,⟨26,834908094228298261856256000000⟩,⟨14,412355310861632755728384000000⟩,⟨34,892992047089284110352384000000⟩,⟨60,1201104559085395283804160000000⟩,⟨9,273105484004042773364736000000⟩,⟨13,342128816994084634755072000000⟩,⟨40,730219795736422420316160000000⟩,⟨17,193734199106875737243648000000⟩,⟨5,46545996093115512913920000000⟩,⟨157,348461044813669563629568000000⟩]
theorem ready0 : shape0.sound parts0 = true := by decide +kernel
theorem certified0_0 : Licensed shape0 48 fees0 := license ready0 (by decide +kernel)
theorem certified1_0 : Licensed shape0 52 fees1 := license ready0 (by decide +kernel)
theorem certified2_0 : Licensed shape0 53 fees2 := license ready0 (by decide +kernel)
theorem certified3_0 : Licensed shape0 49 fees3 := license ready0 (by decide +kernel)
theorem certified4_0 : Licensed shape0 34 fees4 := license ready0 (by decide +kernel)
def shape1 : Shape := ⟨99,12,0,0⟩
def parts1 : List Block := [⟨21,1672031799486229064712192000000⟩,⟨11,846420868329325166592000000000⟩,⟨4,302847978797154002534400000000⟩,⟨2,150442359962654373838848000000⟩,⟨13,962044254994071835901952000000⟩,⟨4,290534884941829400690688000000⟩,⟨1,72233780648643617882112000000⟩,⟨9,642945647126456924110848000000⟩,⟨5,351658102902866108743680000000⟩,⟨8,554504346007592978350080000000⟩,⟨10,679158935299801739427840000000⟩,⟨5,333812746470916254597120000000⟩,⟨1,66304247544340510408704000000⟩,⟨2,132151707473905880137728000000⟩,⟨7,457754537257242442334208000000⟩,⟨4,258256065480672888225792000000⟩,⟨4,255858050000014501478400000000⟩,⟨2,127033520957188228251648000000⟩,⟨1,63293540000404090650624000000⟩,⟨3,188989982430860676169728000000⟩,⟨3,187657948638261985148928000000⟩,⟨2,124367767637011913244672000000⟩,⟨2,123779481108779057283072000000⟩,⟨3,184569439701811557040128000000⟩,⟨2,122315272548419308879872000000⟩,⟨1,60938886787217493590016000000⟩,⟨2,121441201349310591270912000000⟩,⟨3,181073148510092662407168000000⟩,⟨4,239406475999505564565504000000⟩,⟨3,178043024751817559113728000000⟩,⟨1,59060689575373228474368000000⟩,⟨2,117692005082542300200960000000⟩,⟨3,175467328717567745064960000000⟩,⟨1,58204329455211173904384000000⟩,⟨1,58062245026376710619136000000⟩,⟨3,173336060153289454387200000000⟩,⟨2,114850307445867333550080000000⟩,⟨6,341173079528488612134912000000⟩,⟨3,168695526309688341430272000000⟩,⟨3,167441399516363295817728000000⟩,⟨3,166192173563280657481728000000⟩,⟨1,55120631235688402255872000000⟩,⟨2,109827208581118591500288000000⟩,⟨1,54706938984988458614784000000⟩,⟨4,217454201390218266279936000000⟩,⟨4,215265169157960530132992000000⟩,⟨5,266020679062527403622400000000⟩,⟨1,52797827168209178984448000000⟩,⟨4,209842919668886105751552000000⟩,⟨3,155971389038713467568128000000⟩,⟨9,460709998323767175020544000000⟩,⟨2,100921616745445179260928000000⟩,⟨11,545682340966930867814400000000⟩,⟨9,434768569887723474124800000000⟩,⟨2,95199564288622004011008000000⟩,⟨13,606385536740632112136192000000⟩,⟨11,496490977512366951628800000000⟩,⟨23,989990392550634981163008000000⟩,⟨12,491219158652997839880192000000⟩,⟨35,1336881530579197368729600000000⟩,⟨19,667838095726247962214400000000⟩,⟨3,101826963003180649807872000000⟩,⟨40,1266204109189192482816000000000⟩,⟨11,319174465668182120595456000000⟩,⟨46,1205716776205467703836672000000⟩,⟨131,2402776358958908119449600000000⟩,⟨4,51741773211258991411200000000⟩,⟨44,493419362890307433136128000000⟩,⟨59,458214624669623917215744000000⟩,⟨14,150096222120937501753344000000⟩,⟨75,403159309686019160801280000000⟩,⟨121,68133113849941601550336000000⟩]
theorem ready1 : shape1.sound parts1 = true := by decide +kernel
theorem certified0_1 : Licensed shape1 48 fees0 := license ready1 (by decide +kernel)
theorem certified1_1 : Licensed shape1 52 fees1 := license ready1 (by decide +kernel)
theorem certified2_1 : Licensed shape1 53 fees2 := license ready1 (by decide +kernel)
theorem certified3_1 : Licensed shape1 49 fees3 := license ready1 (by decide +kernel)
theorem certified4_1 : Licensed shape1 34 fees4 := license ready1 (by decide +kernel)
def shape2 : Shape := ⟨88,17,0,0⟩
def parts2 : List Block := [⟨19,1513592978525303712251904000000⟩,⟨11,846665894609141278703616000000⟩,⟨4,302582092940752651812864000000⟩,⟨1,75209912496329195520000000000⟩,⟨13,961892400435552646594560000000⟩,⟨4,290115392058233121669120000000⟩,⟨1,72104674261277914693632000000⟩,⟨8,570717015631730398199808000000⟩,⟨4,281316926238882539765760000000⟩,⟨8,554631331531292050194432000000⟩,⟨9,611338276599193600524288000000⟩,⟨5,333926069553725429514240000000⟩,⟨1,66296928613557542584320000000⟩,⟨1,66139951642246250496000000000⟩,⟨7,458466288163485763239936000000⟩,⟨4,258471047957988751441920000000⟩,⟨4,255937307367436338069504000000⟩,⟨2,127023400294981079924736000000⟩,⟨1,63278334333051542175744000000⟩,⟨3,188887732543922352685056000000⟩,⟨2,125146567030317162430464000000⟩,⟨2,124524851514047971983360000000⟩,⟨2,123905078907382607118336000000⟩,⟨3,184701831603595264917504000000⟩,⟨2,122364120476358688112640000000⟩,⟨1,60950034210889845964800000000⟩,⟨2,121445359060292618158080000000⟩,⟨3,181026711503654100664320000000⟩,⟨3,179656452494077618814976000000⟩,⟨3,178300699747339286347776000000⟩,⟨1,59129865572372906508288000000⟩,⟨2,117813569187804726951936000000⟩,⟨3,175600552030666541236224000000⟩,⟨1,58232713028575641993216000000⟩,⟨1,58087940298576024305664000000⟩,⟨3,173366197707884797624320000000⟩,⟨2,114839649399990503079936000000⟩,⟨5,284527940167878504873984000000⟩,⟨4,224989777380806743818240000000⟩,⟨3,167215574154143717130240000000⟩,⟨2,110755715824073777872896000000⟩,⟨1,55163660855465962635264000000⟩,⟨2,109892570788025484705792000000⟩,⟨1,54729393055442749882368000000⟩,⟨4,217497018736490910842880000000⟩,⟨4,215223335776330304716800000000⟩,⟨5,265856280670238972313600000000⟩,⟨7,366320156723013683773440000000⟩,⟨8,410354025243743606538240000000⟩,⟨1,50679043814098754076672000000⟩,⟨2,100945764270209287323648000000⟩,⟨11,545532921672201085648896000000⟩,⟨8,386597546818578624282624000000⟩,⟨2,95328997623194201358336000000⟩,⟨14,652715273453668395909120000000⟩,⟨10,450826784390753094205440000000⟩,⟨23,989514495615308777127936000000⟩,⟨12,490729609297455536406528000000⟩,⟨35,1335372488709358161494016000000⟩,⟨19,667458840466144031145984000000⟩,⟨3,101820027425937107189760000000⟩,⟨52,1617455178379427512320000000000⟩,⟨49,1285805178934706634227712000000⟩,⟨143,2636398378925350258212864000000⟩,⟨6,79389124140411386855424000000⟩,⟨59,668166151400672895959040000000⟩,⟨127,855832282340314495057920000000⟩,⟨192,376868375310846281121792000000⟩,⟨40,565332716357576294400000000⟩]
theorem ready2 : shape2.sound parts2 = true := by decide +kernel
theorem certified0_2 : Licensed shape2 48 fees0 := license ready2 (by decide +kernel)
theorem certified1_2 : Licensed shape2 52 fees1 := license ready2 (by decide +kernel)
theorem certified2_2 : Licensed shape2 53 fees2 := license ready2 (by decide +kernel)
theorem certified3_2 : Licensed shape2 49 fees3 := license ready2 (by decide +kernel)
theorem certified4_2 : Licensed shape2 34 fees4 := license ready2 (by decide +kernel)
def shape3 : Shape := ⟨82,19,0,0⟩
def parts3 : List Block := [⟨19,1512944814062089573761024000000⟩,⟨10,769773412746230122414080000000⟩,⟨4,302875227369730738225152000000⟩,⟨1,75270376881455464710144000000⟩,⟨13,962462568856125415882752000000⟩,⟨4,290187158142657325694976000000⟩,⟨1,72110719394354145263616000000⟩,⟨8,570700647079025826594816000000⟩,⟨4,281242555100520885780480000000⟩,⟨8,554355538105645252214784000000⟩,⟨9,610838729415664613720064000000⟩,⟨5,333557266712614731251712000000⟩,⟨1,66221404601874096586752000000⟩,⟨1,66053430272011470372864000000⟩,⟨7,457832487303492915953664000000⟩,⟨4,258058369106086929629184000000⟩,⟨3,191855879779293533306880000000⟩,⟨2,127106504977170107990016000000⟩,⟨1,63316493390946631680000000000⟩,⟨3,188988666022345583886336000000⟩,⟨2,125202806025607330136064000000⟩,⟨2,124572385742994196660224000000⟩,⟨2,123944032922757529337856000000⟩,⟨3,184744467380141332365312000000⟩,⟨2,122382166418761105539072000000⟩,⟨2,121761023483549155590144000000⟩,⟨1,60646178800615141933056000000⟩,⟨3,181020645884370481053696000000⟩,⟨3,179632836446105770131456000000⟩,⟨3,178260031849458276237312000000⟩,⟨1,59112550614786651979776000000⟩,⟨2,117773481902875723431936000000⟩,⟨3,175526912477883402289152000000⟩,⟨1,58204586669201701208064000000⟩,⟨1,58058111329148160442368000000⟩,⟨2,115661929721721348685824000000⟩,⟨3,172368908034179960143872000000⟩,⟨5,284311460785279922601984000000⟩,⟨3,168809642346707476807680000000⟩,⟨3,167491172499867255177216000000⟩,⟨3,166171736213409102299136000000⟩,⟨1,55101932513150210408448000000⟩,⟨2,109764749425175983816704000000⟩,⟨5,271882337226215330414592000000⟩,⟨3,161409057457147802025984000000⟩,⟨5,266159236011132972957696000000⟩,⟨1,52808649410949886771200000000⟩,⟨7,365704943350251172921344000000⟩,⟨8,409584063809009117822976000000⟩,⟨2,101015364377928284504064000000⟩,⟨1,50303697251666752438272000000⟩,⟨10,495531819950294756229120000000⟩,⟨8,386733307125541845860352000000⟩,⟨2,95353118447896893063168000000⟩,⟨14,652785920473701284315136000000⟩,⟨10,450785478244057074892800000000⟩,⟨23,989201227958739463569408000000⟩,⟨12,490487309687229580836864000000⟩,⟨34,1298372667939674926350336000000⟩,⟨19,669162108288803521167360000000⟩,⟨3,102093025644587862982656000000⟩,⟨53,1651315690120664435392512000000⟩,⟨3,85188880101953699315712000000⟩,⟨47,1226971995260814662565888000000⟩,⟨145,2681008421864632045535232000000⟩,⟨9,119724701792413081927680000000⟩,⟨62,702637636016699344945152000000⟩,⟨121,861393149431565814595584000000⟩,⟨192,476126245446512470917120000000⟩,⟨113,29773349179964215787520000000⟩]
theorem ready3 : shape3.sound parts3 = true := by decide +kernel
theorem certified0_3 : Licensed shape3 48 fees0 := license ready3 (by decide +kernel)
theorem certified1_3 : Licensed shape3 52 fees1 := license ready3 (by decide +kernel)
theorem certified2_3 : Licensed shape3 53 fees2 := license ready3 (by decide +kernel)
theorem certified3_3 : Licensed shape3 49 fees3 := license ready3 (by decide +kernel)
theorem certified4_3 : Licensed shape3 34 fees4 := license ready3 (by decide +kernel)
def shape4 : Shape := ⟨79,20,0,0⟩
def parts4 : List Block := [⟨19,1512569449101967162343424000000⟩,⟨10,769340899237322108436480000000⟩,⟨4,302658982593378724085760000000⟩,⟨1,75214948738829404078080000000⟩,⟨13,961575528205247221334016000000⟩,⟨3,217662710669474105917440000000⟩,⟨1,72204127231316892844032000000⟩,⟨8,571371101068999982579712000000⟩,⟨5,351495866995128194826240000000⟩,⟨7,484920287780385139458048000000⟩,⟨9,611309127843015885324288000000⟩,⟨5,333772062997455989637120000000⟩,⟨1,66257565980602353057792000000⟩,⟨1,66092582727385978503168000000⟩,⟨7,458051245729320238055424000000⟩,⟨4,258155487092329894379520000000⟩,⟨3,191917286681214150770688000000⟩,⟨2,127139670594110164303872000000⟩,⟨1,63329080875511342694400000000⟩,⟨3,189027425955113052143616000000⟩,⟨2,125221099862771255476224000000⟩,⟨2,124585834054028709593088000000⟩,⟨2,123952691271584774356992000000⟩,⟨3,184746529660787309150208000000⟩,⟨2,122379099490102865559552000000⟩,⟨1,60954765511207232471040000000⟩,⟨2,121441280110155925291008000000⟩,⟨3,180995238960754695340032000000⟩,⟨3,179601523375026747211776000000⟩,⟨3,178214881070848762183680000000⟩,⟨1,59098037602352541990912000000⟩,⟨2,117737256652537647071232000000⟩,⟨3,175462745133820476653568000000⟩,⟨1,58183784624364020563968000000⟩,⟨1,58032318858989101645824000000⟩,⟨2,115611277551549774299136000000⟩,⟨3,172287399381257695002624000000⟩,⟨5,284150840039632113500160000000⟩,⟨3,168704942185235533529088000000⟩,⟨3,167374245573557410332672000000⟩,⟨2,110846969116304772169728000000⟩,⟨1,55203492987149517324288000000⟩,⟨3,164733573981595619819520000000⟩,⟨5,271648210311602295275520000000⟩,⟨3,161255447597542662733824000000⟩,⟨5,265891872144014380892160000000⟩,⟨7,366280378305284991614976000000⟩,⟨9,460826919228201430155264000000⟩,⟨2,100878616226486227304448000000⟩,⟨1,50232520419208329166848000000⟩,⟨10,494801865605018855669760000000⟩,⟨8,386104880757543822950400000000⟩,⟨2,95190228287624305704960000000⟩,⟨13,605892143250040769740800000000⟩,⟨10,451152202975238746275840000000⟩,⟨23,989806083469235498778624000000⟩,⟨12,490686776471070209212416000000⟩,⟨34,1298605247049181225549824000000⟩,⟨19,669132497654026288496640000000⟩,⟨3,102082560574920766783488000000⟩,⟨53,1650947625132619900649472000000⟩,⟨5,141473141702416560291840000000⟩,⟨45,1170454872854799545794560000000⟩,⟨147,2712258918199883330224128000000⟩,⟨8,106274178312172351782912000000⟩,⟨64,724635440289873395712000000000⟩,⟨120,861682675144480747683840000000⟩,⟨192,506988210987693722566656000000⟩,⟨154,53687623044447381749760000000⟩]
theorem ready4 : shape4.sound parts4 = true := by decide +kernel
theorem certified0_4 : Licensed shape4 48 fees0 := license ready4 (by decide +kernel)
theorem certified1_4 : Licensed shape4 52 fees1 := license ready4 (by decide +kernel)
theorem certified2_4 : Licensed shape4 53 fees2 := license ready4 (by decide +kernel)
theorem certified3_4 : Licensed shape4 49 fees3 := license ready4 (by decide +kernel)
theorem certified4_4 : Licensed shape4 34 fees4 := license ready4 (by decide +kernel)
def shape5 : Shape := ⟨76,21,0,0⟩
def parts5 : List Block := [⟨18,1434381332621024863715328000000⟩,⟨10,770794400686359096852480000000⟩,⟨1,76072682431565603536896000000⟩,⟨3,227115575671492099178496000000⟩,⟨2,150504243336661034336256000000⟩,⟨12,887912618736623597125632000000⟩,⟨4,290268808208474753728512000000⟩,⟨1,72128119834678772367360000000⟩,⟨8,570694333828187641872384000000⟩,⟨4,281168756948142883602432000000⟩,⟨7,485409177522179606052864000000⟩,⟨9,611831455965967851454464000000⟩,⟨5,334006290421199171223552000000⟩,⟨1,66302657189540580556800000000⟩,⟨1,66131823215175838728192000000⟩,⟨7,458303435662446557134848000000⟩,⟨4,258267444506854332825600000000⟩,⟨4,255657475268310939992064000000⟩,⟨2,126855483333842725502976000000⟩,⟨3,189070690546825302638592000000⟩,⟨2,125244787260327206584320000000⟩,⟨2,124604320555204604854272000000⟩,⟨2,123966028203957697904640000000⟩,⟨3,184759076879953379721216000000⟩,⟨2,122379778451086489681920000000⟩,⟨1,60951163535592397996032000000⟩,⟨2,121434528769038574682112000000⟩,⟨3,180978004172320814923776000000⟩,⟨3,179569333039128541396992000000⟩,⟨3,178176103072014122090496000000⟩,⟨1,59080057674824816787456000000⟩,⟨2,117701884899078965821440000000⟩,⟨3,175403096525373629792256000000⟩,⟨2,116169327411130875248640000000⟩,⟨2,115560028823863755276288000000⟩,⟨3,172200262282470907969536000000⟩,⟨4,227490231081399699898368000000⟩,⟨4,225091095427882915725312000000⟩,⟨3,167255954441508380737536000000⟩,⟨2,110761687733991977779200000000⟩,⟨1,55157401449907543867392000000⟩,⟨2,109876965395799626219520000000⟩,⟨1,54720070947792088989696000000⟩,⟨4,217409755239792712876032000000⟩,⟨3,161526727048024193236992000000⟩,⟨5,266325195782073834012672000000⟩,⟨1,52831446391760226877440000000⟩,⟨7,365840537708900790042624000000⟩,⟨8,409623435165768867643392000000⟩,⟨2,101007330600074504306688000000⟩,⟨3,150468547086226723700736000000⟩,⟨8,395197374080257417543680000000⟩,⟨8,386489242808087712104448000000⟩,⟨2,95276683093743852060672000000⟩,⟨13,606366034923500217040896000000⟩,⟨10,451414807030480164618240000000⟩,⟨23,990107925154854427164672000000⟩,⟨12,490695327530831314944000000000⟩,⟨34,1298162336369502361485312000000⟩,⟨19,668638145244844641484800000000⟩,⟨3,101989498294242916171776000000⟩,⟨53,1648888043786075260846080000000⟩,⟨7,197084888963244750274560000000⟩,⟨42,1088476071629666401124352000000⟩,⟨150,2758160044059713903001600000000⟩,⟨6,79301044547805477076992000000⟩,⟨64,725089386043167303794688000000⟩,⟨122,878601401365159178403840000000⟩,⟨192,526950893815082036232192000000⟩,⟨192,70240728590918141607936000000⟩,⟨6,152440801786331136000000⟩]
theorem ready5 : shape5.sound parts5 = true := by decide +kernel
theorem certified0_5 : Licensed shape5 48 fees0 := license ready5 (by decide +kernel)
theorem certified1_5 : Licensed shape5 52 fees1 := license ready5 (by decide +kernel)
theorem certified2_5 : Licensed shape5 53 fees2 := license ready5 (by decide +kernel)
theorem certified3_5 : Licensed shape5 49 fees3 := license ready5 (by decide +kernel)
theorem certified4_5 : Licensed shape5 34 fees4 := license ready5 (by decide +kernel)
def shape6 : Shape := ⟨72,22,0,0⟩
def parts6 : List Block := [⟨18,1434227369655873673101312000000⟩,⟨10,770624646878808857640960000000⟩,⟨1,76050144251941226545152000000⟩,⟨3,227054310133173377826816000000⟩,⟨2,150459033364770672082944000000⟩,⟨12,887596594524954016874496000000⟩,⟨4,290146998512489209528320000000⟩,⟨9,642517442116936462761984000000⟩,⟨4,281021945365281699790848000000⟩,⟨7,485137073017781766586368000000⟩,⟨9,611445220671808365133824000000⟩,⟨5,333780699755015252213760000000⟩,⟨1,66253696496334343766016000000⟩,⟨1,66086869807628951224320000000⟩,⟨7,457960432946978021179392000000⟩,⟨4,258064489504516295098368000000⟩,⟨3,191830832772407159685120000000⟩,⟨2,127073504497581867663360000000⟩,⟨1,63293466511635473498112000000⟩,⟨3,188910568113921490157568000000⟩,⟨2,125134940798477100122112000000⟩,⟨2,124493157303036789915648000000⟩,⟨2,123853569743486394040320000000⟩,⟨3,184585922298335715655680000000⟩,⟨2,122264183390805924249600000000⟩,⟨1,60894981146747783872512000000⟩,⟨2,121317103669295251980288000000⟩,⟨3,180797589313251394977792000000⟩,⟨3,179390425786979037216768000000⟩,⟨3,177990575203519759908864000000⟩,⟨2,117886291414127926050816000000⟩,⟨3,175673690185297382866944000000⟩,⟨1,58250773659957687484416000000⟩,⟨2,116042474069040530718720000000⟩,⟨2,115432163659017393537024000000⟩,⟨2,114823994668589861830656000000⟩,⟨5,284413266478631438254080000000⟩,⟨3,168843719092309573238784000000⟩,⟨3,167499302061733402116096000000⟩,⟨3,166162033015183221719040000000⟩,⟨1,55091406151709900144640000000⟩,⟨2,109740486767242929242112000000⟩,⟨5,271783256919624560148480000000⟩,⟨3,161319560558185551495168000000⟩,⟨5,265971270639963883438080000000⟩,⟨7,366335643131268921556992000000⟩,⟨9,460806348094302635163648000000⟩,⟨2,100860589441479500365824000000⟩,⟨3,150249294047011608723456000000⟩,⟨7,345756638826843224408064000000⟩,⟨9,434734177273616387801088000000⟩,⟨1,47629700519974542508032000000⟩,⟨14,652870457797557048311808000000⟩,⟨9,406162378537985243086848000000⟩,⟨23,991216852234220218613760000000⟩,⟨12,491224082757200157081600000000⟩,⟨35,1335736759251362064629760000000⟩,⟨18,633103163268136713584640000000⟩,⟨3,102095844875265013972992000000⟩,⟨53,1650654457910465690861568000000⟩,⟨8,225125796763756605210624000000⟩,⟨42,1086127440717657710002176000000⟩,⟨150,2754162241104746210918400000000⟩,⟨6,79307021816289118126080000000⟩,⟨65,735739981381148360048640000000⟩,⟨121,875001863586495706693632000000⟩,⟨192,546255264658389611839488000000⟩,⟨192,89576275203192111759360000000⟩,⟨70,1314136903181669498880000000⟩]
theorem ready6 : shape6.sound parts6 = true := by decide +kernel
theorem certified0_6 : Licensed shape6 48 fees0 := license ready6 (by decide +kernel)
theorem certified1_6 : Licensed shape6 52 fees1 := license ready6 (by decide +kernel)
theorem certified2_6 : Licensed shape6 53 fees2 := license ready6 (by decide +kernel)
theorem certified3_6 : Licensed shape6 49 fees3 := license ready6 (by decide +kernel)
theorem certified4_6 : Licensed shape6 34 fees4 := license ready6 (by decide +kernel)
def shape7 : Shape := ⟨67,23,0,0⟩
def parts7 : List Block := [⟨18,1434348302698297766707200000000⟩,⟨10,770751655952681844080640000000⟩,⟨1,76067558561565842079744000000⟩,⟨3,227099297252894797725696000000⟩,⟨2,150492680355850317987840000000⟩,⟨12,887832115239317509767168000000⟩,⟨4,290238089529800267661312000000⟩,⟨1,72120173825364838318080000000⟩,⟨8,570626961740650812801024000000⟩,⟨4,281132779542588567060480000000⟩,⟨7,485342957300561949229056000000⟩,⟨9,611741118552598407020544000000⟩,⟨5,333953954271355894235136000000⟩,⟨1,66292055093967637708800000000⟩,⟨1,66121136524313119162368000000⟩,⟨7,458227565822542808088576000000⟩,⟨4,258223274832572474720256000000⟩,⟨3,191951236331620006625280000000⟩,⟨2,127156862386123324784640000000⟩,⟨1,63337786456796616720384000000⟩,⟨3,189036857855922498699264000000⟩,⟨2,125222174705966006403072000000⟩,⟨2,124581665360623577333760000000⟩,⟨2,123943343057975948083200000000⟩,⟨3,184725044620686195425280000000⟩,⟨2,122357073922106130432000000000⟩,⟨1,60939791160255892684800000000⟩,⟨2,121411849498410964746240000000⟩,⟨3,180944075736750054703104000000⟩,⟨3,179535468432666086866944000000⟩,⟨3,178142446714677876228096000000⟩,⟨1,59068845157647988555776000000⟩,⟨2,117679584844566535864320000000⟩,⟨3,175369875996105804349440000000⟩,⟨2,116147314240698486620160000000⟩,⟨2,115538151091903004934144000000⟩,⟨3,172167696451775494619136000000⟩,⟨4,227447431716297319907328000000⟩,⟨4,225049048504387979968512000000⟩,⟨3,167224999448960321716224000000⟩,⟨2,110741313728101269897216000000⟩,⟨1,55147272082939272757248000000⟩,⟨2,109856954649761805238272000000⟩,⟨1,54710193082196964409344000000⟩,⟨4,217370785472417456455680000000⟩,⟨3,161498207910275361275904000000⟩,⟨5,266279274874238892244992000000⟩,⟨1,52822461899148369592320000000⟩,⟨7,365780329909427119325184000000⟩,⟨8,409560175227691659165696000000⟩,⟨2,100992521301174812934144000000⟩,⟨3,150447091779447401742336000000⟩,⟨8,395145173211614258135040000000⟩,⟨8,386444697869784970690560000000⟩,⟨2,95266817100105708994560000000⟩,⟨13,606315233485352441217024000000⟩,⟨10,451392491307898605404160000000⟩,⟨23,990118532286554357366784000000⟩,⟨12,490738562491448262131712000000⟩,⟨34,1298443099688328615690240000000⟩,⟨19,668906986503468963594240000000⟩,⟨3,102039739559690317332480000000⟩,⟨53,1650157826909749299118080000000⟩,⟨7,197309419252104474132480000000⟩,⟨43,1114193519880745714974720000000⟩,⟨149,2744469808715565240680448000000⟩,⟨8,106034010721406229676032000000⟩,⟨65,734959747122392092114944000000⟩,⟨119,865404009073159646478336000000⟩,⟨192,557928532047697878712320000000⟩,⟨192,95702261408187254046720000000⟩,⟨104,2136666846333853237248000000⟩]
theorem ready7 : shape7.sound parts7 = true := by decide +kernel
theorem certified0_7 : Licensed shape7 48 fees0 := license ready7 (by decide +kernel)
theorem certified1_7 : Licensed shape7 52 fees1 := license ready7 (by decide +kernel)
theorem certified2_7 : Licensed shape7 53 fees2 := license ready7 (by decide +kernel)
theorem certified3_7 : Licensed shape7 49 fees3 := license ready7 (by decide +kernel)
theorem certified4_7 : Licensed shape7 34 fees4 := license ready7 (by decide +kernel)
def shape8 : Shape := ⟨62,24,0,0⟩
def parts8 : List Block := [⟨18,1434377596729904010362880000000⟩,⟨10,770826031816219644395520000000⟩,⟨1,76074718749692045819904000000⟩,⟨3,227132770560104033943552000000⟩,⟨2,150515251440062090969088000000⟩,⟨12,887997893336357982437376000000⟩,⟨4,290304455492028444180480000000⟩,⟨1,72135254905099871846400000000⟩,⟨8,570778050708978945490944000000⟩,⟨4,281215852088003134488576000000⟩,⟨7,485502127110336636518400000000⟩,⟨9,611961029621454048067584000000⟩,⟨5,334089013138151980400640000000⟩,⟨1,66317173436085230370816000000⟩,⟨2,132135934469954782887936000000⟩,⟨6,392440397532248614109184000000⟩,⟨4,258342804237090051588096000000⟩,⟨4,255736008321393962778624000000⟩,⟨2,126895930045248031948800000000⟩,⟨1,63205902299267390767104000000⟩,⟨2,125929042009514561765376000000⟩,⟨1,62723684165659434418176000000⟩,⟨2,124967054072491462361088000000⟩,⟨2,124328444945626723516416000000⟩,⟨2,123692004471545053839360000000⟩,⟨3,184349415720774960414720000000⟩,⟨2,122110367073993597911040000000⟩,⟨1,60819219290011369734144000000⟩,⟨1,60662268712713449373696000000⟩,⟨3,181047790568166701137920000000⟩,⟨3,179644902162906084802560000000⟩,⟨3,178249243220512503496704000000⟩,⟨1,59107514837733737496576000000⟩,⟨2,117753280336298601086976000000⟩,⟨3,175479539456511971426304000000⟩,⟨1,58187474548165863014400000000⟩,⟨1,58035064164591204827136000000⟩,⟨2,115613956978133461106688000000⟩,⟨3,172284475321290865508352000000⟩,⟨5,284127826374482122506240000000⟩,⟨3,168680495959930449690624000000⟩,⟨3,167342004310142877696000000000⟩,⟨2,110821218084055540039680000000⟩,⟨1,55189356936584232960000000000⟩,⟨2,109937512922345523118080000000⟩,⟨1,54748676602121993846784000000⟩,⟨4,217533570508680751742976000000⟩,⟨4,215208195599109970722816000000⟩,⟨5,265765381699723450122240000000⟩,⟨7,366072085857049434390528000000⟩,⟨8,409899815641261793083392000000⟩,⟨3,151408856369448098463744000000⟩,⟨2,100246675718550751543296000000⟩,⟨8,395489927525867678859264000000⟩,⟨8,386791480454691485122560000000⟩,⟨2,95353730474519258726400000000⟩,⟨14,652643997523713763835904000000⟩,⟨9,406062699002174356586496000000⟩,⟨23,991110005521240746885120000000⟩,⟨12,491244626764260782899200000000⟩,⟨35,1336047172590911823544320000000⟩,⟨19,667540078678036802174976000000⟩,⟨3,101828638393306944897024000000⟩,⟨53,1646490879149002614374400000000⟩,⟨6,168996848108699156742144000000⟩,⟨43,1115094872466067446300672000000⟩,⟨149,2744051754872490697949184000000⟩,⟨7,92810560732522516316160000000⟩,⟨65,736085616838035772538880000000⟩,⟨120,868192271241798211338240000000⟩,⟨192,541923757285969263329280000000⟩,⟨192,82150761437545214509056000000⟩,⟨51,529914070458285686784000000⟩]
theorem ready8 : shape8.sound parts8 = true := by decide +kernel
theorem certified0_8 : Licensed shape8 48 fees0 := license ready8 (by decide +kernel)
theorem certified1_8 : Licensed shape8 52 fees1 := license ready8 (by decide +kernel)
theorem certified2_8 : Licensed shape8 53 fees2 := license ready8 (by decide +kernel)
theorem certified3_8 : Licensed shape8 49 fees3 := license ready8 (by decide +kernel)
theorem certified4_8 : Licensed shape8 34 fees4 := license ready8 (by decide +kernel)
def shape9 : Shape := ⟨56,25,0,0⟩
def parts9 : List Block := [⟨19,1512626020998140667101184000000⟩,⟨10,769372441613753788661760000000⟩,⟨4,302671936244830914478080000000⟩,⟨1,75215787385913204539392000000⟩,⟨13,961620583915281218273280000000⟩,⟨3,217670153723488505954304000000⟩,⟨1,72209747615991909580800000000⟩,⟨8,571396844381154258714624000000⟩,⟨5,351509246470726229164032000000⟩,⟨7,484943860643125546450944000000⟩,⟨9,611332628743444679884800000000⟩,⟨5,333787703823162399522816000000⟩,⟨1,66257914197694281154560000000⟩,⟨1,66097376836016563814400000000⟩,⟨7,458065992413105561272320000000⟩,⟨4,258164405325463151443968000000⟩,⟨3,191925758231126958145536000000⟩,⟨2,127143651406022027771904000000⟩,⟨1,63328831464676783030272000000⟩,⟨3,189035131925377937571840000000⟩,⟨2,125224566403114003857408000000⟩,⟨2,124589120050889307979776000000⟩,⟨2,123955792252700269215744000000⟩,⟨3,184748687283164602171392000000⟩,⟨2,122381725386193906434048000000⟩,⟨1,60958130906934647193600000000⟩,⟨2,121443597356260698095616000000⟩,⟨3,180996215526965928001536000000⟩,⟨3,179606242436664349163520000000⟩,⟨3,178214906198163135135744000000⟩,⟨1,59100721887342152908800000000⟩,⟨2,117738273058331163623424000000⟩,⟨3,175461764917424267722752000000⟩,⟨1,58186101579463419494400000000⟩,⟨1,58030440840315119075328000000⟩,⟨2,115611476228167652868096000000⟩,⟨3,172289286808557140312064000000⟩,⟨5,284147271297107951616000000000⟩,⟨3,168705280294130258804736000000⟩,⟨3,167369947171781477400576000000⟩,⟨2,110845116546152611184640000000⟩,⟨1,55204467407336728166400000000⟩,⟨3,164728075891488570998784000000⟩,⟨5,271642964645034517856256000000⟩,⟨3,161248282985709230358528000000⟩,⟨5,265883719481460994867200000000⟩,⟨7,366261148032948506198016000000⟩,⟨9,460801059653250571567104000000⟩,⟨2,100871573197827128426496000000⟩,⟨1,50226988179654614974464000000⟩,⟨9,445898988315491262529536000000⟩,⟨9,434928232100828440166400000000⟩,⟨2,95179714523680558546944000000⟩,⟨13,605817165280752780705792000000⟩,⟨10,451082994873094011617280000000⟩,⟨23,989610886518883963895808000000⟩,⟨12,490566509701760418840576000000⟩,⟨34,1298191667662605281918976000000⟩,⟨19,668856293780241496670208000000⟩,⟨3,102034212318808136220672000000⟩,⟨53,1649992731716023602905088000000⟩,⟨5,141369728554478623260672000000⟩,⟨45,1169458047769757381296128000000⟩,⟨147,2708493272370226881626112000000⟩,⟨8,106076061870681866895360000000⟩,⟨63,713527897162668787630080000000⟩,⟨121,870450650791534094450688000000⟩,⟨192,515778058583196215279616000000⟩,⟨192,61060730596764841672704000000⟩,⟨3,224643944700444672000000⟩]
theorem ready9 : shape9.sound parts9 = true := by decide +kernel
theorem certified0_9 : Licensed shape9 48 fees0 := license ready9 (by decide +kernel)
theorem certified1_9 : Licensed shape9 52 fees1 := license ready9 (by decide +kernel)
theorem certified2_9 : Licensed shape9 53 fees2 := license ready9 (by decide +kernel)
theorem certified3_9 : Licensed shape9 49 fees3 := license ready9 (by decide +kernel)
theorem certified4_9 : Licensed shape9 34 fees4 := license ready9 (by decide +kernel)
def shape10 : Shape := ⟨49,26,0,0⟩
def parts10 : List Block := [⟨19,1513066136248844606767104000000⟩,⟨10,769961241370533581291520000000⟩,⟨1,76010085548702161698816000000⟩,⟨3,226962137738614243590144000000⟩,⟨1,75298903802616427315200000000⟩,⟨13,962865181161013653798912000000⟩,⟨4,290335046071993409470464000000⟩,⟨1,72151643290602785734656000000⟩,⟨8,571032013511316801060864000000⟩,⟨4,281422745708654613233664000000⟩,⟨8,554743241341785920765952000000⟩,⟨9,611313457421456542531584000000⟩,⟨5,333841783103615894814720000000⟩,⟨1,66277095557786612269056000000⟩,⟨1,66113945732815087730688000000⟩,⟨7,458251107141232430678016000000⟩,⟨4,258308174500243496239104000000⟩,⟨4,255747183781410357903360000000⟩,⟨2,126918338229231698313216000000⟩,⟨1,63221249460124715581440000000⟩,⟨2,125967934233482052501504000000⟩,⟨1,62747194041166410547200000000⟩,⟨2,125022113648014069334016000000⟩,⟨2,124394107764952944082944000000⟩,⟨2,123768131205436356427776000000⟩,⟨3,184482922277680535568384000000⟩,⟨2,122212047759461377376256000000⟩,⟨1,60873810971362464890880000000⟩,⟨2,121284456221281326465024000000⟩,⟨3,180772544503422696554496000000⟩,⟨3,179393605410015217188864000000⟩,⟨3,178021434223345545510912000000⟩,⟨3,176656015254337873772544000000⟩,⟨3,175297332813916394225664000000⟩,⟨2,116113384543331524018176000000⟩,⟨2,115514500529533910777856000000⟩,⟨3,172153183267441065590784000000⟩,⟨4,227459978599282249826304000000⟩,⟨4,225100060788881212047360000000⟩,⟨3,167285826683452319072256000000⟩,⟨2,110794606026274482683904000000⟩,⟨1,55179254622737085235200000000⟩,⟨2,109923635758430857199616000000⟩,⟨1,54744869872119689773056000000⟩,⟨4,217538852327169158283264000000⟩,⟨4,215245534381452809994240000000⟩,⟨5,265855609715176966717440000000⟩,⟨7,366276241780495966273536000000⟩,⟨9,460896519996529793040384000000⟩,⟨1,50520977915662728953856000000⟩,⟨1,50383903675714558230528000000⟩,⟨11,545243991045324952043520000000⟩,⟨8,386321551328550617874432000000⟩,⟨2,95252197903782786367488000000⟩,⟨13,606364245226623307087872000000⟩,⟨10,451588622380995434250240000000⟩,⟨23,991001980547092419969024000000⟩,⟨12,491391356663605091106816000000⟩,⟨35,1337034583466115952803840000000⟩,⟨19,668295178173448741453824000000⟩,⟨3,101955127305500532670464000000⟩,⟨53,1648684232507513490112512000000⟩,⟨2,56781323401955270197248000000⟩,⟨47,1228497723503860877623296000000⟩,⟨145,2680892965528773832212480000000⟩,⟨8,106479556893689065242624000000⟩,⟨63,714007495887768583667712000000⟩,⟨121,858908517629254862635008000000⟩,⟨192,477093924093492279115776000000⟩,⟨151,38588737586646818488320000000⟩]
theorem ready10 : shape10.sound parts10 = true := by decide +kernel
theorem certified0_10 : Licensed shape10 48 fees0 := license ready10 (by decide +kernel)
theorem certified1_10 : Licensed shape10 52 fees1 := license ready10 (by decide +kernel)
theorem certified2_10 : Licensed shape10 53 fees2 := license ready10 (by decide +kernel)
theorem certified3_10 : Licensed shape10 49 fees3 := license ready10 (by decide +kernel)
theorem certified4_10 : Licensed shape10 34 fees4 := license ready10 (by decide +kernel)
def shape11 : Shape := ⟨34,28,0,0⟩
def parts11 : List Block := [⟨20,1592173337551335598325760000000⟩,⟨10,769687957734391551098880000000⟩,⟨1,76014272866116940333056000000⟩,⟨3,227008107635498510450688000000⟩,⟨2,150478826708241006723072000000⟩,⟨13,961481072455789505937408000000⟩,⟨4,290090969098129565024256000000⟩,⟨1,72103487733177205653504000000⟩,⟨8,570826832785204876148736000000⟩,⟨4,281436779388412002041856000000⟩,⟨8,554994154233045291368448000000⟩,⟨10,679120547290117775032320000000⟩,⟨5,333533568833002128015360000000⟩,⟨1,66228230420167001112576000000⟩,⟨1,66069267468556981764096000000⟩,⟨7,458053006843313346576384000000⟩,⟨4,258282366260165549752320000000⟩,⟨4,255782511455498064101376000000⟩,⟨2,126958328426757954207744000000⟩,⟨1,63246721880828956114944000000⟩,⟨2,126029685539286335619072000000⟩,⟨1,62783413861153404616704000000⟩,⟨2,125105094476078943043584000000⟩,⟨2,124490948119462042140672000000⟩,⟨2,123878597581691094564864000000⟩,⟨3,184673662554002524471296000000⟩,⟨2,122355564840877135233024000000⟩,⟨1,60950390360398589067264000000⟩,⟨2,121447113683561660547072000000⟩,⟨3,181039850436833405042688000000⟩,⟨3,179688215598833536598016000000⟩,⟨4,237492128266849527791616000000⟩,⟨2,117853422949952104955904000000⟩,⟨4,233930432804549421957120000000⟩,⟨2,116080551572907752423424000000⟩,⟨2,115493132837577972252672000000⟩,⟨3,172142151416167727628288000000⟩,⟨5,283991479973558888693760000000⟩,⟨3,168657301129439075106816000000⟩,⟨3,167361354007197583933440000000⟩,⟨2,110857186445632528711680000000⟩,⟨1,55214134752144811622400000000⟩,⟨3,164787192592503596384256000000⟩,⟨5,271807705943099871068160000000⟩,⟨3,161391637767309033996288000000⟩,⟨5,266183252739800574197760000000⟩,⟨1,52818180798953570697216000000⟩,⟨7,365847800277306200555520000000⟩,⟨5,257191341862398480875520000000⟩,⟨4,203296630455897472106496000000⟩,⟨2,100834224544563330023424000000⟩,⟨11,544973703677195461853184000000⟩,⟨8,386238316687958785130496000000⟩,⟨2,95244693615088342401024000000⟩,⟨13,606428445988204824231936000000⟩,⟨10,451750348893971561840640000000⟩,⟨24,1033265808088125759553536000000⟩,⟨12,490353109441016343035904000000⟩,⟨34,1297923977499397025955840000000⟩,⟨19,668656568077123307175936000000⟩,⟨3,101987187246965418098688000000⟩,⟨50,1561880320166335846809600000000⟩,⟨2,57248049254893404291072000000⟩,⟨49,1285001331861659266842624000000⟩,⟨141,2594317058239971465363456000000⟩,⟨5,66134266094456600002560000000⟩,⟨58,658725378018377122971648000000⟩,⟨129,871857523348810902798336000000⟩,⟨192,353690098977530393395200000000⟩,⟨71,6822851422462427529216000000⟩]
theorem ready11 : shape11.sound parts11 = true := by decide +kernel
theorem certified0_11 : Licensed shape11 48 fees0 := license ready11 (by decide +kernel)
theorem certified1_11 : Licensed shape11 52 fees1 := license ready11 (by decide +kernel)
theorem certified2_11 : Licensed shape11 53 fees2 := license ready11 (by decide +kernel)
theorem certified3_11 : Licensed shape11 49 fees3 := license ready11 (by decide +kernel)
theorem certified4_11 : Licensed shape11 34 fees4 := license ready11 (by decide +kernel)
def shape12 : Shape := ⟨6,31,0,0⟩
def parts12 : List Block := [⟨21,1673462354827052871843840000000⟩,⟨12,924251153235572213415936000000⟩,⟨4,302967007151241096069120000000⟩,⟨2,150529334296628927397888000000⟩,⟨14,1036002755577154669903872000000⟩,⟨4,290345674723287108157440000000⟩,⟨1,72193598011116493996032000000⟩,⟨9,642770180885831790624768000000⟩,⟨5,351674906654775872323584000000⟩,⟨8,554693452595600535060480000000⟩,⟨10,679639734204982068510720000000⟩,⟨6,400519796838042748059648000000⟩,⟨1,66228920969742954528768000000⟩,⟨1,66074160008152850890752000000⟩,⟨8,523226639182379215749120000000⟩,⟨4,258038699628127547031552000000⟩,⟨4,255668440602348055166976000000⟩,⟨2,126948384616190128422912000000⟩,⟨1,63255551590757840191488000000⟩,⟨3,188875579343766821535744000000⟩,⟨2,125185163034977831485440000000⟩,⟨3,186682917098908175302656000000⟩,⟨2,123724125344284354805760000000⟩,⟨3,184492509430302652760064000000⟩,⟨2,122270677945367451402240000000⟩,⟨1,60920297285988438245376000000⟩,⟨2,121402248876549616435200000000⟩,⟨3,181018833611442688622592000000⟩,⟨4,239347560108222803607552000000⟩,⟨3,178007826401830721028096000000⟩,⟨3,176717897087173834309632000000⟩,⟨3,175440997792483297984512000000⟩,⟨1,58193354041136098836480000000⟩,⟨1,58056019194828413730816000000⟩,⟨3,173310210491341890650112000000⟩,⟨2,114835641523947448565760000000⟩,⟨5,284629367906682882490368000000⟩,⟨4,225179648533063375257600000000⟩,⟨3,167417834307492951097344000000⟩,⟨3,166171330835134004330496000000⟩,⟨1,55110316974096384000000000000⟩,⟨2,109810027025804715098112000000⟩,⟨1,54700011159463969947648000000⟩,⟨4,217414002427185669341184000000⟩,⟨4,215217600235850703568896000000⟩,⟨5,265946375214892388450304000000⟩,⟨1,52783583615582027120640000000⟩,⟨1,52643625654379452825600000000⟩,⟨6,313033221651506649366528000000⟩,⟨9,460475737209264705896448000000⟩,⟨2,100858186139269173608448000000⟩,⟨11,545250246594314012983296000000⟩,⟨8,386567695063245335298048000000⟩,⟨2,95339938981050027343872000000⟩,⟨14,652940003786723747168256000000⟩,⟨10,451080980545081222103040000000⟩,⟨23,990042543896779098685440000000⟩,⟨12,490798076828888597004288000000⟩,⟨34,1297661630512006721175552000000⟩,⟨18,633025695808539377270784000000⟩,⟨3,101965712559957248311296000000⟩,⟨40,1265938853034238578524160000000⟩,⟨10,290014077204596564951040000000⟩,⟨45,1180729485358480116154368000000⟩,⟨133,2430195922751534120042496000000⟩,⟨4,51529796440093418323968000000⟩,⟨46,514917726348985546309632000000⟩,⟨146,860295865429284424777728000000⟩,⟨164,151150685485249073774592000000⟩]
theorem ready12 : shape12.sound parts12 = true := by decide +kernel
theorem certified0_12 : Licensed shape12 48 fees0 := license ready12 (by decide +kernel)
theorem certified1_12 : Licensed shape12 52 fees1 := license ready12 (by decide +kernel)
theorem certified2_12 : Licensed shape12 53 fees2 := license ready12 (by decide +kernel)
theorem certified3_12 : Licensed shape12 49 fees3 := license ready12 (by decide +kernel)
theorem certified4_12 : Licensed shape12 34 fees4 := license ready12 (by decide +kernel)
def shape13 : Shape := ⟨0,32,0,0⟩
def parts13 : List Block := [⟨22,1751663699207275400921088000000⟩,⟨11,846709973973324577898496000000⟩,⟨1,76019383455735946936320000000⟩,⟨4,302493814551277700382720000000⟩,⟨1,75228154556381606707200000000⟩,⟨14,1036675923906106459422720000000⟩,⟨4,290558805782507148017664000000⟩,⟨1,72250459398559368216576000000⟩,⟨10,713976784246872609914880000000⟩,⟨4,281267450518121452929024000000⟩,⟨9,623877782598999468933120000000⟩,⟨10,678720270841070663761920000000⟩,⟨5,333685186495069248552960000000⟩,⟨1,66285175016766622924800000000⟩,⟨2,132119559261640433074176000000⟩,⟨7,457699269229918178770944000000⟩,⟨4,258259357565771927519232000000⟩,⟨4,255882496643065429622784000000⟩,⟨2,127052645327923423739904000000⟩,⟨1,63304649144846254080000000000⟩,⟨3,189028893484824240586752000000⟩,⟨1,62715069529809336926208000000⟩,⟨2,124989119413728854409216000000⟩,⟨2,124402009182129195319296000000⟩,⟨2,123815999931656750235648000000⟩,⟨3,184627646083630022787072000000⟩,⟨2,122355807290080402341888000000⟩,⟨2,121773667904161050525696000000⟩,⟨1,60668878591499106779136000000⟩,⟨4,241225723293498064502784000000⟩,⟨3,179400914569769049391104000000⟩,⟨3,178103640048067833495552000000⟩,⟨1,59080250590248365457408000000⟩,⟨2,117729899403891091439616000000⟩,⟨3,175520454970517533753344000000⟩,⟨1,58220876881884295987200000000⟩,⟨1,58078141400215921360896000000⟩,⟨3,173379425353524905508864000000⟩,⟨3,172099902049773416349696000000⟩,⟨5,284000202425286965329920000000⟩,⟨3,168706611419492388962304000000⟩,⟨3,167441196873314155364352000000⟩,⟨3,166179654816022212378624000000⟩,⟨1,55113546433028539023360000000⟩,⟨2,109808449377121635139584000000⟩,⟨1,54695191490343154483200000000⟩,⟨4,217390583764915857653760000000⟩,⟨4,215173247092162541125632000000⟩,⟨5,265862600690661033246720000000⟩,⟨2,105383107573657337069568000000⟩,⟨5,261063182346225199349760000000⟩,⟨9,461342623344487689093120000000⟩,⟨3,151347049023885117751296000000⟩,⟨10,495772155248852273725440000000⟩,⟨9,434821176511796242022400000000⟩,⟨2,95175212873970326962176000000⟩,⟨13,605889534960294841810944000000⟩,⟨10,451177376912260548526080000000⟩,⟨23,989462844913655274799104000000⟩,⟨11,449876193973853717790720000000⟩,⟨33,1261564112240981795930112000000⟩,⟨18,633978448828818410962944000000⟩,⟨3,102039709407391676104704000000⟩,⟨43,1352320752650096870424576000000⟩,⟨6,172739303913565093625856000000⟩,⟨44,1153215178256616567865344000000⟩,⟨127,2322561917435762876350464000000⟩,⟨15,187887228159512417402880000000⟩,⟨34,367684795783908522196992000000⟩,⟨158,861946429404888038375424000000⟩,⟨134,95062392149014619357184000000⟩]
theorem ready13 : shape13.sound parts13 = true := by decide +kernel
theorem certified0_13 : Licensed shape13 48 fees0 := license ready13 (by decide +kernel)
theorem certified1_13 : Licensed shape13 52 fees1 := license ready13 (by decide +kernel)
theorem certified2_13 : Licensed shape13 53 fees2 := license ready13 (by decide +kernel)
theorem certified3_13 : Licensed shape13 49 fees3 := license ready13 (by decide +kernel)
theorem certified4_13 : Licensed shape13 34 fees4 := license ready13 (by decide +kernel)
def shape14 : Shape := ⟨6,1,0,0⟩
def parts14 : List Block := [⟨192,15428967287483462854901760000000⟩,⟨116,9115186657335121818943488000000⟩,⟨76,5888648741794220451299328000000⟩,⟨86,6584532441300645093310464000000⟩,⟨7,532282877398555281063936000000⟩,⟨56,4238444751917157502156800000000⟩,⟨22,1655497872969653385953280000000⟩,⟨21,1575206111961800989212672000000⟩,⟨181,13374134742604393268379648000000⟩,⟨11,801159025945164594020352000000⟩,⟨47,3408242921495779520544768000000⟩,⟨7,505545532403155860455424000000⟩,⟨7,505016440140256965033984000000⟩,⟨131,9352960155906071819452416000000⟩,⟨2,141357309046945236910080000000⟩,⟨67,4710668311217845427503104000000⟩,⟨120,8317318705972549213224960000000⟩,⟨3,205974085308276346454016000000⟩,⟨141,9574106820542625780596736000000⟩,⟨51,3411787544618673320755200000000⟩,⟨25,1662583988516847585067008000000⟩,⟨16,1060656501811963811069952000000⟩,⟨22,1454083620381828513792000000000⟩,⟨109,7130892481998401581350912000000⟩,⟨20,1295216829893956369121280000000⟩,⟨43,2770929383973296483598336000000⟩,⟨55,3516874728632778381852672000000⟩,⟨31,1968778065448182947512320000000⟩,⟨8,506500300057363076874240000000⟩,⟨8,505856788377036342165504000000⟩,⟨40,2519648553262890363125760000000⟩,⟨7,439288275929849969246208000000⟩,⟨1,62717811804560014442496000000⟩,⟨32,2001628709566229728198656000000⟩,⟨32,1991419319681568479379456000000⟩,⟨32,1981241407581495566008320000000⟩,⟨48,2952847270877964691046400000000⟩,⟨32,1955934041411076772331520000000⟩,⟨15,913374335284288025001984000000⟩,⟨1,60815191895893420277760000000⟩,⟨25,1517139459508069028855808000000⟩,⟨49,2955858371521281820459008000000⟩,⟨49,2932453372458368906035200000000⟩,⟨49,2909168090617226408755200000000⟩,⟨8,472761978397193618325504000000⟩,⟨11,649037871593006856929280000000⟩,⟨23,1353319301739643379122176000000⟩,⟨50,2924464849296307008307200000000⟩,⟨8,465691898771145479946240000000⟩,⟨25,1451344405668424829632512000000⟩,⟨33,1906656176968842259464192000000⟩,⟨42,2411685998300315185053696000000⟩,⟨11,628868296098974835671040000000⟩,⟨65,3692742048243122050695168000000⟩,⟨51,2869579307353063165526016000000⟩,⟨51,2845273857474476727336960000000⟩,⟨25,1385897967505045148663808000000⟩,⟨9,497505916573784065179648000000⟩,⟨18,992756901806741315911680000000⟩,⟨34,1867034604273612910755840000000⟩,⟨9,492427871635350447194112000000⟩,⟨69,3750560915526715546533888000000⟩,⟨52,2797716504804290238873600000000⟩,⟨1,53558894377392943398912000000⟩,⟨79,4202624575963959172005888000000⟩,⟨8,422433733845402318274560000000⟩,⟨105,5491118414111517676929024000000⟩,⟨2,103634778874790718996480000000⟩,⟨135,6913235355597789578919936000000⟩,⟨36,1816358930433376274350080000000⟩,⟨19,954049972249410681176064000000⟩,⟨146,7226231469792412036497408000000⟩,⟨46,2238577590719624753184768000000⟩,⟨84,4041081446605789905027072000000⟩,⟨28,1333673634198194890997760000000⟩,⟨80,3773952224997588043038720000000⟩,⟨129,5972410353787259312406528000000⟩,⟨63,2866503931047401152315392000000⟩,⟨92,4127359918432166778765312000000⟩,⟨100,4408010590989817951027200000000⟩,⟨192,8238016491374230697410560000000⟩,⟨66,2764250044905402259734528000000⟩,⟨126,5182542697596681170976768000000⟩,⟨59,2384428850919649734819840000000⟩,⟨133,5277210923696578258010112000000⟩,⟨192,7382498099527349446901760000000⟩,⟨192,7109308229046132856061952000000⟩,⟨16,580295995753991019429888000000⟩,⟨176,6261714679229272264015872000000⟩,⟨115,3972506036968142016086016000000⟩,⟨45,1529193779709741620527104000000⟩,⟨32,1078846132471542155575296000000⟩,⟨192,6324854563355305445425152000000⟩,⟨192,6074877029411587306291200000000⟩,⟨192,5830553859128956437921792000000⟩,⟨192,5591825564318097903452160000000⟩,⟨3,85508723035313734680576000000⟩,⟨189,5273123933754383031336960000000⟩,⟨192,5130915648354438088753152000000⟩,⟨192,4908615050823006934794240000000⟩,⟨165,4044815758699796845559808000000⟩,⟨27,646855617306291521716224000000⟩,⟨192,4480025135714367449333760000000⟩,⟨192,4273616841758529244102656000000⟩,⟨192,4072387005949258814717952000000⟩,⟨192,3876276140097241224314880000000⟩,⟨192,3685224756013161536028672000000⟩,⟨192,3499173365507704812994560000000⟩,⟨192,3318062480391556118347776000000⟩,⟨192,3141832612475400515223552000000⟩,⟨192,2970424273569923066757120000000⟩,⟨192,2803777975485808836083712000000⟩,⟨192,2641834230033742886338560000000⟩,⟨69,910746655197622047866880000000⟩,⟨123,1573786893826788232790016000000⟩,⟨192,2331816444268496082173952000000⟩,⟨192,2183623427576685354024960000000⟩,⟨192,2039895010759663159345152000000⟩,⟨147,1467395478779216987160576000000⟩,⟨45,433176226848897574109184000000⟩,⟨192,1765594023992724622934016000000⟩,⟨192,1634902477664178407473152000000⟩,⟨192,1508437578453160978022400000000⟩,⟨192,1386139838170357397716992000000⟩,⟨192,1267949768626452729692160000000⟩,⟨192,1153807881632132037083136000000⟩,⟨192,1043654688998080383025152000000⟩,⟨192,937430702534982830653440000000⟩,⟨192,835076434053524443103232000000⟩,⟨192,736532395364390283509760000000⟩,⟨192,888949462944125458317312000000⟩,⟨192,1048679984157641939091456000000⟩,⟨192,838512670457577439494144000000⟩,⟨192,658499784720824175427584000000⟩,⟨192,506305063512468262748160000000⟩,⟨192,379592243397595817312256000000⟩,⟨192,276025060941292954976256000000⟩,⟨192,193267252708645791596544000000⟩,⟨192,128982555264740443029504000000⟩,⟨192,80834705174663025131520000000⟩,⟨192,46487439003499653758976000000⟩,⟨192,23604493316336444768256000000⟩,⟨192,9849604678259514015744000000⟩,⟨192,2886509654354977357824000000⟩,⟨192,378944809708950650880000000⟩,⟨78,2673969712933109760000000⟩]
theorem ready14 : shape14.sound parts14 = true := by decide +kernel
theorem certified0_14 : Licensed shape14 3 fees0 := license ready14 (by decide +kernel)
theorem certified1_14 : Licensed shape14 3 fees1 := license ready14 (by decide +kernel)
theorem certified2_14 : Licensed shape14 3 fees2 := license ready14 (by decide +kernel)
theorem certified3_14 : Licensed shape14 3 fees3 := license ready14 (by decide +kernel)
theorem certified4_14 : Licensed shape14 3 fees4 := license ready14 (by decide +kernel)
def shape15 : Shape := ⟨4,1,0,8⟩
def parts15 : List Block := [⟨192,15426658947804492255020974080000⟩,⟨113,8878305026084417790887854080000⟩,⟨79,6119748763909640411928330240000⟩,⟨82,6277000450568919740779069440000⟩,⟨7,532319484377637362616238080000⟩,⟨57,4314052124442378976816005120000⟩,⟨21,1580202532909964902166691840000⟩,⟨25,1874761684035476337855037440000⟩,⟨177,13075158003200036334930493440000⟩,⟨15,1092226002924671979025858560000⟩,⟨43,3117462414630872199124746240000⟩,⟨8,577774053939821864642150400000⟩,⟨7,504980268143882818470543360000⟩,⟨133,9494195347806715679995330560000⟩,⟨1,70663334417598928807526400000⟩,⟨67,4710324905963630166131343360000⟩,⟨120,8317679961590816677216911360000⟩,⟨5,343284927070901915560181760000⟩,⟨141,9573646572026166477056901120000⟩,⟨51,3412260681280917148296806400000⟩,⟨27,1795713143826801812750991360000⟩,⟨16,1060615495837572364715950080000⟩,⟨23,1520068411140295071207260160000⟩,⟨110,7195880668354980244598292480000⟩,⟨16,1036531036222031705265930240000⟩,⟨48,3094240068548154317891174400000⟩,⟨56,3580973014932494112215531520000⟩,⟨33,2095683489973901594198016000000⟩,⟨8,506426766220050130678579200000⟩,⟨8,505796846328615171037593600000⟩,⟨39,2456755915518092860973383680000⟩,⟨1,62799800919253018544701440000⟩,⟨8,502029491957883829766062080000⟩,⟨33,2064260318990888722067619840000⟩,⟨33,2053655400006047611669708800000⟩,⟨32,1981327896417798831829155840000⟩,⟨50,3076017035660411900225126400000⟩,⟨33,2016995302368420913081221120000⟩,⟨2,121906686352008072438743040000⟩,⟨15,913082081924574243575562240000⟩,⟨25,1517021161686462453952020480000⟩,⟨50,3016195403459715680462438400000⟩,⟨51,3052120887767488625710202880000⟩,⟨50,2968491568033226480969318400000⟩,⟨1,59128627185757761023508480000⟩,⟨8,472707948679249926849822720000⟩,⟨34,2002337239565327469694156800000⟩,⟨51,2983328377206538419398246400000⟩,⟨9,523962933291933698194145280000⟩,⟨26,1509470061202173696532807680000⟩,⟨35,2022139290097672755609600000000⟩,⟨29,1666957965127860768567459840000⟩,⟨14,801982515509324777190850560000⟩,⟨79,4491991507073422718565089280000⟩,⟨52,2925884588484290362579353600000⟩,⟨47,2623610738716762618755809280000⟩,⟨7,389058964017800992724090880000⟩,⟨36,1993953353313196785779343360000⟩,⟨18,992647334035075076637327360000⟩,⟨36,1976666882076731134889164800000⟩,⟨8,437700921153193620209664000000⟩,⟨73,3967962450319005754251018240000⟩,⟨14,755632431026427818315612160000⟩,⟨41,2203076399891743578335477760000⟩,⟨82,4362337925985858504747909120000⟩,⟨10,528017417462580172742983680000⟩,⟨59,3097817872623122906913177600000⟩,⟨52,2705613988954797516033884160000⟩,⟨140,7170624883488862811974533120000⟩,⟨2,101245383768055010269593600000⟩,⟨38,1917328405490789526963486720000⟩,⟨152,7549904838992471652866457600000⟩,⟨23,1125923492144683410330746880000⟩,⟨138,6665620946721918903425433600000⟩,⟨30,1428812018007056773247139840000⟩,⟨1,47501789656014773865676800000⟩,⟨192,8974267930696716052542259200000⟩,⟨29,1330401717973491528216084480000⟩,⟨163,7357197006471515549498081280000⟩,⟨3,133507185609610270510940160000⟩,⟨189,8274235326132082578837995520000⟩,⟨192,8134592016828500880780165120000⟩,⟨7,291499300658841256997683200000⟩,⟨185,7576541503562899028713144320000⟩,⟨15,603656697376831386581729280000⟩,⟨177,7004326581335470391631544320000⟩,⟨192,7354314685365657672729231360000⟩,⟨192,7106931109521861884069806080000⟩,⟨26,943718270545606443561123840000⟩,⟨166,5922011206249943483854356480000⟩,⟨159,5507445547908206417915412480000⟩,⟨33,1123162005167732500400701440000⟩,⟨17,575956990976615328472104960000⟩,⟨175,5825506953550212244218839040000⟩,⟨192,6178198097586596206828584960000⟩,⟨192,5960710298968206737387028480000⟩,⟨192,5748901675659202681393643520000⟩,⟨165,4775491603474378747084800000000⟩,⟨27,767182591447330409160376320000⟩,⟨192,5341930664292432879707750400000⟩,⟨192,5146574731582662169916866560000⟩,⟨192,4956510884878266945377402880000⟩,⟨192,4771644452539698724963614720000⟩,⟨71,1718718430044388412644392960000⟩,⟨121,2873163173157602215274741760000⟩,⟨192,4417129345774757373856972800000⟩,⟨192,4247295529442195282759516160000⟩,⟨192,4082288843663082274978529280000⟩,⟨192,3922018818170777871235153920000⟩,⟨192,3766395822973223192619909120000⟩,⟨192,3615331068352940960592691200000⟩,⟨192,3468736604867035496982773760000⟩,⟨192,3326525323347192723988807680000⟩,⟨192,3188610954899680164178821120000⟩,⟨192,3054908070905346940490219520000⟩,⟨192,2925332083019623776229785600000⟩,⟨192,2799799243172522995073679360000⟩,⟨192,2678226643568638521067438080000⟩,⟨187,2495313010917652544484802560000⟩,⟨5,65219205769493334141173760000⟩,⟨192,2446634735281802192533585920000⟩,⟨192,2336453812380946187943936000000⟩,⟨192,2229909901287498190380072960000⟩,⟨192,2126924295578960125734420480000⟩,⟨192,2027419129107415520268779520000⟩,⟨192,1931317375999529500614328320000⟩,⟨42,409994715314379195953971200000⟩,⟨150,1428548135342169597817651200000⟩,⟨192,1749020207754301727110594560000⟩,⟨192,1662674942243198228370554880000⟩,⟨192,1579433389348229825660190720000⟩,⟨192,1499222724568969647457566720000⟩,⟨192,1421970963679572422610124800000⟩,⟨192,1347606962728774480334684160000⟩,⟨192,1276060418039893750217441280000⟩,⟨192,1207261866210829762213969920000⟩,⟨192,1141142684114063646649221120000⟩,⟨192,1077635088896658134217523200000⟩,⟨192,1016672137980257555982581760000⟩,⟨192,958187729061087843377479680000⟩,⟨192,902116600109956528204677120000⟩,⟨192,848394329372252742636011520000⟩,⟨192,796957335367947219212697600000⟩,⟨192,747742876891592290845327360000⟩,⟨192,700689053012321890813870080000⟩,⟨192,655734803073851552767672320000⟩,⟨192,612819906694478410725457920000⟩,⟨192,571884983767081199075328000000⟩,⟨192,532871494459120252574760960000⟩,⟨192,495721739212637506350612480000⟩,⟨192,460378858744256495899115520000⟩,⟨192,426786834045182357085880320000⟩,⟨192,394890486381201826145894400000⟩,⟨192,364635477292683239683522560000⟩,⟨192,335968308594576534672506880000⟩,⟨192,308836322376413248455966720000⟩,⟨192,283187701002306518746398720000⟩,⟨192,258971467110951083625676800000⟩,⟨192,236137483615623281545052160000⟩,⟨192,214636453704181051325153280000⟩,⟨192,194419920839063932155985920000⟩,⟨192,175440268757293063596933120000⟩,⟨192,157650721470471185576755200000⟩,⟨192,141005343264782638393589760000⟩,⟨192,125459038700993362714951680000⟩,⟨192,110967552614450899577733120000⟩,⟨192,97487470115084390388203520000⟩,⟨192,84976216587404576922009600000⟩,⟨192,73392057690503801324175360000⟩,⟨192,62694099358056006109102080000⟩,⟨192,52842287798316734160568320000⟩,⟨192,57805481844960909758300160000⟩,⟨192,67535096025997917259038720000⟩,⟨192,50252906004547343745024000000⟩,⟨192,36306027480202506047324160000⟩,⟨192,25294809856724142768783360000⟩,⟨192,16834967558793684980858880000⟩,⟨192,10557580032013256223621120000⟩,⟨192,6109091742905672505753600000⟩,⟨192,3151312178914442304552960000⟩,⟨192,1361415848403766565928960000⟩,⟨192,431942280658538704404480000⟩,⟨192,70796025884344603115520000⟩,⟨117,1483489954269285580800000⟩]
theorem ready15 : shape15.sound parts15 = true := by decide +kernel
theorem certified0_15 : Licensed shape15 3 fees0 := license ready15 (by decide +kernel)
theorem certified1_15 : Licensed shape15 3 fees1 := license ready15 (by decide +kernel)
theorem certified2_15 : Licensed shape15 3 fees2 := license ready15 (by decide +kernel)
theorem certified3_15 : Licensed shape15 3 fees3 := license ready15 (by decide +kernel)
theorem certified4_15 : Licensed shape15 3 fees4 := license ready15 (by decide +kernel)
def shape16 : Shape := ⟨0,2,0,0⟩
def parts16 : List Block := [⟨192,15456691662162729168273408000000⟩,⟨161,12674478979854715239530496000000⟩,⟨31,2410595959166845452288000000000⟩,⟨153,11757144957940464504274944000000⟩,⟨8,608353291347616393592832000000⟩,⟨31,2351381100813046275637248000000⟩,⟨34,2568001716586756229824512000000⟩,⟨24,1805831349550052319166464000000⟩,⟨134,9978315093402303654789120000000⟩,⟨93,6821744570972513015169024000000⟩,⟨65,4717783458117878564782080000000⟩,⟨9,649991757761585964122112000000⟩,⟨8,577109806547582592221184000000⟩,⟨17,1224295038073639236796416000000⟩,⟨131,9340402966896306191597568000000⟩,⟨61,4292849063144766080286720000000⟩,⟨13,910245496826759421100032000000⟩,⟨133,9219519288355890008162304000000⟩,⟨46,3149408834197765061345280000000⟩,⟨114,7718465259538324114636800000000⟩,⟨78,5210267404090585505071104000000⟩,⟨6,398416184511765503016960000000⟩,⟨17,1127007860351850560618496000000⟩,⟨26,1718408416474169119604736000000⟩,⟨119,7784229993983971367583744000000⟩,⟨24,1553909971602484698808320000000⟩,⟨44,2834919126216691051659264000000⟩,⟨60,3836847084917725129605120000000⟩,⟨35,2222774739157394294046720000000⟩,⟨8,506474122036516714708992000000⟩,⟨9,569077503640563722747904000000⟩,⟨36,2268843597435202058059776000000⟩,⟨7,439778149011328884277248000000⟩,⟨9,564766702481389277675520000000⟩,⟨35,2189238543893416700805120000000⟩,⟨34,2115925197878090847485952000000⟩,⟨35,2167100538761039920496640000000⟩,⟨52,3199026978740548938498048000000⟩,⟨20,1223831056440333804503040000000⟩,⟨15,915484307818912237486080000000⟩,⟨18,1095881046074689298890752000000⟩,⟨26,1577745151539798055845888000000⟩,⟨53,3197199215177165893533696000000⟩,⟨53,3171808256406708133822464000000⟩,⟨27,1606090695450817429241856000000⟩,⟨26,1540407864321762340110336000000⟩,⟨9,531803077930473413935104000000⟩,⟨35,2061215017681827688611840000000⟩,⟨54,3158644912932380006154240000000⟩,⟨9,523907582532431741190144000000⟩,⟨26,1509452549164394504257536000000⟩,⟨33,1907172948764334892253184000000⟩,⟨3,172899014323493282512896000000⟩,⟨45,2583894470358656711393280000000⟩,⟨81,4605815580112730069139456000000⟩,⟨54,3038383673350203044265984000000⟩,⟨9,503903535777289469952000000000⟩,⟨46,2564405394652818906808320000000⟩,⟨36,1993997775480743278411776000000⟩,⟨18,992751143705609008840704000000⟩,⟨37,2031779327182845513302016000000⟩,⟨9,492413390031264721403904000000⟩,⟨46,2505781867336797182754816000000⟩,⟨27,1462232477047676081799168000000⟩,⟨56,3012666542718855593066496000000⟩,⟨83,4415462841338840923766784000000⟩,⟨9,475227009770725548490752000000⟩,⟨17,895756219992308132610048000000⟩,⟨95,4960207002476372652195840000000⟩,⟨97,4985381113018666520150016000000⟩,⟨44,2235150505204190446878720000000⟩,⟨38,1917222017047502178484224000000⟩,⟨110,5481528714155968254443520000000⟩,⟨61,2996191336109694289182720000000⟩,⟨131,6330136381634260703379456000000⟩,⟨4,191057553471834293796864000000⟩,⟨29,1381232306504634437468160000000⟩,⟨159,7450620963665136369795072000000⟩,⟨56,2575131502283484124151808000000⟩,⟨136,6148562315954810671595520000000⟩,⟨22,980673567418861979959296000000⟩,⟨170,7448046398252845687111680000000⟩,⟨192,8138032530079527305478144000000⟩,⟨2,83256635908891243708416000000⟩,⟨186,7607732980552459836456960000000⟩,⟨4,160685159138086221250560000000⟩,⟨192,7569689966369121245331456000000⟩,⟨192,7292121366526262727671808000000⟩,⟨143,5253409577367001242796032000000⟩,⟨49,1765602662841544096088064000000⟩,⟨192,6750405851553652669415424000000⟩,⟨46,1577901928821156678205440000000⟩,⟨44,1495172373551139260989440000000⟩,⟨102,3413271162326972370518016000000⟩,⟨192,6226874343783075850223616000000⟩,⟨192,5972035752942758881394688000000⟩,⟨192,5721872956316000993673216000000⟩,⟨101,2911126214203865587777536000000⟩,⟨91,2565303003836620189728768000000⟩,⟨192,5235747802253896823341056000000⟩,⟨192,4999871973093917721624576000000⟩,⟨192,4768844994698232062803968000000⟩,⟨34,820774453453056489553920000000⟩,⟨158,3721935677751466947772416000000⟩,⟨192,4321510646750475435638784000000⟩,⟨192,4105289805473771648188416000000⟩,⟨192,3894090871512095665422336000000⟩,⟨192,3687957109003131077787648000000⟩,⟨192,3486931782084561475731456000000⟩,⟨192,3291058154894070449700864000000⟩,⟨192,3100379491569341590142976000000⟩,⟨192,2914939056248058487504896000000⟩,⟨192,2734780113067904732233728000000⟩,⟨156,2093027064904477136388096000000⟩,⟨36,466918861262086778388480000000⟩,⟨192,2390479759681719625580544000000⟩,⟨192,2226424877751055455092736000000⟩,⟨192,2067824544512254993760256000000⟩,⟨161,1615709078188210491752448000000⟩,⟨31,299012945914791340277760000000⟩,⟨192,1767160580660979560349696000000⟩,⟨192,1625183478323871769165824000000⟩,⟨192,1488833981229362048925696000000⟩,⟨192,1358155353515133990076416000000⟩,⟨192,1233190859318871183065088000000⟩,⟨192,1113983762778257218338816000000⟩,⟨192,1000577328030975686344704000000⟩,⟨192,893014819214710177529856000000⟩,⟨192,791339500467144282341376000000⟩,⟨192,695594635925961591226368000000⟩,⟨192,605823489728845694631936000000⟩,⟨192,522069326013480183005184000000⟩,⟨192,444375408917548646793216000000⟩,⟨192,372785002578734676443136000000⟩,⟨192,307341371134721862402048000000⟩,⟨192,248087778723193795117056000000⟩,⟨192,195067489481834065035264000000⟩,⟨192,148323767548326262603776000000⟩,⟨192,107899877060353978269696000000⟩,⟨192,73839082155600802480128000000⟩,⟨192,46184646971750325682176000000⟩,⟨192,24979835646486138322944000000⟩,⟨192,10267912317491830849536000000⟩,⟨192,2092141122450993709056000000⟩,⟨46,15645280634476167168000000⟩]
theorem ready16 : shape16.sound parts16 = true := by decide +kernel
theorem certified0_16 : Licensed shape16 3 fees0 := license ready16 (by decide +kernel)
theorem certified1_16 : Licensed shape16 3 fees1 := license ready16 (by decide +kernel)
theorem certified2_16 : Licensed shape16 3 fees2 := license ready16 (by decide +kernel)
theorem certified3_16 : Licensed shape16 3 fees3 := license ready16 (by decide +kernel)
theorem certified4_16 : Licensed shape16 3 fees4 := license ready16 (by decide +kernel)
def shape17 : Shape := ⟨7,0,0,0⟩
def parts17 : List Block := [⟨192,15500973296677115979104256000000⟩,⟨192,15215195995962662115606528000000⟩,⟨76,5943733288373783839113216000000⟩,⟨116,8985685406874424412995584000000⟩,⟨120,9185765399011071555010560000000⟩,⟨10,760441516392621983662080000000⟩,⟨62,4697434479130060849938432000000⟩,⟨21,1584310470098530317631488000000⟩,⟨30,2257370234420713649602560000000⟩,⟨141,10516183389300056557879296000000⟩,⟨147,10799581870407558819741696000000⟩,⟨45,3272504922697287841873920000000⟩,⟨37,2678966174146594153955328000000⟩,⟨10,722223143657100674334720000000⟩,⟨10,721447923114798010859520000000⟩,⟨135,9663672251471899958968320000000⟩,⟨50,3543283920834020317593600000000⟩,⟨93,6538959802790862182940672000000⟩,⟨49,3418288468051056434085888000000⟩,⟨115,7949410454409256587755520000000⟩,⟨77,5265344436552228483366912000000⟩,⟨118,7979780272882922217013248000000⟩,⟨74,4949197317364108990611456000000⟩,⟨29,1927972381248806487588864000000⟩,⟨20,1325837544341893836963840000000⟩,⟨31,2048920075343032892522496000000⟩,⟨112,7340470288598844127051776000000⟩,⟨32,2079416144019302098403328000000⟩,⟨82,5292270060902235136327680000000⟩,⟨72,4603893046122068749320192000000⟩,⟨6,381843737774517496578048000000⟩,⟨35,2221859596293663786270720000000⟩,⟨10,633072781292294374686720000000⟩,⟨10,632297560749991711211520000000⟩,⟨52,3275450760758037963079680000000⟩,⟨10,627491193387715197665280000000⟩,⟨41,2564608962119857963794432000000⟩,⟨34,2116864833502108620423168000000⟩,⟨7,434712671301641570353152000000⟩,⟨41,2538546047487642417758208000000⟩,⟨62,3814024157943637660139520000000⟩,⟨41,2505808483986200939200512000000⟩,⟨20,1217616756636442015825920000000⟩,⟨21,1275160270033651150356480000000⟩,⟨10,606017584365931419402240000000⟩,⟨62,3740006100564579351527424000000⟩,⟨61,3650601022878730748166144000000⟩,⟨59,3503466378865520371040256000000⟩,⟨3,177421403143057863868416000000⟩,⟨10,590900783791029481635840000000⟩,⟨41,2414588282773446528073728000000⟩,⟨62,3626575830814853631836160000000⟩,⟨10,582140791663009384366080000000⟩,⟨31,1799709927608995665149952000000⟩,⟨35,2022976766165915471708160000000⟩,⟨6,345842495789981804789760000000⟩,⟨51,2928393383632476127100928000000⟩,⟨93,5288102696758399532531712000000⟩,⟨42,2366197909064996698718208000000⟩,⟨19,1065930460581997428867072000000⟩,⟨62,3458833609871403309072384000000⟩,⟨41,2270924411873916932849664000000⟩,⟨20,1103039160484108354191360000000⟩,⟨41,2251536146110927319334912000000⟩,⟨9,492495395609046955327488000000⟩,⟨2,109358146986801585979392000000⟩,⟨82,4456985430981961295069184000000⟩,⟨61,3281751088851123466665984000000⟩,⟨47,2508887216997060088430592000000⟩,⟨46,2438924670512162285027328000000⟩,⟨10,528030397810283473797120000000⟩,⟨123,6431364728808840368750592000000⟩,⟨13,672884785971206445072384000000⟩,⟨141,7214046215102208192282624000000⟩,⟨41,2068777903263074405056512000000⟩,⟨10,502603164022756111810560000000⟩,⟨175,8670066545112988306636800000000⟩,⟨17,829583436560596539015168000000⟩,⟨127,6126590094976300949176320000000⟩,⟨31,1476481722495900129165312000000⟩,⟨34,1610800863486929903812608000000⟩,⟨191,8882335219090468468948992000000⟩,⟨1,45760161154208649707520000000⟩,⟨164,7399779089916668183838720000000⟩,⟨28,1242538989613555071320064000000⟩,⟨192,8356540778815769391661056000000⟩,⟨149,6288082930890874229096448000000⟩,⟨43,1782680547210441299066880000000⟩,⟨142,5785166356277444326195200000000⟩,⟨50,1999819821109417338470400000000⟩,⟨192,7499208876672407801167872000000⟩,⟨192,7213431575957953937670144000000⟩,⟨79,2885043050906911185567744000000⟩,⟨113,4042611224336588888604672000000⟩,⟨154,5350021776387948414763008000000⟩,⟨38,1291855198141097795911680000000⟩,⟨3,101511807640781056376832000000⟩,⟨189,6254587866173811290800128000000⟩,⟨192,6070322373100138483679232000000⟩,⟨192,5784545072385684620181504000000⟩,⟨115,3327855669417698014003200000000⟩,⟨77,2170912102253532742680576000000⟩,⟨192,5212990470956776893186048000000⟩,⟨192,4927213170242323029688320000000⟩,⟨114,2790318852842948735533056000000⟩,⟨78,1851117016684920430657536000000⟩,⟨192,4355658568813415302692864000000⟩,⟨192,4069881268098961439195136000000⟩,⟨192,3784103967384507575697408000000⟩,⟨192,3498326666670053712199680000000⟩,⟨191,3196557673625813476442112000000⟩,⟨1,31978958967072381468672000000⟩,⟨155,4682593400497434693992448000000⟩,⟨37,1039783608523709379772416000000⟩,⟨182,4703757852428760234590208000000⟩,⟨10,239427349102019944120320000000⟩,⟨192,4238159186176399179251712000000⟩,⟨192,3603589063151633194549248000000⟩,⟨192,3035764932650114343763968000000⟩,⟨105,1442795359134452466843648000000⟩,⟨87,1088181535731022279213056000000⟩,⟨192,2085515049991346520588288000000⟩,⟨9,87774217035943347486720000000⟩,⟨183,1607895281185418439032832000000⟩,⟨192,1357730339749152663011328000000⟩,⟨192,1067987674768351269224448000000⟩,⟨192,822731603472589724319744000000⟩,⟨192,618252226055500147458048000000⟩,⟨192,450839642710714657800192000000⟩,⟨192,316783953631865374507008000000⟩,⟨192,212375259012584416739328000000⟩,⟨192,133903659046503903657984000000⟩,⟨192,77659253927255954423808000000⟩,⟨192,39932143848472688197632000000⟩,⟨192,17012429003786224140288000000⟩,⟨192,5190209586828681412608000000⟩,⟨192,755585791232179175424000000⟩,⟨94,9006876318184243200000000⟩]
theorem ready17 : shape17.sound parts17 = true := by decide +kernel
theorem certified0_17 : Licensed shape17 3 fees0 := license ready17 (by decide +kernel)
theorem certified1_17 : Licensed shape17 3 fees1 := license ready17 (by decide +kernel)
theorem certified2_17 : Licensed shape17 3 fees2 := license ready17 (by decide +kernel)
theorem certified3_17 : Licensed shape17 3 fees3 := license ready17 (by decide +kernel)
theorem certified4_17 : Licensed shape17 3 fees4 := license ready17 (by decide +kernel)
def shape18 : Shape := ⟨0,0,0,31⟩
def parts18 : List Block := [⟨192,15475527982006704033906032640000⟩,⟨192,15139123733968736248355880960000⟩,⟨7,545591274405803411326894080000⟩,⟨185,14257128211524965051478835200000⟩,⟨15,1142295044607250113547468800000⟩,⟨9,684391467443926334381752320000⟩,⟨70,5297812603073393491397836800000⟩,⟨26,1956370281375379833826836480000⟩,⟨72,5385445841392850904101683200000⟩,⟨172,12673741206477628743674757120000⟩,⟨20,1456169783377204148030668800000⟩,⟨50,3624454747232440610291712000000⟩,⟨9,649979021172464297725132800000⟩,⟨8,577138592581182950804029440000⟩,⟨125,8941934380830777247334400000000⟩,⟨32,2266211821743563982986280960000⟩,⟨79,5554699464184998947696148480000⟩,⟨81,5636191207850334389922693120000⟩,⟨58,3999006146170967179823677440000⟩,⟨134,9121692099569962355231293440000⟩,⟨32,2154077072397574721136230400000⟩,⟨87,5809158634820040923645214720000⟩,⟨18,1193271245909059417366855680000⟩,⟨26,1718394207690100864871301120000⟩,⟨29,1909392836886185822485217280000⟩,⟨93,6071456063527043102244864000000⟩,⟨70,4517851907549166423500390400000⟩,⟨29,1858581778588784438209413120000⟩,⟨32,2041942323051585459286179840000⟩,⟨35,2222674709326589857038336000000⟩,⟨8,506470339087095968075612160000⟩,⟨9,569081026954349486014464000000⟩,⟨44,2771533519113726435805102080000⟩,⟨8,502017071046662800775577600000⟩,⟨35,2189457710008604756685619200000⟩,⟨21,1308308803038411414723624960000⟩,⟨14,869970109122794510112522240000⟩,⟨35,2167100114313807092986675200000⟩,⟨52,3199049605975765511503872000000⟩,⟨35,2139312816807415710960844800000⟩,⟨18,1095865133073847065398476800000⟩,⟨26,1577696489150349689805864960000⟩,⟨12,726086985145078812086108160000⟩,⟨40,2410799379249886011614822400000⟩,⟨53,3171819261346985152252477440000⟩,⟨52,3087060865417987173171855360000⟩,⟨9,531794032664984892596551680000⟩,⟨34,2002328902445223026023464960000⟩,⟨4,234874564426024351645040640000⟩,⟨49,2865363888500555545891307520000⟩,⟨9,523909558101595022622720000000⟩,⟨26,1509364376267637483365990400000⟩,⟨35,2022095136521833674139238400000⟩,⟨43,2468984764469609664137134080000⟩,⟨30,1712555033651891431597670400000⟩,⟨49,2779510721032532517287362560000⟩,⟨52,2925721154444916685744373760000⟩,⟨52,2901045669237270611196641280000⟩,⟨35,1938733244002659528061747200000⟩,⟨4,220857720757775693913784320000⟩,⟨14,771852203445053905993728000000⟩,⟨35,1921805350119455582689689600000⟩,⟨8,437700199839750991081635840000⟩,⟨70,3804963999109332346699776000000⟩,⟨52,2797598442789831298669608960000⟩,⟨13,695544066133763125519319040000⟩,⟨66,3507433413442295440378429440000⟩,⟨9,475206501683988846638530560000⟩,⟨104,5437653403100076121380618240000⟩,⟨13,672766695172859056706027520000⟩,⟨118,6036120170544658349709066240000⟩,⟨35,1765940968704294727188480000000⟩,⟨39,1954594626112298602655907840000⟩,⟨118,5829371726437990648173035520000⟩,⟨74,3590879790885293245830266880000⟩,⟨48,2302499715574888507008614400000⟩,⟨26,1238408567545216164774543360000⟩,⟨118,5542938986165211436669992960000⟩,⟨74,3411252479188804587769036800000⟩,⟨118,5336190542058543735133962240000⟩,⟨22,980829636552393206075228160000⟩,⟨170,7430209136656987331277619200000⟩,⟨143,6045891867570185781525872640000⟩,⟨49,2028742657601226970276823040000⟩,⟨108,4394148022345359610879672320000⟩,⟨84,3344082254788085355372871680000⟩,⟨192,7401826029095477180702392320000⟩,⟨160,5911212890328338925512294400000⟩,⟨32,1154208890729170469639946240000⟩,⟨192,6729017533019541609602088960000⟩,⟨3,102471675793949392085975040000⟩,⟨35,1189434394002726398951424000000⟩,⟨154,5100707215184898033014538240000⟩,⟨192,6056209036943606038501785600000⟩,⟨192,5719804788905638252951633920000⟩,⟨46,1320416640675313622828974080000⟩,⟨146,4062983900192356844572508160000⟩,⟨192,5046996292829702681851330560000⟩,⟨151,3732932506304348616366489600000⟩,⟨41,977659538487386279934689280000⟩,⟨192,4374187796753767110751027200000⟩,⟨192,4037783548715799325200875520000⟩,⟨192,3701379300677831539650723840000⟩,⟨192,3364975052639863754100572160000⟩,⟨192,3028570804601895968550420480000⟩,⟨192,2692166556563928183000268800000⟩,⟨10,131000203398556712455372800000⟩,⟨182,2224762105127403684994744320000⟩,⟨185,1951644424347278692378214400000⟩,⟨7,67713636140713919521751040000⟩,⟨192,1682953812450024826349813760000⟩,⟨192,1346549564412057040799662080000⟩,⟨192,1010145316374089255249510400000⟩,⟨192,673741068336121469699358720000⟩,⟨192,337336820298153684149207040000⟩,⟨97,42517111507395799355228160000⟩]
theorem ready18 : shape18.sound parts18 = true := by decide +kernel
theorem certified0_18 : Licensed shape18 3 fees0 := license ready18 (by decide +kernel)
theorem certified1_18 : Licensed shape18 3 fees1 := license ready18 (by decide +kernel)
theorem certified2_18 : Licensed shape18 3 fees2 := license ready18 (by decide +kernel)
theorem certified3_18 : Licensed shape18 3 fees3 := license ready18 (by decide +kernel)
theorem certified4_18 : Licensed shape18 3 fees4 := license ready18 (by decide +kernel)
def shape19 : Shape := ⟨0,0,35001,0⟩
def parts19 : List Block := [⟨3,238962427358725413495845683200⟩,⟨2,154737831679299663631928524800⟩,⟨1,75997779871694648206373683200⟩,⟨3,222508795743263210180758732800⟩,⟨1,72341417290480825247465472000⟩,⟨1,71427326645177369507738419200⟩,⟨1,70513235999873913768011366400⟩,⟨2,138284200063837460316841574400⟩,⟨1,67770964063963546548830208000⟩,⟨1,66856873418660090809103155200⟩,⟨2,130971474901409814399025152000⟩,⟨1,64114601482749723589921996800⟩,⟨1,63200510837446267850194944000⟩,⟨1,62286420192142812110467891200⟩,⟨1,61372329546839356370740838400⟩,⟨1,60458238901535900631013785600⟩,⟨1,59544148256232444891286732800⟩,⟨1,58630057610928989151559680000⟩,⟨1,57715966965625533411832627200⟩,⟨1,56801876320322077672105574400⟩,⟨1,55887785675018621932378521600⟩,⟨1,54973695029715166192651468800⟩,⟨1,54059604384411710452924416000⟩,⟨1,53145513739108254713197363200⟩,⟨1,52231423093804798973470310400⟩,⟨1,51317332448501343233743257600⟩,⟨1,50403241803197887494016204800⟩,⟨1,49489151157894431754289152000⟩,⟨1,48575060512590976014562099200⟩,⟨1,47660969867287520274835046400⟩,⟨2,92579667798664673330488934400⟩,⟨1,44918697931377153055653888000⟩,⟨3,129271549922310724728599347200⟩,⟨2,81610580055023204453764300800⟩,⟨4,152252072366404940030803968000⟩,⟨2,70641492311381735577039667200⟩,⟨1,33949610187735684178929254400⟩,⟨5,156036691259126584798740480000⟩,⟨5,133184425126540191305564160000⟩,⟨12,226405374482743973681194598400⟩,⟨4,46217557511204074222465843200⟩,⟨11,51685804918276105584299212800⟩]
theorem ready19 : shape19.sound parts19 = true := by decide +kernel
theorem certified0_19 : Licensed shape19 3 fees0 := license ready19 (by decide +kernel)
theorem certified1_19 : Licensed shape19 3 fees1 := license ready19 (by decide +kernel)
theorem certified2_19 : Licensed shape19 3 fees2 := license ready19 (by decide +kernel)
theorem certified3_19 : Licensed shape19 3 fees3 := license ready19 (by decide +kernel)
theorem certified4_19 : Licensed shape19 3 fees4 := license ready19 (by decide +kernel)
def shape20 : Shape := ⟨5,1,0,1⟩
def parts20 : List Block := [⟨192,15443941564804287110593904640000⟩,⟨139,10933453385679270253724467200000⟩,⟨53,4114786427900022712637030400000⟩,⟨121,9283289332588321478092554240000⟩,⟨8,608366832329160009683435520000⟩,⟨62,4692245774019372087204741120000⟩,⟨1,75351663258408990938234880000⟩,⟨21,1580043302110085181485875200000⟩,⟨171,12696878190291734434338570240000⟩,⟨47,3437375568907703805939548160000⟩,⟨63,4572391564387444363556290560000⟩,⟨7,505569635066510599374766080000⟩,⟨8,577186179397967507509739520000⟩,⟨67,4808659233233090732029378560000⟩,⟨77,5470866764455077454404648960000⟩,⟨72,5062262026194843127063511040000⟩,⟨43,2998845709155916240312074240000⟩,⟨87,6011870467315350235258552320000⟩,⟨105,7157366948407840084556513280000⟩,⟨51,3437923194886058427558297600000⟩,⟨82,5475230616103890999216537600000⟩,⟨18,1193270936033389487004057600000⟩,⟨24,1586225556900482559179489280000⟩,⟨17,1120259726747096479208570880000⟩,⟨101,6599251896511787022172815360000⟩,⟨68,4388969267222098405832294400000⟩,⟨23,1474710417885403926257172480000⟩,⟨37,2362021734436663028530544640000⟩,⟨34,2159289967875573833308569600000⟩,⟨9,569781355083536081729617920000⟩,⟨9,569036093655815023121694720000⟩,⟨42,2645601458999612830091182080000⟩,⟨9,564797153094203421974200320000⟩,⟨35,2189365622618824797318512640000⟩,⟨17,1059348054818474331226767360000⟩,⟨17,1056706650618100907285053440000⟩,⟨36,2229013803778785840717987840000⟩,⟨52,3198858668150042611607961600000⟩,⟨36,2200232220905348672603258880000⟩,⟨17,1034925528782610843897692160000⟩,⟨27,1638356532184295004453765120000⟩,⟨7,423685710200504057691340800000⟩,⟨45,2713207150007476497792368640000⟩,⟨54,3231935496434822700947374080000⟩,⟨54,3205979608263125486439628800000⟩,⟨9,531813991386278530388459520000⟩,⟨30,1767547999741197104309698560000⟩,⟨6,352556174328991334828605440000⟩,⟨55,3217001569409184590946631680000⟩,⟨8,465714081579861864075755520000⟩,⟨28,1625586108877146419470172160000⟩,⟨36,2079975650850559840363315200000⟩,⟨46,2641329972626407833129615360000⟩,⟨13,743133053696974987869388800000⟩,⟨70,3976394096025875538518999040000⟩,⟨55,3094742338331767251110461440000⟩,⟨56,3124432192833193946162135040000⟩,⟨11,610587496228446419177963520000⟩,⟨27,1494365820428014506163077120000⟩,⟨19,1047884314760039252546519040000⟩,⟨37,2031867143258458695292846080000⟩,⟨10,547171129025707672073502720000⟩,⟨76,4131055268083201896401633280000⟩,⟨23,1240659153662991900326461440000⟩,⟨35,1879508710696602530545827840000⟩,⟨86,4575080626161400892898017280000⟩,⟨10,528024007164676441097502720000⟩,⟨61,3203163567023013245487513600000⟩,⟨55,2862019039239959438567669760000⟩,⟨137,7022399646984464399691939840000⟩,⟨11,557290269190484596728299520000⟩,⟨40,2018343337774267558430638080000⟩,⟨141,7013235000157286259726581760000⟩,⟨41,2009880734166951290441072640000⟩,⟨143,6907437004511997557523578880000⟩,⟨8,381749522471149485104824320000⟩,⟨23,1094785469484856368098181120000⟩,⟨169,7920169901279437903649832960000⟩,⟨61,2805568934816820021402009600000⟩,⟨131,5930904858647626074229309440000⟩,⟨41,1830053413282460347669708800000⟩,⟨151,6633510108512042507533516800000⟩,⟨192,8196165683342542786721218560000⟩,⟨53,2216120684550184160628572160000⟩,⟨139,5718100856190589151587860480000⟩,⟨67,2708057681151129544082227200000⟩,⟨125,4969614810514401495411425280000⟩,⟨192,7426460068837281762131312640000⟩,⟨192,7180525940020620459481497600000⟩,⟨85,3101700546735755572504166400000⟩,⟨107,3838111361288515724165775360000⟩,⟨192,6704259910701087624596029440000⟩,⟨27,924189322616324224269189120000⟩,⟨52,1767129757518995589786992640000⟩,⟨113,3782492940812732165876613120000⟩,⟨192,6248410446706276085126922240000⟩,⟨192,6027997530961000848398745600000⟩,⟨192,5812515751741596363742248960000⟩,⟨192,5601907722121561910925066240000⟩,⟨26,742664963989075328744325120000⟩,⟨166,4653451226229450626744156160000⟩,⟨192,5195084039194246148747427840000⟩,⟨192,4998754287254609327790489600000⟩,⟨192,4807070087649631515479900160000⟩,⟨101,2453334930993958690872360960000⟩,⟨91,2166639797679499229579182080000⟩,⟨192,4437411633664362937114951680000⟩,⟨192,4259324361004750145653309440000⟩,⟨192,4085656604121152312023449600000⟩,⟨192,3916352191484231387955855360000⟩,⟨192,3751355086608778510954659840000⟩,⟨192,3590609388053714004297646080000⟩,⟨192,3434059329422087377036247040000⟩,⟨192,3281649279361077323995545600000⟩,⟨192,3133323741561991725774274560000⟩,⟨192,2989027354760267648744816640000⟩,⟨192,2848704892735471345053204480000⟩,⟨192,2712301264311298252619120640000⟩,⟨192,2579761513355572995135897600000⟩,⟨13,169976311720049913460162560000⟩,⟨179,2281054507060199468610355200000⟩,⟨192,2326054494541410408663613440000⟩,⟨192,2204777989639268255929466880000⟩,⟨192,2087146888118164290656010240000⟩,⟨192,1973106909066569065404825600000⟩,⟨93,915782125253849420904529920000⟩,⟨99,946821781363232897606615040000⟩,⟨192,1755583869946432974083850240000⟩,⟨192,1651992923275479142005473280000⟩,⟨192,1551777325869208117932195840000⟩,⟨192,1454883472036736383293849600000⟩,⟨192,1361257891131309605293916160000⟩,⟨192,1270847247550302636909527040000⟩,⟨192,1183598340735219516891463680000⟩,⟨192,1099458105171693469764157440000⟩,⟨192,1018373610389486905825689600000⟩,⟨192,940292060962491421147791360000⟩,⟨192,865160796508727797575843840000⟩,⟨192,792927291690346002728878080000⟩,⟨192,723539156213625189999575040000⟩,⟨192,656944134828973698554265600000⟩,⟨192,593090107330929053332930560000⟩,⟨192,531925088558157965049200640000⟩,⟨192,473397228393456330190356480000⟩,⟨192,417454811763749231017328640000⟩,⟨192,367570167245310136815452160000⟩,⟨192,609843329137645695003525120000⟩,⟨192,489513257868897232339599360000⟩,⟨192,386207249163718935262003200000⟩,⟨192,298611688705832565882224640000⟩,⟨192,225416713404770602246471680000⟩,⟨192,165316211395876238335672320000⟩,⟨192,117007822040303384065474560000⟩,⟨192,79192935925016665286246400000⟩,⟨192,50576694862791423783075840000⟩,⟨192,29867991892213717275770880000⟩,⟨192,15779471277680319418859520000⟩,⟨192,7027528509398719801589760000⟩,⟨192,2332310303387123947929600000⟩,⟨192,417714601474453316567040000⟩,⟨132,11884562223561721774080000⟩]
theorem ready20 : shape20.sound parts20 = true := by decide +kernel
theorem certified0_20 : Licensed shape20 3 fees0 := license ready20 (by decide +kernel)
theorem certified1_20 : Licensed shape20 3 fees1 := license ready20 (by decide +kernel)
theorem certified2_20 : Licensed shape20 3 fees2 := license ready20 (by decide +kernel)
theorem certified3_20 : Licensed shape20 3 fees3 := license ready20 (by decide +kernel)
theorem certified4_20 : Licensed shape20 3 fees4 := license ready20 (by decide +kernel)
def shape21 : Shape := ⟨4,1,326,0⟩
def parts21 : List Block := [⟨192,15314244568233919158355388006400⟩,⟨9,701870375101888722121850880000⟩,⟨105,8084303549598653964621014630400⟩,⟨5,380212668855450427124809728000⟩,⟨37,2800214569261303968465027072000⟩,⟨14,1053430367253372491445986918400⟩,⟨22,1648637130569534187337403596800⟩,⟨110,8120297866077459502063445606400⟩,⟨38,2758011453498373550600984985600⟩,⟨5,361109037946825676116367769600⟩,⟨5,360689322469551108387884236800⟩,⟨34,2441718895666893853335434035200⟩,⟨53,3768197382100851661238737305600⟩,⟨44,3093366113697618818691327590400⟩,⟨78,5406485337638810666605530316800⟩,⟨17,1165325973397097785386939187200⟩,⟨78,5287654516989143266571766988800⟩,⟨51,3405204806686163829129845145600⟩,⟨10,662890600042762172086576742400⟩,⟨15,991397148565535971770315571200⟩,⟨38,2495825813234251737474387148800⟩,⟨34,2214089072424834936542724096000⟩,⟨41,2646186989220169788757023129600⟩,⟨36,2302199669659151131971040051200⟩,⟨22,1397156088954104036656821043200⟩,⟨5,316506021172609797885159014400⟩,⟨5,316130251810467737235161088000⟩,⟨26,1637755000339880872961468006400⟩,⟨6,376490473414299658642902220800⟩,⟨17,1063769813873914863102905548800⟩,⟨3,187274237141550103306960896000⟩,⟨22,1369193446611217445410661990400⟩,⟨21,1300181456102010307082492313600⟩,⟨32,1968560651850286627767346790400⟩,⟨21,1283587541979016508235133747200⟩,⟨11,669742006134239748927966412800⟩,⟨16,970977786956939502635109580800⟩,⟨33,1990722328543671783917145292800⟩,⟨32,1915127998264158361832757657600⟩,⟨1,59604446273978587152384000000⟩,⟨32,1899708469178290384120263475200⟩,⟨6,354537202700829483856782950400⟩,⟨21,1236771866676751522697104588800⟩,⟨34,1988878607282331302163893452800⟩,⟨5,291075976788520472952097996800⟩,⟨17,986981654286218258520735744000⟩,⟨22,1271122908818497527460803379200⟩,⟨28,1607802790509113380212886732800⟩,⟨27,1539827611016243113023543705600⟩,⟨24,1360077849777378375069165158400⟩,⟨34,1912890827518186280833253376000⟩,⟨34,1896693090760470441423509913600⟩,⟨23,1273920288710401209249261158400⟩,⟨11,606666291847800851731238092800⟩,⟨23,1263076263028573460066716876800⟩,⟨6,328295834841840968503001088000⟩,⟨37,2013540179168058159794946048000⟩,⟨9,486941434190976808925960601600⟩,⟨36,1936692986686927361633746944000⟩,⟨52,2766357574700610383657828352000⟩,⟨6,316843327059323692972179456000⟩,⟨72,3764443116310022232327861043200⟩,⟨17,878728796489116424693219328000⟩,⟨73,3729931068525832052349507993600⟩,⟨24,1210983721325482182716384870400⟩,⟨95,4720009884958515211773699686400⟩,⟨16,783496449990888854289304780800⟩,⟨88,4250880369587206821801767731200⟩,⟨19,904934812849711976525384908800⟩,⟨69,3248282107351759757411863756800⟩,⟨72,3326477439535508324002155724800⟩,⟨105,4737353017570144939295834112000⟩,⟨15,665867807056905072208301260800⟩,⟨192,8286925119583237271261282304000⟩,⟨35,1464091210117051373483930419200⟩,⟨126,5154344393265389402617046630400⟩,⟨31,1240528612091665995438568243200⟩,⟨192,7445508499075736896845801062400⟩,⟨142,5248958704273395550614690201600⟩,⟨50,1797295251163369663328550912000⟩,⟨150,5236061349794433938289524736000⟩,⟨31,1053392537649869028076761907200⟩,⟨11,371445719969593829487240806400⟩,⟨192,6289147515671904221856792576000⟩,⟨192,5930702778683627577491639500800⟩,⟨161,4706337911381452982763572428800⟩,⟨31,878935621348521471791569305600⟩,⟨192,5252570951899919951102843289600⟩,⟨192,4932309248090506671448758681600⟩,⟨102,2494210370072395925902550630400⟩,⟨90,2129995300934448800262822297600⟩,⟨192,4327980508162111732083641548800⟩,⟨192,4043357084877552812292990566400⟩,⟨192,3770061764282480596141316505600⟩,⟨192,3507823947314275219234986393600⟩,⟨192,3256376072718384323438837760000⟩,⟨192,3015453617048323056876178636800⟩,⟨192,2784795094665674073928787558400⟩,⟨148,1995502876719189481228153651200⟩,⟨44,568639181020898054008759910400⟩,⟨192,2353239096249281107699276185600⟩,⟨192,2151833837979039964473065472000⟩,⟨192,1959676948523216784973941964800⟩,⟨3,29143970428266747795131596800⟩,⟨189,1747378160855465007080905113600⟩,⟨192,1602126127470572566111951257600⟩,⟨192,1436248716101794416872757657600⟩,⟨192,1278652714003520011607998464000⟩,⟨192,1129103975809939561025686732800⟩,⟨192,987371393963310782092306022400⟩,⟨192,853226898713958898032810393600⟩,⟨192,726445458120276638330624409600⟩,⟨192,606805078048724238727643136000⟩,⟨192,494086802173829441224232140800⟩,⟨192,388074711978187494079227494400⟩,⟨192,288555926752461151809935769600⟩,⟨192,195320603595380675192134041600⟩,⟨192,108161937413743831260069888000⟩,⟨162,27802832601819339174680985600⟩]
theorem ready21 : shape21.sound parts21 = true := by decide +kernel
theorem certified0_21 : Licensed shape21 3 fees0 := license ready21 (by decide +kernel)
theorem certified1_21 : Licensed shape21 3 fees1 := license ready21 (by decide +kernel)
theorem certified2_21 : Licensed shape21 3 fees2 := license ready21 (by decide +kernel)
theorem certified3_21 : Licensed shape21 3 fees3 := license ready21 (by decide +kernel)
theorem certified4_21 : Licensed shape21 3 fees4 := license ready21 (by decide +kernel)
end Iris71.Certificate.Corridor

namespace Iris71.Certificate.Corridor

theorem from_prices {M f : ℕ} {L : Layers (value M)} {r : Bin} {l : List Bin}
    {fees : List (ℕ × ℕ)} {s : ℕ}
    (h₀ : (1024,f) ∈ fees)
    (h : (r::l).all (fun i => decide (i.k = 0 ∨ (i.k,i.fee) ∈ fees)) = true)
    (ht : Ticketed L (Iris71.Geo.Prices f (r::l)) s) : Ticketed L (available fees) s := by
  obtain ⟨k,b,h₁,h₂⟩ := ht
  refine ⟨k,b,?_,h₂⟩
  rcases h₁ with ⟨rfl,rfl⟩|⟨a,ha,hk,rfl,rfl⟩
  · exact h₀
  exact (of_decide_eq_true (List.all_eq_true.mp h a ha)).resolve_left hk.ne'

theorem approved0 {L : Layers (value 11912438)} {s : ℕ}
    (h : Ticketed L (Iris71.Geo.Prices 6199157 (b0_0::lane0)) s) :
    Ticketed L (available fees0) s :=
  from_prices (by decide +kernel) (by decide +kernel) h

theorem approved1 {L : Layers (value 12176043)} {s : ℕ}
    (h : Ticketed L (Iris71.Geo.Prices 6292167 (b1_0::lane1)) s) :
    Ticketed L (available fees1) s :=
  from_prices (by decide +kernel) (by decide +kernel) h

theorem approved2 {L : Layers (value 12559854)} {s : ℕ}
    (h : Ticketed L (Iris71.Geo.Prices 6413170 (b2_0::lane2)) s) :
    Ticketed L (available fees2) s :=
  from_prices (by decide +kernel) (by decide +kernel) h

theorem approved3 {L : Layers (value 12087628)} {s : ℕ}
    (h : Ticketed L (Iris71.Geo.Prices 6199157 (b3_0::lane3)) s) :
    Ticketed L (available fees3) s :=
  from_prices (by decide +kernel) (by decide +kernel) h

theorem approved4 {L : Layers (value 13895017)} {s : ℕ}
    (h : Ticketed L (Iris71.Geo.Prices 6199157 (b4_0::lane4)) s) :
    Ticketed L (available fees4) s :=
  from_prices (by decide +kernel) (by decide +kernel) h

end Iris71.Certificate.Corridor

noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Geo.DivisorBox
open scoped Classical

def tuned : Fin 2 → ℕ := ![3119999,276799]
variable {N : Net Ω (Fin 5)} {G C s w M h j n D b₀ u v α β : ℕ} {t : ℚ}
variable {rows : Layers (value M)} {H F : R} {V : System}
variable {fees : List (ℕ × ℕ)} {p : Shape}
local notation "unitC" => Atlas71.Physical.factor

/-- Information needed from the raw layer inequality. The clock and the
    two tag directions are fixed across the entire pressure search. -/
structure Meter (N : Net Ω (Fin 5)) (h b₀ : ℕ) {M : ℕ}
    (rows : Layers (value M)) : Prop where
  pos : 0 < h
  step : 0 < b₀
  scale : rows.scale = (3*h*88024:ℕ)
  box : ∀ i, N.V i ≤ boxSpace slots Ω 88021 28892 tuned
  ceiling : ∀ i < rows.n, b₀*(i+1) ≤ N.T
  rank : ∀ i < rows.n, rows.R i ≤ allowed (finrank Ω (N.V (b₀*(i+1))))

theorem tuned_price (hh : Heavy H u v α β) (hn : H ≠ 0)
    (hs : V ≤ boxSpace slots Ω 88021 28892 tuned)
    (hd : ∀ f ∈ V, H^n ∣ f) (hv : V ≠ ⊥) :
    Shape.fits ⟨u,v,α,β⟩ n = true ∧ finrank Ω V ≤ Shape.room ⟨u,v,α,β⟩ n := by
  obtain ⟨f,hf,hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  obtain ⟨hx,hy,hz⟩ := (box_mem slots).mp (factorBox (hd _ hf) hf0 (hs hf))
  obtain ⟨hd₁,hd₂,hd₃⟩ := hh.lower hn n
  refine ⟨by simp only [Shape.fits, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq]; exact ⟨⟨⟨hd₁.trans hx,hd₂.trans hy⟩,(hd₃ 0).trans (hz 0)⟩,(hd₃ 1).trans (hz 1)⟩,?_⟩
  let A₀ := fun i => tuned i - n * (![α,β] i)
  let W := boxSpace slots Ω (88021-n*u) (28892-n*v) A₀
  have hw : Module.Finite Ω W := (box_good slots Ω _ _ A₀).2
  have le : V ≤ W.map (LinearMap.mulLeft Ω (H^n)) := by
    intro p hp
    obtain ⟨q,rfl⟩ := hd p hp
    have hq := (shrink slots (pow_ne_zero _ hn) hx hy hz).mp (hs hp)
    exact ⟨q,box_incl slots (Nat.sub_le_sub_left hd₁ _) (Nat.sub_le_sub_left hd₂ _)
      (fun i => Nat.sub_le_sub_left (hd₃ i) _) hq,rfl⟩
  refine (Submodule.finrank_mono le).trans ((Submodule.finrank_map_le _ _).trans ?_)
  have ht := fold_rank slots Ω (88021-n*u) (28892-n*v) A₀
  rw [Fin.prod_univ_two] at ht
  exact ht

theorem Meter.forces (m : Meter N h b₀ rows)
    (hf : Force N (value (s+215100)*unitC (3*h*b₀)) D H)
    (hd : D ≤ b₀*(w*h)) (hh : Heavy H p.u p.v p.a p.b) :
    Forces rows s h w p := by
  intro i hi hr j hj
  have hd₁ : (j:ℚ)*D ≤ j*(b₀*(w*h:ℕ):ℕ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (Nat.cast_nonneg _)
  have hd₂ : value (s+215100)*unitC (3*h*b₀)+(j:ℚ)*D < (↑(b₀*(i+1):ℕ):ℚ) := by
    refine (add_le_add le_rfl hd₁).trans_lt ?_
    rw [m.scale] at hj
    have hh' := mul_lt_mul_of_pos_left hj (show 0 < (b₀:ℚ) by exact_mod_cast m.step)
    unfold Atlas71.Physical.factor
    push_cast at hh' ⊢
    linarith only [hh']
  have hrank := m.rank i hi
  have hn : N.V (b₀*(i+1)) ≠ ⊥ := by
    intro he
    rw [he,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at hrank
    exact hr.not_ge hrank
  obtain ⟨he,hb⟩ := tuned_price hh hf.1 (m.box _) (hf.2 _ (m.ceiling i hi) j hd₂) hn
  exact ⟨he,hrank.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hb) (by norm_num)) (Nat.cast_nonneg _))⟩

theorem Meter.exclude (m : Meter N h b₀ rows) (ht : Ticketed rows (available fees) s)
    (hd : D ≤ b₀*(w*h)) (hf : Force N (value (s+215100)*unitC (3*h*b₀)) D H)
    (hp : Licensed p w fees) : ¬ Heavy H p.u p.v p.a p.b :=
  fun hh => hp.excludes m.pos m.scale ht (m.forces hf hd hh)

end Iris71.Certificate.Corridor
end

noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Geo.DivisorBox
open scoped Classical

variable {N : Net Ω (Fin 5)} {G C s w M h j n D b₀ : ℕ} {t : ℚ}
variable {rows : Layers (value M)} {H F : R}
variable {fees : List (ℕ × ℕ)} {p : Shape}
local notation "unitC" => Atlas71.Physical.factor

structure Rates (w : ℕ) (fees : List (ℕ × ℕ)) : Prop where
  cut0 : Licensed shape0 w fees
  cut1 : Licensed shape1 w fees
  cut2 : Licensed shape2 w fees
  cut3 : Licensed shape3 w fees
  cut4 : Licensed shape4 w fees
  cut5 : Licensed shape5 w fees
  cut6 : Licensed shape6 w fees
  cut7 : Licensed shape7 w fees
  cut8 : Licensed shape8 w fees
  cut9 : Licensed shape9 w fees
  cut10 : Licensed shape10 w fees
  cut11 : Licensed shape11 w fees
  cut12 : Licensed shape12 w fees
  cut13 : Licensed shape13 w fees
  cut14 : Licensed shape14 3 fees
  cut15 : Licensed shape15 3 fees
  cut16 : Licensed shape16 3 fees
  cut17 : Licensed shape17 3 fees
  cut18 : Licensed shape18 3 fees
  cut19 : Licensed shape19 3 fees
  cut20 : Licensed shape20 3 fees
  cut21 : Licensed shape21 3 fees

/-- After the window is fixed, all early divisors satisfy the same
    estimates even when the gate differs from the motion cutoff. -/
structure Bounded (N : Net Ω (Fin 5)) (t : ℚ) (G C : ℕ) : Prop where
  weights : Weigh N G C
  rich : ∃ i ≤ N.T, t < (i:ℚ) ∧ ∃ f ∈ N.V i, f ≠ 0 ∧ SmallFactor f
  stationary : ∀ {F}, Force N t G F → staticFee slots F < 93/10
  moving : ∀ {F}, Force N t C F → Slim F

theorem Meter.bounded (m : Meter N h b₀ rows) (ht : Ticketed rows (available fees) s)
    (hd : G ≤ b₀*(w*h)) (rate : Rates w fees) (hq : Weigh N G (3*h*b₀)) :
    Bounded N (value (s+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  refine ⟨hq,?_,?_,?_⟩
  · by_contra he
    apply rate.cut0.excludes m.pos m.scale ht
    intro i hi hr j hj
    rw [m.scale] at hj
    have ht' : value (s+215100)*unitC (3*h*b₀) < (↑(b₀*(i+1):ℕ):ℚ) := by
      have hj' := (le_add_of_nonneg_right (show 0 ≤ (j:ℚ)*(w*h:ℕ) by positivity)).trans_lt hj
      have hh' := mul_lt_mul_of_pos_left hj' (show 0 < (b₀:ℚ) by exact_mod_cast m.step)
      unfold Atlas71.Physical.factor
      push_cast at hh' ⊢
      linarith only [hh']
    have hn : N.V (b₀*(i+1)) ≠ ⊥ := by
      intro h₁
      have he' := m.rank i hi
      rw [h₁,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at he'
      exact hr.not_ge he'
    obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exfalso
    apply he
    refine ⟨_,m.ceiling i hi,ht',f,hf,hne,?_⟩
    obtain ⟨a,b,c⟩ := (box_mem slots).mp (m.box _ hf)
    apply (box_mem slots).mpr
    refine ⟨a,b,fun k => (c k).trans ?_⟩
    fin_cases k <;> decide
  · intro F hf
    have cut0 := m.exclude ht hd hf rate.cut0
    have cut1 := m.exclude ht hd hf rate.cut1
    have cut2 := m.exclude ht hd hf rate.cut2
    have cut3 := m.exclude ht hd hf rate.cut3
    have cut4 := m.exclude ht hd hf rate.cut4
    have cut5 := m.exclude ht hd hf rate.cut5
    have cut6 := m.exclude ht hd hf rate.cut6
    have cut7 := m.exclude ht hd hf rate.cut7
    have cut8 := m.exclude ht hd hf rate.cut8
    have cut9 := m.exclude ht hd hf rate.cut9
    have cut10 := m.exclude ht hd hf rate.cut10
    have cut11 := m.exclude ht hd hf rate.cut11
    have cut12 := m.exclude ht hd hf rate.cut12
    have cut13 := m.exclude ht hd hf rate.cut13
    simp only [shape0,shape1,shape2,shape3,shape4,shape5,shape6,shape7,shape8,shape9,shape10,shape11,shape12,shape13] at cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13
    rw [staticFee,jetArea,div_lt_iff₀ (by norm_num)]
    suffices 10 * jetCoef (wt (jetF slots) F) (wt (idxF slots) F) < 93*88024^2 by
      rw [div_mul_eq_mul_div,lt_div_iff₀ (by norm_num),mul_comm]
      exact_mod_cast this
    unfold jetCoef
    unfold Heavy at *
    norm_num
    omega
  intro F hf
  have he : 3*h*b₀ ≤ b₀*(3*h) := by rw [Nat.mul_comm b₀]
  have cut14 := m.exclude ht he hf rate.cut14
  have cut15 := m.exclude ht he hf rate.cut15
  have cut16 := m.exclude ht he hf rate.cut16
  have cut17 := m.exclude ht he hf rate.cut17
  have cut18 := m.exclude ht he hf rate.cut18
  have cut19 := m.exclude ht he hf rate.cut19
  have cut20 := m.exclude ht he hf rate.cut20
  have cut21 := m.exclude ht he hf rate.cut21
  simp only [shape14,shape15,shape16,shape17,shape18,shape19,shape20,shape21] at cut14 cut15 cut16 cut17 cut18 cut19 cut20 cut21

  unfold Heavy at *
  constructor <;> omega

variable {P : Ideal R} {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
theorem early_small (he : Early N t P) (th : Bounded N t G C)
    (h : P = Ideal.span {F}) : SmallFactor F := by
  obtain ⟨i,hi,hb,f,hf,hn,hs⟩ := th.rich
  have hm := N.vanish (I:=P) hi (Nat.cast_lt.mp (he.2.2.trans_lt hb)) hf
  rw [h,Ideal.mem_span_singleton] at hm
  exact factorBox hm hn hs
theorem stationary_sum (hs : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P) (th : Bounded N t G C) :
    staticFee slots (∏ P ∈ A₀, φ P) < 93/10 := by
  apply th.stationary
  apply hs.force
  intro P hP
  have hp := hs.prime P hP
  have hx := hs.span P hP
  have hl := he P hP
  obtain ⟨i,hi⟩ := factor_deriv (early_small hl th hx) hp
  exact force_one th.weights.valid hl.1 hp hx hl.2.2 ⟨i,hi,th.weights.high i⟩
theorem travelling_sum (hs : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P) (th : Bounded N t G C)
    (hm : ∀ P ∈ A₀, ¬ Fixed (φ P)) : Slim (∏ P ∈ A₀, φ P) := by
  apply th.moving
  apply hs.force
  intro P hP
  have hx := hs.span P hP
  have hl := he P hP
  obtain ⟨i,hi,hw⟩ := moving_deriv th.weights (early_small hl th hx) (hm _ hP)
  exact force_one th.weights.valid hl.1 (hs.prime P hP) hx hl.2.2 ⟨i,hi,hw.le⟩
theorem charges0 : Rates 48 fees0 := ⟨
  certified0_0,certified0_1,certified0_2,certified0_3,certified0_4,
  certified0_5,certified0_6,certified0_7,certified0_8,certified0_9,
  certified0_10,certified0_11,certified0_12,certified0_13,certified0_14,
  certified0_15,certified0_16,certified0_17,certified0_18,certified0_19,
  certified0_20,certified0_21⟩
theorem bounds0 {L : Layers (value 11912438)}
    (m : Meter N h b₀ L) (hd : G ≤ b₀*(48*h)) (q : Weigh N G (3*h*b₀))
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L) :
    ∃ i j, Located N (3*h*b₀) L (Prices 6199157 (b0_0::lane0)) (b0_0::lane0) i j ∧
      Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  obtain ⟨i,j,a⟩ := locate first0 route0 hL hR
  exact ⟨i,j,a,m.bounded (approved0 a.good) hd charges0 q⟩

theorem charges1 : Rates 52 fees1 := ⟨
  certified1_0,certified1_1,certified1_2,certified1_3,certified1_4,
  certified1_5,certified1_6,certified1_7,certified1_8,certified1_9,
  certified1_10,certified1_11,certified1_12,certified1_13,certified1_14,
  certified1_15,certified1_16,certified1_17,certified1_18,certified1_19,
  certified1_20,certified1_21⟩
theorem bounds1 {L : Layers (value 12176043)}
    (m : Meter N h b₀ L) (hd : G ≤ b₀*(52*h)) (q : Weigh N G (3*h*b₀))
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L) :
    ∃ i j, Located N (3*h*b₀) L (Prices 6292167 (b1_0::lane1)) (b1_0::lane1) i j ∧
      Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  obtain ⟨i,j,a⟩ := locate first1 route1 hL hR
  exact ⟨i,j,a,m.bounded (approved1 a.good) hd charges1 q⟩

theorem charges2 : Rates 53 fees2 := ⟨
  certified2_0,certified2_1,certified2_2,certified2_3,certified2_4,
  certified2_5,certified2_6,certified2_7,certified2_8,certified2_9,
  certified2_10,certified2_11,certified2_12,certified2_13,certified2_14,
  certified2_15,certified2_16,certified2_17,certified2_18,certified2_19,
  certified2_20,certified2_21⟩
theorem bounds2 {L : Layers (value 12559854)}
    (m : Meter N h b₀ L) (hd : G ≤ b₀*(53*h)) (q : Weigh N G (3*h*b₀))
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L) :
    ∃ i j, Located N (3*h*b₀) L (Prices 6413170 (b2_0::lane2)) (b2_0::lane2) i j ∧
      Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  obtain ⟨i,j,a⟩ := locate first2 route2 hL hR
  exact ⟨i,j,a,m.bounded (approved2 a.good) hd charges2 q⟩

theorem charges3 : Rates 49 fees3 := ⟨
  certified3_0,certified3_1,certified3_2,certified3_3,certified3_4,
  certified3_5,certified3_6,certified3_7,certified3_8,certified3_9,
  certified3_10,certified3_11,certified3_12,certified3_13,certified3_14,
  certified3_15,certified3_16,certified3_17,certified3_18,certified3_19,
  certified3_20,certified3_21⟩
theorem bounds3 {L : Layers (value 12087628)}
    (m : Meter N h b₀ L) (hd : G ≤ b₀*(49*h)) (q : Weigh N G (3*h*b₀))
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L) :
    ∃ i j, Located N (3*h*b₀) L (Prices 6199157 (b3_0::lane3)) (b3_0::lane3) i j ∧
      Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  obtain ⟨i,j,a⟩ := locate first3 route3 hL hR
  exact ⟨i,j,a,m.bounded (approved3 a.good) hd charges3 q⟩

theorem charges4 : Rates 34 fees4 := ⟨
  certified4_0,certified4_1,certified4_2,certified4_3,certified4_4,
  certified4_5,certified4_6,certified4_7,certified4_8,certified4_9,
  certified4_10,certified4_11,certified4_12,certified4_13,certified4_14,
  certified4_15,certified4_16,certified4_17,certified4_18,certified4_19,
  certified4_20,certified4_21⟩
theorem bounds4 {L : Layers (value 13895017)}
    (m : Meter N h b₀ L) (hd : G ≤ b₀*(34*h)) (q : Weigh N G (3*h*b₀))
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L) :
    ∃ i j, Located N (3*h*b₀) L (Prices 6199157 (b4_0::lane4)) (b4_0::lane4) i j ∧
      Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  obtain ⟨i,j,a⟩ := locate first4 route4 hL hR
  exact ⟨i,j,a,m.bounded (approved4 a.good) hd charges4 q⟩

end Iris71.Certificate.Corridor
end

namespace Iris71.Certificate
open Finset
namespace JointPlan
def clockRow (n S T₀ d mode s δ b v denom z a T u c D : ℕ) (P : ℕ → ℕ)
    (l r t q : ℕ) : Bool :=
  if t = 3 then
    let h := decode s mode a T z l q
    timedTest mode n S T₀ s δ b v denom z (a + h.extra) T (width q) h.p h.p₂ h.p₃ h.u h.v h.f l
  else moveTest d S a T u c D P l r t q

def clockCost (S z a T D : ℕ) (R P «X» : ℕ → ℕ) (l r t q : ℕ) : ℕ :=
  if t = 3 then min (diff «X» l r) ((r-l)*width q)
  else moveCost S z a T D R P «X» l r t q

def clockCheck (n S M T₀ d mode s δ b v denom z a T u c D plan : ℕ) (R P «X» : ℕ → ℕ) : Bool :=
  runCheck n M plan (clockRow n S T₀ d mode s δ b v denom z a T u c D P) (clockCost S z a T D R P «X»)

variable {ι : Type} {I : Finset ι} {weight t N : ι → ℚ}
variable {n S M T₀ mode s δ b v denom z a T u c D plan : ℕ} {R P «X» : ℕ → ℕ}
variable {F : Motion} {Q W : ℚ} {L : Layers (rat S M)}

theorem clockCheck.sound
    (H : F.Together mode L I weight t N (rat S T₀) (rat S s) (rat S δ) (rat S b) Q)
    (hX : PayTable L n S «X») (hR : Roots n S F.dim R P)
    (hS : S = 100000000) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 < b) (hr : 0 < denom)
    (hQ : rat denom v ≤ Q) (hRate : MotionRate F W (rat S a) (rat S T))
    (h : clockCheck n S M T₀ F.dim mode s δ b v denom z a T u c D plan R P «X» = true) :
    AtMass I weight t W (rat S z) := by
  intro J hJ hp hw
  by_contra! hz
  have h₁ := fun i hi => H.nonneg i (hJ hi)
  have h₂ := fun i hi => H.price i (hJ hi)
  have hv : Moving L F.dim (mean J weight t) (rat S a) (rat S T) :=
    fun i hi hiR => (H.source.layer J hJ hp i hi hiR).moving hRate h₁ hw h₂
  have hm := moving_increase hv hz.le
  apply (L.integrate_density (rat_nonneg _ _) hR.count).not_gt
  apply runCheck.sound hR.scale _ h
  intro l r k q hlr hbound ht
  unfold clockRow at ht
  unfold clockCost
  by_cases hk : k = 3
  · rw [ite_eq_left hk] at ht ⊢
    rw [rat_min_cap hR.scale]
    refine le_min (hX.segment hlr.le hbound) ?_
    calc
      _ ≤ segment l r (fun _ => rat S (width q)) := by
        apply segment_le hlr.le
        intro j hlj _
        apply L.density_le
        refine ⟨rat_nonneg _ _,?_⟩
        intro i hi hji
        have hli : strip n l < L.R i :=
          lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlj) (Nat.cast_nonneg n)) hji
        have hiR := (strip_nonneg n l).trans_lt hli
        obtain ⟨U,V,hP,hal,hfixed⟩ := H.layer J hJ hp i hi hiR
        have hc := hfixed.moving hRate h₁ hw h₂
        exact timedTest.sound hR.count hS hs hδ hδs hb hr ht hP hQ hli hal
          ((rat_le hR.scale).mpr (Nat.le_add_right ..)) hz.le hc
      _ = _ := by rw [segment_const,rat,rat,Nat.cast_mul,Nat.cast_sub hlr.le,mul_div_assoc]
  rw [ite_eq_right hk] at ht ⊢
  unfold moveTest at ht
  unfold moveCost
  by_cases ht₀ : k = 0
  · rw [ite_eq_left ht₀]
    exact hX.segment hlr.le hbound
  rw [ite_eq_right ht₀] at ht ⊢
  by_cases ht₁ : k = 1
  · rw [ite_eq_left ht₁] at ht ⊢
    exact (end_segment hR hm F.good hRate.scale (rat_nonneg _ _) hlr hbound
      (endOK.sound F.good hR.scale ht)).trans (endCost.sound hR.scale hlr.le)
  rw [ite_eq_right ht₁] at ht ⊢
  exact (affine_segment hR hm F.good hRate.scale (rat_nonneg _ _) hlr hbound
    (affineOK.sound F.good hR.scale ht)).trans (affineCost.sound hR.scale hlr.le)

end JointPlan

def MoveRows.clockCheck (J : MoveRows) (n S M T₀ TE d mode s δ b v denom : ℕ) (C : Rates)
    (R P «X» : ℕ → ℕ) : Bool :=
  J.toRows.check T₀ TE fun i =>
    C.check S (J.w i) (J.a i) (J.T i) &&
    JointPlan.clockCheck n S M T₀ d mode s δ b v denom (J.z (i+1)) (J.a i) (J.T i)
      (J.u i) (J.c i) (J.D i) (J.plan i) R P «X»

theorem MoveRows.clockReady {ι : Type} {I : Finset ι} {weight t N : ι → ℚ}
    {J : MoveRows} {n S M T₀ TE mode s δ b v denom : ℕ} {L : Layers (rat S M)}
    {F : Motion} {Q : ℚ} {C : Rates} {R P «X» : ℕ → ℕ}
    (H : F.Together mode L I weight t N (rat S T₀) (rat S s) (rat S δ) (rat S b) Q)
    (hX : PayTable L n S «X») (hR : Roots n S F.dim R P) (hC : C.Valid F)
    (hS : S = 100000000) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 < b) (hr : 0 < denom) (hQ : rat denom v ≤ Q)
    (h : J.clockCheck n S M T₀ TE F.dim mode s δ b v denom C R P «X» = true) :
    J.toRows.Ready S T₀ TE I weight t := by
  apply Rows.ready hR.scale h
  intro j _ hj
  rw [Bool.and_eq_true] at hj
  exact JointPlan.clockCheck.sound H hX hR hS hs hδ hδs hb hr hQ (Rates.check.sound hR.scale hC hj.1) hj.2

end Iris71.Certificate
noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical.Revised Koala73.Geometry Finset Module
open Koala6971.Order2 (Source2)
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L)
open Iris71.Geo
open scoped Classical
variable {g F : Decoders} {t : Finset K} {w : K} {r : I → K} {B V : Polynomial K} {a h : ℕ}
local notation "unitC" => Atlas71.Physical.factor

/-- A complete choice of layers, disjoint pressure window and divisor gate. -/
structure Selection (N : Net Ω (Fin 5)) (G C : ℕ) (E : ℚ) {M : ℕ}
    (L : Layers (value M)) (f : ℕ) (l : List Bin) (i j : Bin) : Prop where
  survey : WindowSurvey N G C E L
  located : Located N C L (Prices f l) l i j
  bounded : Bounded N (value (j.gap+215100)*unitC C) G C

end Iris71.Certificate.Corridor
end
