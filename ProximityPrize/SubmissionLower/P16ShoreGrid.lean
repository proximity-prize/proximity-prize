import ProximityPrize.SubmissionLower.P16WindowCodes
import ProximityPrize.SubmissionLower.P16TaxRank
import ProximityPrize.SubmissionLower.P16EarlyStep9
import ProximityPrize.SubmissionLower.P16Slateord9_5

set_option linter.all false
set_option Elab.async false

section UnitShoreGrid
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.Biv
def Step.tight_passes (d b u n i : ℕ) (x : Step) :=
  let a := x.total
  let w := x.width
  let m := x.depth
  let e := x.step
  let j := x.high
  let δ := x.toll
  decide (d≤178305 ∧ e*(j+178305-d)+j ≤ m*178305 ∧ Contact.Tight d b u n a w m) &&
    endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ

def tight_usable (d b u n L : ℕ) :=
  ∃ a w m e δ,Contact.Meter b u a w m e δ ∧ Contact.Gain d L b u a w m e δ ∧
    Contact.Tight d b u n a w m

variable {d b u n i L : ℕ}
theorem Step.tight_sound {x : Step} (h : x.tight_passes d b u n i=true) (hi : i≤L) (hl : L≤x.high) :
    tight_usable d b u n L := by
  simp only [tight_passes,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd,he,hb⟩,h₁⟩,h₂⟩,hm⟩ := h
  exact ⟨_,_,_,_,_,meter_sound hm,interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hl,hb⟩

def tight_schedule (d b u n : ℕ) : ℕ → List Step → Bool
  | i,[] => decide ((b+u)*178305 < i)
  | i,x::xs => x.tight_passes d b u n i && tight_schedule d b u n (x.high+1) xs

theorem tight_schedule_sound {xs : List Step} (h : tight_schedule d b u n i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178305) : tight_usable d b u n L := by
  induction xs generalizing i with
  | nil =>
    rw [tight_schedule,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    rw [tight_schedule,Bool.and_eq_true] at h
    by_cases hx : L≤x.high
    · exact x.tight_sound h.1 hi hx
    exact ih h.2 (by omega)

def tight_gridTest (d b u n : ℕ) (xs : List Step) :=
  decide (Tests.Below b u (275+b) (120+u) n) && tight_schedule d b u n (d*b) xs

theorem tight_grid_sound {xs : List Step} (h : tight_gridTest d b u n xs=true) :
    Contact.GridCertificate d b u n := by
  rw [tight_gridTest,Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,fun _ hi hl _ _ _ => Or.inr (Or.inr (tight_schedule_sound h.2 hi hl))⟩


end Pine71.Biv
end
end UnitShoreGrid

section UnitUpland
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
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

open Pine71.Bevel Pine71.Bevel.Flat

theorem ridge_cost (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (hd : Fits fam d) (hm : meter H.totalDegree (Raw.index H) a w j (topSlope H) m e δ=true)
    (hg : advantage H.totalDegree (Raw.index H) a w j (topSlope H) d
       (limitAt d (altitude d H) m e) (altitude d H) δ)
    (ht₀ : Tight d H.totalDegree (Raw.index H) n a w t)
    (hL : limitAt d (altitude d H) m e ≤ t*178305) : False := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  have ha := h.toAtom
  have ht : ∀ i,Pine71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
    fun i => ⟨(hμ i).divides,(hμ i).next⟩
  obtain ⟨F,hF,hn,he⟩ := Pine71.Bevel.Flat.separate ha ht IRSProfile.card_index hm hg
  change F ∈ physical k a w w d (limitAt d (altitude d H) m e) at hF
  obtain ⟨table⟩ := g.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply tight_section h table g.seed hb hn _ (hh.trans_le hL) ht₀
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh


def RidgeSupply (d b u n r L : ℕ) :=
  ∃ a w y m e δ t, meter b u a w y r m e δ=true ∧
    advantage b u a w y r d (limitAt d L m e) L δ ∧
    Tight d b u n a w t ∧ limitAt d L m e ≤ t*178305

structure RidgeGrid (d b u n : ℕ) : Prop where
  tall : Below b u (275+b) (120+u) n
  supply : ∀ L : ℕ,d*b ≤ L → L ≤ (b+u)*178305 →
     ∀ r : ℕ,b ≤ r → r ≤ b+u →
      RidgeSupply d b u n r L ∨ Biv.tight_usable d b u n L

theorem ridge_reject (g : Source ρ fam R E) (h : Rich fam jets R H n)
    (hh : RidgeGrid d H.totalDegree (Raw.index H) n)
    (hd : d ≤ 132102) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178305 ≤ altitude d H
  · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
  have hs := Pine71.Bevel.slope_range H
  rcases hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
    (Pine71.Bevel.topSlope H) hs.1 hs.2 with ⟨a,w,y,m,e,δ,t,hm,hg,ht,hl⟩ | ⟨a,w,m,e,δ,hm,hg,hc⟩
  · exact ridge_cost h g hf hm hg ht hl
  exact tight_cost h g.seed g.table hf hm hg hc

end Pine71.Contact
end

section
noncomputable section
namespace Pine71.Biv
open Pine71.Bevel Pine71.Bevel.Flat Finset
open scoped Classical
variable {a b d e i j l m n p q u w y L δ r x : ℕ}

def ridgeInterval (b u d r n i l a w y m e δ : ℕ) :=
  decide ((d≤178305 ∧ e*(l+178305-d)+l≤m*178305) ∧ d*a≤Contact.limitAt d l m e ∧ (let t := (Contact.limitAt d i m e + 178323)/178305
    Contact.Tight d b u n a w t ∧ Contact.limitAt d i m e ≤ t*178305)) &&
  meter b u a w y r m e δ &&
  entryFee d i b u a w y r m e δ && entryFee d l b u a w y r m e δ

theorem ridgeInterval_sound (h : ridgeInterval b u d r n i l a w y m e δ=true)
    (hi : i≤j) (hl : j≤l) : Contact.RidgeSupply d b u n r j := by
  simp only [ridgeInterval,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed d l m e at h₃
  obtain ⟨htight,hi'⟩ := hb
  refine ⟨_,_,_,_,_,_,_,hm,?_,htight,le_trans ?_ hi'⟩
  case refine_2 =>
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hi _) _)) _
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hj := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q d) ha hj h₃
  have he := hx.sub hg ha.limit hj.limit h₃.limit
  have ht {k : ℕ} (hk : k≤l) : d*a≤Contact.limitAt d k m e :=
    hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _)
  have hr := (OnLine.fixed p q (262144*δ)).below.add
    (he.volume_hi (a-b) (w-u) (a+w-y-r) d)
  exact hr.strict (hx.volume_eq (w:=w) (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
    (volume_sound h₁) (volume_sound h₂)


def ridgeList (d b u n r : ℕ) : ℕ → ℕ → List SlopeStep → Bool
  | i,hi,[] => decide (hi < i)
  | i,hi,t::ts => ridgeInterval b u d r n i t.edge t.a t.w t.y t.m t.e t.fee &&
      ridgeList d b u n r (t.edge+1) hi ts

theorem ridgeList_sound {ts : List SlopeStep} (h : ridgeList d b u n r i l ts = true)
    (hi : i ≤ j) (hl : j ≤ l) : Contact.RidgeSupply d b u n r j := by
  induction ts generalizing i with
  | nil =>
    rw [ridgeList,decide_eq_true_eq] at h
    omega
  | cons t ts ih =>
    rw [ridgeList,Bool.and_eq_true] at h
    by_cases hj : j ≤ t.edge
    · exact ridgeInterval_sound h.1 hi hj
    exact ih h.2 (by omega)

theorem split_ridge {ts : List Step} (tall : Tests.Below b u (275+b) (120+u) n)
    (low : ∀ r j, b ≤ r → r ≤ b+u → d*b ≤ j → j ≤ l → Contact.RidgeSupply d b u n r j)
    (hi : tight_schedule d b u n (l+1) ts = true) : Contact.RidgeGrid d b u n := by
  refine ⟨tall,?_⟩
  intro j hj hj' r hr hr'
  by_cases h : j ≤ l
  · exact Or.inl (low r j hr hr' hj h)
  exact Or.inr (tight_schedule_sound hi (by omega) hj')

end Pine71.Biv
end
end
end UnitUpland

section UnitUplandStep
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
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


def stepTest (b u floor n A U : ℕ) (W : Trial) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u floor W.z ∧
    n+275+W.price (if U=0 then 120-u else U)<target) &&
  limits W (fun e v => decide ((A=0 ∨ Below e v (275+e) (120+v) (W.price v)) ∧
    graphI e v (W.price v) true))


def graphCeiling (e v : ℕ) :=
  let s := graphSpeed e v
  let t := v-2
  let n := 6*s*t^2 - 3*t^3
  let m := if v=5 then 4*s*t^2+(2*t-1)*(4*s*t) - (2*t-1)*(3*t^2) else 0
  (568400000000000*180*max n m + Tests.fee e v e v + 719) / 720

def extraStep (b u floor n : ℕ) (W V : Trial) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u floor W.z ∧ n+275+W.price (120-u)<target) &&
  limits V (fun e v => decide (graphI e v (V.price v) true)) &&
  limits W (fun e v => decide (graphI e v (W.price v) true ∨
    (graphI e v (graphCeiling e v) true ∧ V.r ≤ b+e ∧ V.t ≤ u+v ∧
     Ahead b u floor V.z ∧ Ahead e v (W.price v) V.z ∧
     n+graphCeiling e v+275+V.price (120-u-v)<target)))

theorem extra_sound {floor : ℕ} {W V : Trial}
    (src : Source ρ fam R E) (h : Rich fam jets R H floor)
    (hw : Trimmed W 0 0) (hv : Trimmed V 0 0)
    (ht : extraStep H.totalDegree (Raw.index H) floor n W V = true) :
    Rich fam jets R H n := by
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  simp only [extraStep,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨h₁,h₂,h₃,h₄⟩,hl⟩,hm⟩ := ht
  obtain ⟨q⟩ := src.table
  obtain ⟨G,hG⟩ := src.seed.retry (W:=W) q.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 275) _) h₄)
  obtain ⟨hg,hk⟩ := hG.focus q src.seed hw.checked (h.reserve q.toSetup h₁ h₂ h₃.sound)
  rcases of_decide_eq_true (limits_sound hm (hg.possible src.seed hk)) with he|⟨he,hb,hu,h₀,h₁,h₅⟩
  · exact hg.reject q src.seed (graph_sound he)
  have hc := hg.graph q src.seed (graph_sound he) (fun _ => rfl)
  obtain ⟨Q,hQ⟩ := src.seed.retry_two (V:=V) q.toSetup hG h hn hc h₅
  have hd := hG.reserve (V:=V) q.toSetup h hg hb hu h₀.sound h₁.sound
  obtain ⟨hq,hk'⟩ := hQ.focus q src.seed hv.checked hd
  exact hq.reject q src.seed (graph_sound (of_decide_eq_true (limits_sound hl (hq.possible src.seed hk'))))

inductive Rise (b u : ℕ) : ℕ → Prop where
  | start : Rise b u (openingPrice b u)
  | step {n floor A U : ℕ} {W : Trial} (base : Rise b u floor)
      (hs : Support b u floor A U) (hw : Trimmed W A U)
      (ht : stepTest b u floor n A U W = true) : Rise b u n

  | extra {n floor : ℕ} {W V : Trial} (base : Rise b u floor)
      (hw : Trimmed W 0 0) (hv : Trimmed V 0 0)
      (ht : extraStep b u floor n W V = true) : Rise b u n

theorem Rise.sound (src : Source ρ fam R E) (fit : Fits fam 132102)
    (h : Rich fam jets R H (openingPrice H.totalDegree (Raw.index H)))
    (d : Rise H.totalDegree (Raw.index H) n) : Rich fam jets R H n := by
  induction d with
  | start => exact h
  | extra _ hw hv ht ih => exact extra_sound src ih hw hv ht
  | @step n floor A U W base hs hw ht ih =>
    simp only [stepTest,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨h₁,h₂,h₃,h₄⟩,ht⟩ := ht
    have chk {e v : ℕ} (p : possible W e v) :=
      of_decide_eq_true (limits_sound ht p)
    refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
    obtain ⟨G,_,hg,hk⟩ := getSecond src fit ih hn hs hw h₁ h₂ h₃ h₄ (fun _ _ hp => (chk hp).1)
    obtain ⟨q⟩ := src.table
    exact hg.reject q src.seed (graph_sound (chk (hg.possible src.seed hk)).2)

def RidgeCase (b u : ℕ) :=
  ∃ n, Rise b u n ∧ (GridCertificate 132102 b u n ∨ RidgeGrid 132102 b u n)

theorem RidgeCase.reject (src : Source ρ fam R E) (fit : Fits fam 132102)
    (h : Rich fam jets R H (openingPrice H.totalDegree (Raw.index H)))
    (d : RidgeCase H.totalDegree (Raw.index H)) : False := by
  obtain ⟨_,r,hg⟩ := d
  rcases hg with hm|hm
  · exact grid_reject src (r.sound src fit h) hm le_rfl fit
  exact ridge_reject src (r.sound src fit h) hm le_rfl fit

end Pine71.Contact
end
end UnitUplandStep

section UnitGrid00
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.Biv
theorem box7_26 : Contact.GridCertificate 132102 26 7 65000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨4270,2562,4419,60,3741316,27290038496168⟩,
    ⟨4270,2562,4448,57,4047513,28717682113793⟩,
    ⟨2974,1784,3119,38,4353710,7065564433574⟩,
    ⟨2974,1784,3129,36,4659906,7400040471162⟩,
    ⟨2974,2201,3221,37,4966103,12347668172424⟩,
    ⟨2974,2201,3223,35,5272299,12887446759543⟩,
    ⟨2974,2201,3252,34,5578496,13460791186016⟩,
    ⟨2974,2201,3277,33,5884692,14026904614973⟩]) (by decide +kernel)
theorem box3_16 : Contact.GridCertificate 132102 16 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,7645,12083,286,2432479,994347963174941⟩,
    ⟨11000,7645,12205,262,2751038,1089381811227045⟩,
    ⟨11000,8250,12881,250,3388156,1530295744352033⟩]) (by decide +kernel)
theorem box6_27 : Contact.GridCertificate 132102 27 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2736,1724,2946,40,4146603,5268996653570⟩,
    ⟨2500,1737,2735,34,4725966,4991085748860⟩,
    ⟨2329,1747,2646,29,5884692,5215317906516⟩]) (by decide +kernel)
theorem box4_22 : Contact.GridCertificate 132102 22 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨4347,3021,4788,84,3339086,32779392030353⟩,
    ⟨4347,3021,4810,76,3771532,35743795575617⟩,
    ⟨4041,3031,4699,67,4636424,37307193637440⟩]) (by decide +kernel)
theorem box5_23 : Contact.GridCertificate 132102 23 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2599,1637,2808,45,3527338,3645769357416⟩,
    ⟨2371,1648,2597,38,4015916,3434011643927⟩,
    ⟨2208,1656,2530,33,4993072,3596132334093⟩]) (by decide +kernel)
theorem box3_22 : Contact.GridCertificate 132102 22 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,8250,12967,233,3682370,1686589944848732⟩,
    ⟨11000,8800,13090,199,4458100,2261628838040032⟩]) (by decide +kernel)
theorem box3_30 : Contact.GridCertificate 132102 30 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨9575,7181,11232,151,4924146,1237339202179380⟩,
    ⟨8983,7186,10727,125,5884692,1289024092172549⟩]) (by decide +kernel)
theorem box6_33 : Contact.GridCertificate 132102 33 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2025,1407,2307,26,5657298,2502846936975⟩,
    ⟨1884,1413,2141,20,6954636,2547241625676⟩]) (by decide +kernel)
theorem box4_30 : Contact.GridCertificate 132102 30 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3143,2184,3623,47,5013308,12412201385053⟩,
    ⟨2919,2189,3417,38,6063016,12738172162037⟩]) (by decide +kernel)
theorem box4_23 : Contact.GridCertificate 132102 23 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨4148,2883,4800,79,3926754,31171383617977⟩,
    ⟨3856,2892,4465,61,4814748,31840826912267⟩]) (by decide +kernel)
theorem box5_28 : Contact.GridCertificate 132102 28 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1927,1339,2189,29,4792026,1733913633802⟩,
    ⟨1793,1345,2058,23,5884692,1783408079910⟩]) (by decide +kernel)
theorem box4_33 : Contact.GridCertificate 132102 33 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2643,1982,3073,37,5478974,8016680268269⟩,
    ⟨2643,1982,3065,31,6597988,9153357368013⟩]) (by decide +kernel)
theorem box5_39 : Contact.GridCertificate 132102 39 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1364,948,1533,15,6499468,545606261588⟩,
    ⟨1267,950,1439,12,7846256,557131431077⟩]) (by decide +kernel)
theorem box3_43 : Contact.GridCertificate 132102 43 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨6196,4957,7744,70,8202904,401561133811934⟩]) (by decide +kernel)
theorem box3_33 : Contact.GridCertificate 132102 33 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3254,2538,4065,47,6419664,22851553108936⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitGrid00

section UnitGrid01
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.Biv
theorem box6_23 : Contact.GridCertificate 132102 23 6 65000000000000000 :=
  grid_sound (xs:=[
    ⟨9780,5620,9953,154,3105404,579802906897105⟩,
    ⟨10425,5838,10669,164,3172049,718378650507188⟩,
    ⟨9381,5910,9688,147,3305339,623913884393804⟩,
    ⟨9381,5910,9919,148,3571919,658613490884567⟩,
    ⟨8582,5964,9378,132,4105078,631097169456313⟩,
    ⟨8582,5964,9500,122,4638237,689764185130602⟩,
    ⟨8006,6004,9027,108,5171396,671616601449210⟩]) (by decide +kernel)
theorem box3_17 : Contact.GridCertificate 132102 17 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,7645,12306,285,2576150,1047700633014079⟩,
    ⟨11000,7645,12421,261,2906260,1145016388535760⟩,
    ⟨11000,8250,12886,238,3566480,1598354386340416⟩]) (by decide +kernel)
theorem box6_28 : Contact.GridCertificate 132102 28 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2634,1659,2828,37,4290274,4622480267458⟩,
    ⟨2406,1672,2640,32,4881188,4392506107969⟩,
    ⟨2241,1681,2542,27,6063016,4574234734453⟩]) (by decide +kernel)
theorem box7_33 : Contact.GridCertificate 132102 33 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1686,1062,1802,20,5053210,898379123852⟩,
    ⟨1540,1070,1671,17,5746460,848839445308⟩,
    ⟨1436,1077,1638,15,7132960,894337487965⟩]) (by decide +kernel)
theorem box5_24 : Contact.GridCertificate 132102 24 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2484,1565,2673,41,3671009,3121884416859⟩,
    ⟨2266,1575,2481,35,4171138,2946612673448⟩,
    ⟨2111,1583,2402,30,5171396,3075032582193⟩]) (by decide +kernel)
theorem box3_23 : Contact.GridCertificate 132102 23 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,8250,12925,222,3837592,1742644593540515⟩,
    ⟨11000,8800,13077,191,4636424,2340550043074314⟩]) (by decide +kernel)
theorem box3_31 : Contact.GridCertificate 132102 31 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨9255,6941,10961,145,5079368,1115608430088428⟩,
    ⟨8681,6945,10354,117,6063016,1154279917676227⟩]) (by decide +kernel)
theorem box6_34 : Contact.GridCertificate 132102 34 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1961,1363,2212,24,5812520,2227936159629⟩,
    ⟨1825,1369,2078,19,7132960,2291529259811⟩]) (by decide +kernel)
theorem box7_36 : Contact.GridCertificate 132102 36 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1406,977,1583,16,6212126,635014704293⟩,
    ⟨1310,982,1456,12,7667932,643031383058⟩]) (by decide +kernel)
theorem box4_24 : Contact.GridCertificate 132102 24 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3967,2757,4569,72,4081976,26771069407400⟩,
    ⟨3687,2765,4290,57,4993072,27488562069785⟩]) (by decide +kernel)
theorem box5_29 : Contact.GridCertificate 132102 29 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1858,1291,2106,27,4947248,1531803103556⟩,
    ⟨1728,1296,1963,21,6063016,1566633788593⟩]) (by decide +kernel)
theorem box4_34 : Contact.GridCertificate 132102 34 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2563,1922,2983,35,5634196,7262269143136⟩,
    ⟨2563,1922,3001,30,6776312,8316744043903⟩]) (by decide +kernel)
theorem box5_40 : Contact.GridCertificate 132102 40 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1328,923,1526,15,6654690,508717431610⟩,
    ⟨1235,926,1380,11,8024580,507958311210⟩]) (by decide +kernel)
theorem box3_34 : Contact.GridCertificate 132102 34 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨7891,6313,9896,111,6597988,870572606357581⟩]) (by decide +kernel)
theorem box3_37 : Contact.GridCertificate 132102 37 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨7231,5785,9101,95,7132960,660387731961532⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitGrid01

section UnitGrid02
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.Biv
theorem box8_28 : Contact.GridCertificate 132102 28 8 65000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨5785,3124,5829,71,3869379,78363430082635⟩,
    ⟨5914,3430,6011,72,4039398,102537322510058⟩,
    ⟨3541,2231,3667,43,4379436,16490374433043⟩,
    ⟨5797,4029,6075,68,4719474,155176764823686⟩,
    ⟨5797,4029,6085,64,5059512,162807150396355⟩,
    ⟨5417,4063,5939,61,5739588,160680431385990⟩,
    ⟨5417,4063,6023,57,6419664,174793663299852⟩]) (by decide +kernel)
theorem box3_18 : Contact.GridCertificate 132102 18 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,7645,12283,269,2719821,1092298202728619⟩,
    ⟨11000,7645,12419,248,3061482,1194151797361421⟩,
    ⟨11000,8250,12888,227,3744804,1666221700035403⟩]) (by decide +kernel)
theorem box6_29 : Contact.GridCertificate 132102 29 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2538,1599,2737,35,4433945,4089639756001⟩,
    ⟨2318,1611,2546,30,5036410,3877126909576⟩,
    ⟨2159,1619,2476,26,6241340,4052295201722⟩]) (by decide +kernel)
theorem box4_20 : Contact.GridCertificate 132102 20 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨5278,3325,5738,107,3051744,53180110333504⟩,
    ⟨4807,3341,5335,92,3461088,50048254468886⟩,
    ⟨4471,3353,5198,80,4279776,52349432083479⟩]) (by decide +kernel)
theorem box5_25 : Contact.GridCertificate 132102 25 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2380,1499,2564,38,3814680,2704018179872⟩,
    ⟨2171,1509,2367,32,4326360,2548468148782⟩,
    ⟨2021,1516,2306,28,5349720,2659221451206⟩]) (by decide +kernel)
theorem box3_24 : Contact.GridCertificate 132102 24 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,8250,12911,213,3992814,1800921151216574⟩,
    ⟨11000,8800,13075,184,4814748,2419928166815949⟩]) (by decide +kernel)
theorem box3_32 : Contact.GridCertificate 132102 32 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨8956,6717,10598,136,5234590,1003809271341525⟩,
    ⟨8401,6721,10017,110,6241340,1038896882419358⟩]) (by decide +kernel)
theorem box6_36 : Contact.GridCertificate 132102 36 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1848,1284,2104,22,6122964,1839395420564⟩,
    ⟨1720,1290,1954,17,7489608,1875701512563⟩]) (by decide +kernel)
theorem box7_35 : Contact.GridCertificate 132102 35 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1448,1006,1636,17,6056904,703887453244⟩,
    ⟨1349,1012,1517,13,7489608,716507805404⟩]) (by decide +kernel)
theorem box4_26 : Contact.GridCertificate 132102 26 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3648,2535,4209,62,4392420,20297811430626⟩,
    ⟨3390,2542,3943,49,5349720,20796846193623⟩]) (by decide +kernel)
theorem box5_31 : Contact.GridCertificate 132102 31 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1733,1204,1973,24,5257692,1218805569554⟩,
    ⟨1611,1208,1849,19,6419664,1245491071548⟩]) (by decide +kernel)
theorem box4_36 : Contact.GridCertificate 132102 36 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2415,1811,2798,31,5944640,5964505615264⟩,
    ⟨2415,1811,2788,26,7132960,6800273394739⟩]) (by decide +kernel)
theorem box5_35 : Contact.GridCertificate 132102 35 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1527,1061,1737,19,5878580,799498305728⟩,
    ⟨1419,1064,1623,15,7132960,814283485523⟩]) (by decide +kernel)
theorem box3_45 : Contact.GridCertificate 132102 45 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨5914,4731,7386,64,8559552,346124777304202⟩]) (by decide +kernel)
theorem box3_39 : Contact.GridCertificate 132102 39 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨6850,5480,8583,85,7489608,553623451358733⟩]) (by decide +kernel)
theorem box4_39 : Contact.GridCertificate 132102 39 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2086,1669,2540,24,7667932,4789624700864⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitGrid02

section UnitGrid03
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.Biv
theorem box3_15 : Contact.GridCertificate 132102 15 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,6930,11611,295,2058552,703564449672390⟩,
    ⟨11000,6930,11763,297,2135304,723421509571865⟩,
    ⟨11000,7645,11874,287,2288808,946275565650130⟩,
    ⟨11000,7645,12201,277,2595816,1039721121606894⟩,
    ⟨11000,8250,12341,257,2902824,1344377224582474⟩,
    ⟨11000,8250,12635,249,3209832,1459251086362512⟩]) (by decide +kernel)
theorem box8_29 : Contact.GridCertificate 132102 29 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1722,964,1765,21,4177293,690348341314⟩,
    ⟨1553,978,1597,18,4523107,613118799039⟩,
    ⟨1553,978,1628,17,5214734,668928649238⟩,
    ⟨1329,997,1475,14,6597988,619372548874⟩]) (by decide +kernel)
theorem box7_28 : Contact.GridCertificate 132102 28 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨2003,1262,2130,27,4334855,1612495921273⟩,
    ⟨1833,1274,1982,23,4970350,1533549513042⟩,
    ⟨1710,1282,1938,20,6241340,1616676297113⟩]) (by decide +kernel)
theorem box7_32 : Contact.GridCertificate 132102 32 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1742,1097,1855,21,4909539,1001657400453⟩,
    ⟨1592,1106,1726,18,5591238,949647077619⟩,
    ⟨1483,1112,1652,15,6954636,982401774758⟩]) (by decide +kernel)
theorem box8_31 : Contact.GridCertificate 132102 31 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1448,912,1520,17,4810449,484210170429⟩,
    ⟨1448,912,1517,15,5525178,525130899243⟩,
    ⟨1325,921,1459,13,6954636,536251016145⟩]) (by decide +kernel)
theorem box3_25 : Contact.GridCertificate 132102 25 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,8250,12880,204,4148036,1857781272546144⟩,
    ⟨10859,8687,12899,175,4993072,2372985994188123⟩]) (by decide +kernel)
theorem box3_28 : Contact.GridCertificate 132102 28 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨10286,7714,12128,175,4613702,1562137061782357⟩,
    ⟨9649,7719,11467,141,5528044,1619677685322749⟩]) (by decide +kernel)
theorem box6_35 : Contact.GridCertificate 132102 35 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1904,1323,2159,23,5967742,2027286680037⟩,
    ⟨1771,1328,2016,18,7311284,2069811268497⟩]) (by decide +kernel)
theorem box7_34 : Contact.GridCertificate 132102 34 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1492,1037,1645,17,5901682,761946255895⟩,
    ⟨1391,1043,1577,14,7311284,797973729379⟩]) (by decide +kernel)
theorem box4_25 : Contact.GridCertificate 132102 25 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3800,2641,4362,66,4237198,23158573356690⟩,
    ⟨3532,2649,4116,53,5171396,23855042057247⟩]) (by decide +kernel)
theorem box5_30 : Contact.GridCertificate 132102 30 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1793,1246,2022,25,5102470,1355119607931⟩,
    ⟨1667,1250,1905,20,6241340,1391943335358⟩]) (by decide +kernel)
theorem box4_35 : Contact.GridCertificate 132102 35 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2487,1865,2891,33,5789418,6577967239183⟩,
    ⟨2487,1865,2895,28,6954636,7513577963549⟩]) (by decide +kernel)
theorem box5_34 : Contact.GridCertificate 132102 34 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1573,1093,1787,20,5723358,881506619332⟩,
    ⟨1463,1097,1680,16,6954636,903448852848⟩]) (by decide +kernel)
theorem box3_44 : Contact.GridCertificate 132102 44 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨6053,4842,7567,67,8381228,372904733883303⟩]) (by decide +kernel)
theorem box3_38 : Contact.GridCertificate 132102 38 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨7036,5629,8844,90,7311284,604579918677523⟩]) (by decide +kernel)
theorem box4_38 : Contact.GridCertificate 132102 38 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2144,1715,2649,26,7489608,5306718687749⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitGrid03

section UnitGrid04
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.Biv
theorem box9_30 : Contact.GridCertificate 132102 30 9 65000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨4343,2345,4364,49,4150539,27126950115598⟩,
    ⟨4841,2711,4898,54,4337479,46421612679872⟩,
    ⟨4373,2755,4521,49,4711359,41841527273775⟩,
    ⟨4373,2755,4649,47,5459118,46118907089736⟩,
    ⟨4015,2790,4367,41,6206877,44390071462800⟩,
    ⟨3753,2815,4148,36,6954636,43535672891962⟩]) (by decide +kernel)
theorem box8_30 : Contact.GridCertificate 132102 30 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1663,931,1714,20,4315189,614536362175⟩,
    ⟨1499,944,1545,17,4666778,543440699698⟩,
    ⟨1499,944,1573,16,5369956,592635677111⟩,
    ⟨1373,954,1520,14,6776312,608361301481⟩]) (by decide +kernel)
theorem box7_29 : Contact.GridCertificate 132102 29 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1930,1216,2045,25,4478526,1416441921102⟩,
    ⟨1766,1227,1893,21,5125572,1344333959300⟩,
    ⟨1647,1235,1836,18,6419664,1408145141587⟩]) (by decide +kernel)
theorem box4_19 : Contact.GridCertificate 132102 19 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨5572,3510,6072,119,2908073,63875762983838⟩,
    ⟨5076,3528,5643,102,3305866,60103245291415⟩,
    ⟨4721,3541,5489,88,4101452,62902990213028⟩]) (by decide +kernel)
theorem box8_32 : Contact.GridCertificate 132102 32 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1400,882,1470,16,4954120,431560259576⟩,
    ⟨1281,890,1381,14,5680400,411852475750⟩,
    ⟨1196,897,1342,12,7132960,432918747976⟩]) (by decide +kernel)
theorem box3_26 : Contact.GridCertificate 132102 26 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,8250,13015,202,4303258,1929050459589450⟩,
    ⟨10424,8339,12372,162,5171396,2078040700276855⟩]) (by decide +kernel)
theorem box3_19 : Contact.GridCertificate 132102 19 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,8250,12854,260,3216704,1499468306981921⟩,
    ⟨11000,8800,13123,227,3923128,2024656331300598⟩]) (by decide +kernel)
theorem box6_37 : Contact.GridCertificate 132102 37 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1796,1248,2050,21,6278186,1676346658944⟩,
    ⟨1671,1253,1892,16,7667932,1699973169451⟩]) (by decide +kernel)
theorem box6_30 : Contact.GridCertificate 132102 30 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2237,1555,2543,31,5191632,3495453410783⟩,
    ⟨2083,1562,2372,24,6419664,3575269919878⟩]) (by decide +kernel)
theorem box4_27 : Contact.GridCertificate 132102 27 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3507,2437,4056,58,4547642,17847678423700⟩,
    ⟨3257,2443,3767,45,5528044,18170061092168⟩]) (by decide +kernel)
theorem box5_32 : Contact.GridCertificate 132102 32 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1675,1164,1886,22,5412914,1078468425977⟩,
    ⟨1558,1168,1792,18,6597988,1114028828419⟩]) (by decide +kernel)
theorem box4_37 : Contact.GridCertificate 132102 37 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2347,1760,2703,29,6099862,5411181517401⟩,
    ⟨2347,1760,2724,25,7311284,6209213266234⟩]) (by decide +kernel)
theorem box5_36 : Contact.GridCertificate 132102 36 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1482,1030,1686,18,6033802,724067896785⟩,
    ⟨1377,1033,1565,14,7311284,734772381726⟩]) (by decide +kernel)
theorem box3_35 : Contact.GridCertificate 132102 35 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨7659,6127,9606,105,6776312,791258631633867⟩]) (by decide +kernel)
theorem box3_40 : Contact.GridCertificate 132102 40 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨6674,5339,8365,81,7667932,509659670159145⟩]) (by decide +kernel)
theorem box4_40 : Contact.GridCertificate 132102 40 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2033,1626,2482,23,7846256,4414379146820⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitGrid04

section UnitGrid05
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.Biv
theorem box4_18 : Contact.GridCertificate 132102 18 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨5900,3717,6259,130,2571281,73280242803654⟩,
    ⟨5900,3717,6317,125,2764402,77128129734521⟩,
    ⟨5377,3737,5880,108,3150644,72484439751019⟩,
    ⟨5003,3752,5574,95,3536886,70300038924161⟩,
    ⟨5003,3752,5644,89,3923128,76219704710058⟩]) (by decide +kernel)
theorem box5_21 : Contact.GridCertificate 132102 21 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2859,1801,3012,53,3007258,4765568998967⟩,
    ⟨2859,1801,3002,49,3239996,4994034535556⟩,
    ⟨2612,1815,2857,45,3705472,4759722028941⟩,
    ⟨2433,1825,2787,39,4636424,5003833506996⟩]) (by decide +kernel)
theorem box7_30 : Contact.GridCertificate 132102 30 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1862,1173,1991,24,4622197,1260395995033⟩,
    ⟨1704,1184,1836,20,5280794,1192811298459⟩,
    ⟨1588,1191,1774,17,6597988,1244237137044⟩]) (by decide +kernel)
theorem box6_25 : Contact.GridCertificate 132102 25 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2965,1868,3158,45,3859261,6870806788071⟩,
    ⟨2711,1884,2956,39,4415522,6554596176403⟩,
    ⟨2528,1896,2893,34,5528044,6925987959590⟩]) (by decide +kernel)
theorem box8_33 : Contact.GridCertificate 132102 33 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1356,854,1420,15,5097791,385600089413⟩,
    ⟨1241,862,1330,13,5835622,368357781873⟩,
    ⟨1158,868,1283,11,7311284,383783642850⟩]) (by decide +kernel)
theorem box3_27 : Contact.GridCertificate 132102 27 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨10681,8011,12624,189,4458480,1766459905115639⟩,
    ⟨10021,8017,11904,151,5349720,1830138355475768⟩]) (by decide +kernel)
theorem box3_20 : Contact.GridCertificate 132102 20 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,8250,12826,247,3371926,1556603349341016⟩,
    ⟨11000,8800,13115,217,4101452,2103794274802401⟩]) (by decide +kernel)
theorem box6_38 : Contact.GridCertificate 132102 38 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1747,1214,1996,20,6433408,1530257815439⟩,
    ⟨1625,1219,1829,15,7846256,1545024485852⟩]) (by decide +kernel)
theorem box6_31 : Contact.GridCertificate 132102 31 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2161,1502,2452,29,5346854,3104566975288⟩,
    ⟨2012,1509,2309,23,6597988,3196512924092⟩]) (by decide +kernel)
theorem box4_28 : Contact.GridCertificate 132102 28 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3376,2346,3902,54,4702864,15731362452793⟩,
    ⟨3136,2352,3661,43,5706368,16106381791663⟩]) (by decide +kernel)
theorem box4_31 : Contact.GridCertificate 132102 31 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2820,2115,3253,41,5168530,9845893973265⟩,
    ⟨2820,2115,3274,35,6241340,11325504976777⟩]) (by decide +kernel)
theorem box5_26 : Contact.GridCertificate 132102 26 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2084,1448,2355,33,4481582,2246373603124⟩,
    ⟨1939,1454,2212,26,5528044,2312128325792⟩]) (by decide +kernel)
theorem box5_37 : Contact.GridCertificate 132102 37 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1441,1001,1636,17,6189024,658354431900⟩,
    ⟨1339,1004,1508,13,7489608,666355169541⟩]) (by decide +kernel)
theorem box5_38 : Contact.GridCertificate 132102 38 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1402,974,1585,16,6344246,599499527653⟩,
    ⟨1302,976,1498,13,7667932,614181159833⟩]) (by decide +kernel)
theorem box3_41 : Contact.GridCertificate 132102 41 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨6508,5206,8145,77,7846256,469865187116987⟩]) (by decide +kernel)
theorem box4_41 : Contact.GridCertificate 132102 41 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1981,1585,2423,22,8024580,4069579080856⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitGrid05

section UnitGrid06
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.Biv
theorem box7_27 : Contact.GridCertificate 132102 27 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨2311,1294,2382,31,3879212,2052518978090⟩,
    ⟨2081,1311,2167,27,4191184,1827761552596⟩,
    ⟨1905,1324,2041,24,4815128,1741787746643⟩,
    ⟨1777,1333,1999,21,6063016,1837499085595⟩]) (by decide +kernel)
theorem box6_24 : Contact.GridCertificate 132102 24 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨3096,1950,3215,48,3443235,7540246623888⟩,
    ⟨3096,1950,3267,47,3715590,7964414922350⟩,
    ⟨2832,1968,3084,42,4260300,7599156869663⟩,
    ⟨2640,1980,3000,36,5349720,7999303242151⟩]) (by decide +kernel)
theorem box7_31 : Contact.GridCertificate 132102 31 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1800,1134,1907,22,4765868,1116831775785⟩,
    ⟨1646,1144,1781,19,5436016,1063709005669⟩,
    ⟨1534,1150,1713,16,6776312,1103882650191⟩]) (by decide +kernel)
theorem box6_26 : Contact.GridCertificate 132102 26 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2846,1793,3065,43,4002932,6022406322367⟩,
    ⟨2602,1808,2831,36,4570744,5698376122538⟩,
    ⟨2424,1818,2751,31,5706368,5969818721489⟩]) (by decide +kernel)
theorem box4_21 : Contact.GridCertificate 132102 21 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨4566,3173,5049,93,3195415,38665252816934⟩,
    ⟨4566,3173,5072,84,3616310,42155028445792⟩,
    ⟨4246,3184,4935,73,4458100,44005852510985⟩]) (by decide +kernel)
theorem box5_22 : Contact.GridCertificate 132102 22 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2723,1715,2942,49,3383667,4269022492279⟩,
    ⟨2485,1727,2713,41,3860694,4014708935287⟩,
    ⟨2315,1736,2628,35,4814748,4200527542970⟩]) (by decide +kernel)
theorem box3_21 : Contact.GridCertificate 132102 21 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,8250,12796,235,3527148,1613791856560449⟩,
    ⟨11000,8800,13112,208,4279776,2183497586486270⟩]) (by decide +kernel)
theorem box3_29 : Contact.GridCertificate 132102 29 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨9918,7438,11653,162,4768924,1386496618333664⟩,
    ⟨9304,7443,11130,134,5706368,1444214867097996⟩]) (by decide +kernel)
theorem box6_32 : Contact.GridCertificate 132102 32 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2091,1453,2361,27,5502076,2766885537858⟩,
    ⟨1947,1460,2204,21,6776312,2837976744117⟩]) (by decide +kernel)
theorem box4_29 : Contact.GridCertificate 132102 29 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3024,2268,3500,47,4858086,12409562209292⟩,
    ⟨3024,2268,3521,40,5884692,14271299429520⟩]) (by decide +kernel)
theorem box4_32 : Contact.GridCertificate 132102 32 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2729,2047,3163,39,5323752,8879839485691⟩,
    ⟨2729,2047,3170,33,6419664,10178927663093⟩]) (by decide +kernel)
theorem box5_27 : Contact.GridCertificate 132102 27 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2002,1391,2272,31,4636804,1969522198624⟩,
    ⟨1863,1397,2117,24,5706368,2016718713464⟩]) (by decide +kernel)
theorem box5_33 : Contact.GridCertificate 132102 33 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1623,1128,1836,21,5568136,974626127890⟩,
    ⟨1508,1131,1736,17,6776312,1001158645495⟩]) (by decide +kernel)
theorem box3_36 : Contact.GridCertificate 132102 36 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨7439,5951,9355,100,6954636,722452730344789⟩]) (by decide +kernel)
theorem box3_42 : Contact.GridCertificate 132102 42 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨6348,5078,7971,74,8024580,435237552923085⟩]) (by decide +kernel)
theorem box4_42 : Contact.GridCertificate 132102 42 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1933,1546,2363,21,8202904,3753376732789⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitGrid06

section UnitMapleBridge
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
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
local notation "xx" => MvPolynomial.altW (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.altW (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests



open Biv

def follow15 (b u floor e v p : ℕ) (W V : Trial) :=
  V.r ≤ b+e ∧ V.t ≤ u+v ∧
  Ahead b u floor V.z ∧ Ahead e v (W.price v) V.z ∧
  65000000000000000+p+275+V.price (120-u-v)<target

instance {floor : ℕ} {W V : Trial} : Decidable (follow15 b u floor e v p W V) := by
  unfold follow15;infer_instance

def followCheck (b u : ℕ) (W V Z₁ : Trial) :=
  let floor := openingPrice b u
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u floor W.z ∧
    65000000000000000+275+W.price 67<target) &&
  limits V (fun e v => decide (graphI e v (V.price v) true)) &&
  limits Z₁ (fun e v => decide (graphI e v (Z₁.price v) true)) &&
  limits W (fun e v => decide (Below e v (275+e) (120+v) (W.price v) ∧
    (graphI e v (W.price v) true ∨
    (v≤12 ∧ e≤broad.limit v ∧ openingPrice e v ≤ W.price v ∧
       rankCost b u 65000000000000000 < rankCost e v (W.price v)) ∨
    (v=3 ∧ 20≤e ∧ e≤22 ∧ primary.price v ≤ W.price v) ∨
    (graphI e v (graphCeiling e v) true ∧
      follow15 b u floor e v (graphCeiling e v) W (if v=3 then V else Z₁)))))

structure Bridge15 (b u : ℕ) : Prop where
  grid : GridCertificate 132102 b u 65000000000000000
  twin : TwinPlan b u (openingPrice b u) 160 67
  moves : ∃ W V Z₁, Trimmed W 160 67 ∧ Trimmed V 0 0 ∧ Trimmed Z₁ 0 0 ∧ followCheck b u W V Z₁ = true

private theorem threeLarge {e v : ℕ} (h : v=3) (hl : 20≤e) (hh : e≤22) :
    GridCertificate 132102 e v (primary.price v) := by
  subst v
  interval_cases e
  · exact box3_20
  · exact box3_21
  · exact box3_22

theorem Bridge15.reject (src : Source ρ fam R E) (fit : Fits fam 132102)
    (h : Rich fam jets R H (openingPrice H.totalDegree (Raw.index H)))
    (pick : Ranked fam jets R H) (br : Bridge15 H.totalDegree (Raw.index H)) : False := by
  by_cases hn : (hits fam jets H).card ≤ 65000000000000000
  swap
  · exact grid_reject src ⟨h.toAtom,h.full,lt_of_not_ge hn⟩ br.grid le_rfl fit
  obtain ⟨W,V,Z₁,hw,hv,hz,ok⟩ := br.moves
  simp only [followCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨h₁,h₂,h₃,h₄⟩,hl⟩,hs⟩,hm⟩ := ok
  have supp : Support H.totalDegree (Raw.index H) (openingPrice H.totalDegree (Raw.index H)) 160 67 :=
    Or.inr ⟨by decide,by decide,_,le_rfl,br.twin⟩
  obtain ⟨G,hG,hg,hk⟩ := getSecond src fit h hn supp hw h₁ h₂ h₃ (by simpa using h₄)
    (fun _ _ hp => Or.inr (of_decide_eq_true (limits_sound hm hp)).1)
  obtain ⟨q⟩ := src.table
  rcases (of_decide_eq_true (limits_sound hm (hg.possible src.seed hk))).2 with
    he|⟨hu,hb,hp,hc⟩|⟨hu,hb,hc,hp⟩|⟨he,hf⟩
  · exact hg.reject q src.seed (graph_sound he)
  · have hq := pick.1 G hg.toAtom ⟨hu,hb⟩ (hp.trans_lt hg.large)
    exact hc.not_ge ((rankCost_mono hg.large.le).trans (hq.trans (rankCost_mono hn)))
  · exact grid_reject src ⟨hg.toAtom,hg.full,hp.trans_lt hg.large⟩ (threeLarge hu hb hc) le_rfl fit
  have hc := hg.graph q src.seed (graph_sound he) (fun _ => rfl)
  let altW := if Raw.index G=3 then V else Z₁
  have hx : Trimmed altW 0 0 ∧ limits altW (fun e v => decide (graphI e v (altW.price v) true)) = true := by
    unfold altW
    split
    · exact ⟨hv,hl⟩
    exact ⟨hz,hs⟩
  obtain ⟨hb,hu,h₀,h₁,h₅⟩ := hf
  obtain ⟨Q,hQ⟩ := src.seed.retry_two (V:=altW) q.toSetup hG h hn hc h₅
  have hd := hG.reserve (V:=altW) q.toSetup h hg hb hu h₀.sound h₁.sound
  obtain ⟨hq,hk'⟩ := hQ.focus q src.seed hx.1.checked hd
  exact hq.reject q src.seed (graph_sound (of_decide_eq_true (limits_sound hx.2 (hq.possible src.seed hk'))))

end Pine71.Contact
end
end UnitMapleBridge

section UnitBridgeStep7
set_option autoImplicit false
set_option maxHeartbeats 34000000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def front7 : Trial := ⟨2085,26,7,87,[18, 15, 12, 8, 3]⟩
namespace Passfront7
def home := wideRows 160 65 0xc25f5aef2c100a4284ae5ecaedfb1e080520be562e36dc79fb0402901d2b168605a179020147ed958af941d10f4100a3e64aa5583a883b408051eae5529a275d61e04028f152a944377b7dd020147699509dbd113e60100a3a44a84cb6ef0d2608051c9e54254b8bf2fa04028e0d29921fc21ef9820106e594c8cdd8b628410083624a6446653f22a08041a8e522132db970f04020d0529101b3cb43d020106619487cf813769c10083204a23a984c1e280804187e511c61d25a5604020bfd288dbdae5bab820105dd9406a63162a2c10082de4a0337419bf560804166e5018df32642604020af5278c041ab09d8201055993c5cd452d68c100829c49e2ccb9d9d9c0804145e4e159a61a1ab040209ed270a6965517b820104d5938503c1afc3c100825a49a269e24a2700804124e4d1292e91a6a040208e52688ed431bc2820104519304497905bf4100821849820e9f8dbf40804103e4c0fc7c82ce6040207dd25878f1fb9b5020103cd92c39e1660fa410081d64961bac196cea08040e2e4a0c42d158ae040206d52505d85ead7d820103499282c882f40381008194492152d5fd8a608040c1e490a0e9bb6ed040085cd2484c4dffcc8820042c5920242030c12810021524901112dcf29808010a0e48080dd384fb040084c52383ca9343340200424191c1c7d449164100211048e0d5876d67e080107fe46063bcbc01f040083bd23019199f9a4080101bd9180b91d9438c40080ce48a054fa3e8a6200405ee45026d2d8990100202b522811a36b73b0801013991007f5ce71a4400808c48803903f28a0200403de4401944e4acc040201ad2180b0ed0774820100b590c073360f6dc1002244074016aacdcae08040252840184f434b204008fa0320055b5b3ef820100a022404f724379410024d80f8013795f920080503c08d00f71ff51a04008cf82980316b7f3c0201012c24001892f58cc100219005000617dc51e080405a093
def far := wideRows 124 54 0x4c98fd51281002372ca6253f55c99008011b1253121ae91d8804008d472908cbfdfe5502004682948445b95600c1002330ca4212f4db6720801190251101a4205c404008c3f2887cf5c1460020045fe9443c9429929010082eeca01d5a734da2080116f2500e3746a6f304008b372806e198f21f0201057a93c3543ee89dc10082acc9e19c147cdb4080414e24f0c722a74c404020a2f270602c76519020104f69382e6b407028100826ac9c1663daa468080412d24d0acae5037404020927268532dab88c8201047293428097209b41008228c981341af7fe4080410c24c0602c160b0502814090482410080401c0e07030180c050281408040200c0603010080401
theorem valid : Trimmed front7 160 67 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passfront7
def after7a : Trial := ⟨1130,35,10,87,[5, 3, 0]⟩
namespace Passafter7a
def home := wideRows 240 108 0x25fd005c43c64026edccb2b87598568320136ea659397433d0719001b333248b763e8500c800d789923d28f56e9063fe6abcc91a534d529a31ff34da638b0d06717f18ff9a2b31c47a2fac250c7f8cf498e1b7ecfb5cc63fc669cc5099e0d57de31fe32ca6282c259f96018ff192331405cd812c20c7f4c70985fad42da6b063fa627cc2f968dbd03a31fd30ba617ab7d9ab7a18fe981b303c5fa8530d8c7f4bec981db2b52c5a463f85e5cc0e9b4cf1a5831fc2eaa5f79a60f3980280997132fbb975b4e9114044b6897dd2f5bf45dca0205a3cbce4a481127e500f2c9a5e6fed2e6e6c2807160b2f36c71f910594038ae4975acd5e0f0a8a01a561cbad1c5be977c500c2a8a5d669679d685280615032e322826ac701402ca6097188417d16d8a01651fcb8be02b71fbe580b287a5b5cd27cb7912c0513fb2dad54efdf33960289dc96d621e279ae4b0144ddcb4acd700d13a580a266a5a5455c871a62c0492f32d29233392531602495896540f5866574b01249bcb29c7579b85a5809245a594c3e7dedbd2c0411eb2c252454e14b160208d49612165150aecb010459cb08ce0aa92645808224a57448ddea37d2c0410e32ba158f3088a1601c85095d0371c10b04b00e417cac7e1b03b3ee6007203a563d451f681730038fdb2b1dc1a6b6cd1801c7cc954e7204164c8c00e3d5caa7026d90d8c60071e2a553665663e6430038ed32a1a5f00d9831a018748950cc750c0504d00c393ca863065c5b9e68061c1a532fefc723ec38030dcb29973188d9c89c0186c494cb374463dbce00c351ca456bb94957e78061a0a5229e53f56cf3c030cc3291439ba00252001864094480c609dded301e9421da4b08d8ae0aa806187e911f0a71c5ac4c07a50876921687d85a2e0185fea4477a40894e1401c9381d8457388cc46a8051776901ccd35dce9540724b87590a7f46726a80145bca406edc3c1fb5501c92e1d6401e0b10bca805166e901aa68f91bb5806a490750f5b32dd1b2601457aa3c92c10705dc13ea91a1d23acdf4ff66900515668f23f3495ba404faa468748e1e210fe9a6014538a3c8cda6ed98013ea9101d035fb65b9109005145e8e227a36e35e04faa418738ce40d4529a00144f6a387c97361edc13ea9061ce31666e5abe880513568e1e6236faed04faa3f0730bc70a9e3da00144b4a34767e59428c13ea8f21ca2ce3527e547005124e8d1cddeb00cb04faa3c8728ab91d8b549e014472a347074d16e3413ea8e81c828cbb05078700511468c1b5d71840e04faa3787189b0f2d63b1a010430a306a7a85a96013ea8de1c624eeff06e26804103e8c19e0c2c45f04faa3507108c18f274b980103eea2c3b506cf0f0e00e8ca1c2212dc3e17a58040f368b0e12e7c0913403a3287087e0822c54960103aca2c355d39b910c00c8c01c01dc7a68b6450040e2e8a16f29308d704faa1986b8666bd399c1401036aa2858e53746f013ea85c1ac182084ad1450040d268a1580eb588104faa1706b05b243997612010328a2453259ddd3c13ea8521aa1569110b4448040c1e891412bd535104faa1206a0505ac5723900102e6a244d739cf58c53ea8481a812e25793f440040b168812a7de8c0314faa0f869846a43cd640e0102a4a2047ce6db32c63ea83e1a6108ac0b16038040a0e88072dc105842000a0d06903da632bcf0e010262a1c1abd1ffccc700282a1a20e548240ba30040906870635afcc701800a080680352d0b2b40c010220a1c17037b63a860028201a00c5757f4fc300407fe860550b822ed0400a0806802db246ffc8a0041dea1813946b8a1c10029421da09b619b48638012f8098026ca10a831802037b63023ef116da0c004be026008df70e5f860080ce50a07a02ff1f808014a10ed03c88589b7180097e84c8103cb85570a00417bb140ddb5e9e00600260413403b229a8e82801056a85032162c0d6140098604e00d6f9ef470a004139a100b3e0ace8c100263613e030afdba9828010462840280fb01c7040099785180af8b09150a0040f7a1008d623de2c100269015002745a919a2801035a8301ece36a1804009b5857808b94a0c38a0040b5a0c069ae9b848100273017001ea473e4c28010252830162b6d79804009ea0620069f409cb8a010073a080481e3db3c100285c1ac016767b0462804014a8200df94b91a04009a90550038166e7b0201003c210027e0db84410023840b4006c54d68c0804019086
def far := wideRows 120 53 0x203ea4c90e08051b12530fa39e0a7d04028d47290794dea321820146829483ac6cc6c20100a330ca41c7704db9e08041902510dc72e03dd04020c3f2886aa5c407f020105fe944339091969810082eeca018eae819ba080416f2500c08a9aa0004020b372805cee3a3208201057a93c2cd33af7ec10082acc9e159b837b6c080414e24f0a68a1bef104020a2f270502b8024c820104f69382690b65cc0100826ac9c1289b68130080412d24d08e7798788040209272684460455458201047293420ca226a6c1008228c980fb5f1ea7e080410c24c078558fe310402081f260398d3cc3b820103ee92c1b7f8cfbc810081e6c960d2013f8b408040eb24b064219629e040207172502fb0740d20201036a92816af9775b010081a4c940ac736c71008040ca249051d2a5ffe0400860f2482410080401c0e07030180c050281408040200c0603010080401
theorem valid : Trimmed after7a 0 0 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passafter7a
def after7b : Trial := ⟨1130,31,11,87,[5, 3, 0]⟩
namespace Passafter7b
def home := wideRows 244 107 0x12fd45237f6320336ea6595b3cfc82a19019b333249c0bf2bd70c808d78992454cde811c64026abcc91e51fcc9b2320134da638d02d554fd19001a2b31c5705f86430c800cf498e230af84c0863fe669cc50d51a9b67431ff32ca62849305c2a418ff9923314140a9886d8c7f8c7098601cefbdc1463fc627cc2fcd4971e8231fe30ba617c64fadc0318ff181b303d31e763b68c7f4bec981e19b248aa063fa5e5cc0ecdbd74a5a31fd2eaa5f747937ec0e18fe97132fb94457bc998a7f0b6897dc2714eca5053f85a3cbcdd684bc2d029fc2c9a5e6cd027314d14fe160b2f37b613926292044ae4975b420eca454901e561cbad5553f5aee480e2a8a5d68535a2f10240715032e33013810ef12034a609718edf9bc238901851fcb8c136522cde480c287a5b5e6208a97a240613fb2dae17a617c31202c9dc96d680be38e1490164ddcb4afba27ecb0480a266a5a55bda28e94240512f32d29d254e41c920289589654648bad1bc901449bcb29f0c6cb2644809245a594d80c5b0f6240491eb2c25c0f0d526920248d496126263c9dcca010459cb08f2fa5fbc25008224a5745acb1f5c8280410e32ba1e41864c19402085095d07a95093f8a010417cac8026414a145008203a563e429ad6a028038fdb2b1e3c639b0b1401c7cc954ead6a8b8d0a00e3d5caa71f2902e8450071e2a553743a535eb28038ed32a1aca62dd079401c748950cfb2b6f5cca00e393ca86496c2848c50071c1a5330b0e4318b2c030dcb29978e9d2ca4160186c494cb6419daa48b00c351ca45814ddeeac58061a0a522a8b546fea2c030cc32914898d902b960186409449a2a62de11000c30fca24a515dda30800617fa511e5df4482130052558779190978ee7980185dda4074f509b2f8c0169601e043ea1c9de0680616f2901c2251dbe6300625d07910762c39b6a001459ba406c349208f0d01494c1dc3e5eb86ff0600515ea8f19fdbc18653005a5a8788f270fed1020014559a3c63d0687778c0169741e43a68ec60d2980514e28f17f03fd3373005a5a8788df52f3024a4014517a385bc8b8ce4cc0149601e035530ffd7c800513da8e15f9e5ed5830052580780cc4d70f10220144d5a38541d9d6808c0149561de30b3c5f75c800512d28d141ab274de3004a530770b998c3ab69e014493a344ccf1b42a4b0129421da2c2a6a79c8700511ca8d1252a38bd72c042508768a89b326649e014451a3045dd1d0d84b0109381d8280bea8b00680510c28c10a1b003e5280424b8758980922df49a01440fa303f476ce380a00e92e1d6242a18823468040fba8b0f07c599cd2803a49075089018db33980103cda2c390dac536c900e91a1d22067528ebe58040eb28b0d84c6b6fd240324687487ae60a4049601038ba285d003fa16813ea8b61be1a5acc31cc58040daa8a168426779c04faa2b06f0634eb457294010349a28572495750813ea8ac1bc176ffb31b850040ca289150f086e5304faa2886e8581132fc892010307a2451572b239813ea8981b814a6bad75c40040b9a8908e343f0442802a2606e04d9e7dc79100102c5a20214df25808900288e1b6122420b27040040a928807c8ebf6142000a2386d843f028c570e010283a201d0e0303c870028841b40fd19907ae3804098a8706c3271d5d1800a1e86c83acf335140c010241a1c191f21731060028701b00da2459b66300408828705d14aa9841400a1c06c03299eb1190c0101ffa18157e42be4810028701b00bb44a6ef23004077a8604f27940671c0098d84f813fc329c58c0101bda1812277bce70600263613e049172c234300406728503da2803141800990050010b45e56d8c01017ba140dff0b3568500264a14203cc8a287c2801056a8503293eefa8040099785180dcbee9828a004139a100b599396fc100267c14c031f0060c628010462840286f7124804009a905500b3d601588a0040f7a1008eac5c84010026d615e0282e95fa22801035a8301f149575004009c705b008e9d9da90a0040b5a0c06a9b47894100278018001f59bf2fc28010252830165c3ab520400a00866806c7c85610a010073a08048bac9ea410028c01c0016ffe234a2804014a8200e1751c8b04009a68548037eb85d60201003c210028360819810023700b0006b1bb7ae0804019086
def far := wideRows 122 52 0xfdf978b1d04028d472907b1bed312020146829483ba5185ef8100a330ca41ce1e77cbc08051902510dfa8958e604028c3f2886c304c278020105fe944344ddaf37810082eeca01945a6ab96080416f2500c34217d3a04020b372805e3b19b4c8201057a93c2d7269620010082acc9e15e791136c080414e24f0a8cef3de504020a2f27051407d903820104f69382714aba200100826ac9c12c88349aa080412d24d09055467060402092726845431b33f820104729342135ba324c1008228c980fe8eadcfa080410c24c079d7746e30402081f2603a4397762020103ee92c1bd59b578c10081e6c960d48a1f51208040eb24b06552ee0af04020717250303fec4408201036a92816f2e590e410081a4c940ae6bc9a9208040ca249052be778e70400860f2482410080401c0e07030180c050281408040200c0603010080401
theorem valid : Trimmed after7b 0 0 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passafter7b
theorem cross26at7 : Contact.Bridge15 26 7 :=
  ⟨box7_26,twinTest.sound (xs:=[⟨4600000,1485,730,1244,6,162,2,1000000,3159459970,400438100770953320⟩,⟨5884065,1485,730,1243,5,177,2,1000000,3024310918,446488068624630286⟩]) (by decide +kernel),
    _,_,_,Passfront7.valid,Passafter7a.valid,Passafter7b.valid,by decide +kernel⟩
end Pine71.Tests
end
end UnitBridgeStep7
